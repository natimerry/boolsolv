#![feature(box_patterns)]

use crate::BoolExpr::{Const, Var};
use std::{fmt, fs};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum BoolExpr {
    Var(String),
    Not(Box<BoolExpr>),
    And(Box<BoolExpr>, Box<BoolExpr>),
    Or(Box<BoolExpr>, Box<BoolExpr>),
    Xor(Box<BoolExpr>, Box<BoolExpr>),
    Neg(Box<BoolExpr>, Box<BoolExpr>),
    Const(bool), // Added constant support (True/False)
}

// Display trait for nice printing
impl fmt::Display for BoolExpr {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            BoolExpr::Var(s) => write!(f, "{}", s),
            BoolExpr::Not(e) => write!(f, "~({})", e),
            BoolExpr::And(l, r) => write!(f, "({} & {})", l, r),
            BoolExpr::Or(l, r) => write!(f, "({} | {})", l, r),
            BoolExpr::Xor(l, r) => write!(f, "({} ^ {})", l, r),
            BoolExpr::Const(b) => write!(f, "{}", if *b { "1" } else { "0" }),
            BoolExpr::Neg(l, r) => write!(f, "({} - {})", l, r),
        }
    }
}

peg::parser! {
    grammar bool_parser() for str {
        pub rule expr() -> BoolExpr
            = precedence!{
                // Level 1: OR (|) and (+)
                x:(@) _ "|" _ y:@ { BoolExpr::Or(Box::new(x), Box::new(y)) }
                x:(@) _ "+" _ y:@ { BoolExpr::Or(Box::new(x), Box::new(y)) }
                --
                // Level 2: AND (&) and (*)
                x:(@) _ "&" _ y:@ { BoolExpr::And(Box::new(x), Box::new(y)) }
                x:(@) _ "*" _ y:@ { BoolExpr::And(Box::new(x), Box::new(y)) }
                --
                // Level 3: XOR (^)
                x:(@) _ "^" _ y:@ { BoolExpr::Xor(Box::new(x), Box::new(y)) }
                x:(@) _ "-" _ y:@ { BoolExpr::Neg(Box::new(x), Box::new(y)) }
                --
                // Level 4: Atom (NOT, parens, vars, consts)
                "~" e:(@) { BoolExpr::Not(Box::new(e)) }
                "!" e:(@) { BoolExpr::Not(Box::new(e)) }
                "(" _ e:expr() _ ")" { e }
                v:variable() { v }
                "0" { BoolExpr::Const(false) }
                "1" { BoolExpr::Const(true) }
            }

        rule variable() -> BoolExpr
            = s:$(['a'..='z' | 'A'..='Z']+) { BoolExpr::Var(s.to_string()) }

        rule _() = [' ' | '\t']*
    }
}

impl BoolExpr {
    pub fn simplify(&self) -> BoolExpr {
        let simplified_self = match self {
            BoolExpr::Not(inner) => BoolExpr::Not(Box::new(inner.simplify())),
            BoolExpr::And(left, right) => BoolExpr::And(Box::new(left.simplify()), Box::new(right.simplify())),
            BoolExpr::Or(left, right) => BoolExpr::Or(Box::new(left.simplify()), Box::new(right.simplify())),
            BoolExpr::Xor(left, right) => BoolExpr::Xor(Box::new(left.simplify()), Box::new(right.simplify())),
            BoolExpr::Neg(left, right) => {
                // Transform Neg immediately: A - B => A & ~B
                BoolExpr::And(Box::new(left.simplify()), Box::new(BoolExpr::Not(Box::new(right.simplify())))).simplify()
            }
            _ => self.clone(),
        };

        match simplified_self {
            //  NOT Rules
            BoolExpr::Not(inner) => {
                match *inner {
                    BoolExpr::Not(x) => x.simplify(), // !!a => a
                    BoolExpr::Const(b) => BoolExpr::Const(!b),

                    // De Morgan: ~(a | b) => ~a & ~b
                    BoolExpr::Or(a, b) => BoolExpr::And(Box::new(BoolExpr::Not(a)), Box::new(BoolExpr::Not(b))).simplify(),

                    // De Morgan: ~(a & b) => ~a | ~b
                    BoolExpr::And(a, b) => BoolExpr::Or(Box::new(BoolExpr::Not(a)), Box::new(BoolExpr::Not(b))).simplify(),

                    // Negation of XOR: ~(a ^ b) => a ^ ~b
                    BoolExpr::Xor(a, b) => {
                        // Optimization: If one side is already Not, unwrap it
                        if let BoolExpr::Not(aa) = *a { return BoolExpr::Xor(aa, b).simplify(); }
                        if let BoolExpr::Not(bb) = *b { return BoolExpr::Xor(a, bb).simplify(); }
                        BoolExpr::Xor(a, Box::new(BoolExpr::Not(b))).simplify()
                    }
                    _ => BoolExpr::Not(inner),
                }
            },

            // AND Rules
            BoolExpr::And(left, right) => {
                // Identity / Annihilator
                if let BoolExpr::Const(false) = *left { return BoolExpr::Const(false); }
                if let BoolExpr::Const(false) = *right { return BoolExpr::Const(false); }
                if let BoolExpr::Const(true) = *left { return *right; }
                if let BoolExpr::Const(true) = *right { return *left; }
                if left == right { return *left; } // Idempotence a & a = a

                // Complement: a & ~a => 0
                let check_complement = |a: &BoolExpr, b: &BoolExpr| {
                    if let BoolExpr::Not(inner) = b { if inner.as_ref() == a { return true; } }
                    false
                };
                if check_complement(&left, &right) || check_complement(&right, &left) {
                    return BoolExpr::Const(false);
                }

                let mut apply_symmetric = |a: &Box<BoolExpr>, b: &Box<BoolExpr>| -> Option<BoolExpr> {

                    // Rule: a & (a | b) => a (Absorption)
                    if let BoolExpr::Or(or_l, or_r) = b.as_ref() {
                        if a == or_l || a == or_r { return Some(*a.clone()); }
                    }

                    // Rule: a & (~a | b) => a & b (Negative Absorption)
                    if let BoolExpr::Or(or_l, or_r) = b.as_ref() {
                        if check_complement(a, or_l) { return Some(BoolExpr::And(a.clone(), or_r.clone()).simplify()); }
                        if check_complement(a, or_r) { return Some(BoolExpr::And(a.clone(), or_l.clone()).simplify()); }
                    }

                    // Rule: b & (a ^ b) => b & ~a (XOR Absorption)
                    if let BoolExpr::Xor(xor_l, xor_r) = b.as_ref() {
                        if a == xor_l { return Some(BoolExpr::And(a.clone(), Box::new(BoolExpr::Not(xor_r.clone()))).simplify()); }
                        if a == xor_r { return Some(BoolExpr::And(a.clone(), Box::new(BoolExpr::Not(xor_l.clone()))).simplify()); }
                    }

                    // Rule: a & (a ^ (a | b)) => 0 (Deep structure)
                    if let BoolExpr::Xor(xor_l, xor_r) = b.as_ref() {
                        // Check for a ^ (a | b) pattern where 'a' matches our outer var
                        let check_inner_or = |target: &Box<BoolExpr>, potential_or: &Box<BoolExpr>| {
                            if target != a { return false; }
                            if let BoolExpr::Or(o_l, o_r) = potential_or.as_ref() {
                                return o_l == a || o_r == a;
                            }
                            false
                        };
                        if check_inner_or(xor_l, xor_r) || check_inner_or(xor_r, xor_l) {
                            return Some(BoolExpr::Const(false));
                        }
                    }

                    None
                };

                if let Some(res) = apply_symmetric(&left, &right) { return res; }
                if let Some(res) = apply_symmetric(&right, &left) { return res; }

                // Sort for canonical output
                if left.to_string() > right.to_string() { return BoolExpr::And(right, left); }
                BoolExpr::And(left, right)
            },

            // OR Rules
            BoolExpr::Or(left, right) => {
                // Identity / Annihilator
                if let BoolExpr::Const(true) = *left { return BoolExpr::Const(true); }
                if let BoolExpr::Const(true) = *right { return BoolExpr::Const(true); }
                if let BoolExpr::Const(false) = *left { return *right; }
                if let BoolExpr::Const(false) = *right { return *left; }
                if left == right { return *left; } // Idempotence a | a = a

                // Complement: a | ~a => 1
                let check_complement = |a: &BoolExpr, b: &BoolExpr| {
                    if let BoolExpr::Not(inner) = b { if inner.as_ref() == a { return true; } }
                    false
                };
                if check_complement(&left, &right) || check_complement(&right, &left) {
                    return BoolExpr::Const(true);
                }

                let mut apply_symmetric = |a: &Box<BoolExpr>, b: &Box<BoolExpr>| -> Option<BoolExpr> {
                    // Rule: (a | b) | b => a | b
                    if let BoolExpr::Or(or_l, or_r) = b.as_ref() {
                        if a == or_l || a == or_r {
                            return Some(*b.clone()); // Return the GROUP (a | b)
                        }
                    }

                    // Rule: a | (a & b) => a (Absorption)
                    if let BoolExpr::And(and_l, and_r) = b.as_ref() {
                        if a == and_l || a == and_r { return Some(*a.clone()); }
                    }

                    // Rule: a | (~a & b) => a | b (Negative Absorption)
                    if let BoolExpr::And(and_l, and_r) = b.as_ref() {
                        if check_complement(a, and_l) { return Some(BoolExpr::Or(a.clone(), and_r.clone()).simplify()); }
                        if check_complement(a, and_r) { return Some(BoolExpr::Or(a.clone(), and_l.clone()).simplify()); }
                    }

                    None
                };

                if let Some(res) = apply_symmetric(&left, &right) { return res; }
                if let Some(res) = apply_symmetric(&right, &left) { return res; }

                if left.to_string() > right.to_string() { return BoolExpr::Or(right, left); }
                BoolExpr::Or(left, right)
            },

            // XOR Rules
            BoolExpr::Xor(left, right) => {
                if let BoolExpr::Const(false) = *left { return *right; }
                if let BoolExpr::Const(false) = *right { return *left; }
                if left == right { return BoolExpr::Const(false); } // a ^ a = 0

                let mut apply_symmetric = |a: &Box<BoolExpr>, b: &Box<BoolExpr>| -> Option<BoolExpr> {

                    // Rule: a ^ (b ^ (a | b)) => a & b
                    if let BoolExpr::Xor(xor_l, xor_r) = b.as_ref() {
                        // We need the other operand of OUTER xor to match 'a' inside 'a|b'
                        let check_target = |target_b: &Box<BoolExpr>, potential_or: &Box<BoolExpr>| {
                            if let BoolExpr::Or(o_l, o_r) = potential_or.as_ref() {
                                // Or(a, b) must contain 'a' AND 'target_b'
                                return (o_l == a && o_r == target_b) || (o_r == a && o_l == target_b);
                            }
                            false
                        };
                        if check_target(xor_l, xor_r) { return Some(BoolExpr::And(a.clone(), xor_l.clone()).simplify()); }
                        if check_target(xor_r, xor_l) { return Some(BoolExpr::And(a.clone(), xor_r.clone()).simplify()); }
                    }

                    // Rule: (a ^ b) ^ b => a
                    if let BoolExpr::Xor(xor_l, xor_r) = b.as_ref() {
                        if xor_l == a { return Some(*xor_r.clone()); }
                        if xor_r == a { return Some(*xor_l.clone()); }
                    }

                    // Rule: a ^ (~a & b) => a | b
                    if let BoolExpr::And(and_l, and_r) = b.as_ref() {
                        // Check if one side is ~a
                        let check_comp = |target: &Box<BoolExpr>| {
                            if let BoolExpr::Not(inner) = target.as_ref() { return inner == a; }
                            false
                        };
                        if check_comp(and_l) { return Some(BoolExpr::Or(a.clone(), and_r.clone()).simplify()); }
                        if check_comp(and_r) { return Some(BoolExpr::Or(a.clone(), and_l.clone()).simplify()); }
                    }

                    // Rule: (a | b) ^ ~a => a | ~b
                    if let BoolExpr::Or(or_l, or_r) = a.as_ref() {
                        // Check if 'b' is the complement of one of the Or operands
                        if check_complement(b, or_l) {
                            // Formula: a | ~b.
                            // Return: or_l | Not(or_r)  (Wait, strictly: ~b | a)
                            return Some(BoolExpr::Or(b.clone(), Box::new(BoolExpr::Not(or_r.clone()))).simplify());
                        }

                        if check_complement(b, or_r) {
                            // Result: ~a | b
                            return Some(BoolExpr::Or(b.clone(), Box::new(BoolExpr::Not(or_l.clone()))).simplify());
                        }
                    }

                    None
                };

                if let Some(res) = apply_symmetric(&left, &right) { return res; }
                if let Some(res) = apply_symmetric(&right, &left) { return res; }

                if left.to_string() > right.to_string() { return BoolExpr::Xor(right, left); }
                BoolExpr::Xor(left, right)
            },

            _ => simplified_self,
        }
    }
}



fn main() {
    let mut count = 0;
    let data = fs::read_to_string("./data.txt").unwrap();
    let data = data.lines().collect::<Vec<_>>();
    for line in data {
        let (input, output) = line.split_once("=>").unwrap();

        if output.contains("-") || input.contains("-"){
            continue;
        }
        let input = input.trim();
        let output = output.trim();
        let ast = bool_parser::expr(&input).unwrap();
        let expected_ast = bool_parser::expr(&output).unwrap();
        let ast_output = ast.simplify();
        if (expected_ast != ast_output){
            println!("Warning didnt match:\n\tInput:{} Expected: {} Got: {}",input, expected_ast, ast_output);
            count+=1;
        }
    }

    println!("{} didnt match", count);
}

fn check_complement(a: &BoolExpr, b: &BoolExpr) -> bool {
    match (a, b) {
        (BoolExpr::Not(inner), other) => inner.as_ref() == other,
        (other, BoolExpr::Not(inner)) => inner.as_ref() == other,
        _ => false,
    }
}
