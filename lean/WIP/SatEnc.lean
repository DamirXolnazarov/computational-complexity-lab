import Mathlib
import Theorems.SatVerifier

/-! # Bit encoding of CNF formulas and the scanning checker `chk`.
Tokens (2 bits each): A=00 (unary tick), B=01 (positive literal ends), C=10 (negative literal ends),
D=11 (clause ends). literal on variable v = A^v then B/C; clause = literals then D.
`chk x w` scans the token bits once, reading the assignment `w` (w[v], false beyond |w|). -/

inductive Tok | A | B | C | D

def Tok.bits : Tok → List Bool
  | .A => [false, false]
  | .B => [false, true]
  | .C => [true, false]
  | .D => [true, true]

def encLit (l : Lit) : List Tok := List.replicate l.var Tok.A ++ [if l.pos then Tok.B else Tok.C]
def encClause (c : Clause) : List Tok := c.flatMap encLit ++ [Tok.D]
def encCNF (φ : CNF) : List Tok := φ.flatMap encClause
/-- Bit encoding of a formula. -/
def encBits (φ : CNF) : List Bool := (encCNF φ).flatMap Tok.bits

/-- Scanner: `idx` = ticks seen in the current literal, `sat` = current clause already satisfied. -/
def scan (w : List Bool) : ℕ → Bool → List Bool → Bool
  | idx, sat, false :: false :: rest => scan w (idx + 1) sat rest
  | idx, sat, false :: true :: rest => scan w 0 (sat || w.getD idx false) rest
  | idx, sat, true :: false :: rest => scan w 0 (sat || !(w.getD idx false)) rest
  | _, sat, true :: true :: rest => if sat then scan w 0 false rest else false
  | idx, sat, [] => (idx == 0) && !sat
  | _, _, [_] => false
termination_by _ _ x => x.length

/-- The checker. -/
def chk (x w : List Bool) : Bool := scan w 0 false x

/-- Semantics of one literal inside the scanner. -/
theorem scan_lit (w : List Bool) (l : Lit) (sat : Bool) (rest : List Bool) :
    scan w 0 sat ((encLit l).flatMap Tok.bits ++ rest) =
      scan w 0 (sat || l.eval (fun v => w.getD v false)) rest := by
  sorry
