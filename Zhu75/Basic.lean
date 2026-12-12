import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
namespace Zhu75

abbrev V := Fin 35
abbrev Edge := {p : V × V // p.1 < p.2}
abbrev Poly := MvPolynomial Edge ℂ
def red (i : V) : Bool := decide (i.val < 14)
def size {n : ℕ} (a : V → Fin n) (k : Fin n) : ℕ :=
  ∑ i, if a i = k then 1 else 0
def count {n : ℕ} (a : V → Fin n) (k : Fin n) : ℕ :=
  ∑ i, if red i = true ∧ a i = k then 1 else 0
def balanced {n : ℕ} (b : ℕ) (a : V → Fin n) : Prop := ∀ k, size a k = b
def point {n : ℕ} (a : V → Fin n) (e : Edge) : ℂ :=
  if a e.val.1 = a e.val.2 then 1 else 0
def locus (n b : ℕ) : Set (Edge → ℂ) :=
  {x | ∃ a : V → Fin n, balanced b a ∧ point a = x}

def powers {n : ℕ} (a : V → Fin n) (j : ℕ) : ℂ :=
  ∑ k, (count a k : ℂ) ^ (j+1)
def word {n : ℕ} (a : V → Fin n) (l : List ℕ) : ℂ :=
  (l.map (powers a)).prod

def mv (l : List ℕ) (j : ℕ) : ℕ := (l.map (· ^ (j+1))).sum
def mon (l js : List ℕ) : ℕ := (js.map (mv l)).prod
def score (c : List (ℤ × List ℕ)) (l : List ℕ) : ℤ :=
  (c.map fun e => e.1 * (mon l e.2 : ℤ)).sum

end Zhu75
