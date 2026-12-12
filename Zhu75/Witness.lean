import Zhu75.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Realizing the power sums by stars in the edge-coordinate polynomial ring.
An exponent j+1 needs only j edges since the central label is summed as well. -/

open Finset MvPolynomial
noncomputable section
namespace Zhu75

/-- Same-block indicator with a constant diagonal. -/
def pairIndicator (u v : V) : Poly :=
  if h : u < v then X ⟨(u,v), h⟩
  else if h' : v < u then X ⟨(v,u), h'⟩
  else 1

def redStar (u : V) : Poly :=
  ∑ v : V, if red v then pairIndicator u v else 0

def powerPoly (j : ℕ) : Poly :=
  ∑ u : V, if red u then (redStar u)^j else 0

def wordPoly (js : List ℕ) : Poly :=
  (js.map powerPoly).prod

def witness (c : List (ℤ × List ℕ)) : Poly :=
  (c.map fun e => C (e.1 : ℂ) * wordPoly e.2).sum

private theorem pairIndicator_degree (u v : V) :
    (pairIndicator u v).totalDegree ≤ 1 := by
  unfold pairIndicator
  split
  · exact (totalDegree_X _).le
  split
  · exact (totalDegree_X _).le
  simp

private theorem redStar_degree (u : V) : (redStar u).totalDegree ≤ 1 := by
  unfold redStar
  refine totalDegree_finsetSum_le fun v _ => ?_
  split
  · exact pairIndicator_degree u v
  simp

private theorem powerPoly_degree (j : ℕ) : (powerPoly j).totalDegree ≤ j := by
  unfold powerPoly
  refine totalDegree_finsetSum_le fun u _ => ?_
  split
  · exact (totalDegree_pow _ j).trans
      ((Nat.mul_le_mul_left j (redStar_degree u)).trans (Nat.mul_one j).le)
  simp

private theorem wordPoly_degree (js : List ℕ) : (wordPoly js).totalDegree ≤ js.sum := by
  induction js with
  | nil => simp [wordPoly]
  | cons j js ih =>
    change (powerPoly j * wordPoly js).totalDegree ≤ j + js.sum
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (powerPoly_degree j) ih)

theorem witness_degree (c : List (ℤ × List ℕ)) (d : ℕ)
    (hc : ∀ e ∈ c, e.2.sum ≤ d) : (witness c).totalDegree ≤ d := by
  induction c with
  | nil => simp [witness]
  | cons e c ih =>
    change (C (e.1 : ℂ) * wordPoly e.2 + witness c).totalDegree ≤ d
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (wordPoly_degree e.2).trans (hc e (by simp))
    · exact ih fun t ht => hc t (List.mem_cons_of_mem _ ht)

variable {n : ℕ} (a : V → Fin n)

private theorem pairIndicator_eval (u v : V) :
    eval (point a) (pairIndicator u v) = if a v = a u then 1 else 0 := by
  unfold pairIndicator
  split
  · simp [point, eq_comm]
  split
  · simp [point]
  next h h' =>
    have he : u = v := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
    simp [he]

private theorem redStar_eval (u : V) :
    eval (point a) (redStar u) = (count a (a u) : ℂ) := by
  simp only [redStar, map_sum, count, Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  cases red v <;> simp [pairIndicator_eval]

private theorem powerPoly_eval (j : ℕ) :
    eval (point a) (powerPoly j) = powers a j := by
  have h : ∀ k, (count a k : ℂ) =
      ∑ u : V, if red u = true ∧ a u = k then (1 : ℂ) else 0 := by
    intro k
    simp [count]
  calc
    eval (point a) (powerPoly j)
        = ∑ u : V, if red u then (count a (a u) : ℂ)^j else 0 := by
            rw [powerPoly, map_sum]
            refine sum_congr rfl fun u _ => ?_
            cases red u <;> simp [redStar_eval]
    _ = ∑ k : Fin n, (count a k : ℂ) * (count a k : ℂ)^j := by
            conv_rhs =>
              arg 2
              ext k
              lhs
              rw [h k]
            simp only [sum_mul, ite_mul, one_mul, zero_mul]
            rw [sum_comm (s := (univ : Finset (Fin n)))]
            refine sum_congr rfl fun u _ => ?_
            cases red u <;> simp
    _ = powers a j := by simp only [powers, pow_succ']

private theorem powers_eq_mv (j : ℕ) :
    powers a j = (mv (List.ofFn (count a)) j : ℂ) := by
  simp [powers, mv, List.map_ofFn, List.sum_ofFn, Function.comp_def]

theorem word_eq (js : List ℕ) :
    word a js = (mon (List.ofFn (count a)) js : ℂ) := by
  induction js with
  | nil => simp [word, mon]
  | cons j js ih =>
    change powers a j * word a js =
      ((mv (List.ofFn (count a)) j * mon (List.ofFn (count a)) js : ℕ) : ℂ)
    rw [ih, powers_eq_mv, Nat.cast_mul]

private theorem wordPoly_eval (js : List ℕ) :
    eval (point a) (wordPoly js) = word a js := by
  induction js with
  | nil => simp [wordPoly, word]
  | cons j js ih =>
    change eval (point a) (powerPoly j * wordPoly js) = powers a j * word a js
    rw [map_mul, powerPoly_eval, ih]

theorem witness_eval {n : ℕ} (c : List (ℤ × List ℕ)) (a : V → Fin n) :
    MvPolynomial.eval (point a) (witness c) = (score c (List.ofFn (count a)) : ℂ) := by
  induction c with
  | nil => simp [witness, score]
  | cons e c ih =>
    change eval (point a) (C (e.1 : ℂ) * wordPoly e.2 + witness c) =
      ((e.1 * (mon (List.ofFn (count a)) e.2 : ℤ) + score c (List.ofFn (count a)) : ℤ) : ℂ)
    rw [map_add, map_mul, eval_C, wordPoly_eval, word_eq, ih]
    simp

end Zhu75
