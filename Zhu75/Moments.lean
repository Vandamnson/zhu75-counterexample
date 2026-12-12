import Zhu75.Good
import Zhu75.Measure
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The color-preserving sum of a product of vertex weights is a product of
one-vertex sums. A vertex repeated e times costs at most e. -/
open Finset
noncomputable section
namespace Zhu75

def z (a : A) (k : Fin 5) : ℂ := (count a.val k : ℂ)
def blockMass (i : V) (a : A) (k : Fin 5) : ℂ :=
  ∑ y : V, if red y = red i ∧ a.val y = k then 1 else 0

theorem blockMass_eq (i : V) (a : A) (k : Fin 5) :
    blockMass i a k = if red i then z a k else 7 - z a k := by
  have hz : z a k = ∑ y : V, if red y = true ∧ a.val y = k then (1:ℂ) else 0 := by
    simp [z, count]
  rw [hz]
  cases hi : red i with
  | true => simp [blockMass, hi]
  | false =>
    rw [ite_eq_right (by decide), eq_sub_iff_add_eq]
    have ht : (∑ y : V, if a.val y = k then (1:ℂ) else 0) = 7 := by
      have h := congrArg (Nat.cast : ℕ → ℂ) (a.property k)
      simpa [size, Nat.cast_sum, Nat.cast_ite] using h
    rw [← ht, blockMass, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    cases red y <;> simp [hi]

theorem vertex_moment (i : V) (e : ℕ) (a : A) :
    (∑ y : V, if red y = red i then z a (a.val y) ^ e else 0) =
    ∑ k : Fin 5, blockMass i a k * (z a k ^ e) := by
  simp only [blockMass, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm (s := (univ : Finset (Fin 5)))]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : red y = red i <;> simp [h]

theorem vertex_good (i : V) (e : ℕ) :
    Good e (fun a => ∑ y : V, if red y = red i then z a (a.val y) ^ e else 0) := by
  have hp : Good e (fun a => ∑ k, z a k ^ (e + 1)) := by
    simpa only [word, List.map_singleton, List.prod_singleton, powers, z] using
      Good.atom (d := e) [e] (by simp)
  have hq : Good e (fun a => ∑ k, z a k ^ e) := by
    cases e with
    | zero => simpa using Good.const 0 ((Fintype.card (Fin 5) : ℕ) : ℂ)
    | succ j =>
      simpa only [word, List.map_singleton, List.prod_singleton, powers, z] using
        Good.atom (d := j + 1) [j] (by simp)
  simp only [vertex_moment, blockMass_eq]
  cases hi : red i with
  | true => simpa only [pow_succ', ite_true] using hp
  | false =>
    simpa only [Bool.false_eq_true, ite_false, sub_mul, sum_sub_distrib, ← mul_sum, pow_succ']
      using (hq.scale 7).sub hp

def tagged (a : A) (t : List V) (s : V → Fin 5) : ℂ :=
  (t.map (fun v => z a (s v))).prod

theorem tagged_eq (a : A) (t : List V) (s : V → Fin 5) :
    tagged a t s = ∏ i : V, z a (s i) ^ t.count i := by
  induction t with
  | nil => simp [tagged]
  | cons j t ih =>
    change z a (s j) * tagged a t s = _
    rw [ih]
    simp only [List.count_cons, beq_iff_eq, pow_add, prod_mul_distrib]
    have H : (∏ i : V, z a (s i) ^ (if j = i then 1 else 0 : ℕ)) = z a (s j) := by
      simp
    rw [H, mul_comm]

theorem total_tags (t : List V) : (∑ i : V, t.count i) = t.length := by
  induction t with
  | nil => simp
  | cons j t ih => simp [List.count_cons, sum_add_distrib, ih]

theorem tagged_good (t : List V) :
    Good t.length (fun a => av (fun f => tagged a t (a.val ∘ f))) := by
  have hg := Good.prod (univ : Finset V) (fun i => t.count i)
    (fun i (a : A) => ∑ y : V, if red y = red i then z a (a.val y) ^ t.count i else 0)
    (fun i _ => vertex_good i _)
  rw [total_tags] at hg
  convert hg using 1
  funext a
  rw [Fintype.prod_sum (κ := fun _ : V => V)
    (fun i y => if red y = red i then z a (a.val y) ^ t.count i else 0)]
  unfold av
  refine sum_congr rfl fun f _ => ?_
  simp only [Fintype.prod_ite_zero, tagged_eq, Ok, Function.comp_apply]
  by_cases h : ∀ i, red (f i) = red i <;> simp only [h, ite_false]

end Zhu75
