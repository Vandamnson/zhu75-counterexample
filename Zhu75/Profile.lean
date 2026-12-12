import Zhu75.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn

/-! A list of five counts is realizable by a balanced assignment precisely when
it sums to fourteen and every count is at most seven. We assign the red and
blue vertices independently by equivalences with the prescribed fibers. -/
open Finset
noncomputable section
namespace Zhu75

private theorem red_card : Fintype.card {i : V // red i = true} = 14 := by
  let e : {i : V // red i = true} ≃ Fin 14 :=
    { toFun := fun i => ⟨i.val.val, by simpa [red] using i.property⟩
      invFun := fun j => ⟨⟨j.val, by omega⟩, by simp [red, j.isLt]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

private theorem count_red {n : ℕ} (a : V → Fin n) (k : Fin n) :
    count a k = ∑ i : {j : V // red j = true}, if a i.val = k then 1 else 0 := by
  rw [count, ← Fintype.sum_subtype_add_sum_subtype (fun j : V => red j = true)]
  have h : (∑ i : {j : V // ¬ red j = true},
      if red i.val = true ∧ a i.val = k then (1 : ℕ) else 0) = 0 := by
    exact sum_eq_zero fun i _ => ite_eq_right (fun e => i.property e.1)
  rw [h, add_zero]
  refine sum_congr rfl fun i _ => ?_
  simp only [i.property, true_and]

private theorem size_split {n : ℕ} (a : V → Fin n) (k : Fin n) :
    size a k = count a k +
      ∑ i : {j : V // ¬ red j = true}, if a i.val = k then 1 else 0 := by
  rw [size, ← Fintype.sum_subtype_add_sum_subtype (fun j : V => red j = true), count_red]

theorem profile_sum {n : ℕ} (a : V → Fin n) :
    (List.ofFn (count a)).sum = 14 := by
  rw [Fin.sum_ofFn]
  simp_rw [count_red]
  rw [sum_comm]
  simp [red_card]

theorem profile_cap {n b : ℕ} (a : V → Fin n) (ha : balanced b a) :
    ∀ x ∈ List.ofFn (count a), x ≤ b := by
  rw [List.forall_mem_ofFn_iff]
  intro k
  rw [← ha k, size_split]
  exact Nat.le_add_right _ _

private theorem label_count {α : Type} [Fintype α] (m : Fin 5 → ℕ)
    (e : α ≃ (Σ k, Fin (m k))) (k : Fin 5) :
    (∑ i : α, if (e i).1 = k then 1 else 0) = m k := by
  calc
    _ = ∑ p : (Σ t, Fin (m t)), if p.1 = k then (1 : ℕ) else 0 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = m k := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [hik]
      · simp

private theorem profile_fn (l : List ℕ) (n : ℕ) (h : l.length = n) :
    ∃ f : Fin n → ℕ, List.ofFn f = l := by
  subst n
  exact ⟨l.get, List.ofFn_get l⟩

theorem realize (l : List ℕ) (hlen : l.length = 5) (hsum : l.sum = 14)
    (hcap : ∀ x ∈ l, x ≤ 7) :
    ∃ a : V → Fin 5, balanced 7 a ∧ List.ofFn (count a) = l := by
  obtain ⟨m, hm⟩ := profile_fn l 5 hlen
  rw [← hm, Fin.sum_ofFn] at hsum
  rw [← hm, List.forall_mem_ofFn_iff] at hcap
  let c (k : Fin 5) := 7 - m k
  have hc (k : Fin 5) : m k + c k = 7 := Nat.add_sub_of_le (hcap k)
  have hblue : ∑ k, c k = 21 := by
    have h : (∑ k, m k) + ∑ k, c k = 35 := by
      rw [← sum_add_distrib]
      simp [hc]
    omega
  let er : {i : V // red i = true} ≃ (Σ k, Fin (m k)) :=
    Fintype.equivOfCardEq (by rw [red_card]; simp [hsum])
  let eb : {i : V // ¬ red i = true} ≃ (Σ k, Fin (c k)) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl (fun i : V => red i = true), red_card]
      simp [V, hblue])
  let a (i : V) := if h : red i = true then (er ⟨i,h⟩).1 else (eb ⟨i,h⟩).1
  have hr (i : {j : V // red j = true}) : a i.val = (er i).1 := by
    simp only [a, dite_eq_left i.property]
  have hb (i : {j : V // ¬ red j = true}) : a i.val = (eb i).1 := by
    simp only [a, dite_eq_right i.property]
  have ha : count a = m := by
    funext k
    rw [count_red]
    simp only [hr]
    exact label_count m er k
  refine ⟨a, ?_, by rw [ha, hm]⟩
  intro k
  rw [size_split, ha]
  simp only [hb]
  rw [label_count c eb k, hc]

end Zhu75
