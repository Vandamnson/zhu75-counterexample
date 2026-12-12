import Zhu75.Basic

/-! Resampling one label in a color-preserving random function. -/
noncomputable section
namespace Zhu75
open Finset Function

abbrev Maps := V → V
def Ok (f : Maps) := ∀ i, red (f i) = red i
instance (f : Maps) : Decidable (Ok f) := by unfold Ok; infer_instance

def av (g : Maps → ℂ) : ℂ := ∑ f, if Ok f then g f else 0
def mass (i : V) : ℂ := ∑ y : V, if red y = red i then (1:ℂ) else 0

theorem mass_ne (i : V) : mass i ≠ 0 := by
  have h : 0 < (univ.filter (fun y : V => red y = red i)).card :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  rw [mass, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_ne_zero.mpr h.ne'

def swapAt (i : V) : Equiv.Perm (Maps × V) where
  toFun p := (update p.1 i p.2, p.1 i)
  invFun p := (update p.1 i p.2, p.1 i)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem ok_update (f : Maps) (i y : V) :
    (Ok f ∧ red y = red i) ↔ (Ok (update f i y) ∧ red (f i) = red i) := by
  constructor
  · rintro ⟨hf, hy⟩
    refine ⟨fun j => ?_, hf _⟩
    by_cases h : j = i
    · subst j; simpa using hy
    · rw [update_of_ne h, hf j]
  · rintro ⟨hf, hi⟩
    refine ⟨fun j => ?_, by simpa using hf i⟩
    by_cases h : j = i
    · subst j; exact hi
    · simpa [update_of_ne h] using hf j

theorem av_update (i : V) (g h : Maps → ℂ)
    (H : ∀ f, Ok f → (∑ y : V, if red y = red i then g (update f i y) else 0) = h f) :
    mass i * av g = av h := by
  let G (p : Maps × V) := if Ok p.1 ∧ red p.2 = red i then g p.1 else 0
  let H' (p : Maps × V) := if Ok p.1 ∧ red p.2 = red i then g (update p.1 i p.2) else 0
  have hs : (∑ p, G p) = ∑ p, H' p := by
    refine Fintype.sum_equiv (swapAt i) G H' ?_
    rintro ⟨f, y⟩
    change (if Ok f ∧ red y = red i then g f else 0) =
      (if Ok (update f i y) ∧ red (f i) = red i then g (update (update f i y) i (f i)) else 0)
    simp only [← ok_update f i y, update_idem, update_eq_self]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hs
  calc
    _ = ∑ f : Maps, ∑ y : V, G (f, y) := by
      rw [av, mul_sum]
      refine sum_congr rfl fun f _ => ?_
      by_cases hf : Ok f
      · simp only [G, hf, mass, true_and, ite_true, sum_mul, ite_mul, one_mul, zero_mul]
      · simp [G, hf]
    _ = _ := hs
    _ = av h := by
      refine sum_congr rfl fun f _ => ?_
      by_cases hf : Ok f
      · simpa [H', hf] using H f hf
      · simp [H', hf]

theorem av_sub (g h : Maps → ℂ) :
    av (fun f => g f - h f) = av g - av h := by
  unfold av
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun f _ => ?_
  split <;> simp

theorem av_scale (c : ℂ) (g : Maps → ℂ) :
    av (fun f => c * g f) = c * av g := by
  simp [av, mul_sum, mul_ite]
end Zhu75
