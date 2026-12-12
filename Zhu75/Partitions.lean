import Zhu75.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Setoid.Basic

/-! An intrinsic description of the point sets, independent of block labels.
The number of classes follows from the class size and the 35-element universe. -/
open Finset
open scoped Classical
noncomputable section
namespace Zhu75

/-- Points of all equivalence relations on the labels whose classes have size b. -/
def uniform (b : ℕ) : Set (Edge → ℂ) :=
  {x | ∃ r : Setoid V,
    (∀ i : V, (univ.filter (fun j => r.r j i)).card = b) ∧
    ∀ e : Edge, x e = if r.r e.val.1 e.val.2 then 1 else 0}

theorem uniform_eq (n b : ℕ) (hb : 0 < b) (ht : n*b = 35) :
    uniform b = locus n b := by
  ext x
  constructor
  · rintro ⟨r, hs, he⟩
    let : Fintype (Quotient r) := Fintype.ofFinite _
    let q := Quotient.mk r
    have hq : ∀ i j, q i = q j ↔ r.r i j := fun _ _ => Quotient.eq
    have hc : ∀ y : Quotient r, (∑ j : V, if q j = y then 1 else 0 : ℕ) = b := by
      intro y
      obtain ⟨i, rfl⟩ := Quotient.exists_rep y
      change (∑ j : V, if q j = q i then 1 else 0 : ℕ) = b
      simp only [hq, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      exact hs i
    have hn : Fintype.card (Quotient r) = n := by
      apply Nat.eq_of_mul_eq_mul_right hb
      calc
        _ = ∑ _ : Quotient r, b := by simp
        _ = ∑ y : Quotient r, ∑ j : V, if q j = y then 1 else 0 := by simp only [hc]
        _ = n*b := by rw [sum_comm, ht]; simp [V]
    let E : Quotient r ≃ Fin n := Fintype.equivFinOfCardEq hn
    refine ⟨E ∘ q, ?_, ?_⟩
    · intro k
      obtain ⟨y, rfl⟩ := E.surjective k
      simpa only [size, Function.comp_apply, E.injective.eq_iff] using hc y
    · funext e
      rw [he]
      simp only [point, Function.comp_apply, E.injective.eq_iff, hq]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨Setoid.ker a, ?_, ?_⟩
    · intro i
      have hh := ha (a i)
      simpa [size, Setoid.ker_def] using hh
    · intro e
      simp only [point, Setoid.ker_def]

end Zhu75
