import Zhu75.Good
import Zhu75.Witness
import Zhu75.Profile
import Zhu75.Certificate

/-! The dual certificate acts on actual balanced partitions. -/
noncomputable section
namespace Zhu75
open MvPolynomial

abbrev Entry := ℤ × List ℕ

theorem samples : ∃ s : Entry → A, ∀ e ∈ dual, List.ofFn (count (s e).val) = e.2 := by
  classical
  have h : ∀ e : Entry, ∃ a : A, e ∈ dual → List.ofFn (count a.val) = e.2 := by
    intro e
    by_cases he : e ∈ dual
    · obtain ⟨hl, hs, hc⟩ := dual_bound e he
      obtain ⟨a, hb, ha⟩ := realize e.2 hl hs hc
      exact ⟨⟨a, hb⟩, fun _ => ha⟩
    · obtain ⟨a, hb, _⟩ := realize [0,0,0,7,7] rfl rfl (by decide)
      exact ⟨⟨a, hb⟩, fun he' => (he he').elim⟩
  exact Classical.axiomOfChoice h

def test (s : Entry → A) (g : A → ℂ) : ℂ :=
  (dual.map fun e => (e.1 : ℂ) * g (s e)).sum

theorem test_calc (s : Entry → A)
    (hs : ∀ e ∈ dual, List.ofFn (count (s e).val) = e.2) (F : List ℕ → ℤ) :
    test s (fun a => (F (List.ofFn (count a.val)) : ℂ)) =
    ((dual.map fun e => e.1 * F e.2).sum : ℤ) := by
  rw [test, Int.cast_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply, hs _ he, Int.cast_mul]

theorem test_zero (s : Entry → A)
    (hs : ∀ e ∈ dual, List.ofFn (count (s e).val) = e.2)
    (g : A → ℂ) (hg : Good 8 g) : test s g = 0 := by
  induction hg with
  | atom js h =>
    have H := test_calc s hs (fun l => (mon l js : ℤ))
    rw [annihilate js h] at H
    simpa only [word_eq, Int.cast_natCast, Int.cast_zero] using H
  | @add g h _ _ ih ik =>
    have E : test s (fun a => g a + h a) = test s g + test s h := by
      simp only [test, mul_add, List.sum_map_add]
    rw [E, ih, ik, add_zero]
  | @scale c g _ ih =>
    have E : test s (fun a => c * g a) = c * test s g := by
      unfold test
      rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro e _
      exact mul_left_comm _ _ _
    rw [E, ih, mul_zero]

theorem obstruction : ¬ Good 8 (fun a => (score coeffs (List.ofFn (count a.val)) : ℂ)) := by
  obtain ⟨s, hs⟩ := samples
  intro hg
  have he := test_zero s hs _ hg
  rw [test_calc s hs (score coeffs)] at he
  exact pairing (Int.cast_eq_zero.mp he)

theorem vanishes : ∀ y ∈ locus 7 5, eval y (witness coeffs) = 0 := by
  rintro _ ⟨a, hb, rfl⟩
  rw [witness_eval, score_zero _ (by simp) (profile_sum a) (profile_cap a hb), Int.cast_zero]

end Zhu75
