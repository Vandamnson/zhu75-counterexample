import Zhu75.Graded
import Zhu75.Polynomials
import Zhu75.Separation
import Zhu75.Short
import Zhu75.Partitions

/-!
# A counterexample to Hai Zhu, *Plethysm and orbit harmonics*, Conjecture 3.2

In Zhu's order the parameters are (7,5). The left locus consists of partitions
of 35 labels into seven blocks of five. The right locus has five blocks of
seven. Coordinates are indexed by strictly increasing pairs of labels.
-/
open MvPolynomial
noncomputable section
namespace Zhu75

theorem no_lower (q : Poly) (hq : q.totalDegree < 9) :
    ¬ ∀ x ∈ locus 5 7, eval x (witness coeffs) = eval x q := by
  intro h
  apply obstruction
  apply descent q 8 (by omega) (fun l => (score coeffs l : ℂ))
  intro a
  rw [← h (point a.val) ⟨a.val, a.property, rfl⟩, witness_eval]

theorem degree_nine : (witness coeffs).totalDegree = 9 := by
  exact (witness_degree coeffs 9 coeffs_cost).eq_or_lt.resolve_right
    (fun h => no_lower (witness coeffs) h (fun _ _ => rfl))

/-- The counterexample is the degree-nine homogeneous component of a
specific polynomial with 44 integer coefficients. -/
def separator : Poly := homogeneousComponent 9 (witness coeffs)

theorem separator_mem : separator ∈ grI (locus 7 5) := by
  exact Ideal.subset_span ⟨witness coeffs, vanishes, by rw [degree_nine]; rfl⟩

/-- The target admits no lower-degree representative of the witness. -/
theorem separator_not_mem : separator ∉ grI (locus 5 7) := by
  intro h
  have hle : (witness coeffs).totalDegree ≤ 9 := degree_nine.le
  obtain ⟨q, hq, hqX, he⟩ := component_lift h 9
  rw [separator, homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous 9 _)] at he
  apply no_lower (witness coeffs - q) (degree_sub_lt (by decide) hle hq he)
  intro x hx
  rw [map_sub, hqX x hx, sub_zero]

/-- The two-term relation is itself a separating homogeneous polynomial. -/
theorem explicit_counterexample :
    relation ∈ grI (locus 7 5) ∧ relation ∉ grI (locus 5 7) := by
  have hs : separator = C (4536 : ℂ) * relation := short_form
  constructor
  · have h := (grI (locus 7 5)).mul_mem_left (C ((4536 : ℂ)⁻¹)) separator_mem
    rw [hs, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num : (4536 : ℂ) ≠ 0),
      map_one, one_mul] at h
    exact h
  · intro h
    apply separator_not_mem
    rw [hs]
    exact (grI (locus 5 7)).mul_mem_left _ h

theorem relation_degree : relation.totalDegree = 9 := by
  have hh : relation.IsHomogeneous 9 := homogeneousComponent_isHomogeneous 9 _
  apply hh.totalDegree
  intro he
  apply explicit_counterexample.2
  rw [he]
  exact (grI (locus 5 7)).zero_mem

/-- The exact negation of the proposed inclusion at (a,b)=(7,5). -/
theorem counterexample : ¬ grI (locus 7 5) ≤ grI (locus 5 7) :=
  fun h => separator_not_mem (h separator_mem)

/-- The same statement for unordered partitions, with no chosen numbering
or count of the blocks. Only class sizes are specified. -/
theorem unordered_counterexample :
    relation ∈ grI (uniform 5) ∧ relation ∉ grI (uniform 7) := by
  rw [uniform_eq 7 5 (by decide) (by decide), uniform_eq 5 7 (by decide) (by decide)]
  exact explicit_counterexample

end Zhu75
