import Zhu75.Graded
import Zhu75.Witness
import Zhu75.Certificate

/-! Only the last two terms of the certificate have cost nine. -/
open MvPolynomial
noncomputable section
namespace Zhu75

/-- Short form in the ambient edge ring. In terms of power sums the two
products are p₄ p₃² p₂² and p₅ p₃ p₂³, respectively. -/
def relation : Poly :=
  homogeneousComponent 9
    (C (25 : ℂ) * wordPoly [3,2,2,1,1] - C (8 : ℂ) * wordPoly [4,2,1,1,1])

private theorem witness_append (l r : List (ℤ × List ℕ)) :
    witness (l ++ r) = witness l + witness r := by simp [witness]

private theorem tail_eq :
    witness [(-36288,[4,2,1,1,1]), (113400,[3,2,2,1,1])] =
      C (4536 : ℂ) *
        (C (25 : ℂ) * wordPoly [3,2,2,1,1] - C (8 : ℂ) * wordPoly [4,2,1,1,1]) := by
  simp only [witness, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, sub_eq_add_neg,
    ← neg_mul, ← map_neg, add_comm]
  norm_num

theorem short_form : homogeneousComponent 9 (witness coeffs) = C (4536 : ℂ) * relation := by
  have h : (witness (coeffs.take 42)).totalDegree < 9 :=
    Nat.lt_succ_of_le (witness_degree _ 8 (by decide +kernel))
  have split : coeffs = coeffs.take 42 ++ [(-36288, [4,2,1,1,1]), (113400, [3,2,2,1,1])] := by
    decide +kernel
  rw [split, witness_append, map_add, homogeneousComponent_eq_zero _ _ h, zero_add,
    tail_eq, homogeneousComponent_C_mul]
  rfl

end Zhu75
