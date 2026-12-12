import Zhu75.Distinct

/-! Bounded degree polynomials reduce after averaging to the same bounded
filtration in the block moments, even when edges have repeated endpoints. -/
open Finset MvPolynomial
open Function (Injective injective_id)
open scoped Classical
noncomputable section
namespace Zhu75

def groupSet : Finset Maps := univ.filter (fun f => Ok f ∧ Injective f)

theorem mem_groupSet (f : Maps) : f ∈ groupSet ↔ Ok f ∧ Injective f := by
  simp only [groupSet, mem_filter, mem_univ, true_and]

theorem sum_group (g : Maps → ℂ) : (∑ f ∈ groupSet, g f) = permSum g := by
  rw [groupSet, sum_filter]
  unfold permSum av
  refine sum_congr rfl fun f _ => ?_
  by_cases h : Ok f <;> simp [h]

private theorem realize_edges (m : Edge →₀ ℕ) (l : List Edge) :
    ∃ es : Graph, es.length = (l.map m).sum ∧
      ∀ s : V → Fin 5, edges es s = (l.map fun e => point s e ^ m e).prod := by
  induction l with
  | nil => exact ⟨[], rfl, fun _ => rfl⟩
  | cons e l ih =>
    obtain ⟨es,hlen,heval⟩ := ih
    refine ⟨List.replicate (m e) e.val ++ es, by simp [hlen], ?_⟩
    intro s
    rw [List.map_cons, List.prod_cons, ← heval]
    simp only [edges, List.map_append, List.map_replicate, List.prod_append,
      List.prod_replicate, point]

theorem monomial_good (m : Edge →₀ ℕ) (c : ℂ) :
    Good (m.sum fun _ e => e) (fun a => ∑ f ∈ groupSet,
      eval (point (a.val ∘ f)) (monomial m c)) := by
  obtain ⟨es, hl, he⟩ := realize_edges m m.support.toList
  rw [sum_map_toList] at hl
  have hm : ∀ s : V → Fin 5, eval (point s) (monomial m c) = c * edges es s := by
    intro s
    rw [eval_monomial, he, prod_map_toList]
    rfl
  change Good (∑ i ∈ m.support, m i) _
  rw [← hl]
  simp only [hm, ← mul_sum, sum_group]
  exact (permSum_good es).scale c

theorem polynomial_good (p : Poly) (d : ℕ) (hd : p.totalDegree ≤ d) :
    Good d (fun a => ∑ f ∈ groupSet, eval (point (a.val ∘ f)) p) := by
  have h := Good.sum p.support
    (fun m (a : A) => ∑ f ∈ groupSet, eval (point (a.val ∘ f)) (monomial m (p.coeff m)))
    (fun m hm => (monomial_good m (p.coeff m)).mono ((le_totalDegree hm).trans hd))
  convert h using 1
  funext a
  rw [sum_comm (s := p.support)]
  conv_lhs => arg 2; ext; rw [p.as_sum, map_sum]

theorem relabel (a : A) (f : Maps) (hf : Ok f ∧ Injective f) :
    balanced 7 (a.val ∘ f) ∧ count (a.val ∘ f) = count a.val := by
  obtain ⟨hc, hinj⟩ := hf
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  constructor
  · intro k
    refine Eq.trans ?_ (a.property k)
    exact Fintype.sum_equiv e (fun i => if (a.val ∘ f) i = k then 1 else 0)
      (fun i => if a.val i = k then 1 else 0) (fun i => rfl)
  · funext k
    unfold count
    refine Fintype.sum_equiv e _ _ ?_
    intro i
    change (if red i = true ∧ a.val (f i) = k then 1 else 0) =
      if red (f i) = true ∧ a.val (f i) = k then 1 else 0
    rw [hc]

/-- Any invariant function of the profile represented by an edge polynomial of
degree at most d is a linear combination of moment products of cost at most d. -/
theorem descent (p : Poly) (d : ℕ) (hd : p.totalDegree ≤ d) (F : List ℕ → ℂ)
    (H : ∀ a : A, eval (point a.val) p = F (List.ofFn (count a.val))) :
    Good d (fun a => F (List.ofFn (count a.val))) := by
  have hg := polynomial_good p d hd
  have hmem := mem_groupSet
  generalize groupSet = S at hg hmem
  have hne : (S.card : ℂ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    exact (card_pos.mpr ⟨id, (hmem id).mpr ⟨fun _ => rfl, injective_id⟩⟩).ne'
  apply Good.unscale hne
  convert hg using 1
  funext a
  symm
  calc
    _ = ∑ _f ∈ S, F (List.ofFn (count a.val)) := by
      refine sum_congr rfl fun f hf => ?_
      obtain ⟨hb, hc⟩ := relabel a f ((hmem f).mp hf)
      exact (H ⟨a.val ∘ f, hb⟩).trans (by simp only [hc])
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end Zhu75
