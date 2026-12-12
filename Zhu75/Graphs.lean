import Zhu75.Moments

/-! Averaging a graph of equality constraints. We first sum over arbitrary
color-preserving functions. Deleting one edge amounts to a contraction and
at most one extra vertex weight. Inequality constraints are handled last. -/
open Finset Function
noncomputable section
namespace Zhu75

abbrev Graph := List (V × V)

def edges (es : Graph) (s : V → Fin 5) : ℂ :=
  (es.map fun e => if s e.1 = s e.2 then (1 : ℂ) else 0).prod

def rename (u : Maps) (es : Graph) : Graph :=
  es.map (fun e => (u e.1, u e.2))

@[simp] theorem rename_length (u : Maps) (es : Graph) :
    (rename u es).length = es.length := by simp [rename]

theorem edges_rename (u : Maps) (es : Graph) (s : V → Fin 5) :
    edges (rename u es) s = edges es (s ∘ u) := by
  simp only [edges, rename, List.map_map, comp_def]

theorem tagged_rename (u : Maps) (t : List V) (a : A) (s : V → Fin 5) :
    tagged a (t.map u) s = tagged a t (s ∘ u) := by
  simp only [tagged, List.map_map, comp_def]

def collapse (i j : V) : Maps := fun v => if v = i then j else v

theorem collapse_eq {α : Type} (s : V → α) (i j : V) :
    update s i (s j) = s ∘ collapse i j := by
  funext v
  by_cases h : v = i <;> simp [collapse, h]

def base (es : Graph) (t : List V) (a : A) (f : Maps) :=
  edges es (a.val ∘ f) * tagged a t (a.val ∘ f)

theorem contract (es : Graph) (t : List V) (a : A) (i j : V) (h : j ≠ i) :
    mass i * av (base ((i, j) :: es) t a) =
    av (fun f => blockMass i a (a.val (f j)) *
      base (rename (collapse i j) es) (t.map (collapse i j)) a f) := by
  apply av_update
  intro f _
  rw [blockMass, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  have H : ∀ s, edges ((i,j) :: es) s =
      (if s i = s j then 1 else 0) * edges es s := fun s => rfl
  simp only [base, H, comp_apply, update_self, update_of_ne h, edges_rename, tagged_rename]
  by_cases hy : a.val y = a.val (f j)
  · have he : a.val ∘ update f i y = (a.val ∘ f) ∘ collapse i j := by
      rw [comp_update, hy]
      exact collapse_eq _ _ _
    rw [he]
    by_cases hr : red y = red i <;> simp [hy, hr]
  · simp [hy]

theorem Good.unscale {d : ℕ} {f : A → ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : Good d (fun a => c * f a)) : Good d f := by
  simpa only [inv_mul_cancel_left₀ hc] using h.scale c⁻¹

theorem base_good (es : Graph) (t : List V) :
    Good (es.length + t.length) (fun a => av (base es t a)) := by
    match es with
    | [] =>
      have H : ∀ a : A, base [] t a = fun f => tagged a t (a.val ∘ f) := by
        intro a; funext f; simp [base, edges]
      simp only [H, List.length_nil, zero_add]
      exact tagged_good t
    | (i,j) :: es =>
      by_cases h : j = i
      · subst j
        have hrec := base_good es t
        have E : ∀ a, base ((i,i) :: es) t a = base es t a := by
          intro a; funext f; simp [base, edges]
        simp only [E]
        exact hrec.mono (by simp)
      · let u := collapse i j
        have h0 := base_good (rename u es) (t.map u)
        have h1 := base_good (rename u es) (j :: t.map u)
        have H0 : Good (((i,j) :: es).length + t.length)
            (fun a => av (base (rename u es) (t.map u) a)) := h0.mono (by simp)
        have H1 : Good (((i,j) :: es).length + t.length)
            (fun a => av (fun f => z a (a.val (f j)) * base (rename u es) (t.map u) a f)) := by
          have E : ∀ a f, base (rename u es) (j :: t.map u) a f =
              z a (a.val (f j)) * base (rename u es) (t.map u) a f := by
            intro a f
            simp only [base, tagged, List.map_cons, List.prod_cons, comp_apply]
            exact mul_left_comm _ _ _
          have E' : ∀ a, base (rename u es) (j :: t.map u) a =
              fun f => z a (a.val (f j)) * base (rename u es) (t.map u) a f := fun a => funext (E a)
          simp only [E'] at h1
          exact h1.mono (by simp; omega)
        apply Good.unscale (mass_ne i)
        simp only [contract es t _ i j h, blockMass_eq]
        cases hi : red i with
        | true => exact H1
        | false =>
          simp only [Bool.false_eq_true, ite_false, sub_mul, av_sub, av_scale]
          exact (H0.scale 7).sub H1
termination_by es.length
decreasing_by all_goals simp

end Zhu75
