import Zhu75.Graphs

/-! Inclusion-exclusion for distinct images. No degree is spent on identifying
vertices required to have the same image. -/
open Finset Function
noncomputable section
namespace Zhu75

def avoids (ds : Graph) (f : Maps) : Prop := ∀ e ∈ ds, f e.1 ≠ f e.2
instance (ds : Graph) (f : Maps) : Decidable (avoids ds f) := by
  unfold avoids
  infer_instance

def restricted (ds es : Graph) (a : A) (f : Maps) : ℂ :=
  if avoids ds f then edges es (a.val ∘ f) else 0

theorem restricted_rename (ds es : Graph) (u : Maps) (a : A) (f : Maps) :
    restricted (rename u ds) (rename u es) a f = restricted ds es a (f ∘ u) := by
  have h : avoids (rename u ds) f ↔ avoids ds (f ∘ u) := by
    constructor
    · intro ha e he
      exact ha (u e.1, u e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)
    · intro ha e he
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
      exact ha r hr
  simp only [restricted, h, edges_rename, comp_assoc]

theorem equal_average (i j : V) (h : j ≠ i) (g : Maps → ℂ) :
    mass i * av (fun f => if f i = f j then g f else 0) =
      av (fun f => if red j = red i then g (f ∘ collapse i j) else 0) := by
  apply av_update
  intro f hf
  rw [sum_eq_single (f j)]
  · simp only [update_self, update_of_ne h, ite_true, hf j, collapse_eq]
  · intro y _ hy
    simp only [update_self, update_of_ne h, hy, ite_false, ite_self]
  · simp

theorem restricted_good (ds es : Graph) :
    Good es.length (fun a => av (restricted ds es a)) := by
  match ds with
  | [] =>
    have h : ∀ a, restricted [] es a = base es [] a := by
      intro a; funext f; simp [restricted, avoids, base, tagged]
    simpa only [h, List.length_nil, add_zero] using base_good es []
  | (i,j) :: ds =>
    by_cases hi : j = i
    · subst j
      simpa [av, restricted, avoids] using Good.const es.length 0
    have H1 := restricted_good ds es
    have H2 : Good es.length (fun a =>
        av (fun f => if f i = f j then restricted ds es a f else 0)) := by
      apply Good.unscale (mass_ne i)
      simp only [equal_average i j hi]
      by_cases hc : red j = red i
      · have hrec := restricted_good (rename (collapse i j) ds) (rename (collapse i j) es)
        have H : ∀ a, restricted (rename (collapse i j) ds) (rename (collapse i j) es) a =
            (fun f => restricted ds es a (f ∘ collapse i j)) :=
          fun a => funext (restricted_rename _ _ _ a)
        simpa only [hc, ite_true, H, rename_length] using hrec
      · simpa [hc, av] using Good.const es.length 0
    have E : ∀ a, restricted ((i,j) :: ds) es a = fun f =>
        restricted ds es a f - (if f i = f j then restricted ds es a f else 0) := by
      intro a
      funext f
      by_cases h : f i = f j <;> simp [restricted, avoids, h]
    simp only [E, av_sub]
    exact H1.sub H2
termination_by ds.length
decreasing_by all_goals simp

def allPairs : Graph := (univ.filter (fun e : V × V => e.1 ≠ e.2)).toList

theorem avoids_all (f : Maps) : avoids allPairs f ↔ Injective f := by
  simp only [avoids, allPairs, mem_toList, mem_filter, mem_univ, true_and, Prod.forall]
  exact ⟨fun h i j e => Classical.byContradiction fun hne => h i j hne e,
    fun h _ _ hne he => hne (h he)⟩

open scoped Classical

def permSum (g : Maps → ℂ) := av (fun f => if Injective f then g f else 0)

theorem permSum_good (es : Graph) :
    Good es.length (fun a => permSum (fun f => edges es (a.val ∘ f))) := by
  have h : ∀ a : A, restricted allPairs es a =
      fun f => if Injective f then edges es (a.val ∘ f) else 0 := by
    intro a; funext f; simp only [restricted, avoids_all]
  simpa only [permSum, h] using restricted_good allPairs es

end Zhu75
