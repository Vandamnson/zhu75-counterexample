import Zhu75.Basic

/-! A filtered algebra of functions on labeled balanced partitions. -/
open Finset
noncomputable section
namespace Zhu75

abbrev A := {a : V → Fin 5 // balanced 7 a}

inductive Good (d : ℕ) : (A → ℂ) → Prop where
  | atom (js : List ℕ) (h : js.sum ≤ d) : Good d (fun a => word a.val js)
  | add {g h : A → ℂ} : Good d g → Good d h → Good d (fun a => g a + h a)
  | scale (c : ℂ) {g : A → ℂ} : Good d g → Good d (fun a => c * g a)

namespace Good
variable {d e : ℕ} {g h : A → ℂ}

theorem mono (hg : Good d g) (hle : d ≤ e) : Good e g := by
  induction hg with
  | atom js hs => exact atom _ (hs.trans hle)
  | add _ _ ih ik => exact add ih ik
  | scale c _ ih => exact scale c ih

theorem const (d : ℕ) (c : ℂ) : Good d (fun _ => c) := by
  simpa [word] using scale c (atom (d := d) [] (Nat.zero_le d))

theorem sub (hg : Good d g) (hh : Good d h) : Good d (fun a => g a - h a) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using add hg (scale (-1) hh)

theorem mul (hg : Good d g) (hh : Good e h) : Good (d+e) (fun a => g a * h a) := by
  induction hg with
  | add _ _ ih ik => simpa only [add_mul] using add ih ik
  | scale c _ ih => simpa only [mul_assoc] using scale c ih
  | atom js hs =>
    induction hh with
    | atom ks ht =>
      simpa only [word, List.map_append, List.prod_append] using
        atom (d := d+e) (js ++ ks) (by rw [List.sum_append]; exact Nat.add_le_add hs ht)
    | add _ _ ih ik => simpa only [mul_add] using add ih ik
    | scale c _ ih =>
      convert scale c ih using 1
      funext a
      exact mul_left_comm _ _ _

theorem sum {ι : Type*} (s : Finset ι) (F : ι → A → ℂ)
    (hF : ∀ i ∈ s, Good d (F i)) : Good d (fun a => ∑ i ∈ s, F i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const d 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (hF i (by simp)) (ih fun k hk => hF _ (mem_insert_of_mem hk))

theorem prod {ι : Type*} (s : Finset ι) (w : ι → ℕ) (F : ι → A → ℂ)
    (hF : ∀ i ∈ s, Good (w i) (F i)) :
    Good (∑ i ∈ s, w i) (fun a => ∏ i ∈ s, F i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0 1
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact mul (hF i (by simp)) (ih fun k hk => hF _ (mem_insert_of_mem hk))

end Good
end Zhu75
