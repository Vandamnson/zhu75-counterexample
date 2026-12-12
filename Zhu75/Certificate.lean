import Zhu75.Basic
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# The integer certificate on the two-color slice

The entries of `coeffs` encode products of ordinary power sums, with an
index `j` standing for exponent `j + 1`. Each weight in `dual` is attached to
its own five-block profile, so the argument does not depend on an ordering
convention for the profiles.
-/

namespace Zhu75

def coeffs : List (ℤ × List ℕ) :=
  [(5312142455760896, []),
   (-972506097563904, [1]),
   (-105972064818816, [2]),
   (84354971492736, [1, 1]),
   (47438269724160, [3]),
   (3761593335360, [2, 1]),
   (-3903691667904, [1, 1, 1]),
   (-5485560966144, [4]),
   (-3171247039296, [3, 1]),
   (-1032214169280, [2, 2]),
   (253755867456, [2, 1, 1]),
   (95936614704, [1, 1, 1, 1]),
   (394582672512, [4, 1]),
   (170703096480, [3, 2]),
   (55041199920, [3, 1, 1]),
   (66381477120, [2, 2, 1]),
   (-15884369928, [2, 1, 1, 1]),
   (-1146896604, [1, 1, 1, 1, 1]),
   (-2544042816, [4, 2]),
   (-9529473744, [4, 1, 1]),
   (-10611533520, [3, 2, 1]),
   (375807600, [3, 1, 1, 1]),
   (-3777471040, [2, 2, 2]),
   (-835178400, [2, 2, 1, 1]),
   (258408360, [2, 1, 1, 1, 1]),
   (5284440, [1, 1, 1, 1, 1, 1]),
   (39033792, [4, 2, 1]),
   (79860816, [4, 1, 1, 1]),
   (483598080, [3, 2, 2]),
   (175339080, [3, 2, 1, 1]),
   (-15048180, [3, 1, 1, 1, 1]),
   (115758720, [2, 2, 2, 1]),
   (-4558680, [2, 2, 1, 1, 1]),
   (-1028538, [2, 1, 1, 1, 1, 1]),
   (-6075, [1, 1, 1, 1, 1, 1, 1]),
   (2023056, [4, 2, 1, 1]),
   (-61236, [4, 1, 1, 1, 1]),
   (-15830640, [3, 2, 2, 1]),
   (-532980, [3, 2, 1, 1, 1]),
   (61236, [3, 1, 1, 1, 1, 1]),
   (-710640, [2, 2, 2, 1, 1]),
   (37800, [2, 2, 1, 1, 1, 1]),
   (-36288, [4, 2, 1, 1, 1]),
   (113400, [3, 2, 2, 1, 1])]

def dual : List (ℤ × List ℕ) :=
  [(-1, [0, 0, 0, 7, 7]),
   (14, [0, 0, 1, 6, 7]),
   (312, [0, 0, 2, 5, 7]),
   (-324, [0, 0, 2, 6, 6]),
   (-320, [0, 0, 3, 4, 7]),
   (255, [0, 0, 3, 5, 6]),
   (440, [0, 0, 4, 4, 6]),
   (-375, [0, 0, 4, 5, 5]),
   (-354, [0, 1, 1, 5, 7]),
   (275, [0, 1, 1, 6, 6]),
   (-600, [0, 1, 2, 4, 7]),
   (939, [0, 1, 2, 5, 6]),
   (1280, [0, 1, 3, 3, 7]),
   (-2555, [0, 1, 3, 4, 6]),
   (-30, [0, 1, 3, 5, 5]),
   (1110, [0, 1, 4, 4, 5]),
   (-330, [0, 2, 2, 3, 7]),
   (2400, [0, 2, 2, 4, 6]),
   (-2736, [0, 2, 2, 5, 5]),
   (-1470, [0, 2, 3, 3, 6]),
   (5445, [0, 2, 3, 4, 5]),
   (-3000, [0, 2, 4, 4, 4]),
   (-1200, [0, 3, 3, 3, 5]),
   (825, [0, 3, 3, 4, 4]),
   (990, [1, 1, 1, 4, 7]),
   (-900, [1, 1, 1, 5, 6]),
   (-1980, [1, 1, 2, 3, 7]),
   (-1215, [1, 1, 2, 4, 6]),
   (2700, [1, 1, 2, 5, 5]),
   (2100, [1, 1, 3, 3, 6]),
   (-2070, [1, 1, 3, 4, 5]),
   (225, [1, 1, 4, 4, 4]),
   (990, [1, 2, 2, 2, 7]),
   (1530, [1, 2, 2, 3, 6]),
   (-3375, [1, 2, 2, 4, 5]),
   (-2160, [1, 2, 3, 3, 5]),
   (3825, [1, 2, 3, 4, 4]),
   (-600, [1, 3, 3, 3, 4]),
   (-1440, [2, 2, 2, 2, 6]),
   (2880, [2, 2, 2, 3, 5]),
   (900, [2, 2, 2, 4, 4]),
   (-3600, [2, 2, 3, 3, 4]),
   (1200, [2, 3, 3, 3, 3])]

theorem coeffs_cost : ∀ e ∈ coeffs, e.2.sum ≤ 9 := by decide +kernel

theorem dual_bound : ∀ e ∈ dual, e.2.length = 5 ∧ e.2.sum = 14 ∧
    ∀ x ∈ e.2, x ≤ 7 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem pairing_value : (dual.map fun e => e.1 * score coeffs e.2).sum = 1128701952000 := by
  decide +kernel

theorem pairing : (dual.map fun e => e.1 * score coeffs e.2).sum ≠ 0 := by
  rw [pairing_value]
  decide

/-- Enumerate nonincreasing lists in the interval `[lo, hi]`. With `tight`
the length and sum must equal the specified bounds. Otherwise every prefix
is also accepted. -/
private def rows (tight : Bool) (lo : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, b => if tight = true ∧ b ≠ 0 then [] else [[]]
  | n + 1, hi, b =>
    (if tight then [] else [[]]) ++
      (List.range (min hi b + 1)).flatMap fun i =>
        if lo ≤ i then (rows tight lo n i (b - i)).map (i :: ·) else []

private theorem rows_complete {tight : Bool} {lo hi n b : ℕ} {l : List ℕ}
    (hlen : l.length ≤ n) (hsum : l.sum ≤ b)
    (heq : tight = true → l.length = n ∧ l.sum = b)
    (hlo : ∀ x ∈ l, lo ≤ x) (hhi : ∀ x ∈ l, x ≤ hi)
    (hsort : l.Pairwise (· ≥ ·)) : l ∈ rows tight lo n hi b := by
  induction l generalizing n hi b with
  | nil =>
    cases tight with
    | false => cases n <;> simp [rows]
    | true =>
      obtain ⟨rfl, rfl⟩ := heq rfl
      simp [rows]
  | cons i l ih =>
    cases n with
    | zero => simp at hlen
    | succ n =>
      simp only [List.length_cons, List.sum_cons] at hlen hsum heq
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsort
      have hib : i ≤ b := Nat.le_trans (Nat.le_add_right i _) hsum
      rw [rows]
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le
        (le_min (hhi i List.mem_cons_self) hib)), ?_⟩
      rw [ite_eq_left (hlo i List.mem_cons_self)]
      refine List.mem_map.mpr ⟨l, ?_, rfl⟩
      apply ih (Nat.le_of_succ_le_succ hlen) (by omega) _ _ hhead htail
      · intro he
        specialize heq he
        omega
      · exact fun x hx => hlo _ (List.mem_cons_of_mem _ hx)

-- There are 43 admissible profiles and 67 positive index lists.
set_option maxHeartbeats 3000000 in
private theorem check_profiles : ∀ l ∈ rows true 0 7 5 14, score coeffs l = 0 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem check_indices : ∀ js ∈ rows false 1 8 8 8,
    (dual.map fun e => e.1 * (mon e.2 js : ℤ)).sum = 0 := by
  decide +kernel

theorem score_zero (l : List ℕ) (hlen : l.length = 7) (hsum : l.sum = 14)
    (hcap : ∀ x ∈ l, x ≤ 5) : score coeffs l = 0 := by
  let r := l.mergeSort (· ≥ ·)
  have hp : r.Perm l := List.mergeSort_perm _ _
  have hrl := hp.length_eq.trans hlen
  have hrs := hp.sum_eq.trans hsum
  have hr : r ∈ rows true 0 7 5 14 :=
    rows_complete hrl.le hrs.le (fun _ => ⟨hrl, hrs⟩) (fun _ _ => Nat.zero_le _)
      (fun x hx => hcap _ (hp.mem_iff.mp hx)) (List.pairwise_mergeSort' (· ≥ ·) _)
  have heq : mv r = mv l := by
    funext j
    exact (hp.map (· ^ (j + 1))).sum_eq
  have h := check_profiles r hr
  unfold score mon at h ⊢
  rwa [heq] at h

private theorem mon_cons (l : List ℕ) (j : ℕ) (js : List ℕ) :
    mon l (j :: js) = mv l j * mon l js := by simp [mon]

/-- Removing all zero indices only changes a monomial by a common factor:
the first power sum is 14 on every profile in the dual. -/
private theorem remove_zeros (js : List ℕ) :
    ∃ (ks : List ℕ) (c : ℕ), ks.sum = js.sum ∧ (∀ i ∈ ks, 1 ≤ i) ∧
      ∀ l : List ℕ, l.sum = 14 → mon l js = mon l ks * c := by
  induction js with
  | nil => exact ⟨[], 1, rfl, by simp, by simp⟩
  | cons j js ih =>
    obtain ⟨ks, c, hs, hpos, hm⟩ := ih
    cases j with
    | zero =>
      refine ⟨ks, c * 14, by simp [hs], hpos, ?_⟩
      intro l hl
      have hz : mv l 0 = 14 := by simpa [mv] using hl
      rw [mon_cons, hz, hm l hl, mul_comm 14, mul_assoc]
    | succ i =>
      refine ⟨(i + 1) :: ks, c, by simp [hs], ?_, ?_⟩
      · exact List.forall_mem_cons.mpr ⟨Nat.succ_pos _, hpos⟩
      · intro l hl
        rw [mon_cons, mon_cons l _ ks, hm l hl, mul_assoc]

theorem annihilate (js : List ℕ) (h : js.sum ≤ 8) :
    (dual.map fun e => e.1 * (mon e.2 js : ℤ)).sum = 0 := by
  obtain ⟨ks, c, hs, hpos, hm⟩ := remove_zeros js
  let r := ks.mergeSort (· ≥ ·)
  have hp : r.Perm ks := List.mergeSort_perm _ _
  have hsum : r.sum ≤ 8 := (hp.sum_eq.trans hs).le.trans h
  have hlo : ∀ x ∈ r, 1 ≤ x := fun x hx => hpos _ (hp.mem_iff.mp hx)
  have hhi : ∀ x ∈ r, x ≤ 8 := by
    intro x hx
    obtain ⟨u, v, he⟩ := List.append_of_mem hx
    rw [he, List.sum_append, List.sum_cons] at hsum
    omega
  have hr : r ∈ rows false 1 8 8 8 :=
    rows_complete ((List.length_le_sum_of_one_le r hlo).trans hsum) hsum (by simp)
      hlo hhi (List.pairwise_mergeSort' (· ≥ ·) _)
  calc
    _ = (dual.map fun e => (e.1 * (mon e.2 r : ℤ)) * (c : ℤ)).sum := by
      congr 1
      apply List.map_congr_left
      intro e he
      have hmon : mon e.2 r = mon e.2 ks := (hp.map (mv e.2)).prod_eq
      rw [hm e.2 (dual_bound e he).2.1, hmon, Int.natCast_mul, mul_assoc]
    _ = 0 := by rw [List.sum_map_mul_right, check_indices r hr, zero_mul]

end Zhu75
