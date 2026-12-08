module

public import ResiduePressure.WindowBounds

@[expose] public section

/-! Exact weights for all overlapping all-even parity windows at once.
Index i denotes a window of i+2 even inputs. Only finitely many can end
at any position, even if infinitely many weights are nonzero. -/

namespace Collatz.ResiduePressure.EvenRunWeights

open Branch EvenWindow

/-- After j preceding evens, precisely the windows indexed 0 through j−1
are completed by one further even. -/
def partialWeight (g : ℕ → ℝ) (j : ℕ) := ∑ i ∈ Finset.range j, g i

def charge (g : ℕ → ℝ) (j : ℕ) : List Branch → ℝ
  | [] => 0
  | K :: w => charge g 0 w
  | J :: w => partialWeight g j + charge g (j+1) w

/-- Count overlapping windows of i+2 evens, starting with j preceding evens. -/
def windowCount (i : ℕ) (j : ℕ) : List Branch → ℕ
  | [] => 0
  | K :: w => windowCount i 0 w
  | J :: w => (if i < j then 1 else 0) + windowCount i (j+1) w

/-- The one-pass charge is exactly the weighted sum of the occurrence counts. -/
theorem charge_eq_occurrences (g : ℕ → ℝ) (w : List Branch) :
    charge g 0 w = ∑ i ∈ Finset.range w.length, g i * windowCount i 0 w := by
  have full (u : List Branch) (j L : ℕ) (len : j+u.length ≤ L) :
      charge g j u = ∑ i ∈ Finset.range L, g i * windowCount i j u := by
    induction u generalizing j L with
    | nil => simp [charge,windowCount]
    | cons b u ih =>
      rw [List.length_cons] at len
      cases b with
      | K => exact ih 0 L (by omega)
      | J =>
        have first : (∑ i ∈ Finset.range L, g i * (((if i<j then 1 else 0 : ℕ)) : ℝ))
            = partialWeight g j := by
          calc
            _ = ∑ i ∈ Finset.range L, if i<j then g i else 0 := by
              apply Finset.sum_congr rfl
              intro i _
              split_ifs <;> simp
            _ = _ := by
              rw [← Finset.sum_filter]
              have cut : (Finset.range L).filter (· < j) = Finset.range j := by
                ext i
                simp only [Finset.mem_filter,Finset.mem_range]
                omega
              rw [cut,partialWeight]
        simp only [charge,windowCount,Nat.cast_add,mul_add,Finset.sum_add_distrib,first]
        rw [ih (j+1) L (by omega)]
  exact full w 0 w.length (by simp)

def Valid (D : Set (ℕ × ℕ)) (g : ℕ → ℝ) (u v C : ℝ) : Prop :=
  ∀ x > 0, ∀ n : ℕ, 2*(oddCount (itinerary n x) : ℝ) + charge g 0 (itinerary n x) ≤
    n + u*depthTargetVisits D n x + v*visits20 n x + C

private theorem partial_mono {g : ℕ → ℝ} (pos : ∀ i, 0 ≤ g i) : Monotone (partialWeight g) := by
  intro j k hjk
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk) (fun i _ _ => pos i)

private theorem charge_nonneg {g : ℕ → ℝ} (pos : ∀ i, 0 ≤ g i) (j : ℕ) (w : List Branch) :
    0 ≤ charge g j w := by
  have part (k : ℕ) : 0 ≤ partialWeight g k := Finset.sum_nonneg (fun i _ => pos i)
  induction w generalizing j with
  | nil => exact le_rfl
  | cons b w ih => cases b
                   · exact add_nonneg (part _) (ih _)
                   · exact ih 0

/-- The finite run counter pays every allowed charge. The second even saves
1−g(0) to cover an ensuing third even; the fourth and all later evens pay one. -/
theorem charge_le_run {g : ℕ → ℝ} (short : 2*g 0+g 1 ≤ 1)
    (mass : ∀ k, partialWeight g k ≤ 1) (w : List Branch) :
    charge g 0 w ≤ run.count 0 w := by
  let saved (j : ℕ) : ℝ := if j=2 then 1-g 0 else 0
  have one : g 0 ≤ 1 := by simpa [partialWeight] using mass 1
  have nonneg (j : ℕ) : 0 ≤ saved j := by dsimp [saved]; split_ifs <;> linarith
  have edge (j : ℕ) : partialWeight g j + saved (j+1) ≤ run.mark (memory j) J + saved j := by
    match j with
    | 0 => simp [partialWeight,saved,memory,mark]
    | 1 => simp [partialWeight,saved,memory,mark]
    | 2 => simpa [partialWeight,Finset.sum_range_succ,saved,memory,mark] using
              (show g 0+g 1 ≤ 1-g 0 by linarith)
    | k+3 =>
      simpa [saved,memory,mark,Nat.min_eq_left (by omega : 3 ≤ k+3)] using mass (k+3)
  have bound (u : List Branch) (j : ℕ) : charge g j u ≤ (run.count (memory j) u : ℝ) + saved j := by
    induction u generalizing j with
    | nil => simpa [charge,count] using nonneg j
    | cons b u ih =>
      cases b with
      | K =>
        have tail := ih 0
        simp only [charge,count,mark,advance,zero_add]
        simp [saved] at tail
        exact tail.trans (le_add_of_nonneg_right (nonneg j))
      | J =>
        have step := edge j
        have next : advance (memory j) J = memory (j+1) := by
          ext; simp only [advance,memory]; omega
        simp only [charge,count,Nat.cast_add,next]
        linarith [ih (j+1)]
  simpa [saved,memory] using bound w 0

private theorem five_charge (g : ℕ → ℝ) (k j : ℕ) :
    charge g j (fiveWord k) = k*(2*g 0+g 1) := by
  induction k generalizing j with
  | zero => simp [charge,fiveWord]
  | succ k ih =>
    simp only [fiveWord,charge,ih,Nat.cast_succ]
    simp [partialWeight,Finset.sum_range_succ]
    ring

private theorem straight_lower {g : ℕ → ℝ} (pos : ∀ i, 0 ≤ g i) (k t : ℕ) :
    t*partialWeight g k ≤ charge g 0 (List.replicate (k+t) J) := by
  have tail (s j : ℕ) (hj : k ≤ j) : s*partialWeight g k ≤ charge g j (List.replicate s J) := by
    induction s generalizing j with
    | zero => simp [charge]
    | succ s ih =>
      rw [List.replicate_succ,charge,Nat.cast_succ,add_mul,one_mul]
      linarith [partial_mono pos hj, ih (j+1) (by omega)]
  have skip (s j : ℕ) : charge g (j+s) (List.replicate t J) ≤ charge g j (List.replicate (s+t) J) := by
    induction s generalizing j with
    | zero => simp
    | succ s ih =>
      rw [Nat.succ_add,List.replicate_succ,charge]
      have neq : j+(s+1) = (j+1)+s := by omega
      rw [neq]
      exact (ih (j+1)).trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => pos i)))
  simpa using (tail t k le_rfl).trans (by simpa using skip k 0)

/-- Complete feasible region, including the three checkpoint coefficients.
No finite-support assumption is needed on the nonnegative weights. -/
theorem valid_iff {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) (g : ℕ → ℝ) (pos : ∀ i, 0 ≤ g i) (u v C : ℝ) :
    Valid D g u v C ↔ (2*g 0+g 1 ≤ 1) ∧ (∀ k, partialWeight g k ≤ 1) ∧ 1 ≤ u ∧
      ((leastDepthSum D-2 : ℕ) : ℝ) ≤ v ∧ ((leastDepthSum D-1 : ℕ) : ℝ) ≤ C := by
  constructor
  · intro h
    have plain : UniformPressure D u v C := by
      intro x hx n
      exact (le_add_of_nonneg_right (charge_nonneg pos 0 (itinerary n x))).trans (h x hx n)
    have family := fun p hp => (depths p hp).2
    refine ⟨slope_le_of_uniform_offset (c := C) (fun k => ?_), fun k =>
      slope_le_of_uniform_offset (c := C+k) (fun t => ?_), (uniform_pressure_iff nonempty depths u v C).mp plain⟩
    · obtain ⟨x,hx,trace,exits,hits,odds⟩ := five_step_trace family k 0
      have cap := h x hx (5*k)
      rw [trace,exits,hits,odds,five_charge] at cap
      push_cast at cap
      linarith
    · obtain ⟨x,hx,trace,exits,hits⟩ := all_even_trace family (k+t) 0
      have cap := h x hx (k+t)
      rw [exits,hits,trace] at cap
      push_cast at cap
      have o := Nat.cast_nonneg (α := ℝ) (oddCount (List.replicate (k+t) J))
      linarith [straight_lower pos k t]
  · rintro ⟨short,mass,hu,hv,hC⟩ x _ n
    have base := run.pressure nonempty depths n x
    simp only [scale,one_mul] at base
    have cap : 2*(oddCount (itinerary n x) : ℝ) + run.occurrences n x ≤ n + depthTargetVisits D n x +
        ((leastDepthSum D-2 : ℕ) : ℝ)*visits20 n x + (leastDepthSum D-1 : ℕ) := by exact_mod_cast base
    have gain := charge_le_run short mass (itinerary n x)
    change _ ≤ (run.occurrences n x : ℝ) at gain
    have e := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) (visits20 n x))
    have d := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) (depthTargetVisits D n x))
    linarith

/-- Theorem 3.2 in occurrence-count form. Weight g i is the paper's w_(i+2). -/
theorem counts_iff {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) (g : ℕ → ℝ) (pos : ∀ i, 0 ≤ g i) (u v C : ℝ) :
    (∀ x > 0, ∀ n : ℕ, 2*(oddCount (itinerary n x) : ℝ) +
        ∑ i ∈ Finset.range n, g i * windowCount i 0 (itinerary n x) ≤
      n + u*depthTargetVisits D n x + v*visits20 n x + C) ↔
      (2*g 0+g 1 ≤ 1) ∧ (∀ k, partialWeight g k ≤ 1) ∧ 1 ≤ u ∧
      ((leastDepthSum D-2 : ℕ) : ℝ) ≤ v ∧ ((leastDepthSum D-1 : ℕ) : ℝ) ≤ C := by
  simpa only [Valid,charge_eq_occurrences,itinerary_length] using valid_iff nonempty depths g pos u v C

end Collatz.ResiduePressure.EvenRunWeights
