module

public import MergerProofs.Runs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! A ranked-gap certificate gives a logarithmic first visit to any certified target. -/

namespace Collatz.RankedGap

noncomputable def growthExponent : ℝ := Real.log 3 / Real.log 2

theorem growthExponent_one_le : 1 ≤ growthExponent := by
  unfold growthExponent
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).2
  simpa using Real.log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 3)

noncomputable def sizeLog (x : ℕ) : ℝ := Real.log ((x:ℝ)+1) / Real.log 2

/-- The integer step allowance of a single positive rank. -/
def budget (x : ℕ) : ℕ := Nat.log 2 (x + 1)

private theorem log_nonneg (x : ℕ) : 0 ≤ sizeLog x := by
  unfold sizeLog
  exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x]))
    (Real.log_nonneg (by norm_num))

private theorem shifted_step_growth (x : ℕ) : 2*(T x+1) ≤ 3*(x+1) := by
  by_cases even : x%2 = 0
  · have := two_mul_T_even even
    omega
  · have := two_mul_T_odd (x := x) (by omega)
    omega

private theorem shifted_iterate_growth (t x : ℕ) :
    2^t*(T^[t] x+1) ≤ 3^t*(x+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hs := shifted_step_growth (T^[t] x)
    have hm := Nat.mul_le_mul_left (2^t) hs
    rw [Function.iterate_succ_apply']
    simp only [pow_succ]
    nlinarith

private theorem iterate_sizeLog_bound (t x : ℕ) :
    sizeLog (T^[t] x) ≤ sizeLog x + (growthExponent-1)*t := by
  have hg : (2:ℝ)^t*((T^[t] x:ℕ)+1:ℝ) ≤ 3^t*((x:ℝ)+1) := by
    exact_mod_cast shifted_iterate_growth t x
  have hl := Real.log_le_log (by positivity :
    (0:ℝ) < 2^t*((T^[t] x:ℕ)+1:ℝ)) hg
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  unfold sizeLog growthExponent
  apply (div_le_iff₀ h2).2
  field_simp at *
  nlinarith

/-- A finite-rank escape certificate. The gap is the positive integer whose
2-adic divisibility is consumed each time the rank remains unchanged. -/
structure Certificate (S : Set ℕ) (R : ℕ) where
  rank : ℕ → ℕ
  gap : ℕ → ℕ
  rank_le : ∀ x, rank x ≤ R
  rank_zero_iff : ∀ x, 0 < x → (rank x = 0 ↔ x ∈ S)
  gap_bound : ∀ x, 0 < x → 0 < rank x → 0 < gap x ∧ 2 * gap x ≤ x + 1
  step : ∀ x, 0 < x → 0 < rank x →
    rank (T x) < rank x ∨
      (rank (T x) = rank x ∧
        (2 * gap (T x) = gap x ∨ 2 * gap (T x) = 3 * gap x))

namespace Certificate

variable {S : Set ℕ} {R : ℕ}

private theorem exit_phase (C : Certificate S R) (x : ℕ) (hx : 0 < x) (live : 0 < C.rank x) :
    ∃ n ≤ padicValNat 2 (C.gap x) + 1, C.rank (T^[n] x) < C.rank x := by
  obtain lower | ⟨same,scale⟩ := C.step x hx live
  · exact ⟨1, by omega, by simpa using lower⟩
  · have nextLive : 0 < C.rank (T x) := same.symm ▸ live
    have here := (C.gap_bound x hx live).1
    have after := (C.gap_bound (T x) (T_pos hx) nextLive).1
    have drop : 1 + padicValNat 2 (C.gap (T x)) =
        padicValNat 2 (C.gap x) := by
      have two : padicValNat 2 2 = 1 := by
        simpa using Valuation.prime_pow (p := 2) 1
      rw [← two, ← Valuation.mul (by decide : (2:ℕ) ≠ 0) after.ne']
      rcases scale with h | h
      · rw [h]
      · rw [h, Valuation.mul (by decide : (3:ℕ) ≠ 0) here.ne',
          Valuation.zero_of_not_dvd (by decide : ¬ 2 ∣ 3), zero_add]
    obtain ⟨n,hn,lower⟩ := C.exit_phase (T x) (T_pos hx) nextLive
    exact ⟨n+1, by omega, by simpa only [Function.iterate_succ_apply, same] using lower⟩
termination_by padicValNat 2 (C.gap x)
decreasing_by omega

private theorem drop_with_power_bound (C : Certificate S R) {x : ℕ}
    (hx : 0 < x) (live : 0 < C.rank x) :
    ∃ n : ℕ, 2^n ≤ x+1 ∧ C.rank (T^[n] x) < C.rank x := by
  obtain ⟨n, hn, lower⟩ := C.exit_phase x hx live
  obtain ⟨pos,small⟩ := C.gap_bound x hx live
  have dvdBound := Nat.le_of_dvd pos (Valuation.pow_dvd (p := 2) (n := C.gap x))
  have power : 2^n ≤ x+1 := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans
    rw [pow_succ]
    omega
  exact ⟨n, power, lower⟩

/-- Every positive rank drops within the integer allowance at the starting point. -/
theorem drop_within_budget (C : Certificate S R) {x : ℕ}
    (hx : 0 < x) (live : 0 < C.rank x) :
    ∃ n ≤ budget x, C.rank (T^[n] x) < C.rank x := by
  obtain ⟨n, power, lower⟩ := C.drop_with_power_bound hx live
  exact ⟨n, Nat.le_log_of_pow_le (by decide) power, lower⟩

private theorem drop_rank_by_sizeLog (C : Certificate S R) (k x : ℕ)
    (hx : 0 < x) (rank : C.rank x ≤ k+1) :
    ∃ n : ℕ, (n : ℝ) ≤ sizeLog x ∧ C.rank (T^[n] x) ≤ k := by
  by_cases done : C.rank x ≤ k
  · exact ⟨0, by simpa using log_nonneg x, done⟩
  have live : 0 < C.rank x := by omega
  obtain ⟨n, power, lower⟩ := C.drop_with_power_bound hx live
  have realPower : (2:ℝ)^n ≤ (x:ℝ)+1 := by exact_mod_cast power
  have logs := Real.log_le_log (by positivity : (0:ℝ) < 2^n) realPower
  rw [Real.log_pow] at logs
  exact ⟨n, (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).2 logs,
    by omega⟩

private theorem hit_by_rank (C : Certificate S R) (k x : ℕ) (hx : 0 < x)
    (rank : C.rank x ≤ k) :
    ∃ t : ℕ, T^[t] x ∈ S ∧ (t : ℝ) ≤ (∑ i ∈ Finset.range k, growthExponent^i) * sizeLog x := by
  induction k generalizing x with
  | zero =>
    exact ⟨0, (C.rank_zero_iff x hx).mp (by omega), by simp⟩
  | succ k ih =>
    obtain ⟨n,spent,lower⟩ := C.drop_rank_by_sizeLog k x hx rank
    obtain ⟨t,hit,budget⟩ := ih (T^[n] x) (iterate_pos n x hx) lower
    have growth := iterate_sizeLog_bound n x
    have scaled := mul_le_mul_of_nonneg_left spent (sub_nonneg.mpr growthExponent_one_le)
    have next : sizeLog (T^[n] x) ≤ growthExponent * sizeLog x := by linarith
    have nonneg : 0 ≤ ∑ i ∈ Finset.range k, growthExponent^i :=
      Finset.sum_nonneg (fun _ _ => pow_nonneg (by linarith [growthExponent_one_le]) _)
    have tail := budget.trans (mul_le_mul_of_nonneg_left next nonneg)
    refine ⟨t+n, by simpa only [Function.iterate_add_apply] using hit, ?_⟩
    rw [Nat.cast_add, geom_sum_succ]
    linarith only [add_le_add tail spent]

/-- The certificate proves that the first target visit satisfies the
ranked logarithmic budget. -/
theorem first_entry_geometric (C : Certificate S R) (x : ℕ) (hx : 0 < x) :
    ∃ t : ℕ, T^[t] x ∈ S ∧ (∀ j < t, T^[j] x ∉ S) ∧
      (t : ℝ) ≤ (∑ i ∈ Finset.range R, growthExponent^i) * sizeLog x := by
  classical
  obtain ⟨s,visit,bound⟩ := C.hit_by_rank R x hx (C.rank_le x)
  have existsHit : ∃ n, T^[n] x ∈ S := ⟨s,visit⟩
  let t := Nat.find existsHit
  have first : ∀ j < t, T^[j] x ∉ S := by
    intro j hj
    exact Nat.find_min existsHit hj
  refine ⟨t,Nat.find_spec existsHit,first,?_⟩
  exact (show (t : ℝ) ≤ s by exact_mod_cast Nat.find_min' existsHit visit).trans bound

end Certificate

end Collatz.RankedGap
