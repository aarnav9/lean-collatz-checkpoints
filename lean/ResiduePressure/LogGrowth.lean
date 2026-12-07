module

public import MergerProofs.Orbit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Logarithmic growth along an actual finite orbit. -/

namespace Collatz.ParityFrequency

open Finset

/-- The logarithmic contribution of the actual +1 at this input, in natural logs. -/
noncomputable def correction (x : ℕ) : ℝ :=
  if x % 2 = 0 then 0 else Real.log (1 + 1 / (3 * (x : ℝ)))

theorem correction_bounds (x : ℕ) :
    0 ≤ correction x ∧ correction x ≤ 1 / (x : ℝ) := by
  unfold correction
  split
  · exact ⟨le_rfl, by positivity⟩
  · rename_i odd
    have pos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have small : 1 / (3 * (x : ℝ)) ≤ 1 / x :=
      one_div_le_one_div_of_le pos (by linarith)
    have corr : (0 : ℝ) ≤ 1 / (3 * (x : ℝ)) := by positivity
    refine ⟨Real.log_nonneg (by linarith only [corr]), ?_⟩
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 * (x : ℝ)))
    linarith only [h, small]

private theorem step_log {x : ℕ} (hx : 0 < x) :
    Real.log (T x : ℝ) = Real.log x - Real.log 2 +
      (if x % 2 = 0 then 0 else Real.log 3) + correction x := by
  have pos : (0 : ℝ) < x := by exact_mod_cast hx
  have next : (0 : ℝ) < T x := by exact_mod_cast T_pos hx
  by_cases even : x % 2 = 0
  · have step : 2 * (T x : ℝ) = x := by exact_mod_cast two_mul_T_even even
    have l := congrArg Real.log step
    rw [Real.log_mul (by norm_num) next.ne'] at l
    simp only [correction, ite_eq_left even]
    linarith
  · have step : 2 * (T x : ℝ) = 3 * (x : ℝ) + 1 := by
      exact_mod_cast two_mul_T_odd (x := x) (by omega)
    have prod : 2 * (T x : ℝ) = (3 * (x : ℝ)) * (1 + 1 / (3 * (x : ℝ))) := by
      rw [step]
      field_simp
    have l := congrArg Real.log prod
    rw [Real.log_mul (by norm_num) next.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) pos.ne'] at l
    simp only [correction, ite_eq_right even]
    linarith

/-- The exact finite product identity in logarithms, including every odd input. -/
theorem exact_log (n x : ℕ) (hx : 0 < x) :
    Real.log (T^[n] x : ℝ) = Real.log x + (oddCount (itinerary n x) : ℝ) * Real.log 3 -
      n * Real.log 2 + ∑ i ∈ range n, correction (T^[i] x) := by
  induction n generalizing x with
  | zero => simp [itinerary, oddCount]
  | succ n ih =>
    rw [sum_range_succ', Function.iterate_succ_apply, ih _ (T_pos hx), step_log hx]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, itinerary, Nat.cast_succ]
    by_cases even : x%2 = 0
    · simp only [ite_eq_left even, oddCount]; ring
    · simp only [ite_eq_right even, oddCount, Nat.cast_add, Nat.cast_one]; ring

end Collatz.ParityFrequency
