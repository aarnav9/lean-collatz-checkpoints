module

public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace Collatz

open Filter
open scoped Topology

/-- For a cost `H n ≤ n`, the best uniform linear coefficient with an additive
allowance is the limsup of the cost per unit depth, multiplied by `γ`. -/
theorem additive_coefficient_eq_limsup (H : ℕ → ℕ) (cost_le_depth : ∀ n, H n ≤ n)
    {γ : ℝ} (scale_pos : 0 < γ) :
    sInf {c : ℝ | ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n → (H n : ℝ) * γ ≤ c * n + B} =
      γ * limsup (fun n : ℕ => (H n : ℝ) / n) atTop := by
  let ratio (n : ℕ) : ℝ := (H n : ℝ) / n
  let L := γ * limsup ratio atTop
  let admissible : Set ℝ := {c | ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n → (H n : ℝ) * γ ≤ c * n + B}
  change sInf admissible = L
  have ratio_bounded : atTop.IsBoundedUnder (· ≤ ·) ratio := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply (div_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).2
    simpa using (show (H n : ℝ) ≤ n by exact_mod_cast cost_le_depth n)
  have ratio_nonneg (n : ℕ) : 0 ≤ ratio n := div_nonneg (by positivity) (by positivity)

  -- Dividing a deadline by n makes its additive allowance tend to zero.
  have lower (c : ℝ) (hc : c ∈ admissible) : L ≤ c := by
    obtain ⟨B, deadline⟩ := hc
    have envelope : ∀ᶠ n : ℕ in atTop, ratio n ≤ (c + B / n) / γ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have pos : 0 < (n : ℝ) := by exact_mod_cast hn
      apply (le_div_iff₀ scale_pos).2
      calc
        ratio n * γ = ((H n : ℝ) * γ) / n := div_mul_eq_mul_div₀ _ _ _
        _ ≤ (c * n + B) / n := div_le_div_of_nonneg_right (deadline n hn) pos.le
        _ = c + B / n := by rw [add_div, mul_div_cancel_right₀ _ pos.ne']
    have limit : Tendsto (fun n : ℕ => (c + B / n) / γ) atTop (𝓝 (c / γ)) := by
      simpa using ((tendsto_const_div_atTop_nhds_zero_nat B).const_add c).div_const γ
    have lim_le := limsup_le_limsup envelope (isCoboundedUnder_le_of_le atTop ratio_nonneg)
      limit.isBoundedUnder_le
    simpa [L, mul_comm] using (le_div_iff₀ scale_pos).1 (lim_le.trans_eq limit.limsup_eq)

  -- Above the limsup the excess is eventually nonpositive. Its finite prefix is bounded.
  have above (c : ℝ) (hc : L < c) : c ∈ admissible := by
    have gap : limsup ratio atTop < c / γ :=
      (lt_div_iff₀ scale_pos).2 (by simpa [L, mul_comm] using hc)
    have tail : ∀ᶠ n : ℕ in atTop, (H n : ℝ) * γ - c * n ≤ 0 := by
      filter_upwards [eventually_lt_of_limsup_lt gap ratio_bounded, eventually_ge_atTop 1]
        with n below hn
      have pos : 0 < (n : ℝ) := by exact_mod_cast hn
      exact sub_nonpos.2 ((div_lt_div_iff₀ pos scale_pos).1 below).le
    obtain ⟨B, bound⟩ := (isBoundedUnder_of_eventually_le tail).bddAbove_range
    exact ⟨B, fun n _ => sub_le_iff_le_add'.1 (bound (Set.mem_range_self n))⟩

  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨L + 1, above _ (lt_add_one _)⟩ lower
  intro d hd
  obtain ⟨c, greater, smaller⟩ := exists_between hd
  exact ⟨c, above c greater, smaller⟩

end Collatz
