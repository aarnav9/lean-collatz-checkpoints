module

public import ResiduePressure
public import ResiduePressure.LogGrowth
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

@[expose] public section

/-! A frequency restriction on escaping shortcut orbits. -/

namespace Collatz.ParityFrequency

open Filter Finset
open scoped Topology
open ResiduePressure

noncomputable def oddFraction (n x : ℕ) : ℝ := (oddCount (itinerary n x) : ℝ) / n

noncomputable def critical : ℝ := Real.log 2 / Real.log 3

/-- The average logarithmic height differs from the parity prediction by a
quantity tending to zero on every escaping orbit, with no density hypothesis. -/
theorem log_growth_error_tendsto {x : ℕ} (hx : 0 < x)
    (esc : Tendsto (fun n : ℕ => T^[n] x) atTop atTop) :
    Tendsto (fun n : ℕ => Real.log (T^[n] x : ℝ) / n -
      (oddFraction n x * Real.log 3 - Real.log 2)) atTop (𝓝 0) := by
  have realEsc : Tendsto (fun n : ℕ => (T^[n] x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp esc
  have small : Tendsto (fun n : ℕ => correction (T^[n] x)) atTop (𝓝 0) :=
    squeeze_zero (fun i => (correction_bounds _).1) (fun i => (correction_bounds _).2)
      (by simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp realEsc)
  have limit := (tendsto_const_div_atTop_nhds_zero_nat (Real.log x)).add small.cesaro
  apply (show Tendsto _ _ (𝓝 (0 : ℝ)) by simpa using limit).congr'
  filter_upwards [Ici_mem_atTop (1 : ℕ)] with n hn
  change 1 ≤ n at hn
  have ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [exact_log n x hx, oddFraction]
  field_simp
  ring

/-- Every escaping orbit eventually exceeds each odd fraction strictly below
log 2 / log 3, even if its parity fractions have no limit. -/
theorem escaping_odd_floor {x : ℕ} (hx : 0 < x)
    (esc : Tendsto (fun n : ℕ => T^[n] x) atTop atTop) {a : ℝ} (ha : a < critical) :
    ∀ᶠ n : ℕ in atTop, a ≤ oddFraction n x := by
  have lp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have gap : 0 < Real.log 2 - a * Real.log 3 := sub_pos.2 ((lt_div_iff₀ lp).1 ha)
  filter_upwards [(log_growth_error_tendsto hx esc).eventually_lt_const gap] with n hn
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ T^[n] x by exact_mod_cast iterate_pos n x hx)
  have height : 0 ≤ Real.log (T^[n] x : ℝ) / n := div_nonneg hlog (Nat.cast_nonneg _)
  by_contra! below
  have := mul_lt_mul_of_pos_right below lp
  linarith

/-- The finite pressure inequality transfers any asymptotic lower bound on
odd frequency to a target containing prescribed valuation depths when the frequency of residue 20 vanishes. -/
theorem frequency_of_contains {x i j : ℕ} (target : ℕ → Prop) [DecidablePred target]
    (contains : ∀ y, i ≤ padicValNat 2 (y+1) → j ≤ padicValNat 3 (y+1) → target y) {a : ℝ}
    (floor : ∀ p < a, ∀ᶠ n : ℕ in atTop, p ≤ oddFraction n x)
    (sparse : Tendsto (fun n : ℕ => (visits20 n x : ℝ) / n) atTop (𝓝 0))
    {b : ℝ} (hb : b < 2 * a - 1) :
    ∀ᶠ n : ℕ in atTop, b ≤ (visits target n x : ℝ) / n := by
  obtain ⟨p, below, above⟩ := exists_between (show (b+1)/2 < a by linarith)
  let c : ℝ := depthLoss i j + 2
  let d : ℝ := depthLoss i j + 3
  have vanish : Tendsto (fun n : ℕ => c * ((visits20 n x : ℝ)/n) + d/n) atTop (𝓝 0) := by
    simpa using (sparse.const_mul c).add (tendsto_const_div_atTop_nhds_zero_nat d)
  filter_upwards [floor p above, vanish.eventually_lt_const
    (show 0 < 2*p-1-b by linarith), Ici_mem_atTop (1:ℕ)] with n lower small hn
  change 1 ≤ n at hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have cap := parity_pressure_of_contains target contains n x
  have cr : 2*(oddCount (itinerary n x) : ℝ) ≤ n+(visits target n x:ℝ)+c*(visits20 n x:ℝ)+d := by
    dsimp [c,d]
    exact_mod_cast (show 2*oddCount (itinerary n x) ≤ n+visits target n x+(depthLoss i j+2)*visits20 n x+(depthLoss i j+3) by omega)
  have normCap := div_le_div_of_nonneg_right cr np.le
  have e : (n:ℝ)/n=1 := div_self np.ne'
  unfold oddFraction at lower
  simp only [add_div, mul_div_assoc, e] at normCap
  linarith

/-- The finite pressure inequality transfers any asymptotic lower bound on
odd frequency to deep checkpoints when the frequency of residue 20 vanishes. -/
theorem deep_frequency_of_odd_floor {x : ℕ} (k : ℕ) {a : ℝ}
    (floor : ∀ p < a, ∀ᶠ n : ℕ in atTop, p ≤ oddFraction n x)
    (sparse : Tendsto (fun n : ℕ => (visits20 n x : ℝ) / n) atTop (𝓝 0))
    {b : ℝ} (hb : b < 2 * a - 1) :
    ∀ᶠ n : ℕ in atTop, b ≤ (deepVisits k n x : ℝ) / n :=
  frequency_of_contains (fun y => 6^k ∣ y+1) (fun _ => deep_of_valuations) floor sparse hb

/-- Every escaping orbit with sparse visits to 20 spends lower frequency at
least 2 log(2)/log(3) − 1 in the class −1 modulo 6^k, for every fixed k. -/
theorem deep_frequency_of_sparse_twenty {x : ℕ} (hx : 0 < x) (k : ℕ)
    (esc : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (visits20 n x : ℝ) / n) atTop (𝓝 0))
    {b : ℝ} (hb : b < 2 * critical - 1) :
    ∀ᶠ n : ℕ in atTop, b ≤ (deepVisits k n x : ℝ) / n :=
  deep_frequency_of_odd_floor k (fun _ h => escaping_odd_floor hx esc h) sparse hb


end Collatz.ParityFrequency
