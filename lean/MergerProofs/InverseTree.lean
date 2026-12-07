module

public import MergerProofs.InversePaths
public import MergerProofs.LinearCoefficient
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Comparing the two costs

For each pair of depths, take the least extra time among all pairs of starts.
As the opening depth varies, those integers have a common upper bound, so one opening
depth attains the worst minimum. The lower estimate uses opening depth two. The upper
estimate uses the construction at the depth attaining the maximum.
-/

namespace Collatz.CheckpointInverseTree

/-- A smaller start needs time for the initial odd run and the ternary depth. -/
theorem Merger.delay {r v j : ℕ} (merger : Merger r v j) (hr : 2 ≤ r) : r + v + 3 ≤ j := by
  obtain ⟨x, z, positive, smaller, _, ternary, reset, meet⟩ := merger
  simpa only [ternary] using CheckpointRate.checkpoint_ternary_delay hr positive smaller reset meet

/-- A deadline provides at least one merger time at every pair of depths. -/
theorem exists_excess (r v : ℕ) (hr : 2 ≤ r) :
    ∃ d : ℕ, Merger r v (r + d) := by
  exact ⟨_, by simpa only [Nat.add_assoc] using sharp_inverse_tree_deadline hr v⟩

/-- The least extra time `j - r` at fixed depths. The starts may vary with both depths. -/
noncomputable def minExcess (r v : ℕ) (hr : 2 ≤ r) : ℕ := by
  classical
  exact Nat.find (exists_excess r v hr)

/-- A pair of starts attains the minimum, and every merger gives an upper bound for it. -/
theorem minExcess_spec (r v : ℕ) (hr : 2 ≤ r) :
    Merger r v (r + minExcess r v hr) ∧
      ∀ j, Merger r v j → minExcess r v hr ≤ j - r := by
  classical
  refine ⟨Nat.find_spec (exists_excess r v hr), ?_⟩
  intro j merger
  have delay := merger.delay hr
  have time : r + (j - r) = j := by omega
  apply Nat.find_min' (exists_excess r v hr)
  simpa only [time] using merger

/-- The worst of the depth-by-depth minima, written `M(v)` in the paper. -/
noncomputable def worstExcess (v : ℕ) : ℕ :=
  sSup (Set.range fun r : {d : ℕ // 2 ≤ d} => minExcess r.val v r.property)

private noncomputable abbrev excesses (v : ℕ) : Set ℕ :=
  Set.range fun r : {d : ℕ // 2 ≤ d} => minExcess r.val v r.property

private theorem minExcess_upper (r v : ℕ) (hr : 2 ≤ r) :
    minExcess r v hr ≤ ⌈depthScale * ((inverseHalvings v + 2 : ℕ) : ℝ)⌉₊ + 2 := by
  have bound := (minExcess_spec r v hr).2 _ (sharp_inverse_tree_deadline hr v)
  simpa only [mul_comm depthScale, Nat.add_assoc, Nat.add_sub_cancel_left] using bound

/-- Each minimum is bounded by the same deadline, so the supremum is an attained maximum. -/
theorem worstExcess_isGreatest (v : ℕ) :
    IsGreatest (Set.range fun r : {d : ℕ // 2 ≤ d} => minExcess r.val v r.property)
      (worstExcess v) := by
  have nonempty : (excesses v).Nonempty := ⟨_, ⟨⟨2, le_rfl⟩, rfl⟩⟩
  have bounded : BddAbove (excesses v) := by
    refine ⟨⌈depthScale * ((inverseHalvings v + 2 : ℕ) : ℝ)⌉₊ + 2, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact minExcess_upper r.val v r.property
  exact ⟨Nat.sSup_mem nonempty bounded, fun _ member => le_csSup bounded member⟩

/-- For the lower estimate it suffices to prescribe the opening depth `r = 2`. -/
private theorem depth_two_lower (v : ℕ) (hv : 1 ≤ v) :
    depthScale * ((inverseHalvings v - 4 : ℕ) : ℝ) + 2 ≤ (minExcess 2 v le_rfl : ℝ) := by
  let d := minExcess 2 v le_rfl
  obtain ⟨x, z, positive, smaller, _, ternary, reset, meet⟩ :=
    (minExcess_spec 2 v le_rfl).1
  have divisible : 3 ^ v ∣ x := ternary ▸ Valuation.pow_dvd
  have cost := inverse_cost_of_merger positive smaller hv divisible reset meet
  have delay := CheckpointRate.checkpoint_ternary_delay (r := 2) le_rfl positive smaller reset meet
  -- The reset takes four steps. Subtracting the two opening steps leaves two to add back.
  change ((inverseHalvings v - 4 : ℕ) : ℝ) * depthScale ≤ ((2 + d - 4 : ℕ) : ℝ) at cost
  change 2 + padicValNat 3 x + 3 ≤ 2 + d at delay
  have elapsed : (2 + d - 4) + 2 = d := by omega
  have elapsedReal : ((2 + d - 4 : ℕ) : ℝ) + 2 = d := by exact_mod_cast elapsed
  calc
    _ ≤ ((2 + d - 4 : ℕ) : ℝ) + 2 := by rw [mul_comm depthScale]; exact add_le_add cost le_rfl
    _ = _ := elapsedReal

/-- The lower estimate uses a depth-two merger. The upper estimate holds at every depth. -/
theorem sharp_pointwise_merger_bounds (v : ℕ) (hv : 1 ≤ v) :
    depthScale * ((inverseHalvings v - 4 : ℕ) : ℝ) + 2 ≤ (worstExcess v : ℝ) ∧
      worstExcess v ≤ ⌈depthScale * ((inverseHalvings v + 2 : ℕ) : ℝ)⌉₊ + 2 := by
  obtain ⟨⟨r, worst⟩, greatest⟩ := worstExcess_isGreatest v
  have atTwo := greatest (show minExcess 2 v le_rfl ∈ excesses v from ⟨⟨2, le_rfl⟩, rfl⟩)
  constructor
  · exact (depth_two_lower v hv).trans (by exact_mod_cast atTwo)
  · rw [← worst]
    exact minExcess_upper r.val v r.property

/-- The earlier upper bound follows by monotonicity of the ceiling. -/
theorem pointwise_merger_bounds (v : ℕ) (hv : 1 ≤ v) :
    depthScale * ((inverseHalvings v - 4 : ℕ) : ℝ) + 2 ≤ (worstExcess v : ℝ) ∧
      worstExcess v ≤ ⌈depthScale * ((inverseHalvings v + 3 : ℕ) : ℝ)⌉₊ + 3 := by
  obtain ⟨lower, upper⟩ := sharp_pointwise_merger_bounds v hv
  have larger := Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (show ((inverseHalvings v + 2 : ℕ) : ℝ) ≤ ((inverseHalvings v + 3 : ℕ) : ℝ) by
      exact_mod_cast Nat.le_succ (inverseHalvings v + 2)) depthScale_pos.le)
  exact ⟨lower, by omega⟩

/-- A single explicit additive error for every positive ternary depth. -/
theorem merger_error_bound (v : ℕ) (hv : 1 ≤ v) :
    |(worstExcess v : ℝ) - depthScale * (inverseHalvings v : ℝ)| ≤ 4 * depthScale + 4 := by
  obtain ⟨lower, upper⟩ := sharp_pointwise_merger_bounds v hv
  have scale := depthScale_pos.le
  apply abs_le.mpr
  constructor
  · -- Passing from the truncated difference (H - 4)₊ to H costs at most four.
    have cut : inverseHalvings v ≤ (inverseHalvings v - 4) + 4 := by omega
    have cutReal : (inverseHalvings v : ℝ) ≤ ((inverseHalvings v - 4 : ℕ) : ℝ) + 4 := by
      exact_mod_cast cut
    linarith only [lower, mul_le_mul_of_nonneg_left cutReal scale]
  · -- Rounding the constructive deadline costs at most one more step.
    have upperReal : (worstExcess v : ℝ) ≤
        (⌈depthScale * ((inverseHalvings v + 2 : ℕ) : ℝ)⌉₊ : ℝ) + 2 := by exact_mod_cast upper
    have rounding := Nat.ceil_lt_add_one
      (mul_nonneg scale (Nat.cast_nonneg (α := ℝ) (inverseHalvings v + 2)))
    push_cast at upperReal rounding
    linarith only [upperReal, rounding, scale]

/-- Taking the maximum over depths preserves the same additive constant `B`. -/
private theorem worstExcess_le_iff (v : ℕ) (bound : ℝ) :
    (worstExcess v : ℝ) ≤ bound ↔
      ∀ r : ℕ, 2 ≤ r → ∃ j : ℕ, Merger r v j ∧ (j : ℝ) ≤ r + bound := by
  obtain ⟨⟨rMax, atMax⟩, greatest⟩ := worstExcess_isGreatest v
  constructor
  · intro upper r hr
    have member : minExcess r v hr ∈ excesses v := ⟨⟨r, hr⟩, rfl⟩
    have leMax : (minExcess r v hr : ℝ) ≤ worstExcess v := by exact_mod_cast greatest member
    refine ⟨_, (minExcess_spec r v hr).1, ?_⟩
    push_cast
    exact add_le_add le_rfl (leMax.trans upper)
  · intro deadlines
    obtain ⟨j, merger, upper⟩ := deadlines rMax rMax.property
    have delay := merger.delay rMax.property
    have cost := (minExcess_spec rMax.val v rMax.property).2 j merger
    have elapsed : rMax.val + minExcess rMax.val v rMax.property ≤ j := by omega
    rw [← atMax]
    have spent : (rMax.val : ℝ) + minExcess rMax.val v rMax.property ≤ j := by exact_mod_cast elapsed
    linarith only [spent, upper]

/-- Uniform slopes can be expressed using witness pairs, or using their worst minimum. -/
theorem worstExcess_coefficient_iff (c : ℝ) :
    (∃ B : ℝ, ∀ v : ℕ, 1 ≤ v → (worstExcess v : ℝ) ≤ c * v + B) ↔ UniformCoefficient c := by
  apply exists_congr
  intro B
  constructor
  · intro bound r v hr hv
    simpa only [← add_assoc] using (worstExcess_le_iff v _).1 (bound v hv) r hr
  · intro deadlines v hv
    exact (worstExcess_le_iff v _).2 fun r hr => by
      simpa only [← add_assoc] using deadlines r v hr hv

/-- A bounded difference between the two costs lets an additive constant absorb either one. -/
theorem uniform_coefficient_iff (c : ℝ) :
    UniformCoefficient c ↔
      (∃ D : ℝ, ∀ v : ℕ, 1 ≤ v → (inverseHalvings v : ℝ) * depthScale ≤ c * v + D) := by
  rw [← worstExcess_coefficient_iff]
  constructor
  · rintro ⟨B, deadline⟩
    refine ⟨B + (4 * depthScale + 4), fun v hv => ?_⟩
    have lower := (abs_le.mp (merger_error_bound v hv)).1
    linarith only [lower, deadline v hv]
  · rintro ⟨D, budget⟩
    refine ⟨D + (4 * depthScale + 4), fun v hv => ?_⟩
    have upper := (abs_le.mp (merger_error_bound v hv)).2
    linarith only [upper, budget v hv]

open Filter in
/-- The optimal uniform slope is an infimum over coefficients with an additive allowance. -/
theorem optimal_coefficient_eq_limsup :
    sInf {c : ℝ | UniformCoefficient c} =
      depthScale * limsup (fun v : ℕ => (inverseHalvings v : ℝ) / v) atTop := by
  have slopes : {c : ℝ | UniformCoefficient c} =
      {c : ℝ | ∃ B : ℝ, ∀ v : ℕ, 1 ≤ v → (inverseHalvings v : ℝ) * depthScale ≤ c * v + B} :=
    Set.ext uniform_coefficient_iff
  rw [slopes]
  exact additive_coefficient_eq_limsup _ inverseHalvings_le_self depthScale_pos

/-! ## Paper theorem -/

open Filter

local notation "M" => worstExcess
local notation "H" => inverseHalvings
local notation "γ" => depthScale

/-- The infimum of all slopes of uniform linear upper bounds on the merger excess. -/
theorem optimal_excess_coefficient_eq_limsup :
    sInf {c : ℝ | ∃ B : ℝ, ∀ v : ℕ, 1 ≤ v → (M v : ℝ) ≤ c * v + B} =
      γ * limsup (fun v : ℕ => (H v : ℝ) / v) atTop := by
  have same : {c : ℝ | ∃ B : ℝ, ∀ v : ℕ, 1 ≤ v → (M v : ℝ) ≤ c * v + B} =
      {c : ℝ | UniformCoefficient c} := Set.ext worstExcess_coefficient_iff
  rw [same, optimal_coefficient_eq_limsup]

/-- The paper's finite-depth estimate and its limiting coefficient. -/
theorem sharp_checkpoint_merger_theorem :
    (∀ v : ℕ, 1 ≤ v →
      γ * ((H v - 4 : ℕ) : ℝ) + 2 ≤ (M v : ℝ) ∧
      M v ≤ ⌈γ * ((H v + 2 : ℕ) : ℝ)⌉₊ + 2) ∧
    sInf {c : ℝ | ∃ B : ℝ, ∀ v : ℕ, 1 ≤ v → (M v : ℝ) ≤ c * v + B} =
      γ * limsup (fun v : ℕ => (H v : ℝ) / v) atTop :=
  ⟨sharp_pointwise_merger_bounds, optimal_excess_coefficient_eq_limsup⟩

end Collatz.CheckpointInverseTree
