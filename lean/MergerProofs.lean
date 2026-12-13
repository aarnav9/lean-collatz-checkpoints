module

public import MergerProofs.ClockCounts
public import MergerProofs.CriticalClockDensity
public import MergerProofs.InverseDepthEntropy
public import MergerProofs.InverseHeightScales
public import MergerProofs.InverseWindowImprovement
public import MergerProofs.FiniteDeadline
public import MergerProofs.FlatDepths
public import MergerProofs.InverseCostPacking

@[expose] public section

/-!
# Checkpoint mergers in the shortcut Collatz map

An odd step sends `x` to `(3*x+1)/2`. An even step halves `x`. Choose an opening
depth `r ≥ 2` and a ternary depth `v ≥ 1`. The larger start has `ν₂(x+1) = r`
and `ν₃(x) = v`. It takes `r` odd steps, one even step and one odd step to its
checkpoint. A merger means that a smaller positive start reaches that value in `j` steps.

* `M v` takes the least possible `j-r` over pairs of starts at each `r`, then takes
  the maximum over `r`. The starts are chosen separately for each pair of depths.
* `H v` is the fewest even steps on a positive path ending at 1 with exactly `v` odd
  steps. A path may visit 1 along the way.
* `γ = log 3 / log (3/2)`. Subtraction in `H v - 4` is truncated at zero.

`InversePaths.lean` supplies the lower estimate at depth two. `Construction.lean`
constructs an entire progression of mergers at each eligible integer clock.
`InverseTree.lean` states `sharp_checkpoint_merger_theorem`, including the
limiting coefficient. Its finite upper bound on the excess is `⌈γ (H v + 2)⌉ + 2`.
`ExactClocks.lean` proves `M v = minExcess 2 v` at every positive depth.
Every excess from this minimum onward works with prime cofactors at all opening depths.
`ClockSufficiency.lean` gives a sufficient class of smaller visitors at each feasible clock.
-/

namespace Collatz.CheckpointInverseTree

open Filter

local notation "M" => worstExcess
local notation "H" => inverseHalvings
local notation "γ" => depthScale

/-- Earlier form of the finite-depth estimate and limiting coefficient. -/
theorem checkpoint_merger_theorem :
    (∀ v : ℕ, 1 ≤ v →
      γ * ((H v - 4 : ℕ) : ℝ) + 2 ≤ (M v : ℝ) ∧
      M v ≤ ⌈γ * ((H v + 3 : ℕ) : ℝ)⌉₊ + 3) ∧
    sInf {c : ℝ | ∃ B : ℝ, ∀ v : ℕ, 1 ≤ v → (M v : ℝ) ≤ c * v + B} =
      γ * limsup (fun v : ℕ => (H v : ℝ) / v) atTop :=
  ⟨pointwise_merger_bounds, optimal_excess_coefficient_eq_limsup⟩

/-- The starts 1275 and 1007 reach 2153 after four and ten steps respectively.
The opening depth is two, so this pair has excess eight. -/
theorem merger_1275_1007 : Merger 2 1 10 := by
  refine ⟨1275, 1007, by decide, by decide, ?_, ?_, ?_, by decide⟩
  · exact CheckpointGrowingDepth.padicValNat_two_of_two_pow_mul_odd (u := 319) (by decide) (by decide)
  · exact CheckpointGrowingDepth.padicValNat_three_of_three_pow_mul_unit (δ := 425) (by decide) (by decide)
  · exact ⟨rfl, rfl, rfl, rfl, trivial⟩

/-- The witness extends to a complete parity class of smaller visitors.
Both displayed clocks reach the same arithmetic progression of checkpoints. -/
theorem merger_1275_1007_progression (t : ℕ) :
    T^[10] (1007+1024*t) = 2153+2187*t ∧ T^[4] (1275+1296*t) = 2153+2187*t ∧
      MergerAt 2 1 10 (1275+1296*t) := by
  have left := residue_lift [.K,.K,.J,.K] 1275 (81*t) ⟨rfl, rfl, rfl, rfl, trivial⟩
  change Follows [.K,.K,.J,.K] (16*(81*t)+1275) ∧
    T^[4] (16*(81*t)+1275) = 27*(81*t)+2153 at left
  rw [show 16*(81*t)+1275 = 1275+1296*t by ring, show 27*(81*t)+2153 = 2153+2187*t by ring] at left
  have right := (residue_lift _ 1007 t (follows_itinerary 10 1007)).2
  change T^[10] (1024*t+1007) = 2187*t+2153 at right
  rw [Nat.add_comm (1024*t), Nat.add_comm (2187*t)] at right
  refine ⟨right, left.2, 1007+1024*t, by omega, by omega, ?_, ?_, left.1, right.trans left.2.symm⟩
  · exact CheckpointGrowingDepth.padicValNat_two_of_two_pow_mul_odd (u := 319+324*t)
      (by omega) (by norm_num; omega)
  · exact CheckpointGrowingDepth.padicValNat_three_of_three_pow_mul_unit (δ := 425+432*t)
      (by omega) (by ring)

set_option maxRecDepth 8192 in
private theorem nine_step_table : ∀ s : Fin 512,
    let B := 3^oddCount (itinerary 9 s.val)
    (16*B ≤ 27*512 ∧ 16*T^[9] s.val ≤ 27*s.val+23) ∨
      (81 ∣ B ∧ (16*T^[9] s.val)%81 ≠ 23) := by decide

/-- On each parity class modulo 512, the affine slope and intercept exclude a
smaller visitor at time nine, or the endpoint has the wrong residue modulo 81. -/
private theorem no_nine_step_merger : ¬ Merger 2 1 9 := by
  rintro ⟨x, z, zp, small, _, ternary, reset, meet⟩
  have divides : 3^1 ∣ x := ternary ▸ Valuation.pow_dvd
  obtain ⟨q, xq⟩ := divides
  change x = 3*q at xq
  have checkpoint := affine_certificate _ _ reset
  change 16*T^[4] x = 27*x+23 at checkpoint
  let s := z%512
  let t := z/512
  have split : z = 512*t+s := by dsimp [s, t]; omega
  have lifted := (residue_lift _ s t (follows_itinerary 9 s)).2
  rw [itinerary_length, show (2:ℕ)^9 = 512 by decide, ← split] at lifted
  let B := 3^oddCount (itinerary 9 s)
  have balance : (16*B)*t + 16*T^[9] s = 27*x+23 := by
    rw [← checkpoint, ← meet, lifted, Nat.mul_add, ← Nat.mul_assoc]
  obtain ⟨slope, intercept⟩ | ⟨dividesB, wrong⟩ := nine_step_table ⟨s, Nat.mod_lt _ (by decide)⟩
  · change 16*B ≤ 27*512 at slope
    change 16*T^[9] s ≤ 27*s+23 at intercept
    have scaled := Nat.mul_le_mul_right t slope
    have bound : 27*x+23 ≤ 27*z+23 := calc
      _ = _ := balance.symm
      _ ≤ (27*512)*t + (27*s+23) := Nat.add_le_add scaled intercept
      _ = _ := by rw [split]; ring
    omega
  · have term : 81 ∣ (16*B)*t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dividesB 16) t
    obtain ⟨d, hd⟩ := term
    rw [hd, xq] at balance
    change (16*T^[9] s)%81 ≠ 23 at wrong
    omega

/-- At ternary depth one the first common excess is exactly eight. If any
excess below eight worked at depth two, excess seven would work there as well. -/
theorem minExcess_two_one : minExcess 2 1 le_rfl = 8 := by
  have upper := (minExcess_spec 2 1 le_rfl).2 _ merger_1275_1007
  have lower : ¬ minExcess 2 1 le_rfl ≤ 7 := fun early =>
    no_nine_step_merger ((progression_iff_minExcess_le le_rfl (by decide)).mpr early).merger
  omega

/-- The smaller visitors in the explicit first-clock family form a sufficient
set even after any finite initial segment is discarded. -/
theorem convergence_iff_on_1007 (N : ℕ) :
    (∀ m > 0, Converges m) ↔ ∀ t : ℕ, N < 1007+1024*t → Converges (1007+1024*t) :=
  convergence_iff_on_parity_class (b := 1007) (j := 10) (by decide) N

private theorem orbit_of_one_or_two {y : ℕ} (start : y = 1 ∨ y = 2) (j : ℕ) :
    T^[j] y = 1 ∨ T^[j] y = 2 := by
  induction j with
  | zero => exact start
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with atOne | atTwo
    · rw [atOne]; decide
    · rw [atTwo]; decide

/-- The depth-two reset from 27 reaches 47. Each smaller positive start misses
47 for sixteen steps and reaches the cycle 1 → 2 → 1 by that time. -/
theorem no_smaller_merger_for_27 {z j : ℕ} (positive : 0 < z) (smaller : z < 27) :
    T^[j] z ≠ T^[4] 27 := by
  change T^[j] z ≠ 47
  have finiteCheck : ∀ n : Fin 27, 0 < n.val →
      (∀ t : Fin 16, T^[t.val] n.val ≠ 47) ∧
      (T^[16] n.val = 1 ∨ T^[16] n.val = 2) := by decide
  obtain ⟨misses, reachesCycle⟩ := finiteCheck ⟨z, smaller⟩ positive
  by_cases early : j < 16
  · exact misses ⟨j, early⟩
  · have split : T^[j] z = T^[j - 16] (T^[16] z) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : 16 ≤ j)]
    rw [split]
    have cycle : T^[16] z = 1 ∨ T^[16] z = 2 := reachesCycle
    rcases orbit_of_one_or_two cycle (j - 16) with atOne | atTwo
    · rw [atOne]; decide
    · rw [atTwo]; decide

end Collatz.CheckpointInverseTree
