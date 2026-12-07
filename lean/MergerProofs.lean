module

public import MergerProofs.PrimeCofactors
public import MergerProofs.FiniteDeadline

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
The finite witness and prime-cofactor results have separate imports.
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
