module

public import MergerProofs.Construction
public import MergerProofs.LowerBound

@[expose] public section

/-!
# Recovering an inverse path from a merger

At opening depth two the common checkpoint constrains a suffix of the smaller
start’s trajectory. Its length bounds the minimum even-step cost of a path to 1.
-/

namespace Collatz.CheckpointInverseTree

open Branch CheckpointGrowingDepth CheckpointDepthBarrier TernaryTransport

/-- At binary depth two the checkpoint satisfies `16 * T^[4] x = 27*x + 23`.
Equating it with the affine formula for the four steps from `U` leaves six sources. -/
private theorem four_step_sources {x U : ℕ} (reset : Follows [.K,.K,.J,.K] x)
    (meet : T^[4] U = T^[4] x) :
    U = 27*x+23 ∨ U = 9*x+5 ∨ U = 9*x+7 ∨ U = 3*x+1 ∨ U = 3*x+2 ∨ U = x := by
  have base := affine_certificate _ _ reset
  change 16*T^[4] x = 27*x+23 at base
  let w := itinerary 4 U
  have len : w.length = 4 := itinerary_length _ _
  have aff := affine_certificate w U (follows_itinerary 4 U)
  rw [len,meet] at aff
  replace aff := aff.symm.trans base
  clear_value w
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp len
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [oddCount, offset] at aff <;> omega

/-- For each source `3^h*x + D`, the positive remainder `D` reaches 1 with
at most `h+4` halvings. Each row supplies `h`, `D`, and the path length `t`. -/
private theorem four_step_tails {x U : ℕ} (reset : Follows [.K,.K,.J,.K] x)
    (meet : T^[4] U = T^[4] x) :
    ∃ h D t : ℕ, U = 3^h*x+D ∧ D < 3^h ∧
      (D = 0 ∨ (T^[t] D = 1 ∧ t ≤ oddCount (itinerary t D)+h+4)) := by
  rcases four_step_sources reset meet with at23 | at5 | at7 | at1 | at2 | at0
  · exact ⟨3, 23, 11, at23, by decide, Or.inr (by decide)⟩
  · exact ⟨2,  5,  4, at5,  by decide, Or.inr (by decide)⟩
  · exact ⟨2,  7, 11, at7,  by decide, Or.inr (by decide)⟩
  · exact ⟨1,  1,  0, at1,  by decide, Or.inr (by decide)⟩
  · exact ⟨1,  2,  1, at2,  by decide, Or.inr (by decide)⟩
  · exact ⟨0,  0,  0, by simpa using at0, by decide, Or.inl rfl⟩

/-- Append the short path from the remainder to 1. Its extra halvings cost at
most `h+4`. The suffix already contains `v+h` odd steps. -/
private theorem reset_suffix_length {w : List Branch} {y D t v h : ℕ}
    (positive : 0 < y) (follows : Follows w y) (ends : T^[w.length] y = D)
    (odds : oddCount w = v+h)
    (tail : D = 0 ∨ (T^[t] D = 1 ∧ t ≤ oddCount (itinerary t D) + h + 4)) :
    v + (inverseHalvings v - 4) ≤ w.length := by
  have remPos : 0 < D := ends ▸ iterate_pos _ _ positive
  obtain ⟨endAtOne, tailCost⟩ := tail.resolve_left remPos.ne'
  let b := itinerary t D
  have tailLength : b.length = t := itinerary_length _ _
  have wholePath : Follows (w ++ b) y :=
    (follows_append _ _ _).2 ⟨follows, by rw [ends]; exact follows_itinerary _ _⟩
  have wholeEnd : T^[(w ++ b).length] y = 1 := by
    rw [List.length_append, Nat.add_comm, Function.iterate_add_apply, ends, tailLength, endAtOne]
  have wholeOdds : oddCount (w ++ b) = v + h + oddCount b := by rw [oddCount_append, odds]
  have minCost := inverseHalvings_le_of_path positive wholePath wholeEnd
    (show v ≤ oddCount (w ++ b) by omega)
  rw [List.length_append, tailLength, wholeOdds] at minCost
  change t ≤ oddCount b + h + 4 at tailCost
  have suffixLength := oddCount_le_length w
  omega

/-- Already for r = 2 every smaller-root merger imposes an inverse-tree
cost. The four extra halvings come from the finite list of reset tails. -/
theorem inverse_cost_of_merger {x z j v : ℕ} (zp : 0 < z) (small : z < x)
    (vp : 0 < v) (divides : 3^v ∣ x) (reset : Follows [.K,.K,.J,.K] x)
    (meet : T^[j] z = T^[4] x) :
    ((inverseHalvings v-4 : ℕ) : ℝ)*depthScale ≤ (j-4 : ℕ) := by
  have delay := CheckpointRate.checkpoint_ternary_delay (r := 2) (by decide) zp small reset meet
  -- Cut the competing orbit four steps before the common endpoint.
  let l := j - 4
  have lastFour : T^[4] (T^[l] z) = T^[4] x := by
    rw [← Function.iterate_add_apply, show 4+l = j by dsimp [l]; omega, meet]
  obtain ⟨h, D, t, source, width, tail⟩ := four_step_tails reset lastFour
  obtain ⟨q, xq⟩ := divides
  have multiple : 3^h * x = 3^(v+h) * q := by rw [xq, pow_add]; ring
  have endpoint : T^[(itinerary l z).length] z = 3^h * x + D := by
    rwa [itinerary_length]
  -- Removing the ternary multiple leaves a positive orbit segment from y to D.
  obtain ⟨a, w, y, split, _, odds, positive, start, follows, ends⟩ :=
    interval_inverse_suffix small (by omega : 0 < v+h) (follows_itinerary l z) endpoint width multiple
  have lengths := congrArg List.length split
  simp only [itinerary_length, List.length_append] at lengths
  have suffixLength := reset_suffix_length positive follows ends odds tail

  -- The suffix supplies the cost, while growth on the prefix bounds its binary scale.
  have growth := PhaseBounds.shifted_iterate_growth a.length z
  rw [start] at growth
  have binary : 2^l < 3^(a.length+v) := by
    apply Nat.lt_of_mul_lt_mul_right (a := q)
    calc
      2^l * q = 2^a.length * (2^w.length * q) := by rw [lengths, pow_add]; ring
      _ < 2^a.length * (2^w.length * q + y + 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ ≤ 3^a.length * (z+1) := growth
      _ ≤ 3^a.length * x := Nat.mul_le_mul_left _ small
      _ = 3^(a.length+v) * q := by rw [xq, pow_add]; ring
  apply (log_threshold_iff _ _).2
  calc
    _ ≤ 3^(a.length+v) * 3^(inverseHalvings v-4) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ binary.le
    _ = 3^(a.length+v+(inverseHalvings v-4)) := (pow_add ..).symm
    _ ≤ 3^l := Nat.pow_le_pow_right (by decide) (by omega)

end Collatz.CheckpointInverseTree
