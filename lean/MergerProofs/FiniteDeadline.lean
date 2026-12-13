module

public import MergerProofs.Construction

@[expose] public section

/-!
# A finite sub-two deadline

Read a single witness forward to 1. At an odd input with `p` odd steps and `t`
total steps left, its suffix supplies a path of cost at most `t - p`. Each
integer from 1 to 12,000 appears once as the remaining odd count at an odd input.
-/

namespace Collatz.CheckpointSubtwo

open CheckpointInverseTree CheckpointGrowingDepth

private def checkPath : ℕ → ℕ → ℕ → Bool
  | 0, p, x => decide (p = 0 ∧ x = 1)
  | t+1, p, x =>
    if x%2 = 0 then checkPath t p (T x)
    else decide (0 < p ∧ 15*(t+1) ≤ 26*p+156) && checkPath t (p-1) (T x)

private theorem checkPath_sound {t p x : ℕ} (pos : 0 < x) (checked : checkPath t p x = true) :
    oddCount (itinerary t x) = p ∧ T^[t] x = 1 ∧
      ∀ v ≤ p, 15*inverseHalvings v ≤ 11*v+156 := by
  induction t generalizing p x with
  | zero =>
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ x = 1 := of_decide_eq_true checked
    refine ⟨rfl, rfl, ?_⟩
    intro v hv
    have := inverseHalvings_le_self v
    omega
  | succ t ih =>
    by_cases even : x%2 = 0
    · have tail : checkPath t p (T x) = true := by simpa only [checkPath, ite_eq_left even] using checked
      obtain ⟨count, last, budget⟩ := ih (T_pos pos) tail
      exact ⟨by simpa only [itinerary, ite_eq_left even, oddCount] using count,
        by simpa only [Function.iterate_succ_apply] using last, budget⟩
    · simp only [checkPath, ite_eq_right even, Bool.and_eq_true, decide_eq_true_eq] at checked
      obtain ⟨⟨positiveCount, clock⟩, tail⟩ := checked
      obtain ⟨count, last, budget⟩ := ih (T_pos pos) tail
      have total : oddCount (itinerary (t+1) x) = p := by
        simp only [itinerary, ite_eq_right even, oddCount, count]
        omega
      have endOne : T^[t+1] x = 1 := by simpa only [Function.iterate_succ_apply] using last
      refine ⟨total, endOne, ?_⟩
      intro v hv
      by_cases same : v = p
      · subst v
        have cost := inverseHalvings_le_of_path pos (follows_itinerary (t+1) x)
          (by simpa only [itinerary_length] using endOne) total.ge
        rw [itinerary_length, total] at cost
        have enough := oddCount_le_length (itinerary (t+1) x)
        rw [itinerary_length, total] at enough
        omega
      · exact budget v (by omega)

/-- Starting at this integer and following the shortcut map suffices to verify the certificate. -/
def witness12000 : ℕ :=
  108053668852017766318586572380069929300922596773363317640509747479678139521257034877629868138873612767230631017988631871786371080380570703569882814346054872804898285632874998904816828000971493832393566882182250991390540704128233577073661535920228596519270814845602749622247278100704988497347057693416433522472576303

set_option maxRecDepth 300000 in
set_option maxHeartbeats 16000000 in
private theorem witness_checked : checkPath 20063 12000 witness12000 = true := by decide

/-- The actual forward orbit supplies a certified path to 1 at each of its odd suffixes. -/
theorem witness12000_spec :
    oddCount (itinerary 20063 witness12000) = 12000 ∧ T^[20063] witness12000 = 1 ∧
      ∀ v ≤ 12000, 15*inverseHalvings v ≤ 11*v+156 :=
  checkPath_sound (by decide : 0 < witness12000) witness_checked

private theorem extend_cost {p q : ℕ} (le : p ≤ q) : inverseHalvings q+p ≤ inverseHalvings p+q := by
  induction q, le using Nat.le_induction with
  | base => exact le_rfl
  | succ q _ ih => have := inverseHalvings_succ_le q; omega

/-- Above depth 12,000 the cycle at 1 preserves the saving of 3,937 halvings. -/
theorem persistent_saving_12000 {v : ℕ} (hv : 12000 ≤ v) : inverseHalvings v+3937 ≤ v := by
  obtain ⟨count, last, _⟩ := witness12000_spec
  have cost := inverseHalvings_le_of_path (by decide : 0 < witness12000)
    (follows_itinerary 20063 witness12000) (by simpa only [itinerary_length] using last) count.ge
  rw [itinerary_length, count] at cost
  have later := extend_cost hv
  omega

theorem extended_halving_bound {v : ℕ} (hv : v ≤ 14802) : 15*inverseHalvings v ≤ 11*v+156 := by
  by_cases early : v ≤ 12000
  · exact witness12000_spec.2.2 v early
  · have := persistent_saving_12000 (v := v) (by omega)
    omega

private theorem scale_upper : (31:ℝ)*depthScale ≤ 84 :=
  (log_threshold_iff 31 84).2 (by decide)

private theorem deadline_of_halving_bound {r v : ℕ} (hr : 2 ≤ r) (h : 15*inverseHalvings v ≤ 11*v+156) :
    ∃ j : ℕ, Merger r v j ∧ (j : ℝ) ≤ r+((11:ℝ)/15*depthScale)*v+37 := by
  refine ⟨_,sharp_inverse_tree_deadline hr v,?_⟩
  have cap : (15:ℝ)*inverseHalvings v ≤ 11*v+156 := by exact_mod_cast h
  have scaled := mul_le_mul_of_nonneg_right cap depthScale_pos.le
  have rounding := Nat.ceil_lt_add_one
    (mul_nonneg (by positivity : (0:ℝ) ≤ (inverseHalvings v+2 : ℕ)) depthScale_pos.le)
  push_cast at rounding ⊢
  linarith only [rounding,scaled,scale_upper]

/-- The improved lift converts the existing finite inverse path bound with additive loss 37. -/
theorem sharp_extended_checkpoint_deadline {r v : ℕ} (hr : 2 ≤ r) (hv : v ≤ 14802) :
    ∃ j : ℕ, Merger r v j ∧ (j : ℝ) ≤ r+((11:ℝ)/15*depthScale)*v+37 :=
  deadline_of_halving_bound hr (extended_halving_bound hv)

/-- The starting integer for the longer deadline certificate in the appendix. -/
def witness21512 : ℕ :=
  22303419552402017061412602913528361126466062413117435511936069591082862171505838326431325293379005219746171412786633109375516829087042085385857631473621845285947288752782633082754914948195086926730997110181184593041268504513647749853286024229096738533827638563324700697334200382979084817609027413482470697144700100395771710391347862634484204223593941896255638893561923665744527573161775179847378651677571727070000416903791639238541727217750893933165032008144681288305893787906950662096127354689161890391355059966886164705400478760457063046040766543022770251445604992709422911810275408655856089878331174950387276263361981712847826173486049185892165147495399877872453450841637580218013916304685864171670622438053573779653378624072628974933495

set_option maxRecDepth 300000 in
set_option maxHeartbeats 20000000 in
private theorem witness21512_checked : checkPath 36552 21512 witness21512 = true := by decide

/-- The path saves 6,472 halvings at depth 21,512. Padding it covers the remaining depths. -/
theorem halving_bound_24309 {v : ℕ} (hv : v ≤ 24309) :
    15 * inverseHalvings v ≤ 11 * v + 156 := by
  have positive : 0 < witness21512 := by decide
  obtain ⟨count, last, early⟩ := checkPath_sound positive witness21512_checked
  by_cases before : v ≤ 21512
  · exact early v before
  · have cost := inverseHalvings_le_of_path positive (follows_itinerary 36552 witness21512)
        (by simpa only [itinerary_length] using last) count.ge
    rw [itinerary_length, count] at cost
    have padded := extend_cost (show 21512 ≤ v by omega)
    omega

/-- The paper's finite deadline with the same slope and intercept at all opening depths. -/
theorem checkpoint_deadline_24309 {r v : ℕ} (hr : 2 ≤ r) (hv : v ≤ 24309) :
    ∃ j : ℕ, Merger r v j ∧ (j : ℝ) ≤ r + ((11 : ℝ) / 15 * depthScale) * v + 37 :=
  deadline_of_halving_bound hr (halving_bound_24309 hv)

end Collatz.CheckpointSubtwo
