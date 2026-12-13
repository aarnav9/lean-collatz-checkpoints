module

public import MergerProofs.PrimeCofactors
public import MergerProofs.ProgressionCriterion
public import ResiduePressure.SmallerRoot
public import ResiduePressure.RunCounts
public import Mathlib.RingTheory.ZMod.UnitsCyclic

@[expose] public section

/-!
# Prescribing the common tail of a checkpoint merger

On a cofactor progression the checkpoints fill a single class modulo a power
of three. The last reset step is odd, so the class consists of units modulo
three. Powers of two run through all units at every ternary depth.
-/

namespace Collatz.CheckpointInverseTree

open Branch

/-- The multiplicative order of two at the ternary precision used by the reset. -/
theorem orderOf_two_mod_three_pow (h : ℕ) :
    orderOf (2 : ZMod (3^(h+1))) = 2*3^h := by
  let reduce := ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero h)) (ZMod 3)
  have atThree : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have even : 2 ∣ orderOf (2 : ZMod (3^(h+1))) := by
    have image := orderOf_map_dvd reduce.toMonoidHom (2 : ZMod (3^(h+1)))
    change orderOf (reduce 2) ∣ _ at image
    simpa only [map_ofNat, atThree] using image
  have square : orderOf ((2 : ZMod (3^(h+1)))^2) = 3^h := by
    convert ZMod.orderOf_one_add_prime Nat.prime_three (by decide) h using 1
    norm_num
  rw [orderOf_pow_of_dvd (by decide) even] at square
  omega

/-- Exactly one exponent class scales one ternary unit to another. -/
theorem dyadic_exponents_mod_three_pow (h : ℕ) {u c : ℕ}
    (hu : ¬ 3 ∣ u) (hc : ¬ 3 ∣ c) :
    ∃ e₀ < 2*3^h, ∀ e : ℕ,
      2^e*u ≡ c [MOD 3^(h+1)] ↔ e ≡ e₀ [MOD 2*3^h] := by
  let M := 3^(h+1)
  let g := ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 3).pow_right (h+1))
  let U := ZMod.unitOfCoprime u ((Nat.prime_three.coprime_iff_not_dvd.mpr hu).symm.pow_right (h+1))
  let C := ZMod.unitOfCoprime c ((Nat.prime_three.coprime_iff_not_dvd.mpr hc).symm.pow_right (h+1))
  have period : orderOf g = 2*3^h := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime]
    exact orderOf_two_mod_three_pow h
  have generates : Subgroup.zpowers g = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, period, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ Nat.prime_three]
    omega
  obtain ⟨i, hi⟩ : C * U⁻¹ ∈ Submonoid.powers g :=
    mem_powers_iff_mem_zpowers.mpr (generates ▸ Subgroup.mem_top _)
  change g^i = C * U⁻¹ at hi
  have atBase : g^(i % orderOf g) * U = C := by
    rw [pow_mod_orderOf, hi, inv_mul_cancel_right]
  refine ⟨i % orderOf g, period ▸ Nat.mod_lt _ (orderOf_pos g), ?_⟩
  intro e
  have cast : 2^e*u ≡ c [MOD M] ↔ g^e * U = C := by
    rw [← ZMod.natCast_eq_natCast_iff, ← Units.val_inj]
    simp [g, U, C, M]
  rw [cast, ← atBase, mul_right_cancel_iff, pow_eq_pow_iff_modEq, period]

/-- The last letter of the reset gives the same unit residue at every depth. -/
theorem checkpoint_mod_three {x r : ℕ} (reset : Follows (List.replicate r .K ++ [.J,.K]) x) :
    (T^[r+2] x) % 3 = 2 := by
  have tail := ((follows_append _ _ _).mp reset).2
  have odd := two_mul_T_odd tail.2.1
  simp only [List.length_replicate] at odd
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  omega

/-- Moving the start by one period of the cofactor moves the checkpoint by
exactly one period of its ternary class. -/
theorem checkpoint_on_progression {x r : ℕ} (reset : Follows (List.replicate r .K ++ [.J,.K]) x)
    (s k : ℕ) :
    T^[r+2] (x + 2^(r+2)*3^s*k) = T^[r+2] x + 3^(r+s+1)*k := by
  have lifted := (residue_lift _ x (3^s*k) reset).2
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    TernaryTransport.oddCount_append, ResiduePressure.oddCount_replicate_K, oddCount] at lifted
  rw [show x + 2^(r+2)*3^s*k = 2^(r+2)*(3^s*k)+x by ring, lifted]
  ring_nf

/-- All exponents giving a checkpoint followed by pure halvings to the target.
The lower cutoff is exactly the first checkpoint of the progression. -/
theorem checkpoint_halving_exponents {x r u : ℕ}
    (reset : Follows (List.replicate r .K ++ [.J,.K]) x) (s : ℕ) (unit : ¬ 3 ∣ u) :
    ∃ e₀ < 2*3^(r+s), ∀ e : ℕ,
      (∃ k : ℕ, T^[r+2] (x + 2^(r+2)*3^s*k) = 2^e*u) ↔
        T^[r+2] x ≤ 2^e*u ∧ e ≡ e₀ [MOD 2*3^(r+s)] := by
  have residue := checkpoint_mod_three reset
  obtain ⟨e₀, bound, exponents⟩ :=
    dyadic_exponents_mod_three_pow (r+s) unit (show ¬ 3 ∣ T^[r+2] x by omega)
  refine ⟨e₀, bound, fun e => ?_⟩
  simp only [checkpoint_on_progression reset]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨by omega, (exponents e).mp ?_⟩
    rw [← hk]
    exact (Nat.modEq_add_modulus_mul_iff.mpr Nat.ModEq.rfl).symm
  · rintro ⟨large, congr⟩
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add large).mp ((exponents e).mpr congr).symm
    exact ⟨k, hk.symm⟩

/-- The same progression of larger starts works for every subsequent target.
Its index and the compatible halving exponents can then be chosen for each target. -/
theorem MergerProgression.common_tails {r v j : ℕ} (family : MergerProgression r v j) :
    ∃ x₀ s : ℕ,
      (∀ k : ℕ, MergerAt r v j (x₀ + 2^(r+2)*3^s*k)) ∧
      ∀ u : ℕ, ¬ 3 ∣ u → ∃ e₀ < 2*3^(r+s), ∀ e : ℕ,
        (∃ k : ℕ, T^[r+2] (x₀ + 2^(r+2)*3^s*k) = 2^e*u) ↔
          T^[r+2] x₀ ≤ 2^e*u ∧ e ≡ e₀ [MOD 2*3^(r+s)] := by
  obtain ⟨a, b, _, works⟩ := family
  obtain ⟨_, _, _, _, _, reset, _⟩ := works b le_rfl Nat.ModEq.rfl
  refine ⟨3^v*b, v+a, fun k => ?_, fun _ => checkpoint_halving_exponents reset (v+a)⟩
  let m := 3^a*2^(r+2)
  have same : b + m*k ≡ b [MOD m] := (Nat.modEq_add_modulus_mul_iff.mpr Nat.ModEq.rfl).symm
  have merger := works (b + m*k) (by omega) same
  convert merger using 1
  dsimp [m]
  rw [pow_add]
  ring

/-- A larger start and a smaller visitor above the cutoff, meeting at a
checkpoint from which exactly `e` successive halvings reach `u`. -/
def MergerTo (r v j u N : ℕ) : Prop :=
  ∃ x z e : ℕ, N < z ∧ z < x ∧ MergerAt r v j x ∧
    T^[j] z = T^[r+2] x ∧ T^[r+2] x = 2^e*u

private theorem halve_to_target (e u : ℕ) : T^[e] (2^e*u) = u := by
  rw [← mul_left_iterate_apply (n := e) 2 u]
  exact Function.LeftInverse.iterate (f := eta) T_eta e u

/-- Both starts follow the prescribed common tail at their respective clocks. -/
theorem MergerTo.reaches_target {r v j u N : ℕ} (pair : MergerTo r v j u N) :
    ∃ x z e : ℕ, N < z ∧ z < x ∧ MergerAt r v j x ∧ T^[j] z = T^[r+2] x ∧
      T^[(r+2)+e] x = u ∧ T^[j+e] z = u := by
  obtain ⟨x, z, e, large, small, merger, meet, tail⟩ := pair
  refine ⟨x, z, e, large, small, merger, meet, ?_, ?_⟩
  · rw [Nat.add_comm, Function.iterate_add_apply, tail, halve_to_target]
  · rw [Nat.add_comm, Function.iterate_add_apply, meet, tail, halve_to_target]

/-- One window of halving counts works for every ternary unit simultaneously.
Its width depends only on the chosen progression. The cutoff on both starts
can move the window farther along the orbit. -/
theorem MergerProgression.uniform_halving_window {r v j : ℕ} (family : MergerProgression r v j) :
    ∃ P > 0, ∀ N : ℕ, ∃ E : ℕ, ∀ u : ℕ, ¬ 3 ∣ u → ∃ e x z : ℕ,
      E ≤ e ∧ e < E+P ∧ N < z ∧ z < x ∧ MergerAt r v j x ∧
      T^[j] z = T^[r+2] x ∧ T^[r+2] x = 2^e*u := by
  obtain ⟨x₀, s, mergers, tails⟩ := family.common_tails
  let P := 2*3^(r+s)
  have periodPos : 0 < P := by dsimp [P]; positivity
  refine ⟨P, periodPos, fun N => ?_⟩
  let L := max (T^[r+2] x₀) (3^j*(N+1))
  refine ⟨P*L, fun u unit => ?_⟩
  obtain ⟨e₀, bound, exponents⟩ := tails u unit
  let e := e₀ + P*L
  have congr : e ≡ e₀ [MOD P] := (Nat.modEq_add_modulus_mul_iff.mpr Nat.ModEq.rfl).symm
  have high : L ≤ 2^e*u := calc
    L ≤ P*L := Nat.le_mul_of_pos_left _ periodPos
    _ ≤ e := Nat.le_add_left _ _
    _ ≤ 2^e := e.lt_two_pow_self.le
    _ ≤ 2^e*u := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨k, tail⟩ := (exponents e).mpr ⟨(le_max_left ..).trans high, congr⟩
  obtain ⟨z, _, small, _, _, _, meet⟩ := mergers k
  change e₀ < P at bound
  refine ⟨e, _, z, Nat.le_add_left _ _, by dsimp [e]; omega, ?_, small, mergers k, meet, tail⟩
  have growth := PhaseBounds.shifted_iterate_growth j z
  rw [meet, tail] at growth
  have lower : 3^j*(N+1) < 3^j*(z+1) := calc
    _ ≤ 2^e*u := (le_max_right ..).trans high
    _ < 2^e*u+1 := Nat.lt_succ_self _
    _ ≤ 2^j*(2^e*u+1) := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ _ := growth
  have := Nat.lt_of_mul_lt_mul_left lower
  omega

/-- The allowable halving targets at a fixed merger clock are exactly the
integers prime to three, even when both starts must exceed an arbitrary cutoff. -/
theorem MergerProgression.target_iff {r v j : ℕ} (family : MergerProgression r v j) (u N : ℕ) :
    MergerTo r v j u N ↔ ¬ 3 ∣ u := by
  constructor
  · rintro ⟨x, z, e, _, _, ⟨_, _, _, _, _, reset, _⟩, _, tail⟩ divides
    have residue := checkpoint_mod_three reset
    have bad : 3 ∣ T^[r+2] x := tail ▸ dvd_mul_of_dvd_right divides _
    omega
  · intro unit
    obtain ⟨_, _, windows⟩ := family.uniform_halving_window
    obtain ⟨_, window⟩ := windows N
    obtain ⟨e, x, z, _, _, pair⟩ := window u unit
    exact ⟨x, z, e, pair⟩

/-- Arbitrarily large genuinely convergent pairs at each clock of the construction. -/
theorem convergent_mergers_at_clock {r v n : ℕ} (hr : 2 ≤ r)
    (clock : ((inverseHalvings v+2 : ℕ) : ℝ)*depthScale ≤ n) (N : ℕ) :
    ∃ x z e : ℕ, N < z ∧ z < x ∧ MergerAt r v (r+n+2) x ∧ T^[r+n+2] z = T^[r+2] x ∧
      T^[(r+2)+e] x = 1 ∧ T^[(r+n+2)+e] z = 1 :=
  (((merger_progression_at_clock hr clock).target_iff 1 N).mpr (by decide)).reaches_target

/-- Every larger start with a smaller positive visitor is excluded from being
the least positive integer whose orbit misses one. -/
theorem MergerAt.not_least {r v j x : ℕ} (merger : MergerAt r v j x) :
    ¬ ParityPressure.LeastCounterexample x := by
  obtain ⟨z, positive, smaller, _, _, _, meet⟩ := merger
  exact fun least => smaller.not_ge (least.le_of_common_state ⟨r+2, rfl⟩ ⟨j, meet⟩ positive)

/-- One may remove the larger starts of any chosen collection of merger
clocks from a strong-induction proof of convergence. -/
theorem convergence_iff_outside_merger_starts (clocks : ℕ → ℕ → ℕ → Prop) :
    (∀ m > 0, Converges m) ↔
      ∀ x > 0, (∀ r v j, clocks r v j → ¬ MergerAt r v j x) → Converges x := by
  constructor
  · exact fun all x positive _ => all x positive
  · intro outside x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      intro positive
      by_cases hit : ∃ r v j, clocks r v j ∧ MergerAt r v j x
      · obtain ⟨r, _, j, _, z, zp, small, _, _, _, meet⟩ := hit
        exact merges_converges ⟨_, ⟨j, meet⟩, r+2, rfl⟩ (ih z small zp)
      · exact outside x positive fun r v j clock merger => hit ⟨r, v, j, clock, merger⟩

/-- Every positive orbit meets both sides of a pair at this clock, even if
both starts are required to exceed a prescribed bound. -/
theorem MergerProgression.covers_orbits {r v j : ℕ} (family : MergerProgression r v j)
    {m : ℕ} (positive : 0 < m) (N : ℕ) :
    ∃ x z : ℕ, N < z ∧ z < x ∧ MergerAt r v j x ∧ T^[j] z = T^[r+2] x ∧
      Merges m x ∧ Merges m z := by
  obtain ⟨k, a, ⟨b, odd⟩, split⟩ := Nat.exists_eq_two_pow_mul_odd positive.ne'
  have step := two_mul_T_odd (x := a) (by omega)
  have unit : ¬ 3 ∣ T a := by omega
  have visit : Reaches m (T a) :=
    ⟨k+1, by rw [Function.iterate_succ_apply', split, halve_to_target]⟩
  obtain ⟨x, z, e, large, small, merger, meet, fromX, fromZ⟩ :=
    (((family.target_iff (T a) N).mpr unit).reaches_target)
  exact ⟨x, z, large, small, merger, meet, ⟨_, visit, _, fromX⟩, ⟨_, visit, _, fromZ⟩⟩

/-- Convergence of just the smaller visitors above any cutoff at one
progression clock is equivalent to convergence of every positive orbit. -/
theorem MergerProgression.smaller_roots_sufficient {r v j : ℕ} (family : MergerProgression r v j)
    (N : ℕ) :
    (∀ m > 0, Converges m) ↔
      ∀ x z : ℕ, N < z → z < x → MergerAt r v j x → T^[j] z = T^[r+2] x → Converges z := by
  constructor
  · exact fun all _ _ large _ _ _ => all _ (by omega)
  · intro roots m positive
    obtain ⟨x, z, large, small, merger, meet, _, common⟩ := family.covers_orbits positive N
    obtain ⟨y, fromM, fromZ⟩ := common
    exact merges_converges ⟨y, fromZ, fromM⟩ (roots x z large small merger meet)

/-- Unbounded witnesses at one clock are equivalent to a full reduced cofactor
progression there. The two incoming parity words suffice for the implication. -/
theorem merger_progression_iff_unbounded {r v j : ℕ} (hr : 1 ≤ r) :
    MergerProgression r v j ↔ ∀ N : ℕ, ∃ x > N, MergerAt r v j x := by
  constructor
  · intro family N
    obtain ⟨x, z, _, large, small, merger, _, _⟩ := (family.target_iff 1 N).mpr (by decide)
    exact ⟨x, large.trans small, merger⟩
  · intro unbounded
    obtain ⟨x, large, merger⟩ := unbounded (2^(r+2)*(3^j-2^j))
    exact merger.progression_of_large hr large.le

/-- A fixed clock has unbounded witnesses exactly when it has arbitrarily
large pairs for every allowed halving target, including the target one. -/
theorem unbounded_mergers_iff_targets {r v j : ℕ} (hr : 1 ≤ r) :
    (∀ N : ℕ, ∃ x > N, MergerAt r v j x) ↔
      ∀ u : ℕ, ¬ 3 ∣ u → ∀ N : ℕ, MergerTo r v j u N := by
  constructor
  · intro large u unit N
    exact (((merger_progression_iff_unbounded hr).mpr large).target_iff u N).mpr unit
  · intro targets N
    obtain ⟨x, _, _, large, small, merger, _, _⟩ := targets 1 (by decide) N
    exact ⟨x, large.trans small, merger⟩

/-- The existence of arbitrarily large convergent pairs at this clock can be
decided by testing one finite block for ordinary smaller visitors. -/
theorem finite_window_iff_targets {r v j : ℕ} (hr : 1 ≤ r) :
    (∃ x : ℕ, mergerCutoff r j ≤ x ∧ x < mergerCutoff r j + mergerPeriod r v j ∧
      MergerAt r v j x) ↔ ∀ u : ℕ, ¬ 3 ∣ u → ∀ N : ℕ, MergerTo r v j u N := by
  constructor
  · rintro ⟨x, large, _, merger⟩ u unit N
    have family := merger.progression_of_large hr (by unfold mergerCutoff at large; omega)
    exact (family.target_iff u N).mpr unit
  · intro targets
    let B := mergerCutoff r j
    let P := mergerPeriod r v j
    have Ppos : 0 < P := by dsimp [P, mergerPeriod]; positivity
    obtain ⟨x, large, merger⟩ := (unbounded_mergers_iff_targets hr).mpr targets B
    let y := B + (x-B)%P
    have same : y ≡ x [MOD P] := by
      calc
        y ≡ B + (x-B) [MOD P] := (Nat.mod_modEq _ _).add_left B
        _ = x := by omega
    have low : B ≤ y := Nat.le_add_right _ _
    exact ⟨y, low, Nat.add_lt_add_left (Nat.mod_lt _ Ppos) _,
      (merger_starts_periodic low large.le same).mpr merger⟩

private theorem unbounded_of_prime_cofactors {r v j d u : ℕ}
    (supply : ∀ N : ℕ, ∃ p > N, p.Prime ∧ p ≡ u [MOD d] ∧ MergerAt r v j (3^v*p)) :
    ∀ N : ℕ, ∃ x > N, MergerAt r v j x := by
  intro N
  obtain ⟨p, large, _, _, merger⟩ := supply N
  exact ⟨_, large.trans_le (Nat.le_mul_of_pos_left _ (by positivity)), merger⟩

/-- Every clock in the depth-two-plus-seventeen range supports every allowed
halving target with both starts arbitrarily large. -/
theorem targets_at_every_excess_from_depth_two {v k r : ℕ} (hv : 1 ≤ v)
    (late : minExcess 2 v le_rfl + 17 ≤ k) (hr : 2 ≤ r) :
    ∀ u : ℕ, ¬ 3 ∣ u → ∀ N : ℕ, MergerTo r v (r+k) u N := by
  apply (unbounded_mergers_iff_targets (by omega : 1 ≤ r)).mp
  exact unbounded_of_prime_cofactors (prime_mergers_at_every_excess_from_depth_two hv late hr
    (by decide : 0 < 1) (by decide) (by decide : Nat.Coprime 0 1))

/-- Prescribing every allowed target after the checkpoint preserves the entire
set of uniform linear coefficients for the merger clock. The extra halvings
to the target are counted separately in `MergerTo.reaches_target`. -/
theorem target_uniform_coefficient_iff (c : ℝ) :
    (∃ B : ℝ, ∀ r v : ℕ, 2 ≤ r → 1 ≤ v → ∃ j : ℕ, (j : ℝ) ≤ r+c*v+B ∧
      ∀ u : ℕ, ¬ 3 ∣ u → ∀ N : ℕ, MergerTo r v j u N) ↔ UniformCoefficient c := by
  constructor
  · rintro ⟨B, supply⟩
    refine ⟨B, fun r v hr hv => ?_⟩
    obtain ⟨j, time, targets⟩ := supply r v hr hv
    obtain ⟨x, _, _, _, _, merger, _, _⟩ := targets 1 (by decide) 0
    exact ⟨j, ⟨x, merger⟩, time⟩
  · intro uniform
    obtain ⟨B, supply⟩ := (prime_uniform_coefficient_iff
      (by decide : 0 < 1) (by decide) (by decide : Nat.Coprime 0 1) c).mpr uniform
    refine ⟨B, fun r v hr hv => ?_⟩
    obtain ⟨j, time, primes⟩ := supply r v hr hv
    exact ⟨j, time, (unbounded_mergers_iff_targets (by omega : 1 ≤ r)).mp
      (unbounded_of_prime_cofactors primes)⟩

/-- The two specific words through 2153 lift together for every natural index. -/
theorem merger_1275_progression (k : ℕ) :
    MergerAt 2 1 10 (1275+1296*k) ∧
      T^[4] (1275+1296*k) = 2153+2187*k ∧ T^[10] (1007+1024*k) = 2153+2187*k := by
  have left := residue_lift [.K,.K,.J,.K] 1275 (81*k) ⟨rfl, rfl, rfl, rfl, trivial⟩
  change Follows [.K,.K,.J,.K] (16*(81*k)+1275) ∧
    T^[4] (16*(81*k)+1275) = 27*(81*k)+2153 at left
  rw [show 16*(81*k)+1275 = 1275+1296*k by omega,
    show 27*(81*k)+2153 = 2153+2187*k by omega] at left
  have right := (residue_lift (itinerary 10 1007) 1007 k (follows_itinerary ..)).2
  change T^[10] (1024*k+1007) = 2187*k+2153 at right
  rw [Nat.add_comm (1024*k), Nat.add_comm (2187*k)] at right
  refine ⟨⟨1007+1024*k, by omega, by omega, ?_, ?_, left.1, right.trans left.2.symm⟩,
    left.2, right⟩
  · exact CheckpointGrowingDepth.padicValNat_two_of_two_pow_mul_odd (u := 319+324*k)
      (by omega) (by ring)
  · exact CheckpointGrowingDepth.padicValNat_three_of_three_pow_mul_unit (δ := 425+432*k)
      (by omega) (by ring)

set_option exponentiation.threshold 1500 in
/-- A closed family of convergent pairs using the four- and ten-step words.
Every index gives a common checkpoint equal to the indicated power of two. -/
theorem merger_1275_power_family (t : ℕ) :
    let e := 763+1458*t
    let k := (2^e-2153)/2187
    MergerAt 2 1 10 (1275+1296*k) ∧
      T^[4] (1275+1296*k) = 2^e ∧ T^[10] (1007+1024*k) = 2^e ∧
      T^[4+e] (1275+1296*k) = 1 ∧ T^[10+e] (1007+1024*k) = 1 := by
  let e := 763+1458*t
  let k := (2^e-2153)/2187
  have congr : 2^e ≡ 2153 [MOD 2187] := by
    dsimp only [e]
    rw [pow_add, pow_mul]
    simpa using (show 2^763 ≡ 2153 [MOD 2187] by norm_num [Nat.ModEq]).mul
      ((show 2^1458 ≡ 1 [MOD 2187] by norm_num [Nat.ModEq]).pow t)
  have high : 2153 ≤ 2^e := (by decide : 2153 ≤ 2^12).trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega))
  obtain ⟨d, hd⟩ := (Nat.modEq_iff_exists_eq_add high).mp congr.symm
  have value : 2153+2187*k = 2^e := by
    dsimp only [k]
    omega
  obtain ⟨pair, fromX, fromZ⟩ := merger_1275_progression k
  rw [value] at fromX fromZ
  have halves : T^[e] (2^e) = 1 := by simpa using halve_to_target e 1
  refine ⟨pair, fromX, fromZ, ?_, ?_⟩
  · change T^[4+e] _ = 1
    rw [Nat.add_comm 4, Function.iterate_add_apply, fromX, halves]
  · change T^[10+e] _ = 1
    rw [Nat.add_comm 10, Function.iterate_add_apply, fromZ, halves]

/-- Compare the paper's worst unrestricted minimum with the least single
excess that works at every opening depth, for every target and cutoff. -/
theorem least_common_target_excess (v : ℕ) (hv : 1 ≤ v) :
    ∃ k : ℕ, IsLeast {t : ℕ | ∀ r ≥ 2, ∀ u : ℕ, ¬ 3 ∣ u → ∀ N : ℕ, MergerTo r v (r+t) u N} k ∧
      worstExcess v ≤ k ∧ k ≤ minExcess 2 v le_rfl + 17 := by
  classical
  let clocks : Set ℕ := {t | ∀ r ≥ 2, ∀ u : ℕ, ¬ 3 ∣ u → ∀ N : ℕ, MergerTo r v (r+t) u N}
  have ceiling : minExcess 2 v le_rfl + 17 ∈ clocks :=
    fun _ hr => targets_at_every_excess_from_depth_two hv le_rfl hr
  have nonempty : clocks.Nonempty := ⟨_, ceiling⟩
  let k := Nat.find nonempty
  have least : IsLeast clocks k := nonempty.isLeast_natFind
  refine ⟨k, least, ?_, least.2 ceiling⟩
  obtain ⟨⟨r, worst⟩, _⟩ := worstExcess_isGreatest v
  obtain ⟨x, _, _, _, _, merger, _, _⟩ := least.1 r.val r.property 1 (by decide) 0
  rw [← worst]
  simpa using (minExcess_spec r.val v r.property).2 (r.val+k) ⟨x, merger⟩

end Collatz.CheckpointInverseTree
