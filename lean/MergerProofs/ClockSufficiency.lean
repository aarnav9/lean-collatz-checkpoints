module

public import MergerProofs.ExactClocks
public import MergerProofs.Coverage

@[expose] public section

/-!
# Sufficient sets of smaller visitors at an exact clock

The multiplicative-order calculation in `Coverage` allows
a prescribed positive orbit to meet a whole parity class of smaller visitors.
The arithmetic-progression sufficiency theorem of Monks gives the broader
context. Here the two starts and the clock of their checkpoint meeting are
prescribed together.
-/

namespace Collatz.CheckpointInverseTree

private theorem halve_to_target (e u : ℕ) : T^[e] (2^e*u) = u := by
  rw [← mul_left_iterate_apply (n := e) 2 u]
  exact Function.LeftInverse.iterate (f := eta) T_eta e u

/-- Every positive orbit meets the orbit of an arbitrarily large member of
this parity class. The prescribed common state is reached by pure halvings
after the member's first j steps. -/
theorem parity_class_covers_orbits {b j m : ℕ} (unit : ¬ 3 ∣ T^[j] b)
    (positive : 0 < m) (N : ℕ) : ∃ t, N < b+2^j*t ∧ Merges m (b+2^j*t) := by
  obtain ⟨i, a, ⟨c, odd⟩, split⟩ := Nat.exists_eq_two_pow_mul_odd positive.ne'
  have step := two_mul_T_odd (x := a) (by omega)
  let u := T a
  have hu : ¬ 3 ∣ u := by dsimp [u]; omega
  have visit : Reaches m u := ⟨i+1, by rw [Function.iterate_succ_apply', split, halve_to_target]⟩
  let g := oddCount (itinerary j b)
  let C := T^[j] b
  obtain ⟨e₀, _, exponents⟩ := dyadic_exponents_mod_three_pow g hu unit
  let L := C + 3^g*(N+1)
  let e := e₀ + (2*3^g)*L
  have congr : e ≡ e₀ [MOD 2*3^g] := (Nat.modEq_add_modulus_mul_iff.mpr Nat.ModEq.rfl).symm
  have high : L ≤ 2^e*u := calc
    L ≤ (2*3^g)*L := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ e := Nat.le_add_left _ _
    _ ≤ 2^e := e.lt_two_pow_self.le
    _ ≤ 2^e*u := Nat.le_mul_of_pos_right _ (by omega)
  have cls : C ≡ 2^e*u [MOD 3^g] :=
    ((exponents e).mpr congr).symm.of_dvd (pow_dvd_pow 3 (Nat.le_succ g))
  obtain ⟨t, target⟩ := (Nat.modEq_iff_exists_eq_add ((Nat.le_add_right C _).trans high)).mp cls
  have large : N+1 ≤ t := by
    apply Nat.le_of_mul_le_mul_left (c := 3^g) _ (by positivity)
    dsimp [L] at high; omega
  have atClock : T^[j] (b+2^j*t) = 2^e*u := by
    have lifted := (residue_lift _ b t (follows_itinerary j b)).2
    rw [itinerary_length, Nat.add_comm (2^j*t) b] at lifted
    exact lifted.trans ((Nat.add_comm _ _).trans target.symm)
  refine ⟨t, (show N < t by omega).trans_le
    ((Nat.le_mul_of_pos_left t (by positivity)).trans (Nat.le_add_left _ _)), u, visit, e+j, ?_⟩
  rw [Function.iterate_add_apply, atClock, halve_to_target]

/-- Convergence on one such parity class above any cutoff suffices for the
positive Collatz conjecture. -/
theorem convergence_iff_on_parity_class {b j : ℕ} (unit : ¬ 3 ∣ T^[j] b) (N : ℕ) :
    (∀ m > 0, Converges m) ↔ ∀ t : ℕ, N < b+2^j*t → Converges (b+2^j*t) := by
  constructor
  · exact fun all t large => all _ (by omega)
  · intro onClass m positive
    obtain ⟨t, large, y, fromM, fromClass⟩ := parity_class_covers_orbits unit positive N
    exact merges_converges ⟨y, fromClass, fromM⟩ (onClass t large)

/-- At every feasible clock, one binary class consists of actual smaller
visitors, and convergence on any tail of this same class is equivalent to
convergence from every positive integer. -/
theorem sufficient_visitors_at_clock {r v k : ℕ} (hr : 2 ≤ r) (hv : 1 ≤ v)
    (late : minExcess r v hr ≤ k) : ∃ b : ℕ,
    (∀ t : ℕ, let z := b + 2^(r+k)*t
      ∃ x, 0 < z ∧ z < x ∧ MergerAt r v (r+k) x ∧ T^[r+k] z = T^[r+2] x) ∧
    ∀ N : ℕ, (∀ m > 0, Converges m) ↔
      ∀ t : ℕ, N < b + 2^(r+k)*t → Converges (b + 2^(r+k)*t) := by
  obtain ⟨a, c, b, _, pairs⟩ :=
    paired_progression_of_merger hr hv le_rfl late (minExcess_spec r v hr).1
  refine ⟨b, fun t => ⟨_, pairs t⟩, fun N => convergence_iff_on_parity_class ?_ N⟩
  have base := pairs 0
  simp only [Nat.mul_zero, Nat.add_zero] at base
  obtain ⟨_, _, _, _, _, reset, _⟩ := base.2.2.1
  have tail := ((follows_append _ _ _).mp reset).2
  simp only [List.length_replicate] at tail
  have odd := two_mul_T_odd tail.2.1
  rw [base.2.2.2, Function.iterate_succ_apply', Function.iterate_succ_apply']
  omega

/-- At a fixed opening depth and target coprime to three, every feasible
excess supplies arbitrarily large pairs with a pure halving tail. -/
theorem target_clock_iff_minExcess_le {r v k u N : ℕ} (hr : 2 ≤ r) (hv : 1 ≤ v)
    (unit : ¬ 3 ∣ u) :
    MergerTo r v (r+k) u N ↔ minExcess r v hr ≤ k := by
  constructor
  · rintro ⟨x, _, _, _, _, atClock, _, _⟩
    simpa using (minExcess_spec r v hr).2 (r+k) ⟨x, atClock⟩
  · intro late
    exact (((progression_iff_minExcess_le hr hv).mpr late).target_iff u N).mpr unit

/-- The least excess that permits every opening, every halving target coprime
to three, and every lower cutoff on both starts is the depth-two minimum. -/
theorem target_clocks_iff_depth_two {v k : ℕ} (hv : 1 ≤ v) :
    (∀ r ≥ 2, ∀ u : ℕ, ¬ 3 ∣ u → ∀ N : ℕ, MergerTo r v (r+k) u N) ↔
      minExcess 2 v le_rfl ≤ k := by
  constructor
  · intro all
    exact (target_clock_iff_minExcess_le le_rfl hv (by decide : ¬ 3 ∣ 1)).mp
      (all 2 le_rfl 1 (by decide) 0)
  · intro late r hr u unit N
    exact (target_clock_iff_minExcess_le hr hv unit).mpr
      ((minExcess_antitone le_rfl hr hv).trans late)

end Collatz.CheckpointInverseTree
