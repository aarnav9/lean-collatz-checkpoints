module

public import MergerProofs.PrimeCofactors

@[expose] public section

/-!
# The exact threshold for checkpoint mergers

Throughout, a clock is the smaller visitor's number of shortcut steps. Both
starts may vary. Cut a witness two steps before the checkpoint. The two
possible states there agree with the larger orbit, or with its image under
`rho x = 3*x+2`. Both relations persist through additional initial odd steps.
On the incoming side, cutting just after an odd step gives a suffix that can
be lifted with an all-odd prefix at the original clock or any later excess.
-/

namespace Collatz.CheckpointInverseTree

open Branch CheckpointRate CheckpointDepthBarrier

private theorem odd_run_balance {r x : ℕ} (run : Follows (List.replicate r K) x) :
    2^r * (T^[r] x + 1) = 3^r * (x+1) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ] at run
    have step := two_mul_T_odd run.1
    calc
      _ = 2 * (2^r * (T^[r] (T x) + 1)) := by
        rw [Function.iterate_succ_apply, pow_succ]; ring
      _ = 3^r * (2 * T x + 2) := by rw [ih run.2]; ring
      _ = _ := by rw [step, pow_succ]; ring

private theorem rho_along_run {r x : ℕ} (run : Follows (List.replicate r K) x) :
    T^[r] (rho x) = rho (T^[r] x) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ] at run
    have odd := run.1
    have step := two_mul_T_odd odd
    have other := two_mul_T_odd (x := rho x) (by unfold rho; omega)
    have next : T (rho x) = rho (T x) := by unfold rho at other ⊢; omega
    rw [Function.iterate_succ_apply, next, ih run.2, Function.iterate_succ_apply]

/-- The competing r-step word starts at `3^h*x+D`. The same affine formula
works for every other start with r initial odd steps. -/
private theorem run_source {r s x U : ℕ} (run : Follows (List.replicate r K) x)
    (meet : T^[r] U = rho^[s] (T^[r] x)) :
    ∃ h D, D < 3^h ∧ U = 3^h*x+D ∧ ∀ X, Follows (List.replicate r K) X →
      T^[r] (3^h*X+D) = rho^[s] (T^[r] X) := by
  let w := itinerary r U
  let b := oddCount w
  let h := r+s-b
  have len : w.length = r := itinerary_length _ _
  have count : b ≤ r := len ▸ Collatz.oddCount_le_length w
  have factor : 3^b * 3^h = (3:ℕ)^(r+s) := by rw [← pow_add]; congr 1; dsimp [h]; omega
  have target (X : ℕ) (initial : Follows (List.replicate r K) X) :
      2^r * (rho^[s] (T^[r] X) + 1) = 3^(r+s) * (X+1) := by
    rw [rho_iter_add_one, pow_add, mul_left_comm, odd_run_balance initial]
    ring
  have aff := affine_certificate w U (follows_itinerary r U)
  rw [len, meet] at aff
  have eqn : 3^b*U + (offset w + 2^r) = 3^(r+s)*x + 3^(r+s) := by
    have eqn := target x run
    rw [Nat.mul_add, Nat.mul_one, aff, Nat.mul_add, Nat.mul_one] at eqn
    simpa only [Nat.add_assoc] using eqn
  have offsetBound : offset w + 2^r ≤ (3:ℕ)^(r+s) :=
    (len ▸ (PhaseBounds.word_data_bound w).2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have lower : 3^h*x ≤ U := by
    apply Nat.le_of_mul_le_mul_left (c := 3^b) _ (by positivity)
    rw [← Nat.mul_assoc, factor]
    omega
  obtain ⟨D, source⟩ := Nat.exists_eq_add_of_le lower
  rw [source, Nat.mul_add, ← Nat.mul_assoc, factor] at eqn
  have intercept : 3^b*D + (offset w + 2^r) = 3^(r+s) := by omega
  have width : D < 3^h := by
    apply Nat.lt_of_mul_lt_mul_left (a := 3^b)
    rw [factor]
    have : 0 < (2:ℕ)^r := by positivity
    omega
  refine ⟨h, D, width, source, fun X initial => ?_⟩
  have rhs := target X initial
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one] at rhs
  have lifted : 2^w.length * rho^[s] (T^[r] X) = 3^b*(3^h*X+D)+offset w := by
    rw [len, Nat.mul_add, ← Nat.mul_assoc, factor]
    omega
  exact len ▸ (affine_converse w _ _ lifted).2

private theorem finish_reset {r R s X : ℕ} (longer : r ≤ R) (side : s = 0 ∨ s = 1)
    (reset : Follows (List.replicate R K ++ [J,K]) X) :
    T^[(R-r)+2] (rho^[s] (T^[r] X)) = T^[R+2] X := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le longer
  obtain ⟨whole, last⟩ := (follows_append _ _ _).mp reset
  simp only [List.length_replicate] at last
  rw [List.replicate_add] at whole
  have run := ((follows_append _ _ _).mp whole).2
  simp only [List.length_replicate] at run
  have advance : T^[d] (T^[r] X) = T^[r+d] X := by rw [← Function.iterate_add_apply, Nat.add_comm]
  have carry : T^[d] (rho^[s] (T^[r] X)) = rho^[s] (T^[r+d] X) := by
    rcases side with rfl | rfl
    · exact advance
    · exact (rho_along_run run).trans (congrArg rho advance)
  rw [Nat.add_sub_cancel_left, Nat.add_comm d 2, Function.iterate_add_apply T 2 d, carry,
    Nat.add_comm (r+d) 2, Function.iterate_add_apply T 2 (r+d)]
  rcases side with rfl | rfl
  · rfl
  · let E := T^[r+d] X
    change T (T (rho E)) = T (T E)
    have even : E%2 = 0 := last.1
    have half := two_mul_T_even even
    have oddParity : (T E)%2 = 1 := last.2.1
    have odd := two_mul_T_odd oddParity
    have first := two_mul_T_even (x := rho E) (by unfold rho; omega)
    have second := two_mul_T_even (x := T (rho E)) (by unfold rho at first ⊢; omega)
    change 2*T (T E) = 3*T E+1 at odd
    unfold rho at first second ⊢
    omega

/-- A word entering the narrow interval above `3^h*x`, from below `x = 3^v*q`,
supplies a suffix with a ternary unit at its shifted source and enough growth
to replace the entire prefix by odd steps. -/
private theorem liftable_suffix {l v h x z q D : ℕ} (small : z < x) (hv : 0 < v)
    (xq : x = 3^v*q) (qunit : ¬ 3 ∣ q) (width : D < 3^h)
    (meet : T^[l] z = 3^h*x+D) :
    ∃ (a : ℕ) (w : List Branch) (y : ℕ), 0 < a ∧ a+w.length = l ∧ oddCount w = v+h ∧
      (y+1)%3 ≠ 0 ∧ Follows w y ∧ T^[w.length] y = D ∧ 2^(a+w.length) < 3^(a+v) := by
  have multiple : 3^h*x = 3^(v+h)*q := by rw [xq, pow_add]; ring
  obtain ⟨p, w, y, split, proper, residue, odds, _, cut, path, ends⟩ :=
    interval_inverse_suffix_after_odd small (by omega : 0 < v+h) (follows_itinerary l z)
      (by simpa only [itinerary_length] using meet) width multiple
  have lengths := congrArg List.length split
  rw [itinerary_length, List.length_append] at lengths
  refine ⟨p.length, w, y, List.length_pos_iff.mpr proper, lengths.symm, odds, ?_, path, ends, ?_⟩
  · rw [cut] at residue
    intro bad
    have divides : 3 ∣ 2^w.length*q := by omega
    exact (Nat.prime_three.dvd_mul.mp divides).elim
      (fun hp => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hp)) qunit
  · have growth := PhaseBounds.shifted_iterate_growth p.length z
    rw [cut] at growth
    apply Nat.lt_of_mul_lt_mul_right (a := q)
    calc
      2^(p.length+w.length)*q = 2^p.length*(2^w.length*q) := by rw [pow_add, Nat.mul_assoc]
      _ < 2^p.length*(2^w.length*q+y+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ ≤ 3^p.length*(z+1) := growth
      _ ≤ 3^p.length*x := Nat.mul_le_mul_left _ small
      _ = 3^(p.length+v)*q := by rw [xq, pow_add, Nat.mul_assoc]

/-- From one witness, extend the opening and the excess independently. The
smaller visitors fill one complete parity class from its first term onward. -/
theorem paired_progression_of_merger {r R v k k' : ℕ} (hr : 2 ≤ r) (hv : 1 ≤ v)
    (longer : r ≤ R) (later : k ≤ k') (base : Merger r v (r+k)) :
    ∃ a b z₀ : ℕ, b.Coprime (3^a*2^(R+2)) ∧ ∀ t : ℕ,
      let X := 3^v*(b + (3^a*2^(R+2))*t)
      let Z := z₀ + 2^(R+k')*t
      0 < Z ∧ Z < X ∧ MergerAt R v (R+k') X ∧ T^[R+k'] Z = T^[R+2] X := by
  have delay := base.delay hr
  obtain ⟨x, z, zp, small, _, ternary, reset, meet⟩ := base
  let l := k-2
  have clockEq : (l+r)+2 = r+k := by dsimp [l]; omega
  have initial := ((follows_append _ _ _).mp reset).1
  have two := checkpoint_two_step_sources hr reset (clockEq ▸ meet)
  have branches : ∃ s : ℕ, (s = 0 ∨ s = 1) ∧
      T^[r] (T^[l] z) = rho^[s] (T^[r] x) := by
    rw [← Function.iterate_add_apply, Nat.add_comm r l]
    rcases two with ⟨_, eqn⟩ | ⟨_, eqn⟩
    · exact ⟨0, Or.inl rfl, eqn⟩
    · refine ⟨1, Or.inr rfl, eqn.trans ?_⟩
      rw [Function.iterate_succ_apply]
      change T^[r] (T (gamma x)) = rho (T^[r] x)
      rw [T_gamma, rho_along_run initial]
  obtain ⟨s, side, beforeReset⟩ := branches
  obtain ⟨h, D, width, source, replay⟩ := run_source initial beforeReset
  obtain ⟨q, xq⟩ : 3^v ∣ x := ternary ▸ Valuation.pow_dvd
  have qunit : ¬ 3 ∣ q := by
    rintro ⟨t, ht⟩
    have extra : 3^(v+1) ∣ x := ⟨t, by rw [xq, ht, pow_succ]; ring⟩
    have := (Valuation.dvd_iff (zp.trans small).ne').mp extra
    omega
  obtain ⟨a, w, y, ap, length, odds, unit, path, ends, gain⟩ :=
    liftable_suffix small hv xq qunit width source
  let A := a + (k'-k)
  have elapsed : A+w.length+2 = k' := by dsimp [A]; dsimp [l] at length; omega
  have gain' : 2^(A+w.length) < 3^(A+v) := by
    have pad := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (k'-k)
    rw [show A+w.length = (a+w.length)+(k'-k) by dsimp [A]; omega,
      show A+v = (a+v)+(k'-k) by dsimp [A]; omega,
      pow_add 2 (a+w.length), pow_add 3 (a+v)]
    exact (Nat.mul_lt_mul_of_pos_right gain (by positivity)).trans_le (Nat.mul_le_mul_left _ pad)
  obtain ⟨b, cop, supply⟩ :=
    smaller_visitors_of_suffix (hr.trans longer) (by dsimp [A]; omega : 0 < A) unit path gain'
  obtain ⟨_, _, _, z₀, _, _, _, balance₀⟩ := supply b le_rfl Nat.ModEq.rfl
  refine ⟨A, b, z₀, cop, fun t => ?_⟩
  let q' := b + (3^A*2^(R+2))*t
  have same : q' ≡ b [MOD 3^A*2^(R+2)] := (Nat.modEq_add_modulus_mul_iff.mpr Nat.ModEq.rfl).symm
  obtain ⟨binary, ternary', reset', z', positive, smaller, hit, balance⟩ :=
    supply q' (Nat.le_add_right ..) same
  let X := 3^v*q'
  have period : 2^(R+k') = (2:ℕ)^(A+w.length)*2^(R+2) := by
    rw [← pow_add]; congr 1; omega
  have visitor : z₀ + 2^(R+k')*t = z' := by
    apply Nat.add_right_cancel (m := 1)
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (3:ℕ)^A by positivity)
    calc
      _ = 3^A*(z₀+1) + 3^A*(2^(R+k')*t) := by ring
      _ = 2^(A+w.length)*q'+2^A*(y+1) := by rw [balance₀, period]; dsimp [q']; ring
      _ = _ := balance.symm
  have runR := ((follows_append _ _ _).mp reset').1
  have runr : Follows (List.replicate r K) X := by
    rw [← Nat.add_sub_of_le longer, List.replicate_add] at runR
    exact ((follows_append _ _ _).mp runR).1
  have terminal := replay X runr
  rw [ends, odds, pow_add] at hit
  have mid : T^[A+w.length] z' = 3^h*X+D := hit.trans (by dsimp [X]; ring)
  have arrival : T^[R+k'] z' = T^[R+2] X := by
    rw [show R+k' = ((R-r)+2)+(r+(A+w.length)) by omega,
      Function.iterate_add_apply T ((R-r)+2) (r+(A+w.length)),
      Function.iterate_add_apply T r (A+w.length), mid, terminal]
    exact finish_reset longer side reset'
  dsimp only
  rw [visitor]
  exact ⟨positive, smaller, ⟨z', positive, smaller, binary, ternary', reset', arrival⟩, arrival⟩

/-- Every feasible clock generates a reduced progression, also after increasing
either the opening depth or the excess. -/
theorem merger_progression_of_merger {r R v k k' : ℕ} (hr : 2 ≤ r) (hv : 1 ≤ v)
    (longer : r ≤ R) (later : k ≤ k') (base : Merger r v (r+k)) :
    MergerProgression R v (R+k') := by
  obtain ⟨a, b, _, cop, pairs⟩ := paired_progression_of_merger hr hv longer later base
  refine ⟨a, b, cop, fun q large same => ?_⟩
  obtain ⟨t, rfl⟩ := (Nat.modEq_iff_exists_eq_add large).mp same.symm
  exact (pairs t).2.2.1

/-- At any fixed opening depth, every integer excess from its minimum onward
has a reduced progression. No lesser excess has even one merger. -/
theorem progression_iff_minExcess_le {r v k : ℕ} (hr : 2 ≤ r) (hv : 1 ≤ v) :
    MergerProgression r v (r+k) ↔ minExcess r v hr ≤ k := by
  constructor
  · intro family
    simpa using (minExcess_spec r v hr).2 _ family.merger
  · exact fun late => merger_progression_of_merger hr hv le_rfl late (minExcess_spec r v hr).1

/-- Increasing the opening depth can only decrease the minimum excess. -/
theorem minExcess_antitone {r R v : ℕ} (hr : 2 ≤ r) (longer : r ≤ R) (hv : 1 ≤ v) :
    minExcess R v (hr.trans longer) ≤ minExcess r v hr :=
  (progression_iff_minExcess_le (hr.trans longer) hv).mp
    (merger_progression_of_merger hr hv longer le_rfl (minExcess_spec r v hr).1)

/-- The maximum over all opening depths is attained at depth two. -/
theorem worstExcess_eq_depth_two (v : ℕ) (hv : 1 ≤ v) :
    worstExcess v = minExcess 2 v le_rfl := by
  obtain ⟨⟨r, atMax⟩, greatest⟩ := worstExcess_isGreatest v
  exact le_antisymm (atMax ▸ minExcess_antitone le_rfl r.property hv)
    (greatest ⟨⟨2, le_rfl⟩, rfl⟩)

/-- The prime clock uniform in every opening depth has exact threshold
`minExcess 2 v`, for each prescribed reduced cofactor class away from six. -/
theorem prime_clocks_iff_depth_two {v k d u : ℕ} (hv : 1 ≤ v) (hd : 0 < d)
    (away : d.Coprime 6) (unit : u.Coprime d) :
    (∀ r ≥ 2, ∀ N : ℕ, ∃ p > N, p.Prime ∧ p ≡ u [MOD d] ∧ MergerAt r v (r+k) (3^v*p)) ↔
      minExcess 2 v le_rfl ≤ k := by
  constructor
  · intro supply
    obtain ⟨p, _, _, _, hit⟩ := supply 2 le_rfl 0
    simpa using (minExcess_spec 2 v le_rfl).2 _ ⟨3^v*p, hit⟩
  · intro late r hr
    exact (merger_progression_of_merger le_rfl hv hr late
      (minExcess_spec 2 v le_rfl).1).prime_cofactors_in_class hd away unit

end Collatz.CheckpointInverseTree
