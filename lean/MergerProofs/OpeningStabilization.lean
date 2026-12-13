module

public import MergerProofs.ExactClocks
public import MergerProofs.SignedFrontier

@[expose] public section

/-!
# How much of a long opening can affect an exact merger clock?

One time unit is one shortcut. Compare a smaller visitor after a head start
of `l` shortcuts with a trajectory taking only odd steps. At their first
aligned meeting, the visitor's last step must be even. Its preceding word
therefore lifts to the negative inverse tree at −2. The resulting bound on
the time of the meeting is independent of the length of the odd run.
-/

namespace Collatz.CheckpointInverseTree.OpeningStabilization

open Branch CheckpointInverseTree

private theorem odd_prefix {n r x : ℕ} (h : n ≤ r) (run : Follows (List.replicate r K) x) :
    Follows (List.replicate n K) x :=
  (follows_replicate_K ..).2 fun i hi => (follows_replicate_K ..).1 run i (hi.trans_le h)

theorem itinerary_snoc (t x : ℕ) :
    itinerary (t+1) x = itinerary t x ++ [if (T^[t] x)%2=0 then J else K] := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    change _ :: itinerary (t+1) (T x) = (_ :: itinerary t (T x)) ++ _
    rw [ih, Function.iterate_succ_apply]
    rfl

private theorem twice_evens_lt {l e : ℕ} (growth : 2^l * 3^e < 3^l) : 2*e < l := by
  by_contra! short
  have le : e ≤ l := by
    by_contra! longer
    exact growth.not_ge ((Nat.pow_le_pow_right (by decide) longer.le).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le le
  have cap : (3:ℕ)^b ≤ 2^(e+b) := calc
    _ ≤ 4^b := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*b) := (pow_mul (2:ℕ) 2 b).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  apply growth.not_ge
  rw [pow_add (3:ℕ), Nat.mul_comm (2^(e+b))]
  exact Nat.mul_le_mul_left (3^e) cap

/-- At an aligned meeting during an all-odd run, each even step of the
visitor in the aligned segment consumes more than two steps of its head start
in the aggregate. The stated strict bound also applies when there are no evens. -/
theorem meeting_even_budget {x z l d : ℕ} (smaller : z < x)
    (run : Follows (List.replicate d K) x) (meet : T^[d] (T^[l] z) = T^[d] x) :
    2*(d - oddCount (itinerary d (T^[l] z))) < l := by
  let e := d - oddCount (itinerary d (T^[l] z))
  have low : 3^e*x ≤ T^[l] z := by
    simpa only [Nat.one_mul] using
      (CheckpointRate.scaled_run_suffix_interval (k := 1) (by decide) (by simp) run meet).1
  have growth := PhaseBounds.shifted_iterate_growth l z
  apply twice_evens_lt
  apply Nat.lt_of_mul_lt_mul_right (a := x)
  calc
    (2^l * 3^e)*x = 2^l*(3^e*x) := Nat.mul_assoc ..
    _ < 2^l*(T^[l] z+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ ≤ 3^l*(z+1) := growth
    _ ≤ 3^l*x := Nat.mul_le_mul_left _ smaller

/-- An incoming path from a smaller start that meets the end of an all-odd
run with head start `l` has already met it by aligned time `2*l`. -/
theorem odd_run_meets_early {x z l r : ℕ} (smaller : z < x)
    (run : Follows (List.replicate r K) x) (meet : T^[r] (T^[l] z) = T^[r] x) :
    ∃ d ≤ r, d ≤ 2*l ∧ T^[d] (T^[l] z) = T^[d] x := by
  classical
  let U := T^[l] z
  have existsHit : ∃ d : ℕ, T^[d] U = T^[d] x := ⟨r, meet⟩
  let d := Nat.find existsHit
  have short : d ≤ r := Nat.find_min' existsHit meet
  have hit : T^[d] U = T^[d] x := Nat.find_spec existsHit
  refine ⟨d, short, ?_, hit⟩
  cases eqn : d with
  | zero => omega
  | succ t =>
    have run' := odd_prefix (eqn ▸ short) run
    have odd := (follows_replicate_K ..).1 run t (by omega)
    have last : T (T^[t] U) = T (T^[t] x) := by
      simpa only [eqn, Function.iterate_succ_apply'] using hit
    have even : (T^[t] U)%2 = 0 := by
      by_contra h
      have a := two_mul_T_odd (x := T^[t] U) (by omega)
      have b := two_mul_T_odd odd
      exact (Nat.find_min existsHit (show t < d by omega)) (by omega)
    let y := T^[t+1] x
    have endAt : T^[t] U = 2*y := by
      change T^[t] U = 2*T^[t+1] x
      rw [Function.iterate_succ_apply', ← last]
      exact (two_mul_T_even even).symm
    have yp : 0 < y := iterate_pos _ _ (by omega)
    have digits : 3^(t+1) ∣ y+1 :=
      (oddAncestor_exists_iff yp).1 ⟨x, by omega, run', rfl⟩
    let w := itinerary t U
    have len : w.length = t := itinerary_length ..
    have p_le : oddCount w ≤ t := (Collatz.oddCount_le_length w).trans len.le
    let e := t-oddCount w
    have prec : 3^(oddCount w) ∣ 2*y+2 := by
      rw [show 2*y+2 = 2*(y+1) by ring]
      exact dvd_mul_of_dvd_right ((pow_dvd_pow 3 (by omega : oddCount w ≤ t+1)).trans digits) 2
    have atTwo : T^[w.length] U = 2*y := by rw [len]; exact endAt
    obtain ⟨m, mp, neg, _, _⟩ := negative_endpoint_bound (w := w) (follows_itinerary t U)
      atTwo prec le_rfl (le_refl 2)
    have signed : oddCount w ≤ negativeFrontier e :=
      (negativeBudget_iff_frontier e _).1 ⟨w, m, mp, neg, rfl, by dsimp [e]; omega⟩
    have cap := negativeFrontier_le e
    have used := meeting_even_budget smaller run' (eqn ▸ hit)
    change 2*((t+1)-oddCount (itinerary (t+1) U)) < l at used
    rw [itinerary_snoc, ite_eq_left even, TernaryTransport.oddCount_append] at used
    change 2*((t+1) - (oddCount w + 0)) < l at used
    dsimp [e] at signed cap
    omega

/-- Removing the two reset steps gives an aligned meeting with an all-odd
trajectory from either `x` or `3*x+2`, both with opening length `r`. -/
theorem checkpoint_opening_branch {x z l r : ℕ} (hr : 2 ≤ r)
    (reset : Follows (List.replicate r K ++ [J,K]) x)
    (hit : T^[(l+r)+2] z = T^[r+2] x) :
    ∃ s y : ℕ, (s=0 ∨ s=1) ∧ y+1 = 3^s*(x+1) ∧ x ≤ y ∧
      Follows (List.replicate r K) y ∧ T^[l+r] z = T^[r] y := by
  rcases CheckpointRate.checkpoint_two_step_sources hr reset hit with ⟨run, h⟩ | ⟨run, h⟩
  · exact ⟨0, x, Or.inl rfl, by simp, le_rfl, run, h⟩
  · change Follows (List.replicate (r+1) K) (gamma x) at run
    rw [List.replicate_succ] at run
    have tail := run.2
    rw [T_gamma] at tail
    change T^[l+r] z = T^[r+1] (gamma x) at h
    rw [Function.iterate_succ_apply, T_gamma] at h
    exact ⟨1, rho x, Or.inr rfl, by simp [rho]; omega, by unfold rho; omega, tail, h⟩

/-- At every aligned time from `2*l` through `r`, the visitor already
agrees with the corresponding all-odd trajectory, from `x` or `3*x+2`. -/
theorem checkpoint_aligned_prefix {x z l r R : ℕ} (hr : 2 ≤ r) (smaller : z < x)
    (early : 2*l ≤ R) (within : R ≤ r)
    (reset : Follows (List.replicate r K ++ [J,K]) x)
    (hit : T^[(l+r)+2] z = T^[r+2] x) :
    ∃ s y : ℕ, (s=0 ∨ s=1) ∧ y+1 = 3^s*(x+1) ∧
      Follows (List.replicate R K) y ∧ T^[l+R] z = T^[R] y := by
  obtain ⟨s, y, side, scale, xy, run, endAt⟩ := checkpoint_opening_branch hr reset hit
  rw [Nat.add_comm l r, Function.iterate_add_apply] at endAt
  obtain ⟨d, _, short, same⟩ := odd_run_meets_early (smaller.trans_le xy) run endAt
  refine ⟨s, y, side, scale, odd_prefix within run, ?_⟩
  obtain ⟨u, eqn⟩ := Nat.exists_eq_add_of_le' (short.trans early)
  rw [Nat.add_comm l R, Function.iterate_add_apply, eqn, Function.iterate_add_apply,
    same, Function.iterate_add_apply]

private theorem translated_reset (R g : ℕ) {x v : ℕ} (xp : 0 < x) (depth : padicValNat 3 x = v) :
    ∃ t : ℕ, let X := x + 3^g*(3^(v+1)*t)
      padicValNat 2 (X+1) = R ∧ padicValNat 3 X = v ∧
        Follows (List.replicate R K ++ [J,K]) X := by
  let M := 3^(g+(v+1))
  let P := 2^(R+2)
  let b := 2^R*CheckpointGrowingDepth.resetQ R-1
  obtain ⟨c, ternary, binary⟩ := CheckpointGrowingDepth.exists_modEq_pair M P x b
    ((by decide : Nat.Coprime 3 2).pow _ _)
  let X := c+(M*P)*(x+b+1)
  have large : x+b+1 ≤ X :=
    (Nat.le_mul_of_pos_left _ (by dsimp [M,P]; positivity : 0 < M*P)).trans (Nat.le_add_left ..)
  have lift : X ≡ c [MOD M*P] := (Nat.modEq_add_modulus_mul_iff.mpr Nat.ModEq.rfl).symm
  have atM := (lift.of_dvd (dvd_mul_right M P)).trans ternary
  have atP := (lift.of_dvd (dvd_mul_left P M)).trans binary
  obtain ⟨t, h⟩ := (Nat.modEq_iff_exists_eq_add (by omega : x ≤ X)).mp atM.symm
  have form : X = x+3^g*(3^(v+1)*t) := by simpa only [M, pow_add, Nat.mul_assoc] using h
  obtain ⟨bin, reset⟩ := CheckpointGrowingDepth.reset_of_congruence atP (by omega)
  refine ⟨t, form ▸ bin, form ▸ ?_, form ▸ reset⟩
  obtain ⟨q, xq⟩ : 3^v ∣ x := depth ▸ Valuation.pow_dvd
  have unit : ¬3 ∣ q := by
    rintro ⟨u, hu⟩
    have extra : 3^(v+1) ∣ x := ⟨u, by rw [xq, hu, pow_succ]; ring⟩
    have := (Valuation.dvd_iff xp.ne').1 extra
    omega
  apply CheckpointGrowingDepth.padicValNat_three_of_three_pow_mul_unit
      (δ := q+3*(3^g*t)) (by omega)
  rw [form, xq, pow_succ]
  ring

private theorem reset_finish {E s : ℕ} (side : s=0 ∨ s=1)
    (tail : Follows [J,K] E) : T^[2] (rho^[s] E) = T^[2] E := by
  rcases side with rfl | rfl
  · rfl
  · change T (T (rho E)) = T (T E)
    have first : E%2 = 0 := tail.1
    have next : (T E)%2 = 1 := tail.2.1
    have even := two_mul_T_even first
    have odd := two_mul_T_odd next
    have a : 2*T (rho E) = 3*E+2 := two_mul_T_even (x := rho E) (by unfold rho; omega)
    have b := two_mul_T_even (x := T (rho E)) (by omega)
    omega

/-- Replay the incoming word at a new opening depth. The two shifted
starts stay in strict size order because the source slope is at most one. -/
private theorem replay_at_reset {R l s x y z v : ℕ} (side : s=0 ∨ s=1)
    (scale : y+1 = 3^s*(x+1)) (run : Follows (List.replicate R K) y)
    (hit : T^[l+R] z = T^[R] y) (zp : 0 < z) (smaller : z < x)
    (depth : padicValNat 3 x = v) (large : 3^(l+R) ≤ x) :
    Merger R v (R+(l+2)) := by
  let w := itinerary (l+R) z
  let g := oddCount w
  let A := 2^l*3^(R+s)
  have len : w.length = l+R := itinerary_length ..
  have aff := affine_certificate w z (follows_itinerary (l+R) z)
  have odd := shifted_odd_run run
  rw [len, hit] at aff
  rw [scale] at odd
  have balance : 3^g*z + (offset w+2^(l+R)) = A*(x+1) := calc
    _ = 2^l*(2^R*(T^[R] y+1)) := by rw [← Nat.add_assoc, ← aff, pow_add]; ring
    _ = A*(x+1) := by rw [odd]; dsimp [A]; rw [pow_add]; ring
  have smallOffset : offset w + 2^(l+R) ≤ x :=
    (len ▸ (PhaseBounds.word_data_bound w).2).trans large
  have slope : A ≤ 3^g := by
    by_contra! bad
    have impossible : A*(x+1) ≤ A*x := calc
      _ = 3^g*z+(offset w+2^(l+R)) := balance.symm
      _ ≤ 3^g*x+x := Nat.add_le_add (Nat.mul_le_mul_left _ smaller.le) smallOffset
      _ = (3^g+1)*x := (Nat.succ_mul ..).symm
      _ ≤ A*x := Nat.mul_le_mul_right x bad
    exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self x) (by dsimp [A]; positivity)).not_ge
      impossible
  obtain ⟨t, binary, ternary, reset⟩ := translated_reset R g (zp.trans smaller) depth
  let n := 3^(v+1)*t
  let X := x+3^g*n
  let Z := z+A*n
  let E := T^[R] X
  have newRun := ((follows_append ..).1 reset).1
  have newTail := ((follows_append ..).1 reset).2
  rw [List.length_replicate] at newTail
  have oddX : 2^R*(E+1) = 3^R*(X+1) := shifted_odd_run newRun
  have shifted : 2^(l+R)*(rho^[s] E+1) = A*(X+1) := by
    rw [rho_iter_add_one, pow_add]
    calc
      _ = (2^l*3^s)*(2^R*(E+1)) := by ring
      _ = _ := by rw [oddX]; dsimp [A]; rw [pow_add]; ring
  have lifted : 3^g*Z + (offset w+2^(l+R)) = A*(X+1) := by
    dsimp [Z,X]
    nlinarith only [balance]
  have eqn : 2^w.length*(rho^[s] E) = 3^(oddCount w)*Z + offset w := by
    rw [Nat.mul_add, Nat.mul_one] at shifted
    change 2^w.length*(rho^[s] E) = 3^g*Z + offset w
    rw [len]
    omega
  have arrival := (affine_converse w Z (rho^[s] E) eqn).2
  rw [len] at arrival
  refine ⟨X, Z, by dsimp [Z]; omega, Nat.add_lt_add_of_lt_of_le smaller
    (Nat.mul_le_mul_right n slope), binary, ternary, reset, ?_⟩
  rw [show R+(l+2)=2+(l+R) by omega, Function.iterate_add_apply, arrival,
    reset_finish side newTail, Nat.add_comm R 2, Function.iterate_add_apply]

/-- Above aligned time `2*(k-2)`, shortening an opening preserves exact
feasibility. Both starts may be reselected. -/
theorem exact_clock_iff_at_shorter_opening {r R v k : ℕ} (hR : 2 ≤ R) (within : R ≤ r)
    (hv : 1 ≤ v) (early : 2*(k-2) ≤ R) :
    Merger r v (r+k) ↔ Merger R v (R+k) := by
  have hr := hR.trans within
  constructor
  · intro base
    let l := k-2
    have delay := base.delay hr
    have elapsed : l+2 = k := by dsimp [l]; omega
    obtain ⟨a, b, z₀, _, pairs⟩ := paired_progression_of_merger hr hv le_rfl le_rfl base
    let N := 3^(l+R)
    let x := 3^v*(b+(3^a*2^(r+2))*N)
    have big : N ≤ x := calc
      N ≤ (3^a*2^(r+2))*N := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ b+(3^a*2^(r+2))*N := Nat.le_add_left ..
      _ ≤ x := Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨z, zp, small, _, ternary, reset, hit⟩ := (pairs N).2.2.1
    change T^[r+k] z = T^[r+2] x at hit
    rw [show r+k=(l+r)+2 by omega] at hit
    obtain ⟨s, y, side, scale, run, meeting⟩ :=
      checkpoint_aligned_prefix hr small early within reset hit
    rw [← elapsed]
    exact replay_at_reset side scale run meeting zp small ternary big
  · exact fun base => (merger_progression_of_merger hR hv within le_rfl base).merger

/-- The minimum excess is constant on an explicit tail of opening depths,
simultaneously for all ternary depths. The depth-two minimum is the published
worst-opening clock and therefore supplies a cutoff before the tail begins. -/
theorem minimum_stabilizes {r R v : ℕ} (hR : 2 ≤ R) (within : R ≤ r) (hv : 1 ≤ v)
    (early : 2*(minExcess 2 v le_rfl - 2) ≤ R) :
    minExcess r v (hR.trans within) = minExcess R v hR := by
  apply le_antisymm (minExcess_antitone hR within hv)
  let k := minExcess r v (hR.trans within)
  have worst : k ≤ minExcess 2 v le_rfl := minExcess_antitone le_rfl (hR.trans within) hv
  have result := (exact_clock_iff_at_shorter_opening hR within hv (by omega : 2*(k-2) ≤ R)).1
    (minExcess_spec r v (hR.trans within)).1
  simpa only [Nat.add_sub_cancel_left] using (minExcess_spec R v hR).2 _ result

/-- An explicit linear cutoff requiring only the ternary depth. -/
theorem minimum_constant_from_six_mul {r v : ℕ} (hv : 1 ≤ v) (hr : 6*v+12 ≤ r) :
    minExcess r v (by omega) = minExcess (6*v+12) v (by omega) := by
  have logBound : depthScale ≤ 3 := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<3/2))).2
    have h := Real.log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) ≤ (3/2)^3)
    rw [Real.log_pow] at h
    simpa using h
  have halving : ((inverseHalvings v+2:ℕ):ℝ) ≤ v+2 := by
    exact_mod_cast Nat.add_le_add_right (inverseHalvings_le_self v) 2
  have rounded : ⌈depthScale*((inverseHalvings v+2:ℕ):ℝ)⌉₊ ≤ 3*(v+2) := by
    apply Nat.ceil_le.mpr
    push_cast at halving ⊢
    exact mul_le_mul logBound halving (by positivity) (by norm_num)
  have upper := (sharp_pointwise_merger_bounds v hv).2
  rw [worstExcess_eq_depth_two v hv] at upper
  apply minimum_stabilizes (by omega) hr hv
  omega

/-- This explicit opening attains the least excess among all openings. -/
theorem least_over_openings (v : ℕ) (hv : 1 ≤ v) :
    IsLeast {k : ℕ | ∃ r, ∃ hr : 2 ≤ r, minExcess r v hr = k}
      (minExcess (6*v+12) v (by omega)) := by
  refine ⟨⟨6*v+12,by omega,rfl⟩,?_⟩
  rintro k ⟨r,hr,rfl⟩
  rcases le_total r (6*v+12) with before | after
  · exact minExcess_antitone hr before hv
  · exact (minimum_constant_from_six_mul hv after).symm.le

end Collatz.CheckpointInverseTree.OpeningStabilization
