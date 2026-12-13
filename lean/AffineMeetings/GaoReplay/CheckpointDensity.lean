module

public import AffineMeetings.CheckpointMeetingClocks
public import AffineMeetings.AffineClockClassification
public import GaoCoalescence.Tejonas
public import Lean.Util.CollectAxioms

@[expose] public section

/-!
# Transferring Gao coalescence to the checkpoint clocks

The replay script builds the needed source modules of Said Duran's proof
under this repository's pinned toolchain. We use the shortcut pair and
its two odd counts, before the upstream conversion to the ordinary map.
-/

namespace Collatz.AffineMeetings.CheckpointMeetingClocks

open AffineMeetingClocks Finset
open TejonasGao (Tm imp iter paso_par canon)

private theorem integer_step (x : ℕ) : Tm (x:ℤ) = (T x:ℤ) := by
  by_cases even : x%2=0
  · rw [Tm,T,ite_eq_left (by exact_mod_cast even),ite_eq_left even]
    omega
  · rw [Tm,T,ite_eq_right (by exact_mod_cast even),ite_eq_right even]
    omega

private theorem integer_odd (x : ℕ) : imp (x:ℤ) = x%2 := by
  unfold imp
  split <;> omega

private theorem pair_iter (n x y : ℕ) :
    iter n ⟨x,y,0,0⟩ = ⟨T^[n] x,T^[n] y,odds n x,odds n y⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter, Function.iterate_succ_apply' paso_par]
    change paso_par (iter n ⟨x,y,0,0⟩) = _
    rw [ih, paso_par, integer_step, integer_step, integer_odd, integer_odd,
      odds_succ, odds_succ, Function.iterate_succ_apply', Function.iterate_succ_apply']

private theorem fusion_iff (n r : ℕ) :
    canon (iter n ⟨r,(r:ℤ)+1,0,0⟩) = .fusion ↔ ClassMeeting n 1 0 1 1 r := by
  rw [show (r:ℤ)+1 = ((r+1:ℕ):ℤ) by norm_cast, pair_iter, canon]
  simp only [ClassMeeting, Nat.one_mul, Nat.add_zero, Nat.mul_one, Int.natCast_inj,
    (Nat.pow_right_injective (by decide : 2 ≤ 3)).eq_iff]
  split
  · rename_i h
    exact ⟨fun _ => ⟨h.2,h.1⟩, fun _ => rfl⟩
  · rename_i h
    split <;> simp_all [and_comm]

/-- The exact missed-class count equals the survival probability in the
adjacent-pair chain of Said Duran's formalization times the period. -/
theorem adjacent_survival_count (n : ℕ) :
    (missedClasses n 1 0 1 1:ℝ) =
      2^n * (1-EnsayoGao.probabilidad_fusion n (.vivo 0 1)) := by
  classical
  let S := range (2^n)
  have good : (((S.filter (ClassMeeting n 1 0 1 1)).card:ℕ):ℝ) =
      (2:ℝ)^n*EnsayoGao.probabilidad_fusion n (.vivo 0 1) := by
    rw [EnsayoGao.probabilidad_fusion, ← TejonasGao.transporte, card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro r _
    simp only [EnsayoGao.fusion, fusion_iff, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have split := card_filter_add_card_filter_not (s := S) (ClassMeeting n 1 0 1 1)
  change _ + missedClasses n 1 0 1 1 = S.card at split
  rw [show S.card=2^n from card_range _] at split
  have realSplit := congrArg (Nat.cast : ℕ → ℝ) split
  push_cast at realSplit
  linarith

private theorem adjacent_fraction (ε : ℝ) (positive : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (missedClasses n 1 0 1 1:ℝ) ≤ ε*2^n := by
  obtain ⟨N,bound⟩ := MartasGao.martas ε positive
  refine ⟨N,fun n late => ?_⟩
  rw [adjacent_survival_count, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (bound n late) (by positivity)

private theorem fraction_for_power (s a b d : ℕ) (ap : 0 < a) (ε : ℝ) (ep : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (missedClasses n a b (3^s*a) d:ℝ) ≤ ε*2^n := by
  let A := a*(2^s-1)
  let C := (3^s*a)*max (rho^[s] b) d
  let K : ℝ := (A:ℝ)*2^s+C+1
  have Kp : 0 < K := by dsimp only [K]; positivity
  let δ := ε/K
  obtain ⟨N,small⟩ := adjacent_fraction δ (div_pos ep Kp)
  refine ⟨N,fun n late => ?_⟩
  have comp := affine_misses_le_adjacent n s a b d ap
  change _ ≤ A*_ + C*_ at comp
  have upper : (missedClasses n a b (3^s*a) d:ℝ) ≤
      A*(missedClasses (n+s) 1 0 1 1:ℝ)+C*(missedClasses n 1 0 1 1:ℝ) := by exact_mod_cast comp
  calc
    _ ≤ _ := upper
    _ ≤ A*(δ*2^(n+s))+C*(δ*2^n) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (small _ (by omega)) (by positivity))
        (mul_le_mul_of_nonneg_left (small _ late) (by positivity))
    _ = δ*((A:ℝ)*2^s+C)*2^n := by rw [pow_add]; ring
    _ ≤ δ*K*2^n := by gcongr; dsimp only [K]; linarith
    _ = ε*2^n := by rw [show δ*K=ε from div_mul_cancel₀ _ Kp.ne']

private theorem slope_ratio {a c i j : ℕ} (eqn : 3^i*a=3^j*c) :
    (∃ s : ℕ, c=3^s*a) ∨ (∃ s : ℕ, a=3^s*c) := by
  rcases le_total i j with low | low
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le low
    rw [pow_add,Nat.mul_assoc] at eqn
    exact Or.inr ⟨s,Nat.eq_of_mul_eq_mul_left (by positivity) eqn⟩
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le low
    rw [pow_add,Nat.mul_assoc] at eqn
    exact Or.inl ⟨s,Nat.eq_of_mul_eq_mul_left (by positivity) eqn.symm⟩

/-- A classification for *all* positive affine slopes and arbitrary natural
intercepts. For odd slopes the finite two-clock block theorem identifies
these fractions with the natural densities of actual two-clock failures. -/
theorem affine_clock_density_iff {a c : ℕ} (ap : 0 < a) (cp : 0 < c) (b d : ℕ) :
    (∀ ε > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, (missedClasses n a b c d:ℝ) ≤ ε*2^n) ↔
      (∃ s : ℕ, c=3^s*a) ∨ (∃ s : ℕ, a=3^s*c) := by
  constructor
  · intro limit
    by_contra apart
    have all (n t : ℕ) : ¬ClassMeeting n a b c d t := fun hit => apart (slope_ratio hit.2)
    have full (n : ℕ) : missedClasses n a b c d = 2^n := by simp [missedClasses, all]
    obtain ⟨N,bound⟩ := limit (1/2) (by norm_num)
    have h := bound N le_rfl
    rw [full, Nat.cast_pow, Nat.cast_ofNat] at h
    linarith [show (0:ℝ)<2^N by positivity]
  · rintro (⟨s,rfl⟩ | ⟨s,rfl⟩) ε ep
    · exact fraction_for_power s a b d ap ε ep
    · obtain ⟨N,bound⟩ := fraction_for_power s c d b cp ε ep
      exact ⟨N,fun n late => by rw [missedClasses_comm]; exact bound n late⟩

/-- The proportion of missed checkpoint classes tends to zero, with no
assumption on any positive integer orbit. -/
theorem checkpoint_missed_fraction_tends_to_zero (ε : ℝ) (positive : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (missedClasses n 3 2 27 20:ℝ) ≤ ε*2^n := by
  obtain ⟨N, small⟩ := MartasGao.martas (ε/8) (by positivity)
  refine ⟨N,fun n late => ?_⟩
  have upper : (missedClasses n 3 2 27 20:ℝ) ≤ missedClasses (n+3) 1 0 1 1 := by
    exact_mod_cast checkpoint_misses_le_adjacent n
  rw [adjacent_survival_count] at upper
  calc
    _ ≤ _ := upper
    _ ≤ (2:ℝ)^(n+3)*(ε/8) := by
      exact mul_le_mul_of_nonneg_left (small _ (by omega)) (by positivity)
    _ = ε*2^n := by rw [pow_add]; ring

private theorem small_period {a b c d : ℕ}
    (limit : ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, (missedClasses n a b c d:ℝ) ≤ ε*2^n)
    (D : ℕ) : ∃ n : ℕ, 2*D*missedClasses n a b c d < 2^n := by
  let ε : ℝ := 1/(2*D+1)
  obtain ⟨n, bound⟩ := limit ε (by dsimp [ε]; positivity)
  refine ⟨n,?_⟩
  let B := missedClasses n a b c d
  change 2*D*B < 2^n
  have h := bound n le_rfl
  change (B:ℝ) ≤ (1/(2*D+1))*(2:ℝ)^n at h
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h
  have count : B*(2*D+1) ≤ 2^n := by exact_mod_cast h
  by_cases empty : B=0
  · simp [empty]
  · rw [Nat.mul_add_one] at count
    rw [Nat.mul_comm (2*D) B]
    omega

private theorem uniformMeet_of_fraction {a b c d : ℕ}
    (limit : ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, (missedClasses n a b c d:ℝ) ≤ ε*2^n) :
    UniformMeet a b c d := by
  intro D
  obtain ⟨n,small⟩ := small_period limit D
  refine ⟨n,2^n,by positivity,window_bound_of_blocks (by positivity) small ?_⟩
  intro u
  rw [← missedClasses_in_window n a b c d u]
  exact countWindow_mono (fun _ _ miss meet => miss ⟨n,le_rfl,n,le_rfl,meet.1⟩) le_rfl

private theorem uniform_odd_iff {a c : ℕ} (aOdd : a%2=1) (cOdd : c%2=1) (b d : ℕ) :
    UniformMeet a b c d ↔ ∃ h k : ℕ, 3^h*a=3^k*c := by
  constructor
  · intro uniform
    by_contra apart
    obtain ⟨n,W,wp,works⟩ := uniform 1
    let u := 3^n*(max b d+1)
    have all (i : ℕ) : MissBy n a b c d (u+i) :=
      nonmatching_slopes aOdd cOdd (fun h k eqn => apart ⟨h,k,eqn⟩) n _ (Nat.le_add_right ..)
    classical
    have full : countWindow (MissBy n a b c d) u W = W := by
      unfold countWindow
      rw [filter_eq_self.mpr (fun i _ => all i), card_range]
    have small := works u W le_rfl
    rw [full,one_mul] at small
    omega
  · rintro ⟨h,k,eqn⟩
    exact uniformMeet_of_fraction ((affine_clock_density_iff (by omega) (by omega) b d).2
      (slope_ratio eqn))

/-- An exact classification for *independent* clocks and all positive slopes.
Write each slope as a power of two times its odd part. One bounded deadline
per error works uniformly in all long intervals exactly when the two odd
parts agree after multiplication by suitable powers of three. -/
theorem affine_two_clock_classification (i j a b c d : ℕ) (aOdd : a%2=1) (cOdd : c%2=1) :
    UniformMeet (2^i*a) b (2^j*c) d ↔ ∃ h k : ℕ, 3^h*a=3^k*c := by
  have leftOdd : (3^odds i b*a)%2=1 := by simp [Nat.mul_mod,Nat.pow_mod,aOdd]
  have rightOdd : (3^odds j d*c)%2=1 := by simp [Nat.mul_mod,Nat.pow_mod,cOdd]
  rw [uniformMeet_strip, uniform_odd_iff leftOdd rightOdd]
  constructor
  · rintro ⟨h,k,eqn⟩
    exact ⟨h+odds i b,k+odds j d,by simpa only [pow_add,Nat.mul_assoc] using eqn⟩
  · rintro ⟨h,k,eqn⟩
    refine ⟨h+odds j d,k+odds i b,?_⟩
    calc
      _ = (3^h*a)*(3^odds i b*3^odds j d) := by rw [pow_add]; ring
      _ = (3^k*c)*(3^odds i b*3^odds j d) := by rw [eqn]
      _ = _ := by rw [pow_add]; ring

/-- Includes the two slopes in the paired progressions of
`MergerProofs.ExactClocks.paired_progression_of_merger`, for all offsets. -/
theorem merger_slopes_uniform (i j h b d : ℕ) : UniformMeet (2^i) b (2^j*3^h) d := by
  have odd : 3^h%2=1 := by simp [Nat.pow_mod]
  simpa only [Nat.mul_one] using
    (affine_two_clock_classification i j 1 b (3^h) d (by decide) odd).2
      ⟨h,0,by simp⟩

/-- The parameters on which Collatz still requires a one-step lag have
upper Banach density zero. Intervals may begin at any natural number. -/
theorem neverSync_upper_banach_density_zero (D : ℕ) :
    ∃ W > 0, ∀ u m : ℕ, W ≤ m → D*countWindow NeverSync u m < m := by
  obtain ⟨n,small⟩ := small_period checkpoint_missed_fraction_tends_to_zero D
  refine ⟨2^n,by positivity,window_bound_of_blocks (by positivity) small ?_⟩
  intro u
  rw [← missedClasses_in_window n 3 2 27 20 u]
  exact countWindow_mono (fun _ _ h meet => h n meet.1) le_rfl

/-- The explicit, decidable set in `collatz_iff_clock_residual` has upper
Banach density zero, including when the interval starts below the cutoff. -/
theorem clockResidual_upper_banach_density_zero (D : ℕ) :
    ∃ W > 0, ∀ u m : ℕ, W ≤ m → D*countWindow ClockResidual u m < m := by
  obtain ⟨n,small⟩ := small_period checkpoint_missed_fraction_tends_to_zero (2*D)
  let K := 21*3^n
  have after (t : ℕ) (large : K ≤ t) : ClockResidual t → ¬ClassMeeting n 3 2 27 20 t := by
    intro residual hit
    apply residual
    have late : n ≤ checkpointDeadline t :=
      Nat.le_log_of_pow_le (by decide) (by dsimp only [K] at large; omega)
    simpa only [Nat.add_sub_of_le late] using (hit.later (checkpointDeadline t-n)).1
  let p := 2^n
  have pp : 0 < p := by dsimp only [p]; positivity
  have tail (v l : ℕ) (large : K ≤ v) (long : p ≤ l) :
      (2*D)*countWindow ClockResidual v l < l := by
    have mono := countWindow_mono (P:=ClockResidual) (Q:=fun t => ¬ClassMeeting n 3 2 27 20 t)
      (u:=v) (m:=l) (l:=l)
      (fun i _ => after (v+i) (large.trans (Nat.le_add_right ..))) le_rfl
    exact (Nat.mul_le_mul_left _ mono).trans_lt (window_bound_of_blocks pp small
      (fun w => (missedClasses_in_window n 3 2 27 20 w).le) v l long)
  refine ⟨2*D*K + K + p,by omega,fun u m long => ?_⟩
  have head := countWindow_le_length ClockResidual u K
  have hK : K ≤ m := by omega
  have pay : 2*D*K ≤ m := by omega
  have headBound := (Nat.mul_le_mul_left (2*D) head).trans pay
  have tailBound := tail (u+K) (m-K) (Nat.le_add_left ..) (by omega)
  have split := countWindow_add ClockResidual u K (m-K)
  rw [Nat.add_sub_of_le hK] at split
  rw [split,Nat.mul_add]
  rw [Nat.mul_assoc] at headBound tailBound
  omega

/-- The actual starting integers on which one needs to prove convergence
have upper Banach density zero measured among all integers. -/
theorem testStart_upper_banach_density_zero (D : ℕ) :
    ∃ W > 0, ∀ u m : ℕ, W ≤ m → D*countWindow TestStart u m < m := by
  obtain ⟨W,wp,works⟩ := clockResidual_upper_banach_density_zero D
  refine ⟨W,wp,fun u m long => ?_⟩
  have count : countWindow TestStart u m ≤ countWindow ClockResidual (u/27) m := by
    apply countWindow_le_of_injOn (fun i => (u+i)/27-u/27)
    · intro i within ⟨_,retained⟩
      change (u+i)/27-u/27 < m ∧ ClockResidual (u/27+((u+i)/27-u/27))
      refine ⟨by omega,?_⟩
      rwa [show u/27+((u+i)/27-u/27)=(u+i)/27 by omega]
    · intro i _ ⟨ri,_⟩ j _ ⟨rj,_⟩ same
      change (u+i)/27-u/27 = (u+j)/27-u/27 at same
      omega
  exact (Nat.mul_le_mul_left D count).trans_lt (works (u/27) m long)

#print axioms adjacent_survival_count
#print axioms affine_clock_density_iff
#print axioms affine_two_clock_classification
#print axioms merger_slopes_uniform
#print axioms checkpoint_missed_fraction_tends_to_zero
#print axioms neverSync_upper_banach_density_zero
#print axioms clockResidual_upper_banach_density_zero
#print axioms testStart_upper_banach_density_zero

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[``affine_clock_density_iff, ``affine_two_clock_classification, ``merger_slopes_uniform,
                ``checkpoint_clock_bounds, ``collatz_iff_one_step_on_exceptions, ``zero_exception,
                ``neverSync_upper_banach_density_zero, ``checkpoint_lag_bound,
                ``residual_iff_miss, ``residual_block, ``residual_in_each_shell, ``collatz_iff_clock_residual,
                ``clockResidual_upper_banach_density_zero, ``collatz_iff_test_starts,
                ``testStart_upper_banach_density_zero] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"

end Collatz.AffineMeetings.CheckpointMeetingClocks
