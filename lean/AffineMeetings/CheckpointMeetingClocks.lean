module

public import AffineMeetings.AffineMeetingClocks
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Meeting times for the convergence test at 20 modulo 27

The paths from `24*t+16` and `24*t+17` start with JJJ and KJK. This
identifies the two checkpoint trajectories with a single binary class of
consecutive starts. The two odd steps in the second prefix account for
the binomial obstruction to a fast meeting.
-/

namespace Collatz.AffineMeetings.CheckpointMeetingClocks

open Finset AffineMeetingClocks

theorem adjacent_prefix (t : ℕ) :
    T^[3] (24*t+16) = 3*t+2 ∧ T^[3] (24*t+17) = 27*t+20 ∧
      odds 3 (24*t+16) = 0 ∧ odds 3 (24*t+17) = 2 := by
  have left := affine_row 3 1 16 0 (3*t)
  have right := affine_row 3 1 17 0 (3*t)
  simp only [Nat.one_mul, Nat.zero_add, Nat.mul_one, show (2:ℕ)^3=8 by decide,
    show odds 3 16=0 by decide, show odds 3 17=2 by decide, show T^[3] 16=2 by decide,
    show T^[3] 17=20 by decide] at left right
  rw [show 8*(3*t) = 24*t by ring] at left right
  exact ⟨by simpa using left.1, by rw [right.1]; ring, left.2, right.2⟩

/-- Exact equality of the class tests, including the odd-count correction. -/
theorem adjacent_class_iff (n t : ℕ) :
    ClassMeeting (n+3) 1 0 1 1 (24*t+16) ↔ ClassMeeting n 3 2 27 20 t := by
  obtain ⟨left,right,lo,ro⟩ := adjacent_prefix t
  unfold ClassMeeting
  simp only [Nat.one_mul, Nat.add_zero, Nat.mul_one]
  change (_ ∧ 3^odds (n+3) (24*t+16) = 3^odds (n+3) (24*t+17)) ↔ _
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Nat.add_comm n 3,
    odds_add, odds_add, left, right, lo, ro, Nat.zero_add]
  apply and_congr_right
  intro _
  rw [pow_add, show (3:ℕ)^2=9 by decide]
  omega

/-- The class 36 modulo 64 already coalesces after six shortcut steps. -/
theorem checkpoint_class_36 (q : ℕ) :
    T^[6] (3*(36+64*q)+2) = T^[6] (27*(36+64*q)+20) :=
  (classMeeting_iff 6 3 2 27 20 36).1 (by decide) q

/-- The upper comparison is an injection into the missed consecutive classes
at clock `n+3`. As proportions it has factor eight. -/
theorem checkpoint_misses_le_adjacent (n : ℕ) :
    missedClasses n 3 2 27 20 ≤ missedClasses (n+3) 1 0 1 1 := by
  let f (t : ℕ) := (24*t+16)%2^(n+3)
  apply card_le_card_of_injOn f
  · intro t ht
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
    exact fun hit => (mem_filter.mp ht).2 ((adjacent_class_iff n t).1 ((classMeeting_mod ..).1 hit))
  · intro x hx y hy eqn
    have same : 24*x+16 ≡ 24*y+16 [MOD 2^(n+3)] := eqn
    have mult := same.add_right_cancel' 16
    rw [show 2^(n+3) = 8*2^n by rw [pow_add]; ring,
      show 24*x = 8*(3*x) by ring, show 24*y = 8*(3*y) by ring] at mult
    have atTwo := Nat.ModEq.mul_left_cancel' (by decide : (8:ℕ)≠0) mult
    have cancel := Nat.ModEq.cancel_left_of_coprime
      ((by decide : Nat.Coprime 2 3).pow_left n) atTwo
    exact cancel.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
      (mem_range.mp (mem_filter.mp hy).1)

/-- Every complete period beyond the cutoff has between the displayed
binomial sum and the adjacent-pair count of two-clock failures. -/
theorem checkpoint_clock_bounds (n k u : ℕ) (large : 21*3^n ≤ u) :
    let m := countWindow (MissBy n 3 2 27 20) u (2^n)
    n.choose k + n.choose (k+1) ≤ m ∧ m ≤ missedClasses (n+3) 1 0 1 1 := by
  dsimp only
  rw [two_clock_block (by decide) (by decide) (by simpa [Nat.mul_comm] using large)]
  refine ⟨?_,checkpoint_misses_le_adjacent n⟩
  simpa [sum_range_succ] using binomial_clock_obstruction n 3 2 20 2 k (by decide)

/-- Parameters whose checkpoint pair never meets at equal clocks. -/
def NeverSync (t : ℕ) : Prop := ∀ n : ℕ, T^[n] (3*t+2) ≠ T^[n] (27*t+20)

private theorem root_cycle (n : ℕ) :
    (T^[n] 1 = 1 ∧ T^[n] 2 = 2) ∨ (T^[n] 1 = 2 ∧ T^[n] 2 = 1) := by
  induction n with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rcases ih with ⟨one,two⟩ | ⟨one,two⟩ <;> rw [one,two] <;> decide

private theorem lag_of_converges {a b : ℕ} (left : Converges a) (right : Converges b) :
    ∃ n, T^[n] a = T^[n] b ∨ T^[n+1] a = T^[n] b := by
  obtain ⟨i,hi⟩ := left
  obtain ⟨j,hj⟩ := right
  refine ⟨i+j,?_⟩
  have l : T^[i+j] a = T^[j] 1 := by rw [Nat.add_comm, Function.iterate_add_apply,hi]
  have r : T^[i+j] b = T^[i] 1 := by rw [Function.iterate_add_apply,hj]
  rw [Function.iterate_succ_apply',l,r]
  rcases root_cycle i with ⟨h,_⟩ | ⟨h,_⟩ <;>
    rcases root_cycle j with ⟨g,_⟩ | ⟨g,_⟩ <;> rw [h,g] <;> decide

/-- The full positive conjecture is equivalent to one prescribed one-step
lag on just the parameters with no equal-clock meeting. -/
theorem collatz_iff_one_step_on_exceptions :
    (∀ x : ℕ, 0 < x → Converges x) ↔
      ∀ t : ℕ, NeverSync t → ∃ n, T^[n+1] (3*t+2) = T^[n] (27*t+20) := by
  constructor
  · intro all t exceptional
    obtain ⟨n,hit | lag⟩ := lag_of_converges (all (3*t+2) (by omega)) (all (27*t+20) (by omega))
    · exact (exceptional n hit).elim
    · exact ⟨n,lag⟩
  · intro repairs
    have criterion := InverseGenerators.all_generated_iff_checkpoint
    simp only [InverseGenerators.generated_iff_converges] at criterion
    apply criterion.mpr
    intro t converged
    apply merges_converges _ converged
    by_cases exceptional : NeverSync t
    · obtain ⟨n,lag⟩ := repairs t exceptional
      exact ⟨_,⟨n+1,lag⟩,⟨n,rfl⟩⟩
    · unfold NeverSync at exceptional
      push Not at exceptional
      obtain ⟨n,hit⟩ := exceptional
      exact ⟨_,⟨n,hit⟩,⟨n,rfl⟩⟩

/-- The prescribed lag for a parameter forces this lower bound on its clock. -/
theorem checkpoint_lag_bound {n t : ℕ} (hit : T^[n+1] (3*t+2) = T^[n] (27*t+20)) :
    t < 21*3^(n+1) := by
  simpa only [show max 20 2+1=21 by decide,Nat.mul_comm 21] using
    clock_lag_bound (c := 3) (by decide) (by decide : 0 < 1) hit.symm

/-- A computable deadline chosen to satisfy the rigidity cutoff for t ≥ 21. -/
def checkpointDeadline (t : ℕ) : ℕ := Nat.log 3 (t/21)

/-- Membership is decidable by running the two finite trajectories. -/
def ClockResidual (t : ℕ) : Prop :=
  T^[checkpointDeadline t] (3*t+2) ≠ T^[checkpointDeadline t] (27*t+20)

instance (t : ℕ) : Decidable (ClockResidual t) :=
  inferInstanceAs (Decidable (T^[checkpointDeadline t] (3*t+2) ≠ T^[checkpointDeadline t] (27*t+20)))

theorem residual_iff_miss (t : ℕ) :
    ClockResidual t ↔ MissBy (checkpointDeadline t) 3 2 27 20 t := by
  by_cases early : t < 21
  · have zero : checkpointDeadline t=0 := by simp [checkpointDeadline,Nat.div_eq_of_lt early]
    simp [ClockResidual,MissBy,zero]
  have limit := Nat.pow_log_le_self 3 (by omega : t/21 ≠ 0)
  have cut : 3^(checkpointDeadline t)*(max 2 20+1) ≤ t := by
    change 3^Nat.log 3 (t/21)*21 ≤ t
    omega
  apply not_congr
  refine ⟨fun hit => ⟨_,le_rfl,_,le_rfl,hit⟩,fun hit => ?_⟩
  exact ((classMeeting_mod ..).1 ((meeting_by_iff_class (by decide) (by decide) cut).1 hit)).1

theorem deadline_on_shell {n t : ℕ} (lo : 21*3^n ≤ t) (hi : t < 21*3^(n+1)) :
    checkpointDeadline t = n :=
  Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)

/-- The logarithmic clock has the exact failure count on every full binary
period contained in one of its ternary intervals. -/
theorem residual_block {n u : ℕ} (lo : 21*3^n ≤ u) (hi : u+2^n ≤ 21*3^(n+1)) :
    countWindow ClockResidual u (2^n) = missedClasses n 3 2 27 20 := by
  have equiv (i : ℕ) (h : i < 2^n) : ClockResidual (u+i) ↔ MissBy n 3 2 27 20 (u+i) := by
    rw [residual_iff_miss,deadline_on_shell (lo.trans (Nat.le_add_right ..)) (by omega)]
  rw [← two_clock_block (a:=3) (c:=27) (by decide) (by decide) (by simpa [Nat.mul_comm] using lo)]
  exact le_antisymm (countWindow_mono (fun i h => (equiv i h).1) le_rfl)
    (countWindow_mono (fun i h => (equiv i h).2) le_rfl)

/-- Every ternary interval contains a survivor in its first binary period. -/
theorem residual_in_each_shell (n : ℕ) :
    ∃ i < 2^n, ClockResidual (21*3^n+i) := by
  apply countWindow_pos.mp
  have fit : 21*3^n+2^n ≤ 21*3^(n+1) := by
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) n
    rw [pow_succ]
    omega
  rw [residual_block le_rfl fit]
  have lower := binomial_clock_obstruction n 3 2 20 2 0 (by decide)
  have positive : 0 < ∑ j ∈ range 2, n.choose (0+j) := by simp [sum_range_succ, Nat.add_comm]
  exact positive.trans_le lower

/-- Collatz reduced to an explicit, decidable set of checkpoint parameters.
At each remaining pair it suffices to find a meeting with lag zero or one. -/
theorem collatz_iff_clock_residual :
    (∀ x : ℕ, 0 < x → Converges x) ↔ ∀ t : ℕ, ClockResidual t →
      ∃ n, T^[n] (3*t+2) = T^[n] (27*t+20) ∨ T^[n+1] (3*t+2) = T^[n] (27*t+20) := by
  constructor
  · intro all t _
    exact lag_of_converges (all _ (by omega)) (all _ (by omega))
  · intro residual
    apply collatz_iff_one_step_on_exceptions.mpr
    intro t exceptional
    obtain ⟨n,hit | lag⟩ := residual t (exceptional _)
    · exact (exceptional n hit).elim
    · exact ⟨n,lag⟩

/-- A decidable set of positive starts in the progression 20 modulo 27.
The logarithmic test is performed at the unique parameter of the start. -/
def TestStart (y : ℕ) : Prop := y%27=20 ∧ ClockResidual (y/27)

instance (y : ℕ) : Decidable (TestStart y) :=
  inferInstanceAs (Decidable (y%27=20 ∧ ClockResidual (y/27)))

/-- Checking convergence just on these explicitly selected starts is
equivalent to the positive Collatz conjecture. -/
theorem collatz_iff_test_starts :
    (∀ y : ℕ, 0 < y → Converges y) ↔ ∀ y : ℕ, TestStart y → Converges y := by
  constructor
  · intro all y hy
    exact all y (by have := hy.1; omega)
  · intro tested
    have criterion := InverseGenerators.all_generated_iff_checkpoint
    simp only [InverseGenerators.generated_iff_converges] at criterion
    apply criterion.mpr
    intro t left
    by_cases residual : ClockResidual t
    · apply tested
      exact ⟨by omega,by rwa [show (27*t+20)/27=t by omega]⟩
    · have hit : T^[checkpointDeadline t] (3*t+2) = T^[checkpointDeadline t] (27*t+20) :=
        Classical.not_not.mp residual
      exact merges_converges ⟨_,⟨_,hit⟩,⟨_,rfl⟩⟩ left

/-- The exceptional set contains zero. Both starts converge and the required
one-step meeting already occurs at `n=5`. -/
theorem zero_exception : NeverSync 0 ∧ T^[6] 2 = T^[5] 20 := by
  refine ⟨fun n => ?_,by decide⟩
  change T^[n] 2 ≠ T^[n] 20
  by_cases early : n < 6
  · interval_cases n <;> decide
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 6 ≤ n)
  rw [Function.iterate_add_apply, Function.iterate_add_apply, show T^[6] 2=2 by decide,
    show T^[6] 20=1 by decide]
  rcases root_cycle k with ⟨one,two⟩ | ⟨one,two⟩ <;> omega

#print axioms checkpoint_clock_bounds
#print axioms collatz_iff_one_step_on_exceptions
#print axioms checkpoint_lag_bound
#print axioms collatz_iff_clock_residual
#print axioms collatz_iff_test_starts
#print axioms zero_exception

end Collatz.AffineMeetings.CheckpointMeetingClocks
