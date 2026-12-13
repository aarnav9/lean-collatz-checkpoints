module

public import AffineMeetings.AffineMeetingClocks
public import MergerProofs.ClockSufficiency

@[expose] public section

/-!
# Which affine slopes permit meetings at bounded clocks?

Translation of an intercept can be paid for by finitely many comparisons
of adjacent integers. A change of slope from `a` to `3^s*a` can also be
paid for this way. The two length-`s` prefixes are all even and all odd.
The resulting comparison holds for actual counts at every finite deadline.
-/

namespace Collatz.AffineMeetings.AffineMeetingClocks

open Finset CheckpointInverseTree

private theorem misses_triangle (n a b c d e f : ℕ) :
    missedClasses n a b e f ≤ missedClasses n a b c d + missedClasses n c d e f := by
  unfold missedClasses
  refine (card_le_card (t := _ ∪ _) ?_).trans (card_union_le _ _)
  intro t ht
  obtain ⟨inside,miss⟩ := mem_filter.mp ht
  by_cases left : ClassMeeting n a b c d t
  · exact mem_union_right _ (mem_filter.mpr ⟨inside, fun right =>
      miss ⟨left.1.trans right.1,left.2.trans right.2⟩⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨inside,left⟩)

private theorem periods (n a b c d u k : ℕ) :
    countWindow (fun t => ¬ClassMeeting n a b c d t) u (k*2^n) = k*missedClasses n a b c d := by
  induction k with
  | zero => simp [countWindow]
  | succ k ih => rw [Nat.succ_mul,countWindow_add,ih,missedClasses_in_window,Nat.succ_mul]

/-- Restricting the parameter to `at+b` costs at most a factor `a` in a
full period. The target interval can start anywhere. -/
private theorem restrict_count {n a b p c d e f : ℕ} (ap : 0 < a)
    (room : a*p ≤ c*2^n) :
    countWindow (fun t => ¬ClassMeeting n 1 d e f (a*t+b)) 0 p ≤ c*missedClasses n 1 d e f := by
  classical
  rw [← periods n 1 d e f b c]
  apply countWindow_le_of_injOn (fun t => a*t)
  · intro t bound miss
    exact ⟨(Nat.mul_lt_mul_of_pos_left bound ap).trans_le room,
      by simpa only [Nat.zero_add,Nat.add_comm b] using miss⟩
  · exact fun _ _ _ _ _ _ => Nat.eq_of_mul_eq_mul_left ap

private theorem translation_step (n b d : ℕ) :
    missedClasses n 1 b 1 (b+d) ≤ d*missedClasses n 1 0 1 1 := by
  induction d with
  | zero => simp [missedClasses,ClassMeeting]
  | succ d ih =>
    have next : missedClasses n 1 (b+d) 1 (b+d+1) = missedClasses n 1 0 1 1 := by
      rw [← missedClasses_in_window n 1 0 1 1 (b+d)]
      unfold missedClasses countWindow
      congr 1
      ext i
      simp only [mem_filter,ClassMeeting,Nat.one_mul,Nat.add_zero,Nat.mul_one]
      rw [Nat.add_comm i (b+d), show i+(b+d+1)=b+d+i+1 by omega]
    have tri := misses_triangle n 1 b 1 (b+d) 1 (b+d+1)
    rw [next] at tri
    exact tri.trans (by rw [Nat.succ_mul]; omega)

theorem missedClasses_comm (n a b c d : ℕ) :
    missedClasses n a b c d = missedClasses n c d a b := by
  unfold missedClasses
  congr 1
  apply filter_congr
  intro t _
  exact not_congr ⟨fun h => ⟨h.1.symm,h.2.symm⟩,fun h => ⟨h.1.symm,h.2.symm⟩⟩

private theorem parallel (n a b d : ℕ) (ap : 0 < a) :
    missedClasses n a b a d ≤ a*(max b d)*missedClasses n 1 0 1 1 := by
  wlog order : b ≤ d generalizing b d
  · rw [missedClasses_comm,max_comm]
    exact this d b (by omega)
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le order
  have localCount : missedClasses n a b a (b+h) ≤
      countWindow (fun t => ¬ClassMeeting n 1 0 1 h (a*t+b)) 0 (2^n) := by
    rw [← missedClasses_in_window n a b a (b+h) 0]
    apply countWindow_mono _ le_rfl
    intro t _ miss meet
    apply miss
    have eqn := meet.1
    have slopes := meet.2
    simp only [Nat.one_mul,Nat.add_zero,Nat.mul_one] at eqn slopes
    simpa only [ClassMeeting, ← Nat.add_assoc] using
      And.intro eqn (congrArg (· * a) slopes)
  have sub := restrict_count (b:=b) (d:=0) (e:=1) (f:=h) ap (by rfl : a*2^n ≤ a*2^n)
  have shift := translation_step n 0 h
  simp only [Nat.zero_add] at shift
  refine (localCount.trans sub).trans ?_
  calc
    _ ≤ a*(h*missedClasses n 1 0 1 1) := Nat.mul_le_mul_left _ shift
    _ ≤ _ := by rw [← Nat.mul_assoc]; gcongr; omega

private theorem slope_change (n s a b : ℕ) (ap : 0 < a) :
    missedClasses n a b (3^s*a) (rho^[s] b) ≤
      a*(2^s-1)*missedClasses (n+s) 1 0 1 1 := by
  let A := 2^s*a
  let B := 2^s*b
  let h := 2^s-1
  have carry (x : ℕ) : 2^s*x+h = gamma^[s] x := by
    have eqn := gamma_iter_add_one s x
    rw [Nat.mul_add_one] at eqn
    dsimp [h]
    have : 0 < 2^s := by positivity
    omega
  have image (x : ℕ) : rho^[s] (a*x+b) = (3^s*a)*x+rho^[s] b := by
    have whole := rho_iter_add_one s (a*x+b)
    have atB := rho_iter_add_one s b
    rw [show 3^s*(a*x+b+1)=(3^s*a)*x+3^s*(b+1) by ring, ← atB] at whole
    omega
  have transfer (t : ℕ) (meet : ClassMeeting (n+s) 1 0 1 h (A*t+B)) :
      ClassMeeting n a b (3^s*a) (rho^[s] b) t := by
    apply (classMeeting_iff ..).2
    intro q
    let x := a*(t+2^n*q)+b
    have next := (classMeeting_iff ..).1 meet (a*q)
    have param : A*t+B+2^(n+s)*(a*q)=2^s*x := by dsimp [A,B,x]; rw [pow_add]; ring
    simp only [Nat.one_mul,Nat.add_zero,param] at next
    rw [carry, Function.iterate_add_apply, Function.iterate_add_apply, halve_to_target,
      run_complete, image] at next
    exact next
  have localCount : missedClasses n a b (3^s*a) (rho^[s] b) ≤
      countWindow (fun t => ¬ClassMeeting (n+s) 1 0 1 h (A*t+B)) 0 (2^n) := by
    rw [← missedClasses_in_window n a b (3^s*a) (rho^[s] b) 0]
    exact countWindow_mono (fun _ _ => mt (transfer _)) le_rfl
  have room : A*2^n ≤ a*2^(n+s) := by dsimp [A]; rw [pow_add]; exact le_of_eq (by ring)
  have sub := restrict_count (b:=B) (d:=0) (e:=1) (f:=h) (by dsimp [A]; positivity) room
  have shift := translation_step (n+s) 0 h
  simp only [Nat.zero_add] at shift
  simpa only [Nat.mul_assoc] using (localCount.trans sub).trans (Nat.mul_le_mul_left a shift)

/-- All coefficients, intercepts, ternary exponents and deadlines vary.
Only the consecutive-pair counts on the right are needed. -/
theorem affine_misses_le_adjacent (n s a b d : ℕ) (ap : 0 < a) :
    missedClasses n a b (3^s*a) d ≤
      a*(2^s-1)*missedClasses (n+s) 1 0 1 1 +
      (3^s*a)*max (rho^[s] b) d*missedClasses n 1 0 1 1 :=
  (misses_triangle n a b (3^s*a) (rho^[s] b) (3^s*a) d).trans
    (Nat.add_le_add (slope_change n s a b ap) (parallel n (3^s*a) _ d (by positivity)))

/-- If the slopes cannot agree after multiplying each by a power of three,
every sufficiently large parameter misses every pair of clocks up to n. -/
theorem nonmatching_slopes {a b c d : ℕ} (aOdd : a%2=1) (cOdd : c%2=1)
    (apart : ∀ i j : ℕ, 3^i*a ≠ 3^j*c) (n t : ℕ)
    (large : 3^n*(max b d+1) ≤ t) : MissBy n a b c d t :=
  fun hit => apart _ _ ((meeting_by_iff_class aOdd cOdd large).1 hit).2

#print axioms affine_misses_le_adjacent
#print axioms nonmatching_slopes

end Collatz.AffineMeetings.AffineMeetingClocks
