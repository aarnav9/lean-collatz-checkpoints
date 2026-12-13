module

public import MergerProofs.Orbit
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Lower bounds for a checkpoint merger

At the checkpoint, trace the last two steps backward. There are only two possible
states, each at the end of an all-odd run. A shorter path attempting to meet one
of these runs must enter an interval `[A*x, A*(x+1))`. If `3^m` divides the
left endpoint, a suffix with exactly `m` odd steps can be translated to a positive
orbit ending at the interval remainder. That orbit supplies the lower bound.
-/

namespace Collatz.CheckpointRate

/-! ## The interval forced by a meeting with an odd run -/

private theorem shifted_lower_nat {w : List Branch} {x : ℕ} (path : Follows w x) :
    3^oddCount w * (x + 1) ≤ 2^w.length * (T^[w.length] x + 1) := by
  induction w generalizing x with
  | nil => simp [oddCount]
  | cons b w ih =>
    cases b with
    | J =>
      have tail := ih path.2
      have step := two_mul_T_even path.1
      have shifted : x + 1 ≤ 2 * (T x + 1) := by omega
      simp only [List.length_cons, oddCount, pow_succ, Function.iterate_succ_apply]
      nlinarith only [tail, Nat.mul_le_mul_left (3^oddCount w) shifted]
    | K =>
      have tail := ih path.2
      have step := two_mul_T_odd path.1
      have shifted : 3 * (x + 1) = 2 * (T x + 1) := by omega
      simp only [List.length_cons, oddCount, pow_succ, Function.iterate_succ_apply]
      nlinarith only [tail, congrArg (fun n => 3^oddCount w * n) shifted]

/-- A word taking a start strictly below a binary multiple ends strictly
below the corresponding ternary multiple. -/
theorem below_multiple {w : List Branch} {z k : ℕ} (f : Follows w z)
    (below : z < 2^w.length*k) : T^[w.length] z < 3^oddCount w*k := by
  induction w generalizing z k with
  | nil => simpa [oddCount] using below
  | cons b w ih =>
    simp only [List.length_cons,pow_succ] at below
    rw [List.length_cons, Function.iterate_succ_apply]
    cases b with
    | J =>
      have e := two_mul_T_even f.1
      exact ih f.2 (by nlinarith)
    | K =>
      have o := two_mul_T_odd f.1
      have under : T z < 2^w.length*(3*k) := by nlinarith
      have tailBound := ih f.2 under
      simpa only [oddCount,pow_succ,mul_assoc] using tailBound

private theorem odd_count_run (t : ℕ) : oddCount (List.replicate t .K) = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ,oddCount,ih]

/-- If the last t steps meet an all-odd run from X+1 = k(x+1), their
starting point lies in an interval of width k times a power of three. -/
theorem scaled_run_suffix_interval {x X k t U : ℕ} (kp : 0 < k)
    (base : X+1 = k*(x+1)) (run : Follows (List.replicate t .K) X)
    (meet : T^[t] U = T^[t] X) :
    let A := k*3^(t-oddCount (itinerary t U))
    A*x ≤ U ∧ U < A*(x+1) := by
  let w := itinerary t U
  let b := oddCount w
  let M := 3^(t-b)
  change k*M*x ≤ U ∧ U < k*M*(x+1)
  have len : w.length = t := itinerary_length _ _
  have lower := shifted_lower_nat run
  rw [List.length_replicate,odd_count_run] at lower
  have oddRunHeight := le_antisymm (PhaseBounds.shifted_iterate_growth t X) lower
  have incomingHeight : 2^t*T^[t] X = 3^b*U + offset w := by
    simpa only [len,meet] using affine_certificate w U (follows_itinerary t U)
  have offsetBound : offset w + 2^t ≤ 3^t := by simpa only [len] using (PhaseBounds.word_data_bound w).2
  have oddCountBound : b ≤ t := by simpa only [len] using oddCount_le_length w
  have factor : 3^b*M = 3^t := by dsimp [M]; rw [← pow_add]; congr 1; omega
  have origin : k*x ≤ X := by nlinarith only [base,kp]
  have lowerBound : M*X ≤ U := by
    apply Nat.le_of_mul_le_mul_left (c := 3^b) _ (by positivity)
    rw [← mul_assoc, factor]
    nlinarith only [oddRunHeight,incomingHeight,offsetBound]
  constructor
  · calc
      k*M*x = M*(k*x) := by ring
      _ ≤ M*X := Nat.mul_le_mul_left _ origin
      _ ≤ U := lowerBound
  · apply Nat.lt_of_mul_lt_mul_left (a := 3^b)
    calc
      3^b*U < 3^t*(X+1) := by
        nlinarith only [oddRunHeight,incomingHeight, Nat.zero_le (offset w), pow_pos (by decide : 0 < (2:ℕ)) t]
      _ = 3^b*(k*M*(x+1)) := by rw [← factor,base]; ring

/-- To enter the interval [A*x, A*(x+1)) from below x, the word must
have more odd steps than any ternary power dividing the lower endpoint. -/
theorem interval_requires_more_odds {z x A U m : ℕ} {w : List Branch} (small : z < x)
    (path : Follows w z) (meet : T^[w.length] z = U)
    (lo : A*x ≤ U) (hi : U < A*(x+1)) (divides : 3^m ∣ A*x) : m < oddCount w := by
  by_contra! tooFew
  obtain ⟨q, qeq⟩ := (pow_dvd_pow 3 tooFew).trans divides
  have lowStart : 2^w.length*q ≤ z := by
    by_contra! below
    have last := below_multiple path below
    rw [meet,← qeq] at last
    omega
  let B := 2^w.length*A
  have lowProduct : B*x ≤ 3^oddCount w*z := calc
    B*x = 3^oddCount w*(2^w.length*q) := by dsimp [B]; rw [mul_assoc,qeq]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ lowStart
  have upper := shifted_lower_nat path
  rw [meet] at upper
  have highProduct : 3^oddCount w*(z+1) ≤ B*(x+1) := calc
    _ ≤ 2^w.length*(U+1) := upper
    _ ≤ 2^w.length*(A*(x+1)) := Nat.mul_le_mul_left _ hi
    _ = B*(x+1) := by dsimp [B]; ring
  have order : 3^oddCount w ≤ B := by nlinarith only [lowProduct, highProduct]
  have reversed : 3^oddCount w * x ≤ 3^oddCount w * z :=
    (Nat.mul_le_mul_right x order).trans lowProduct
  exact (Nat.mul_lt_mul_of_pos_left small (by positivity)).not_ge reversed

/-- A smaller root meeting the t-th state of an all-odd run from a shifted
multiple X+1 = k(x+1) needs more than v₃(x) odd steps in its excess prefix. -/
theorem scaled_run_extra_odd_steps {x z X k t l : ℕ} (pos : 0 < x) (small : z < x)
    (kp : 0 < k) (base : X+1 = k*(x+1))
    (run : Follows (List.replicate t .K) X) (meet : T^[l+t] z = T^[t] X) :
    padicValNat 3 x < oddCount (itinerary l z) := by
  let U := T^[l] z
  have link : T^[t] U = T^[t] X := by rw [← meet, Nat.add_comm l t, Function.iterate_add_apply]
  obtain ⟨lo, hi⟩ := scaled_run_suffix_interval kp base run link
  exact interval_requires_more_odds (by omega) (follows_itinerary l z)
    (by rw [itinerary_length]) lo hi
    (((Valuation.dvd_iff (p := 3) pos.ne').2 le_rfl).mul_left _)

private theorem odd_run_ge_start {X t : ℕ} (run : Follows (List.replicate t .K) X) :
    X ≤ T^[t] X := by
  induction t generalizing X with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ] at run
    rw [Function.iterate_succ_apply]
    have odd := two_mul_T_odd run.1
    exact (show X ≤ T X by omega).trans (ih run.2)

/-- While the larger trajectory takes odd steps, it increases at every step and
stays ahead of any trajectory that started below it. -/
private theorem below_odd_run {z X t j : ℕ} (smaller : z < X)
    (run : Follows (List.replicate t .K) X) (time : j ≤ t) : T^[j] z < T^[t] X := by
  induction t generalizing X z j with
  | zero => simpa [show j = 0 by omega] using smaller
  | succ t ih =>
    rw [List.replicate_succ] at run
    rw [Function.iterate_succ_apply T t]
    have odd := two_mul_T_odd run.1
    cases j with
    | zero => exact ih (j := 0) (by omega : z < T X) run.2 (Nat.zero_le t)
    | succ j =>
      have upper := immediate_linear_bound z
      rw [Function.iterate_succ_apply T j]
      exact ih (by omega : T z < T X) run.2 (by omega)

/-- Inverse delay from x to the t-th odd-run state of a shifted multiple. -/
theorem scaled_run_inverse_delay {x z X k t j : ℕ} (pos : 0 < x) (small : z < x)
    (kp : 0 < k) (base : X+1 = k*(x+1))
    (run : Follows (List.replicate t .K) X) (meet : T^[j] z = T^[t] X) :
    t+padicValNat 3 x < j := by
  have x_le_X : x ≤ X := by nlinarith only [base, kp]
  have time : t < j := by
    by_contra! early
    exact (below_odd_run (small.trans_le x_le_X) run early).ne meet
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' time.le
  have oddStepsNeeded := scaled_run_extra_odd_steps pos small kp base run meet
  have lengthBudget := oddCount_le_length (itinerary l z)
  rw [itinerary_length] at lengthBudget
  omega

/-- A smaller start needs at least t + v₃(x) + 1 steps to reach the t-th
state of the initial run from x itself. -/
theorem odd_run_inverse_delay {x z t j : ℕ} (pos : 0 < x) (small : z < x)
    (run : Follows (List.replicate t .K) x) (meet : T^[j] z = T^[t] x) :
    t+padicValNat 3 x < j :=
  scaled_run_inverse_delay pos small (k := 1) (by decide) (by simp) run meet

/-! ## The last two steps before the checkpoint -/

private theorem doubled_run {x t : ℕ} (run : Follows (List.replicate t .K) x) :
    Follows (List.replicate (t+1) .K) (2*x+1) ∧
      T^[t+1] (2*x+1) = 3*T^[t] x+2 := by
  induction t generalizing x with
  | zero =>
    have e := two_mul_T_odd (x := 2*x+1) (by omega)
    exact ⟨⟨by omega,trivial⟩, by simpa using (show T (2*x+1) = 3*x+2 by omega)⟩
  | succ t ih =>
    rw [List.replicate_succ] at run
    obtain ⟨tail, ending⟩ := ih run.2
    have first := two_mul_T_odd run.1
    have double := two_mul_T_odd (x := 2*x+1) (by omega)
    have link : T (2*x+1) = 2*T x+1 := by omega
    constructor
    · rw [List.replicate_succ]
      exact ⟨by omega,link ▸ tail⟩
    · rw [Function.iterate_succ_apply T (t+1),link,ending,Function.iterate_succ_apply T t]

private theorem step_eq (x : ℕ) : 2*T x = x ∨ 2*T x = 3*x+1 := by
  by_cases even : x%2 = 0
  · exact Or.inl (two_mul_T_even even)
  · exact Or.inr (two_mul_T_odd (by omega))

/-- The two parity equations leave two possible two-step preimages.
The residue modulo 3 comes from the last odd step into `E`. -/
private theorem two_step_preimages {E V : ℕ}
    (even : E % 2 = 0) (nextOdd : T E % 2 = 1) (endResidue : E % 3 = 2)
    (meet : T (T V) = T (T E)) : V = E ∨ V = 3 * E + 2 := by
  have firstStep := step_eq V
  have secondStep := step_eq (T V)
  have halve := two_mul_T_even even
  have odd := two_mul_T_odd nextOdd
  omega

/-- Two steps back from the one-halving checkpoint, a path reaches
the end of the odd run from x or the end of the longer run from 2x+1. -/
theorem checkpoint_two_step_sources {x z r l : ℕ} (long : 2 ≤ r)
    (path : Follows (List.replicate r .K ++ [.J,.K]) x) (meet : T^[l+2] z = T^[r+2] x) :
    (Follows (List.replicate r .K) x ∧ T^[l] z = T^[r] x) ∨
    (Follows (List.replicate (r+1) .K) (2*x+1) ∧ T^[l] z = T^[r+1] (2*x+1)) := by
  obtain ⟨run, steps⟩ := (follows_append _ _ _).mp path
  simp only [List.length_replicate] at steps
  let E := T^[r] x
  have even : E%2 = 0 := steps.1
  have nextOdd : (T E)%2 = 1 := steps.2.1
  have eMod : E%3 = 2 := by
    obtain ⟨i, eqn⟩ : ∃ i, r = i+1 := ⟨r-1, by omega⟩
    have odd := (follows_replicate_K r x).mp run i (by omega)
    have last := two_mul_T_odd odd
    dsimp only [E]; rw [eqn, Function.iterate_succ_apply']; omega
  let V := T^[l] z
  have pair : T (T V) = T (T E) := by
    change T^[2] (T^[l] z) = T^[2] (T^[r] x)
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply, Nat.add_comm 2 l,
      Nat.add_comm 2 r,meet]
  rcases two_step_preimages even nextOdd eMod pair with h | h
  · exact Or.inl ⟨run,h⟩
  · obtain ⟨double, ending⟩ := doubled_run run
    exact Or.inr ⟨double,h.trans ending.symm⟩

/-- Two initial odd steps make the checkpoint larger than both a smaller
start and its first iterate. The odd steps between the opening and the final
halving can only increase the value. -/
private theorem checkpoint_at_least_two {x z r j : ℕ} (long : 2 ≤ r) (smaller : z < x)
    (path : Follows (List.replicate r .K ++ [.J,.K]) x) (meet : T^[j] z = T^[r+2] x) :
    2 ≤ j := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le long
  obtain ⟨run, reset⟩ := (follows_append _ _ _).mp path
  rw [List.replicate_add] at run
  obtain ⟨opening, tail⟩ := (follows_append _ _ _).mp run
  simp only [List.length_replicate] at tail reset
  let E := T^[2+t] x
  have first := two_mul_T_odd opening.1
  have second := two_mul_T_odd opening.2.1
  have height : T (T x) ≤ E := by
    change T^[2] x ≤ T^[2+t] x
    rw [Nat.add_comm 2 t, Function.iterate_add_apply]
    exact odd_run_ge_start tail
  have halve := two_mul_T_even (x := E) reset.1
  have last := two_mul_T_odd (x := T E) reset.2.1
  have meeting : T^[j] z = T (T E) := by
    rwa [Nat.add_comm (2+t), Function.iterate_add_apply] at meet
  by_contra! early
  have smallerStep := immediate_linear_bound z
  have checkpointLarge : 3 * x + 1 < 2 * T (T E) := by
    linarith only [first, second, height, halve, last]
  interval_cases j
  · change z = T (T E) at meeting
    omega
  · change T z = T (T E) at meeting
    omega

/-- At the one-halving checkpoint a smaller root must also pay for every
factor of three in the original start, in addition to its initial odd run. -/
theorem checkpoint_ternary_delay {x z r j : ℕ} (long : 2 ≤ r) (pos : 0 < z) (small : z < x)
    (path : Follows (List.replicate r .K ++ [.J,.K]) x) (meet : T^[j] z = T^[r+2] x) :
    r+padicValNat 3 x+3 ≤ j := by
  have time := checkpoint_at_least_two long small path meet
  have xPositive := pos.trans small
  obtain ⟨l, eqn⟩ : ∃ l, j = l+2 := ⟨j-2, by omega⟩
  rcases checkpoint_two_step_sources long path (eqn ▸ meet) with ⟨run, h⟩ | ⟨double, h⟩
  · have need := odd_run_inverse_delay xPositive small run h
    omega
  · have need := scaled_run_inverse_delay xPositive small
      (k := 2) (by decide) (by omega) double h
    omega

end Collatz.CheckpointRate

namespace Collatz.CheckpointDepthBarrier

open CheckpointRate

/-- Cut the incoming path just after an odd step and remove the ternary multiple.
The cut state is 2 modulo 3, and the translated suffix ends at the remainder D. -/
theorem interval_inverse_suffix_after_odd {x z A D m q : ℕ} {u : List Branch}
    (small : z < x) (positive : 0 < m) (path : Follows u z)
    (meet : T^[u.length] z = A*x+D) (width : D < A) (eqn : A*x = 3^m*q) :
    ∃ p w : List Branch, ∃ y : ℕ, u = p++w ∧ p ≠ [] ∧ (T^[p.length] z)%3 = 2 ∧ oddCount w = m ∧
      0 < y ∧ T^[p.length] z = 2^w.length*q+y ∧ Follows w y ∧ T^[w.length] y = D := by
  let U := A*x+D
  have lo : A*x ≤ U := Nat.le_add_right _ _
  have hi : U < A*(x+1) := by dsimp [U]; rw [Nat.mul_add, Nat.mul_one]; omega
  have count : m < oddCount u := interval_requires_more_odds small path meet lo hi ⟨q,eqn⟩
  obtain ⟨a,w,rfl,odd⟩ := split_at_excess_odd count
  let p := a ++ [Branch.K]
  have lastOdd : Follows p z := ((follows_append p w z).mp path).1
  have cutOdd := two_mul_T_odd ((follows_append a [Branch.K] z).mp lastOdd).2.1
  have residue : (T^[p.length] z)%3 = 2 := by
    simp only [p, List.length_append, List.length_cons, List.length_nil,
      Function.iterate_succ_apply']
    omega
  let P := T^[p.length] z
  have follows : Follows w P := ((follows_append p w z).1 path).2
  have ends : T^[w.length] P = U := by
    rw [List.length_append,Nat.add_comm,Function.iterate_add_apply] at meet
    exact meet
  have startBound : 2^w.length * q ≤ P := by
    by_contra! below
    have tooLow := below_multiple follows below
    rw [ends, odd, ← eqn] at tooLow
    exact tooLow.not_ge lo
  obtain ⟨y, splitP⟩ := Nat.exists_eq_add_of_le startBound
  have translatedEnd : T^[w.length] P = 3^oddCount w * q + D := by
    simpa only [U, eqn, odd] using ends
  obtain ⟨actual, last⟩ := (residue_lift_iff w q y D).mp
    ⟨splitP ▸ follows, splitP ▸ translatedEnd⟩
  have yPositive := positive_of_follows_odd actual (odd ▸ positive)
  exact ⟨p, w, y, rfl, by simp [p], residue, odd, yPositive, splitP, actual, last⟩

/-- Remove the ternary multiple at the endpoint. The same suffix then gives
an actual positive orbit to the interval remainder D. -/
theorem interval_inverse_suffix {x z A D m q : ℕ} {u : List Branch}
    (small : z < x) (positive : 0 < m) (path : Follows u z)
    (meet : T^[u.length] z = A*x+D) (width : D < A) (eqn : A*x = 3^m*q) :
    ∃ p w : List Branch, ∃ y : ℕ, u = p++w ∧ p ≠ [] ∧ oddCount w = m ∧
      0 < y ∧ T^[p.length] z = 2^w.length*q+y ∧ Follows w y ∧ T^[w.length] y = D := by
  obtain ⟨p, w, y, split, proper, _, odds, tail⟩ :=
    interval_inverse_suffix_after_odd small positive path meet width eqn
  exact ⟨p, w, y, split, proper, odds, tail⟩

/-- A positive ternary power dividing the left endpoint of [A*x,A*(x+1))
forces a lower bound on the length of every word entering it from below x. -/
theorem interval_power_bound {x z A U m : ℕ} {u : List Branch} (small : z < x) (positive : 0 < m)
    (path : Follows u z) (meet : T^[u.length] z = U)
    (lo : A*x ≤ U) (hi : U < A*(x+1)) (divides : 3^m ∣ A*x) :
    2*3^m < 2^u.length*A := by
  let D := U-A*x
  have delta : U = A*x+D := by dsimp [D]; omega
  have width : D < A := by dsimp [D]; rw [Nat.mul_add, Nat.mul_one] at hi; omega
  obtain ⟨q,eqn⟩ := divides
  obtain ⟨p,w,y,rfl,proper,odd,yp,_,actual,last⟩ :=
    interval_inverse_suffix small positive path (meet.trans delta) width eqn
  have aff := affine_certificate w y actual
  rw [last,odd] at aff
  have digit : 3^m ≤ 2^w.length*D := by
    nlinarith only [aff, Nat.mul_le_mul_left (3^m) (show 1 ≤ y from yp), Nat.zero_le (offset w)]
  have cost := digit.trans_lt (Nat.mul_lt_mul_of_pos_left width (by positivity))
  have len : w.length+1 ≤ (p++w).length := by
    cases p with
    | nil => contradiction
    | cons b tail => simp
  calc
    2*3^m < 2*(2^w.length*A) := Nat.mul_lt_mul_of_pos_left cost (by decide)
    _ = 2^(w.length+1)*A := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_right A (Nat.pow_le_pow_right (by decide) len)

/-- An inverse merger with a t-step odd run from X+1=k(x+1) costs more
than one extra binary digit beyond the ternary factor, after allowing k. -/
theorem scaled_run_power_delay {x z X k l t v : ℕ} (small : z < x)
    (positive : 0 < v) (divides : 3^v ∣ x) (kp : 0 < k) (base : X+1 = k*(x+1))
    (run : Follows (List.replicate t .K) X) (meet : T^[l+t] z = T^[t] X) :
    2*3^v < 2^l*k := by
  let U := T^[l] z
  let h := t-oddCount (itinerary t U)
  have link : T^[t] U = T^[t] X := by rw [←meet,Nat.add_comm l t,Function.iterate_add_apply]
  obtain ⟨lo,hi⟩ := scaled_run_suffix_interval kp base run link
  change k*3^h*x ≤ U at lo
  change U < k*3^h*(x+1) at hi
  have multiple : 3^(h+v) ∣ k*3^h*x := by
    obtain ⟨q,hq⟩ := divides
    exact ⟨k*q,by rw [hq,pow_add]; ring⟩
  have cost := interval_power_bound small (by omega : 0 < h+v) (follows_itinerary l z)
    (by rw [itinerary_length] : T^[(itinerary l z).length] z = U) lo hi multiple
  rw [itinerary_length,pow_add] at cost
  apply Nat.lt_of_mul_lt_mul_left (a := 3^h)
  calc
    3^h*(2*3^v) = 2*(3^h*3^v) := by ring
    _ < 2^l*(k*3^h) := cost
    _ = 3^h*(2^l*k) := by ring

/-- If v₃(x)>0, a smaller root at the one-halving checkpoint needs
strictly more than log₂(3^v) steps beyond r+3. -/
theorem checkpoint_power_delay {x z r j : ℕ} (long : 2 ≤ r) (pos : 0 < z) (small : z < x)
    (positive : 0 < padicValNat 3 x) (path : Follows (List.replicate r .K ++ [.J,.K]) x)
    (meet : T^[j] z = T^[r+2] x) : 3^(padicValNat 3 x) < 2^(j-(r+3)) := by
  have time := checkpoint_ternary_delay long pos small path meet
  let d := j-(r+3)
  have eqn : j = ((r+d)+1)+2 := by dsimp [d]; omega
  have divide : 3^(padicValNat 3 x) ∣ x := Valuation.pow_dvd
  change 3^(padicValNat 3 x) < 2^d
  rcases checkpoint_two_step_sources long path (eqn ▸ meet) with ⟨run,endAt⟩ | ⟨run,endAt⟩
  · rw [show r+d+1 = (d+1)+r by omega] at endAt
    have cost := scaled_run_power_delay small positive divide (k := 1) (by decide)
      (by simp) run endAt
    rw [Nat.mul_one,pow_succ] at cost
    omega
  · rw [show r+d+1 = d+(r+1) by omega] at endAt
    have cost := scaled_run_power_delay small positive divide (k := 2) (by decide)
      (by omega) run endAt
    omega

/-- The universal depth obstruction, expressed in shortcut steps using the integer logarithm. -/
theorem checkpoint_log_delay {x z r j : ℕ} (long : 2 ≤ r) (pos : 0 < z) (small : z < x)
    (positive : 0 < padicValNat 3 x) (path : Follows (List.replicate r .K ++ [.J,.K]) x)
    (meet : T^[j] z = T^[r+2] x) :
    r+Nat.log 2 (3^(padicValNat 3 x))+4 ≤ j := by
  have cost := checkpoint_power_delay long pos small positive path meet
  have lg := Nat.log_lt_of_lt_pow (by positivity : (3:ℕ)^(padicValNat 3 x) ≠ 0) cost
  omega

private theorem powers_of_two_fit {v b : ℕ} (h : 2*b ≤ v) : 2^(v+b) ≤ 3^v := by
  obtain ⟨d, rfl⟩ : ∃ d, v = 2*b+d := ⟨v-2*b, by omega⟩
  calc
    2^(2*b+d+b) = 8^b*2^d := by
      rw [show 2*b+d+b = 3*b+d by omega, pow_add, pow_mul]; rfl
    _ ≤ 9^b*3^d := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = 3^(2*b+d) := by rw [pow_add,pow_mul]; rfl

/-- A fixed additive allowance bounds the ternary valuation uniformly in r
and in the choice of the two trajectories. -/
theorem fixed_slack_bounds_valuation {x z r j B : ℕ} (long : 2 ≤ r) (pos : 0 < z)
    (small : z < x) (positive : 0 < padicValNat 3 x)
    (path : Follows (List.replicate r .K ++ [.J,.K]) x) (meet : T^[j] z = T^[r+2] x)
    (deadline : j ≤ r+padicValNat 3 x+B) : padicValNat 3 x < 2*(B-3) := by
  have cost := checkpoint_power_delay long pos small positive path meet
  by_contra! large
  have limit := powers_of_two_fit large
  have time : j-(r+3) ≤ padicValNat 3 x+(B-3) := by omega
  exact (cost.trans_le (Nat.pow_le_pow_right (by decide) time)).not_ge limit

end Collatz.CheckpointDepthBarrier
