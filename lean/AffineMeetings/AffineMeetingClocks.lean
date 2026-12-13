module

public import AffineMeetings.InverseGenerators
public import ResiduePressure.ParityWords
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Same-time meetings on affine families

One clock tick is one shortcut. On a residue class of the parameter modulo
`2^n`, each trajectory at time `n` is an affine function. Two such functions
agree throughout the class, at a single parameter, or nowhere. Counting the
odd steps in each trajectory separately gives a lower bound on the number
of classes without a common meeting, with no independence assumption.
-/

namespace Collatz.AffineMeetings.AffineMeetingClocks

open Finset

def odds (n x : ℕ) : ℕ := oddCount (itinerary n x)

theorem odds_add (i j x : ℕ) : odds (i+j) x = odds i x + odds j (T^[i] x) := by
  induction i generalizing x with
  | zero => simp [odds, itinerary, oddCount]
  | succ i ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    unfold odds at ih ⊢
    simp only [itinerary]
    split <;> simp only [oddCount, ih]; omega

theorem odds_succ (n x : ℕ) : odds (n+1) x = odds n x + T^[n] x % 2 := by
  rw [odds_add]
  congr 1
  change oddCount ((if T^[n] x % 2 = 0 then .J else .K) :: []) = _
  split <;> simp only [oddCount] <;> omega

private theorem lift (n x q : ℕ) :
    T^[n] (2^n*q+x) = 3^odds n x*q+T^[n] x ∧ odds n (2^n*q+x) = odds n x := by
  obtain ⟨word, endpoint⟩ := residue_lift _ x q (follows_itinerary n x)
  rw [itinerary_length] at word endpoint
  have same := ParityShift.word_of_follows _ _ word
  rw [itinerary_length] at same
  exact ⟨endpoint, congrArg oddCount same⟩

/-- The rows after lifting the parameter by one binary period. -/
theorem affine_row (n a b r q : ℕ) :
    T^[n] (a*(r+2^n*q)+b) = (3^odds n (a*r+b)*a)*q + T^[n] (a*r+b) ∧
    odds n (a*(r+2^n*q)+b) = odds n (a*r+b) := by
  rw [show a*(r+2^n*q)+b = 2^n*(a*q)+(a*r+b) by ring, Nat.mul_assoc]
  exact lift n (a*r+b) (a*q)

/-- Agreement of both affine functions at the indicated clock on the whole
residue class. Counts of odd steps compensate for the original slopes. -/
def ClassMeeting (n a b c d r : ℕ) : Prop :=
  T^[n] (a*r+b) = T^[n] (c*r+d) ∧ 3^odds n (a*r+b)*a = 3^odds n (c*r+d)*c

instance (n a b c d r : ℕ) : Decidable (ClassMeeting n a b c d r) := by
  unfold ClassMeeting
  infer_instance

theorem classMeeting_iff (n a b c d r : ℕ) :
    ClassMeeting n a b c d r ↔
      ∀ q : ℕ, T^[n] (a*(r+2^n*q)+b) = T^[n] (c*(r+2^n*q)+d) := by
  constructor
  · rintro ⟨hit, slope⟩ q
    rw [(affine_row n a b r q).1, (affine_row n c d r q).1, hit, slope]
  · intro all
    have hit := all 0
    simp only [Nat.mul_zero, Nat.add_zero] at hit
    have next := all 1
    rw [(affine_row n a b r 1).1, (affine_row n c d r 1).1, hit] at next
    exact ⟨hit, by simpa using next⟩

theorem classMeeting_mod (n a b c d t : ℕ) :
    ClassMeeting n a b c d (t%2^n) ↔ ClassMeeting n a b c d t := by
  let u := t%2^n
  have split : u+2^n*(t/2^n) = t := Nat.mod_add_div ..
  have left := affine_row n a b u (t/2^n)
  have right := affine_row n c d u (t/2^n)
  rw [split] at left right
  change ClassMeeting n a b c d u ↔ _
  unfold ClassMeeting
  rw [left.2,right.2,left.1,right.1]
  constructor <;> rintro ⟨hit,slope⟩
  · exact ⟨by rw [hit,slope],slope⟩
  · exact ⟨by rwa [slope,Nat.add_right_inj] at hit,slope⟩

theorem ClassMeeting.later {i a b c d t : ℕ} (hit : ClassMeeting i a b c d t) (k : ℕ) :
    ClassMeeting (i+k) a b c d t := by
  apply (classMeeting_iff ..).2
  intro q
  rw [Nat.add_comm i k, Function.iterate_add_apply, Function.iterate_add_apply,
    Nat.add_comm k i, pow_add, Nat.mul_assoc]
  rw [(classMeeting_iff ..).1 hit (2^k*q)]

private theorem numerator (n a b t : ℕ) :
    ∃ p < 3^n*(b+1), 2^n*T^[n] (a*t+b) = (3^odds n (a*t+b)*a)*t+p := by
  let w := itinerary n (a*t+b)
  have data := PhaseBounds.word_data_bound w
  have aff := affine_certificate w _ (follows_itinerary n (a*t+b))
  have len : w.length = n := itinerary_length ..
  rw [len] at aff data
  refine ⟨3^oddCount w*b+offset w, ?_, by rw [aff]; unfold odds; dsimp [w]; ring⟩
  have small : offset w < 3^n := by
    have := data.2
    have : 0 < 2^n := by positivity
    omega
  rw [Nat.mul_add_one]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ data.1) small

private theorem clock_eq_of_ordered {i l a b c d t : ℕ} (cOdd : c%2=1)
    (large : 3^(i+l)*(max b d+1) ≤ t)
    (hit : T^[i] (a*t+b) = T^[i+l] (c*t+d)) :
    l = 0 ∧ ClassMeeting i a b c d t := by
  obtain ⟨p,hp,left⟩ := numerator i a b t
  obtain ⟨q,hq,right⟩ := numerator (i+l) c d t
  let A := 3^odds i (a*t+b)*a
  let C := 3^odds (i+l) (c*t+d)*c
  have rows : (2^l*A)*t+2^l*p = C*t+q := calc
    _ = 2^l*(A*t+p) := by ring
    _ = 2^(i+l)*T^[i+l] (c*t+d) := by rw [← left, hit, pow_add]; ring
    _ = _ := right
  have psmall : 2^l*p < t := calc
    _ < 2^l*(3^i*(b+1)) := Nat.mul_lt_mul_of_pos_left hp (by positivity)
    _ ≤ 3^l*(3^i*(max b d+1)) := by gcongr <;> omega
    _ = 3^(i+l)*(max b d+1) := by rw [pow_add]; ring
    _ ≤ t := large
  have qsmall := hq.trans_le ((Nat.mul_le_mul_left (3^(i+l))
    (Nat.succ_le_succ (le_max_right b d))).trans large)
  have tp : 0 < t := by omega
  have coeff := congrArg (· / t) rows
  change ((2^l*A)*t+2^l*p)/t = (C*t+q)/t at coeff
  rw [Nat.mul_comm _ t, Nat.mul_comm C t] at coeff
  simp only [Nat.mul_add_div tp, Nat.div_eq_of_lt psmall, Nat.div_eq_of_lt qsmall,
    Nat.add_zero] at coeff
  have cParity : C%2=1 := by simp [C, Nat.mul_mod, Nat.pow_mod, cOdd]
  cases l with
  | zero => exact ⟨rfl,hit,by simpa [A,C] using coeff⟩
  | succ l =>
    rw [← coeff, pow_succ', Nat.mul_assoc] at cParity
    omega

/-- Meeting with a strictly positive lag forces the parameter below an
explicit cutoff when the later trajectory has odd slope. -/
theorem clock_lag_bound {i l a b c d t : ℕ} (cOdd : c%2=1) (pos : 0 < l)
    (hit : T^[i] (a*t+b) = T^[i+l] (c*t+d)) : t < 3^(i+l)*(max b d+1) := by
  by_contra! large
  have := (clock_eq_of_ordered cOdd large hit).1
  omega

/-- Beyond the explicit cutoff, allowing two different clocks buys nothing.
Any meeting by the deadline persists at that deadline on the entire binary
residue class. Both input coefficients must be odd. -/
theorem meeting_by_iff_class {n a b c d t : ℕ} (aOdd : a%2=1) (cOdd : c%2=1)
    (large : 3^n*(max b d+1) ≤ t) :
    (∃ i ≤ n, ∃ j ≤ n, T^[i] (a*t+b) = T^[j] (c*t+d)) ↔
      ClassMeeting n a b c d (t%2^n) := by
  rw [classMeeting_mod]
  constructor
  · rintro ⟨i,hi,j,hj,hit⟩
    wlog le : i ≤ j generalizing a b c d i j
    · have swapped := this cOdd aOdd (by rwa [max_comm]) j hj i hi hit.symm (by omega)
      exact ⟨swapped.1.symm,swapped.2.symm⟩
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le le
    have bound := (Nat.mul_le_mul_right (max b d+1)
      (Nat.pow_le_pow_right (by decide : 0 < 3) hj)).trans large
    obtain ⟨rfl,meet⟩ := clock_eq_of_ordered cOdd bound hit
    simpa [Nat.add_sub_of_le hi] using meet.later (n-i)
  · exact fun h => ⟨n,le_rfl,n,le_rfl,h.1⟩

def missedClasses (n a b c d : ℕ) : ℕ :=
  ((range (2^n)).filter fun r => ¬ClassMeeting n a b c d r).card

private theorem sum_pair (n a b : ℕ) (odd : a%2=1) (f : ℕ → ℕ) :
    (∑ t ∈ range (2^(n+1)), f (odds (n+1) (a*t+b))) =
      (∑ t ∈ range (2^n), f (odds n (a*t+b))) +
      ∑ t ∈ range (2^n), f (odds n (a*t+b)+1) := by
  rw [pow_succ, Nat.mul_two, sum_range_add, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  have row := affine_row n a b t 1
  simp only [Nat.mul_one] at row
  rw [Nat.add_comm (2^n) t, odds_succ, odds_succ, row.2, row.1]
  have unit : (3^odds n (a*t+b)*a)%2 = 1 := by simp [Nat.mul_mod, Nat.pow_mod, odd]
  have parity := Nat.add_mod (3^odds n (a*t+b)*a) (T^[n] (a*t+b)) 2
  rw [unit] at parity
  rw [parity]
  rcases Nat.mod_two_eq_zero_or_one (T^[n] (a*t+b)) with h | h
  · simp [h]
  · simp only [h, Nat.reduceAdd, Nat.reduceMod, Nat.add_zero]
    exact Nat.add_comm ..

/-- For every odd coefficient and every intercept the marginal law of the
odd count in one full period is exactly binomial. -/
theorem weight_count (n a b k : ℕ) (odd : a%2=1) :
    ((range (2^n)).filter (fun t => odds n (a*t+b) = k)).card = n.choose k := by
  simp only [card_filter]
  induction n generalizing k with
  | zero =>
    cases k <;> simp [odds, itinerary, oddCount]
  | succ n ih =>
    rw [sum_pair n a b odd (fun x => if x = k then 1 else 0)]
    cases k with
    | zero => simp [ih]
    | succ k =>
      simp only [Nat.succ_eq_add_one, Nat.add_one_inj, ih, Nat.choose_succ_succ]
      exact Nat.add_comm ..

private theorem weight_cdf (n a b k : ℕ) (odd : a%2=1) :
    ((range (2^n)).filter (fun t => odds n (a*t+b) < k)).card =
      ∑ j ∈ range k, n.choose j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← ih, ← weight_count n a b k odd]
    symm
    rw [← card_union_of_disjoint (by
      rw [disjoint_left]
      intro t ht hu
      exact (mem_filter.mp ht).2.ne (mem_filter.mp hu).2)]
    congr 1
    ext t
    simp only [mem_union, mem_filter, mem_range]
    grind

/-- A shift of `s` ternary powers in the slopes costs at least the binomial
mass of *any* `s` consecutive levels. All intercepts and clocks are free. -/
theorem binomial_clock_obstruction (n a b d s k : ℕ) (odd : a%2=1) :
    (∑ j ∈ range s, n.choose (k+j)) ≤ missedClasses n a b (3^s*a) d := by
  let c := 3^s*a
  let low (p q h : ℕ) := (range (2^n)).filter (fun t => odds n (p*t+q) < h)
  let bad := (range (2^n)).filter (fun t => ¬ClassMeeting n a b c d t)
  have cover : low a b (k+s) ⊆ low c d k ∪ bad := by
    intro t member
    have ⟨tr, left⟩ := mem_filter.mp member
    by_cases meet : ClassMeeting n a b c d t
    · have eqn := meet.2
      change 3^odds n (a*t+b)*a = 3^odds n (c*t+d)*(3^s*a) at eqn
      rw [← Nat.mul_assoc, ← pow_add] at eqn
      have powers := Nat.eq_of_mul_eq_mul_right (by omega : 0 < a) eqn
      have counts := Nat.pow_right_injective (by decide : 2 ≤ 3) powers
      exact mem_union_left _ (mem_filter.mpr ⟨tr, by omega⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨tr,meet⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have cOdd : c%2=1 := by simp [c, Nat.mul_mod, Nat.pow_mod, odd]
  change ((range _).filter _).card ≤ ((range _).filter _).card + bad.card at bound
  rw [weight_cdf n a b (k+s) odd, weight_cdf n c d k cOdd, sum_range_add] at bound
  exact Nat.le_of_add_le_add_left bound

noncomputable def countWindow (P : ℕ → Prop) (u m : ℕ) : ℕ := by
  classical exact ((range m).filter fun i => P (u+i)).card

theorem countWindow_le_length (P : ℕ → Prop) (u m : ℕ) : countWindow P u m ≤ m := by
  classical exact (card_filter_le ..).trans_eq (card_range m)

theorem countWindow_pos {P : ℕ → Prop} {u m : ℕ} :
    0 < countWindow P u m ↔ ∃ i < m, P (u+i) := by
  classical simp [countWindow,card_pos,Finset.Nonempty]

theorem countWindow_add (P : ℕ → Prop) (u m l : ℕ) :
    countWindow P u (m+l) = countWindow P u m + countWindow P (u+m) l := by
  classical simp only [countWindow, card_filter, sum_range_add, Nat.add_assoc]

theorem countWindow_mono {P Q : ℕ → Prop} {u m l : ℕ}
    (sub : ∀ i < m, P (u+i) → Q (u+i)) (longer : m ≤ l) :
    countWindow P u m ≤ countWindow Q u l := by
  classical
  apply card_le_card
  intro i hi
  obtain ⟨bound,holds⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨range_mono longer bound, sub i (mem_range.mp bound) holds⟩

theorem countWindow_le_of_injOn {P Q : ℕ → Prop} {u v p q : ℕ} (f : ℕ → ℕ)
    (map : ∀ i < p, P (u+i) → f i < q ∧ Q (v+f i))
    (inj : ∀ i < p, P (u+i) → ∀ j < p, P (u+j) → f i=f j → i=j) :
    countWindow P u p ≤ countWindow Q v q := by
  classical
  apply card_le_card_of_injOn f
  · intro i hi
    obtain ⟨within,holds⟩ := mem_filter.mp hi
    obtain ⟨bound,hit⟩ := map i (mem_range.mp within) holds
    exact mem_filter.mpr ⟨mem_range.mpr bound,hit⟩
  · intro i hi j hj same
    obtain ⟨wi,pi⟩ := mem_filter.mp hi
    obtain ⟨wj,pj⟩ := mem_filter.mp hj
    exact inj i (mem_range.mp wi) pi j (mem_range.mp wj) pj same

private theorem countWindow_period {P : ℕ → Prop} {p : ℕ} (period : ∀ t, P (t+p) ↔ P t)
    (u : ℕ) : countWindow P u p = countWindow P 0 p := by
  classical
  induction u with
  | zero => rfl
  | succ u ih =>
    have one : countWindow P (u+p) 1 = countWindow P u 1 := by
      simp only [countWindow, card_filter, sum_range_one, Nat.add_zero, period u]
    have left := countWindow_add P u p 1
    have right := countWindow_add P u 1 p
    rw [Nat.add_comm 1 p] at right
    omega

theorem missedClasses_in_window (n a b c d u : ℕ) :
    countWindow (fun t => ¬ClassMeeting n a b c d t) u (2^n) = missedClasses n a b c d := by
  have period (t : ℕ) : ClassMeeting n a b c d (t+2^n) ↔ ClassMeeting n a b c d t := by
    rw [← classMeeting_mod n a b c d (t+2^n), Nat.add_mod_right, classMeeting_mod]
  rw [countWindow_period (fun t => not_congr (period t))]
  simp [countWindow, missedClasses]

/-- A bound on every window of one fixed length controls all longer windows. -/
theorem window_bound_of_blocks {P : ℕ → Prop} {D p B : ℕ} (pp : 0 < p)
    (small : 2*D*B < p) (one : ∀ u, countWindow P u p ≤ B) :
    ∀ u m : ℕ, p ≤ m → D*countWindow P u m < m := by
  have blocks (k u : ℕ) : countWindow P u (p*k) ≤ k*B := by
    induction k with
    | zero => simp [countWindow]
    | succ k ih =>
      rw [Nat.mul_succ, countWindow_add, Nat.succ_mul]
      exact Nat.add_le_add ih (one _)
  intro u m long
  let k := m/p
  have kp : 0 < k := Nat.div_pos long pp
  have left : p*k ≤ m := Nat.mul_div_le m p
  have right : m ≤ p*(k+1) := by
    have := Nat.mod_add_div m p
    have := Nat.mod_lt m pp
    dsimp [k]
    rw [Nat.mul_add_one]
    omega
  have total := (countWindow_mono (P := P) (u := u) (fun _ _ => id) right).trans (blocks (k+1) u)
  calc
    _ ≤ D*((k+1)*B) := Nat.mul_le_mul_left D total
    _ ≤ D*((2*k)*B) := by gcongr; omega
    _ = k*(2*D*B) := by ring
    _ < k*p := Nat.mul_lt_mul_of_pos_left small kp
    _ ≤ m := Nat.mul_comm p k ▸ left

def MissBy (n a b c d t : ℕ) : Prop :=
  ¬ ∃ i ≤ n, ∃ j ≤ n, T^[i] (a*t+b) = T^[j] (c*t+d)

/-- For each desired error, one finite deadline works on that fraction of
every sufficiently long interval of parameters. -/
def UniformMeet (a b c d : ℕ) : Prop :=
  ∀ D : ℕ, ∃ n W : ℕ, 0 < W ∧ ∀ u m : ℕ, W ≤ m → D*countWindow (MissBy n a b c d) u m < m

private theorem transfer_deadlines {a b c d A B C E L : ℕ}
    (liftMiss : ∀ n t, MissBy (n+L) A B C E t → MissBy n a b c d t)
    (h : UniformMeet a b c d) : UniformMeet A B C E := by
  intro D
  obtain ⟨n,W,wp,works⟩ := h D
  exact ⟨n+L,W,wp,fun u m long => (Nat.mul_le_mul_left D
    (countWindow_mono (fun i _ => liftMiss n (u+i)) le_rfl)).trans_lt (works u m long)⟩

/-- Removing the binary part of each slope costs a fixed number of ticks.
The intercept fixes the entire parity prefix on each side. -/
theorem uniformMeet_strip (a b c d i j : ℕ) :
    UniformMeet (2^i*a) b (2^j*c) d ↔
      UniformMeet (3^odds i b*a) (T^[i] b) (3^odds j d*c) (T^[j] d) := by
  let L := max i j
  have step (a b k t : ℕ) : T^[k] ((2^k*a)*t+b) = (3^odds k b*a)*t+T^[k] b := by
    rw [Nat.mul_assoc,(lift k b (a*t)).1,Nat.mul_assoc]
  constructor
  · apply transfer_deadlines (L:=L)
    intro n t miss ⟨p,hp,q,hq,hit⟩
    apply miss
    have pi : i ≤ p+L := (le_max_left i j).trans (Nat.le_add_left ..)
    have qj : j ≤ q+L := (le_max_right i j).trans (Nat.le_add_left ..)
    refine ⟨p+L-i,by omega,q+L-j,by omega,?_⟩
    rw [← step a b i t,← step c d j t,← Function.iterate_add_apply,
      ← Function.iterate_add_apply,Nat.sub_add_cancel pi,Nat.sub_add_cancel qj,
      Nat.add_comm p L,Nat.add_comm q L,Function.iterate_add_apply T L p,
      Function.iterate_add_apply T L q,hit]
  · apply transfer_deadlines (L:=L)
    intro n t miss ⟨p,hp,q,hq,hit⟩
    apply miss
    refine ⟨p+i,Nat.add_le_add hp (le_max_left ..), q+j,Nat.add_le_add hq (le_max_right ..),?_⟩
    rw [Function.iterate_add_apply,Function.iterate_add_apply,step,step]
    exact hit

/-- Above the cutoff every complete binary period has the same count of
actual parameters missing *all* pairs of clocks up to the deadline. -/
theorem two_clock_block {n a b c d u : ℕ} (aOdd : a%2=1) (cOdd : c%2=1)
    (large : 3^n*(max b d+1) ≤ u) :
    countWindow (MissBy n a b c d) u (2^n) = missedClasses n a b c d := by
  have iff (i : ℕ) : MissBy n a b c d (u+i) ↔ ¬ClassMeeting n a b c d (u+i) :=
    not_congr ((meeting_by_iff_class aOdd cOdd (large.trans (Nat.le_add_right u i))).trans
      (classMeeting_mod ..))
  rw [← missedClasses_in_window n a b c d u]
  exact le_antisymm (countWindow_mono (fun i _ => (iff i).1) le_rfl)
    (countWindow_mono (fun i _ => (iff i).2) le_rfl)

#print axioms meeting_by_iff_class
#print axioms binomial_clock_obstruction
#print axioms two_clock_block

end Collatz.AffineMeetings.AffineMeetingClocks
