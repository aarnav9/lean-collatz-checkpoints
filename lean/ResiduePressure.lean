module

public import MergerProofs.Orbit
public import ResiduePressure.SmallerRoot

@[expose] public section

/-!
# Descent or a visit to 20 or 26 modulo 27

A stretch avoiding both remainders has at most three more odd inputs than even
inputs. An input means the state before a step, so the endpoint of a stretch
is excluded. The four-step alternative from `Deadline` gives repeated descent on
an orbit that avoids both remainders forever.
-/

namespace Collatz.ResiduePressure

/-- Count a condition on the starting states of the first n shortcut steps. -/
def visits (p : ℕ → Prop) [DecidablePred p] : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => (if p x then 1 else 0) + visits p n (T x)

theorem visits_le (p : ℕ → Prop) [DecidablePred p] (n x : ℕ) : visits p n x ≤ n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have tail := ih (T x)
    simp only [visits]
    split <;> omega

abbrev visits20 := visits (fun x => x % 27 = 20)
abbrev deepVisits (k : ℕ) := visits (fun x => 6^k ∣ x+1)

/-- Maximum number of inputs lost at the ends of an odd run at residue 26. -/
def depthLoss (a b : ℕ) := (a-1) + (b-3)

abbrev endLoss (k : ℕ) := depthLoss k k

/-- Finite potential controlling the excess of odd steps between checkpoints. -/
def residuePotential : ℕ → ℕ
  | 2 | 4 | 5 | 11 | 14 | 22 | 23 => 1
  | 8 | 13 | 17 => 2
  | 20 | 26 => 3
  | _ => 0

private theorem potentialBound : ∀ r : Fin 27, residuePotential r ≤ 3 := by decide

/-- Each odd edge has weight +1 and each even edge −1. Charge one unit
on an odd self-loop at 26 and two units on departure from 20. -/
private theorem edgeTable : ∀ (r u : Fin 27) (odd : Bool),
    (2*u.val)%27 = (if odd then 3*r.val+1 else r.val)%27 →
    2*(if odd then 1 else 0) + residuePotential r ≤
      1 + (if odd ∧ r.val = 26 then 1 else 0) +
      2*(if r.val = 20 then 1 else 0) + residuePotential u := by decide

private theorem residueStep (x : ℕ) :
    2*(if x%2 = 0 then 0 else 1) + residuePotential (x%27) ≤
      1 + (if x%2 = 1 ∧ x%27 = 26 then 1 else 0) +
      2*(if x%27 = 20 then 1 else 0) + residuePotential (T x%27) := by
  let r : Fin 27 := ⟨x%27, by omega⟩
  let u : Fin 27 := ⟨T x%27, by omega⟩
  by_cases he : x%2 = 0
  · have step := two_mul_T_even he
    have tab := edgeTable r u false (by dsimp [r,u]; omega)
    simpa [r,u,he] using tab
  · have ho : x%2 = 1 := by omega
    have step := two_mul_T_odd ho
    have tab := edgeTable r u true (by dsimp [r,u]; omega)
    simpa [r,u,ho] using tab

private theorem oddCount_succ (n x : ℕ) : oddCount (itinerary (n+1) x) =
    (if x%2 = 0 then 0 else 1) + oddCount (itinerary n (T x)) := by
  by_cases h : x%2 = 0 <;> simp [itinerary, oddCount, h, Nat.add_comm]

/-- At 26, count how much each valuation can still contribute. 13 goes
straight to 20, where the allowance for a new run becomes available. -/
private def runPotential (a b x : ℕ) : ℕ :=
  if x%27 = 26 then min (a-1) (padicValNat 2 (x+1)) + (b - padicValNat 3 (x+1))
  else if x%27 = 13 ∨ x%27 = 20 then 0 else depthLoss a b

private theorem runPotentialBound (a b x : ℕ) : runPotential a b x ≤ depthLoss a b := by
  unfold runPotential depthLoss
  split_ifs with h
  · have := threeDepth h
    omega
  all_goals omega

private theorem runStep {a b : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (contains : ∀ y, a ≤ padicValNat 2 (y+1) → b ≤ padicValNat 3 (y+1) → p y) (x : ℕ) :
    (if x%2 = 1 ∧ x%27 = 26 then 1 else 0) + runPotential a b (T x) ≤
      (if p x then 1 else 0) +
      depthLoss a b*(if x%27 = 20 then 1 else 0) + runPotential a b x := by
  have upper := runPotentialBound a b (T x)
  by_cases loop : x%27 = 26
  · by_cases odd : x%2 = 1
    · have next : T x%27 = 26 := by have := two_mul_T_odd odd; omega
      have one : 1 ≤ padicValNat 2 (x+1) :=
        Valuation.one_le_of_dvd (by omega) (by omega)
      have shift := valuations_during_maximal_run x 1 one
      simp only [Function.iterate_one] at shift
      simp [odd, loop, next, runPotential]
      by_cases deep : p x
      · simp [deep]; omega
      · have missing : ¬(a ≤ padicValNat 2 (x+1) ∧ b ≤ padicValNat 3 (x+1)) :=
          fun h => deep (contains x h.1 h.2)
        simp [deep]; omega
    · have next : T x%27 = 13 := by have := two_mul_T_even (x := x) (by omega); omega
      simp [runPotential, odd, next]
  · by_cases terminal : x%27 = 13
    · have next : T x%27 = 20 := by
        by_cases par : x%2 = 0
        · have := two_mul_T_even par; omega
        · have := two_mul_T_odd (x := x) (by omega); omega
      simp [runPotential, terminal, next]
    · by_cases hit : x%27 = 20
      · simp [hit, runPotential, show (20:ℕ) ≠ 26 by decide] at *
        omega
      · simpa [runPotential, loop, terminal, hit] using
          upper.trans (Nat.le_add_left (depthLoss a b) (if p x then 1 else 0))

private theorem compensatedCount {a b : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (contains : ∀ y, a ≤ padicValNat 2 (y+1) → b ≤ padicValNat 3 (y+1) → p y) (n x : ℕ) :
    2*oddCount (itinerary n x) + residuePotential (x%27) + runPotential a b (T^[n] x) ≤
      n + visits p n x + (depthLoss a b+2)*visits20 n x +
        residuePotential ((T^[n] x)%27) + runPotential a b x := by
  induction n generalizing x with
  | zero => simp [itinerary, oddCount, visits20, visits]
  | succ n ih =>
    have tail := ih (T x)
    have red := residueStep x
    have trim := runStep p contains x
    simp only [visits20] at tail
    simp only [oddCount_succ, visits20, visits, Function.iterate_succ_apply]
    linarith only [red, trim, tail]

/-- Count visits to any set containing a prescribed pair of valuation depths. -/
theorem parity_pressure_of_contains {a b : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (contains : ∀ y, a ≤ padicValNat 2 (y+1) → b ≤ padicValNat 3 (y+1) → p y) (n x : ℕ) :
    2*oddCount (itinerary n x) ≤
      n + visits p n x + (depthLoss a b+2)*visits20 n x + depthLoss a b+3 := by
  have budget := compensatedCount p contains n x
  have atEnd := potentialBound ⟨T^[n] x%27, by omega⟩
  have atStart := runPotentialBound a b x
  change residuePotential ((T^[n] x)%27) ≤ 3 at atEnd
  omega

/-- Equal binary and ternary depths give the class −1 modulo 6^k. -/
theorem finite_parity_pressure (k n x : ℕ) :
    2*oddCount (itinerary n x) ≤
      n + deepVisits k n x + (endLoss k+2)*visits20 n x + endLoss k+3 :=
  parity_pressure_of_contains (fun y => 6^k ∣ y+1) (fun _ => deep_of_valuations) n x

/-- If the visited states are at least M, an odd step multiplies by at
most (3M+1)/(2M). This integer form also accounts for all even steps. -/
theorem segment_growth (M n x : ℕ) (floorBound : ∀ i < n, M ≤ T^[i] x) :
    let s := oddCount (itinerary n x)
    2^n*M^s*T^[n] x ≤ (3*M+1)^s*x := by
  dsimp only
  induction n generalizing x with
  | zero => simp [itinerary, oddCount]
  | succ n ih =>
    have tail := ih (T x) (fun i hi => by
      simpa only [Function.iterate_succ_apply] using floorBound (i+1) (by omega))
    have floorStart : M ≤ x := floorBound 0 (by omega)
    let s := oddCount (itinerary n (T x))
    change 2^n*M^s*T^[n] (T x) ≤ (3*M+1)^s*T x at tail
    rw [oddCount_succ, Function.iterate_succ_apply]
    by_cases even : x%2 = 0
    · simp only [even, ite_true, Nat.zero_add, pow_succ (2:ℕ)]
      have w := congrArg (fun a => (3*M+1)^s*a) (two_mul_T_even even)
      change 2^n*2*M^s*T^[n] (T x) ≤ (3*M+1)^s*x
      nlinarith only [Nat.mul_le_mul_left 2 tail, w]
    · have step := two_mul_T_odd (x := x) (by omega)
      have stepBound : 2*M*T x ≤ (3*M+1)*x := by nlinarith only [floorStart, congrArg (M*·) step]
      simp only [even, ite_false, Nat.one_add, pow_succ]
      change 2^n*2*(M^s*M)*T^[n] (T x) ≤ (3*M+1)^s*(3*M+1)*x
      nlinarith only [Nat.mul_le_mul_left (2*M) tail, Nat.mul_le_mul_left ((3*M+1)^s) stepBound]

private theorem quietCount (n x : ℕ)
    (avoid : ∀ i < n, T^[i] x%27 ≠ 20 ∧ T^[i] x%27 ≠ 26) :
    2*oddCount (itinerary n x) + residuePotential (x%27) ≤
      n+residuePotential (T^[n] x%27) := by
  induction n generalizing x with
  | zero => simp [itinerary, oddCount]
  | succ n ih =>
    have tail := ih (T x) (fun i hi => by
      simpa only [Function.iterate_succ_apply] using avoid (i+1) (by omega))
    obtain ⟨no20,no26⟩ := avoid 0 (by omega)
    change x%27 ≠ 20 at no20
    change x%27 ≠ 26 at no26
    have step := residueStep x
    simp [no20,no26] at step
    rw [Function.iterate_succ_apply, oddCount_succ]
    by_cases par : x%2 = 0 <;> simp [par] at step ⊢ <;> linarith only [step,tail]

/-- On a stretch avoiding both remainders the odd count exceeds the even count by at most three.
Writing the bound as `2 * oddCount ≤ n + 3` avoids subtraction on natural numbers. -/
theorem parity_bound_of_avoids (n x : ℕ)
    (avoid : ∀ i < n, T^[i] x % 27 ≠ 20 ∧ T^[i] x % 27 ≠ 26) :
    2 * oddCount (itinerary n x) ≤ n + 3 := by
  have count := quietCount n x avoid
  have maximum : residuePotential ((T^[n] x) % 27) ≤ 3 := potentialBound ⟨_, by omega⟩
  omega

/-- Every start above one descends within fourteen steps or visits a specified remainder as an input. -/
theorem descent_or_entry (x : ℕ) (pos : 1 < x) :
    (∃ t ≤ 14, T^[t] x < x) ∨ (∃ t < 14, T^[t] x%27 = 20 ∨ T^[t] x%27 = 26) := by
  rcases descent_or_checkpoint_four x pos with ⟨t, ht, smaller⟩ | run | hit
  · exact Or.inl ⟨t, by omega, smaller⟩
  · exact Or.inr ⟨3, by decide, Or.inr run⟩
  · exact Or.inr ⟨4, by decide, Or.inl hit⟩

/-- Repeated descent takes a positive orbit avoiding both remainders to one. -/
theorem reaches_one_of_avoids (x : ℕ) (positive : 0 < x)
    (avoid : ∀ i : ℕ, T^[i] x % 27 ≠ 20 ∧ T^[i] x % 27 ≠ 26) :
    ∃ j : ℕ, T^[j] x = 1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases one : x = 1
    · exact ⟨0, one⟩
    rcases descent_or_entry x (by omega) with ⟨t, _, smaller⟩ | ⟨t, _, entry⟩
    · have tail (i : ℕ) := avoid (i + t)
      simp only [Function.iterate_add_apply] at tail
      obtain ⟨j, atOne⟩ := ih _ smaller (iterate_pos t x positive) tail
      exact ⟨j + t, by simpa only [Function.iterate_add_apply] using atOne⟩
    · exact False.elim (entry.elim (avoid t).1 (avoid t).2)

/-- Odd departures from residue 26 are the portion of the residue bound
that must be paid for by a valuation target or an exit. -/
abbrev odd26Visits := visits (fun x => x%2 = 1 ∧ x%27 = 26)

theorem odd26_le_target_visits {a b : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (contains : ∀ y, a ≤ padicValNat 2 (y+1) → b ≤ padicValNat 3 (y+1) → p y) (n x : ℕ) :
    odd26Visits n x ≤ visits p n x + depthLoss a b * (visits20 n x + 1) := by
  have telescope (m y : ℕ) : odd26Visits m y + runPotential a b (T^[m] y) ≤
      visits p m y + depthLoss a b * visits20 m y + runPotential a b y := by
    induction m generalizing y with
    | zero => simp [odd26Visits, visits20, visits]
    | succ m ih =>
      have tail := ih (T y)
      have edge := runStep p contains y
      simp only [odd26Visits, visits20] at tail ⊢
      simp only [visits, Function.iterate_succ_apply, Nat.mul_add]
      omega
  have := telescope n x
  have := runPotentialBound a b x
  rw [Nat.mul_succ]
  omega

end Collatz.ResiduePressure
