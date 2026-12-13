module

public import MergerProofs.Runs
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! The sharp first visit to 2 modulo 9 for the shortcut Collatz map. -/

namespace Collatz.RankedGap.ModNine

private theorem odd_stays_eight {x : ℕ} (eight : x % 9 = 8) (odd : x % 2 = 1) :
    T x % 9 = 8 := by
  have step := two_mul_T_odd odd
  omega

private theorem even_eight_mod_nine_two_steps (x : ℕ) (eight : x % 9 = 8)
    (even : x % 2 = 0) : (T^[2] x) % 9 = 2 := by
  have half := two_mul_T_even even
  change T (T x) % 9 = 2
  by_cases second : T x % 2 = 0
  · have next := two_mul_T_even second
    omega
  · have next := two_mul_T_odd (x := T x) (by omega)
    omega

/-- After entering 8, the first even state still has residue 8. Its next two
steps pass through 4 to 2. This includes an entry which is already even. -/
private theorem eight_run (y : ℕ) (eight : y % 9 = 8) :
    (T^[padicValNat 2 (y+1)+2] y) % 9 = 2 := by
  let r := padicValNat 2 (y+1)
  have residues (i : ℕ) (hi : i ≤ r) : (T^[i] y) % 9 = 8 := by
    induction i with
    | zero => exact eight
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact odd_stays_eight (ih (by omega)) ((maximal_run_valuation y).1 i (by omega))
  have exit := even_eight_mod_nine_two_steps (T^[r] y) (residues r le_rfl) (maximal_run_valuation y).2
  change (T^[r+2] y) % 9 = 2
  rwa [Nat.add_comm r 2, Function.iterate_add_apply]

/-- The factor 9 in the entry state pays for the initial word and the odd run. -/
private theorem via_eight {x m : ℕ} (hx : 0 < x) (eight : (T^[m] x) % 9 = 8)
    (cost : 2^m * (T^[m] x + 1) ≤ 9*(x+1)) :
    ∃ t ≤ Nat.log 2 x + 3, (T^[t] x) % 9 = 2 := by
  let y := T^[m] x
  let r := padicValNat 2 (y+1)
  have nine : 9 ∣ y+1 := by change y % 9 = 8 at eight; omega
  have coprime := (show Nat.Coprime 9 2 by decide).pow_right r
  have divides : 9*2^r ∣ y+1 := coprime.mul_dvd_of_dvd_of_dvd nine Valuation.pow_dvd
  have lower := Nat.mul_le_mul_left (2^m) (Nat.le_of_dvd (Nat.succ_pos y) divides)
  change 2^m*(y+1) ≤ 9*(x+1) at cost
  have time : m+r ≤ Nat.log 2 (x+1) := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    rw [pow_add]
    nlinarith only [lower,cost]
  have logs := Nat.log_mono_right (b := 2) (show x+1 ≤ x*2 by omega)
  rw [Nat.log_mul_base (by decide) hx.ne'] at logs
  exact ⟨(r+2)+m, by omega, by rw [Function.iterate_add_apply]; exact eight_run y eight⟩

private theorem odd_deadline {x : ℕ} (hx : 0 < x) (odd : x % 2 = 1) :
    ∃ t ≤ Nat.log 2 x + 3, (T^[t] x) % 9 = 2 := by
  have first := two_mul_T_odd odd
  by_cases hit : T x % 9 = 2
  · exact ⟨1, by omega, hit⟩
  by_cases eight : T x % 9 = 8
  · exact via_eight (m := 1) hx eight (show 2*(T x+1) ≤ 9*(x+1) by omega)
  have five : T x % 9 = 5 := by omega
  by_cases halving : T x % 2 = 0
  · have second := two_mul_T_even halving
    have seven : T (T x) % 9 = 7 := by omega
    by_cases again : T (T x) % 2 = 0
    · have third := two_mul_T_even again
      exact via_eight (m := 3) hx (show T (T (T x)) % 9 = 8 by omega)
        (show 8*(T (T (T x))+1) ≤ 9*(x+1) by omega)
    · have third := two_mul_T_odd (x := T (T x)) (by omega)
      exact ⟨3, by omega, show T (T (T x)) % 9 = 2 by omega⟩
  · have second := two_mul_T_odd (x := T x) (by omega)
    exact via_eight (m := 2) hx (show T (T x) % 9 = 8 by omega)
      (show 4*(T (T x)+1) ≤ 9*(x+1) by omega)

private theorem exists_by_deadline (x : ℕ) (hx : 0 < x) :
    ∃ t ≤ Nat.log 2 x + 3, (T^[t] x) % 9 = 2 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases even : x % 2 = 0
    · have half := two_mul_T_even even
      have small : T x < x := by omega
      have positive := T_pos hx
      obtain ⟨t,le,hit⟩ := ih (T x) small positive
      have logs : Nat.log 2 x = Nat.log 2 (T x)+1 := by
        nth_rw 1 [← half, Nat.mul_comm]
        exact Nat.log_mul_base (by decide) positive.ne'
      exact ⟨t+1,by omega,by rwa [Function.iterate_succ_apply]⟩
    · exact odd_deadline hx (by omega)

/-- The first visit to 2 modulo 9 is within floor(log₂ x)+3 shortcut steps. -/
theorem sharp_first_entry (x : ℕ) (hx : 0 < x) :
    ∃ t : ℕ, (T^[t] x) % 9 = 2 ∧ (∀ j < t, (T^[j] x) % 9 ≠ 2) ∧ t ≤ Nat.log 2 x + 3 := by
  obtain ⟨s,bound,hit⟩ := exists_by_deadline x hx
  have existsHit : ∃ j : ℕ, (T^[j] x) % 9 = 2 := ⟨s,hit⟩
  exact ⟨Nat.find existsHit,Nat.find_spec existsHit,fun _ hj => Nat.find_min existsHit hj,
    (Nat.find_min' existsHit hit).trans bound⟩

/-- Each 3·2^a spends a steps halving and then follows 3, 5, 8, 4, 2.
Its first visit attains the deadline for every a. -/
theorem sharp_family (a : ℕ) :
    Nat.log 2 (3*2^a)+3 = a+4 ∧ (T^[a+4] (3*2^a)) % 9 = 2 ∧
      ∀ j < a+4, (T^[j] (3*2^a)) % 9 ≠ 2 := by
  induction a with
  | zero => decide
  | succ a ih =>
    have twice : 3*2^(a+1) = (3*2^a)*2 := by rw [pow_succ, Nat.mul_assoc]
    have half : T (3*2^(a+1)) = 3*2^a := by rw [twice]; simp [T]
    refine ⟨?_,?_,?_⟩
    · rw [twice,Nat.log_mul_base (by decide) (by positivity)]
      omega
    · change (T^[(a+4)+1] (3*2^(a+1))) % 9 = 2
      rw [Function.iterate_succ_apply,half]
      exact ih.2.1
    · intro j hj
      cases j with
      | zero => change 3*2^(a+1) % 9 ≠ 2; omega
      | succ j =>
        rw [Function.iterate_succ_apply,half]
        exact ih.2.2 j (by omega)

end Collatz.RankedGap.ModNine
