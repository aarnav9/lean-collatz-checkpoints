module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

@[expose] public section

/-!
# Initial odd runs

The identity `gamma x + 1 = 2 * (x + 1)` gives the length of the opening
odd run and the value at every step up to its first even input.
-/

namespace Collatz

def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def gamma (x : ℕ) : ℕ := 2 * x + 1

def eta (x : ℕ) : ℕ := 2 * x

def rho (x : ℕ) : ℕ := 3 * x + 2

@[simp] theorem T_eta (x : ℕ) : T (eta x) = x := by
  simp [T, eta]

@[simp] theorem T_gamma (x : ℕ) : T (gamma x) = rho x := by
  have oddInput : gamma x % 2 ≠ 0 := by unfold gamma; omega
  rw [T, ite_eq_right oddInput]
  unfold gamma rho
  omega

theorem two_mul_T_even {x : ℕ} (hx : x % 2 = 0) : 2 * T x = x := by
  simp only [T, ite_eq_left hx]
  omega

theorem two_mul_T_odd {x : ℕ} (hx : x % 2 = 1) : 2 * T x = 3 * x + 1 := by
  have hn : ¬ x % 2 = 0 := by omega
  simp only [T, ite_eq_right hn]
  omega

theorem T_pos {x : ℕ} (hx : 0 < x) : 0 < T x := by
  unfold T
  split <;> omega

theorem gamma_rho_commute (x : ℕ) : gamma (rho x) = rho (gamma x) := by
  unfold gamma rho
  ring

theorem gamma_iter_add_one (r a : ℕ) : gamma^[r] a + 1 = 2^r * (a + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    simp only [gamma, pow_succ]
    nlinarith [ih]

theorem rho_iter_add_one (r a : ℕ) : rho^[r] a + 1 = 3^r * (a + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    simp only [rho, pow_succ]
    nlinarith [ih]

theorem rho_gamma_iter (r a : ℕ) : rho (gamma^[r] a) = gamma^[r] (rho a) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply']
    rw [← gamma_rho_commute, ih]

theorem T_gamma_iter_succ (r a : ℕ) :
    T (gamma^[r + 1] a) = gamma^[r] (rho a) := by
  rw [Function.iterate_succ_apply', T_gamma, rho_gamma_iter]

/-- Each odd step removes one trailing 1 from the binary description of the start. -/
theorem run_prefix (r t a : ℕ) :
    T^[t] (gamma^[r + t] a) = gamma^[r] (rho^[t] a) := by
  induction t generalizing a with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, Nat.add_succ, T_gamma_iter_succ, ih,
      Function.iterate_succ_apply]

theorem run_complete (r a : ℕ) : T^[r] (gamma^[r] a) = rho^[r] a := by
  simpa using run_prefix 0 r a

theorem run_prefix_le (r t a : ℕ) (ht : t ≤ r) :
    T^[t] (gamma^[r] a) = gamma^[r-t] (rho^[t] a) := by
  simpa [Nat.sub_add_cancel ht] using run_prefix (r-t) t a

theorem run_formula_add_one (r t a : ℕ) (ht : t ≤ r) :
    T^[t] (gamma^[r] a) + 1 = 3^t * 2^(r-t) * (a+1) := by
  rw [run_prefix_le r t a ht, gamma_iter_add_one, rho_iter_add_one]
  ring

theorem rho_iter_mod_two (r a : ℕ) : (rho^[r] a) % 2 = a % 2 := by
  induction r with
  | zero => rfl
  | succ r ih => simpa [Function.iterate_succ_apply', rho, Nat.add_mod,
      Nat.mul_mod] using ih

theorem gamma_iter_succ_odd (r a : ℕ) : (gamma^[r+1] a) % 2 = 1 := by
  simp [Function.iterate_succ_apply', gamma, Nat.add_mod]

theorem maximal_run_before (r t a : ℕ) (ht : t < r) :
    (T^[t] (gamma^[r] a)) % 2 = 1 := by
  rw [run_prefix_le r t a (Nat.le_of_lt ht)]
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r-t ≠ 0)
  rw [hj]
  exact gamma_iter_succ_odd j _

theorem maximal_run_end (r a : ℕ) (ha : a % 2 = 0) :
    (T^[r] (gamma^[r] a)) % 2 = 0 := by
  rw [run_complete, rho_iter_mod_two, ha]

/-- Remove trailing binary ones to write the start as `gamma^[r] a` with `a` even. -/
theorem exists_gamma_decomposition (x : ℕ) :
    ∃ r a : ℕ, a % 2 = 0 ∧ x = gamma^[r] a := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hx : x % 2 = 0
    · exact ⟨0, x, hx, rfl⟩
    · obtain ⟨r, a, ha, heq⟩ := ih (x / 2) (by omega)
      refine ⟨r+1, a, ha, ?_⟩
      rw [Function.iterate_succ_apply', ← heq]
      unfold gamma
      omega

theorem iterate_pos (n x : ℕ) (hx : 0 < x) : 0 < T^[n] x := by
  induction n with
  | zero => exact hx
  | succ n ih => simpa [Function.iterate_succ_apply'] using T_pos ih

end Collatz

namespace Collatz.Valuation

theorem mul {p a b : ℕ} [Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a*b) = padicValNat p a + padicValNat p b := by
  simpa only [Nat.padicValNat_def] using Nat.multiplicity_mul (p := p) ha hb

theorem prime_pow {p : ℕ} [Fact p.Prime] (n : ℕ) : padicValNat p (p^n) = n := by
  simpa only [Nat.padicValNat_def] using Nat.multiplicity_prime_pow (p := p) n

theorem zero_of_not_dvd {p a : ℕ} (h : ¬p ∣ a) : padicValNat p a = 0 := by
  simpa only [Nat.padicValNat_def] using multiplicity_eq_zero_of_not_dvd h

theorem pow_dvd {p n : ℕ} : p^(padicValNat p n) ∣ n := by
  simpa only [Nat.padicValNat_def] using pow_multiplicity_dvd p n

theorem dvd_iff {p a n : ℕ} [Fact p.Prime] (ha : a ≠ 0) :
    p^n ∣ a ↔ n ≤ padicValNat p a := by
  simpa only [Nat.padicValNat_def] using multiplicity_dvd_iff_le (p := p) (n := n) ha

end Collatz.Valuation

namespace Collatz

theorem gamma_iter_v2 (r a : ℕ) (ha : a % 2 = 0) :
    padicValNat 2 (gamma^[r] a + 1) = r := by
  have hn : ¬ 2 ∣ a+1 := by omega
  rw [gamma_iter_add_one,
    Valuation.mul (pow_ne_zero _ (by decide)) (by omega),
    Valuation.prime_pow, Valuation.zero_of_not_dvd hn, Nat.add_zero]

/-- The first even input occurs after exactly `v₂(x + 1)` odd steps. -/
theorem maximal_run_valuation (x : ℕ) :
    (∀ t < padicValNat 2 (x+1), (T^[t] x) % 2 = 1) ∧
      (T^[padicValNat 2 (x+1)] x) % 2 = 0 := by
  obtain ⟨r, a, ha, rfl⟩ := exists_gamma_decomposition x
  rw [gamma_iter_v2 r a ha]
  exact ⟨fun t ht => maximal_run_before r t a ht, maximal_run_end r a ha⟩

/-- The closed formula for every state up to and including the first even state. -/
theorem maximal_run_closed_formula (x t : ℕ) (ht : t ≤ padicValNat 2 (x+1)) :
    T^[t] x + 1 =
      3^t * 2^(padicValNat 2 (x+1)-t) * ((x+1)/2^padicValNat 2 (x+1)) := by
  obtain ⟨r, a, ha, rfl⟩ := exists_gamma_decomposition x
  rw [gamma_iter_v2 r a ha] at ht ⊢
  rw [gamma_iter_add_one, Nat.mul_div_right _ (by positivity)]
  exact run_formula_add_one r t a ht

/-- If an odd shortcut crosses the next binary width, its leading two bits are 10. -/
theorem odd_step_growing_prefix {x n : ℕ} (odd : x % 2 = 1)
    (width : x < 2^(n+1)) (grows : 2^(n+1) ≤ T x) :
    2^(n+1) ≤ T x ∧ T x < 2^(n+1) + 2^n := by
  have step := two_mul_T_odd odd
  rw [pow_succ] at width grows ⊢
  omega

end Collatz
