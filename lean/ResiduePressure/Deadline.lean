module

public import MergerProofs.Runs

@[expose] public section

/-!
# The exact time to descent or a checkpoint

During consecutive odd steps one factor of two in the successor is exchanged
for one factor of three. This controls the time spent in residue 26 modulo 27.
-/

namespace Collatz
namespace Valuation

theorem other_prime_pow {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (n : ℕ) (h : p ≠ q) :
    padicValNat p (q^n) = 0 := by
  simpa only [Nat.padicValNat_def] using multiplicity_prime_prime_pow n h

theorem one_le_of_dvd {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0) (h : p ∣ n) :
    1 ≤ padicValNat p n := by
  simpa only [Nat.padicValNat_def] using one_le_multiplicity_of_dvd hn h

end Valuation

theorem gamma_iter_v3 (r a : ℕ) :
    padicValNat 3 (gamma^[r] a + 1) = padicValNat 3 (a+1) := by
  rw [gamma_iter_add_one,
    Valuation.mul (pow_ne_zero _ (by decide)) (by omega),
    Valuation.other_prime_pow r (by decide : 3 ≠ 2), Nat.zero_add]

theorem run_v2 (r t a : ℕ) (ha : a % 2 = 0) (ht : t ≤ r) :
    padicValNat 2 (T^[t] (gamma^[r] a) + 1) = r-t := by
  rw [run_prefix_le r t a ht]
  exact gamma_iter_v2 _ _ (by rw [rho_iter_mod_two, ha])

theorem run_v3 (r t a : ℕ) (ht : t ≤ r) :
    padicValNat 3 (T^[t] (gamma^[r] a) + 1) =
      padicValNat 3 (gamma^[r] a + 1) + t := by
  rw [run_prefix_le r t a ht, gamma_iter_v3, gamma_iter_v3, rho_iter_add_one,
    Valuation.mul (pow_ne_zero _ (by decide)) (by omega), Valuation.prime_pow]
  omega

theorem valuations_during_maximal_run (x t : ℕ) (ht : t ≤ padicValNat 2 (x+1)) :
    padicValNat 2 (T^[t] x + 1) = padicValNat 2 (x+1)-t ∧
      padicValNat 3 (T^[t] x + 1) = padicValNat 3 (x+1)+t := by
  obtain ⟨r, a, ha, rfl⟩ := exists_gamma_decomposition x
  rw [gamma_iter_v2 r a ha] at ht ⊢
  exact ⟨run_v2 r t a ha ht, run_v3 r t a ht⟩

namespace ResiduePressure

theorem threeDepth {x : ℕ} (hx : x%27 = 26) : 3 ≤ padicValNat 3 (x+1) :=
  (Valuation.dvd_iff (p := 3) (by omega : x+1 ≠ 0)).mp (by change 27 ∣ x+1; omega)

theorem deep_of_valuations {k x : ℕ} (two : k ≤ padicValNat 2 (x+1))
    (three : k ≤ padicValNat 3 (x+1)) : 6^k ∣ x+1 := by
  rw [show (6:ℕ) = 2*3 by decide, mul_pow]
  exact ((by decide : Nat.Coprime 2 3).pow k k).mul_dvd_of_dvd_of_dvd
    ((Valuation.dvd_iff (by omega)).mpr two) ((Valuation.dvd_iff (by omega)).mpr three)

/-- A start above one either drops within four shortcuts, reaches 26 modulo 27
at time three, or reaches 20 modulo 27 at time four. -/
theorem descent_or_checkpoint_four (x : ℕ) (pos : 1 < x) :
    (∃ t ≤ 4, T^[t] x < x) ∨ T^[3] x%27 = 26 ∨ T^[4] x%27 = 20 := by
  by_cases first : x%2 = 0
  · exact Or.inl ⟨1, by decide, show T x < x by have := two_mul_T_even first; omega⟩
  have one := two_mul_T_odd (x := x) (by omega)
  by_cases second : T x%2 = 0
  · exact Or.inl ⟨2, by decide, show T (T x) < x by have := two_mul_T_even second; omega⟩
  have two := two_mul_T_odd (x := T x) (by omega)
  by_cases third : T (T x)%2 = 0
  · have three := two_mul_T_even third
    by_cases fourth : T (T (T x))%2 = 0
    · exact Or.inl ⟨4, by decide, show T (T (T (T x))) < x by have := two_mul_T_even fourth; omega⟩
    · have four := two_mul_T_odd (x := T (T (T x))) (by omega)
      exact Or.inr (Or.inr (show T (T (T (T x)))%27 = 20 by omega))
  · have three := two_mul_T_odd (x := T (T x)) (by omega)
    exact Or.inr (Or.inl (show T (T (T x))%27 = 26 by omega))

/-- The first four states of the orbit of 27 contain neither a drop nor a checkpoint. -/
theorem four_step_deadline_is_sharp :
    ∀ t : Fin 4, 27 ≤ T^[t.val] 27 ∧ T^[t.val] 27%27 ≠ 20 ∧ T^[t.val] 27%27 ≠ 26 := by decide

/-- The two steps following an even visit to residue 26. -/
theorem even_twenty_six_exit {a : ℕ} (even : a%2 = 0) (entry : a%27 = 26) :
    T a%27 = 13 ∧ T (T a)%27 = 20 := by
  have half := two_mul_T_even even
  have next : T a%27 = 13 := by omega
  refine ⟨next,?_⟩
  by_cases par : T a%2 = 0
  · have := two_mul_T_even par; omega
  · have := two_mul_T_odd (x := T a) (by omega); omega

private theorem afterTwentySix (k y : ℕ) (depth : 3 ≤ k) (entry : y%27 = 26) :
    ∃ j ≤ 2*k-2, T^[j] y%27 = 20 ∨ 6^k ∣ T^[j] y+1 := by
  let r := padicValNat 2 (y+1)
  have initial := threeDepth entry
  by_cases long : 2*k-3 ≤ r
  · have before : k-3 ≤ r := by omega
    obtain ⟨two,three⟩ := valuations_during_maximal_run y (k-3) before
    change padicValNat 2 (T^[k-3] y+1) = r-(k-3) at two
    exact ⟨k-3, by omega, Or.inr (deep_of_valuations (by omega) (by omega))⟩
  · obtain ⟨_,three⟩ := valuations_during_maximal_run y r le_rfl
    have div : 27 ∣ T^[r] y+1 := (Valuation.dvd_iff (p := 3) (n := 3) (by omega)).mpr (by omega)
    refine ⟨r+2, by omega, Or.inl ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (even_twenty_six_exit (a := T^[r] y) (maximal_run_valuation y).2 (by omega)).2

/-- A visit to 26 costs at most three steps of entry and another 2k−2 to resolve. -/
theorem sharp_reduction_deadline (k x : ℕ) (depth : 3 ≤ k) (pos : 1 < x) :
    ∃ t ≤ 2*k+1, T^[t] x < x ∨ T^[t] x%27 = 20 ∨ 6^k ∣ T^[t] x+1 := by
  rcases descent_or_checkpoint_four x pos with ⟨t,time,down⟩ | run | hit
  · exact ⟨t, by omega, Or.inl down⟩
  · obtain ⟨j,bound,hit⟩ := afterTwentySix k (T^[3] x) depth run
    exact ⟨j+3, by omega, Or.inr (by rwa [Function.iterate_add_apply])⟩
  · exact ⟨4, by omega, Or.inr (Or.inl hit)⟩

/-- At every depth, the start 5·2^(2k−1)−1 first meets the three-way
alternative at time 2k+1, at residue 20. -/
theorem sharp_reduction_family (k : ℕ) (depth : 3 ≤ k) :
    let x := 5*2^(2*k-1)-1
    1 < x ∧ T^[2*k+1] x%27 = 20 ∧
      ∀ t ≤ 2*k, x ≤ T^[t] x ∧ T^[t] x%27 ≠ 20 ∧ ¬ 6^k ∣ T^[t] x+1 := by
  let r := 2*k-1
  let x := gamma^[r] 4
  have start : x+1 = 2^r*5 := gamma_iter_add_one r 4
  have eqStart : 5*2^(2*k-1)-1 = x := by rw [Nat.mul_comm 5]; change 2^r*5-1 = x; omega
  dsimp only
  rw [eqStart]
  have rbig : 3 ≤ r := by dsimp [r]; omega
  have xp : 1 < x := by have := Nat.one_le_pow r 2 (by decide); omega
  have two : padicValNat 2 (x+1) = r := gamma_iter_v2 r 4 (by decide)
  have three : padicValNat 3 (x+1) = 0 :=
    (gamma_iter_v3 r 4).trans (Valuation.zero_of_not_dvd (by decide))
  have endEven : T^[r] x%2 = 0 := maximal_run_end r 4 (by decide)
  have endForm : T^[r] x+1 = 3^r*5 := by
    simpa using run_formula_add_one r r 4 le_rfl
  have endMod : T^[r] x%27 = 26 := by
    have div : 27 ∣ 3^r := Nat.pow_dvd_pow 3 rbig
    have := div.trans (dvd_mul_right (3^r) 5)
    omega
  obtain ⟨nextMod,lastMod⟩ := even_twenty_six_exit endEven endMod
  have last : T^[2*k+1] x%27 = 20 := by
    rw [show 2*k+1 = r+1+1 by dsimp [r]; omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact lastMod
  refine ⟨xp,last,?_⟩
  intro t ht
  by_cases inRun : t ≤ r
  · have ⟨v2,v3⟩ := valuations_during_maximal_run x t (two ▸ inRun)
    rw [two] at v2
    rw [three,Nat.zero_add] at v3
    have form : T^[t] x+1 = 3^t*2^(r-t)*5 := run_formula_add_one r t 4 inRun
    have split : 2^r*5 = 2^t*(2^(r-t)*5) := by
      rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le inRun]
    have order : x+1 ≤ T^[t] x+1 := calc
      x+1 = 2^t*(2^(r-t)*5) := start.trans split
      _ ≤ 3^t*(2^(r-t)*5) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) t)
      _ = _ := by simpa only [Nat.mul_assoc] using form.symm
    refine ⟨by omega,?_,?_⟩
    · intro hit
      have valPos := Valuation.one_le_of_dvd (p := 3) (n := T^[t] x+1) (by omega) (by omega)
      have valSmall : ¬ 2 ≤ padicValNat 3 (T^[t] x+1) := by
        intro large
        have nine : 9 ∣ T^[t] x+1 := (Valuation.dvd_iff (p := 3) (by omega)).2 large
        omega
      have atOne : t = 1 := by omega
      rw [atOne, Function.iterate_one] at hit
      have binary : 2^r = 4^(k-1)*2 := by
        rw [show r=2*(k-1)+1 by dsimp [r]; omega, pow_succ, pow_mul]
        rfl
      have modThree : 4^(k-1) ≡ 1 [MOD 3] := by
        simpa using (show 4 ≡ 1 [MOD 3] by decide).pow (k-1)
      change 4^(k-1)%3 = 1 at modThree
      have first := two_mul_T_odd (x := x) (by rw [binary] at start; omega)
      rw [binary] at start
      omega
    · intro deep
      have d2 := (Valuation.dvd_iff (p := 2) (n := k) (by omega)).1
        ((pow_dvd_pow_of_dvd (by decide : (2:ℕ) ∣ 6) k).trans deep)
      have d3 := (Valuation.dvd_iff (p := 3) (n := k) (by omega)).1
        ((pow_dvd_pow_of_dvd (by decide : (3:ℕ) ∣ 6) k).trans deep)
      dsimp [r] at v2
      omega
  · have clock : t = r+1 := by dsimp [r] at *; omega
    rw [clock,Function.iterate_succ_apply']
    have half := two_mul_T_even endEven
    have gain : 2*2^r ≤ 3^r := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 2 ≤ r by omega)
      rw [hd,pow_add,pow_add]
      have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) d
      norm_num
      omega
    refine ⟨by omega, by omega, fun deep => ?_⟩
    have factor : 3 ∣ 6^k := dvd_trans (by decide : 3 ∣ 6) (dvd_pow_self 6 (by omega : k ≠ 0))
    have := factor.trans deep
    omega

/-- The complete set of uniform integral deadlines has minimum 2k+1. -/
theorem reduction_deadline_iff (k b : ℕ) (depth : 3 ≤ k) :
    (∀ x > 1, ∃ t ≤ b, T^[t] x < x ∨ T^[t] x%27 = 20 ∨ 6^k ∣ T^[t] x+1) ↔ 2*k+1 ≤ b := by
  constructor
  · intro all
    obtain ⟨pos,_,early⟩ := sharp_reduction_family k depth
    obtain ⟨t,ht,hit⟩ := all _ pos
    by_contra! short
    obtain ⟨above,miss,shallow⟩ := early t (by omega)
    rcases hit with down | entry | deep
    · omega
    · exact miss entry
    · exact shallow deep
  · intro enough x pos
    obtain ⟨t,ht,event⟩ := sharp_reduction_deadline k x depth pos
    exact ⟨t,ht.trans enough,event⟩

end ResiduePressure
end Collatz
