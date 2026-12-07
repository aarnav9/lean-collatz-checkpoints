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

/-- From an even input in the class −1, the next two residues are −1/2 and
−1/4 modulo any odd modulus. The divisibility form holds for every modulus. -/
theorem exit_modulus {q x : ℕ} (even : x%2 = 0) (entry : q ∣ x+1) :
    q ∣ 2*T x+1 ∧ q ∣ 4*T (T x)+1 := by
  have half := two_mul_T_even even
  refine ⟨by rwa [half], ?_⟩
  by_cases next : T x%2 = 0
  · have := two_mul_T_even next
    rwa [show 4*T (T x)+1 = x+1 by omega]
  · have := two_mul_T_odd (x := T x) (by omega)
    rw [show 4*T (T x)+1 = 3*(x+1) by omega]
    exact dvd_mul_of_dvd_right entry 3

/-- The two steps following an even visit to residue 26. -/
theorem even_twenty_six_exit {a : ℕ} (even : a%2 = 0) (entry : a%27 = 26) :
    T a%27 = 13 ∧ T (T a)%27 = 20 := by
  obtain ⟨half,exitAt⟩ := exit_modulus (q := 27) even (by omega)
  exact ⟨by omega, by omega⟩

private theorem afterTwentySix (a b y : ℕ) (ha : 1 ≤ a) (hb : 3 ≤ b) (entry : y%27 = 26) :
    ∃ j ≤ a+b-2, T^[j] y%27 = 20 ∨
      a ≤ padicValNat 2 (T^[j] y+1) ∧ b ≤ padicValNat 3 (T^[j] y+1) := by
  let r := padicValNat 2 (y+1)
  have initial := threeDepth entry
  by_cases long : a+b-3 ≤ r
  · have before : b-3 ≤ r := by omega
    obtain ⟨two,three⟩ := valuations_during_maximal_run y (b-3) before
    change padicValNat 2 (T^[b-3] y+1) = r-(b-3) at two
    exact ⟨b-3, by omega, Or.inr ⟨by omega, by omega⟩⟩
  · obtain ⟨_,three⟩ := valuations_during_maximal_run y r le_rfl
    have div : 27 ∣ T^[r] y+1 := (Valuation.dvd_iff (p := 3) (n := 3) (by omega)).mpr (by omega)
    refine ⟨r+2, by omega, Or.inl ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (even_twenty_six_exit (a := T^[r] y) (maximal_run_valuation y).2 (by omega)).2

/-- Binary and ternary thresholds can be prescribed independently. -/
theorem depth_deadline (a b x : ℕ) (ha : 1 ≤ a) (hb : 3 ≤ b) (pos : 1 < x) :
    ∃ t ≤ a+b+1, T^[t] x < x ∨ T^[t] x%27 = 20 ∨
      a ≤ padicValNat 2 (T^[t] x+1) ∧ b ≤ padicValNat 3 (T^[t] x+1) := by
  rcases descent_or_checkpoint_four x pos with ⟨t,time,down⟩ | run | hit
  · exact ⟨t, by omega, Or.inl down⟩
  · obtain ⟨j,bound,hit⟩ := afterTwentySix a b (T^[3] x) ha hb run
    exact ⟨j+3, by omega, Or.inr (by rwa [Function.iterate_add_apply])⟩
  · exact ⟨4, by omega, Or.inr (Or.inl hit)⟩

theorem sharp_reduction_deadline (k x : ℕ) (depth : 3 ≤ k) (pos : 1 < x) :
    ∃ t ≤ 2*k+1, T^[t] x < x ∨ T^[t] x%27 = 20 ∨ 6^k ∣ T^[t] x+1 := by
  obtain ⟨t,time,drop | hit | ⟨two,three⟩⟩ := depth_deadline k k x (by omega) depth pos
  · exact ⟨t, by omega, Or.inl drop⟩
  · exact ⟨t, by omega, Or.inr (Or.inl hit)⟩
  · exact ⟨t, by omega, Or.inr (Or.inr (deep_of_valuations two three))⟩

/-- A start divisible by three and having r trailing binary ones misses the exit
through time r+1. Each of those states either has total valuation r or has
ternary valuation zero. This one witness works for every collection of depth
thresholds whose least sum is r+1. -/
theorem depth_witness {r x : ℕ} (hr : 3 ≤ r) (hx : x%3 = 0)
    (binary : padicValNat 2 (x+1) = r) :
    T^[r+2] x%27 = 20 ∧ ∀ t ≤ r+1, x ≤ T^[t] x ∧ T^[t] x%27 ≠ 20 ∧
      (padicValNat 2 (T^[t] x+1) + padicValNat 3 (T^[t] x+1) = r ∨
       padicValNat 3 (T^[t] x+1) = 0) := by
  have ternary := Valuation.zero_of_not_dvd (by omega : ¬3 ∣ x+1)
  obtain ⟨odd,even⟩ := maximal_run_valuation x
  rw [binary] at odd even
  have above : ∀ t ≤ r, x ≤ T^[t] x := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      have prev := ih (by omega)
      have step := two_mul_T_odd (odd t (by omega))
      rw [Function.iterate_succ_apply']
      omega
  have endThree := (valuations_during_maximal_run x r (by omega)).2
  have divisor : 27 ∣ T^[r] x+1 :=
    (Valuation.dvd_iff (p := 3) (n := 3) (by omega)).2 (by omega)
  obtain ⟨halfMod,exitMod⟩ := even_twenty_six_exit even (by omega)
  refine ⟨by simpa only [Function.iterate_succ_apply'] using exitMod, ?_⟩
  intro t ht
  by_cases inRun : t ≤ r
  · obtain ⟨two,three⟩ := valuations_during_maximal_run x t (by omega)
    refine ⟨above t inRun, ?_, Or.inl (by omega)⟩
    intro hit
    have one := Valuation.one_le_of_dvd (p := 3) (n := T^[t] x+1) (by omega) (by omega)
    have noNine : ¬ 3^2 ∣ T^[t] x+1 := by change ¬ 9 ∣ _; omega
    have small := mt (Valuation.dvd_iff (by omega : T^[t] x+1 ≠ 0)).2 noNine
    have atOne : t = 1 := by omega
    rw [atOne, Function.iterate_one] at hit
    have startOdd : x%2 = 1 := odd 0 (by omega)
    have := two_mul_T_odd startOdd
    omega
  · rw [show t = r+1 by omega, Function.iterate_succ_apply']
    refine ⟨?_, by omega, Or.inr (Valuation.zero_of_not_dvd (by omega))⟩
    -- The last two odd steps and the following halving send z to (9z+5)/8.
    let j := r-2
    have lastTwo : r = j+1+1 := by dsimp [j]; omega
    have earlier := above j (by omega)
    have first := two_mul_T_odd (odd j (by omega))
    have second := two_mul_T_odd (odd (j+1) (by omega))
    have half := two_mul_T_even even
    rw [lastTwo] at half ⊢
    simp only [Function.iterate_succ_apply'] at second half ⊢
    omega

/-- The original diagonal example has odd binary depth 2k−1. -/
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
  have hr : 3 ≤ r := by dsimp [r]; omega
  have xp : 1 < x := by have := Nat.one_le_pow r 2 (by decide); omega
  have powTwo : 2^r = 4^(k-1)*2 := by
    rw [show r=2*(k-1)+1 by dsimp [r]; omega, pow_succ, pow_mul]
    rfl
  have rem : 4^(k-1) ≡ 1 [MOD 3] := by
    simpa using (show 4 ≡ 1 [MOD 3] by decide).pow (k-1)
  change 4^(k-1)%3 = 1 at rem
  rw [powTwo] at start
  have ⟨exitAt,early⟩ := depth_witness (x := x) hr (by omega) (gamma_iter_v2 r 4 (by decide))
  refine ⟨xp, by rwa [show 2*k+1 = r+2 by dsimp [r]; omega], ?_⟩
  intro t ht
  obtain ⟨higher,miss,loss⟩ := early t (by dsimp [r]; omega)
  refine ⟨higher,miss,fun divides => ?_⟩
  have two := (Valuation.dvd_iff (p := 2) (n := k) (by omega)).1
    ((pow_dvd_pow_of_dvd (by decide : (2:ℕ) ∣ 6) k).trans divides)
  have three := (Valuation.dvd_iff (p := 3) (n := k) (by omega)).1
    ((pow_dvd_pow_of_dvd (by decide : (3:ℕ) ∣ 6) k).trans divides)
  dsimp [r] at loss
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
