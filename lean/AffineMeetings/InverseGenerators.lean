module

public import MergerProofs.Lift
public import ResiduePressure.SmallerRoot

@[expose] public section

/-!
# Constructing integers by inverse Collatz steps

`Generated p` uses the ordinary odd step `p*x+1`. For `p=3` its elements are
exactly the positive integers that reach 1 under the project's shortcut map.
The binary digit `2*n+1` leads to a comparison between `n` and `3*n+2`.
Following their initial odd steps together reduces the unresolved comparison
to `3*t+2` and `27*t+20`. In base three these are the same prefix followed
by `2` and by `202`. Thus the full conjecture is equivalent to closure under
appending `02` to an already generated integer whose last ternary digit is `2`.

Two related constructions appear in the literature. Yolcu, Aaronson and Heule
encode Collatz by rewriting mixed binary and ternary strings, with termination
equivalent to the conjecture. Applegate and Lagarias allow free products of
inverse step ratios and obtain every positive integer. An actual path also
requires each ratio to be admissible at the current integer.
[Mixed-base rewriting](https://arxiv.org/abs/2105.14697) ·
[The 3x+1 semigroup](https://arxiv.org/abs/math/0411140)

For example, the pair at `t=36` is 110 and 992. Both reach 47 after six
shortcut steps. Varying `t` by 64 increases that common value by 81.
At `t=16^m` with `m ≥ 2` the first same-time meeting takes `4*m+3` steps.
The proof uses `residue_lift` to replace each factor of 16 by a factor of 9.

Burson studied the sufficiency of comparing odd `n` and `3*n+2`. Monks,
Monks, Monks and Monks proved that every divergent orbit and every nontrivial
cycle visits `20 mod 27`. Here the index `t` fixes the particular partner
`3*t+2` of each `27*t+20`. [Burson](https://arxiv.org/abs/1906.10566) ·
[Monks et al.](https://arxiv.org/abs/1204.3904)

There is a direct connection to current coalescence research. At `t=256*u`,
`power_prefix` gives the consecutive values `243*u+2` and `243*u+1` after
eight steps. Corollary 11.12 of the November 2026 preprint by Petojević and
Tamura gives same-time meetings for a natural-density-one set of consecutive
starts. Combining these statements gives meetings for a density-one set of
parameters `u` on this progression. Indeed, the exceptional parameters up to
`U` inject into the exceptional starts up to `243*U+1`, of which there are
`o(U)`. This statistical inference uses the external preprint. The Lean
proofs below establish the pointwise identities independently.
[Petojević and Tamura, Corollary 11.12](https://arxiv.org/html/2611.39424v1#S11.SS4)
-/

namespace Collatz.AffineMeetings.InverseGenerators

/-- In base `b`, closure under adjoining any one digit generates every natural from zero. -/
theorem radix_induction {b : ℕ} (base : 2 ≤ b) {P : ℕ → Prop} (zero : P 0)
    (digit : ∀ n d, d < b → P n → P (b*n+d)) (n : ℕ) : P n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · exact zero
    · have h := digit (n/b) (n%b) (Nat.mod_lt _ (by omega))
        (ih _ (Nat.div_lt_self pos base))
      rwa [Nat.add_comm, Nat.mod_add_div] at h

/-- The least set containing 1 and closed under the two legal inverse operations.
The equation in the last constructor enforces exact division and an odd output. -/
inductive Generated (p : ℕ) : ℕ → Prop where
  | one : Generated p 1
  | double {x : ℕ} : Generated p x → Generated p (2*x)
  | oddPreimage {x : ℕ} : x%2 = 1 → Generated p (p*x+1) → Generated p x

theorem odd_preimage_iff (y x : ℕ) :
    (x%2 = 1 ∧ 3*x+1 = y) ↔ (y%6 = 4 ∧ x = (y-1)/3) := by omega

theorem generated_iff_converges (n : ℕ) : Generated 3 n ↔ Converges n := by
  constructor
  · intro built
    induction built with
    | one => exact reaches_refl 1
    | double _ ih => exact reaches_converges ⟨1, T_eta _⟩ ih
    | @oddPreimage x odd _ ih =>
      have twice := two_mul_T_odd odd
      rw [← twice] at ih
      have next := converges_T ih
      rw [show T (2*T x) = T x from T_eta _] at next
      exact reaches_converges ⟨1, rfl⟩ next
  · rintro ⟨k, hit⟩
    induction k generalizing n with
    | zero => exact (show n = 1 from hit) ▸ Generated.one
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hit
      have parent := Generated.double (ih (T n) hit)
      by_cases even : n%2 = 0
      · rwa [two_mul_T_even even] at parent
      · have odd : n%2 = 1 := by omega
        exact Generated.oddPreimage odd (two_mul_T_odd odd ▸ parent)

private theorem after_two_halves (k : ℕ) : T^[2] (4*k) = k := by
  change T (T (4*k)) = k
  rw [show 4*k = eta (eta k) by unfold eta; omega, T_eta, T_eta]

private theorem half_then_odd (k : ℕ) : T^[2] (4*k+2) = 3*k+2 := by
  change T (T (4*k+2)) = _
  rw [show 4*k+2 = eta (gamma k) by unfold eta gamma; omega, T_eta, T_gamma]
  rfl

/-- To supply the missing binary digit it suffices to carry `n` to `3*n+2`
on odd, already generated inputs. Odd numbers of the form `4*k+1 > 1`
reach the smaller `3*k+1` in two shortcut steps. -/
theorem all_iff_odd_digit :
    (∀ n, 0 < n → Converges n) ↔
      ∀ n, n%2 = 1 → Converges n → Converges (rho n) := by
  constructor
  · exact fun all n _ _ => all _ (by unfold rho; omega)
  · intro digit n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro pos
      by_cases one : n = 1
      · exact one ▸ reaches_refl 1
      by_cases even : n%2 = 0
      · have step := two_mul_T_even even
        exact reaches_converges ⟨1, rfl⟩ (ih (T n) (by omega) (by omega))
      let k := n/2
      have form : n = gamma k := by dsimp [gamma, k]; omega
      have next : T n = rho k := by rw [form, T_gamma]
      by_cases odd : k%2 = 1
      · exact reaches_converges ⟨1, next⟩ (digit k odd (ih k (by dsimp [k]; omega)
          (by dsimp [k]; omega)))
      · have first : 2*T n = 3*n+1 := two_mul_T_odd (by omega)
        have evenNext : (T n)%2 = 0 := by rw [next]; unfold rho; omega
        have second := two_mul_T_even evenNext
        exact reaches_converges ⟨2, rfl⟩ (ih (T (T n)) (by omega) (by omega))

/-- Strip all initial odd steps and take two more. At that exact clock the two
trajectories either agree or have the displayed affine forms with the same `t`. -/
theorem odd_digit_pair {n : ℕ} (odd : n%2 = 1) :
    let d := padicValNat 2 (n+1) + 2
    T^[d] n = T^[d] (rho n) ∨
      ∃ t, T^[d] n = 3*t+2 ∧ T^[d] (rho n) = 27*t+20 := by
  obtain ⟨r, a, even, rfl⟩ := exists_gamma_decomposition n
  dsimp only
  rw [gamma_iter_v2 r a even, Nat.add_comm r 2, Function.iterate_add_apply,
    Function.iterate_add_apply, run_complete, rho_gamma_iter, run_complete,
    ← Function.iterate_succ_apply rho, Function.iterate_succ_apply' rho]
  let m := rho^[r] a
  change T^[2] m = T^[2] (rho m) ∨ ∃ t, T^[2] m = 3*t+2 ∧ T^[2] (rho m) = 27*t+20
  have parity : m%2 = 0 := (rho_iter_mod_two r a).trans even
  have ternary : m%3 = 2 := by
    cases r with
    | zero => exact False.elim (by change a%2 = 1 at odd; omega)
    | succ r =>
      change (rho^[r+1] a)%3 = 2
      rw [Function.iterate_succ_apply']; unfold rho; omega
  let t := m/12
  have forms : m = 12*t+2 ∨ m = 12*t+8 := by dsimp [t]; omega
  rcases forms with h | h
  · left
    rw [show m = 4*(3*t)+2 by omega, half_then_odd,
      show rho (4*(3*t)+2) = 4*(9*t+2) by unfold rho; omega, after_two_halves]
    omega
  · refine Or.inr ⟨t, ?_, ?_⟩
    · rw [show m = 4*(3*t+2) by omega, after_two_halves]
    · rw [show rho m = 4*(9*t+6)+2 by unfold rho; omega, half_then_odd]
      omega

/-- Exact closure question for the inverse tree rooted at 1. -/
theorem all_generated_iff_checkpoint :
    (∀ n, 0 < n → Generated 3 n) ↔
      ∀ t, Generated 3 (3*t+2) → Generated 3 (27*t+20) := by
  simp only [generated_iff_converges]
  constructor
  · exact fun all t _ => all _ (by omega)
  · intro checkpoint
    apply all_iff_odd_digit.mpr
    intro n odd hn
    let d := padicValNat 2 (n+1) + 2
    have known := converges_iterate d hn
    apply reaches_converges (show Reaches (rho n) (T^[d] (rho n)) from ⟨d, rfl⟩)
    rcases odd_digit_pair odd with same | ⟨t, before, afterStep⟩
    · exact same ▸ known
    · exact afterStep ▸ checkpoint t (before ▸ known)

/-- In base three this is the single digit rule `w2 ↦ w202`, with the same
prefix `w` on both sides. The empty prefix gives the pair 2 and 20. -/
theorem all_generated_iff_append_zero_two :
    (∀ n, 0 < n → Generated 3 n) ↔
      ∀ n, n%3 = 2 → Generated 3 n → Generated 3 (9*n+2) := by
  rw [all_generated_iff_checkpoint]
  constructor
  · intro step n rem built
    have form : n = 3*(n/3)+2 := by omega
    have hit := step (n/3) (form ▸ built)
    rwa [show 27*(n/3)+20 = 9*n+2 by omega] at hit
  · intro digit t built
    have hit := digit (3*t+2) (by omega) built
    rwa [show 9*(3*t+2)+2 = 27*t+20 by omega] at hit

private def slope (d c s : ℕ) := 3^oddCount (itinerary d s) * c

/-- Vary the parameter in an affine family while keeping its first `d` branches. -/
private theorem affine_lift (d c s q : ℕ) :
    T^[d] (c*(2^d*q)+s) = slope d c s*q + T^[d] s := by
  have hit := (residue_lift (itinerary d s) s (c*q) (follows_itinerary d s)).2
  rw [itinerary_length] at hit
  rw [show c*(2^d*q) = 2^d*(c*q) by ring, hit]
  unfold slope
  ring

set_option maxRecDepth 8192 in
private theorem six_table : ∀ r : Fin 64,
    let x := 3*r.val+2
    let y := 27*r.val+20
    if r.val = 36 then T^[6] x = T^[6] y ∧ slope 6 3 x = slope 6 27 y
    else (T^[6] x < T^[6] y ∧ slope 6 3 x ≤ slope 6 27 y) ∨
         (T^[6] y < T^[6] x ∧ slope 6 27 y ≤ slope 6 3 x) := by decide

/-- The two starts coincide after six shortcut steps on exactly one residue
class. The finite check compares the intercepts and slopes of whole progressions. -/
theorem six_step_merger_iff (t : ℕ) :
    T^[6] (3*t+2) = T^[6] (27*t+20) ↔ t%64 = 36 := by
  let r := t%64
  let q := t/64
  have parts : t = 2^6*q + r := by dsimp [q, r]; omega
  have liftAt (c b : ℕ) :
      T^[6] (c*t+b) = slope 6 c (c*r+b)*q + T^[6] (c*r+b) := by
    have form : c*t+b = c*(2^6*q)+(c*r+b) := calc
      _ = c*(2^6*q+r)+b := congrArg (fun z => c*z+b) parts
      _ = _ := by ring
    rw [form]
    exact affine_lift 6 c (c*r+b) q
  rw [liftAt 3 2, liftAt 27 20]
  have row := six_table ⟨r, Nat.mod_lt _ (by decide)⟩
  dsimp only at row
  change _ ↔ r = 36
  split at row
  · exact iff_of_true (by rw [row.1, row.2]) (by assumption)
  · apply iff_of_false _ (by assumption)
    rcases row with ⟨lt, le⟩ | ⟨lt, le⟩ <;> have := Nat.mul_le_mul_right q le <;> omega

theorem six_step_common_value (q : ℕ) :
    T^[6] (3*(64*q+36)+2) = 81*q+47 ∧ T^[6] (27*(64*q+36)+20) = 81*q+47 := by
  have same := (six_step_merger_iff (64*q+36)).mpr (by omega)
  rw [← same, and_self, show 3*(64*q+36)+2 = 3*(2^6*q)+110 by ring, affine_lift]
  rw [show slope 6 3 110 = 81 by decide, show T^[6] 110 = 47 by decide]

private theorem cycle_pair (i : ℕ) :
    (T^[i] 1 = 1 ∧ T^[i] 2 = 2) ∨ (T^[i] 1 = 2 ∧ T^[i] 2 = 1) := by
  induction i with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    rcases ih with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> decide

private theorem anchor_orbits (i : ℕ) :
    T^[i] 2 ≤ 2 ∧ T^[i] 20 ≤ 20 ∧ T^[i] 2 ≠ T^[i] 20 := by
  by_cases small : i < 5
  · interval_cases i <;> decide
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ i by omega)
    rw [Nat.add_comm 5 k, Function.iterate_add_apply, Function.iterate_add_apply,
      show T^[5] 2 = 1 by decide, show T^[5] 20 = 2 by decide]
    rcases cycle_pair k with ⟨a, b⟩ | ⟨a, b⟩ <;> omega

private theorem scaled_lift {i K c s : ℕ} (hi : i ≤ K) (odd : c%2 = 1) (u : ℕ) :
    ∃ a, a%2 = 1 ∧ T^[i] (c*(2^(K+5)*u)+s) =
      32*((2^(K-i)*a)*u) + T^[i] s := by
  refine ⟨slope i c s, by simp [slope, Nat.mul_mod, Nat.pow_mod, odd], ?_⟩
  have powers : 2^(K+5) = 2^i * (2^(K-i)*32) := by
    rw [show K+5 = i+(K-i)+5 by omega, pow_add, pow_add]
    ring
  rw [powers, show 2^i*(2^(K-i)*32)*u = 2^i*((2^(K-i)*32)*u) by ring, affine_lift]
  ring

/-- For every time budget, an explicit infinite arithmetic progression of
parameters defeats every pair of clocks up to that budget, even unequal ones. -/
theorem no_bounded_merger (K u : ℕ) (positive : 0 < u) {i j : ℕ}
    (hi : i ≤ K) (hj : j ≤ K) :
    let t := 2^(K+5)*u
    T^[i] (3*t+2) ≠ T^[j] (27*t+20) := by
  dsimp only
  intro same
  obtain ⟨a, oddA, left⟩ := scaled_lift (c := 3) (s := 2) hi (by decide) u
  obtain ⟨b, oddB, right⟩ := scaled_lift (c := 27) (s := 20) hj (by decide) u
  rw [left, right] at same
  have smallA := (anchor_orbits i).1
  have smallB := (anchor_orbits j).2.1
  have anchors : T^[i] 2 = T^[j] 20 := by omega
  have products : (2^(K-i)*a)*u = (2^(K-j)*b)*u := by omega
  have equal := Nat.eq_of_mul_eq_mul_right positive products
  have exponents := congrArg (padicValNat 2) equal
  rw [CheckpointGrowingDepth.padicValNat_two_of_two_pow_mul_odd oddA rfl,
    CheckpointGrowingDepth.padicValNat_two_of_two_pow_mul_odd oddB rfl] at exponents
  obtain rfl : i = j := by omega
  exact (anchor_orbits i).2.2 anchors

private theorem four_steps_at_cycle (q s : ℕ) (cycle : s = 1 ∨ s = 2) :
    T^[4] (16*q+s) = 9*q+s := by
  have hit := affine_lift 4 1 s q
  have coeff : slope 4 1 s = 9 := by rcases cycle with rfl | rfl <;> decide
  have endAt : T^[4] s = s := by rcases cycle with rfl | rfl <;> decide
  simpa only [one_mul, show (2:ℕ)^4 = 16 by decide, coeff, endAt] using hit

/-- At parameters divisible by `16^m` the pair becomes two consecutive integers
after `4*m` steps. Four more steps exchange another factor of 16 for a factor of 9. -/
theorem power_prefix (m : ℕ) (hm : 2 ≤ m) (u : ℕ) :
    T^[4*m] (3*(16^m*u)+2) = 3*9^m*u+2 ∧
    T^[4*m] (27*(16^m*u)+20) = 3*9^m*u+1 := by
  induction m, hm using Nat.le_induction generalizing u with
  | base =>
    rw [show 4*2 = 8 by decide, show (16:ℕ)^2 = 2^8 by decide,
      show 3*(9:ℕ)^2 = 243 by decide]
    constructor
    · simpa only [show slope 8 3 2 = 243 by decide, show T^[8] 2 = 2 by decide]
        using affine_lift 8 3 2 u
    · simpa only [show slope 8 27 20 = 243 by decide, show T^[8] 20 = 1 by decide]
        using affine_lift 8 27 20 u
  | succ m _ ih =>
    obtain ⟨left, right⟩ := ih (16*u)
    rw [show 4*(m+1) = 4+4*m by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, pow_succ 16, Nat.mul_assoc, left, right,
      show 3*9^m*(16*u) = 16*(3*9^m*u) by ring,
      four_steps_at_cycle _ 2 (Or.inr rfl), four_steps_at_cycle _ 1 (Or.inl rfl),
      pow_succ]
    constructor <;> ring

/-- When the consecutive pair in `power_prefix` is `8*q+5, 8*q+4`, it takes
three more steps to merge. The common value is `3*q+2`. -/
theorem power_merger_at {m u q : ℕ} (hm : 2 ≤ m) (base : 3*9^m*u = 8*q+3) :
    let x := 3*(16^m*u)+2
    let y := 27*(16^m*u)+20
    T^[4*m+3] x = 3*q+2 ∧ T^[4*m+3] y = 3*q+2 ∧
      ∀ i < 4*m+3, T^[i] x ≠ T^[i] y := by
  dsimp only
  obtain ⟨left, right⟩ := power_prefix m hm u
  have atLeft : T^[2] (3*9^m*u+2) = 6*q+4 := by
    rw [base]
    change T (T (8*q+3+2)) = _
    have oddStep := two_mul_T_odd (x := 8*q+3+2) (by omega)
    have evenStep := two_mul_T_even (x := T (8*q+3+2)) (by omega)
    omega
  have atRight : T^[2] (3*9^m*u+1) = 2*q+1 := by
    rw [show 3*9^m*u+1 = 4*(2*q+1) by omega, after_two_halves]
  have leftTwo : T^[4*m+2] (3*(16^m*u)+2) = 6*q+4 := by
    rw [Nat.add_comm (4*m) 2, Function.iterate_add_apply, left, atLeft]
  have rightTwo : T^[4*m+2] (27*(16^m*u)+20) = 2*q+1 := by
    rw [Nat.add_comm (4*m) 2, Function.iterate_add_apply, right, atRight]
  have evenStep := two_mul_T_even (x := 6*q+4) (by omega)
  have oddStep := two_mul_T_odd (x := 2*q+1) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [show 4*m+3 = (4*m+2)+1 by omega, Function.iterate_succ_apply', leftTwo]
    omega
  · rw [show 4*m+3 = (4*m+2)+1 by omega, Function.iterate_succ_apply', rightTwo]
    omega
  · intro i earlier same
    have atTwo := congrArg (T^[4*m+2-i]) same
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (by omega : i ≤ 4*m+2), leftTwo, rightTwo] at atTwo
    omega

/-- For `t = 16^m` the first equal-clock meeting is exactly at `4*m+3`. -/
theorem first_merger_power_sixteen (m : ℕ) (hm : 2 ≤ m) :
    let x := 3*16^m+2
    let y := 27*16^m+20
    T^[4*m+3] x = T^[4*m+3] y ∧
      ∀ i < 4*m+3, T^[i] x ≠ T^[i] y := by
  have residue : (3*9^m)%8 = 3 := by simp [Nat.mul_mod, Nat.pow_mod]
  have base : 3*9^m*1 = 8*((3*9^m)/8)+3 := by omega
  obtain ⟨left, right, first⟩ := power_merger_at hm base
  simpa only [Nat.mul_one] using And.intro (left.trans right.symm) first

end Collatz.AffineMeetings.InverseGenerators
