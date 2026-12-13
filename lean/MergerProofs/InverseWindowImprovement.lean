module

public import MergerProofs.InverseTree
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Arithmetic and finite averaging for a strict improvement of a ternary-window
inverse policy.  The dynamics here use positive magnitudes of negative dyadics.
A true letter is an odd inverse, and a false letter is a doubling. -/

namespace Collatz.InverseWindowImprovement

open Finset
noncomputable section

/-- Starting at magnitude n/2^w.length, record the positive integral numerator
after each denominator bit is removed. An odd inverse must divide exactly by 3. -/
inductive Clear : ℕ → List Bool → ℕ → Prop where
  | nil (n) : Clear n [] n
  | dbl {n w z} : Clear n w z → Clear n (false :: w) z
  | odd {n y w z} : 3*y = n + 2^w.length → Clear y w z → Clear n (true :: w) z

private theorem Clear.doublings_bound {n w z} (path : Clear n w z) (a : ℕ)
    (pos : 0 < a) (small : n ≤ 2^w.length*a) : z ≤ 2^(w.count false)*a := by
  induction path generalizing a with
  | nil => simpa using small
  | @dbl n w z sub ih =>
    simp only [List.length_cons, pow_succ, Nat.mul_assoc] at small
    simpa [List.count_cons, pow_succ, Nat.mul_assoc] using ih (2*a) (by omega) small
  | @odd n y w z eq sub ih =>
    simp only [List.length_cons,pow_succ] at small
    have base : 2^w.length ≤ 2^w.length * a := Nat.le_mul_of_pos_right _ pos
    have bound : y ≤ 2^w.length*a := by nlinarith only [eq,small,base]
    simpa [List.count_cons] using ih a pos bound

private theorem Clear.above_one {n w z} (path : Clear n w z)
    (large : 3 ≤ n) (odd : n%2 = 1) : 2 ≤ z := by
  induction path with
  | nil => omega
  | dbl _ ih => exact ih large odd
  | @odd n y w z eq sub ih =>
    cases w with
    | nil =>
      cases sub
      simp only [List.length_nil, pow_zero] at eq
      omega
    | cons b rest =>
      simp only [List.length_cons, pow_succ] at eq
      have pos : 0 < 2^rest.length := by positivity
      apply ih <;> omega

private theorem Clear.drop_doublings {n w z} (k : ℕ)
    (path : Clear n (List.replicate k false ++ w) z) : Clear n w z := by
  induction k with
  | zero => exact path
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append] at path
    cases path with | dbl tail => exact ih tail

/-- At the dyadic -1/2^m, an odd inverse taken with at least three more
denominator bits to clear makes the eventual integer magnitude at least two. -/
theorem early_odd_misses_one {w : List Bool} {z : ℕ} (path : Clear 1 w z)
    {j : ℕ} {rest : List Bool} (first : w = List.replicate j false ++ true :: rest)
    (early : 3 ≤ rest.length) : 2 ≤ z ∧ z ≤ 2^(w.count false) := by
  have bits : 1 ≤ 2^w.length * 1 := by
    rw [Nat.mul_one]
    exact Nat.succ_le_of_lt (by positivity)
  refine ⟨?_, by simpa using path.doublings_bound 1 (by decide) bits⟩
  subst w
  cases Clear.drop_doublings j path with
  | odd eq tail =>
    apply tail.above_one
    · have eight : 8 ≤ 2^rest.length := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) early
      omega
    · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show 1 ≤ rest.length by omega)
      rw [hb, pow_add] at eq
      norm_num at eq
      omega

/-- Integer magnitudes after clearing the denominator. The two counts record
odd inverses and doublings. The window policy keeps its odd children in the units. -/
inductive Tail : ℕ → ℕ → ℕ → ℕ → Prop where
  | nil (x) : Tail x 0 0 x
  | dbl {x p e z} : Tail (2*x) p e z → Tail x p (e+1) z
  | odd {x y p e z} : 3*y = 2*x+1 → y%3 ≠ 0 → Tail y p e z → Tail x (p+1) e z

private def height (x : ℕ) : ℝ := max 4 ((x:ℝ)-1)

private theorem double_height (x : ℕ) : height (2*x) ≤ (3/2:ℝ)^2 * height x := by
  have four : 4 ≤ height x := le_max_left ..
  have curr : (x:ℝ)-1 ≤ height x := le_max_right ..
  unfold height at ⊢
  push_cast
  apply max_le <;> dsimp [height] at * <;> linarith

private theorem Tail.magnitude {x p e z} (path : Tail x p e z) (large : 2 ≤ x) :
    2 ≤ z ∧ (3/2 : ℝ)^p * height z ≤ (3/2 : ℝ)^(2*e) * height x := by
  induction path with
  | nil => exact ⟨large, by simp⟩
  | @dbl x p e z sub ih =>
    obtain ⟨last, bound⟩ := ih (by omega)
    refine ⟨last, ?_⟩
    rw [Nat.mul_succ, pow_add, mul_assoc]
    exact bound.trans (mul_le_mul_of_nonneg_left (double_height _) (by positivity))
  | @odd x y p e z eq unit sub ih =>
    have five : 5 ≤ y := by omega
    obtain ⟨last, bound⟩ := ih (by omega)
    have step : (3/2 : ℝ) * height y ≤ height x := by
      have rel : (3:ℝ)*y = 2*x+1 := by exact_mod_cast eq
      have yl : (5:ℝ) ≤ y := by exact_mod_cast five
      have curr : (x:ℝ)-1 ≤ height x := le_max_right ..
      rw [height, max_eq_right (by linarith : (4:ℝ) ≤ y-1)]
      linarith
    refine ⟨last, ?_⟩
    calc
      _ = (3/2 : ℝ) * ((3/2 : ℝ)^p * height z) := by rw [pow_succ]; ring
      _ ≤ (3/2 : ℝ) * ((3/2 : ℝ)^(2*e) * height y) := by gcongr
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ (3/2:ℝ)^(2*e))]

/-- At most two odd inverses per doubling after departure, allowing the initial
binary size of the source. The negative 5,7,10 cycle realizes the two-to-one ratio. -/
theorem tail_clock {x p e z a : ℕ} (path : Tail x p e z) (large : 2 ≤ x)
    (size : x ≤ 2^a) : p ≤ 2*(e+a) := by
  have bound := (path.magnitude large).2
  have amp : (2:ℝ)^a ≤ (3/2:ℝ)^(2*a) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have cap : (x:ℝ) ≤ 2^a := by exact_mod_cast size
  have one : (1:ℝ) ≤ 2^a := one_le_pow₀ (by norm_num)
  have heightCap : height x ≤ 4*(3/2:ℝ)^(2*a) := max_le (by linarith) (by linarith)
  have four : 4 ≤ height z := le_max_left ..
  have compare : (3/2:ℝ)^p * 4 ≤ (3/2:ℝ)^(2*(e+a)) * 4 := calc
    _ ≤ (3/2:ℝ)^p * height z := by gcongr
    _ ≤ (3/2:ℝ)^(2*e) * height x := bound
    _ ≤ (3/2:ℝ)^(2*e) * (4*(3/2:ℝ)^(2*a)) := by gcongr
    _ = _ := by rw [Nat.mul_add, pow_add]; ring
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<3/2)).1 (by linarith only [compare])

private theorem count_moves (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

/-- Against the alternative of m doublings and d consecutive odd inverses,
the window word loses at least L steps at the same odd depth. -/
theorem shortcut_saving {w rest : List Bool} {j x z p e d L : ℕ}
    (clear : Clear 1 w x) (first : w = List.replicate j false ++ true :: rest)
    (early : 3 ≤ rest.length) (path : Tail x p e z)
    (odds : d = w.count true + p) (room : 3*w.length + 2*L ≤ d) :
    w.length + d + L ≤ w.length + (p+e) := by
  obtain ⟨two, size⟩ := early_odd_misses_one clear first early
  have := tail_clock path two size
  have := count_moves w
  omega

/-! ## Averaging blocks with the same odd depth -/

/-- Integer numerators at a fixed common denominator. The predicate records
legal decisions at the precision read by the policy. -/
inductive Route (den : ℤ) (allow : Bool → ℤ → Prop) : ℤ → List Bool → ℤ → Prop where
  | nil (x) : Route den allow x [] x
  | dbl {x y w} : allow false x → Route den allow (2*x) w y → Route den allow x (false::w) y
  | odd {x y z w} : allow true x → 3*y = 2*x-den → Route den allow y w z → Route den allow x (true::w) z

/-- A word chosen on a refinement works on the entire refinement. In free
tail coordinates the resulting map is multiplication by 2^length. -/
theorem Route.lift {den q x y : ℤ} {w : List Bool} {allow : Bool → ℤ → Prop}
    (path : Route den allow x w y) (periodic : ∀ b z i, allow b z → allow b (z+q*i))
    (k : ℤ) : Route den allow (x+q*3^(w.count true)*k) w (y+q*2^w.length*k) := by
  induction path generalizing k with
  | nil => simpa using Route.nil (den:=den) (allow:=allow) (x := _)
  | @dbl x y w valid tail ih =>
    simp only [List.count_cons, List.length_cons, pow_succ]
    simp
    apply Route.dbl
    · simpa only [mul_assoc] using periodic false x (3^(w.count true)*k) valid
    · convert ih (2*k) using 1 <;> ring
  | @odd x y z w valid eq tail ih =>
    simp only [List.count_cons, List.length_cons, pow_succ]
    simp
    apply Route.odd (y:=y+q*3^(w.count true)*(2*k))
    · convert periodic true x (3^(w.count true)*3*k) valid using 1; ring
    · linear_combination eq
    · convert ih (2*k) using 1; ring

/-- Multiplication by the tail coefficient gives a permutation at every
finite ternary precision, hence preserves uniform higher digits. -/
theorem tail_permutation (n t : ℕ) :
    Function.Bijective fun z : ZMod (3^n) => (2 : ZMod (3^n))^t*z := by
  have cop : Nat.Coprime (2^t) (3^n) := ((by decide : Nat.Coprime 2 3).pow_right n).pow_left t
  simpa only [ZMod.coe_unitOfCoprime, Nat.cast_pow, Nat.cast_ofNat] using
    (ZMod.unitOfCoprime (2^t) cop).mulLeft_bijective

def mean {N : ℕ} (f : Fin N → ℝ) : ℝ := (∑ i, f i) / N

/-- Replacing just one of the equally likely refinements by a word whose
reward plus terminal potential improves by g raises the mean by g/N. -/
theorem one_refinement_gain {N : ℕ} (old new : Fin N → ℝ) (noLoss : ∀ i, old i ≤ new i)
    (good : Fin N) {g : ℝ} (gain : old good + g ≤ new good) :
    (∑ i, old i) / (N:ℝ) + g/N ≤ (∑ i, new i) / (N:ℝ) := by
  have single := single_le_sum (s := (univ : Finset (Fin N))) (f := fun i => new i - old i)
    (fun i _ => sub_nonneg.mpr (noLoss i)) (mem_univ good)
  rw [sum_sub_distrib] at single
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- Mean physical clock of n blocks when each block reveals fresh ternary digits. -/
def meanClock {σ : Type*} {N : ℕ} (next : σ → Fin N → σ) (clock : σ → Fin N → ℕ) :
    ℕ → σ → ℝ
  | 0, _ => 0
  | n+1, s => mean fun i => (clock s i : ℝ) + meanClock next clock n (next s i)

/-- The potential pays only once, uniformly in how many blocks are joined. -/
theorem repeated_block_clock {σ : Type*} {N : ℕ} (hN : 0 < N)
    (next : σ → Fin N → σ) (clock : σ → Fin N → ℕ)
    (V : σ → ℝ) {B θ d δ : ℝ} (cap : ∀ s, V s ≤ B)
    (drift : ∀ s, V s + δ ≤ d + (∑ i, (V (next s i) - θ * clock s i)) / (N:ℝ)) :
    ∀ n s, θ * meanClock next clock n s ≤ n*(d-δ) + B - V s := by
  intro n
  induction n with
  | zero => intro s; simpa [meanClock] using sub_nonneg.mpr (cap s)
  | succ n ih =>
    intro s
    have num : 0 < (N:ℝ) := by exact_mod_cast hN
    have tail := sum_le_sum (s := (univ : Finset (Fin N))) (fun i _ => ih (next s i))
    have step := (le_div_iff₀ num).1 (show V s + δ - d ≤
      (∑ i, (V (next s i) - θ * clock s i)) / (N:ℝ) by linarith only [drift s])
    simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at tail step
    simp only [meanClock, mean, sum_add_distrib, Nat.cast_succ, ← mul_div_assoc]
    apply (div_le_iff₀ num).2
    nlinarith only [tail, step]

open Filter CheckpointInverseTree
open scoped Topology

/-- Compare the program's improving block clocks to the Bellman upper bound
for the window that can run that same program. Both potentials cancel. -/
theorem larger_window_gain (clock : ℕ → ℝ) {θ beta d δ A B : ℝ}
    (θpos : 0 ≤ θ) (bpos : 0 ≤ beta)
    (program : ∀ n : ℕ, θ*clock n ≤ n*(d-δ)+B)
    (optimal : ∀ n : ℕ, n*d ≤ beta*clock n+A) : θ*d ≤ beta*(d-δ) := by
  by_contra! opposite
  have gap : 0 < θ*d-beta*(d-δ) := sub_pos.mpr opposite
  obtain ⟨n, large⟩ := exists_nat_gt ((θ*A+beta*B)/(θ*d-beta*(d-δ)))
  have big := (div_lt_iff₀ gap).1 large
  nlinarith only [big,mul_le_mul_of_nonneg_left (program n) bpos,
    mul_le_mul_of_nonneg_left (optimal n) θpos]

/-- A saving at each completed block survives taking the all-depth mean limit. -/
theorem limit_of_block_clock (cost : ℕ → ℝ) {d : ℕ} (dp : 0 < d) {θ δ B L : ℝ}
    (meanLimit : Tendsto (fun n : ℕ => cost n / n) atTop (𝓝 L))
    (budget : ∀ k : ℕ, θ * cost (k*d) ≤ k*((d:ℝ)-δ) + B) :
    θ * L ≤ 1 - δ/d := by
  have dp' : 0 < (d:ℝ) := by exact_mod_cast dp
  have grows : Tendsto (fun k : ℕ => k*d) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n,fun k hk => hk.trans (Nat.le_mul_of_pos_right _ dp)⟩
  have left := (meanLimit.comp grows).const_mul θ
  have right : Tendsto (fun k : ℕ => 1-δ/d+(B/d)/k) atTop (𝓝 (1-δ/d)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (B/d)).const_add (1-δ/d)
  apply le_of_tendsto_of_tendsto left right
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  change θ*(cost (k*d)/(↑(k*d):ℝ)) ≤ _
  push_cast
  calc
    _ = (θ*cost (k*d))/((k:ℝ)*d) := by ring
    _ ≤ ((k:ℝ)*((d:ℝ)-δ)+B)/(k*d) := div_le_div_of_nonneg_right (budget k) (by positivity)
    _ = _ := by field_simp [kp.ne',dp'.ne']

/-- If a worst-root cost and the mean share their normalized limit, the
block saving gives a strict upper improvement for the merger coefficient at one. -/
theorem strict_coefficient_of_transferred_means (cost : ℕ → ℝ) (worst : ℕ → ℕ)
    {d : ℕ} (dp : 0 < d) {θ δ B L : ℝ} (gain : 0 < θ) (saved : 0 < δ)
    (meanLimit : Tendsto (fun n : ℕ => cost n / n) atTop (𝓝 L))
    (worstLimit : Tendsto (fun n : ℕ => (worst n : ℝ) / n) atTop (𝓝 L))
    (cover : ∀ n, inverseHalvings n+n ≤ worst n)
    (budget : ∀ k : ℕ, θ * cost (k*d) ≤ k*((d:ℝ)-δ) + B) :
    sInf {c : ℝ | UniformCoefficient c} ≤ depthScale*((1-δ/d)/θ-1) ∧
      depthScale*((1-δ/d)/θ-1) < depthScale*(1/θ-1) := by
  have drift := limit_of_block_clock cost dp meanLimit budget
  have upper : L ≤ (1-δ/d)/θ := (le_div_iff₀ gain).2 (by linarith)
  have lim := worstLimit.sub_const 1
  have step : (fun n : ℕ => (inverseHalvings n:ℝ)/n) ≤ᶠ[atTop]
      (fun n : ℕ => (worst n:ℝ)/n-1) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    have clock : (inverseHalvings n:ℝ)+n ≤ worst n := by exact_mod_cast cover n
    field_simp [np.ne']
    linarith
  have low : atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ => (inverseHalvings n:ℝ)/n) :=
    isBoundedUnder_of_eventually_ge (a:=0) (.of_forall fun _ => by positivity)
  have compare := limsup_le_limsup step low.isCoboundedUnder_le lim.isBoundedUnder_le
  rw [lim.limsup_eq] at compare
  rw [optimal_coefficient_eq_limsup]
  refine ⟨mul_le_mul_of_nonneg_left (by linarith) depthScale_pos.le, ?_⟩
  apply mul_lt_mul_of_pos_left _ depthScale_pos
  have positive : 0 < δ/(d:ℝ) := by positivity
  linarith only [div_lt_div_of_pos_right (show 1-δ/(d:ℝ) < 1 by linarith) gain]

end
end Collatz.InverseWindowImprovement
