module

public import MergerProofs.OpeningStabilization
public import ResiduePressure.LogGrowth
public import ResiduePressure.ParityWords
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# A forward orbit obstruction to small merger excess, uniform in the opening

Write `correctedStart n y = 2^n T^[n] y / 3^o`, with `o` the actual odd
count. It starts at `y` and accumulates the positive corrections from odd
steps. Cutting a short merger at its ternary multiple gives an ordinary
positive start whose correction is small for at least `v` steps. Its endpoint
lies between `3^h-2^h` and `3^h-1`. These small starts range over a finite
set for each fixed clock allowance. Cofinal witnesses force a single
positive orbit to escape with summable reciprocal values.

The additive remainder estimate used for the endpoint interval is the upper
bound of Rozier and Terracol, *Paradoxical behavior in Collatz sequences*,
Theorem 2.2, in the integer normalization of the repository. The proof below
obtains it by induction on the word.
<https://arxiv.org/html/2502.00948v2#S2>
-/

namespace Collatz.CheckpointInverseTree.ClockLowerEnvelope

open CheckpointInverseTree CheckpointRate ParityFrequency Finset Filter
open scoped Topology

noncomputable def correctedStart (n y : ℕ) : ℝ :=
  (2:ℝ)^n * (T^[n] y : ℝ) / 3^(oddCount (itinerary n y))

private theorem correctedStart_pos (n : ℕ) {y : ℕ} (yp : 0 < y) : 0 < correctedStart n y := by
  have : (0:ℝ) < T^[n] y := by exact_mod_cast iterate_pos n y yp
  unfold correctedStart
  positivity

theorem log_correctedStart (n : ℕ) {y : ℕ} (yp : 0 < y) :
    Real.log (correctedStart n y) =
      Real.log y + ∑ i ∈ range n, correction (T^[i] y) := by
  have pos : (0:ℝ) < T^[n] y := by exact_mod_cast iterate_pos n y yp
  rw [correctedStart, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) pos.ne', Real.log_pow, Real.log_pow, exact_log n y yp]
  ring

theorem correctedStart_mono {y : ℕ} (yp : 0 < y) : Monotone (fun n => correctedStart n y) := by
  intro m n h
  apply (Real.log_le_log_iff (correctedStart_pos m yp) (correctedStart_pos n yp)).1
  rw [log_correctedStart _ yp, log_correctedStart _ yp]
  exact add_le_add_right (sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun i _ _ => (correction_bounds _).1)) _

theorem start_le_corrected (n : ℕ) {y : ℕ} (yp : 0 < y) : y ≤ correctedStart n y := by
  simpa [correctedStart, itinerary, oddCount] using correctedStart_mono yp (Nat.zero_le n)

private theorem offset_with_even_count (w : List Branch) :
    offset w + 2^w.length ≤ 3^oddCount w * 2^(w.length-oddCount w) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have fits := Collatz.oddCount_le_length w
    cases b with
    | J =>
      simp only [offset, oddCount, List.length_cons]
      rw [show w.length+1-oddCount w = (w.length-oddCount w)+1 by omega, pow_succ, pow_succ]
      linarith only [ih]
    | K =>
      simp only [offset, oddCount, List.length_cons, Nat.add_sub_add_right, pow_succ]
      have one := Nat.le_mul_of_pos_right (3^oddCount w) (by positivity : 0 < 2^(w.length-oddCount w))
      linarith only [ih, one]

/-- A merger forces an ordinary positive segment ending in the narrow interval
`[3^h-2^h, 3^h)`. Its time `n` and its exact odd count record the original
ternary depth. The opening may vary without restriction. -/
theorem merger_forces_power_window {r v k : ℕ} (hr : 2 ≤ r) (hv : 1 ≤ v)
    (merger : Merger r v (r+k)) :
    ∃ y > 0, ∃ n h : ℕ, v ≤ n ∧ n+1 ≤ k-2 ∧ h ≤ r+1 ∧
      oddCount (itinerary n y) = v+h ∧ T^[n] y < 3^h ∧ 3^h ≤ T^[n] y + 2^h := by
  let l := k-2
  have delay := merger.delay hr
  obtain ⟨x, z, _, small, _, ternary, reset, hit⟩ := merger
  rw [show r+k=(l+r)+2 by dsimp [l]; omega] at hit
  obtain ⟨s, X, side, scale, _, run, meet⟩ := OpeningStabilization.checkpoint_opening_branch hr reset hit
  let U := T^[l] z
  let h := s + (r - oddCount (itinerary r U))
  have aligned : T^[r] U = T^[r] X := by
    rw [Nat.add_comm l r, Function.iterate_add_apply] at meet
    exact meet
  have ⟨lo, hi⟩ := scaled_run_suffix_interval (by positivity : 0 < 3^s) scale run aligned
  change 3^s*3^(r-oddCount (itinerary r U))*x ≤ U at lo
  change U < 3^s*3^(r-oddCount (itinerary r U))*(x+1) at hi
  rw [← pow_add] at lo hi
  change 3^h*x ≤ U at lo
  change U < 3^h*(x+1) at hi
  let D := U-3^h*x
  have atD : U=3^h*x+D := by dsimp [D]; omega
  have width : D < 3^h := by rw [Nat.mul_add, Nat.mul_one] at hi; omega
  obtain ⟨q, xq⟩ : 3^v ∣ x := ternary ▸ Valuation.pow_dvd
  have multiple : 3^h*x=3^(v+h)*q := by rw [xq, pow_add]; ring
  obtain ⟨p, w, y, split, proper, count, yp, _, path, ends⟩ :=
    CheckpointDepthBarrier.interval_inverse_suffix small (by omega : 0 < v+h) (follows_itinerary l z)
      (by rw [itinerary_length]; exact atD) width multiple
  have lengths := congrArg List.length split
  rw [itinerary_length, List.length_append] at lengths
  have longer : w.length+1 ≤ l := by have := List.length_pos_iff.mpr proper; omega
  have covers : v ≤ w.length := by have := Collatz.oddCount_le_length w; omega
  refine ⟨y,yp,w.length,h,covers,longer,by dsimp [h]; omega,
    by rwa [ParityShift.word_of_follows w y path],ends ▸ width,?_⟩
  rw [ends]
  let u := itinerary r U
  let b := oddCount u
  have len : u.length = r := itinerary_length ..
  have fits : b ≤ r := len ▸ Collatz.oddCount_le_length u
  have factor : 3^b*3^h = (3:ℕ)^(r+s) := by
    rw [← pow_add]; congr 1; change b+(s+(r-b))=r+s; omega
  have coeff := affine_certificate u U (follows_itinerary r U)
  have allOdd := shifted_odd_run run
  rw [len, aligned] at coeff
  rw [scale, Nat.mul_add, Nat.mul_one, coeff, ← Nat.mul_assoc, ← pow_add, ← factor] at allOdd
  change 3^b*U + offset u + 2^r = 3^b*3^h*(x+1) at allOdd
  rw [atD, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_add, Nat.mul_one] at allOdd
  have intercept : 3^b*D+(offset u+2^r) = 3^b*3^h := by omega
  have offsetBound := offset_with_even_count u
  rw [len] at offsetBound
  have total : offset u+2^r ≤ 3^b*2^h := offsetBound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))
  apply Nat.le_of_mul_le_mul_left (c := 3^b) _ (by positivity)
  rw [← intercept, Nat.mul_add]
  omega

/-- Every feasible excess bounds the corrected start of an ordinary positive
orbit for at least `v` steps. -/
theorem merger_forces_small_corrected_start {r v k : ℕ} (hr : 2 ≤ r) (hv : 1 ≤ v)
    (merger : Merger r v (r+k)) :
    ∃ y > 0, 2*(3:ℝ)^v*correctedStart v y < 2^(k-2) := by
  obtain ⟨y,yp,n,h,covers,longer,_,count,width,_⟩ := merger_forces_power_window hr hv merger
  have finalBound : 2*(3:ℝ)^v*correctedStart n y < 2^(k-2) := by
    rw [correctedStart, count, ← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).2
    exact_mod_cast (show 2*3^v*(2^n*T^[n] y) < 2^(k-2)*3^(v+h) from calc
      _ = 2^(n+1)*T^[n] y*3^v := by rw [pow_succ]; ring
      _ < 2^(n+1)*3^h*3^v := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_left width (by positivity)) (by positivity)
      _ ≤ 2^(k-2)*3^h*3^v := by gcongr
      _ = _ := by rw [pow_add]; ring)
  exact ⟨y, yp, (mul_le_mul_of_nonneg_left (correctedStart_mono yp covers) (by positivity)).trans_lt
    finalBound⟩

/-- A single finite set of division-free tests excludes a clock allowance
at every later ternary depth and at every opening. -/
theorem exclude_clocks_of_finite_test (Q n : ℕ)
    (test : ∀ y : ℕ, 0 < y → 2*y < Q →
      Q*3^oddCount (itinerary n y) ≤ 2*(2^n*T^[n] y)) :
    ∀ v ≥ n, 1 ≤ v → ∀ r ≥ 2, ∀ k, Merger r v (r+k) → Q*3^v < 2^(k-2) := by
  intro v later hv r hr k merger
  by_contra! near
  obtain ⟨y, yp, small⟩ := merger_forces_small_corrected_start hr hv merger
  have nearR : (2:ℝ)^(k-2) ≤ Q*3^v := by exact_mod_cast near
  have fit : 2*correctedStart v y < Q := by
    apply (mul_lt_mul_iff_left₀ (by positivity : (0:ℝ)<3^v)).1
    calc
      _ = 2*(3:ℝ)^v*correctedStart v y := by ring
      _ < _ := small.trans_le nearR
  have tiny : 2*y < Q := by
    exact_mod_cast (show 2*(y:ℝ) < Q by linarith [start_le_corrected v yp])
  have crossed : (Q:ℝ) ≤ 2*correctedStart n y := by
    rw [correctedStart, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast test y yp tiny
  exact fit.not_ge (crossed.trans (mul_le_mul_of_nonneg_left (correctedStart_mono yp later) (by norm_num)))

private theorem reciprocal_step {x : ℕ} (xp : 0 < x) :
    2/(x:ℝ) ≤ 8*correction x + 1/(T x:ℝ) := by
  have one : (1:ℝ) ≤ x := by exact_mod_cast xp
  have pos : (0:ℝ) < x := by linarith
  have next : (0:ℝ) < T x := by exact_mod_cast T_pos xp
  by_cases even : x%2=0
  · have step : 2*(T x:ℝ) = x := by exact_mod_cast two_mul_T_even even
    simp only [correction, ite_eq_left even, mul_zero, zero_add]
    apply (div_le_div_iff₀ pos next).2
    linarith
  · have logFloor : 1/(3*(x:ℝ)+1) ≤ correction x := by
      rw [correction, ite_eq_right even]
      have bound := Real.one_sub_inv_le_log_of_pos (by positivity : (0:ℝ)<1+1/(3*(x:ℝ)))
      calc
        _ = 1-(1+1/(3*(x:ℝ)))⁻¹ := by field_simp; ring
        _ ≤ _ := bound
    have cost : 2/(x:ℝ) ≤ 8*(1/(3*x+1)) := by
      rw [mul_one_div]
      apply (div_le_div_iff₀ pos (by positivity)).2
      linarith
    linarith only [cost, logFloor, one_div_nonneg.mpr next.le]

private theorem reciprocal_sum_le {y : ℕ} (yp : 0 < y) (n : ℕ) :
    (∑ i ∈ range n, 1/(T^[i] y:ℝ)) + 1/(y:ℝ) ≤
      8*(∑ i ∈ range n, correction (T^[i] y)) + 1/(T^[n] y:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, Function.iterate_succ_apply']
    have step := reciprocal_step (iterate_pos n y yp)
    rw [show (2:ℝ)/(T^[n] y:ℝ) = 1/(T^[n] y:ℝ) + 1/(T^[n] y:ℝ) by ring] at step
    linarith only [ih, step]

/-- For any positive orbit, bounded corrected starts are equivalent to a
finite sum of reciprocal orbit values, including the even inputs. -/
theorem bounded_correctedStart_iff_summable {y : ℕ} (yp : 0 < y) :
    BddAbove (Set.range (fun n => correctedStart n y)) ↔
      Summable (fun i : ℕ => 1/(T^[i] y:ℝ)) := by
  have logY := Real.log_natCast_nonneg y
  constructor
  · rintro ⟨B, upper⟩
    apply summable_of_sum_range_le (fun _ => by positivity) (c := 8*Real.log B+1)
    intro n
    have bound := Real.log_le_log (correctedStart_pos n yp) (upper (Set.mem_range_self n))
    rw [log_correctedStart n yp] at bound
    have inv_le := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (by exact_mod_cast iterate_pos n y yp : (1:ℝ) ≤ T^[n] y)
    have pos : 0 ≤ 1/(y:ℝ) := by positivity
    linarith only [reciprocal_sum_le yp n, inv_le, logY, bound, pos]
  · intro finite
    let total := ∑' i : ℕ, 1/(T^[i] y:ℝ)
    refine ⟨Real.exp (Real.log y + total), ?_⟩
    rintro _ ⟨n, rfl⟩
    apply (Real.log_le_iff_le_exp (correctedStart_pos n yp)).1
    rw [log_correctedStart n yp]
    apply add_le_add_right
    calc
      _ ≤ ∑ i ∈ range n, 1/(T^[i] y:ℝ) := sum_le_sum (fun i _ => (correction_bounds _).2)
      _ ≤ total := finite.sum_le_tsum _ (fun _ _ => by positivity)

theorem escape_of_summable {y : ℕ} (yp : 0 < y)
    (series : Summable (fun i : ℕ => 1/(T^[i] y:ℝ))) :
    Tendsto (fun i : ℕ => T^[i] y) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have tends := series.tendsto_atTop_zero
  filter_upwards [tends.eventually_lt_const (by positivity : (0:ℝ)<1/((b:ℝ)+1))] with i small
  by_contra! low
  have pos : (0:ℝ) < T^[i] y := by exact_mod_cast iterate_pos i y yp
  have high : (T^[i] y:ℝ) ≤ b+1 := by exact_mod_cast (by omega : T^[i] y ≤ b+1)
  exact small.not_ge (one_div_le_one_div_of_le pos high)

private theorem common_test {Q : ℕ}
    (cross : ∀ y : ℕ, 0 < y → 2*y < Q → ∃ n, (Q:ℝ) ≤ 2*correctedStart n y) :
    ∃ n : ℕ, ∀ y : ℕ, 0 < y → 2*y < Q →
      Q*3^oddCount (itinerary n y) ≤ 2*(2^n*T^[n] y) := by
  classical
  have times (i : Fin Q) : ∃ n, 0 < i.val → 2*i.val < Q → (Q:ℝ) ≤ 2*correctedStart n i.val := by
    by_cases use : 0 < i.val ∧ 2*i.val < Q
    · obtain ⟨n, h⟩ := cross _ use.1 use.2
      exact ⟨n, fun _ _ => h⟩
    · exact ⟨0, fun hp hq => (use ⟨hp,hq⟩).elim⟩
  choose time certify using times
  let N := univ.sup time
  refine ⟨N, fun y yp small => ?_⟩
  let i : Fin Q := ⟨y, by omega⟩
  have ready : time i ≤ N := le_sup (mem_univ i)
  have hr := (certify i yp small).trans
    (mul_le_mul_of_nonneg_left (correctedStart_mono yp ready) (by norm_num : (0:ℝ)≤2))
  change (Q:ℝ) ≤ 2*correctedStart N y at hr
  rw [correctedStart, ← mul_div_assoc, le_div_iff₀ (by positivity)] at hr
  exact_mod_cast hr

/-- The finite-test method succeeds at every allowance exactly when every
positive orbit has divergent reciprocal sum. -/
theorem all_allowances_test_iff :
    (∀ Q : ℕ, ∃ n : ℕ, ∀ y : ℕ, 0 < y → 2*y < Q →
      Q*3^oddCount (itinerary n y) ≤ 2*(2^n*T^[n] y)) ↔
    ∀ y : ℕ, 0 < y → ¬Summable (fun n : ℕ => 1/(T^[n] y:ℝ)) := by
  constructor
  · intro tests y yp series
    obtain ⟨B, bound⟩ := (bounded_correctedStart_iff_summable yp).2 series
    obtain ⟨Q, large⟩ := exists_nat_gt (max (2*B) (2*(y:ℝ)))
    have fits : 2*y < Q := by exact_mod_cast (le_max_right ..).trans_lt large
    obtain ⟨n, test⟩ := tests Q
    have covered : (Q:ℝ) ≤ 2*correctedStart n y := by
      rw [correctedStart, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      exact_mod_cast test y yp fits
    linarith [bound (Set.mem_range_self n), (le_max_left ..).trans_lt large]
  · intro divergent Q
    apply common_test
    intro y yp _
    by_contra! bounded
    apply divergent y yp ((bounded_correctedStart_iff_summable yp).1 ?_)
    refine ⟨(Q:ℝ)/2, ?_⟩
    rintro _ ⟨n,rfl⟩
    linarith [bounded n]

/-- If a fixed allowance succeeds at unbounded ternary depths, even with
the openings chosen anew each time, a single ordinary positive orbit below
`Q/2` escapes and has summable reciprocal values. -/
theorem escaping_orbit_of_cofinal_clocks (Q : ℕ)
    (often : ∀ N : ℕ, ∃ v ≥ N, ∃ r ≥ 2, ∃ k, Merger r v (r+k) ∧ 2^(k-2) ≤ Q*3^v) :
    ∃ y > 0, 2*y < Q ∧ Tendsto (fun i : ℕ => T^[i] y) atTop atTop ∧
      Summable (fun i : ℕ => 1/(T^[i] y:ℝ)) := by
  classical
  have obstruct : ∃ y > 0, 2*y < Q ∧ ∀ n, 2*correctedStart n y < (Q:ℝ) := by
    by_contra! no
    obtain ⟨n, test⟩ := common_test no
    obtain ⟨v, later, r, hr, k, merger, near⟩ := often (max n 1)
    exact near.not_gt (exclude_clocks_of_finite_test Q n test v ((le_max_left ..).trans later)
      ((le_max_right ..).trans later) r hr k merger)
  obtain ⟨y, yp, small, bounded⟩ := obstruct
  have bounds : BddAbove (Set.range (fun n => correctedStart n y)) := by
    refine ⟨(Q:ℝ)/2, ?_⟩
    rintro _ ⟨n, rfl⟩
    linarith [bounded n]
  have series := (bounded_correctedStart_iff_summable yp).1 bounds
  exact ⟨y, yp, small, escape_of_summable yp series, series⟩

/-- Each fixed allowance can be ruled out for all openings by finitely many
ordinary starts. This instance uses the integers from 1 through 15. -/
theorem allowance_thirty_two {r v k : ℕ} (hr : 2 ≤ r) (hv : 19 ≤ v)
    (merger : Merger r v (r+k)) : 32*3^v < 2^(k-2) := by
  have table : ∀ i : Fin 16, 0 < i.val →
      32*3^oddCount (itinerary 19 i.val) ≤ 2*(2^19*T^[19] i.val) := by decide
  exact exclude_clocks_of_finite_test 32 19 (fun y yp small => table ⟨y, by omega⟩ yp)
    v hv (by omega) r hr k merger

end Collatz.CheckpointInverseTree.ClockLowerEnvelope
