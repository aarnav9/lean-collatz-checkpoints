module

public import MergerProofs.ClockLowerEnvelope
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Density of ternary depths admitting a clock near the critical line

The opening and both starts may be chosen afresh at every ternary depth.
A merger within a fixed allowance gives a small positive orbit reaching
the interval from `3^h-2^h` to `3^h-1`. On any one such orbit the ratios
`2^n/3^v` of arbitrarily long witnesses approach one limit. Distinct depths
in a fixed length interval give ratios separated by a definite amount.

For every real B the depths v where any minimum m_r(v) is at most
v log₂(3) + B have zero upper Banach density. This means that their
proportion goes to zero in long intervals uniformly in the left endpoint.
If the openings are bounded, each fixed allowance has only finitely many
exceptions. Removing that last restriction for finiteness would follow
from excluding the recurring visits specified by
`escaping_power_visits_of_cofinal_depths`.
-/

namespace Collatz.CheckpointInverseTree.CriticalClockDensity

open CheckpointInverseTree ClockLowerEnvelope Finset Filter
open scoped Topology

/-- Some opening admits a clock within the multiplicative allowance `Q`. -/
def NearClock (Q v : ℕ) : Prop :=
  1 ≤ v ∧ ∃ r ≥ 2, ∃ k, Merger r v (r+k) ∧ 2^(k-2) ≤ Q*3^v

private noncomputable def ratio (n v : ℕ) : ℝ := (2:ℝ)^n / 3^v

private structure Window (Q y v n h : ℕ) : Prop where
  time : v ≤ n
  cap : 2*(2^n) ≤ Q*3^v
  odds : oddCount (itinerary n y) = v+h
  below : T^[n] y < 3^h
  above : 3^h ≤ T^[n] y + 2^h

private theorem window_of_merger {Q r v k : ℕ} (hr : 2 ≤ r) (hv : 1 ≤ v)
    (merger : Merger r v (r+k)) (near : 2^(k-2) ≤ Q*3^v) :
    ∃ y > 0, ∃ n h, h ≤ r+1 ∧ Window Q y v n h := by
  obtain ⟨y, yp, n, h, time, short, limit, odds, below, above⟩ :=
    merger_forces_power_window hr hv merger
  exact ⟨y, yp, n, h, limit, time, (by simpa [pow_succ, Nat.mul_comm] using
    (Nat.pow_le_pow_right (by decide : 0 < 2) short).trans near), odds, below, above⟩

private theorem Window.ratio_bound {Q y v n h : ℕ} (w : Window Q y v n h) :
    2*ratio n v ≤ Q := by
  rw [ratio, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact_mod_cast w.cap

private theorem Window.corrected {Q y v n h : ℕ} (w : Window Q y v n h) :
    correctedStart n y = ratio n v * ((T^[n] y:ℝ)/3^h) := by
  rw [correctedStart, w.odds, pow_add, ratio]
  ring

private theorem Window.bounds {Q y v n h : ℕ} (w : Window Q y v n h) :
    correctedStart n y < ratio n v ∧
      ratio n v - correctedStart n y ≤ Q*((2:ℝ)/3)^h := by
  have below : (T^[n] y:ℝ) < 3^h := by exact_mod_cast w.below
  have above : (3:ℝ)^h ≤ T^[n] y+2^h := by exact_mod_cast w.above
  have pos : 0 < ratio n v := by unfold ratio; positivity
  have cap : ratio n v ≤ Q := by linarith [w.ratio_bound]
  rw [w.corrected]
  constructor
  · exact mul_lt_of_lt_one_right pos ((div_lt_one (by positivity)).2 below)
  · rw [div_pow, ← mul_div_assoc (Q:ℝ), le_div_iff₀ (by positivity)]
    have est := mul_le_mul_of_nonneg_left above pos.le
    have budget := mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ (2:ℝ)^h)
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ (by positivity)]
    linarith

private theorem Window.small_start {Q y v n h : ℕ} (w : Window Q y v n h) (yp : 0 < y) :
    2*y < Q := by
  exact_mod_cast (show 2*(y:ℝ) < Q by
    linarith [start_le_corrected n yp, w.bounds.1, w.ratio_bound])

/-- If the corrected start stays bounded, the orbit tends to infinity.
Consequently witnesses eventually have large h, making the relative width
(2/3)^h negligible. An unbounded corrected start eventually exceeds Q. -/
private theorem ratio_limit_on_windows (Q : ℕ) {y : ℕ} (yp : 0 < y) :
    ∃ L : ℝ, ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ v ≥ N, ∀ n h, Window Q y v n h →
      |ratio n v - L| < ε := by
  by_cases bound : BddAbove (Set.range (fun n => correctedStart n y))
  · let L := ⨆ n, correctedStart n y
    have limit : Tendsto (fun n => correctedStart n y) atTop (𝓝 L) :=
      tendsto_atTop_ciSup (correctedStart_mono yp) bound
    have escape := escape_of_summable yp ((bounded_correctedStart_iff_summable yp).1 bound)
    refine ⟨L, fun ε ep => ?_⟩
    obtain ⟨N, close⟩ := Metric.tendsto_atTop.mp limit (ε/2) (by positivity)
    have decay : Tendsto (fun j : ℕ => (Q:ℝ)*(2/3:ℝ)^j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3)
        (by norm_num : (2/3:ℝ)<1)).const_mul (Q:ℝ)
    obtain ⟨H, tiny⟩ := eventually_atTop.1 (decay.eventually_lt_const (by positivity : (0:ℝ)<ε/2))
    obtain ⟨M, high⟩ := eventually_atTop.1 ((tendsto_atTop.1 escape) (3^H))
    refine ⟨max N M, fun v later n h w => ?_⟩
    have largeH : H ≤ h := by
      by_contra! short
      exact (high n ((le_max_right ..).trans (later.trans w.time))).not_gt
        (w.below.trans_le (Nat.pow_le_pow_right (by decide) short.le))
    have err := (w.bounds.2).trans_lt (tiny h largeH)
    have approx := close n ((le_max_left ..).trans (later.trans w.time))
    rw [Real.dist_eq] at approx
    calc
      _ ≤ |ratio n v-correctedStart n y| + |correctedStart n y-L| := abs_sub_le ..
      _ < ε := by rw [abs_of_pos (sub_pos.2 w.bounds.1)]; linarith
  · obtain ⟨N, crossed⟩ : ∃ n, (Q:ℝ) < correctedStart n y := by
      by_contra! cap
      exact bound ⟨Q, by rintro _ ⟨n,rfl⟩; exact cap n⟩
    refine ⟨0, fun _ _ => ⟨N, fun v later n h w => ?_⟩⟩
    have past := crossed.trans_le (correctedStart_mono yp (later.trans w.time))
    have nonneg : (0:ℝ) ≤ Q := by positivity
    linarith [w.ratio_bound, w.bounds.1]

private theorem distinct_powers (a d : ℕ) (dp : 0 < d) : (2:ℕ)^a ≠ 3^d := by
  intro eqn
  have dvd : 3 ∣ (2:ℕ)^a := eqn ▸ dvd_pow_self 3 dp.ne'
  exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dvd)

/-- Two possible ratios at depths separated by d occupy distinct dyadic
positions, even when their witness times are chosen independently. -/
private theorem ratio_separation {n m v d : ℕ} (dp : 0 < d) (one : 1 ≤ ratio n v) :
    1 ≤ (3:ℝ)^d * |ratio m (v+d) - ratio n v| := by
  have factor : (3:ℝ)^d * ratio m (v+d) = ratio m v := by
    unfold ratio; rw [pow_add]; field_simp
  have absScale (x : ℝ) : (3:ℝ)^d * |x| = |3^d*x| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (3:ℝ)^d)]
  rw [absScale, mul_sub, factor]
  by_cases le : n ≤ m
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le
    have scale : ratio (n+a) v = (2:ℝ)^a*ratio n v := by unfold ratio; rw [pow_add]; ring
    have gap : 1 ≤ |(2:ℝ)^a-3^d| := by
      rcases lt_or_gt_of_ne (distinct_powers a d dp) with low | high
      · have x : (2:ℝ)^a+1 ≤ 3^d := by exact_mod_cast low
        exact (by linarith : (1:ℝ) ≤ -((2:ℝ)^a-3^d)).trans (neg_le_abs _)
      · have x : (3:ℝ)^d+1 ≤ 2^a := by exact_mod_cast high
        exact (by linarith : (1:ℝ) ≤ (2:ℝ)^a-3^d).trans (le_abs_self _)
    rw [scale, ← sub_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ ratio n v)]
    exact one_le_mul_of_one_le_of_one_le gap one
  · have order : ratio m v ≤ ratio n v := div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega : m ≤ n)) (by positivity)
    have two : 2 ≤ (3:ℝ)^d := (by norm_num : (2:ℝ) ≤ 3^1).trans
      (pow_le_pow_right₀ (by norm_num) dp)
    have wide := mul_le_mul_of_nonneg_right two (by linarith : 0 ≤ ratio n v)
    exact (by linarith : (1:ℝ) ≤ -(ratio m v-3^d*ratio n v)).trans (neg_le_abs _)

private theorem separated_windows (Q M : ℕ) {y : ℕ} (yp : 0 < y) :
    ∃ N, ∀ v ≥ N, ∀ u > v, u ≤ v+M →
      (∃ n h, Window Q y v n h) → (∃ m j, Window Q y u m j) → False := by
  obtain ⟨L, limit⟩ := ratio_limit_on_windows Q yp
  let ε : ℝ := 1/(4*3^M)
  obtain ⟨N, near⟩ := limit ε (by dsimp [ε]; positivity)
  refine ⟨N, fun v hv u vu distBound ⟨n,h,w⟩ ⟨m,j,w'⟩ => ?_⟩
  let d := u-v
  have dp : 0 < d := by dsimp [d]; omega
  have size : d ≤ M := by dsimp [d]; omega
  have vu' : v+d = u := by dsimp [d]; omega
  have base : 1 ≤ ratio n v := (show (1:ℝ) ≤ y by exact_mod_cast yp).trans
    ((start_le_corrected n yp).trans w.bounds.1.le)
  have apart := ratio_separation (m := m) dp base
  rw [vu'] at apart
  have close : |ratio m u-ratio n v| < 2*ε := calc
    _ ≤ |ratio m u-L| + |L-ratio n v| := abs_sub_le ..
    _ < 2*ε := by rw [abs_sub_comm L]; linarith [near _ (hv.trans vu.le) m j w', near _ hv n h w]
  have scaled := mul_lt_mul_of_pos_left close (by positivity : 0 < (3:ℝ)^M)
  have below := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) size)
    (abs_nonneg (ratio m u-ratio n v))
  have norm : (3:ℝ)^M*(2*ε) = 1/2 := by dsimp [ε]; field_simp; ring
  linarith only [apart, below, scaled, norm]

/-- Depths in a half-open interval with at least one near-critical opening. -/
noncomputable def criticalDepths (Q a m : ℕ) : Finset ℕ := by
  classical exact (Ico a (a+m)).filter (NearClock Q)

private theorem criticalDepths_mem {Q a m v : ℕ} :
    v ∈ criticalDepths Q a m ↔ (a ≤ v ∧ v < a+m) ∧ NearClock Q v := by
  classical simp [criticalDepths]

/-- For each fixed window length M, every sufficiently late M-window has
at most floor((Q-1)/2) exceptional depths, uniformly over all openings. -/
theorem critical_block_card (Q M : ℕ) :
    ∃ V, ∀ a ≥ V, (criticalDepths Q a M).card ≤ (Q-1)/2 := by
  classical
  have times (i : Fin Q) : ∃ N, 0 < i.val → ∀ v ≥ N, ∀ u > v, u ≤ v+M →
      (∃ n h, Window Q i.val v n h) → (∃ m j, Window Q i.val u m j) → False := by
    by_cases pos : 0 < i.val
    · obtain ⟨N, h⟩ := separated_windows Q M pos
      exact ⟨N, fun _ => h⟩
    · exact ⟨0, fun hp => (pos hp).elim⟩
  choose time separate using times
  let V := univ.sup time
  refine ⟨V, fun a large => ?_⟩
  let S := criticalDepths Q a M
  let B := Icc 1 ((Q-1)/2)
  have label : ∀ v ∈ S, ∃ y ∈ B, ∃ n h, Window Q y v n h := by
    intro v member
    obtain ⟨hv,r,hr,k,merger,near⟩ := (criticalDepths_mem.1 member).2
    obtain ⟨y,yp,n,h,_,w⟩ := window_of_merger hr hv merger near
    have small := w.small_start yp
    exact ⟨y, mem_Icc.2 ⟨yp,by omega⟩, n,h,w⟩
  choose! src src_mem witness using label
  have different {v u : ℕ} (vs : v ∈ S) (us : u ∈ S) (lt : v < u) (same : src v = src u) : False := by
    obtain ⟨n,h,w⟩ := witness v vs
    obtain ⟨m,j,w'⟩ := witness u us
    have pos := (mem_Icc.1 (src_mem v vs)).1
    have small := w.small_start pos
    let i : Fin Q := ⟨src v, by omega⟩
    have ready : time i ≤ V := le_sup (mem_univ i)
    have vloc := (criticalDepths_mem.1 vs).1
    have uloc := (criticalDepths_mem.1 us).1
    exact separate i pos v (ready.trans (large.trans vloc.1)) u lt (by omega)
      ⟨n,h,w⟩ ⟨m,j,by change Window Q (src v) u m j; rwa [same]⟩
  calc
    _ ≤ B.card := card_le_card_of_injOn src src_mem (by
      intro v vs u us same
      rcases lt_trichotomy v u with h | eq | h
      · exact (different vs us h same).elim
      · exact eq
      · exact (different us vs h same.symm).elim)
    _ = _ := by simp [B]

private theorem card_split (Q a b m : ℕ) :
    (criticalDepths Q a (b+m)).card ≤
      (criticalDepths Q a b).card + (criticalDepths Q (a+b) m).card := by
  classical
  refine (card_le_card (t := criticalDepths Q a b ∪ criticalDepths Q (a+b) m) ?_).trans
    (card_union_le ..)
  intro v member
  obtain ⟨⟨lo,hi⟩,near⟩ := criticalDepths_mem.1 member
  by_cases left : v < a+b
  · exact mem_union_left _ (criticalDepths_mem.2 ⟨⟨lo,left⟩,near⟩)
  · exact mem_union_right _ (criticalDepths_mem.2 ⟨⟨by omega,by omega⟩,near⟩)

private theorem card_le_length (Q a m : ℕ) : (criticalDepths Q a m).card ≤ m := by
  classical
  simpa [criticalDepths] using (card_filter_le (Ico a (a+m)) (NearClock Q))

private theorem affine_count (Q D : ℕ) :
    ∃ C, ∀ a m, D*(criticalDepths Q a m).card ≤ m+C := by
  let K := (Q-1)/2
  let M := D*K+1
  obtain ⟨V, late⟩ := critical_block_card Q M
  have tail (m a : ℕ) (large : V ≤ a) :
      D*(criticalDepths Q a m).card ≤ m+D*M := by
    induction m using Nat.strong_induction_on generalizing a with
    | ind m ih =>
      by_cases short : m < M
      · exact (Nat.mul_le_mul_left D ((card_le_length ..).trans short.le)).trans (Nat.le_add_left ..)
      · have len : M+(m-M)=m := by omega
        have shorter : m-M < m := by dsimp [M] at *; omega
        have split := Nat.mul_le_mul_left D (card_split Q a M (m-M))
        rw [len, Nat.mul_add] at split
        have cost := Nat.mul_le_mul_left D (late a large)
        have rest := ih (m-M) shorter (a+M) (by omega)
        change _ ≤ D*K at cost
        have cover : D*K ≤ M := by dsimp [M]; omega
        omega
  refine ⟨D*V+D*M, fun a m => ?_⟩
  have incl : criticalDepths Q a m ⊆ criticalDepths Q a (V+m) := by
    intro v member
    obtain ⟨⟨lo,hi⟩,near⟩ := criticalDepths_mem.1 member
    exact criticalDepths_mem.2 ⟨⟨lo,by omega⟩,near⟩
  have cut := Nat.mul_le_mul_left D ((card_le_card incl).trans (card_split Q a V m))
  rw [Nat.mul_add] at cut
  have first := Nat.mul_le_mul_left D (card_le_length Q a V)
  have last := tail m (a+V) (by omega)
  omega

/-- Zero upper Banach density, in integer form. For any chosen reciprocal
density D, every sufficiently long interval, at every location, contains
strictly fewer than length / D near-critical depths when D is positive. -/
theorem critical_clocks_upper_banach_density_zero (Q D : ℕ) :
    ∃ W > 0, ∀ a m : ℕ, W ≤ m → D*(criticalDepths Q a m).card < m := by
  obtain ⟨C, count⟩ := affine_count Q (2*D)
  refine ⟨C+1,by omega,fun a m large => ?_⟩
  have bound := count a m
  rw [Nat.mul_assoc] at bound
  omega

/-- Ternary depths where some opening minimum lies at most B above the
logarithmic line. Both the opening and the two merger starts can vary. -/
noncomputable def smallExcessDepths (B : ℝ) (a m : ℕ) : Finset ℕ := by
  classical exact (Ico a (a+m)).filter (fun v => 1 ≤ v ∧ ∃ r, ∃ hr : 2 ≤ r,
    (minExcess r v hr : ℝ) ≤ (Real.log 3 / Real.log 2)*v+B)

/-- For every real additive allowance, the exceptional depths for the
minimum over all openings have upper Banach density zero. -/
theorem minimum_gap_upper_banach_density_zero (B : ℝ) (D : ℕ) :
    ∃ W > 0, ∀ a m : ℕ, W ≤ m → D*(smallExcessDepths B a m).card < m := by
  classical
  obtain ⟨b, bigger⟩ := exists_nat_gt B
  obtain ⟨W,wp,bound⟩ := critical_clocks_upper_banach_density_zero (2^b) D
  refine ⟨W,wp,fun a m long => ?_⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_left D (card_le_card ?_)) (bound a m long)
  intro v member
  obtain ⟨loc,hv,r,hr,small⟩ := mem_filter.1 (by simpa only [smallExcessDepths] using member)
  let k := minExcess r v hr
  have logTwo := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have coeff : ((Real.log 3/Real.log 2)*(v:ℝ))*Real.log 2 = (v:ℝ)*Real.log 3 := by
    field_simp [logTwo.ne']
  have power : (2:ℝ)^k ≤ 2^b*3^v := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    have scaled := mul_le_mul_of_nonneg_right small logTwo.le
    have offset := mul_le_mul_of_nonneg_right bigger.le logTwo.le
    change (k:ℝ)*_ ≤ _ at scaled
    rw [add_mul, coeff] at scaled
    linarith
  have natPower : (2:ℕ)^k ≤ 2^b*3^v := by exact_mod_cast power
  exact criticalDepths_mem.2 ⟨mem_Ico.1 loc,hv,r,hr,k,(minExcess_spec r v hr).1,
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le k 2)).trans natPower⟩

/-- For every bounded range of openings the exceptional depths are finite. -/
theorem bounded_openings_eventually (Q R : ℕ) :
    ∃ V, ∀ v ≥ V, 1 ≤ v → ∀ r ≥ 2, r ≤ R → ∀ k, Merger r v (r+k) → Q*3^v < 2^(k-2) := by
  classical
  have times (i : Fin Q) : ∃ N, 0 < i.val → ∀ v ≥ N, ∀ n h, h ≤ R+1 →
      Window Q i.val v n h → False := by
    by_cases yp : 0 < i.val
    · by_cases bounded : BddAbove (Set.range (fun n => correctedStart n i.val))
      · have escape := escape_of_summable yp ((bounded_correctedStart_iff_summable yp).1 bounded)
        obtain ⟨N, large⟩ := eventually_atTop.1 ((tendsto_atTop.1 escape) (3^(R+1)))
        refine ⟨N, fun _ v hv n h small w => ?_⟩
        exact (large n (hv.trans w.time)).not_gt (w.below.trans_le (Nat.pow_le_pow_right (by decide) small))
      · obtain ⟨N, high⟩ : ∃ n, (Q:ℝ) < correctedStart n i.val := by
          by_contra! cap
          exact bounded ⟨Q, by rintro _ ⟨n,rfl⟩; exact cap n⟩
        refine ⟨N, fun _ v large n h _ w => ?_⟩
        have past := high.trans_le (correctedStart_mono yp (large.trans w.time))
        linarith [w.bounds.1, w.ratio_bound, Nat.cast_nonneg (α := ℝ) Q]
    · exact ⟨0, fun pos => (yp pos).elim⟩
  choose time no using times
  let V := univ.sup time
  refine ⟨V, fun v late hv r hr opening k merger => ?_⟩
  by_contra! near
  obtain ⟨y,yp,n,h,small,w⟩ := window_of_merger hr hv merger near
  have ySmall := w.small_start yp
  let i : Fin Q := ⟨y,by omega⟩
  have ready : time i ≤ V := le_sup (mem_univ i)
  exact no i yp v (ready.trans late) n h (by omega) w

/-- Infinitely many exceptional depths require a single escaping positive
orbit with summable reciprocals entering the power windows with unbounded
exponents. The count and binary bound apply at each of those visits. -/
theorem escaping_power_visits_of_cofinal_depths (Q : ℕ)
    (often : ∀ N : ℕ, ∃ v ≥ N, NearClock Q v) :
    ∃ y > 0, 2*y < Q ∧ Tendsto (fun n : ℕ => T^[n] y) atTop atTop ∧
      Summable (fun n : ℕ => 1/(T^[n] y:ℝ)) ∧
      ∀ B : ℕ, ∃ v ≥ B, ∃ n ≥ v, ∃ h ≥ B,
        oddCount (itinerary n y) = v+h ∧ 2*2^n ≤ Q*3^v ∧
          T^[n] y < 3^h ∧ 3^h ≤ T^[n] y+2^h := by
  classical
  have fixed : ∃ y > 0, 2*y < Q ∧ ∀ N : ℕ, ∃ v ≥ N, ∃ n h, Window Q y v n h := by
    by_contra none
    have times (i : Fin Q) : ∃ N, 0 < i.val → 2*i.val < Q →
        ∀ v ≥ N, ∀ n h, ¬Window Q i.val v n h := by
      by_cases use : 0 < i.val ∧ 2*i.val < Q
      · have cutoff : ∃ N, ∀ v ≥ N, ∀ n h, ¬Window Q i.val v n h := by
          by_contra! recurs
          exact none ⟨i.val,use.1,use.2,recurs⟩
        exact ⟨cutoff.choose, fun _ _ => cutoff.choose_spec⟩
      · exact ⟨0, fun p q => (use ⟨p,q⟩).elim⟩
    choose time no using times
    let V := univ.sup time
    obtain ⟨v,late,hv,r,hr,k,merger,near⟩ := often V
    obtain ⟨y,yp,n,h,_,w⟩ := window_of_merger hr hv merger near
    have small := w.small_start yp
    let i : Fin Q := ⟨y,by omega⟩
    have ready : time i ≤ V := le_sup (mem_univ i)
    exact no i yp small v (ready.trans late) n h w
  obtain ⟨y,yp,small,freq⟩ := fixed
  have bound : BddAbove (Set.range (fun n => correctedStart n y)) := by
    refine ⟨(Q:ℝ), ?_⟩
    rintro _ ⟨N,rfl⟩
    obtain ⟨v,late,n,h,w⟩ := freq N
    have earlier := correctedStart_mono yp (late.trans w.time)
    linarith [w.bounds.1, w.ratio_bound, Nat.cast_nonneg (α := ℝ) Q]
  have series := (bounded_correctedStart_iff_summable yp).1 bound
  have escape := escape_of_summable yp series
  refine ⟨y,yp,small,escape,series,fun B => ?_⟩
  obtain ⟨M,high⟩ := eventually_atTop.1 ((tendsto_atTop.1 escape) (3^B))
  obtain ⟨v,late,n,h,w⟩ := freq (max B M)
  have highH : B ≤ h := by
    by_contra! short
    exact (high n ((le_max_right ..).trans (late.trans w.time))).not_gt
      (w.below.trans_le (Nat.pow_le_pow_right (by decide) short.le))
  exact ⟨v,(le_max_left ..).trans late,n,w.time,h,highH,w.odds,w.cap,w.below,w.above⟩

end Collatz.CheckpointInverseTree.CriticalClockDensity
