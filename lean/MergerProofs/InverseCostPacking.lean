module

public import MergerProofs.InverseTree
public import ResiduePressure.ParityWords

@[expose] public section

/-! Count the depths at which a path to 1 can have nearly critical affine cost. -/

namespace Collatz.InverseCostPacking

open CheckpointInverseTree Finset

/-- Count odd steps only up to the first arrival at 1. The value on an orbit
which never reaches 1 is immaterial to the counting argument. -/
noncomputable def firstOdds (y : ℕ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, T^[n] y = 1 then oddCount (itinerary (Nat.find h) y) else 0

private theorem odds_add (a b y : ℕ) :
    oddCount (itinerary (a+b) y) =
      oddCount (itinerary a y) + oddCount (itinerary b (T^[a] y)) := by
  let u := itinerary a y
  let w := itinerary b (T^[a] y)
  have path : Follows (u++w) y := (follows_append _ _ _).mpr
    ⟨follows_itinerary _ _, by simpa [u,w,itinerary_length] using follows_itinerary b (T^[a] y)⟩
  have eq := ParityShift.word_of_follows _ _ path
  have len : (u++w).length = a+b := by simp [u,w,itinerary_length]
  rw [len] at eq
  rw [eq, TernaryTransport.oddCount_append]

private theorem laps (t : ℕ) :
    T^[2*t] 1 = 1 ∧ oddCount (itinerary (2*t) 1) = t := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [Nat.mul_succ, odds_add, Nat.add_comm (2*t) 2, Function.iterate_add_apply]
    rw [ih.1, ih.2]
    exact ⟨rfl,rfl⟩

private theorem laps_of_return {n : ℕ} (h : T^[n] 1 = 1) :
    ∃ t, n = 2*t ∧ oddCount (itinerary n 1) = t := by
  let t := n/2
  have split : n = 2*t ∨ n = 2*t+1 := by dsimp [t]; omega
  rcases split with eq | eq
  · exact ⟨t, eq, eq ▸ (laps t).2⟩
  · rw [eq, Function.iterate_succ_apply', (laps t).1] at h
    exact absurd h (by decide)

/-- Every near-critical depth is the sum of a first-arrival depth and a lap count.
Each extra lap reduces the admissible starting interval by the factor 3/4. -/
theorem witness_of_budget {v Q : ℕ} (budget : 2^(v+inverseHalvings v) ≤ Q*3^v) :
    ∃ t y : ℕ, t ≤ v ∧ 0 < y ∧ y*4^t ≤ Q*3^t ∧ v = firstOdds y+t := by
  classical
  obtain ⟨w, y, positive, path, ends, count, length⟩ := minimum_seed v
  have hit : ∃ n : ℕ, T^[n] y = 1 := ⟨w.length, ends⟩
  let j := Nat.find hit
  have first : T^[j] y = 1 := Nat.find_spec hit
  have short : j ≤ w.length := Nat.find_min' hit ends
  let rest := w.length-j
  have len : w.length = j+rest := by dsimp [rest]; omega
  have atOne : T^[rest] 1 = 1 := by
    rw [len, Nat.add_comm j rest, Function.iterate_add_apply, first] at ends
    exact ends
  obtain ⟨t, tailLength, tailOdds⟩ := laps_of_return atOne
  have base : firstOdds y = oddCount (itinerary j y) := by simp [firstOdds,hit,j]
  have split : v = firstOdds y+t := by
    rw [← count, ← ParityShift.word_of_follows _ _ path, len, odds_add, first, tailOdds, base]
  have aff := affine_certificate _ y (follows_itinerary j y)
  rw [itinerary_length, first, Nat.mul_one, ← base] at aff
  have cap : 3^(firstOdds y) * y ≤ 2^j := by omega
  have full : 2^w.length ≤ Q*3^v := (Nat.pow_le_pow_right (by decide) length).trans budget
  rw [len,tailLength,pow_add,pow_mul,split,pow_add] at full
  refine ⟨t, y, by omega, positive, ?_, split⟩
  suffices h : 3^(firstOdds y)*(y*4^t) ≤ 3^(firstOdds y)*(Q*3^t) from
    Nat.le_of_mul_le_mul_left h (by positivity)
  calc
    3^(firstOdds y) * (y*4^t) = (3^(firstOdds y)*y)*4^t := (Nat.mul_assoc ..).symm
    _ ≤ 2^j*4^t := Nat.mul_le_mul_right _ cap
    _ ≤ 3^(firstOdds y)*(Q*3^t) := by simpa [mul_left_comm, mul_assoc] using full

private theorem geometric_count (Q n : ℕ) :
    ∑ t ∈ range n, Q*3^t/4^t ≤ 4*Q := by
  have sum_id : ∀ k : ℕ, (∑ t ∈ range k, (Q:ℝ)*(3/4:ℝ)^t) =
      4*Q*(1-(3/4:ℝ)^k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring
  have term (t : ℕ) : ((Q*3^t/4^t : ℕ):ℝ) ≤ (Q:ℝ)*(3/4:ℝ)^t := by
    calc
      _ ≤ ((Q*3^t:ℕ):ℝ) / ((4^t:ℕ):ℝ) := Nat.cast_div_le
      _ = _ := by push_cast; rw [div_pow]; ring
  have realBound : ((∑ t ∈ range n, Q*3^t/4^t : ℕ):ℝ) ≤ 4*(Q:ℝ) := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ t ∈ range n, (Q:ℝ)*(3/4:ℝ)^t := sum_le_sum (fun t _ => term t)
      _ = _ := sum_id n
      _ ≤ _ := by nlinarith only [show 0 ≤ (Q:ℝ)*(3/4:ℝ)^n by positivity]
  exact_mod_cast realBound

/-- Among all depths below any cutoff, at most 4Q have affine cost ratio at most Q.
The right-hand side is independent of the cutoff. -/
theorem near_critical_depth_count (Q N : ℕ) :
    ((range N).filter (fun v => 2^(v+inverseHalvings v) ≤ Q*3^v)).card ≤ 4*Q := by
  classical
  let row (t : ℕ) := (Icc 1 (Q*3^t/4^t)).image (fun y => firstOdds y+t)
  have cover : (range N).filter (fun v => 2^(v+inverseHalvings v) ≤ Q*3^v)
      ⊆ (range N).biUnion row := by
    intro v hv
    obtain ⟨inside,budget⟩ := mem_filter.mp hv
    obtain ⟨t,y,ht,hy,cap,rfl⟩ := witness_of_budget budget
    apply mem_biUnion.mpr
    refine ⟨t, mem_range.mpr (lt_of_le_of_lt ht (mem_range.mp inside)), ?_⟩
    exact mem_image.mpr ⟨y, mem_Icc.mpr ⟨hy,(Nat.le_div_iff_mul_le (by positivity)).mpr cap⟩, rfl⟩
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ t ∈ range N, (row t).card := card_biUnion_le
    _ ≤ ∑ t ∈ range N, Q*3^t/4^t := by
      apply sum_le_sum
      intro t _
      exact card_image_le.trans (by simp)
    _ ≤ _ := geometric_count Q N

/-- The same budget bounds the number of near-critical depths over the whole tree. -/
theorem finite_near_critical (Q : ℕ) :
    {v : ℕ | 2^(v+inverseHalvings v) ≤ Q*3^v}.Finite := by
  classical
  by_contra hi
  obtain ⟨s,sub,size⟩ := Set.Infinite.exists_subset_card_eq hi (4*Q+1)
  let N := s.sup id + 1
  have within : s ⊆ (range N).filter (fun v => 2^(v+inverseHalvings v) ≤ Q*3^v) := by
    intro v hv
    have le : v ≤ s.sup id := le_sup (f := id) hv
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [N]; omega),sub hv⟩
  have bound := (card_le_card within).trans (near_critical_depth_count Q N)
  omega

noncomputable def evenSlope : ℝ := Real.log (3/2) / Real.log 2

private theorem log_ratio (v : ℕ) :
    Real.log ((2:ℝ)^(v+inverseHalvings v)/3^v) =
      Real.log 2 * ((inverseHalvings v:ℝ) - evenSlope*v) := by
  have logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    evenSlope, Real.log_div (by norm_num) (by norm_num)]
  push_cast
  field_simp
  ring

/-- At every sufficiently large depth the minimum exceeds its critical affine
line by more than any prescribed additive constant. -/
theorem eventual_inverse_overhead (b : ℝ) :
    ∀ᶠ v : ℕ in Filter.atTop, evenSlope*v+b < (inverseHalvings v:ℝ) := by
  obtain ⟨Q,hQ⟩ := exists_nat_ge (Real.exp (Real.log 2*b))
  obtain ⟨M,hM⟩ := (finite_near_critical Q).bddAbove
  apply Filter.eventually_atTop.mpr
  refine ⟨M+1, fun v hv => ?_⟩
  have large : Q*3^v < 2^(v+inverseHalvings v) := by
    by_contra! small
    have := hM (show v ∈ {n : ℕ | 2^(n+inverseHalvings n) ≤ Q*3^n} from small)
    omega
  have qbound : (Q:ℝ) < (2:ℝ)^(v+inverseHalvings v)/3^v := by
    apply (lt_div_iff₀ (by positivity)).mpr
    exact_mod_cast large
  have logged := Real.log_lt_log (Real.exp_pos _) (hQ.trans_lt qbound)
  rw [Real.log_exp, log_ratio] at logged
  have lt := (mul_lt_mul_iff_right₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp logged
  linarith

/-- Even fixing opening depth two, there is no bounded additive overhead
at the merger slope log₂ 3. -/
theorem eventual_depth_two_merger_overhead (b : ℝ) :
    ∀ᶠ v : ℕ in Filter.atTop,
      Real.log 3 / Real.log 2 * v + b < (minExcess 2 v le_rfl:ℝ) := by
  have g := depthScale_pos
  have scale : depthScale*evenSlope = Real.log 3 / Real.log 2 := by
    unfold depthScale evenSlope
    have h : Real.log (3/2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  filter_upwards [eventual_inverse_overhead ((b-2)/depthScale+4),
    Filter.eventually_ge_atTop (1:ℕ)] with v h hv
  have cut : (inverseHalvings v:ℝ) ≤ ((inverseHalvings v-4:ℕ):ℝ)+4 := by
    exact_mod_cast (show inverseHalvings v ≤ (inverseHalvings v-4)+4 by omega)
  have shift : depthScale*((b-2)/depthScale+4) = b-2+4*depthScale := by
    field_simp
  have lower := mul_lt_mul_of_pos_left h g
  rw [mul_add, ← mul_assoc depthScale evenSlope _, scale, shift] at lower
  linarith only [lower, depth_two_lower v hv, mul_le_mul_of_nonneg_left cut g.le]

/-- Distinct first-arrival odd counts from starts below X. Nonterminating starts
contribute only the value zero, by the convention in firstOdds. -/
noncomputable def depths (X : ℕ) : Finset ℕ := (range X).image firstOdds

private theorem firstOdds_split (m y : ℕ) :
    firstOdds y ≤ m ∨
      firstOdds y = oddCount (itinerary m y) + firstOdds (T^[m] y) := by
  classical
  by_cases hit : ∃ n : ℕ, T^[n] y = 1
  · let j := Nat.find hit
    have first : T^[j] y = 1 := Nat.find_spec hit
    have val : firstOdds y = oddCount (itinerary j y) := by simp [firstOdds,hit,j]
    by_cases early : j ≤ m
    · left
      have count := Collatz.oddCount_le_length (itinerary j y)
      rw [itinerary_length] at count
      omega
    · right
      have split : j = m+(j-m) := by omega
      have tail : T^[j-m] (T^[m] y) = 1 := by
        rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : m ≤ j)]
      have hit' : ∃ n : ℕ, T^[n] (T^[m] y) = 1 := ⟨_,tail⟩
      have last := Nat.find_spec hit'
      rw [← Function.iterate_add_apply] at last
      have low : j ≤ Nat.find hit'+m := Nat.find_min' hit last
      have high := Nat.find_min' hit' tail
      have equal : Nat.find hit' = j-m := by omega
      rw [val,split,odds_add]
      simp [firstOdds,hit',equal]
  · left
    simp [firstOdds,hit]

theorem depths_mono : Monotone depths := by
  intro x y leq
  exact image_subset_image (range_mono leq)

/-- Keep the individual odd counts: a prefix of weight j lands below 3^j.
The smaller scales can therefore be summed geometrically. -/
theorem first_depth_by_weight (m k : ℕ) :
    (depths (2^m)).card ≤ m+1 +
      (∑ j ∈ range ((min m k)+1), (depths (3^j)).card) +
      ((range (2^m)).filter (fun y => k < oddCount (itinerary m y))).card := by
  classical
  let row j := (depths (3^j)).image (fun d => j+d)
  let common := (range ((min m k)+1)).biUnion row
  let rare := (range (2^m)).filter (fun y => k < oddCount (itinerary m y))
  have cover : depths (2^m) ⊆ (range (m+1) ∪ common) ∪ rare.image firstOdds := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    by_cases high : k < oddCount (itinerary m y)
    · exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,high⟩,rfl⟩)
    · apply mem_union_left
      rcases firstOdds_split m y with early | split
      · exact mem_union_left _ (mem_range.mpr (by omega))
      · apply mem_union_right
        have endpoint := CheckpointRate.below_multiple (k:=1) (follows_itinerary m y)
          (by simpa only [itinerary_length,mul_one] using mem_range.mp hy)
        rw [itinerary_length,mul_one] at endpoint
        have few := Collatz.oddCount_le_length (itinerary m y)
        rw [itinerary_length] at few
        exact mem_biUnion.mpr ⟨_,mem_range.mpr (by omega),
          mem_image.mpr ⟨_,mem_image.mpr ⟨_,mem_range.mpr endpoint,rfl⟩,split.symm⟩⟩
  have commonCap : common.card ≤ ∑ j ∈ range ((min m k)+1), (depths (3^j)).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have bound := (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add le_rfl commonCap)) card_image_le))
  simpa only [card_range] using bound

/-- At scale 2^m, low-odd-count prefixes compress the remaining first-arrival
depths into a smaller starting interval. Only the high-count parity words are exceptions. -/
theorem first_depth_recurrence (m k : ℕ) :
    (depths (2^m)).card ≤
      (m+1)*((depths (3^k)).card+1) +
        ((range (2^m)).filter (fun y => k < oddCount (itinerary m y))).card := by
  apply (first_depth_by_weight m k).trans
  apply Nat.add_le_add_right
  have rows := sum_le_sum (s:=range ((min m k)+1)) (g:=fun _ => (depths (3^k)).card)
    (fun j hj => card_le_card (depths_mono (Nat.pow_le_pow_right (by decide : 0<3)
      (by have := mem_range.mp hj; omega : j≤k))))
  simp only [sum_const,card_range,smul_eq_mul] at rows
  have count := Nat.mul_le_mul_right (depths (3^k)).card
    (Nat.succ_le_succ (min_le_left m k))
  change (min m k+1)*(depths (3^k)).card ≤ (m+1)*(depths (3^k)).card at count
  rw [Nat.mul_succ]
  exact (Nat.add_le_add_left (rows.trans count) (m+1)).trans_eq (Nat.add_comm ..)

/-! ## First depths exceeding an integer allowance -/

noncomputable def overhead (v : ℕ) : ℝ := inverseHalvings v - evenSlope * v

private theorem evenSlope_nonneg : 0 ≤ evenSlope :=
  div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))

/-- Integer arithmetic decides a budget at a given depth. -/
theorem overhead_le_iff_power (k v : ℕ) :
    overhead v ≤ k ↔ 2 ^ (v + inverseHalvings v) ≤ 2 ^ k * 3 ^ v := by
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← mul_le_mul_iff_right₀ two]
  change Real.log 2 * ((inverseHalvings v : ℝ) - evenSlope * v) ≤ _ ↔ _
  rw [← log_ratio, mul_comm (Real.log 2), ← Real.log_pow]
  rw [Real.log_le_log_iff (by positivity) (by positivity), div_le_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

theorem exists_crossing (k : ℕ) : ∃ v, (k : ℝ) < overhead v := by
  obtain ⟨v, hv⟩ := (eventual_inverse_overhead k).exists
  exact ⟨v, by unfold overhead; linarith⟩

/-- The first depth at which *every* path to 1 exceeds the affine allowance `k`. -/
noncomputable def firstCrossing (k : ℕ) : ℕ := by
  classical exact Nat.find (exists_crossing k)

theorem firstCrossing_spec (k : ℕ) : (k : ℝ) < overhead (firstCrossing k) := by
  classical exact Nat.find_spec (exists_crossing k)

theorem firstCrossing_le {k v : ℕ} (h : (k : ℝ) < overhead v) : firstCrossing k ≤ v := by
  classical exact Nat.find_min' (exists_crossing k) h

theorem allowance_lt_firstCrossing (k : ℕ) : k < firstCrossing k := by
  have h := firstCrossing_spec k
  unfold overhead at h
  have cap : (inverseHalvings (firstCrossing k) : ℝ) ≤ firstCrossing k := by
    exact_mod_cast inverseHalvings_le_self _
  have pos := mul_nonneg evenSlope_nonneg (Nat.cast_nonneg (α := ℝ) (firstCrossing k))
  exact_mod_cast (by linarith : (k : ℝ) < firstCrossing k)

/-- The existing packing bound gives an exponential upper bound on the first failure. -/
theorem firstCrossing_le_packing (k : ℕ) : firstCrossing k ≤ 4 * 2^k := by
  have all : (range (firstCrossing k)).filter
      (fun v => 2^(v + inverseHalvings v) ≤ 2^k * 3^v) = range (firstCrossing k) := by
    apply filter_eq_self.mpr
    intro v hv
    exact (overhead_le_iff_power k v).1 (le_of_not_gt fun h =>
      (Nat.not_le_of_lt (mem_range.mp hv)) (firstCrossing_le h))
  simpa only [all, card_range] using near_critical_depth_count (2^k) (firstCrossing k)

/-- A bound on first trips from small integers supplies a first-failure bound.
Three padding laps cost more than one bit since (4/3)^3 > 2. -/
theorem firstCrossing_le_of_first_trips {k U : ℕ}
    (cap : ∀ y : ℕ, 0 < y → y ≤ 2^k → firstOdds y ≤ U) :
    firstCrossing k ≤ U + 3*k + 1 := by
  apply firstCrossing_le
  by_contra! small
  obtain ⟨t, y, _, hy, budget, split⟩ := witness_of_budget ((overhead_le_iff_power k _).1 small)
  have ycap : y ≤ 2^k := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left y (Nat.pow_le_pow_left (by decide : 3 ≤ 4) t)).trans budget) (by positivity)
  have clock : 4^t ≤ 2^k * 3^t := (Nat.le_mul_of_pos_left _ hy).trans budget
  have rclock : (4 / 3 : ℝ)^t ≤ 2^k := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast clock
  have bits : (2 : ℝ)^k ≤ (4 / 3 : ℝ)^(3*k) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have laps : t ≤ 3*k := by
    by_contra! many
    exact (not_lt_of_ge (rclock.trans bits)) (pow_lt_pow_right₀ (by norm_num) many)
  have := cap y hy ycap
  omega

/-- A linear bound on first crossings gives a bound at *all* depths. Passing from
an overhead to the nearest strictly smaller integer costs at most one. -/
theorem crossing_linear_budget_iff {s : ℝ} (hs : 0 ≤ s) :
    (∃ B : ℝ, ∀ v : ℕ, overhead v ≤ s * v + B) ↔
      (∃ B : ℝ, ∀ k : ℕ, (k : ℝ) ≤ s * firstCrossing k + B) := by
  constructor
  · rintro ⟨B, h⟩
    exact ⟨B, fun k => (firstCrossing_spec k).le.trans (h _)⟩
  · rintro ⟨B, h⟩
    refine ⟨max B 0 + 1, fun v => ?_⟩
    by_cases positive : 0 < overhead v
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr positive).ne'
      have below : (k : ℝ) < overhead v := Nat.lt_ceil.mp (by omega)
      have above := Nat.le_ceil (overhead v)
      rw [hk, Nat.cast_succ] at above
      have earlier : (firstCrossing k : ℝ) ≤ v := by exact_mod_cast firstCrossing_le below
      linarith only [above, h k, mul_le_mul_of_nonneg_left earlier hs, le_max_left B 0]
    · linarith only [le_of_not_gt positive, mul_nonneg hs (Nat.cast_nonneg (α := ℝ) v),
          le_max_right B 0]

open Filter
open scoped Topology

private theorem crossing_pos (k : ℕ) : 0 < (firstCrossing k : ℝ) := by
  exact_mod_cast (Nat.zero_le k).trans_lt (allowance_lt_firstCrossing k)

private theorem crossing_ratios_bounded :
    atTop.IsBoundedUnder (· ≤ ·) (fun k : ℕ => (k : ℝ) / firstCrossing k) := by
  apply isBoundedUnder_of_eventually_le (a := 1)
  apply Eventually.of_forall
  intro k
  apply (div_le_iff₀ (crossing_pos k)).2
  simpa using (show (k : ℝ) ≤ firstCrossing k by exact_mod_cast (allowance_lt_firstCrossing k).le)

/-- The merger coefficient is determined exactly by the first failures of the
integer budgets at the prescribed root 1. -/
theorem optimal_coefficient_eq_first_crossings :
    sInf {c : ℝ | UniformCoefficient c} = Real.log 3 / Real.log 2 +
      depthScale * limsup (fun k : ℕ => (k : ℝ) / firstCrossing k) atTop := by
  let q (k : ℕ) : ℝ := (k : ℝ) / firstCrossing k
  let L := limsup q atTop
  have g := depthScale_pos
  have qpos (k) : 0 ≤ q k := div_nonneg (Nat.cast_nonneg _) (crossing_pos k).le
  have Lpos : 0 ≤ L := le_limsup_of_frequently_le (Eventually.of_forall qpos).frequently
    crossing_ratios_bounded
  have grows : Tendsto firstCrossing atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => hk.trans (allowance_lt_firstCrossing k).le⟩
  have scale : depthScale * evenSlope = Real.log 3 / Real.log 2 := by
    unfold depthScale evenSlope
    have nz : Real.log (3/2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  rw [← scale, ← mul_add]
  change sInf {c : ℝ | UniformCoefficient c} = depthScale * (evenSlope + L)
  -- A uniform deadline bounds the crossing ratios, with a vanishing intercept.
  have lower (c : ℝ) (hc : UniformCoefficient c) : depthScale * (evenSlope + L) ≤ c := by
    obtain ⟨B, hB⟩ := (uniform_coefficient_iff c).1 hc
    have envelope : ∀ᶠ k : ℕ in atTop, q k ≤ c / depthScale - evenSlope +
        (B / depthScale) / firstCrossing k := by
      apply Eventually.of_forall
      intro k
      have cap := (le_div_iff₀ g).2
        (hB (firstCrossing k) (by have := allowance_lt_firstCrossing k; omega))
      have below := firstCrossing_spec k
      unfold overhead at below
      apply (div_le_iff₀ (crossing_pos k)).2
      calc
        (k : ℝ) ≤ (c * firstCrossing k + B) / depthScale - evenSlope * firstCrossing k := by linarith
        _ = _ := by field_simp [g.ne', (crossing_pos k).ne']; ring
    have limit : Tendsto (fun k : ℕ => c / depthScale - evenSlope +
        (B / depthScale) / firstCrossing k) atTop (𝓝 (c / depthScale - evenSlope)) := by
      simpa using ((tendsto_const_div_atTop_nhds_zero_nat (B / depthScale)).comp grows).const_add
        (c / depthScale - evenSlope)
    have le : L ≤ c / depthScale - evenSlope :=
      (limsup_le_limsup envelope (isCoboundedUnder_le_of_le atTop qpos)
        limit.isBoundedUnder_le).trans_eq limit.limsup_eq
    exact mul_comm (evenSlope + L) depthScale ▸ (le_div_iff₀ g).1 (by linarith)
  -- Conversely, a slope above the crossing limsup bounds every depth.
  have above (c : ℝ) (hc : depthScale * (evenSlope + L) < c) : UniformCoefficient c := by
    let s := c / depthScale - evenSlope
    have gap : L < s := by
      have := (lt_div_iff₀ g).2 (by simpa [mul_comm] using hc : (evenSlope + L) * depthScale < c)
      dsimp [s]; linarith
    have spos := Lpos.trans gap.le
    obtain ⟨N, tail⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt gap crossing_ratios_bounded)
    have cross : ∀ k : ℕ, (k : ℝ) ≤ s * firstCrossing k + N := by
      intro k
      by_cases hk : N ≤ k
      · exact ((div_lt_iff₀ (crossing_pos k)).1 (tail k hk)).le.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      · have le : (k : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_not_ge hk)
        linarith only [le, mul_nonneg spos (crossing_pos k).le]
    obtain ⟨B, all⟩ := (crossing_linear_budget_iff spos).2 ⟨N, cross⟩
    apply (uniform_coefficient_iff c).2
    refine ⟨B * depthScale, fun v _ => ?_⟩
    have hv := all v
    simp only [overhead, s, sub_mul] at hv
    calc
      (inverseHalvings v : ℝ) * depthScale ≤ (c / depthScale * v + B) * depthScale :=
        mul_le_mul_of_nonneg_right (by linarith) g.le
      _ = _ := by field_simp [g.ne']
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ⟨_, above _ (lt_add_one (depthScale * (evenSlope + L)))⟩ lower
  intro d hd
  obtain ⟨c, hc, hcd⟩ := exists_between hd
  exact ⟨c, above c hc, hcd⟩

/-- Attaining the affine floor as an infimum would force long first trips at every
sufficiently large dyadic scale, with arbitrarily many odd steps per bit. -/
theorem long_first_trips_of_critical_coefficient
    (critical : sInf {c : ℝ | UniformCoefficient c} = Real.log 3 / Real.log 2) (A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ y : ℕ, 0 < y ∧ y ≤ 2^k ∧
      (∃ n : ℕ, T^[n] y = 1) ∧ A*k < firstOdds y := by
  rw [optimal_coefficient_eq_first_crossings] at critical
  have zero : limsup (fun k : ℕ => (k : ℝ) / firstCrossing k) atTop = 0 :=
    (mul_eq_zero.mp (show depthScale * _ = 0 by linarith only [critical])).resolve_left depthScale_pos.ne'
  have gap : limsup (fun k : ℕ => (k : ℝ) / firstCrossing k) atTop < 1 / ((A : ℝ)+4) := by
    rw [zero]; positivity
  filter_upwards [eventually_lt_of_limsup_lt gap crossing_ratios_bounded, eventually_ge_atTop (1:ℕ)]
    with k small hk
  suffices ∃ y : ℕ, 0 < y ∧ y ≤ 2^k ∧ A*k < firstOdds y by
    obtain ⟨y, pos, size, many⟩ := this
    by_cases hit : ∃ n : ℕ, T^[n] y = 1
    · exact ⟨y, pos, size, hit, many⟩
    · simp [firstOdds, hit] at many
  by_contra! bound
  have cap := firstCrossing_le_of_first_trips bound
  have capped : firstCrossing k ≤ (A+4)*k := by rw [Nat.add_mul]; omega
  have realCap : (firstCrossing k : ℝ) ≤ ((A : ℝ)+4)*k := by exact_mod_cast capped
  have strict := (div_lt_div_iff₀ (crossing_pos k) (by positivity : 0 < (A : ℝ)+4)).1 small
  nlinarith only [realCap, strict]

end Collatz.InverseCostPacking
