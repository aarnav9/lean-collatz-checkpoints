module

public import ResiduePressure.ParityWords
public import RankedGap.DecimalSwitching

@[expose] public section

/-! A finite packing inequality for disjoint binary windows of a single orbit. -/

namespace Collatz.ParityPacking

open Branch ParityShift ParityFrequency Finset Filter

private def prepend (b : Branch) : List Branch ↪ List Branch :=
  ⟨List.cons b, fun _ _ h => (List.cons.inj h).2⟩

private theorem prepend_apply (b : Branch) (w : List Branch) : prepend b w = b :: w := rfl

private def words : ℕ → Finset (List Branch)
  | 0 => {[]}
  | m+1 => (words m).map (prepend J) ∪ (words m).map (prepend K)

private theorem mem_words (w : List Branch) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons b w ih =>
    cases b
    · exact mem_union_left _ (mem_map.mpr ⟨w, ih, rfl⟩)
    · exact mem_union_right _ (mem_map.mpr ⟨w, ih, rfl⟩)

noncomputable def mass (p : ℝ) : List Branch → ℝ
  | [] => 1
  | J :: w => (1-p) * mass p w
  | K :: w => p * mass p w

private theorem mass_pos (p : ℝ) (hp : 0 < p) (hq : p < 1) (w : List Branch) :
    0 < mass p w := by
  induction w with
  | nil => simp [mass]
  | cons b _ ih => cases b <;> simp [mass] <;> positivity

private theorem mass_total (p : ℝ) (m : ℕ) : ∑ w ∈ words m, mass p w = 1 := by
  induction m with
  | zero => simp [words, mass]
  | succ m ih =>
    have dis : Disjoint ((words m).map (prepend J)) ((words m).map (prepend K)) := by
      simp [Finset.disjoint_left, prepend_apply]
    rw [words, Finset.sum_union dis]
    simp only [Finset.sum_map, prepend_apply, mass]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ih]
    ring

private theorem log_mass (p : ℝ) (hp : 0 < p) (hq : p < 1) (w : List Branch) :
    Real.log (mass p w) =
      (w.length : ℝ) * Real.log (1-p) + (oddCount w : ℝ) * (Real.log p - Real.log (1-p)) := by
  induction w with
  | nil => simp [mass, oddCount]
  | cons b w ih =>
    cases b <;> simp only [mass, List.length_cons, oddCount,
      Nat.cast_succ, Real.log_mul (sub_pos.mpr hq).ne' (mass_pos p hp hq w).ne',
      Real.log_mul hp.ne' (mass_pos p hp hq w).ne', ih] <;> ring

private theorem small_word_injective {m y z : ℕ} (hy : y < 2^m) (hz : z < 2^m)
    (eq : itinerary m y = itinerary m z) : y = z := by
  have fy := follows_itinerary m y
  have fz := follows_itinerary m z
  rw [← eq] at fz
  have h := ((follows_iff_modEq _ _).mp fy).trans ((follows_iff_modEq _ _).mp fz).symm
  simpa [itinerary_length, Nat.ModEq, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz] using h

private theorem odd_split (a b x : ℕ) :
    oddCount (itinerary (a+b) x) = oddCount (itinerary a x) + oddCount (itinerary b (T^[a] x)) := by
  let u := itinerary a x
  let v := itinerary b (T^[a] x)
  have path : Follows (u++v) x := (follows_append _ _ _).mpr
    ⟨follows_itinerary _ _, by simpa [u,v,itinerary_length] using follows_itinerary b (T^[a] x)⟩
  have h := word_of_follows _ _ path
  have len : (u++v).length = a+b := by simp [u,v,itinerary_length]
  rw [len] at h
  rw [h, TernaryTransport.oddCount_append]

private theorem block_sum (m k x : ℕ) :
    ∑ i ∈ range k, oddCount (itinerary m (T^[m*i] x)) = oddCount (itinerary (m*k) x) := by
  induction k with
  | zero => simp [itinerary, oddCount]
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.mul_succ, odd_split]

/-- An escaping orbit never repeats a value. -/
theorem escaping_injective {x : ℕ} (esc : Tendsto (fun n : ℕ => T^[n] x) atTop atTop) :
    Function.Injective (fun n : ℕ => T^[n] x) := by
  have increasing_indices (i j : ℕ) (lt : i < j) (eq : T^[i] x = T^[j] x) : False := by
    let d := j-i
    have pos : 0 < d := by dsimp [d]; omega
    have step : T^[d] (T^[i] x) = T^[i] x := by
      rw [← Function.iterate_add_apply, show d+i=j by dsimp [d]; omega, ← eq]
    have repeatAt (t : ℕ) : T^[t*d+i] x = T^[i] x := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.succ_mul, show t*d+d+i=d+(t*d+i) by omega, Function.iterate_add_apply, ih, step]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.1 esc (T^[i] x+1))
    have large := hN (N*d+i) (by have := Nat.le_mul_of_pos_right N pos; omega)
    rw [repeatAt] at large
    omega
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact (increasing_indices _ _ h eq).elim
  · exact h
  · exact (increasing_indices _ _ h eq.symm).elim

/-- The starts at times 0, m, ..., (k−1)m are pairwise distinct. -/
def DistinctBlocks (x m k : ℕ) : Prop :=
  Set.InjOn (fun i : ℕ => T^[m*i] x) ↑(range k)

private theorem distinct_blocks_of_escape {x m : ℕ} (hm : 0 < m) (k : ℕ)
    (esc : Tendsto (fun n : ℕ => T^[n] x) atTop atTop) : DistinctBlocks x m k := by
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hm (escaping_injective esc eq)

private theorem sampled_weight_le {m k x : ℕ} (distinct : DistinctBlocks x m k)
    (small : ∀ i < k, T^[m*i] x < 2^m) (weight : List Branch → ℝ)
    (nonneg : ∀ u, 0 ≤ weight u) :
    ∑ i ∈ range k, weight (itinerary m (T^[m*i] x)) ≤ ∑ u ∈ words m, weight u := by
  let w (i : ℕ) := itinerary m (T^[m*i] x)
  have inj : Set.InjOn w ↑(range k) := by
    intro i hi j hj eq
    exact distinct hi hj (small_word_injective (small i (mem_range.mp hi)) (small j (mem_range.mp hj)) eq)
  have sub : (range k).image w ⊆ words m := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    simpa only [w, itinerary_length] using mem_words (w i)
  calc
    _ = ∑ u ∈ (range k).image w, weight u := (sum_image inj).symm
    _ ≤ ∑ u ∈ words m, weight u := sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => nonneg u)

/-- The distinct sampled starts below 2^m use at most unit Bernoulli weight. -/
theorem block_mass_le {m k x : ℕ} (distinct : DistinctBlocks x m k)
    (small : ∀ i < k, T^[m*i] x < 2^m) (p : ℝ) (hp : 0 < p) (hq : p < 1) :
    ∑ i ∈ range k, mass p (itinerary m (T^[m*i] x)) ≤ 1 :=
  (sampled_weight_le distinct small (mass p) (fun u => (mass_pos p hp hq u).le)).trans_eq
    (mass_total p m)

/-- Exact finite entropy budget. The bound depends on the actual total odd
count, even though the lengths and starting positions of all blocks are fixed. -/
theorem block_entropy {m k x : ℕ} (hk : 0 < k)
    (distinct : DistinctBlocks x m k)
    (small : ∀ i < k, T^[m*i] x < 2^m) (p : ℝ) (hp : 0 < p) (hq : p < 1) :
    (k : ℝ) * Real.log k + (k : ℝ)*m*Real.log (1-p) +
      (oddCount (itinerary (m*k) x) : ℝ)*(Real.log p - Real.log (1-p)) ≤ 0 := by
  let w (i : ℕ) := itinerary m (T^[m*i] x)
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have tangent (i : ℕ) : Real.log k + Real.log (mass p (w i)) ≤ (k : ℝ)*mass p (w i)-1 := by
    rw [← Real.log_mul kp.ne' (mass_pos p hp hq _).ne']
    exact Real.log_le_sub_one_of_pos (mul_pos kp (mass_pos p hp hq _))
  have total := Finset.sum_le_sum (s:=range k) (fun i _ => tangent i)
  simp_rw [log_mass p hp hq, w, itinerary_length] at total
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    mul_one, ← Finset.sum_mul, ← Nat.cast_sum, block_sum, ← Finset.mul_sum] at total
  have bound := mul_le_mul_of_nonneg_left (block_mass_le distinct small p hp hq) kp.le
  linarith

/-- Uniform dyadic record bound. Along an escaping orbit all block starts cannot
stay below 2^m once the number of blocks exceeds the allowed cross-entropy. -/
theorem escaping_scale {x : ℕ} (hx : 0 < x) (esc : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    {a p : ℝ} (ha : a < critical) (hp : 1/2 < p) (hq : p < 1) :
    ∃ N : ℕ, ∀ m k : ℕ, 0 < m → 0 < k → N ≤ m*k →
      (-(a * Real.log p + (1-a)*Real.log (1-p))) * m < Real.log k →
      ∃ i < k, 2^m ≤ T^[m*i] x := by
  obtain ⟨N, odds⟩ := Filter.eventually_atTop.mp (escaping_odd_floor hx esc ha)
  refine ⟨N, ?_⟩
  intro m k hm hk big many
  by_contra! small
  have h := block_entropy hk (distinct_blocks_of_escape hm k esc) small p (by linarith) hq
  have positive : 0 < (↑(m*k) : ℝ) := by exact_mod_cast Nat.mul_pos hm hk
  have parity := (le_div_iff₀ positive).mp (odds (m*k) big)
  rw [Nat.cast_mul] at parity
  have gap : 0 < Real.log p - Real.log (1-p) :=
    sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))
  have lower := mul_le_mul_of_nonneg_right parity gap.le
  have upper := mul_lt_mul_of_pos_left many (show (0:ℝ)<k by exact_mod_cast hk)
  linarith

section DecimalCode

open DecimalSwitching

private def next (r : ℕ) : Branch → ℕ
  | J => 3*r%5
  | K => (8-r)%5

private def free (r : ℕ) : ℕ := if r=1 ∨ r=3 then 1 else 0
private def level : ℕ → ℕ | 1 => 2 | 2 | 3 => 1 | _ => 0
private def bad (r : ℕ) : Branch → Bool
  | J => r=0 ∨ r=2
  | K => r=4

private noncomputable def prob (e : ℝ) (r : ℕ) (b : Branch) : ℝ :=
  if free r=1 then 1/2 else if bad r b then e else 1-e

private noncomputable def code (e : ℝ) (r : ℕ) : List Branch → ℝ
  | [] => 1
  | b :: w => prob e r b * code e (next r b) w

private theorem prob_pos (e : ℝ) (he : 0<e) (he' : e<1) (r : ℕ) (b : Branch) :
    0 < prob e r b := by
  unfold prob
  split
  · norm_num
  · split <;> linarith

private theorem code_pos (e : ℝ) (he : 0<e) (he' : e<1) (r : ℕ) (w : List Branch) :
    0 < code e r w := by
  induction w generalizing r with
  | nil => simp [code]
  | cons b _ ih => exact mul_pos (prob_pos e he he' r b) (ih _)

private theorem code_total (e : ℝ) {r : ℕ} (hr : r<5) (m : ℕ) :
    ∑ w ∈ words m, code e r w = 1 := by
  induction m generalizing r with
  | zero => simp [words,code]
  | succ m ih =>
    have dis : Disjoint ((words m).map (prepend J)) ((words m).map (prepend K)) := by
      simp [Finset.disjoint_left, prepend_apply]
    rw [words, Finset.sum_union dis]
    simp only [Finset.sum_map, prepend_apply, code]
    have hj : next r J < 5 := Nat.mod_lt _ (by decide)
    have hk : next r K < 5 := Nat.mod_lt _ (by decide)
    rw [← Finset.mul_sum, ← Finset.mul_sum, ih hj, ih hk]
    interval_cases r <;> norm_num [prob,free,bad]

private def input (x : ℕ) : Branch := if x%2=0 then J else K

private theorem next_correct (x : ℕ) : next (x%5) (input x) = T x%5 := by
  unfold input T
  split <;> simp only [next] <;> omega

private theorem code_step (x : ℕ) (e : ℝ) (he : 0<e) (he' : e<1) :
    -Real.log (prob e (x%5) (input x)) ≤
      (free (x%5) : ℝ)*Real.log 2 - Real.log (1-e) -
        (digitLoss (x%10) : ℝ)*Real.log e ∧
    2*free (x%5)+level (T x%5) ≤ 1+level (x%5) := by
  let d := x%10
  have r : x%5=d%5 := (Nat.mod_mod_of_dvd x (by decide : 5 ∣ 10)).symm
  have b : input x=input d := by simp only [input, d, Nat.mod_mod_of_dvd x (by decide : 2 ∣ 10)]
  rw [← next_correct, r, b]
  change _ ≤ _ - (digitLoss d : ℝ)*_ ∧ _
  have de : d<10 := Nat.mod_lt _ (by decide)
  have le := Real.log_nonpos he.le he'.le
  have lc := Real.log_nonpos (sub_pos.mpr he').le (show 1-e≤1 by linarith)
  interval_cases d <;> norm_num [input, next, free, level, prob, bad, digitLoss, Real.log_div] <;> linarith

private theorem path_cost (m x : ℕ) (e : ℝ) (he : 0<e) (he' : e<1) :
    -Real.log (code e (x%5) (itinerary m x)) + (level (T^[m] x%5) : ℝ)*Real.log 2/2 ≤
      (m : ℝ)*(Real.log 2/2-Real.log (1-e)) - (lossSum m x : ℝ)*Real.log e +
        (level (x%5) : ℝ)*Real.log 2/2 := by
  induction m generalizing x with
  | zero => simp [code,itinerary,lossSum]
  | succ m ih =>
    have tail := ih (T x)
    obtain ⟨cost, rank⟩ := code_step x e he he'
    have rv : 2*(free (x%5) : ℝ)+level (T x%5) ≤ 1+level (x%5) := by exact_mod_cast rank
    have rh := mul_le_mul_of_nonneg_right rv (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
    change -Real.log (prob e (x%5) (input x) * code e (next (x%5) (input x)) (itinerary m (T x))) + _ ≤ _
    rw [next_correct, Real.log_mul (prob_pos e he he' _ _).ne' (code_pos e he he' _ _).ne',
      Function.iterate_succ_apply, lossSum]
    simp only [Nat.cast_succ,Nat.cast_add]
    linarith

private theorem code_mass_le {m k x : ℕ}
    (distinct : DistinctBlocks x m k)
    (small : ∀ i<k, T^[m*i] x < 2^m) (e : ℝ) (he : 0<e) (he' : e<1) :
    ∑ i ∈ range k, code e (T^[m*i] x%5) (itinerary m (T^[m*i] x)) ≤ 5 := by
  let w (i : ℕ) := itinerary m (T^[m*i] x)
  have cap (r : ℕ) (hr : r<5) : ∑ i ∈ range k, code e r (w i) ≤ 1 :=
    (sampled_weight_le distinct small (code e r) (fun u => (code_pos e he he' r u).le)).trans_eq
      (code_total e hr m)
  calc
    _ ≤ ∑ i ∈ range k, ∑ r ∈ range 5, code e r (w i) := by
      exact sum_le_sum fun i _ => single_le_sum
        (fun r _ => (code_pos e he he' r (w i)).le) (mem_range.mpr (Nat.mod_lt _ (by decide)))
    _ = ∑ r ∈ range 5, ∑ i ∈ range k, code e r (w i) := sum_comm
    _ ≤ ∑ _r ∈ range 5, (1:ℝ) := sum_le_sum fun _ h => cap _ (mem_range.mp h)
    _ = 5 := by norm_num

private theorem loss_split (a b x : ℕ) : lossSum (a+b) x = lossSum a x + lossSum b (T^[a] x) := by
  induction a generalizing x with
  | zero => simp [lossSum]
  | succ a ih => rw [Nat.succ_add,lossSum,lossSum,Function.iterate_succ_apply,ih,Nat.add_assoc]

private theorem loss_blocks (m k x : ℕ) :
    ∑ i ∈ range k, lossSum m (T^[m*i] x) = lossSum (m*k) x := by
  induction k with
  | zero => simp [lossSum]
  | succ k ih => rw [sum_range_succ,ih,Nat.mul_succ,loss_split]

/-- All legal free choices consume at most half a bit per step up to an
endpoint term. Positive decimal slacks pay for the other choices. -/
theorem decimal_block_entropy {m k x : ℕ} (hk : 0<k)
    (distinct : DistinctBlocks x m k)
    (small : ∀ i<k, T^[m*i] x < 2^m) (e : ℝ) (he : 0<e) (he' : e<1) :
    (k : ℝ)*Real.log k ≤ k*Real.log 5 + (k : ℝ)*Real.log 2 +
      (k : ℝ)*m*(Real.log 2/2-Real.log (1-e)) - (lossSum (m*k) x : ℝ)*Real.log e := by
  let z (i : ℕ) := code e (T^[m*i] x%5) (itinerary m (T^[m*i] x))
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have pos (i : ℕ) : 0 < z i := code_pos e he he' _ _
  have step (i : ℕ) : Real.log k - Real.log 5 ≤ (k:ℝ)/5*z i-1 + Real.log 2 +
      m*(Real.log 2/2-Real.log (1-e)) - (lossSum m (T^[m*i] x) : ℝ)*Real.log e := by
    have tan := Real.log_le_sub_one_of_pos (mul_pos (div_pos kp (by norm_num : (0:ℝ)<5)) (pos i))
    rw [Real.log_mul (by positivity) (pos i).ne',Real.log_div kp.ne' (by norm_num)] at tan
    have c := path_cost m (T^[m*i] x) e he he'
    have bound (r : ℕ) : level r ≤ 2 := by unfold level; split <;> decide
    have two : (level (T^[m*i] x%5) : ℝ) ≤ 2 := by exact_mod_cast bound _
    have cap := mul_le_mul_of_nonneg_right two (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
    have nonneg : 0 ≤ (level (T^[m] (T^[m*i] x)%5) : ℝ)*Real.log 2 := by positivity
    dsimp [z] at tan ⊢
    linarith
  have total := sum_le_sum (s:=range k) (fun i _ => step i)
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    mul_one, ← Finset.sum_mul, ← Nat.cast_sum, loss_blocks, ← Finset.mul_sum] at total
  have bound := mul_le_mul_of_nonneg_left (code_mass_le distinct small e he he')
    (show (0:ℝ)≤k/5 by positivity)
  dsimp [z] at total
  linarith

/-- Converts a bound on the observed decimal losses to an escape time at each
binary scale. The denominator of the loss frequency is the entire prefix. -/
theorem scale_of_decimal_loss {x : ℕ} (esc : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    {d : ℝ} (loss : ∀ᶠ n : ℕ in atTop, (lossSum n x : ℝ)/n ≤ d)
    (e : ℝ) (he : 0<e) (he' : e<1) :
    ∃ N : ℕ, ∀ m k : ℕ, 0<m → 0<k → N ≤ m*k →
      Real.log 5 + Real.log 2 + (Real.log 2/2 - Real.log (1-e) - d*Real.log e)*m <
        Real.log k → ∃ i<k, 2^m ≤ T^[m*i] x := by
  obtain ⟨N,H⟩ := Filter.eventually_atTop.mp loss
  refine ⟨N, ?_⟩
  intro m k hm hk large many
  by_contra! small
  have cap := decimal_block_entropy hk (distinct_blocks_of_escape hm k esc) small e he he'
  have lp := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (show 0 < (↑(m*k) : ℝ) by exact_mod_cast Nat.mul_pos hm hk)).mp (H _ large))
    (neg_nonneg.mpr (Real.log_nonpos he.le he'.le))
  rw [Nat.cast_mul] at lp
  have tooMany := mul_lt_mul_of_pos_left many (show 0 < (k:ℝ) by exact_mod_cast hk)
  linarith

/-- If the decimal visit frequency converges to the proved lower bound, reaching height 2^m
takes at most 10 m exp(c m) plus rounding, for every c > (log 2)/2. -/
theorem scale_at_decimal_floor {x : ℕ} (hx : 0<x)
    (esc : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (decimal : Tendsto (fun n : ℕ => (decimalVisits n x : ℝ)/n) atTop (nhds escapeFloor))
    {c : ℝ} (hc : Real.log 2/2 < c) :
    ∃ N : ℕ, ∀ m k : ℕ, 0<m → 0<k → N ≤ m*k →
      Real.log 5 + Real.log 2 + c*m < Real.log k → ∃ i<k, 2^m ≤ T^[m*i] x := by
  let gap := (c-Real.log 2/2)/2
  have gp : 0<gap := by dsimp [gap]; linarith
  let e := 1-Real.exp (-gap)
  have ep : 0<e := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have er : e<1 := by dsimp [e]; linarith [Real.exp_pos (-gap)]
  have lg : Real.log (1-e) = -gap := by
    rw [show 1-e=Real.exp (-gap) by dsimp [e]; ring, Real.log_exp]
  let d := gap/(-Real.log e)
  have ln : 0 < -Real.log e := neg_pos.mpr (Real.log_neg ep er)
  have dp : 0<d := div_pos gp ln
  have D := ((loss_at_decimal_floor hx esc decimal).eventually_lt_const dp).mono (fun _ h => h.le)
  obtain ⟨N,H⟩ := scale_of_decimal_loss esc D e ep er
  have mul : d*(-Real.log e)=gap := div_mul_cancel₀ _ ln.ne'
  have eq : Real.log 2/2 - Real.log (1-e)-d*Real.log e=c := by
    rw [lg]
    dsimp [gap] at mul ⊢
    linarith
  exact ⟨N,fun m k hm hk hl h => H m k hm hk hl (eq ▸ h)⟩

end DecimalCode

end Collatz.ParityPacking
