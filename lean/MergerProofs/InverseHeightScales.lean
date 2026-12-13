module

public import MergerProofs.InverseCostPacking
public import ResiduePressure.ParityThreshold
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

/-! First arrivals at 1 in dyadic height intervals and the merger coefficient. -/

namespace Collatz.InverseHeightScales

open Finset Filter CheckpointInverseTree ParityFrequency
open scoped Topology

/-- The first visit to 1 occurs at clock t. -/
def FirstHit (y t : ℕ) : Prop := T^[t] y = 1 ∧ ∀ j < t, T^[j] y ≠ 1

private theorem itinerary_append (m n x : ℕ) :
    itinerary (m+n) x = itinerary m x ++ itinerary n (T^[m] x) := by
  induction m generalizing x with
  | zero => simp [itinerary]
  | succ m ih =>
    simp [Nat.succ_add,itinerary,ih (T x),Function.iterate_succ_apply']
    rw [← Function.iterate_succ_apply T m x, Function.iterate_succ_apply' T m x]

/-- A positive first-arrival trajectory with at least p odd inputs and height
at most 2^k throughout. The final 1 is included in the height ceiling. -/
def BoxPath (k p : ℕ) : Prop :=
  ∃ y t : ℕ, 0 < y ∧ FirstHit y t ∧ p ≤ oddCount (itinerary t y) ∧
    ∀ i ≤ t, T^[i] y ≤ 2^k

private theorem first_injective {y t : ℕ} (first : FirstHit y t) :
    Set.InjOn (fun i : ℕ => T^[i] y) ↑(range t) := by
  have exclude {i j : ℕ} (earlier : i < j) (late : j < t) (eq : T^[i] y = T^[j] y) : False := by
    have shifted := congrArg (T^[t-j]) eq
    simp only [← Function.iterate_add_apply] at shifted
    rw [show t-j+j=t by omega, first.1] at shifted
    exact first.2 _ (by omega) shifted
  intro i hi j hj eq
  have it := mem_range.mp hi
  have jt := mem_range.mp hj
  rcases lt_trichotomy i j with h | h | h
  · exact (exclude h jt eq).elim
  · exact h
  · exact (exclude h it eq.symm).elim

private theorem correction_step {j z : ℕ} (hj : 0 < j) (order : j ≤ z) :
    6 * Real.log (1 + 1/(3*(2*(z:ℝ)+1))) ≤ Real.log ((j:ℝ)+1) - Real.log j := by
  have jp : 0 < (j:ℝ) := by exact_mod_cast hj
  have realOrder : (j:ℝ) ≤ z := by exact_mod_cast order
  have small := one_div_le_one_div_of_le (by positivity : 0 < 3*(2*(j:ℝ)+1))
    (by linarith only [realOrder] : 3*(2*(j:ℝ)+1) ≤ 3*(2*(z:ℝ)+1))
  have logSmall := Real.log_le_log (by positivity : 0 < 1+1/(3*(2*(z:ℝ)+1))) (add_le_add_right small 1)
  have polynomial (x : ℝ) (hx : 0 ≤ x) : x*(6*x+4)^6 ≤ (x+1)*(6*x+3)^6 := by
    apply sub_nonneg.mp
    ring_nf
    positivity
  have power : (1+1/(3*(2*(j:ℝ)+1)))^6 ≤ ((j:ℝ)+1)/j := by
    rw [show 1+1/(3*(2*(j:ℝ)+1)) = (6*(j:ℝ)+4)/(6*j+3) by field_simp; ring, div_pow]
    exact (div_le_div_iff₀ (by positivity) jp).mpr (by simpa [mul_comm] using polynomial j jp.le)
  have logs := Real.log_le_log (by positivity) power
  rw [Real.log_pow, Real.log_div (by positivity) jp.ne'] at logs
  norm_num only [Nat.cast_ofNat] at logs
  linarith only [logSmall,logs]

private theorem distinct_odd_sum (s : Finset ℕ) (pos : ∀ z ∈ s, 0 < z) :
    6 * (∑ z ∈ s, Real.log (1+1/(3*(2*(z:ℝ)+1)))) ≤ Real.log ((s.card:ℝ)+1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert z s last ih =>
    have top : z ∉ s := fun m => (last z m).false
    have zp := pos z (mem_insert_self ..)
    have sp (w : ℕ) (hw : w ∈ s) := pos w (mem_insert_of_mem hw)
    have inclusion : insert z s ⊆ Icc 1 z := by
      intro w hw
      exact mem_Icc.mpr ⟨pos w hw, (mem_insert.mp hw).elim (fun e => e.le) (fun m => (last w m).le)⟩
    have order := card_le_card inclusion
    rw [card_insert_of_notMem top, Nat.card_Icc] at order
    have step := correction_step (j := s.card+1) (z := z) (by omega) (by omega)
    rw [sum_insert top, card_insert_of_notMem top]
    push_cast at step ⊢
    linarith only [step, ih sp]

/-- The exact nonlinear correction on the first trip to 1 costs at most
one sixth of log(v+1) at odd depth v. All logarithms are natural. -/
theorem first_hit_clock {y t : ℕ} (yp : 0 < y) (first : FirstHit y t) :
    let v := oddCount (itinerary t y)
    6*((t:ℝ)*Real.log 2 - (v:ℝ)*Real.log 3 - Real.log y) ≤ Real.log ((v:ℝ)+1) := by
  classical
  let I := (range t).filter (fun i => (T^[i] y)%2 ≠ 0)
  let index (i : ℕ) := T^[i] y / 2
  have form {i : ℕ} (hi : i ∈ I) : T^[i] y = 2*index i+1 := by
    have := (mem_filter.mp hi).2
    dsimp [index]
    omega
  have idx : Set.InjOn index ↑I := by
    intro i hi j hj eq
    exact first_injective first (mem_filter.mp hi).1 (mem_filter.mp hj).1
      (by change T^[i] y = T^[j] y; rw [form hi, form hj, eq])
  have positive : ∀ z ∈ I.image index, 0 < z := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have ne := first.2 i (mem_range.mp (mem_filter.mp hi).1)
    have := form hi
    omega
  have count : I.card = oddCount (itinerary t y) := by
    rw [oddCount_eq_sum_ones, show I = _ from rfl, card_filter]
    simp only [parityDigit, ite_not]
  have sumEq : (∑ i ∈ range t, correction (T^[i] y)) =
      ∑ z ∈ I.image index, Real.log (1+1/(3*(2*(z:ℝ)+1))) := by
    rw [sum_image idx, show I = _ from rfl, sum_filter]
    apply sum_congr rfl
    intro i hi
    by_cases even : (T^[i] y)%2 = 0
    · simp [correction, even]
    · have value : (T^[i] y:ℝ) = 2*(index i:ℝ)+1 := by exact_mod_cast form (mem_filter.mpr ⟨hi,even⟩)
      simp [correction, even, value]
  have bound := distinct_odd_sum (I.image index) positive
  rw [card_image_of_injOn idx, count, ← sumEq] at bound
  have exactClock := exact_log t y yp
  rw [first.1, Nat.cast_one, Real.log_one] at exactClock
  dsimp only
  linarith only [exactClock,bound]

/-- Natural logarithms of first-hit starting values, penalized for each
extra lap at 1 needed to reach the exact requested odd depth. -/
def sourceLogs (v : ℕ) : Set ℝ :=
  {q | ∃ y t h : ℕ, 0 < y ∧ FirstHit y t ∧ oddCount (itinerary t y)+h = v ∧
    q = Real.log y + (h:ℝ)*(2*Real.log 2-Real.log 3)}

private theorem root_source (v : ℕ) : (v:ℝ)*(2*Real.log 2-Real.log 3) ∈ sourceLogs v :=
  ⟨1,0,v,by decide,⟨rfl,by omega⟩,by simp [itinerary,oddCount],by simp⟩

private theorem source_nonnegative {v : ℕ} {q : ℝ} (hq : q ∈ sourceLogs v) : 0 ≤ q := by
  have padding : 0 ≤ 2*Real.log 2-Real.log 3 := by
    have less := Real.log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)≤2^2)
    rw [Real.log_pow] at less
    norm_num at less
    linarith
  obtain ⟨y,t,h,yp,_,_,rfl⟩ := hq
  exact add_nonneg (Real.log_nonneg (by exact_mod_cast yp)) (mul_nonneg (Nat.cast_nonneg _) padding)

private theorem small_log_per_depth :
    Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
  have time : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp time

private theorem root_laps (h : ℕ) :
    T^[2*h] 1 = 1 ∧ oddCount (itinerary (2*h) 1) = h := by
  induction h with
  | zero => exact ⟨rfl,rfl⟩
  | succ h ih =>
    rw [Nat.mul_succ,itinerary_append,TernaryTransport.oddCount_append,
      Nat.add_comm (2*h) 2,Function.iterate_add_apply,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

private theorem split_at_one {y n : ℕ} (last : T^[n] y = 1) :
    ∃ t h, FirstHit y t ∧ n = t+2*h ∧
      oddCount (itinerary n y) = oddCount (itinerary t y)+h := by
  classical
  let hit : ∃ t : ℕ, T^[t] y = 1 := ⟨n,last⟩
  let t := Nat.find hit
  have first : FirstHit y t := ⟨Nat.find_spec hit,fun _ j => Nat.find_min hit j⟩
  have le : t ≤ n := Nat.find_min' hit last
  let h := (n-t)/2
  have even : n = t+2*h := by
    by_contra! different
    have eq : n = 1+(2*h+t) := by dsimp [h] at *; omega
    rw [eq,Function.iterate_add_apply,Function.iterate_add_apply,first.1,(root_laps h).1] at last
    exact (by decide : T^[1] 1 ≠ 1) last
  exact ⟨t,h,first,even,by rw [even,itinerary_append,
    TernaryTransport.oddCount_append,first.1,(root_laps h).2]⟩

/-- The logarithm of the least padded starting size determines the halving
cost at every depth, up to an explicit sublinear error. -/
theorem padded_source_bounds (v : ℕ) :
    let excess := (inverseHalvings v:ℝ)*Real.log 2 - (v:ℝ)*(Real.log 3-Real.log 2)
    sInf (sourceLogs v) ≤ excess ∧ excess ≤ sInf (sourceLogs v)+Real.log ((v:ℝ)+1)/6 := by
  dsimp only
  have lp : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have bounded : BddBelow (sourceLogs v) := ⟨0,fun _ h => source_nonnegative h⟩
  constructor
  · obtain ⟨w,y,yp,fw,atOne,odds,len⟩ := minimum_seed v
    obtain ⟨t,h,first,time,count⟩ := split_at_one atOne
    have depth : oddCount (itinerary t y)+h = v :=
      count.symm.trans ((congrArg oddCount (ParityShift.word_of_follows _ _ fw)).trans odds)
    have mem : Real.log y+(h:ℝ)*(2*Real.log 2-Real.log 3) ∈ sourceLogs v :=
      ⟨y,t,h,yp,first,depth,rfl⟩
    refine (csInf_le bounded mem).trans ?_
    rw [time] at len
    have lenR : (t:ℝ)+2*h ≤ (v:ℝ)+inverseHalvings v := by exact_mod_cast len
    have posSum : 0 ≤ ∑ i ∈ range t, correction (T^[i] y) := by
      apply sum_nonneg
      intro i _
      unfold correction
      split
      · rfl
      · exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have clock := exact_log t y yp
    rw [first.1,Nat.cast_one,Real.log_one] at clock
    rw [← depth] at lenR ⊢
    push_cast at lenR ⊢
    linarith only [mul_le_mul_of_nonneg_right lenR lp,clock,posSum]
  · apply sub_le_iff_le_add.mp
    apply le_csInf ⟨_,root_source v⟩
    rintro _ ⟨y,t,h,yp,first,depth,rfl⟩
    let n := t+2*h
    have atOne : T^[n] y = 1 := by
      rw [show n=2*h+t by dsimp [n]; omega,Function.iterate_add_apply,first.1,(root_laps h).1]
    have count : oddCount (itinerary n y) = v := by
      rw [show n=t+2*h from rfl,itinerary_append,
        TernaryTransport.oddCount_append,first.1,(root_laps h).2,depth]
    have price := inverseHalvings_le_of_path yp (follows_itinerary n y)
      (by simpa only [itinerary_length] using atOne) count.ge
    rw [count,itinerary_length] at price
    have le : v ≤ n := by simpa [count,itinerary_length] using CheckpointInverseTree.oddCount_le_length (itinerary n y)
    have lenR : (inverseHalvings v:ℝ)+(v:ℝ) ≤ (t:ℝ)+2*h := by
      exact_mod_cast (show inverseHalvings v+v ≤ t+2*h by dsimp [n] at *; omega)
    have uLe : (oddCount (itinerary t y):ℝ)+1 ≤ (v:ℝ)+1 := by exact_mod_cast (show oddCount (itinerary t y)+1 ≤ v+1 by omega)
    have logLe := Real.log_le_log (by positivity) uLe
    have clock := first_hit_clock yp first
    dsimp only at clock
    subst v
    push_cast at lenR logLe ⊢
    linarith only [mul_le_mul_of_nonneg_right lenR lp,clock,logLe]

/-- The exact optimal merger coefficient is determined by the asymptotic
number of bits per odd step in the least padded starting value. -/
theorem coefficient_eq_source_rate :
    sInf {c : ℝ | UniformCoefficient c} = depthScale *
      ((Real.log 3-Real.log 2)/Real.log 2 +
        limsup (fun v : ℕ => sInf (sourceLogs v)/((v:ℝ)*Real.log 2)) atTop) := by
  let g (v : ℕ) := sInf (sourceLogs v)/((v:ℝ)*Real.log 2)
  let d (v : ℕ) := (inverseHalvings v:ℝ)/v-g v
  let a := (Real.log 3-Real.log 2)/Real.log 2
  let e (v : ℕ) := (Real.log ((v:ℝ)+1)/v)/(6*Real.log 2)
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have bounds : ∀ᶠ v : ℕ in atTop, a ≤ d v ∧ d v ≤ a+e v := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with v hv
    have vp : 0 < (v:ℝ) := by exact_mod_cast hv
    obtain ⟨lo,hi⟩ := padded_source_bounds v
    dsimp [a,d,g,e]
    constructor <;> field_simp [vp.ne',lp.ne'] <;> linarith only [lo,hi]
  have dlim : Tendsto d atTop (𝓝 a) := by
    have upper : Tendsto (fun v => a+e v) atTop (𝓝 a) := by
      simpa [e] using ((small_log_per_depth.div_const (6*Real.log 2)).const_add a)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
      (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)
  have gLo : atTop.IsBoundedUnder (· ≥ ·) g := by
    refine ⟨0,?_⟩
    change ∀ᶠ v : ℕ in atTop, 0 ≤ g v
    apply Eventually.of_forall; intro v
    exact div_nonneg (le_csInf ⟨_,root_source v⟩ fun _ h => source_nonnegative h) (by positivity)
  have gHi : atTop.IsBoundedUnder (· ≤ ·) g := by
    refine ⟨(2*Real.log 2-Real.log 3)/Real.log 2,?_⟩
    change ∀ᶠ v : ℕ in atTop, g v ≤ (2*Real.log 2-Real.log 3)/Real.log 2
    filter_upwards [eventually_ge_atTop (1:ℕ)] with v hv
    have vp : 0 < (v:ℝ) := by exact_mod_cast hv
    have top := csInf_le (show BddBelow (sourceLogs v) from ⟨0,fun _ h => source_nonnegative h⟩) (root_source v)
    dsimp [g]
    exact (div_le_div_iff₀ (mul_pos vp lp) lp).2 (by linarith only [mul_le_mul_of_nonneg_right top lp.le])
  have split : (fun v : ℕ => (inverseHalvings v:ℝ)/v) = g+d := by
    funext v; change _ = g v+(_-g v); ring
  rw [optimal_coefficient_eq_limsup,split]
  congr 1
  change limsup (g+d) atTop = a+limsup g atTop
  apply le_antisymm
  · simpa [dlim.limsup_eq,add_comm] using
      (limsup_add_le gLo gHi dlim.isBoundedUnder_ge.isCoboundedUnder_le dlim.isBoundedUnder_le)
  · simpa [dlim.liminf_eq,add_comm] using
      (le_limsup_add gHi gLo.isCoboundedUnder_le dlim.isBoundedUnder_le dlim.isBoundedUnder_ge)

/-- Some first arrival from y covers between 10/11 and all of the
requested odd depth, with starting size at most one bit per eight odds. -/
def NearbySmallStart (v : ℕ) : Prop :=
  ∃ y t : ℕ, 0 < y ∧ FirstHit y t ∧
    let u := oddCount (itinerary t y)
    u ≤ v ∧ 10*v ≤ 11*u ∧ y^8 ≤ 2^u

/-- Independent first arrivals at depths with up to ten percent spacing
suffice. Consecutive witnesses need not be on the same branch. -/
theorem sub_two_of_nearby_small_starts (supply : ∀ᶠ v : ℕ in atTop, NearbySmallStart v) :
    let bound := depthScale*((10/11)*((Real.log 3-Real.log 2)/Real.log 2)+9/44)
    sInf {c : ℝ | UniformCoefficient c} ≤ bound ∧ bound < 2 := by
  dsimp only
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have gp : 0 < depthScale := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have logs := Real.log_lt_log (by norm_num : (0:ℝ)<3^41) (by norm_num : (3:ℝ)^41<2^65)
  rw [Real.log_pow,Real.log_pow] at logs
  norm_num only [Nat.cast_ofNat] at logs
  let charge := 2*Real.log 2-Real.log 3
  have gain : 0 ≤ charge-Real.log 2/8 := by dsimp [charge]; linarith
  let f (v : ℕ) := sInf (sourceLogs v)/((v:ℝ)*Real.log 2)
  have room : limsup f atTop ≤ (10/88)+(charge/Real.log 2)/11 := by
    apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := (0:ℝ)) (fun v : ℕ =>
      div_nonneg (le_csInf ⟨_,root_source v⟩ (fun _ h => source_nonnegative h)) (by positivity)))
    filter_upwards [supply,eventually_ge_atTop (1:ℕ)] with v honest hv
    obtain ⟨y,t,yp,first,uv,space,small⟩ := honest
    let u := oddCount (itinerary t y)
    have size : (y:ℝ)^8 ≤ 2^u := by exact_mod_cast small
    have atStart := Real.log_le_log (by positivity) size
    rw [Real.log_pow,Real.log_pow] at atStart
    norm_num only [Nat.cast_ofNat] at atStart
    have mem : Real.log y+((v-u:ℕ):ℝ)*charge ∈ sourceLogs v :=
      ⟨y,t,v-u,yp,first,by dsimp [u] at *; omega,rfl⟩
    have best := csInf_le (show BddBelow (sourceLogs v) from ⟨0,fun _ h => source_nonnegative h⟩) mem
    rw [Nat.cast_sub uv] at best
    change sInf (sourceLogs v) ≤ Real.log y+((v:ℝ)-u)*charge at best
    have spacing : 10*(v:ℝ) ≤ 11*(u:ℝ) := by exact_mod_cast space
    have vp : 0 < (v:ℝ) := by exact_mod_cast hv
    change sInf (sourceLogs v)/((v:ℝ)*Real.log 2) ≤ 10/88+(charge/Real.log 2)/11
    apply (div_le_iff₀ (mul_pos vp lp)).2
    field_simp [lp.ne']
    linarith only [best,atStart,mul_le_mul_of_nonneg_right spacing gain]
  constructor
  · rw [coefficient_eq_source_rate]
    apply mul_le_mul_of_nonneg_left _ gp.le
    change _+limsup f atTop ≤ _
    calc
      _ ≤ (Real.log 3-Real.log 2)/Real.log 2+((10/88)+(charge/Real.log 2)/11) :=
        add_le_add_right room _
      _ = _ := by dsimp [charge]; field_simp [lp.ne']; ring
  · have gamma : (31:ℝ)*depthScale ≤ 84 :=
      (CheckpointGrowingDepth.log_threshold_iff 31 84).2 (by decide)
    have base : (Real.log 3-Real.log 2)/Real.log 2 < 24/41 := (div_lt_iff₀ lp).2 (by linarith)
    nlinarith only [gamma,mul_lt_mul_of_pos_left base gp]

private theorem cut_at_depth {p B y t : ℕ} (yp : 0 < y) (first : FirstHit y t)
    (enough : p ≤ oddCount (itinerary t y)) (cap : ∀ i ≤ t, T^[i] y ≤ B) :
    ∃ z u : ℕ, 0 < z ∧ FirstHit z u ∧ z ≤ B ∧ oddCount (itinerary u z) = p := by
  induction t generalizing y with
  | zero => exact ⟨y,0,yp,first,cap 0 le_rfl, by simpa [itinerary,oddCount,eq_comm] using enough⟩
  | succ t ih =>
    by_cases done : oddCount (itinerary (t+1) y) = p
    · exact ⟨y,t+1,yp,first,cap 0 (by omega),done⟩
    · have tail : p ≤ oddCount (itinerary t (T y)) := by
        by_cases even : y%2=0 <;> simp [itinerary,oddCount,even] at enough done <;> omega
      have next : FirstHit (T y) t := by
        refine ⟨by simpa only [Function.iterate_succ_apply] using first.1, ?_⟩
        intro i hi
        simpa only [Function.iterate_succ_apply] using first.2 (i+1) (by omega)
      exact ih (T_pos yp) next tail (fun i hi => by
        simpa only [Function.iterate_succ_apply] using cap (i+1) (by omega))

/-- A single confined trajectory supplies the cost bound at any requested
depth up to its first-arrival odd count. -/
theorem box_cost {k v : ℕ} (path : BoxPath k v) :
    6*((inverseHalvings v:ℝ)*Real.log 2 - (v:ℝ)*(Real.log 3-Real.log 2) -
      (k:ℝ)*Real.log 2) ≤ Real.log ((v:ℝ)+1) := by
  obtain ⟨y,t,yp,first,enough,cap⟩ := path
  obtain ⟨z,u,zp,fin,small,odds⟩ := cut_at_depth yp first enough cap
  have minCost := inverseHalvings_le_of_path zp (follows_itinerary u z)
    (by simpa [itinerary_length] using fin.1) odds.ge
  rw [itinerary_length,odds] at minCost
  have vu : v ≤ u := by simpa [odds,itinerary_length] using CheckpointInverseTree.oddCount_le_length (itinerary u z)
  have time : (inverseHalvings v:ℝ)+(v:ℝ) ≤ u := by
    exact_mod_cast (show inverseHalvings v + v ≤ u by omega)
  have hx := Real.log_le_log (by exact_mod_cast zp : 0 < (z:ℝ))
    (by exact_mod_cast small : (z:ℝ) ≤ 2^k)
  rw [Real.log_pow] at hx
  have clock := first_hit_clock zp fin
  dsimp only at clock
  rw [odds] at clock
  linarith only [clock, hx, mul_le_mul_of_nonneg_right time (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]

/-- A linear lower bound on first-arrival odd depth in every sufficiently
large dyadic box gives a uniform bound on the optimal merger coefficient. -/
theorem coefficient_of_box_supply {s : ℕ} (hs : 0 < s)
    (supply : ∀ᶠ k : ℕ in atTop, BoxPath k (s*k)) :
    sInf {c : ℝ | UniformCoefficient c} ≤
      depthScale * ((Real.log 3-Real.log 2)/Real.log 2 + 1/(s:ℝ)) := by
  let a := (Real.log 3-Real.log 2)/Real.log 2 + 1/(s:ℝ)
  let err (v : ℕ) := 1/(v:ℝ) + (Real.log ((v:ℝ)+1)/v)/(6*Real.log 2)
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have sp : 0 < (s:ℝ) := by exact_mod_cast hs
  have tends : Tendsto (fun v => a+err v) atTop (𝓝 a) := by
    simpa [err] using (((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).add
      (small_log_per_depth.div_const (6*Real.log 2))).const_add a)
  obtain ⟨K,all⟩ := eventually_atTop.mp supply
  have estimate : ∀ᶠ v : ℕ in atTop, (inverseHalvings v:ℝ)/v ≤ a+err v := by
    filter_upwards [eventually_ge_atTop (K*s), eventually_ge_atTop (1:ℕ)] with v big vp
    let k := v/s+1
    have kLarge : K ≤ k := (Nat.le_div_iff_mul_le hs).mpr big |>.trans (Nat.le_succ _)
    obtain ⟨x,t,xp,first,enough,peak⟩ := all k kLarge
    have mul_bound := Nat.mod_add_div v s
    have remainder := Nat.mod_lt v hs
    have covers : v ≤ s*k := by dsimp [k]; rw [Nat.mul_add,Nat.mul_one]; omega
    have budget := box_cost (v := v) (k := k) ⟨x,t,xp,first,covers.trans enough,peak⟩
    have floor_bound : ((v/s:ℕ):ℝ)*(s:ℝ) ≤ v := by exact_mod_cast Nat.div_mul_le_self v s
    have kk : (k:ℝ)*s ≤ (v:ℝ)+s := by
      dsimp [k]; push_cast; linarith only [floor_bound]
    have pv : 0 < (v:ℝ) := by exact_mod_cast vp
    have cap := mul_le_mul_of_nonneg_right kk lp.le
    unfold a err
    field_simp [lp.ne',sp.ne',pv.ne'] at ⊢
    linarith only [mul_le_mul_of_nonneg_right budget sp.le, cap]
  rw [optimal_coefficient_eq_limsup]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Real.log_nonneg (by norm_num))
    (Real.log_nonneg (by norm_num)) : 0 ≤ depthScale)
  exact (limsup_le_limsup estimate (isCoboundedUnder_le_of_le atTop
    (fun n => div_nonneg (Nat.cast_nonneg (inverseHalvings n)) (Nat.cast_nonneg n)))
    tends.isBoundedUnder_le).trans_eq tends.limsup_eq

/-- Seven odd inputs per bit of allowed height suffice to put the merger
coefficient strictly below two. The hypothesis concerns every large box. -/
theorem sub_two_of_seven_per_bit (supply : ∀ᶠ k : ℕ in atTop, BoxPath k (7*k)) :
    sInf {c : ℝ | UniformCoefficient c} ≤
      depthScale*((Real.log 3-Real.log 2)/Real.log 2+1/7) ∧
      depthScale*((Real.log 3-Real.log 2)/Real.log 2+1/7) < 2 := by
  refine ⟨by simpa using coefficient_of_box_supply (by decide : 0<7) supply, ?_⟩
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logged := Real.log_lt_log (by norm_num : (0:ℝ)<3^17) (by norm_num : (3:ℝ)^17<2^27)
  rw [Real.log_pow,Real.log_pow] at logged
  have base : (Real.log 3-Real.log 2)/Real.log 2 < 10/17 := by
    apply (div_lt_iff₀ l2).mpr; norm_num at logged; linarith
  have pos : 0 < depthScale := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have upper : (31:ℝ)*depthScale ≤ 84 :=
    (CheckpointGrowingDepth.log_threshold_iff 31 84).2 (by decide)
  nlinarith only [upper,mul_lt_mul_of_pos_left base pos]

/-! ## First arrival at the prescribed odd depth -/

/-- A uniform incoming word of d odd steps and at most h halvings
from every positive endpoint coprime to three. -/
def UnitSupply (d h : ℕ) : Prop :=
  ∀ x : ℕ, 0 < x → x % 3 ≠ 0 → ∃ (w : List Branch) (y : ℕ), 0 < y ∧
    Follows w y ∧ T^[w.length] y = x ∧ oddCount w = d ∧ w.length ≤ d+h

private theorem after_first_odd {w : List Branch} {y n : ℕ} (pos : 0 < y)
    (fw : Follows w y) (ends : T^[w.length] y = 1) (odds : oddCount w = n+1) :
    ∃ (s : List Branch) (x : ℕ), 0 < x ∧ x % 3 ≠ 0 ∧ Follows s x ∧
      T^[s.length] x = 1 ∧ oddCount s = n ∧ s.length + 1 ≤ w.length := by
  induction w generalizing y with
  | nil => simp [oddCount] at odds
  | cons b w ih =>
    rw [List.length_cons, Function.iterate_succ_apply] at ends
    cases b with
    | J =>
      obtain ⟨s,x,xp,unit,fs,last,count,len⟩ := ih (T_pos pos) fw.2 ends odds
      exact ⟨s,x,xp,unit,fs,last,count,len.trans (Nat.le_succ _)⟩
    | K =>
      have step := two_mul_T_odd fw.1
      exact ⟨w,T y,T_pos pos,by omega,fw.2,ends,Nat.succ.inj odds,le_rfl⟩

/-- An incoming bound transfers to every interval of odd depths, uniformly in
its starting depth. Removing the first odd step always gives a unit endpoint. -/
theorem halving_interval {d h : ℕ} (supply : UnitSupply (d+1) h) (n : ℕ) :
    inverseHalvings (n+d) ≤ inverseHalvings n + h := by
  cases n with
  | zero =>
    obtain ⟨w,y,yp,fw,last,count,len⟩ := supply 1 (by decide) (by decide)
    have cap := inverseHalvings_le_of_path yp fw last (p:=d) (by omega)
    simp only [Nat.zero_add]
    omega
  | succ n =>
    obtain ⟨w,y,yp,fw,last,count,len⟩ := minimum_seed (n+1)
    obtain ⟨s,x,xp,unit,fs,atOne,odds,short⟩ := after_first_odd yp fw last count
    obtain ⟨u,z,zp,fu,atX,newOdds,newLen⟩ := supply x xp unit
    have combined := (follows_append u s z).2 ⟨fu,atX ▸ fs⟩
    have final : T^[(u++s).length] z = 1 := by
      rw [List.length_append, Nat.add_comm, Function.iterate_add_apply, atX, atOne]
    have total : oddCount (u++s) = n+1+d := by rw [TernaryTransport.oddCount_append, newOdds, odds]; omega
    have cap := inverseHalvings_le_of_path zp combined final total.ge
    rw [total, List.length_append] at cap
    omega

/-- A first trip to 1 with exactly v odd steps and at most e even steps. -/
def FirstSeed (v e : ℕ) : Prop :=
  ∃ (y t : ℕ), 0 < y ∧ FirstHit y t ∧ oddCount (itinerary t y) = v ∧ t ≤ v+e

private theorem trim_first_seed {v y t : ℕ} (yp : 0 < y) (first : FirstHit y t)
    (count : v ≤ oddCount (itinerary t y)) : FirstSeed v (t-oddCount (itinerary t y)) := by
  induction t generalizing y with
  | zero =>
    have vv : v = 0 := by simpa [itinerary,oddCount] using count
    exact ⟨y,0,yp,first,by simp [itinerary,oddCount,vv],by omega⟩
  | succ t ih =>
    have plenty : oddCount (itinerary (t+1) y) ≤ t+1 := by
      simpa [itinerary_length] using CheckpointInverseTree.oddCount_le_length (itinerary (t+1) y)
    by_cases eqn : oddCount (itinerary (t+1) y) = v
    · exact ⟨y,t+1,yp,first,eqn,by omega⟩
    · have delta : oddCount (itinerary (t+1) y) = oddCount (itinerary t (T y)) ∨
          oddCount (itinerary (t+1) y) = oddCount (itinerary t (T y))+1 := by
        by_cases even : y%2=0 <;> simp [itinerary,oddCount,even]
      have next : FirstHit (T y) t := by
        refine ⟨by simpa only [Function.iterate_succ_apply] using first.1, ?_⟩
        intro i hi
        simpa only [Function.iterate_succ_apply] using first.2 (i+1) (by omega)
      obtain ⟨z,l,zp,arrival,odds,clock⟩ := ih (T_pos yp) next (by omega)
      exact ⟨z,l,zp,arrival,odds,by omega⟩

private theorem padding_lt_of_interval {v d y t k : ℕ} (yp : 0 < y) (first : FirstHit y t)
    (depth : oddCount (itinerary t y)+k = v+d) (clock : t+2*k ≤ v+d+inverseHalvings (v+d))
    (improvement : inverseHalvings (v+d) < inverseHalvings v+d) : k < d := by
  by_contra! many
  let l := t+2*(k-d)
  have atOne : T^[l] y = 1 := by
    rw [show l = 2*(k-d)+t by dsimp [l]; omega, Function.iterate_add_apply, first.1,
      (root_laps (k-d)).1]
  have count : oddCount (itinerary l y) = v := by
    rw [show l = t+2*(k-d) from rfl, itinerary_append,
      TernaryTransport.oddCount_append, first.1, (root_laps (k-d)).2]
    omega
  have lower := inverseHalvings_le_of_path yp (follows_itinerary l y)
    (by simpa [itinerary_length] using atOne) count.ge
  have fits : v ≤ l := by
    simpa [itinerary_length,count] using CheckpointInverseTree.oddCount_le_length (itinerary l y)
  rw [itinerary_length,count] at lower
  dsimp [l] at lower fits
  omega

/-- Every optimal path, at every depth, makes fewer than d laps after its first
arrival. The same bound applies to all possible minimizers. -/
theorem optimal_padding_lt {d h v y t k : ℕ} (supply : UnitSupply (d+1) h) (saving : h < d)
    (yp : 0 < y) (first : FirstHit y t) (depth : oddCount (itinerary t y)+k = v)
    (clock : t+2*k ≤ v+inverseHalvings v) : k < d := by
  by_cases enough : d ≤ v
  · have eqn := Nat.sub_add_cancel enough
    apply padding_lt_of_interval (v:=v-d) (d:=d) yp first (by omega) (by simpa only [eqn] using clock)
    have upper := halving_interval supply (v-d)
    omega
  · omega

/-- At a depth where the minimum even cost stays flat, it is attained by a
first trip with no padding at all. -/
theorem first_arrival_at_flat (v : ℕ) (flat : inverseHalvings (v+1) = inverseHalvings v) :
    FirstSeed (v+1) (inverseHalvings (v+1)) := by
  obtain ⟨w,y,yp,fw,last,odds,length⟩ := minimum_seed (v+1)
  obtain ⟨t,k,first,time,split⟩ := split_at_one last
  have depth := split.symm.trans ((congrArg oddCount (ParityShift.word_of_follows _ _ fw)).trans odds)
  have noLaps := padding_lt_of_interval yp first depth (by omega) (by omega)
  exact ⟨y,t,yp,first,by omega,by omega⟩

/-- A single uniform block saving implies that every exact odd depth admits
a genuine first arrival within h halvings of its padded optimum. -/
theorem first_arrival_within {d h : ℕ} (supply : UnitSupply (d+1) h) (saving : h < d)
    (v : ℕ) : FirstSeed v (inverseHalvings v + h) := by
  obtain ⟨w,y,yp,fw,last,odds,length⟩ := minimum_seed (v+d)
  obtain ⟨t,k,first,time,split⟩ := split_at_one last
  have depth := split.symm.trans ((congrArg oddCount (ParityShift.word_of_follows _ _ fw)).trans odds)
  have short := optimal_padding_lt supply saving yp first depth (by omega)
  have upper := halving_interval supply v
  have enough : v ≤ oddCount (itinerary t y) := by omega
  obtain ⟨z,l,zp,arrive,count,clock⟩ := trim_first_seed yp first enough
  exact ⟨z,l,zp,arrive,count,by omega⟩

private theorem FirstSeed.lower {v e : ℕ} (seed : FirstSeed v e) : inverseHalvings v ≤ e := by
  obtain ⟨y,t,yp,first,count,clock⟩ := seed
  have low := inverseHalvings_le_of_path yp (follows_itinerary t y)
    (by simpa [itinerary_length] using first.1) count.ge
  rw [itinerary_length,count] at low
  omega

/-- The coefficients available at every depth are unchanged when the paths
must arrive at 1 for the first time at that exact odd count. -/
theorem uniform_coefficient_iff_first_arrivals {d h : ℕ}
    (supply : UnitSupply (d+1) h) (saving : h < d) (c : ℝ) :
    UniformCoefficient c ↔ ∃ B : ℝ, ∀ v : ℕ, 1 ≤ v →
      ∃ e : ℕ, FirstSeed v e ∧ (e:ℝ)*depthScale ≤ c*v+B := by
  rw [uniform_coefficient_iff]
  have pos : 0 ≤ depthScale := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  constructor
  · rintro ⟨B, cost⟩
    refine ⟨B+h*depthScale, fun v hv =>
      ⟨_, first_arrival_within supply saving v, ?_⟩⟩
    push_cast
    linarith only [cost v hv]
  · rintro ⟨B, cost⟩
    refine ⟨B,fun v hv => ?_⟩
    obtain ⟨e, first, paid⟩ := cost v hv
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast first.lower) pos).trans paid

/-- The first-arrival odd count of a candidate start must be exactly v. -/
def firstStarts (v : ℕ) : Set ℕ :=
  {y | 0 < y ∧ ∃ t, FirstHit y t ∧ oddCount (itinerary t y) = v}

noncomputable def leastFirstStart (v : ℕ) : ℕ := sInf (firstStarts v)

/-- The logarithm of the smallest start for the exact first-arrival depth
approximates the excess on both sides, including the affine correction. -/
theorem least_first_start_bounds {d h : ℕ} (supply : UnitSupply (d+1) h) (saving : h < d) (v : ℕ) :
    let excess := (inverseHalvings v:ℝ)*Real.log 2 - v*(Real.log 3-Real.log 2)
    excess - Real.log ((v:ℝ)+1)/6 ≤ Real.log (leastFirstStart v) ∧
      Real.log (leastFirstStart v) ≤ excess + h*Real.log 2 := by
  obtain ⟨y,t,yp,first,count,clock⟩ := first_arrival_within supply saving v
  have mem : y ∈ firstStarts v := ⟨yp,t,first,count⟩
  have minimal : leastFirstStart v ≤ y := Nat.sInf_le mem
  obtain ⟨mp,u,arrive,odds⟩ := (show leastFirstStart v ∈ firstStarts v from Nat.sInf_mem ⟨y,mem⟩)
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have lower := (show FirstSeed v (u-v) from ⟨_,u,mp,arrive,odds,by
        have le := CheckpointInverseTree.oddCount_le_length (itinerary u (leastFirstStart v))
        rw [odds,itinerary_length] at le; omega⟩).lower
    have fit : v ≤ u := by
      simpa [itinerary_length,odds] using CheckpointInverseTree.oddCount_le_length (itinerary u (leastFirstStart v))
    have len : (inverseHalvings v:ℝ)+v ≤ u := by exact_mod_cast (by omega : inverseHalvings v+v ≤ u)
    have tau := first_hit_clock mp arrive
    dsimp only at tau ⊢
    rw [odds] at tau
    linarith only [tau,mul_le_mul_of_nonneg_right len lp.le]
  · have aff := affine_certificate _ y (follows_itinerary t y)
    rw [itinerary_length,first.1,Nat.mul_one,count] at aff
    have power : (3:ℝ)^v*y ≤ 2^t := by exact_mod_cast (by omega : 3^v*y ≤ 2^t)
    have logged := Real.log_le_log (by positivity) power
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at logged
    have len : (t:ℝ) ≤ v+(inverseHalvings v:ℝ)+h := by exact_mod_cast (by omega : t ≤ v+inverseHalvings v+h)
    have order := Real.log_le_log (by exact_mod_cast mp : 0 < (leastFirstStart v:ℝ))
      (by exact_mod_cast minimal : (leastFirstStart v:ℝ) ≤ y)
    linarith only [logged,order,mul_le_mul_of_nonneg_right len lp.le]

/-- Only first visits at the exact prescribed odd depth are needed to compute
the asymptotic merger coefficient. No initial or terminal loops are counted. -/
theorem coefficient_eq_exact_first_start_rate {d h : ℕ}
    (supply : UnitSupply (d+1) h) (saving : h < d) :
    sInf {c : ℝ | UniformCoefficient c} = depthScale *
      ((Real.log 3-Real.log 2)/Real.log 2 +
       limsup (fun v : ℕ => Real.log (leastFirstStart v)/((v:ℝ)*Real.log 2)) atTop) := by
  let a := (Real.log 3-Real.log 2)/Real.log 2
  let f (v : ℕ) : ℝ := (inverseHalvings v:ℝ)/v
  let delta (v : ℕ) := Real.log (leastFirstStart v)/((v:ℝ)*Real.log 2) - f v
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have bounds : ∀ᶠ v : ℕ in atTop,
      -a-(Real.log ((v:ℝ)+1)/v)/(6*Real.log 2) ≤ delta v ∧ delta v ≤ -a+h/v := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with v hv
    have vp : 0 < (v:ℝ) := by exact_mod_cast hv
    obtain ⟨lo,hi⟩ := least_first_start_bounds supply saving v
    dsimp [a,delta,f]
    constructor <;> field_simp [vp.ne',lp.ne'] <;> linarith only [lo,hi]
  have dl : Tendsto delta atTop (𝓝 (-a)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (bounds.mono fun _ b => b.1) (bounds.mono fun _ b => b.2)
    · simpa using (tendsto_const_nhds (x := -a)).sub (small_log_per_depth.div_const (6*Real.log 2))
    · simpa using (tendsto_const_div_atTop_nhds_zero_nat (h:ℝ)).const_add (-a)
  have lo : atTop.IsBoundedUnder (· ≥ ·) f := isBoundedUnder_of_eventually_ge (a:=0)
    (.of_forall fun v => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hi : atTop.IsBoundedUnder (· ≤ ·) f := by
    apply isBoundedUnder_of_eventually_le (a:=1)
    filter_upwards [eventually_ge_atTop (1:ℕ)] with v hv
    apply (div_le_iff₀ (by exact_mod_cast hv : 0 < (v:ℝ))).2
    have bound := (show inverseHalvings v ≤ v by
      obtain ⟨w,y,yp,fw,last,odds,len⟩ := loop_seed v
      have := inverseHalvings_le_of_path yp fw last odds.ge; omega)
    simpa using (show (inverseHalvings v:ℝ) ≤ v by exact_mod_cast bound)
  have split : (fun v : ℕ => Real.log (leastFirstStart v)/((v:ℝ)*Real.log 2)) = f+delta := by
    funext v; change _ = f v+(_-f v); ring
  have lim : limsup (f+delta) atTop = limsup f atTop - a := by
    apply le_antisymm
    · simpa [dl.limsup_eq,sub_eq_add_neg] using
        (limsup_add_le lo hi dl.isBoundedUnder_ge.isCoboundedUnder_le dl.isBoundedUnder_le)
    · simpa [dl.liminf_eq,sub_eq_add_neg] using
        (le_limsup_add hi lo.isCoboundedUnder_le dl.isBoundedUnder_le dl.isBoundedUnder_ge)
  rw [optimal_coefficient_eq_limsup,split,lim]
  change _ = depthScale*(a+(limsup f atTop-a))
  ring

end Collatz.InverseHeightScales
