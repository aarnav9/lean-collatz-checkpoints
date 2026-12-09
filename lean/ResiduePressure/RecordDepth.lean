module

public import ResiduePressure.ValuationWindows
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! How far the valuation depths may grow at a given record height. -/

namespace Collatz.ValuationWindowPacking

open Finset ParityFrequency ResiduePressure

private theorem start_correction {x R m k : ℕ} (hx : 0<x) (xp : x≤R) (fits : R<2^m) (many : m≤k) :
    (Real.log critical-Real.log (1-critical))/Real.log 3*(Real.log x+Real.log (R+1)) ≤ 2*k := by
  have pos := critical_range
  have ppos : 0<critical := by linarith only [pos.1]
  have l3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  have twoThirds : critical < 2/3 := by
    unfold critical
    apply (div_lt_iff₀ l3).mpr
    have h := Real.log_lt_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3<3^2)
    rw [Real.log_pow,Real.log_pow] at h
    push_cast at h
    linarith
  have coeff : (Real.log critical-Real.log (1-critical))/Real.log 3 ≤ 1 := by
    apply (div_le_one l3).mpr
    rw [← Real.log_div ppos.ne' (by linarith only [pos.2] : 1-critical≠0)]
    apply Real.log_le_log (div_pos ppos (sub_pos.mpr pos.2))
    apply (div_le_iff₀ (by linarith only [pos.2])).mpr
    linarith
  have lx : Real.log x ≤ Real.log (R+1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_add_right_of_le xp)
  have rbound : (R:ℝ)+1 ≤ (2:ℝ)^m := by exact_mod_cast fits
  have logR := Real.log_le_log (by positivity : (0:ℝ)<R+1) rbound
  rw [Real.log_pow] at logR
  have le2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have overhead : (Real.log critical-Real.log (1-critical))/Real.log 3*
      (Real.log x+Real.log (R+1)) ≤ 2*k := by
    have h := mul_le_mul_of_nonneg_right coeff (show 0≤Real.log x+Real.log (R+1) from
      add_nonneg (Real.log_nonneg (by exact_mod_cast hx)) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) R])))
    have mk : (m:ℝ) ≤ k := by exact_mod_cast many
    linarith only [h,lx,logR,mul_le_mul_of_nonneg_left le2 (Nat.cast_nonneg (α:=ℝ) m),mk]
  exact overhead

open Filter

/-- The allowed excess of the record exponent is proportional to p^(a+b).
This yields an adaptive growing depth even without a prescribed convergence
rate to the critical exponent. The time threshold is uniform in the start. -/
theorem depth_visits_with_deficit {A B ε : ℝ} (hA : 0≤A) (hB : 0≤B) (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {x R a b : ℕ}, 0<x → 0<a →
      Set.InjOn (fun i : ℕ => T^[i] x) ↑(range n) → (∀ i<n, T^[i] x≤R) →
      entropy critical/Real.log 2 * Real.log ((R:ℝ)+1) ≤
        Real.log n+A*Real.log (Real.log n)+B +
          (1-critical)/(16*entropy critical)*Real.log n*critical^(a+b) →
      ((a+b:ℕ):ℝ)*(-Real.log critical) ≤ (1-ε)*Real.log (Real.log n) →
      (n:ℝ)*(1-critical)*critical^(a+b) ≤
        16*(visits (fun y => 2^a*3^b ∣ y+1) n x:ℝ)*Real.log 2 := by
  let p := critical
  let H := entropy p
  have rangeP := critical_range
  have pp : 0<p := by dsimp [p]; linarith only [rangeP.1]
  have pq : p<1 := rangeP.2
  have Hp : 0<H := by
    have hp := mul_neg_of_pos_of_neg pp (Real.log_neg pp pq)
    have hq := mul_neg_of_pos_of_neg (sub_pos.mpr pq) (Real.log_neg (sub_pos.mpr pq) (by linarith only [pp]))
    dsimp [H,entropy]; linarith only [hp,hq]
  have lp : 0< -Real.log p := neg_pos.mpr (Real.log_neg pp pq)
  let L := 1/(-Real.log p)
  let D := A+2*L*H
  let W := (1-p)/(16*H)
  have Wp : 0<W := div_pos (sub_pos.mpr pq) (by positivity)
  let C := 1+(1+D+B+W)/H
  let K := D+1+(B+Real.log (2*C)+2)
  have Lp : 0<L := one_div_pos.mpr lp
  have Dp : 0≤D := by dsimp [D]; positivity
  have Cp : 1≤C := by dsimp [C]; linarith [div_nonneg (show 0≤1+D+B+W by linarith) Hp.le]
  have Cpos : 0<C := by linarith only [Cp]
  have logC := Real.log_nonneg (show 1≤2*C by linarith only [Cp])
  have Kp : 0<K := by dsimp [K]; linarith only [Dp,hB,logC]
  have constant : 0<(1-p)/(16*H*K) := div_pos (sub_pos.mpr pq) (by positivity)
  have growth : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [growth.eventually ((isLittleO_log_rpow_atTop he).bound constant),
    growth.eventually_ge_atTop (Real.exp 1),growth.eventually_ge_atTop (6*C^2),
    eventually_ge_atTop (1:ℕ)] with n small large room npos
  intro x R a b hx ha inj height cap depth
  let t := Real.log (n:ℝ)
  let d := a+b
  have tp : 0<t := (Real.exp_pos _).trans_le large
  have t1 : 1≤t := le_trans (Real.one_le_exp (by norm_num)) large
  have logt : 1≤Real.log t := (Real.le_log_iff_exp_le tp).mpr large
  change ‖Real.log t‖ ≤ (1-p)/(16*H*K)*‖t^ε‖ at small
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith only [logt]),Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg tp.le _)] at small
  change (d:ℝ)*(-Real.log p) ≤ (1-ε)*Real.log t at depth
  let extra := W*t*p^d
  have extra0 : 0≤extra := by dsimp [extra]; positivity
  have extraTop : extra≤W*t := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ pp.le pq.le (n:=d)) (mul_nonneg Wp.le tp.le)
  change H/Real.log 2 * Real.log ((R:ℝ)+1) ≤ t+A*Real.log t+B+extra at cap
  have dp : 0<d := by dsimp [d]; omega
  have dsize : (d:ℝ)≤L*Real.log t := by
    have bnd : (d:ℝ)*(-Real.log p)≤Real.log t := by
      linarith only [depth,mul_nonneg he.le (by linarith only [logt] : 0≤Real.log t)]
    simpa only [L,one_div,div_eq_inv_mul,mul_one] using (le_div_iff₀ lp).mpr bnd
  let U := t+A*Real.log t+B+extra
  have Up : 0<U := by
    dsimp [U]; linarith only [tp,hB,extra0,mul_nonneg hA (by linarith only [logt] : 0≤Real.log t)]
  let scale := 2*(d:ℝ)*H
  have sc : 0<scale := by dsimp [scale]; positivity
  let l := ⌊U/scale⌋₊+1
  let m := 2*d*l
  let k := n/m
  have lpos : 0<l := Nat.succ_pos _
  have mp : 0<m := Nat.mul_pos (by omega) lpos
  have bracket : U < (m:ℝ)*H ∧ (m:ℝ)*H ≤ U+scale := by
    have low := (div_lt_iff₀ sc).mp (Nat.lt_floor_add_one (U/scale))
    have high := (le_div_iff₀ sc).mp (Nat.floor_le (div_nonneg Up.le sc.le))
    dsimp [m,l]
    push_cast
    dsimp [scale] at *
    constructor <;> linarith only [low,high]
  have base : t ≤ (m:ℝ)*H := by
    have u : t≤U := by dsimp [U]; linarith only [hB,extra0,mul_nonneg hA (by linarith only [logt] : 0≤Real.log t)]
    exact u.trans bracket.1.le
  have ceiling : (m:ℝ)*H ≤ t+D*Real.log t+B+extra := by
    dsimp [D]
    have w := mul_le_mul_of_nonneg_right dsize Hp.le
    dsimp [U,scale] at bracket
    linarith only [bracket.2,w]
  have log2pos := Real.log_pos (by norm_num : (1:ℝ)<2)
  have fits : R<2^m := by
    have mat : Real.log ((R:ℝ)+1) < (m:ℝ)*Real.log 2 := by
      have lo : H/Real.log 2*Real.log ((R:ℝ)+1)<(m:ℝ)*H := cap.trans_lt bracket.1
      rw [div_mul_eq_mul_div] at lo
      have ls := (div_lt_iff₀ log2pos).mp lo
      apply (mul_lt_mul_iff_right₀ Hp).mp
      linarith only [ls]
    rw [← Real.log_pow] at mat
    have ord := (Real.log_lt_log_iff (by positivity) (by positivity)).mp mat
    have nat : R+1<2^m := by exact_mod_cast ord
    omega
  have mTop : (m:ℝ)≤C*t := by
    apply (mul_le_mul_iff_left₀ Hp).mp
    have id : C*H = H+1+D+B+W := by dsimp [C]; field_simp; ring
    have bnd := mul_le_mul_of_nonneg_left (Real.log_le_self tp.le) Dp
    have bndB := mul_le_mul_of_nonneg_left t1 hB
    nlinarith only [ceiling,extraTop,bnd,bndB,congrArg (·*t) id,mul_nonneg Hp.le tp.le]
  have mSquare : m*m≤n := by
    have e := Real.pow_div_factorial_le_exp t tp.le 3
    rw [show Real.exp t=(n:ℝ) from Real.exp_log (by exact_mod_cast npos)] at e
    norm_num at e
    change 6*C^2≤t at room
    have lhs := mul_le_mul mTop mTop (Nat.cast_nonneg (α:=ℝ) m) (mul_nonneg Cpos.le tp.le)
    exact_mod_cast (show (m:ℝ)*m≤n by nlinarith only [lhs,e,mul_le_mul_of_nonneg_right room (sq_nonneg t)])
  have mk : m≤k := (Nat.le_div_iff_mul_le mp).mpr mSquare
  have kp := mp.trans_le mk
  have usable : m≤n := (Nat.le_mul_of_pos_right m mp).trans mSquare
  have rounded : (n:ℝ)≤2*(m:ℝ)*k := by
    have lower : m≤m*k := Nat.le_mul_of_pos_right _ kp
    have modlt := Nat.mod_lt n mp
    have id := Nat.mod_add_div n m
    change n%m+m*k=n at id
    exact_mod_cast (show n ≤ 2*m*k by nlinarith only [id,modlt,lower])
  have logs := Real.log_le_log (show (0:ℝ)<n by exact_mod_cast npos) rounded
  rw [Real.log_mul (by positivity) (by positivity)] at logs
  have lm := Real.log_le_log (by positivity : (0:ℝ)<2*m)
    (show 2*(m:ℝ)≤(2*C)*t by linarith only [mTop])
  rw [Real.log_mul (by positivity) tp.ne'] at lm
  have slack : (m:ℝ)*H-Real.log k+2 ≤ K*Real.log t+extra := by
    change t ≤ Real.log (2*(m:ℝ))+Real.log k at logs
    have h := mul_le_mul_of_nonneg_left logt (show 0≤B+Real.log (2*C)+2 by linarith only [hB,logC])
    dsimp [K]
    linarith only [ceiling,lm,logs,h]
  have power : t^ε ≤ t*p^d := calc
    _ = Real.exp (Real.log t*ε) := Real.rpow_def_of_pos tp ε
    _ ≤ Real.exp (Real.log t+(d:ℝ)*Real.log p) := Real.exp_le_exp.mpr (by linarith only [depth])
    _ = _ := by rw [Real.exp_add,← Real.log_pow,Real.exp_log tp,Real.exp_log (by positivity)]
  have gain : 16*(K*Real.log t) ≤ (m:ℝ)*(1-p)*p^d := by
    rw [div_mul_eq_mul_div] at small
    have sub := (le_div_iff₀ (by positivity : 0<16*H*K)).mp small
    have ht := mul_le_mul_of_nonneg_right base (pow_nonneg pp.le d)
    have hb := mul_le_mul_of_nonneg_left (power.trans ht) (sub_pos.mpr pq).le
    apply (mul_le_mul_iff_left₀ Hp).mp
    linarith only [sub,hb]
  have extraBound : 16*extra ≤ (m:ℝ)*(1-p)*p^d := by
    have bnd := mul_le_mul_of_nonneg_right base (mul_nonneg (sub_pos.mpr pq).le (pow_nonneg pp.le d))
    have id : 16*extra*H = t*((1-p)*p^d) := by dsimp [extra,W]; field_simp
    apply (mul_le_mul_iff_left₀ Hp).mp
    linarith only [id,bnd]
  have xp : x≤R := by simpa using height 0 npos
  have overhead := start_correction hx xp fits mk
  apply moving_hits_by_time ha lpos hx inj height fits usable
  change 4*((k:ℝ)*((m:ℝ)*H-Real.log k)+_) ≤ (k:ℝ)*l*(d:ℝ)*(1-p)*p^d
  have cap2 := mul_le_mul_of_nonneg_left (show 8*((m:ℝ)*H-Real.log k+2) ≤ (m:ℝ)*(1-p)*p^d
    by linarith only [slack,gain,extraBound]) (Nat.cast_nonneg (α:=ℝ) k)
  rw [show (m:ℝ)=2*(d:ℝ)*l by dsimp [m]; push_cast; rfl] at cap2 ⊢
  linarith only [overhead,cap2]

/-- At every sufficiently late observation whose record is within a
polylogarithmic factor of the critical power, every split up to
(1-ε) log_{1/p}(log n) has at least (1-p)n p^(a+b)/(16 log 2) visits.
The threshold is shared by all starts and all splits. -/
theorem loglog_depth_visits {A B ε : ℝ} (hA : 0≤A) (hB : 0≤B) (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {x R a b : ℕ}, 0<x → 0<a →
      Set.InjOn (fun i : ℕ => T^[i] x) ↑(range n) → (∀ i<n, T^[i] x≤R) →
      entropy critical/Real.log 2 * Real.log ((R:ℝ)+1) ≤
        Real.log n+A*Real.log (Real.log n)+B →
      ((a+b:ℕ):ℝ)*(-Real.log critical) ≤ (1-ε)*Real.log (Real.log n) →
      (n:ℝ)*(1-critical)*critical^(a+b) ≤
        16*(visits (fun y => 2^a*3^b ∣ y+1) n x:ℝ)*Real.log 2 := by
  have pp := critical_range
  have pos : 0<critical := by linarith only [pp.1]
  have qpos := sub_pos.mpr pp.2
  have Hpos : 0<entropy critical := by
    unfold entropy
    linarith only [mul_neg_of_pos_of_neg pos (Real.log_neg pos pp.2),
      mul_neg_of_pos_of_neg qpos (Real.log_neg qpos (by linarith only [pos]))]
  filter_upwards [depth_visits_with_deficit hA hB he,eventually_ge_atTop (1:ℕ)] with n hall hn
  intro x R a b hx ha inj height cap depth
  have time := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
  apply hall hx ha inj height _ depth
  exact cap.trans (le_add_of_nonneg_right (by positivity))

/-- A depth eligible for the uniform lower count at this time and height. -/
def measuredTest (n R d : ℕ) : Prop :=
  entropy critical/Real.log 2*Real.log ((R:ℝ)+1) ≤ Real.log n +
    (1-critical)/(16*entropy critical)*Real.log n*critical^d ∧
  (d:ℝ)*(-Real.log critical) ≤ Real.log (Real.log n)/2

/-- Greatest depth (up to the observation time) that the two explicit height
and word-length tests allow. The value uses only the time and observed ceiling. -/
noncomputable def measuredDepth (n R : ℕ) : ℕ := by
  classical exact Nat.findGreatest (measuredTest n R) n

/-- At the entropy reference exponent, the measured depth tends to infinity
even when the exponent approaches its limit at an unspecified rate. Every
split up to that depth receives an order n*p^(a+b) visit count. -/
theorem growing_depth_at_entropy_floor {time R : ℕ → ℕ} (late : Tendsto time atTop atTop)
    (floor : Tendsto (fun j => entropy critical/Real.log 2 * Real.log ((R j:ℝ)+1) /
      Real.log (time j)) atTop (nhds 1)) :
    Tendsto (fun j => measuredDepth (time j) (R j)) atTop atTop ∧
    ∀ᶠ j : ℕ in atTop, ∀ {x a b : ℕ}, 0<x → 0<a → a+b ≤ measuredDepth (time j) (R j) →
      Set.InjOn (fun i : ℕ => T^[i] x) ↑(range (time j)) → (∀ i<time j, T^[i] x ≤ R j) →
      (time j:ℝ)*(1-critical)*critical^(a+b) ≤
        16*(visits (fun y => 2^a*3^b ∣ y+1) (time j) x:ℝ)*Real.log 2 := by
  classical
  let p := critical
  let W := (1-p)/(16*entropy p)
  have bounds := critical_range
  have pp : 0<p := by dsimp [p]; linarith only [bounds.1]
  have pq : p<1 := bounds.2
  have qpos := sub_pos.mpr pq
  have Hp : 0<entropy p := by
    unfold entropy
    linarith only [mul_neg_of_pos_of_neg pp (Real.log_neg pp pq),
      mul_neg_of_pos_of_neg qpos (Real.log_neg qpos (by linarith only [pp]))]
  have Wp : 0<W := div_pos qpos (by positivity)
  have logTime : Tendsto (fun j => Real.log (time j:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp late)
  have doubleLog : Tendsto (fun j => Real.log (Real.log (time j:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp logTime
  have fixed (d : ℕ) : ∀ᶠ j : ℕ in atTop, d≤time j ∧ measuredTest (time j) (R j) d := by
    have margin : (1:ℝ)<1+W*p^d := lt_add_of_pos_right _ (mul_pos Wp (pow_pos pp _))
    filter_upwards [late.eventually_ge_atTop d, logTime.eventually_gt_atTop 0,
      doubleLog.eventually_ge_atTop (2*(d:ℝ)*(-Real.log p)),floor.eventually_lt_const margin] with j enough logpos depth cap
    have paid := (div_lt_iff₀ logpos).mp cap
    refine ⟨enough,?_,?_⟩
    · change entropy p/Real.log 2 * Real.log ((R j:ℝ)+1) ≤ Real.log (time j)+W*Real.log (time j)*p^d
      linarith only [paid]
    · change (d:ℝ)*(-Real.log p) ≤ Real.log (Real.log (time j))/2
      linarith only [depth]
  refine ⟨tendsto_atTop.2 (fun d => (fixed d).mono (fun _ h => Nat.le_findGreatest h.1 h.2)),?_⟩
  filter_upwards [fixed 0,logTime.eventually_gt_atTop 0,
    late.eventually (depth_visits_with_deficit (A:=0) (B:=0) (ε:=1/2) le_rfl le_rfl (by norm_num))] with j base logpos bound
  intro x a b hx ha depth inj height
  have top : measuredTest (time j) (R j) (measuredDepth (time j) (R j)) := Nat.findGreatest_spec base.1 base.2
  have goDown := pow_le_pow_of_le_one pp.le pq.le depth
  have lower := mul_le_mul_of_nonneg_left goDown (mul_nonneg Wp.le logpos.le)
  have short := mul_le_mul_of_nonneg_right (show ((a+b:ℕ):ℝ) ≤ measuredDepth (time j) (R j) by exact_mod_cast depth)
    (neg_nonneg.mpr (Real.log_neg pp pq).le)
  apply bound hx ha inj height
  · simpa only [zero_mul,add_zero] using top.1.trans (add_le_add le_rfl lower)
  · have lim := short.trans top.2
    convert lim using 1
    ring

private theorem log_ratio_certificate {r s a b : ℕ} (hr : 0<r)
    (check : 2^a*r^b<s^b) :
    (a:ℝ)*Real.log 2 < (b:ℝ)*(Real.log s-Real.log r) := by
  have h := Real.log_lt_log (show (0:ℝ)<2^a*(r:ℝ)^b by positivity)
    (show (2:ℝ)^a*(r:ℝ)^b<(s:ℝ)^b by exact_mod_cast check)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at h
  linarith only [h]

/-- The conditional benchmark at a=b=floor(log₂(n)/23) exceeds the
inverse binary entropy at the critical odd-input fraction. -/
theorem balanced_benchmark_improves :
    Real.log 2/entropy critical < 1+Real.log (6*critical^2)/(23*Real.log 2) := by
  let p := critical
  have l2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have l3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  have scale : p*Real.log 3=Real.log 2 := div_mul_cancel₀ _ l3.ne'
  have lo : (94:ℝ)/149 < p := by
    have h := Real.log_lt_log (by norm_num : (0:ℝ)<3^94) (by norm_num : (3:ℝ)^94<2^149)
    rw [Real.log_pow,Real.log_pow] at h
    apply (mul_lt_mul_iff_left₀ l3).mp
    rw [scale]; push_cast at h; linarith
  have hi : p<(53:ℝ)/84 := by
    have h := Real.log_lt_log (by norm_num : (0:ℝ)<2^84) (by norm_num : (2:ℝ)^84<3^53)
    rw [Real.log_pow,Real.log_pow] at h
    apply (mul_lt_mul_iff_left₀ l3).mp
    rw [scale]; push_cast at h; linarith
  have pp : 0<p := by linarith only [lo]
  have qpos : 0<1-p := by linarith only [hi]
  have left := Real.log_le_log pp hi.le
  have right := Real.log_le_log qpos (show 1-p≤(55:ℝ)/149 by linarith only [lo])
  rw [Real.log_div (by norm_num) (by norm_num)] at left right
  have one := log_ratio_certificate (r:=53) (s:=84) (a:=85) (b:=128) (by decide) (by decide)
  have two := log_ratio_certificate (r:=55) (s:=149) (a:=23) (b:=16) (by decide) (by decide)
  push_cast at one two
  have lp : 85/128*Real.log 2 < -Real.log p := by linarith only [left,one]
  have lq : 23/16*Real.log 2 < -Real.log (1-p) := by linarith only [right,two]
  have ent : 500/527*Real.log 2 < entropy p := by
    unfold entropy
    linarith only [mul_lt_mul_of_pos_left lp pp,mul_lt_mul_of_pos_left lq qpos,
      mul_le_mul_of_nonneg_right hi.le l2.le,l2]
  have hpos : 0<entropy p := (mul_pos (by norm_num) l2).trans ent
  have start : Real.log 2/entropy p < 527/500 := (div_lt_iff₀ hpos).mpr (by linarith only [ent])
  have base : 6*((94:ℝ)/149)^2 ≤ 6*p^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) lo.le 2) (by norm_num)
  have high : (2:ℝ)^5 < (6*p^2)^4 := lt_of_lt_of_le (by norm_num : (2:ℝ)^5 < (6*((94:ℝ)/149)^2)^4)
    (pow_le_pow_left₀ (by norm_num) base 4)
  have weight := Real.log_lt_log (by norm_num : (0:ℝ)<2^5) high
  rw [Real.log_pow,Real.log_pow] at weight
  push_cast at weight
  have next : (5:ℝ)/92 < Real.log (6*p^2)/(23*Real.log 2) :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith only [weight])
  change Real.log 2/entropy p < 1+Real.log (6*p^2)/(23*Real.log 2)
  linarith only [start,next]

end Collatz.ValuationWindowPacking
