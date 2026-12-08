module

public import RankedGap.ParityPacking

@[expose] public section

/-! Convert a crossing bound at powers of two to a record bound at every
sufficiently large time. Integer powers suffice for all rational exponents. -/

namespace Collatz.ParityPacking

open Filter ParityFrequency DecimalSwitching

private theorem square_le_two_pow (j : ℕ) (hj : 4 ≤ j) : j*j ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_self_le_mul_self hj]

private theorem record_from_scales (f : ℕ → ℕ) {c L : ℝ}
    (crossing : ∃ N : ℕ, ∀ m k : ℕ, 0<m → 0<k → N ≤ m*k →
      L+c*m < Real.log k → ∃ i<k, 2^m ≤ f (m*i))
    (a b : ℕ) (hb : 0<b) (rate : a*c < b*Real.log 2) :
    ∀ᶠ n : ℕ in atTop, ∃ i<n, n^a ≤ (f i)^b := by
  obtain ⟨N,H⟩ := crossing
  let g := (b:ℝ)*Real.log 2-a*c
  have gp : 0<g := sub_pos.mpr rate
  obtain ⟨t,ht⟩ := exists_nat_gt ((a+1 : ℝ)*c/g)
  have tgap := (div_lt_iff₀ gp).mp ht
  let A := a*t+a+1
  let K := b*t
  let B := K+1
  have Ap : 0<A := by dsimp [A]; omega
  have Bp : 0<B := by dsimp [B]; omega
  have dim : a*B+1 ≤ b*A := by
    dsimp [A,B,K]
    nlinarith [Nat.mul_le_mul_right (a+1) hb]
  have slope : 0 < (K:ℝ)*Real.log 2-(A:ℝ)*c := by
    dsimp [K,A]
    push_cast
    dsimp [g] at tgap
    linarith
  obtain ⟨j₀,hj₀⟩ := exists_nat_gt (L/((K:ℝ)*Real.log 2-(A:ℝ)*c))
  have room := (div_lt_iff₀ slope).mp hj₀
  let J := max (max (max (max 4 A) N) (a*B)) j₀
  let base := 2^B
  have bp : 1 < base := Nat.one_lt_pow Bp.ne' (by decide)
  filter_upwards [Ici_mem_atTop (base^J)] with n hn
  change base^J ≤ n at hn
  have np : 0<n := (Nat.pow_pos (Nat.zero_lt_of_lt bp)).trans_le hn
  let j := Nat.log base n
  have large : J≤j := (Nat.le_log_iff_pow_le bp np.ne').2 hn
  have j4 : 4≤j := by dsimp [J] at large; omega
  have ja : A≤j := by dsimp [J] at large; omega
  have jn : N≤j := by dsimp [J] at large; omega
  have jb : a*B≤j := by dsimp [J] at large; omega
  have jz : j₀≤j := by dsimp [J] at large; omega
  let m := A*j
  let k := 2^(K*j)
  have mp : 0<m := Nat.mul_pos Ap (by omega)
  have kp : 0<k := Nat.pow_pos (by decide)
  have jle : j≤m := by simpa [m] using Nat.mul_le_mul_right j Ap
  have enough : N≤m*k := jn.trans (jle.trans (Nat.le_mul_of_pos_right m kp))
  have logk : Real.log k = ((K:ℝ)*j)*Real.log 2 := by simp [k, Real.log_pow]
  have timed : L+c*m < Real.log k := by
    have jr : (j₀:ℝ) ≤ j := by exact_mod_cast jz
    have more := mul_le_mul_of_nonneg_right jr slope.le
    rw [logk]
    dsimp [m]
    push_cast
    linarith
  obtain ⟨i,ik,record⟩ := H m k mp kp enough timed
  have cap : m*k ≤ base^j := by
    have scale : m≤2^j := (Nat.mul_le_mul_right j ja).trans (square_le_two_pow j j4)
    calc m*k ≤ 2^j * 2^(K*j) := Nat.mul_le_mul_right k scale
         _ = base^j := by rw [← pow_add]; dsimp [base,B]; rw [← pow_mul]; congr 1; ring
  have index : m*i<n := (Nat.mul_lt_mul_of_pos_left ik mp).trans_le
    (cap.trans (Nat.pow_log_le_self base np.ne'))
  have expBound : B*(j+1)*a ≤ m*b := by
    have z := Nat.mul_le_mul_right j dim
    dsimp [m]
    nlinarith
  refine ⟨m*i, index, ?_⟩
  calc n^a ≤ (base^(j+1))^a := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self bp n).le _
       _ = 2^(B*(j+1)*a) := by simp [base,pow_mul]
       _ ≤ 2^(m*b) := Nat.pow_le_pow_right (by decide) expBound
       _ = (2^m)^b := pow_mul _ _ _
       _ ≤ _ := Nat.pow_le_pow_left record _

/-- Every exponent below two is eventually attained by the running maximum
when the limiting decimal visit rate equals its lower bound. -/
theorem records_at_decimal_floor {x : ℕ} (hx : 0<x)
    (esc : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (decimal : Tendsto (fun n : ℕ => (decimalVisits n x : ℝ)/n) atTop (nhds escapeFloor))
    (a b : ℕ) (hb : 0<b) (exponent : a<2*b) :
    ∀ᶠ n : ℕ in atTop, ∃ i<n, n^a ≤ (T^[i] x)^b := by
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ar : (a:ℝ) < 2*b := by exact_mod_cast exponent
  let gap := ((b:ℝ)*Real.log 2-a*(Real.log 2/2))/(a+1)
  have gp : 0<gap := div_pos (by nlinarith [mul_lt_mul_of_pos_right ar l]) (by positivity)
  let c := Real.log 2/2 + gap/2
  have hc : Real.log 2/2 < c := by dsimp [c]; linarith
  have eq : gap*((a:ℝ)+1)=(b:ℝ)*Real.log 2-a*(Real.log 2/2) := div_mul_cancel₀ _ (by positivity)
  apply record_from_scales (fun i => T^[i] x)
    (scale_at_decimal_floor hx esc decimal hc) a b hb
  dsimp [c]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) gp.le]

/-- The same record theorem for the Bernoulli entropy inequality, with any
admissible tilt p and any guaranteed lower fraction of odd steps. -/
theorem records_of_odd_floor {x : ℕ} (hx : 0<x)
    (esc : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    {s p : ℝ} (hs : s < critical) (hp : 1/2<p) (hq : p<1)
    (a b : ℕ) (hb : 0<b)
    (rate : a*(-(s*Real.log p+(1-s)*Real.log (1-p))) < b*Real.log 2) :
    ∀ᶠ n : ℕ in atTop, ∃ i<n, n^a ≤ (T^[i] x)^b := by
  have h := escaping_scale hx esc hs hp hq
  apply record_from_scales (fun i => T^[i] x) (L:=0) _ a b hb rate
  simpa using h

/-- The entropy at the critical odd fraction gives a record exponent on every
escaping integer orbit, with no assumptions about residue frequencies. -/
theorem escaping_records {x : ℕ} (hx : 0<x) (esc : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (a b : ℕ) (hb : 0<b)
    (rate : a*(-(critical*Real.log critical+(1-critical)*Real.log (1-critical))) < b*Real.log 2) :
    ∀ᶠ n : ℕ in atTop, ∃ i<n, n^a ≤ (T^[i] x)^b := by
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have high : critical<1 := (div_lt_one l3).2 (Real.log_lt_log (by norm_num) (by norm_num))
  have low : 1/2 < critical := by
    apply (lt_div_iff₀ l3).2
    have h := Real.log_lt_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)<2^2)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  let G := Real.log critical-Real.log (1-critical)
  have gp : 0<G := sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))
  let h := -(critical*Real.log critical+(1-critical)*Real.log (1-critical))
  let u := ((b:ℝ)*Real.log 2-a*h)/(a+1)
  have den : 0 < (a:ℝ)+1 := by positivity
  have up : 0<u := div_pos (sub_pos.mpr rate) den
  have eq : u*((a:ℝ)+1)=(b:ℝ)*Real.log 2-a*h := div_mul_cancel₀ _ den.ne'
  let s := critical-u/G
  have below : s<critical := sub_lt_self _ (div_pos up gp)
  apply records_of_odd_floor hx esc below low high a b hb
  have shift : u/G*G=u := div_mul_cancel₀ _ gp.ne'
  have changeH : -(s*Real.log critical+(1-s)*Real.log (1-critical)) = h+u := by
    dsimp only [s,h]
    unfold G at shift
    change -( (critical-u/(Real.log critical-Real.log (1-critical)))*Real.log critical+
      (1-(critical-u/(Real.log critical-Real.log (1-critical))))*Real.log (1-critical)) = _
    linarith
  rw [changeH]
  linarith

end Collatz.ParityPacking
