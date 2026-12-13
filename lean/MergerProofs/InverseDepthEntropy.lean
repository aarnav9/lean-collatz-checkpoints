module

public import MergerProofs.InverseCostPacking
public import MergerProofs.DyadicOrbitCount

@[expose] public section

/-! Critical entropy and the square-root saving for the set of terminating
first-arrival odd counts represented by small positive integers. -/

namespace Collatz.InverseDepthEntropy

open Finset DyadicOrbitCount InverseCostPacking
noncomputable section

private def weight (m : ℕ) : ℝ := Real.exp ((m:ℝ)*entropy)/Real.sqrt ((m:ℝ)+16)

private theorem weight_pos (m : ℕ) : 0 < weight m := by dsimp [weight]; positivity

private theorem weight_step (m : ℕ) : (6/5:ℝ)*weight m ≤ weight (m+1) := by
  have root : Real.sqrt ((m:ℝ)+1+16) ≤ (5/4)*Real.sqrt ((m:ℝ)+16) := by
    nlinarith only [Real.sq_sqrt (by positivity : 0≤(m:ℝ)+16),
      Real.sq_sqrt (by positivity : 0≤(m:ℝ)+1+16),
      Real.sqrt_nonneg ((m:ℝ)+16), Real.sqrt_nonneg ((m:ℝ)+1+16), Nat.cast_nonneg (α:=ℝ) m]
  simp only [weight,Nat.cast_succ,add_mul,one_mul,Real.exp_add,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have comp := mul_le_mul_of_nonneg_right exp_entropy_lower (Real.sqrt_nonneg ((m:ℝ)+16))
  nlinarith only [mul_le_mul_of_nonneg_left root (by positivity : 0≤(6/5:ℝ)*Real.exp ((m:ℝ)*entropy)),
    mul_le_mul_of_nonneg_left comp (Real.exp_pos ((m:ℝ)*entropy)).le]

private theorem weight_growth (t b : ℕ) : (6/5:ℝ)^b*weight t ≤ weight (t+b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have step := weight_step (t+b)
    rw [Nat.add_assoc] at step
    rw [pow_succ]
    linarith only [step,mul_le_mul_of_nonneg_left ih (by norm_num : 0≤(6/5:ℝ))]

private theorem weight_sum (a k : ℕ) : ∑ j ∈ range (k+1), weight (a+j) ≤ 6*weight (a+k) := by
  induction k with
  | zero => simp; linarith only [weight_pos a]
  | succ k ih =>
    rw [sum_range_succ]
    have step := weight_step (a+k)
    rw [Nat.add_assoc] at step
    linarith only [ih,step]

private theorem weight_one (n : ℕ) : 1 ≤ 4*weight n := by
  have sqrt16 : Real.sqrt 16 = 4 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have w0 : weight 0 = 1/4 := by norm_num [weight,sqrt16]
  have g := weight_growth 0 n
  simp only [Nat.zero_add,w0] at g
  linarith only [g,one_le_pow₀ (by norm_num : (1:ℝ)≤6/5) (n:=n)]

private theorem tail_append (m k a : ℕ) : tail m k ≤ tail (m+a) (k+a) := by
  have step (n j : ℕ) : tail n j ≤ tail (n+1) (j+1) := by
    unfold tail
    rw [sum_range_succ' (fun i : ℕ => if j + 1 < i then (n+1).choose i else 0) (n+1)]
    simp only [Nat.not_lt_zero,ite_false,add_zero,Nat.add_lt_add_iff_right]
    apply sum_le_sum
    intro i _
    split <;> simp_all [Nat.choose_succ_succ]
  induction a with
  | zero => exact le_rfl
  | succ a ih => exact ih.trans (step (m+a) (k+a))

private theorem shifted_tail (t : ℕ) : tail (t+16) (Nat.log 3 (2^t)) ≤ cutoff (t+48) := by
  let k := Nat.log 3 (2^t)
  have upper : 2^(t+47) < 3^(k+32+1) := by
    rw [pow_add,show k+32+1=k+1+32 by omega,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1<3) _) (by decide) (by positivity)
  have cutoffIndex : Nat.log 3 (2^(t+47)) ≤ k+32 := by
    by_contra! bad
    have := (Nat.pow_le_pow_right (by decide : 0<3) bad).trans
      (Nat.pow_log_le_self 3 (by positivity : 0<2^(t+47)).ne')
    omega
  have mono : tail (t+48) (k+32) ≤ tail (t+48) (Nat.log 3 (2^(t+47))) := by
    unfold tail
    apply sum_le_sum
    intro j _
    split_ifs <;> omega
  exact ((tail_append (t+16) k 32).trans mono).trans (Nat.le_add_left ..)

private theorem smaller_scale {t k j : ℕ} (lg : k = Nat.log 3 (2^t)) (leq : j≤k) :
    k≤t ∧ 3^j ≤ 2^(t-k+j) := by
  have fit : 3^k ≤ 2^t := lg ▸ Nat.pow_log_le_self 3 (by positivity : 0<2^t).ne'
  have low : 2^k ≤ 2^t := (Nat.pow_le_pow_left (by decide : 2≤3) k).trans fit
  have kt : k≤t := by
    by_contra! bad
    exact (Nat.not_lt_of_ge low) (Nat.pow_lt_pow_right (by decide : 1<2) bad)
  refine ⟨kt, Nat.le_of_mul_le_mul_left (c:=2^(k-j)) ?_ (by positivity)⟩
  calc
    _ ≤ 3^(k-j)*3^j := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) _)
    _ = 3^k := by rw [← pow_add,Nat.sub_add_cancel leq]
    _ ≤ 2^t := fit
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- The set of distinct exact first-arrival depths among starts below 2^m
has critical entropy growth divided by sqrt(m+16), uniformly at every m. -/
theorem first_depth_sqrt :
    ∃ C : ℝ, 0<C ∧ ∀ m : ℕ,
      ((depths (2^m)).card:ℝ)*Real.sqrt ((m:ℝ)+16) ≤ C*Real.exp ((m:ℝ)*entropy) := by
  obtain ⟨A,ap,tailCap⟩ := cutoff_sqrt_bound
  let B := A*Real.exp (32*entropy)
  let C := 4*2^16+2*(24+B)
  have bp : 0<B := by dsimp [B]; positivity
  have cp : 0<C := by dsimp [C]; positivity
  have cap (m : ℕ) : ((depths (2^m)).card:ℝ) ≤ C*weight m := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases small : m<16
      · have count : (depths (2^m)).card ≤ 2^16 :=
          (card_image_le.trans (by simp : (range (2^m)).card ≤ 2^m)).trans
            (Nat.pow_le_pow_right (by decide) small.le)
        have bound : ((depths (2^m)).card:ℝ) ≤ 2^16 := by exact_mod_cast count
        have c0 : (4:ℝ)*2^16 ≤ C := by dsimp [C]; linarith
        nlinarith only [bound,weight_one m,mul_le_mul_of_nonneg_right c0 (weight_pos m).le]
      · let t := m-16
        let k := Nat.log 3 (2^t)
        have eqn : m=t+16 := by dsimp [t]; omega
        have kt := (smaller_scale (t:=t) (k:=k) rfl (j:=0) (Nat.zero_le _)).1
        have row (j : ℕ) (hj : j ∈ range (k+1)) :
            ((depths (3^j)).card:ℝ) ≤ C*weight (t-k+j) := by
          have jk : j≤k := by simpa using mem_range.mp hj
          have red := (smaller_scale (t:=t) rfl jk).2
          exact (show ((depths (3^j)).card:ℝ) ≤ (depths (2^(t-k+j))).card by
            exact_mod_cast card_le_card (depths_mono red)).trans (ih _ (by omega))
        have sumRows := sum_le_sum row
        rw [← mul_sum] at sumRows
        have scaleSum := weight_sum (t-k) k
        rw [Nat.sub_add_cancel kt] at scaleSum
        have space : 12*weight t ≤ weight m := by
          rw [eqn]
          exact (mul_le_mul_of_nonneg_right (by norm_num : (12:ℝ)≤(6/5)^16) (weight_pos t).le).trans
            (weight_growth t 16)
        have early : (m:ℝ)+1 ≤ 24*weight m := by
          have all := sum_le_sum (s:=range (m+1)) (fun j _ => weight_one j)
          simp only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_succ,← mul_sum] at all
          have total := weight_sum 0 m
          simp only [Nat.zero_add] at total
          linarith
        have shift : (tail m k:ℝ) ≤ B*weight m := by
          have rare : (tail m k:ℝ) ≤ cutoff (t+48) := by rw [eqn]; exact_mod_cast shifted_tail t
          have fromTail := tailCap (t+48) (by omega)
          have root : Real.sqrt ((m:ℝ)+16) ≤ Real.sqrt ((t+48:ℕ):ℝ) := by
            apply Real.sqrt_le_sqrt; exact_mod_cast (by omega : m+16 ≤ t+48)
          have expId : Real.exp (((t+48:ℕ):ℝ)*entropy) =
              Real.exp (32*entropy)*Real.exp ((m:ℝ)*entropy) := by
            rw [← Real.exp_add]; congr 1; push_cast; rw [eqn]; push_cast; ring
          rw [expId] at fromTail
          dsimp [weight,B]
          rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
          linarith only [fromTail, mul_le_mul rare root (Real.sqrt_nonneg _) (Nat.cast_nonneg _)]
        have finite := (first_depth_by_weight m k).trans (Nat.add_le_add_left (high_word_count m k) _)
        rw [min_eq_right (by omega : k≤m)] at finite
        have realBound : ((depths (2^m)).card:ℝ) ≤ (m:ℝ)+1+
            (∑ j ∈ range (k+1), ((depths (3^j)).card:ℝ)) + tail m k := by exact_mod_cast finite
        nlinarith only [realBound,sumRows,early,shift,
          mul_le_mul_of_nonneg_left scaleSum cp.le,mul_le_mul_of_nonneg_left space cp.le,
          show (24+B)*weight m ≤ (C/2)*weight m by dsimp [C]; nlinarith only [weight_pos m]]
  refine ⟨C,cp,fun m => ?_⟩
  have bound := cap m
  simpa only [weight,← mul_div_assoc,le_div_iff₀ (by positivity : 0<Real.sqrt ((m:ℝ)+16))] using bound

private theorem source_after_laps {t k y : ℕ} (yp : 0<y) (budget : y*4^t ≤ 2^k*3^t) :
    t/3 ≤ k ∧ y < 2^(k-t/3+1) := by
  let j := t/3
  let r := t%3
  have split : t = 3*j+r := (Nat.div_add_mod t 3).symm
  have price : 2^j*3^t ≤ 4^t := calc
    _ = (2*3^3)^j * 3^r := by rw [split,pow_add,pow_mul,mul_pow]; ring
    _ ≤ (4^3)^j * 4^r := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [split,pow_add,pow_mul]
  have shrink : 2^j*y ≤ 2^k := Nat.le_of_mul_le_mul_right (by
      calc
        2^j*y*3^t = y*(2^j*3^t) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left y price).trans budget) (by positivity : 0 < 3^t)
  have low := (Nat.le_mul_of_pos_right (2^j) yp).trans shrink
  have jk : j≤k := by
    by_contra! bad
    exact (Nat.not_lt_of_ge low) (Nat.pow_lt_pow_right (by decide : 1<2) bad)
  have cap : y≤2^(k-j) := Nat.le_of_mul_le_mul_left (c:=2^j) (by
    rwa [← pow_add,show j+(k-j)=k by omega]) (by positivity)
  exact ⟨jk,cap.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _))⟩

open CheckpointInverseTree

/-- Scale k admits three offsets per remaining bit allowance. The bound is
independent of the range of odd depths over which affordable depths are counted. -/
theorem budget_rows (k N : ℕ) :
    ((range N).filter (fun v => 2^(v+inverseHalvings v) ≤ 2^k*3^v)).card ≤
      3*∑ j ∈ range (k+1), (depths (2^(j+1))).card := by
  classical
  let row j := (range 3).biUnion (fun r => (depths (2^(j+1))).image (fun u => u+3*(k-j)+r))
  have cover : (range N).filter (fun v => 2^(v+inverseHalvings v) ≤ 2^k*3^v)
      ⊆ (range (k+1)).biUnion row := by
    intro v hv
    obtain ⟨t,y,_,yp,cost,split⟩ := witness_of_budget (mem_filter.mp hv).2
    obtain ⟨enough,size⟩ := source_after_laps yp cost
    have idx : k-t/3 ∈ range (k+1) := mem_range.mpr (by omega)
    have valid : firstOdds y ∈ depths (2^(k-t/3+1)) := mem_image.mpr ⟨y,mem_range.mpr size,rfl⟩
    exact mem_biUnion.mpr ⟨_,idx,mem_biUnion.mpr ⟨t%3,mem_range.mpr (Nat.mod_lt _ (by decide)),
      mem_image.mpr ⟨_,valid,by omega⟩⟩⟩
  have rowCount (j : ℕ) : (row j).card ≤ 3*(depths (2^(j+1))).card := by
    have count := sum_le_sum (s:=range 3) (fun r _ => card_image_le (s:=depths (2^(j+1)))
      (f:=fun u => u+3*(k-j)+r))
    exact card_biUnion_le.trans (by simpa using count)
  exact (card_le_card cover).trans (card_biUnion_le.trans (by
    simpa only [mul_sum] using sum_le_sum (s:=range (k+1)) (fun j _ => rowCount j)))

/-- The critical entropy bound holds uniformly for all odd-depth cutoffs and
for the first failing depth itself, with its square-root factor. -/
theorem first_failure_sqrt :
    ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, (∀ N : ℕ,
      (((range N).filter (fun v => 2^(v+inverseHalvings v) ≤ 2^k*3^v)).card:ℝ) *
        Real.sqrt ((k:ℝ)+16) ≤ C*Real.exp ((k:ℝ)*entropy)) ∧
      (firstCrossing k:ℝ)*Real.sqrt ((k:ℝ)+16) ≤ C*Real.exp ((k:ℝ)*entropy) := by
  obtain ⟨A,ap,depthBound⟩ := first_depth_sqrt
  refine ⟨18*A*Real.exp entropy,by positivity,?_⟩
  intro k
  have bound (N : ℕ) :
      (((range N).filter (fun v => 2^(v+inverseHalvings v) ≤ 2^k*3^v)).card:ℝ) *
        Real.sqrt ((k:ℝ)+16) ≤ 18*A*Real.exp entropy*Real.exp ((k:ℝ)*entropy) := by
    let count := ((range N).filter (fun v => 2^(v+inverseHalvings v) ≤ 2^k*3^v)).card
    have finite : (count:ℝ) ≤ 3*∑ j ∈ range (k+1), ((depths (2^(j+1))).card:ℝ) :=
      by exact_mod_cast budget_rows k N
    have each (j : ℕ) : ((depths (2^(j+1))).card:ℝ) ≤ A*weight (1+j) := by
      rw [Nat.add_comm 1 j,weight,← mul_div_assoc,le_div_iff₀ (by positivity)]
      exact depthBound _
    have sumBound := sum_le_sum (s:=range (k+1)) (fun j _ => each j)
    rw [← mul_sum] at sumBound
    have geom := mul_le_mul_of_nonneg_left (weight_sum 1 k) ap.le
    have rowBound : (count:ℝ) ≤ 18*A*weight (1+k) := by linarith
    change _ * _ ≤ _ at ⊢
    have full := (le_div_iff₀ (by positivity : 0 < Real.sqrt (((1+k:ℕ):ℝ)+16))).1
      (show (count:ℝ) ≤ (18*A*Real.exp (((1+k:ℕ):ℝ)*entropy))/Real.sqrt (((1+k:ℕ):ℝ)+16) by
        simpa only [weight,mul_div_assoc] using rowBound)
    have root : Real.sqrt ((k:ℝ)+16) ≤ Real.sqrt (((1+k:ℕ):ℝ)+16) := by
      apply Real.sqrt_le_sqrt; push_cast; linarith
    have clocks := (mul_le_mul_of_nonneg_left root (Nat.cast_nonneg (α:=ℝ) count)).trans full
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.exp_add,mul_assoc,count] using clocks
  refine ⟨bound,?_⟩
  have all : (range (firstCrossing k)).filter
      (fun v => 2^(v+inverseHalvings v) ≤ 2^k*3^v) = range (firstCrossing k) := by
    apply filter_eq_self.mpr
    intro v hv
    exact (overhead_le_iff_power _ _).1 (le_of_not_gt fun bad =>
      (Nat.not_le_of_lt (mem_range.mp hv)) (firstCrossing_le bad))
  simpa only [all,card_range] using bound (firstCrossing k)

/-- A budget chosen from the interval length gives a lower bound in every
interval of that length, independently of the starting depth. -/
theorem half_of_every_interval :
    ∃ C : ℝ, 0<C ∧ ∀ k V : ℕ,
      2*C*Real.exp ((k:ℝ)*entropy) ≤ V*Real.sqrt ((k:ℝ)+16) →
      ∀ u : ℕ, V ≤ 2*((Ico u (u+V)).filter
        (fun v => 2^k*3^v < 2^(v+inverseHalvings v))).card := by
  classical
  obtain ⟨C,cp,budget⟩ := first_failure_sqrt
  refine ⟨C,cp,?_⟩
  intro k V room u
  let affordable (v : ℕ) := 2^(v+inverseHalvings v) ≤ 2^k*3^v
  let window := Ico u (u+V)
  have sub : window.filter affordable ⊆ (range (u+V)).filter affordable := by
    intro v hv
    exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp (mem_filter.mp hv).1).2,(mem_filter.mp hv).2⟩
  have small := (mul_le_mul_of_nonneg_right
    (show ((window.filter affordable).card:ℝ) ≤ ((range (u+V)).filter affordable).card by
      exact_mod_cast card_le_card sub) (Real.sqrt_nonneg ((k:ℝ)+16))).trans ((budget k).1 _)
  have half : 2*(window.filter affordable).card ≤ V := by
    exact_mod_cast (le_of_mul_le_mul_right (by linarith only [small,room] :
      2*((window.filter affordable).card:ℝ)*Real.sqrt ((k:ℝ)+16) ≤ V*Real.sqrt ((k:ℝ)+16))
      (by positivity : 0<Real.sqrt ((k:ℝ)+16)))
  have partition := card_filter_add_card_filter_not (s:=window) affordable
  have length : window.card = V := by simp [window]
  rw [length] at partition
  simpa only [window,affordable,not_le] using (show V ≤ 2*(window.filter fun v => ¬affordable v).card by omega)

end
end Collatz.InverseDepthEntropy
