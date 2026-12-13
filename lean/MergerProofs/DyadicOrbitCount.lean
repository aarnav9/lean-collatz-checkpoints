module

public import RankedGap.OrbitRecords
public import MergerProofs.LowerBound
public import ResiduePressure.ParityThreshold
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

/-! Count all the integers below a height on a single orbit with no repetitions.
A word with few odd inputs maps its start into a smaller dyadic interval. -/

namespace Collatz.DyadicOrbitCount

open Finset ParityShift ParityFrequency

/-- Distinct integers below B in the full forward orbit. -/
noncomputable def below (x B : ℕ) : Finset ℕ := by
  classical exact (range B).filter (fun y => ∃ i : ℕ, T^[i] x = y)

private theorem mem_below (x B y : ℕ) : y ∈ below x B ↔ y<B ∧ ∃ i : ℕ, T^[i] x = y := by
  classical simp [below]

/-- The binomial tail with strict lower threshold k. -/
def tail (m k : ℕ) := ∑ j ∈ range (m+1), if k<j then m.choose j else 0

private def mask (m y : ℕ) := (univ : Finset (Fin m)).filter (fun t => (T^[t.val] y)%2=1)

private theorem mask_card (m y : ℕ) : (mask m y).card = oddCount (itinerary m y) := by
  rw [oddCount_eq_sum_ones, ← Fin.sum_univ_eq_sum_range]
  unfold mask parityDigit
  simp_rw [show ∀ z : ℕ, (if z%2=0 then 0 else 1 : ℕ) = (if z%2=1 then 1 else 0 : ℕ) by
    intro z; split <;> split <;> omega]
  rw [sum_boole]
  simp

private theorem same_parities {m y z : ℕ} (h : ∀ i<m, (T^[i] y)%2 = (T^[i] z)%2) :
    itinerary m y = itinerary m z := by
  induction m generalizing y z with
  | zero => rfl
  | succ m ih =>
    have first : y%2=z%2 := h 0 (Nat.succ_pos _)
    have tail := ih (y:=T y) (z:=T z) (fun i hi => by
      simpa only [Function.iterate_succ_apply] using h (i+1) (by omega))
    simp [itinerary,first,tail]

private theorem mask_injective {m y z : ℕ} (hy : y<2^m) (hz : z<2^m)
    (eq : mask m y=mask m z) : y=z := by
  have words : itinerary m y = itinerary m z := by
    apply same_parities
    intro i hi
    have member : (⟨i,hi⟩ : Fin m) ∈ mask m y ↔ (⟨i,hi⟩ : Fin m) ∈ mask m z := eq ▸ Iff.rfl
    simp [mask] at member
    omega
  have fy := follows_itinerary m y
  have fz := follows_itinerary m z
  rw [← words] at fz
  have modEq := ((follows_iff_modEq _ _).mp fy).trans ((follows_iff_modEq _ _).mp fz).symm
  simpa only [Nat.ModEq,itinerary_length,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hz] using modEq

private theorem split_by_weight {m k : ℕ} (s : Finset ℕ) (bound : ∀ y∈s, y<2^m)
    (high : ∀ y∈s, k<oddCount (itinerary m y)) : s.card ≤ tail m k := by
  classical
  let row j := if k<j then (univ : Finset (Fin m)).powersetCard j else ∅
  have inj : Set.InjOn (mask m) ↑s := fun _ hi _ hj h => mask_injective (bound _ hi) (bound _ hj) h
  have sub : s.image (mask m) ⊆ (range (m+1)).biUnion row := by
    intro w hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    let j := (mask m y).card
    have jm : j ≤ m := by simpa [j] using card_le_univ (mask m y)
    have hj : k<j := by dsimp [j]; rw [mask_card]; exact high y hy
    refine mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),?_⟩
    simp [row,hj,mem_powersetCard,j]
  calc
    _ = (s.image (mask m)).card := (card_image_of_injOn inj).symm
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ j ∈ range (m+1), (row j).card := card_biUnion_le
    _ = _ := by
      unfold tail
      apply sum_congr rfl
      intro j _
      split <;> rename_i h <;> simp [row,h]

/-- The binomial tail counts every high-weight source below the dyadic cutoff. -/
theorem high_word_count (m k : ℕ) :
    ((range (2^m)).filter (fun y => k < oddCount (itinerary m y))).card ≤ tail m k :=
  split_by_weight _ (fun _ h => mem_range.mp (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)

/-- A whole-orbit occupancy recurrence. At any common clock m, distinct
points have distinct images. All low-weight words move into [0,3^k). -/
theorem occupancy_step {x : ℕ} (injective : Function.Injective (fun i : ℕ => T^[i] x))
    (m k : ℕ) :
    (below x (2^m)).card ≤ (below x (3^k)).card + tail m k := by
  classical
  let A := below x (2^m)
  let low := A.filter (fun y => oddCount (itinerary m y)≤k)
  let high := A.filter (fun y => ¬oddCount (itinerary m y)≤k)
  have part : low.card + high.card = A.card := card_filter_add_card_filter_not _
  have sub : low.image (T^[m]) ⊆ below x (3^k) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨inA,light⟩ := mem_filter.mp hy
    obtain ⟨size,i,start⟩ := (mem_below ..).mp inA
    have short := CheckpointRate.below_multiple (k:=1) (follows_itinerary m y)
      (by simpa only [itinerary_length,mul_one] using size)
    rw [itinerary_length,mul_one] at short
    exact (mem_below ..).mpr ⟨short.trans_le (Nat.pow_le_pow_right (by decide) light),
      m+i,by rw [Function.iterate_add_apply,start]⟩
  have inj : Set.InjOn (T^[m]) ↑low := by
    intro y hy z hz eq
    obtain ⟨_,i,rfl⟩ := (mem_below ..).mp (mem_filter.mp hy).1
    obtain ⟨_,j,rfl⟩ := (mem_below ..).mp (mem_filter.mp hz).1
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply] at eq
    rw [Nat.add_left_cancel (injective eq)]
  have cap := card_le_card sub
  rw [card_image_of_injOn inj] at cap
  have other := split_by_weight high (fun y hy => ((mem_below ..).mp (mem_filter.mp hy).1).1)
    (fun _ hy => Nat.lt_of_not_ge (mem_filter.mp hy).2)
  change A.card ≤ _
  omega

/-- An integer-valued upper bound for the occupancy of [0,2^m), with a
halving of the cutoff at each level. The base case only allows the integer zero. -/
def cutoff : ℕ → ℕ
  | 0 => 1
  | m+1 => cutoff m + tail (m+1) (Nat.log 3 (2^m))

theorem occupancy_bound {x : ℕ} (injective : Function.Injective (fun i : ℕ => T^[i] x))
    (m : ℕ) : (below x (2^m)).card ≤ cutoff m := by
  classical
  induction m with
  | zero =>
    change (below x 1).card ≤ 1
    simpa using card_le_card (show below x 1 ⊆ range 1 from fun y hy => mem_range.mpr ((mem_below ..).mp hy).1)
  | succ m ih =>
    have sub : below x (3^(Nat.log 3 (2^m))) ⊆ below x (2^m) := by
      intro y hy
      obtain ⟨lt,inOrbit⟩ := (mem_below ..).mp hy
      exact (mem_below ..).mpr ⟨lt.trans_le (Nat.pow_log_le_self 3 (by positivity)),inOrbit⟩
    exact (occupancy_step injective (m+1) _).trans (Nat.add_le_add_right ((card_le_card sub).trans ih) _)

/-- If all first n inputs are below the cutoff, n cannot exceed the finite sum. -/
theorem record_test {x n m : ℕ} (injective : Function.Injective (fun i : ℕ => T^[i] x))
    (small : ∀ i<n, T^[i] x < 2^m) : n ≤ cutoff m := by
  classical
  have sub : (range n).image (fun i => T^[i] x) ⊆ below x (2^m) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (mem_below ..).mpr ⟨small i (mem_range.mp hi),i,rfl⟩
  have bound := (card_le_card sub).trans (occupancy_bound injective m)
  simpa only [card_image_of_injOn injective.injOn,card_range] using bound

/-! The square-root correction at the critical entropy exponent. -/

private theorem log_factorial_bounds {n : ℕ} (hn : 0<n) :
    (n:ℝ)*Real.log n-n+Real.log n/2 ≤ Real.log (n.factorial:ℝ) ∧
    Real.log (n.factorial:ℝ) ≤ (n:ℝ)*Real.log n-n+Real.log n/2+1 := by
  constructor
  · have h := Stirling.le_log_factorial_stirling hn.ne'
    have l := Real.log_nonneg (show 1 ≤ 2*Real.pi by linarith [Real.two_le_pi])
    linarith
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le j)
    change Real.log (Stirling.stirlingSeq (j+1)) ≤ Real.log (Stirling.stirlingSeq 1) at h
    rw [Stirling.log_stirlingSeq_formula,Stirling.log_stirlingSeq_formula] at h
    simp (disch := positivity) only [Real.log_div,Real.log_mul,Real.log_exp,
      Nat.factorial_one,Nat.cast_one,Real.log_one] at h
    linarith

/-- Relative entropy of a two-point distribution is nonnegative, in count form. -/
private theorem log_weight {r s : ℝ} (hr : 0<r) (hs : 0<s) {p : ℝ} (p0 : 0<p) (p1 : p<1) :
    (r+s)*Real.log (r+s)-r*Real.log r-s*Real.log s ≤
       -r*Real.log p-s*Real.log (1-p) := by
  have tot := add_pos hr hs
  have q := sub_pos.mpr p1
  have first := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show 0 < (r+s)*p/r by positivity)) hr.le
  have second := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show 0 < (r+s)*(1-p)/s by positivity)) hs.le
  rw [Real.log_div (by positivity) hr.ne',Real.log_mul tot.ne' p0.ne',
    mul_sub r _ 1, mul_div_cancel₀ _ hr.ne'] at first
  rw [Real.log_div (by positivity) hs.ne',Real.log_mul tot.ne' q.ne',
    mul_sub s _ 1, mul_div_cancel₀ _ hs.ne'] at second
  linarith only [first,second]

private theorem log_choose_at {m r : ℕ} (hr : 0<r) (rs : r<m)
    (rWide : m≤4*r) (sWide : m≤4*(m-r)) {p : ℝ} (p0 : 0<p) (p1 : p<1) :
    Real.log (m.choose r:ℝ)+Real.log m/2 ≤
      -(r:ℝ)*Real.log p-(m-r:ℝ)*Real.log (1-p)+1+Real.log 4 := by
  let s := m-r
  have sp : 0<s := Nat.sub_pos_of_lt rs
  have mp := hr.trans rs
  have re : (r:ℝ)+(s:ℝ)=m := by exact_mod_cast (show r+s=m by dsimp [s]; omega)
  have ident : (m.choose r:ℝ)*r.factorial*s.factorial=m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial rs.le
  have cp := Nat.choose_pos rs.le
  have fact := congrArg Real.log ident
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at fact
  have gr := Real.log_le_log (show (0:ℝ)<m by positivity) (show (m:ℝ)≤4*r by exact_mod_cast rWide)
  have gs := Real.log_le_log (show (0:ℝ)<m by positivity) (show (m:ℝ)≤4*s by exact_mod_cast sWide)
  rw [Real.log_mul (by norm_num) (by positivity)] at gr gs
  have weight := log_weight (by positivity : (0:ℝ)<r) (by positivity : (0:ℝ)<s) p0 p1
  rw [re] at weight
  have sm : (m:ℝ)-r=s := by linarith only [re]
  rw [sm]
  linarith only [(log_factorial_bounds hr).1,(log_factorial_bounds sp).1,
    (log_factorial_bounds mp).2,fact,gr,gs,weight,re]

private theorem geometric_tail {m r : ℕ} (hr : 0<r) (ratio : 4*m ≤ 7*r) :
    tail m (r-1) ≤ 4*m.choose r := by
  have adjacent (j : ℕ) (hj : r≤j) : 4*m.choose (j+1) ≤ 3*m.choose j := by
    have scalar : 4*(m-j) ≤ 3*(j+1) := by omega
    have h := Nat.mul_le_mul_left (m.choose j) scalar
    have id := Nat.choose_succ_right_eq m j
    apply Nat.le_of_mul_le_mul_right (c:=j+1) _ (by omega)
    nlinarith only [h,congrArg (4*·) id]
  have series (L : ℕ) :
      ∑ i ∈ range L, m.choose (r+i) + 4*m.choose (r+L) ≤ 4*m.choose r := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [sum_range_succ]
      have ratio' := adjacent (r+L) (by omega)
      change (∑ i ∈ range L, m.choose (r+i)) + m.choose (r+L) + 4*m.choose (r+L+1) ≤ _
      omega
  have splitTail :
      tail m (r-1) ≤ ∑ i ∈ range (m+1), m.choose (r+i) := by
    unfold tail
    calc
      _ ≤ ∑ j ∈ range (r+(m+1)), if r-1<j then m.choose j else 0 :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; omega)
      _ = _ := by
        rw [sum_range_add]
        have zero : (∑ j ∈ range r, if r-1<j then m.choose j else 0)=0 :=
          sum_eq_zero (fun j hj => ite_eq_right (by have := mem_range.mp hj; omega))
        rw [zero,zero_add]
        exact sum_congr rfl (fun j _ => ite_eq_left (by omega))
  exact splitTail.trans ((Nat.le_add_right ..).trans (series (m+1)))

/-- Natural-log entropy at the critical proportion of odd inputs. -/
noncomputable def entropy := -(critical*Real.log critical+(1-critical)*Real.log (1-critical))

private theorem critical_bounds : (5:ℝ)/8 < critical ∧ critical < 2/3 := by
  have l3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  unfold critical
  constructor
  · apply (lt_div_iff₀ l3).mpr
    have h := Real.log_lt_log (by norm_num : (0:ℝ)<3^5) (by norm_num : (3:ℝ)^5<2^8)
    rw [Real.log_pow,Real.log_pow] at h
    push_cast at h
    linarith
  · apply (div_lt_iff₀ l3).mpr
    have h := Real.log_lt_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3<3^2)
    rw [Real.log_pow,Real.log_pow] at h
    push_cast at h
    linarith

private theorem next_threshold (j : ℕ) :
    (j:ℝ)*critical < (Nat.log 3 (2^j)+1:ℕ) ∧
    ((Nat.log 3 (2^j)+1:ℕ):ℝ) ≤ (j:ℝ)*critical+1 := by
  let k := Nat.log 3 (2^j)
  have low : (3:ℝ)^k ≤ (2:ℝ)^j := by exact_mod_cast Nat.pow_log_le_self 3 (by positivity : 0<2^j).ne'
  have high : (2:ℝ)^j < (3:ℝ)^(k+1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<3) (2^j)
  have lo := Real.log_le_log (by positivity) low
  have hi := Real.log_lt_log (by positivity) high
  rw [Real.log_pow,Real.log_pow] at lo hi
  have p : 0<Real.log 3 := Real.log_pos (by norm_num)
  have scale : critical*Real.log 3=Real.log 2 := div_mul_cancel₀ _ p.ne'
  change (j:ℝ)*critical < (k+1:ℕ) ∧ ((k+1:ℕ):ℝ) ≤ (j:ℝ)*critical+1
  push_cast at hi ⊢
  constructor
  · apply (mul_lt_mul_iff_left₀ p).mp
    rw [mul_assoc,scale]
    linarith
  · apply (mul_le_mul_iff_left₀ p).mp
    simp only [add_mul,mul_assoc,scale,one_mul]
    linarith

private theorem tail_bound :
    ∃ C : ℝ, 0<C ∧ ∀ j : ℕ, 15≤j →
      (tail (j+1) (Nat.log 3 (2^j)):ℝ)*Real.sqrt (j+1)
        ≤ C*Real.exp (((j:ℝ)+1)*entropy) := by
  let p := critical
  let g := Real.log p-Real.log (1-p)
  have range := critical_bounds
  have p0 : 0<p := by dsimp [p]; linarith only [range.1]
  have p1 : p<1 := by dsimp [p]; linarith only [range.2]
  have gain : 0≤g := sub_nonneg.mpr (Real.log_le_log (sub_pos.mpr p1) (by dsimp [p]; linarith only [range.1]))
  refine ⟨4*Real.exp (1+Real.log 4+p*g),by positivity,?_⟩
  intro j large
  let r := Nat.log 3 (2^j)+1
  have lower : (j:ℝ)*p<r := (next_threshold j).1
  have upper : (r:ℝ)≤(j:ℝ)*p+1 := (next_threshold j).2
  have jl : (15:ℝ)≤j := by exact_mod_cast large
  have lo := mul_le_mul_of_nonneg_left range.1.le (Nat.cast_nonneg (α:=ℝ) j)
  have hi := mul_le_mul_of_nonneg_left range.2.le (Nat.cast_nonneg (α:=ℝ) j)
  change (j:ℝ)*(5/8) ≤ (j:ℝ)*p at lo
  change (j:ℝ)*p ≤ (j:ℝ)*(2/3) at hi
  have rm : r<j+1 := by exact_mod_cast (show (r:ℝ)<(j:ℝ)+1 by linarith only [upper,hi,jl])
  have rp : 0<r := Nat.succ_pos _
  have wide : j+1 ≤ 4*r := by exact_mod_cast (show (j:ℝ)+1≤4*r by linarith only [lower,lo,jl])
  have wide' : j+1≤4*((j+1)-r) := by
    have t : (j:ℝ)+1+4*r ≤ 4*((j:ℝ)+1) := by linarith only [upper,hi,jl]
    have nat : j+1+4*r≤4*(j+1) := by exact_mod_cast t
    omega
  have ratio : 4*(j+1)≤7*r := by exact_mod_cast (show 4*((j:ℝ)+1)≤7*r by linarith only [lower,lo,jl])
  have geom := geometric_tail rp ratio
  change tail (j+1) (Nat.log 3 (2^j)) ≤ 4*(j+1).choose r at geom
  have choose := log_choose_at rp rm wide wide' p0 p1
  push_cast at choose
  have error := mul_le_mul_of_nonneg_right lower.le gain
  change (j:ℝ)*p*(Real.log p-Real.log (1-p)) ≤ (r:ℝ)*(Real.log p-Real.log (1-p)) at error
  have adjusted :
      Real.log ((j+1).choose r:ℝ)+Real.log ((j:ℝ)+1)/2 ≤
      ((j:ℝ)+1)*entropy+(1+Real.log 4+p*g) := by
    unfold entropy
    change Real.log ((j+1).choose r:ℝ)+Real.log ((j:ℝ)+1)/2 ≤
      ((j:ℝ)+1)*(-(p*Real.log p+(1-p)*Real.log (1-p)))+(1+Real.log 4+p*(Real.log p-Real.log (1-p)))
    linarith only [choose,error]
  have cp := Nat.choose_pos rm.le
  have root : Real.log (Real.sqrt ((j:ℝ)+1))=Real.log ((j:ℝ)+1)/2 := Real.log_sqrt (by positivity)
  rw [← root,← Real.log_mul (by positivity) (by positivity)] at adjusted
  have e := Real.exp_le_exp.mpr adjusted
  rw [Real.exp_log (by positivity),Real.exp_add] at e
  have gr : (tail (j+1) (Nat.log 3 (2^j)):ℝ)≤4*((j+1).choose r:ℝ) := by exact_mod_cast geom
  linarith only [mul_le_mul_of_nonneg_right gr (Real.sqrt_nonneg ((j:ℝ)+1)),e]

theorem exp_entropy_lower : (3:ℝ)/2 ≤ Real.exp entropy := by
  have t := critical_bounds
  have p0 : 0<critical := by linarith only [t.1]
  have p1 : critical<1 := by linarith only [t.2]
  have right := Real.log_le_log (sub_pos.mpr p1) (by linarith only [t.1] : 1-critical≤critical)
  have left := Real.log_le_log p0 t.2.le
  have weight := mul_le_mul_of_nonneg_left right (sub_pos.mpr p1).le
  have id : Real.log (3/2) = -Real.log ((2:ℝ)/3) := by rw [← Real.log_inv]; norm_num
  rw [← Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<3/2),id,entropy]
  linarith only [weight,left]

/-- The recursive integer cutoff has the critical entropy rate and a square-root
saving. The constant is uniform in the height and in the starting integer. -/
theorem cutoff_sqrt_bound :
    ∃ C : ℝ, 0<C ∧ ∀ m : ℕ, 16≤m →
      (cutoff m:ℝ)*Real.sqrt m ≤ C*Real.exp ((m:ℝ)*entropy) := by
  obtain ⟨A,ap,step⟩ := tail_bound
  let C := max (6*A) ((cutoff 16:ℝ)*4/Real.exp (16*entropy))
  have ca : 6*A ≤ C := le_max_left _ _
  have cp : 0<C := lt_of_lt_of_le (by positivity : 0<6*A) ca
  refine ⟨C,cp,?_⟩
  intro m large
  induction m,large using Nat.le_induction with
  | base =>
    have b := (div_le_iff₀ (Real.exp_pos _)).mp (le_max_right (6*A) ((cutoff 16:ℝ)*4/Real.exp (16*entropy)))
    have root : Real.sqrt 16=4 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤16),Real.sqrt_nonneg 16]
    simpa only [Nat.cast_ofNat,root,C] using b
  | succ m hm ih =>
    have hm' : (16:ℝ)≤m := by exact_mod_cast hm
    have root : Real.sqrt ((m:ℝ)+1)≤(5/4)*Real.sqrt m := by
      nlinarith only [Real.sq_sqrt (by positivity : (0:ℝ)≤m),Real.sq_sqrt (by positivity : (0:ℝ)≤m+1),
        Real.sqrt_nonneg (m:ℝ),Real.sqrt_nonneg ((m:ℝ)+1),hm']
    have e0 := Real.exp_pos ((m:ℝ)*entropy)
    have e1 : Real.exp (((m:ℝ)+1)*entropy) = Real.exp ((m:ℝ)*entropy)*Real.exp entropy := by
      rw [add_mul,one_mul,Real.exp_add]
    have room : 5/4*Real.exp ((m:ℝ)*entropy) ≤ (5/6)*Real.exp (((m:ℝ)+1)*entropy) := by
      rw [e1]
      linarith only [mul_le_mul_of_nonneg_left exp_entropy_lower e0.le]
    have old := mul_le_mul_of_nonneg_left root (Nat.cast_nonneg (α:=ℝ) (cutoff m))
    have new := step m (by omega)
    simp only [cutoff,Nat.cast_add,Nat.cast_one] at ⊢
    nlinarith only [old,ih,new,mul_le_mul_of_nonneg_left room cp.le,
      mul_le_mul_of_nonneg_right ca (Real.exp_pos (((m:ℝ)+1)*entropy)).le]

/-- The same absolute constant controls every prefix of every nonrepeating orbit. -/
theorem records_at_dyadic_height :
    ∃ C : ℝ, 0<C ∧ ∀ {x n m : ℕ}, 16≤m →
      Function.Injective (fun i : ℕ => T^[i] x) → (∀ i<n, T^[i] x<2^m) →
        (n:ℝ)*Real.sqrt m ≤ C*Real.exp ((m:ℝ)*entropy) := by
  obtain ⟨C,hC,bound⟩ := cutoff_sqrt_bound
  refine ⟨C,hC,?_⟩
  intro x n m size inj below
  have count : (n:ℝ) ≤ cutoff m := by exact_mod_cast record_test inj below
  exact (mul_le_mul_of_nonneg_right count (Real.sqrt_nonneg _)).trans (bound m size)

/-- In terms of the observed record R, uniformly over all starting integers.
Equivalently, R+1 is at least a constant times (n sqrt(log₂ n))^(1/h),
where h is the critical binary entropy. -/
theorem record_bound :
    ∃ C : ℝ, 0<C ∧ ∀ {x n R : ℕ}, 2^16≤n →
      Function.Injective (fun i : ℕ => T^[i] x) → (∀ i<n, T^[i] x≤R) →
      (n:ℝ)*Real.sqrt (Real.log n/Real.log 2) ≤ C*((R:ℝ)+1)^(entropy/Real.log 2) := by
  obtain ⟨C,cp,bound⟩ := records_at_dyadic_height
  let h := entropy/Real.log 2
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have ep : 0<entropy := by
    apply (Real.exp_lt_exp).mp
    rw [Real.exp_zero]
    linarith only [exp_entropy_lower]
  have hpos : 0<h := div_pos ep l2
  refine ⟨C*2^h,by positivity,?_⟩
  intro x n R big inj height
  let m := Nat.log 2 (R+1)+1
  have embed : (range n).image (fun i => T^[i] x) ⊆ range (R+1) := by
    rintro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.lt_succ_of_le (height i (mem_range.mp hi)))
  have nR := card_le_card embed
  simp only [card_image_of_injOn inj.injOn,card_range] at nR
  have m16 : 16≤Nat.log 2 (R+1) := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (big.trans nR)
  have high : R+1<2^m := Nat.lt_pow_succ_log_self (by decide) _
  have low : 2^m≤2*(R+1) := by
    dsimp [m]
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have nm : (n:ℝ)≤(2:ℝ)^m := by exact_mod_cast (nR.trans high.le)
  have logSmall := Real.log_le_log (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega)) nm
  rw [Real.log_pow] at logSmall
  have old := bound (x:=x) (n:=n) (m:=m) (by dsimp [m]; omega) inj
    (fun i hi => (height i hi).trans_lt (by omega))
  have written : (2:ℝ)^m = Real.exp ((m:ℝ)*Real.log 2) := by
    rw [← Real.log_pow,Real.exp_log (by positivity)]
  have id : Real.exp ((m:ℝ)*entropy) = ((2:ℝ)^m)^h := by
    rw [written,← Real.exp_mul]
    congr 1
    dsimp [h]
    field_simp
  have endcap : ((2:ℝ)^m)^h ≤ (2*((R:ℝ)+1))^h :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast low) hpos.le
  rw [Real.mul_rpow (by norm_num) (by positivity)] at endcap
  rw [id] at old
  have first := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((div_le_iff₀ l2).mpr logSmall)) (Nat.cast_nonneg (α:=ℝ) n)
  exact first.trans (old.trans (by simpa only [mul_assoc,h] using mul_le_mul_of_nonneg_left endcap cp.le))

end Collatz.DyadicOrbitCount
