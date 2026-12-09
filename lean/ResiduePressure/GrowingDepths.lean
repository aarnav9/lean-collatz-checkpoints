module

public import RankedGap.ParityPacking
public import ResiduePressure.RunCounts

@[expose] public section

/-! Moving valuation targets on one shortcut Collatz trajectory. All counts concern
the first n inputs. The endpoint after step n is excluded from both the count and record. -/

namespace Collatz.GrowingValuationDepths

open Filter Finset ResiduePressure ParityFrequency
open scoped Topology

/-- Largest of the first n inputs, including the start when n is positive. -/
def record (n x : ℕ) : ℕ := (range n).sup (fun i => T^[i] x)

/-- Number of indices i < n with 2^a 3^b dividing the shifted input. -/
abbrev hits (a b : ℕ) := visits (fun y => 2^a*3^b ∣ y+1)

private theorem finite_pressure {a b : ℕ} (ha : 1 ≤ a) (hb : 3 ≤ b) (n x : ℕ) :
    2*oddCount (itinerary n x) ≤ n + hits a b n x + (a+b-2)*visits20 n x + (a+b-1) := by
  have bound := parity_pressure_of_contains (a:=a) (b:=b) (fun y => 2^a*3^b ∣ y+1)
    (fun y h₂ h₃ => ((by decide : Nat.Coprime 2 3).pow a b).mul_dvd_of_dvd_of_dvd
      ((Valuation.dvd_iff (by omega : y+1 ≠ 0)).mpr h₂) ((Valuation.dvd_iff (by omega : y+1 ≠ 0)).mpr h₃)) n x
  rw [show depthLoss a b+2=a+b-2 by unfold depthLoss; omega] at bound
  have trim : depthLoss a b+3 = a+b-1 := by unfold depthLoss; omega
  unfold hits
  omega

/-- Each visit uses a different positive multiple of Q, up to the shifted record. -/
theorem pack_multiple {n x Q : ℕ} (pos : 0<Q)
    (inj : Set.InjOn (fun i : ℕ => T^[i] x) ↑(range n)) :
    Q * visits (fun y => Q ∣ y+1) n x ≤ record n x+1 := by
  let s := (range n).filter (fun i => Q ∣ T^[i] x+1)
  let f i := (T^[i] x+1)/Q
  have val {i : ℕ} (hi : i ∈ s) : Q*f i = T^[i] x+1 := Nat.mul_div_cancel' (mem_filter.mp hi).2
  have finj : Set.InjOn f ↑s := by
    intro i hi j hj eq
    have h := congrArg (Q*·) eq
    rw [val hi, val hj] at h
    exact inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 (Nat.add_right_cancel h)
  have sub : s.image f ⊆ Icc 1 ((record n x+1)/Q) := by
    rintro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have v := val hi
    have le : T^[i] x ≤ record n x := le_sup (f := fun j => T^[j] x) (mem_filter.mp hi).1
    refine mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le pos).mpr ?_⟩
    · by_contra! h
      rw [show f i = 0 by omega, Nat.mul_zero] at v
      omega
    · rw [Nat.mul_comm, v]
      omega
  have card := card_le_card sub
  rw [card_image_of_injOn finj] at card
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at card
  rw [visits_card]
  exact Nat.mul_comm _ _ ▸ (Nat.le_div_iff_mul_le pos).mp card

/-- The same finite prefix works simultaneously for every pair of depths. -/
theorem moving_depth_record {a b n x h : ℕ} (ha : 1 ≤ a) (hb : 3 ≤ b)
    (inj : Set.InjOn (fun i : ℕ => T^[i] x) ↑(range n))
    (budget : n + (a+b-2)*visits20 n x + (a+b-1) + h ≤ 2*oddCount (itinerary n x)) :
    h ≤ hits a b n x ∧ (2^a*3^b)*h ≤ record n x+1 := by
  have count := finite_pressure ha hb n x
  have enough : h ≤ hits a b n x := by omega
  exact ⟨enough,(Nat.mul_le_mul_left _ enough).trans (pack_multiple (by positivity) inj)⟩

/-- Choose a ternary depth directly from the surplus of odd inputs and the number
of exit visits. If the capacity covers b slots per exit, there are V+1 distinct hits. -/
theorem many_deep_points {b n x : ℕ} (hb : 3 ≤ b)
    (inj : Set.InjOn (fun i : ℕ => T^[i] x) ↑(range n))
    (budget : n + b*(visits20 n x+1)+1 ≤ 2*oddCount (itinerary n x)) :
    visits20 n x+1 ≤ hits 1 b n x ∧
      2*3^b*(visits20 n x+1) ≤ record n x+1 := by
  have bound := moving_depth_record (a:=1) (b:=b) (h:=visits20 n x+1) le_rfl hb inj
  have eq : (1+b-2)*visits20 n x + visits20 n x = b*visits20 n x := by
    rw [← Nat.succ_mul,show (1+b-2).succ=b by omega]
  simpa using bound (by rw [Nat.mul_add,Nat.mul_one] at budget; omega)

/-- Uniform asymptotic frequency for a pair of depths chosen anew at each time.
The loss budget includes the final unfinished run. -/
theorem moving_frequency {x : ℕ} (hx : 0<x)
    (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (a b : ℕ → ℕ) (admissible : ∀ᶠ n in atTop, 1 ≤ a n ∧ 3 ≤ b n)
    (small : Tendsto (fun n : ℕ => (((a n+b n)*(visits20 n x+1):ℕ):ℝ)/n) atTop (𝓝 0))
    {c : ℝ} (hc : c < 2*critical-1) :
    ∀ᶠ n : ℕ in atTop, c ≤ (hits (a n) (b n) n x:ℝ)/n := by
  obtain ⟨p,lo,hi⟩ := exists_between (show (c+1)/2 < critical by linarith)
  have margin : 0 < 2*p-1-c := by linarith
  filter_upwards [admissible, escaping_odd_floor hx escape hi, small.eventually_lt_const margin,
    eventually_ge_atTop (1:ℕ)] with n depths odds loss hn
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have pressure := finite_pressure depths.1 depths.2 n x
  have cost : (a n+b n-2)*visits20 n x + (a n+b n-1) ≤ (a n+b n)*(visits20 n x+1) := by
    rw [Nat.mul_succ]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le ..)) (Nat.sub_le ..)
  have cap : 2*(oddCount (itinerary n x):ℝ) ≤ n + (hits (a n) (b n) n x:ℝ) +
      (((a n+b n)*(visits20 n x+1):ℕ):ℝ) := by
    exact_mod_cast (show 2*oddCount (itinerary n x) ≤ n + hits (a n) (b n) n x +
      (a n+b n)*(visits20 n x+1) by omega)
  have norm := div_le_div_of_nonneg_right cap np.le
  simp only [add_div,mul_div_assoc,div_self np.ne'] at norm
  unfold oddFraction at odds
  linarith

private theorem critical_half : (1:ℝ)/2 < critical := by
  unfold critical
  have l3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  apply (lt_div_iff₀ l3).mpr
  have h := Real.log_lt_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)<2^2)
  rw [Real.log_pow] at h
  push_cast at h
  linarith

/-- If exits have frequency o(1/log n), every polynomial is eventually exceeded
by the running record. Both valuation depths in the proof grow with n. -/
theorem superpolynomial_of_sparse_exits {x : ℕ} (hx : 0<x)
    (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (sparse : Tendsto (fun n : ℕ =>
      (((Nat.log 2 n+1)*(visits20 n x+1):ℕ):ℝ)/n) atTop (𝓝 0)) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, n^A < record n x := by
  let L n := Nat.log 2 n + 1
  let d n := (A+3)*L n
  have admissible (n : ℕ) : 1 ≤ d n ∧ 3 ≤ d n := by
    have h : A+3 ≤ d n := Nat.le_mul_of_pos_right _ (Nat.succ_pos (Nat.log 2 n))
    exact ⟨(by omega : 1≤A+3).trans h,(by omega : 3≤A+3).trans h⟩
  have scale := sparse.const_mul ((2*(A+3):ℕ):ℝ)
  rw [mul_zero] at scale
  have small : Tendsto (fun n : ℕ => (((d n+d n)*(visits20 n x+1):ℕ):ℝ)/n) atTop (𝓝 0) := by
    convert scale using 1
    ext n
    dsimp [d,L]
    push_cast
    ring
  have freq := moving_frequency hx escape d d (Eventually.of_forall admissible) small
    (c:=critical-1/2) (by linarith only [critical_half])
  filter_upwards [freq, eventually_ge_atTop (1:ℕ)] with n hn npos
  have count : 0 < hits (d n) (d n) n x := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero, Nat.cast_zero, zero_div] at hn
    linarith only [hn,critical_half]
  have cap := pack_multiple (Q:=2^(d n)*3^(d n)) (by positivity)
    ((ParityPacking.escaping_injective escape).injOn (s:=↑(range n)))
  have low : 2^(d n)*3^(d n) ≤ record n x+1 :=
    (Nat.le_mul_of_pos_right _ count).trans cap
  have t := Nat.lt_pow_succ_log_self (by decide : 1<2) n
  have left : n^A ≤ 2^(d n) := calc
    n^A ≤ (2^(L n))^A := Nat.pow_le_pow_left t.le _
    _ = 2^(A*L n) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  have three : 3 ≤ 3^(d n) := by
    simpa using Nat.pow_le_pow_right (by decide : 0<3) (admissible n).1
  have positive : 0 < 2^(d n) := by positivity
  have gain := Nat.mul_le_mul_left (2^(d n)) three
  omega

/-- The concrete depth uses the observation time and actual exit count. -/
def adaptiveDepth (n x : ℕ) : ℕ := n/(16*(visits20 n x+1))

private theorem five_eighths : (5:ℝ)/8 < critical := by
  unfold critical
  apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<3))).mpr
  have h := Real.log_lt_log (by norm_num : (0:ℝ)<3^5) (by norm_num : (3:ℝ)^5<2^8)
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  linarith

/-- At the measured diagonal depth, at least one eighth of the prefix hits
the single moving progression whenever the finite parity budget allows it. -/
theorem adaptive_prefix {n x : ℕ} (dlarge : 3 ≤ adaptiveDepth n x)
    (odd : 5*n ≤ 8*oddCount (itinerary n x))
    (inj : Set.InjOn (fun i : ℕ => T^[i] x) ↑(range n)) :
    let d := adaptiveDepth n x
    n ≤ 8*hits d d n x ∧ n*6^d ≤ 8*(record n x+1) := by
  let d := adaptiveDepth n x
  let v := visits20 n x
  have dp : 3 ≤ d := dlarge
  have size : 16*(d*(v+1)) ≤ n := by
    have cap := Nat.div_mul_le_self n (16*(v+1))
    dsimp [d,adaptiveDepth,v] at *
    simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using cap
  have cost : (d+d-2)*v + (d+d-1) ≤ 2*(d*(v+1)) := calc
    _ ≤ (d+d)*v+(d+d) := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le ..)) (Nat.sub_le ..)
    _ = _ := by ring
  have pressure := finite_pressure (a:=d) (b:=d) (by omega) dp n x
  change 2*oddCount (itinerary n x) ≤ n+hits d d n x+(d+d-2)*v+(d+d-1) at pressure
  have count : n ≤ 8*hits d d n x := by omega
  change n ≤ 8*hits d d n x ∧ _
  refine ⟨count,?_⟩
  have cap := pack_multiple (Q:=2^d*3^d) (by positivity) inj
  change (2^d*3^d)*hits d d n x ≤ record n x+1 at cap
  calc
    n*6^d ≤ (8*hits d d n x)*6^d := Nat.mul_le_mul_right _ count
    _ = 8*((2^d*3^d)*hits d d n x) := by rw [show (6:ℕ)=2*3 by decide, mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ cap

/-- No decay rate for the exit frequency is required here. The diagonal depth
tends to infinity, and the same positive fraction qualifies at each large time. -/
theorem adaptive_frequency {x : ℕ} (hx : 0<x)
    (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (visits20 n x:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n => adaptiveDepth n x) atTop atTop ∧
    ∀ᶠ n : ℕ in atTop, let d := adaptiveDepth n x
      n ≤ 8*hits d d n x ∧ n*6^d ≤ 8*(record n x+1) := by
  have plus : Tendsto (fun n : ℕ => ((visits20 n x:ℝ)+1)/n) atTop (𝓝 0) := by
    simpa only [add_div,zero_add] using sparse.add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  have growth : Tendsto (fun n => adaptiveDepth n x) atTop atTop := by
    apply tendsto_atTop.2
    intro A
    filter_upwards [plus.eventually_lt_const (by positivity : (0:ℝ)<1/(16*((A:ℝ)+1))),
      eventually_ge_atTop (1:ℕ)] with n hn pos
    have np : 0<(n:ℝ) := by exact_mod_cast pos
    have bound := (div_lt_div_iff₀ np (by positivity : (0:ℝ)<16*((A:ℝ)+1))).mp hn
    apply (Nat.le_div_iff_mul_le (by positivity : 0<16*(visits20 n x+1))).mpr
    exact_mod_cast (show (A:ℝ)*(16*((visits20 n x:ℝ)+1)) ≤ n by
      nlinarith only [bound,Nat.cast_nonneg (α:=ℝ) (visits20 n x)])
  refine ⟨growth,?_⟩
  filter_upwards [growth.eventually_ge_atTop 3, escaping_odd_floor hx escape five_eighths,
    eventually_ge_atTop (1:ℕ)] with n enough odd pos
  apply adaptive_prefix enough _ (ParityPacking.escaping_injective escape).injOn
  have np : 0<(n:ℝ) := by exact_mod_cast pos
  have h := (le_div_iff₀ np).mp odd
  exact_mod_cast (show 5*(n:ℝ) ≤ 8*(oddCount (itinerary n x):ℝ) by linarith)

/-- Every even length at least four gives a sharp zero-exit example, starting at
2^n−1. The maximum is taken before the first even input. -/
theorem sharp_zero_exit {n : ℕ} (hn : 4 ≤ n) (even : 2 ∣ n) :
    let x := 2^n-1
    visits20 n x = 0 ∧ oddCount (itinerary n x) = n ∧ record n x+1 = 2*3^(n-1) ∧
      Set.InjOn (fun i : ℕ => T^[i] x) ↑(range n) := by
  let x := gamma^[n] 0
  have form : x+1 = 2^n := by simpa [x] using gamma_iter_add_one n 0
  have xe : 2^n-1=x := by omega
  rw [xe]
  have bin : padicValNat 2 (x+1)=n := gamma_iter_v2 n 0 rfl
  have tern : x%3=0 := by
    obtain ⟨j,hj⟩ := even
    have m := (show (4:ℕ) ≡ 1 [MOD 3] by decide).pow j
    change 4^j%3 = 1^j%3 at m
    rw [hj,pow_mul] at form
    norm_num at m form
    omega
  have miss := (depth_witness (r:=n) (by omega) tern bin).2
  have countZero : visits20 n x = 0 := by
    rw [visits20,visits_card,card_eq_zero,filter_eq_empty_iff]
    exact fun i hi => (miss i (by have := mem_range.mp hi; omega)).2.1
  have odd (i : ℕ) (hi : i<n) : T^[i] x%2=1 := (maximal_run_valuation x).1 i (bin ▸ hi)
  have path := (follows_replicate_K n x).mpr odd
  have eq := ParityShift.word_of_follows _ _ path
  rw [List.length_replicate] at eq
  have lt (j : ℕ) : j≤n → ∀ i<j, T^[i] x < T^[j] x := by
    induction j with
    | zero => intro _ i h; omega
    | succ j ih =>
      intro hj i hi
      have step := two_mul_T_odd (odd j (by omega))
      rw [Function.iterate_succ_apply']
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · have prev := ih (by omega) i h
        omega
      · omega
  have atLast : record n x = T^[n-1] x := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      have h := mem_range.mp hi
      rcases lt_or_eq_of_le (show i≤n-1 by omega) with less | rfl
      · exact (lt _ (by omega) _ less).le
      · rfl
    · exact le_sup (f:=fun i => T^[i] x) (mem_range.mpr (by omega))
  refine ⟨countZero,by rw [eq,oddCount_replicate_K],?_,?_⟩
  · rw [atLast]
    simpa [x,show n-(n-1)=1 by omega,Nat.mul_comm] using
      run_formula_add_one n (n-1) 0 (Nat.sub_le ..)
  · intro i hi j hj eqv
    have ti := mem_range.mp hi
    have tj := mem_range.mp hj
    exact le_antisymm (le_of_not_gt (fun h => (lt i ti.le j h).ne eqv.symm))
      (le_of_not_gt (fun h => (lt j tj.le i h).ne eqv))

/-- A finite transfer from visit counts to a power bound on the record. Both depths move
along any nonconstant integer ray, at scale floor(log₂(n)/q). The input is
a lower bound on the observed number of visits at that scale. -/
theorem logarithmic_depth_record {x n q a₀ b₀ u w : ℕ} (hn : 0<n) (hq : 0<q) (direction : 0<u+w)
    (inj : Set.InjOn (fun i : ℕ => T^[i] x) ↑(range n)) {c : ℝ} (hc : 0≤c) :
    let b := Nat.log 2 n / q
    let v := ((2^u*3^w:ℕ):ℝ)*critical^(u+w)
    c*(n:ℝ)*(critical^(u+w))^b ≤ hits (a₀+u*b) (b₀+w*b) n x →
    (((2^a₀*3^b₀:ℕ):ℝ)*c/v)*(n:ℝ)^(1+Real.log v/((q:ℝ)*Real.log 2)) ≤ (record n x:ℝ)+1 := by
  intro b v count
  let Q := 2^u*3^w
  let Q₀ := 2^a₀*3^b₀
  have two : 1<2*critical := by linarith only [critical_half]
  have three : 1<3*critical := by linarith only [critical_half]
  have ident : v = (2*critical)^u*(3*critical)^w := by
    dsimp [v]; push_cast; rw [pow_add,mul_pow,mul_pow]; ring
  have vp : 1<v := by
    rw [ident]
    by_cases zero : u=0
    · rw [zero,pow_zero,one_mul]
      exact one_lt_pow₀ three (by omega)
    · exact (one_lt_pow₀ two zero).trans_le (le_mul_of_one_le_right (by positivity) (one_le_pow₀ three.le))
  have vpos : 0<v := by linarith only [vp]
  have logv := Real.log_pos vp
  have l2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have qpos : 0<(q:ℝ) := by exact_mod_cast hq
  have cap := pack_multiple (Q:=2^(a₀+u*b)*3^(b₀+w*b)) (by positivity) inj
  change 2^(a₀+u*b)*3^(b₀+w*b)*hits (a₀+u*b) (b₀+w*b) n x ≤ record n x+1 at cap
  have dims : 2^(a₀+u*b)*3^(b₀+w*b)=Q₀*Q^b := by
    dsimp [Q₀,Q]; rw [pow_add,pow_add,pow_mul,pow_mul,mul_pow]; ring
  rw [dims] at cap
  have cap' : (Q₀:ℝ)*(Q:ℝ)^b*(hits (a₀+u*b) (b₀+w*b) n x:ℝ) ≤ (record n x:ℝ)+1 := by exact_mod_cast cap
  have paid : (Q₀:ℝ)*c*n*v^b ≤ (record n x:ℝ)+1 := by
    change (Q₀:ℝ)*c*n*((Q:ℝ)*critical^(u+w))^b ≤ _
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left count (by positivity : (0:ℝ)≤(Q₀:ℝ)*(Q:ℝ)^b),cap']
  let j := Nat.log 2 n
  have rounded : j+1≤q*(b+1) := by
    have lt := Nat.mod_lt j hq
    have id := Nat.mod_add_div j q
    change j%q+q*b=j at id
    rw [Nat.mul_succ]
    omega
  have high : n ≤ 2^(q*(b+1)) := (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le.trans
    (Nat.pow_le_pow_right (by decide) rounded)
  have logs := Real.log_le_log np (show (n:ℝ)≤(2:ℝ)^(q*(b+1)) by exact_mod_cast high)
  rw [Real.log_pow] at logs
  push_cast at logs
  let e := Real.log v/((q:ℝ)*Real.log 2)
  have s : Real.log n*e ≤ ((b:ℝ)+1)*Real.log v := by
    dsimp [e]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (mul_pos qpos l2)).mpr
    linarith only [mul_le_mul_of_nonneg_right logs logv.le]
  have power : (n:ℝ)^e ≤ v^b*v := by
    rw [Real.rpow_def_of_pos np,← pow_succ]
    have eq : ((b:ℝ)+1)*Real.log v=Real.log (v^(b+1)) := by rw [Real.log_pow]; push_cast; rfl
    rw [eq] at s
    simpa only [Real.exp_log (pow_pos vpos _)] using Real.exp_le_exp.mpr s
  change (Q₀:ℝ)*c/v*(n:ℝ)^(1+e) ≤ _
  rw [Real.rpow_add np,Real.rpow_one]
  have scaled := mul_le_mul_of_nonneg_left power (show 0≤(Q₀:ℝ)*c*(n:ℝ)/v by positivity)
  have cancel : (Q₀:ℝ)*c*(n:ℝ)/v*(v^b*v)= (Q₀:ℝ)*c*n*v^b := by field_simp
  rw [cancel] at scaled
  calc
    _ = (Q₀:ℝ)*c*(n:ℝ)/v*((n:ℝ)^e) := by ring
    _ ≤ _ := scaled.trans paid

/-- The diagonal logarithmic-depth transfer used in the paper's open question.
The lower visit count at this depth is a hypothesis on the observed prefix. -/
theorem balanced_record_of_visits {x n : ℕ} (hn : 0 < n)
    (distinct : Set.InjOn (fun i : ℕ => T^[i] x) ↑(range n)) {c : ℝ} (hc : 0 ≤ c) :
    let d := Nat.log 2 n / 23
    c * n * critical^(2*d) ≤ hits d d n x →
      c / (6*critical^2) * (n : ℝ)^(1 + Real.log (6*critical^2)/(23*Real.log 2))
        ≤ (record n x : ℝ) + 1 := by
  have bound := logarithmic_depth_record (a₀ := 0) (b₀ := 0) (u := 1) (w := 1)
    (q := 23) hn (by decide) (by decide) distinct hc
  norm_num [← pow_mul] at bound
  exact bound

end Collatz.GrowingValuationDepths
