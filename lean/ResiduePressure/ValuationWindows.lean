module

public import RankedGap.ParityPacking
public import ResiduePressure.RunCounts

@[expose] public section

/-! Finite visit counts from disjoint parity windows. A marked window contains
one even step followed by a run of odd steps, which forces a mixed valuation visit. -/

namespace Collatz.ValuationWindowPacking

open Finset Branch ParityShift ParityPacking ResiduePressure

private def bit (y : ℕ) : Bool := decide (y%2=1)

private def window (d y : ℕ) (t : Fin d) : Bool := bit (T^[t.val] y)

private def chunks (d l y : ℕ) (j : Fin l) : Fin d → Bool := window d (T^[d*j.val] y)

private theorem itinerary_eq {m y z : ℕ}
    (same : ∀ t<m, bit (T^[t] y) = bit (T^[t] z)) : itinerary m y = itinerary m z := by
  induction m generalizing y z with
  | zero => rfl
  | succ m ih =>
    have test : decide (y%2=1) = decide (z%2=1) := same 0 (Nat.succ_pos _)
    have head : (y%2=1) ↔ (z%2=1) := by
      by_cases left : y%2=1 <;> by_cases right : z%2=1 <;> simp_all
    have even : (y%2=0) ↔ (z%2=0) := by omega
    have tail := ih (y:=T y) (z:=T z) (fun t ht => by
      simpa only [Function.iterate_succ_apply] using same (t+1) (by omega))
    simp [itinerary, even, tail]

private theorem chunks_inj {d l y z : ℕ} (hd : 0<d) (hy : y<2^(d*l)) (hz : z<2^(d*l))
    (same : chunks d l y = chunks d l z) : y=z := by
  have eq : itinerary (d*l) y = itinerary (d*l) z := by
    apply itinerary_eq
    intro t ht
    let j : Fin l := ⟨t/d,(Nat.div_lt_iff_lt_mul hd).mpr (by simpa [mul_comm] using ht)⟩
    let i : Fin d := ⟨t%d,Nat.mod_lt _ hd⟩
    have atTime := congrFun (congrFun same j) i
    change bit (T^[t%d] (T^[d*(t/d)] y)) = bit (T^[t%d] (T^[d*(t/d)] z)) at atTime
    simpa only [← Function.iterate_add_apply, Nat.mod_add_div] using atTime
  have fy := follows_itinerary (d*l) y
  have fz := follows_itinerary (d*l) z
  rw [← eq] at fz
  have congruence := ((follows_iff_modEq _ _).mp fy).trans ((follows_iff_modEq _ _).mp fz).symm
  simpa only [Nat.ModEq,itinerary_length,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hz] using congruence

private noncomputable def tally (g : ℕ → ℝ) (n x : ℕ) : ℝ :=
  ∑ i ∈ range n, g (T^[i] x)

private theorem tally_mul (g : ℕ → ℝ) (d k x : ℕ) :
    ∑ i ∈ range k, tally g d (T^[d*i] x) = tally g (d*k) x := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.mul_succ]
    unfold tally
    rw [sum_range_add]
    apply congrArg (_ + ·)
    apply sum_congr rfl
    intro i _
    rw [← Function.iterate_add_apply,Nat.add_comm i]

private theorem tally_succ (g : ℕ → ℝ) (n x : ℕ) :
    tally g (n+1) x = g x + tally g n (T x) := by
  simp [tally, sum_range_succ', Function.iterate_succ_apply, add_comm]

/-- An arbitrary positive code on full d-letter chunks. Z is its total mass.
The orbit is sampled at all k block boundaries of the encoded prefix. -/
private theorem chunk_information {d l k x : ℕ} (hd : 0<d) (hk : 0<k)
    (separate : DistinctBlocks x (d*l) k) (small : ∀ i<k, T^[(d*l)*i] x < 2^(d*l))
    (W : (Fin d → Bool) → ℝ) (wpos : ∀ w, 0<W w) {Z : ℝ}
    (zpos : 0<Z) (total : ∑ w, W w = Z) (g : ℕ → ℝ)
    (chunk : ∀ y, tally g d y ≤ Real.log (W (window d y))) :
    (k:ℝ)*Real.log k + tally g (d*l*k) x ≤ (k:ℝ)*l*Real.log Z := by
  classical
  let u i := chunks d l (T^[(d*l)*i] x)
  let mass (v : Fin l → Fin d → Bool) := ∏ j, W (v j)
  have mp (v) : 0 < mass v := prod_pos (fun j _ => wpos (v j))
  have inj : Set.InjOn u ↑(range k) := by
    intro i hi j hj eq
    exact separate hi hj (chunks_inj hd (small i (mem_range.mp hi)) (small j (mem_range.mp hj)) eq)
  have massSum : ∑ i ∈ range k, mass (u i) ≤ Z^l := calc
    _ = ∑ v ∈ (range k).image u, mass v := (sum_image (f:=mass) inj).symm
    _ ≤ ∑ v, mass v := sum_le_univ_sum_of_nonneg (fun v => (mp v).le)
    _ = _ := by rw [← total]; exact (Fintype.sum_pow W l).symm
  have boundBlock (i : ℕ) : tally g (d*l) (T^[(d*l)*i] x) ≤ Real.log (mass (u i)) := by
    dsimp only [mass]
    rw [← tally_mul g d l,Real.log_prod (fun j _ => (wpos _).ne')]
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_le_sum (fun j _ => chunk _)
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have zp : 0<Z^l := pow_pos zpos _
  have tangent (i : ℕ) : Real.log ((k:ℝ)/Z^l) + tally g (d*l) (T^[(d*l)*i] x) ≤
      ((k:ℝ)/Z^l)*mass (u i)-1 := by
    calc
      _ ≤ Real.log ((k:ℝ)/Z^l) + Real.log (mass (u i)) := add_le_add_right (boundBlock i) _
      _ = Real.log (((k:ℝ)/Z^l)*mass (u i)) := (Real.log_mul (div_pos kp zp).ne' (mp _).ne').symm
      _ ≤ _ := Real.log_le_sub_one_of_pos (mul_pos (div_pos kp zp) (mp _))
  have all := sum_le_sum (s:=range k) (fun i _ => tangent i)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
    ← Finset.mul_sum,tally_mul,Real.log_div kp.ne' zp.ne',Real.log_pow] at all
  have cap := mul_le_mul_of_nonneg_left massSum (div_pos kp zp).le
  rw [div_mul_cancel₀ _ zp.ne'] at cap
  linarith only [all,cap]

private def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

private noncomputable def law {d : ℕ} (p : ℝ) (w : Fin d → Bool) : ℝ := ∏ j, coin p (w j)

private def allOdd (d : ℕ) : Fin d → Bool := fun _ => true

private theorem allOdd_gives_hit {a b y : ℕ} (all : window (a+b) y = allOdd _) :
    2^a*3^b ∣ T^[b] y+1 := by
  have run : a+b ≤ padicValNat 2 (y+1) := by
    by_contra! before
    have h := congrFun all ⟨_,before⟩
    change decide ((T^[padicValNat 2 (y+1)] y)%2=1) = true at h
    rw [(maximal_run_valuation y).2] at h
    contradiction
  have vals := valuations_during_maximal_run y b (by omega)
  exact ((by decide : Nat.Coprime 2 3).pow ..).mul_dvd_of_dvd_of_dvd
    ((Valuation.dvd_iff (by omega)).mpr (show a ≤ _ by omega))
    ((Valuation.dvd_iff (by omega)).mpr (show b ≤ _ by omega))

private noncomputable def score (p : ℝ) (a b y : ℕ) : ℝ :=
  Real.log (coin p (bit y)) - (if 2^a*3^b ∣ y+1 then Real.log 2 else 0)

private theorem score_eq (p : ℝ) (a b n y : ℕ) :
    tally (score p a b) n y =
      (oddCount (itinerary n y):ℝ)*Real.log p +
      ((n:ℝ)-oddCount (itinerary n y))*Real.log (1-p) -
      (visits (fun z => 2^a*3^b ∣ z+1) n y:ℝ)*Real.log 2 := by
  induction n generalizing y with
  | zero => simp [tally,visits,itinerary,oddCount]
  | succ n ih =>
    rw [tally_succ,ih]
    by_cases e : y%2=0 <;> by_cases hit : 2^a*3^b ∣ y+1 <;>
      simp [score,coin,bit,visits,itinerary,oddCount,e,hit,show (y%2=1) ↔ ¬y%2=0 by omega] <;> ring

private theorem score_when_marked {d : ℕ} {p : ℝ} (hp : 0<p) (hp' : p<1) (a b y : ℕ)
    (mark : (Fin d → Bool) → Prop) [DecidablePred mark]
    (witness : mark (window d y) → ∃ i<d, 2^a*3^b ∣ T^[i] y+1) :
    tally (score p a b) d y ≤
      Real.log (if mark (window d y) then law p (window d y)/2 else law p (window d y)) := by
  let pay (z : ℕ) := if 2^a*3^b ∣ z+1 then Real.log 2 else 0
  have coinPos (c : Bool) : 0<coin p c := by cases c <;> simp [coin,hp,sub_pos.mpr hp']
  have sums : tally (score p a b) d y =
      Real.log (law p (window d y)) - ∑ i ∈ range d, pay (T^[i] y) := by
    rw [tally, law,Real.log_prod (fun j _ => (coinPos _).ne')]
    simp only [score,sum_sub_distrib]
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  have paid : ∀ i, 0 ≤ pay (T^[i] y) := by
    intro i
    dsimp [pay]
    split <;> positivity
  rw [sums]
  by_cases all : mark (window d y)
  · have probPos : 0 < law p (window d y) := prod_pos (fun j _ => coinPos ((window d y) j))
    rw [ite_eq_left all,Real.log_div probPos.ne' (by norm_num : (2:ℝ) ≠ 0)]
    obtain ⟨i,hi,hit⟩ := witness all
    have one := single_le_sum (f:=fun i => pay (T^[i] y)) (fun i _ => paid i)
      (mem_range.mpr hi)
    have paidAt : pay (T^[i] y) = Real.log 2 := ite_eq_left hit
    rw [paidAt] at one
    linarith
  · rw [ite_eq_right all]
    exact sub_le_self _ (sum_nonneg (fun i _ => paid i))

open ParityFrequency

/-- An explicit rate for the lower odd-count estimate. Distinct positive inputs
pay at most log(R+1) for all their +1 corrections together. -/
theorem finite_odd_lower {n x R : ℕ} (hx : 0<x)
    (inj : Set.InjOn (fun i : ℕ => T^[i] x) ↑(range n))
    (height : ∀ i<n, T^[i] x ≤ R) :
    (n:ℝ)*Real.log 2 ≤ (oddCount (itinerary n x):ℝ)*Real.log 3 + Real.log x + Real.log (R+1) := by
  let step (j : ℕ) := Real.log ((j:ℝ)+2) - Real.log (j+1)
  have nn (j) : 0 ≤ step j := sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))
  have corr {j : ℕ} (jp : 0<j) : correction j ≤ step (j-1) := by
    have cast : ((j-1:ℕ):ℝ) = (j:ℝ)-1 := by rw [Nat.cast_sub jp, Nat.cast_one]
    have pos : 0<(j:ℝ) := by exact_mod_cast jp
    have bound : correction j ≤ Real.log (((j:ℝ)+1)/j) := by
      unfold correction
      split
      · apply Real.log_nonneg
        exact (one_le_div pos).mpr (by linarith)
      · apply Real.log_le_log (by positivity)
        have h := one_div_le_one_div_of_le pos (show (j:ℝ) ≤ 3*j by linarith)
        rw [add_div,div_self pos.ne']
        linarith
    simpa [step,cast,Real.log_div (by positivity : (j:ℝ)+1≠0) pos.ne',
      show (j:ℝ)-1+2=j+1 by ring] using bound
  let f (i : ℕ) := T^[i] x-1
  have fi : Set.InjOn f ↑(range n) := by
    intro i hi j hj eq
    have pi := iterate_pos i x hx
    have pj := iterate_pos j x hx
    change T^[i] x-1=T^[j] x-1 at eq
    exact inj hi hj (show T^[i] x=T^[j] x by omega)
  have sub : (range n).image f ⊆ range R := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have high := height i (mem_range.mp hi)
    have pos := iterate_pos i x hx
    exact mem_range.mpr (by dsimp [f]; omega)
  have telescopes (j : ℕ) : ∑ i ∈ range j, step i = Real.log ((j:ℝ)+1) := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ,ih]; dsimp [step]; push_cast; ring_nf
  have sumBound : ∑ i ∈ range n, correction (T^[i] x) ≤ Real.log ((R:ℝ)+1) := calc
    _ ≤ ∑ i ∈ range n, step (f i) := sum_le_sum (fun i _ => corr (iterate_pos i x hx))
    _ = ∑ j ∈ (range n).image f, step j := (sum_image (f:=step) fi).symm
    _ ≤ ∑ j ∈ range R, step j := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nn j)
    _ = _ := telescopes R
  have endPos : (1:ℝ) ≤ T^[n] x := by exact_mod_cast iterate_pos n x hx
  linarith only [Real.log_nonneg endPos, exact_log n x hx, sumBound]

/-- Binary entropy in natural-log units. -/
noncomputable def entropy (p : ℝ) := -(p*Real.log p+(1-p)*Real.log (1-p))

/-- Range of the critical odd-input fraction p = log 2 / log 3. -/
theorem critical_range : (1:ℝ)/2 < critical ∧ critical < 1 := by
  have l3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  unfold critical
  constructor
  · apply (lt_div_iff₀ l3).mpr
    have h := Real.log_lt_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)<2^2)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  · exact (div_lt_one l3).mpr (Real.log_lt_log (by norm_num) (by norm_num))

private theorem mark_cost {N S D x R m k l : ℕ} {mass : ℝ} (length : N=m*k)
    (small : mass≤1)
    (windowBound : (k:ℝ)*Real.log k + ((S:ℝ)*Real.log critical+
      ((N:ℝ)-S)*Real.log (1-critical) - D*Real.log 2) ≤ (k:ℝ)*l*Real.log (1-mass/2))
    (odd : (N:ℝ)*Real.log 2 ≤ (S:ℝ)*Real.log 3+Real.log x+Real.log (R+1)) :
    (k:ℝ)*l*mass/2 ≤ (k:ℝ)*((m:ℝ)*entropy critical-Real.log k) +
      (Real.log critical-Real.log (1-critical))/Real.log 3*(Real.log x+Real.log (R+1)) +
      D*Real.log 2 := by
  have pp := critical_range
  have l3 : 0<Real.log 3 := Real.log_pos (by norm_num)
  have gain : 0 ≤ Real.log critical - Real.log (1-critical) :=
    sub_nonneg.mpr (Real.log_le_log (by linarith only [pp.2]) (by linarith only [pp.1]))
  have scale : critical * Real.log 3 = Real.log 2 := div_mul_cancel₀ _ l3.ne'
  have weighted : ((N:ℝ)*critical-S)*(Real.log critical-Real.log (1-critical)) ≤
      (Real.log critical-Real.log (1-critical))/Real.log 3*(Real.log x+Real.log (R+1)) := by
    have lin : ((N:ℝ)*critical-S)*Real.log 3 ≤ Real.log x+Real.log (R+1) := by
      rw [sub_mul,mul_assoc,scale]; linarith
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ l3).mpr lin) gain
    convert h using 1
    ring
  have logCut := Real.log_le_sub_one_of_pos (show 0<1-mass/2 by linarith)
  have cost := mul_le_mul_of_nonneg_left logCut (show 0 ≤ (k:ℝ)*l by positivity)
  rw [entropy]
  have cN : (N:ℝ) = (m:ℝ)*k := by exact_mod_cast length
  rw [cN] at weighted windowBound
  linarith only [weighted,windowBound,cost]

/-! In a window of length 2d, the pattern "one even input followed by d odd
inputs" can begin at any of its first d positions. These d events are
pairwise disjoint. Marking all of them recovers a factor of d in the count. -/

private def anchor {d : ℕ} (j : Fin d) : Fin (2*d) := ⟨j.val,by omega⟩

private def later {d : ℕ} (j : Fin d) (t : Fin d) : Fin (2*d) :=
  ⟨j.val+1+t.val,by omega⟩

private def marked {d : ℕ} (j : Fin d) (w : Fin (2*d) → Bool) : Prop :=
  w (anchor j)=false ∧ ∀ t : Fin d, w (later j t)=true

private instance {d : ℕ} (j : Fin d) (w : Fin (2*d) → Bool) : Decidable (marked j w) := by
  unfold marked
  infer_instance

private theorem marked_unique {d : ℕ} {w : Fin (2*d) → Bool} {i j : Fin d}
    (hi : marked i w) (hj : marked j w) : i=j := by
  have exclude {i j : Fin d} (first : marked i w) (second : marked j w) (lt : i.val<j.val) : False := by
    let t : Fin d := ⟨j.val-i.val-1,by omega⟩
    have atJ : later i t = anchor j := Fin.ext (by dsimp [anchor,later,t]; omega)
    have one := first.2 t
    rw [atJ,second.1] at one
    contradiction
  apply Fin.ext
  by_contra! ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact exclude hi hj lt
  · exact exclude hj hi gt

private theorem marked_mass {d : ℕ} (j : Fin d) (p : ℝ) :
    ∑ w : Fin (2*d) → Bool, (if marked j w then law p w else 0) = (1-p)*p^d := by
  classical
  let A : Finset (Fin (2*d)) := univ.image (later j)
  have cardA : A.card=d := by
    have h : Function.Injective (later j) := fun u v eq => Fin.ext (by simpa [later] using congrArg Fin.val eq)
    simp [A,card_image_of_injOn h.injOn]
  have outside : anchor j ∉ A := by
    simp only [A,mem_image,mem_univ,true_and,not_exists]
    intro t eq
    have h := congrArg Fin.val eq
    dsimp [anchor,later] at h
    omega
  let allow (i : Fin (2*d)) (c : Bool) :=
    (i=anchor j → c=false) ∧ (i∈A → c=true)
  have fact (w : Fin (2*d) → Bool) : marked j w ↔ ∀ i, allow i (w i) := by
    constructor
    · intro h i
      refine ⟨fun eq => eq ▸ h.1,?_⟩
      rintro memA
      obtain ⟨t,_,rfl⟩ := mem_image.mp memA
      exact h.2 t
    · intro h
      exact ⟨(h _).1 rfl,fun t => (h _).2 (mem_image_of_mem _ (mem_univ t))⟩
  let W i c := if allow i c then coin p c else 0
  have factor (w : Fin (2*d) → Bool) :
      (if marked j w then law p w else 0) = ∏ i, W i (w i) := by
    by_cases all : marked j w
    · simp [all,W,(fact w).mp all,law]
    · obtain ⟨i,fail⟩ := not_forall.mp (fun yes => all ((fact w).mpr yes))
      rw [ite_eq_right all]
      exact (prod_eq_zero (mem_univ i) (show W i (w i)=0 from ite_eq_right fail)).symm
  have localMass (i : Fin (2*d)) : ∑ c : Bool, W i c =
      (if i=anchor j then 1-p else 1)*(if i∈A then p else 1) := by
    by_cases atStart : i=anchor j
    · subst i
      simp [W,allow,coin,outside]
    · by_cases inA : i∈A <;> simp [W,allow,coin,atStart,inA]
  simp_rw [factor]
  rw [← Fintype.prod_sum,show (∏ i, ∑ c : Bool, W i c)=_ from prod_congr rfl (fun i _ => localMass i),
    prod_mul_distrib,Fintype.prod_ite_eq',prod_ite_mem_eq]
  simp [cardA]

private theorem marked_hit {a b y : ℕ} (ha : 0<a) (j : Fin (a+b))
    (yes : marked j (window (2*(a+b)) y)) :
    ∃ i<2*(a+b), 2^a*3^b ∣ T^[i] y+1 := by
  have run : window (a+b) (T^[j.val+1] y) = allOdd _ := by
    funext t
    have one := yes.2 t
    simpa only [window,allOdd,later,← Function.iterate_add_apply,Nat.add_comm t.val] using one
  have hit := allOdd_gives_hit run
  rw [← Function.iterate_add_apply] at hit
  exact ⟨_,by omega,hit⟩

private theorem marked_window_count {a b l k x : ℕ} (ha : 0<a) (hk : 0<k)
    (separate : DistinctBlocks x (2*(a+b)*l) k)
    (small : ∀ i<k, T^[(2*(a+b)*l)*i] x < 2^(2*(a+b)*l))
    {p : ℝ} (hp : 0<p) (hp' : p<1) :
    let d := a+b
    let N := 2*d*l*k
    let S := oddCount (itinerary N x)
    let D := visits (fun y => 2^a*3^b ∣ y+1) N x
    let mass := (d:ℝ)*(1-p)*p^d
    mass ≤ 1 ∧ (k:ℝ)*Real.log k + ((S:ℝ)*Real.log p + ((N:ℝ)-S)*Real.log (1-p) -
      D*Real.log 2) ≤ (k:ℝ)*l*Real.log (1-mass/2) := by
  classical
  let d := a+b
  let event (w : Fin (2*d) → Bool) := ∃ j, marked j w
  let W (w : Fin (2*d) → Bool) := if event w then law p w/2 else law p w
  let mass := (d:ℝ)*(1-p)*p^d
  have prob (w : Fin (2*d) → Bool) : 0<law p w := by
    apply prod_pos
    intro j _
    cases w j <;> simp [coin,hp,sub_pos.mpr hp']
  have pos (w) : 0<W w := by
    dsimp [W]
    split
    · exact div_pos (prob _) (by norm_num)
    · exact prob _
  have full : (∑ w : Fin (2*d) → Bool, law p w)=1 := by
    rw [show (∑ w : Fin (2*d) → Bool, law p w)=∏ _i : Fin (2*d), ∑ c : Bool, coin p c
      from (Fintype.prod_sum (fun (_ : Fin (2*d)) c => coin p c)).symm]
    simp [coin]
  have markSum (w : Fin (2*d) → Bool) :
      (if event w then law p w else 0) = ∑ j : Fin d, if marked j w then law p w else 0 := by
    by_cases ev : event w
    · obtain ⟨j,hj⟩ := ev
      rw [ite_eq_left (show event w from ⟨j,hj⟩),sum_eq_single j,ite_eq_left hj]
      · intro i _ ne
        exact ite_eq_right (fun hi => ne (marked_unique hi hj))
      · simp
    · rw [ite_eq_right ev]
      exact (sum_eq_zero (fun j _ => ite_eq_right (fun h => ev ⟨j,h⟩))).symm
  have marks : (∑ w : Fin (2*d) → Bool, if event w then law p w else 0) = mass := by
    simp_rw [markSum]
    rw [sum_comm]
    simp_rw [marked_mass]
    simp [mass,mul_assoc]
  have smallMass : mass≤1 := by
    rw [← marks,← full]
    exact sum_le_sum (fun w _ => by split <;> first | exact le_rfl | exact (prob w).le)
  have total : ∑ w, W w=1-mass/2 := by
    have term (w) : W w = law p w - (if event w then law p w else 0)/2 := by
      dsimp [W]
      split <;> ring
    simp_rw [term]
    simp only [sum_sub_distrib,div_eq_mul_inv,← Finset.sum_mul,marks,full]
  have witness (y : ℕ) (e : event (window (2*d) y)) : ∃ i<2*d, 2^a*3^b ∣ T^[i] y+1 := by
    obtain ⟨j,hj⟩ := e
    exact marked_hit ha j hj
  have result := chunk_information (show 0<2*d by dsimp [d]; omega) hk separate small W pos
    (show 0<1-mass/2 by linarith) total (score p a b)
    (fun y => score_when_marked hp hp' a b y event (witness y))
  exact ⟨smallMass,by simpa only [score_eq] using result⟩

/-- At any depth, missing the valuation target has a measurable entropy cost.
The height, the reported visits and the start account for the full cost, with
no restriction on the frequency of visits to 20 modulo 27. -/
theorem record_or_moving_visits {a b l k x R : ℕ} (ha : 0<a) (hl : 0<l) (hk : 0<k) (hx : 0<x)
    (inj : Set.InjOn (fun i : ℕ => T^[i] x) ↑(range (2*(a+b)*l*k)))
    (height : ∀ i<2*(a+b)*l*k, T^[i] x≤R) (fits : R<2^(2*(a+b)*l)) :
    ((2*(a+b)*l*k:ℕ):ℝ)*(1-critical)*critical^(a+b)/4 ≤
      (k:ℝ)*(((2*(a+b)*l:ℕ):ℝ)*entropy critical-Real.log k) +
      (Real.log critical-Real.log (1-critical))/Real.log 3*(Real.log x+Real.log (R+1)) +
      (visits (fun y => 2^a*3^b ∣ y+1) (2*(a+b)*l*k) x:ℝ)*Real.log 2 := by
  let m := 2*(a+b)*l
  have mp : 0<m := Nat.mul_pos (by omega) hl
  have idx (i : ℕ) (hi : i<k) : m*i<m*k := Nat.mul_lt_mul_of_pos_left hi mp
  have sep : DistinctBlocks x m k := by
    intro i hi j hj eq
    exact Nat.eq_of_mul_eq_mul_left mp (inj (mem_range.mpr (idx i (mem_range.mp hi)))
      (mem_range.mpr (idx j (mem_range.mp hj))) eq)
  have pp := critical_range
  have c := marked_window_count ha hk sep (fun i hi => (height _ (idx i hi)).trans_lt fits)
    (by linarith only [pp.1] : 0<critical) pp.2
  have cost := mark_cost (m:=m) rfl c.1 c.2 (finite_odd_lower hx inj height)
  dsimp [m] at cost
  push_cast at cost ⊢
  linarith only [cost]

/-- Uniform finite lower count of order N times critical^d under the explicit
height budget, for every split d=a+b. -/
theorem moving_hits_from_height {a b l k x R : ℕ} (ha : 0<a) (hl : 0<l) (hk : 0<k) (hx : 0<x)
    (inj : Set.InjOn (fun i : ℕ => T^[i] x) ↑(range (2*(a+b)*l*k)))
    (height : ∀ i<2*(a+b)*l*k, T^[i] x≤R) (fits : R<2^(2*(a+b)*l))
    (budget : 4*((k:ℝ)*(((2*(a+b)*l:ℕ):ℝ)*entropy critical-Real.log k) +
      (Real.log critical-Real.log (1-critical))/Real.log 3*(Real.log x+Real.log (R+1))) ≤
      (k:ℝ)*l*((a+b:ℕ):ℝ)*(1-critical)*critical^(a+b)) :
    ((2*(a+b)*l*k:ℕ):ℝ)*(1-critical)*critical^(a+b) ≤
      8*(visits (fun y => 2^a*3^b ∣ y+1) (2*(a+b)*l*k) x:ℝ)*Real.log 2 := by
  have cost := record_or_moving_visits ha hl hk hx inj height fits
  push_cast at cost budget ⊢
  linarith only [cost,budget]

/-- Count visits by an arbitrary observation time. Choose any block length
m=2(a+b)l which fits the observed height and let k be the number of full blocks. -/
theorem moving_hits_by_time {a b l n x R : ℕ} (ha : 0<a) (hl : 0<l) (hx : 0<x)
    (inj : Set.InjOn (fun i : ℕ => T^[i] x) ↑(range n))
    (height : ∀ i<n, T^[i] x≤R) (fits : R<2^(2*(a+b)*l)) (time : 2*(a+b)*l≤n) :
    let m := 2*(a+b)*l
    let k := n/m
    4*((k:ℝ)*((m:ℝ)*entropy critical-Real.log k) +
      (Real.log critical-Real.log (1-critical))/Real.log 3*(Real.log x+Real.log (R+1))) ≤
        (k:ℝ)*l*((a+b:ℕ):ℝ)*(1-critical)*critical^(a+b) →
    (n:ℝ)*(1-critical)*critical^(a+b) ≤
      16*(visits (fun y => 2^a*3^b ∣ y+1) n x:ℝ)*Real.log 2 := by
  intro m k budget
  have mp : 0<m := Nat.mul_pos (by omega) hl
  have kp : 0<k := Nat.div_pos time mp
  let N := m*k
  have trim : N≤n := Nat.mul_div_le n m
  have enough : (n:ℝ) ≤ 2*(N:ℝ) := by
    have lower : m≤N := Nat.le_mul_of_pos_right _ kp
    have id := Nat.mod_add_div n m
    have small := Nat.mod_lt n mp
    change n%m + N = n at id
    exact_mod_cast (show n≤2*N by omega)
  have someHits := moving_hits_from_height ha hl kp hx
    (inj.mono (by exact_mod_cast range_mono trim)) (fun i hi => height i (hi.trans_le trim)) fits budget
  let test (y : ℕ) := 2^a*3^b ∣ y+1
  have tally := visits_add test N (n-N) x
  rw [Nat.add_sub_of_le trim] at tally
  have monotone : (visits test N x:ℝ) ≤ visits test n x := by
    exact_mod_cast (show visits test N x≤visits test n x by omega)
  change (N:ℝ)*(1-critical)*critical^(a+b) ≤ 8*(visits test N x:ℝ)*Real.log 2 at someHits
  change (n:ℝ)*(1-critical)*critical^(a+b) ≤ 16*(visits test n x:ℝ)*Real.log 2
  have pp := critical_range
  have weight : 0≤(1-critical)*critical^(a+b) :=
    mul_nonneg (sub_nonneg.mpr pp.2.le) (pow_nonneg (by linarith only [pp.1]) _)
  linarith only [mul_le_mul_of_nonneg_right enough weight,someHits,
    mul_le_mul_of_nonneg_right monotone (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]

end Collatz.ValuationWindowPacking
