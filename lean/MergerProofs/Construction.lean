module

public import MergerProofs.Lift

@[expose] public section

/-!
# Constructing checkpoint mergers

A shortest inverse path supplies the seed. The modular lift fixes the reset and
the merger clock on one complete reduced progression of cofactors.
-/

namespace Collatz.CheckpointInverseTree

open Branch CheckpointGrowingDepth CheckpointDepthBarrier TernaryTransport

/-- The exchange rate between a halving in the inverse tree and time to the checkpoint. -/
noncomputable def depthScale : ℝ := Real.log 3 / Real.log (3/2)

theorem depthScale_pos : 0 < depthScale :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- A path ending at 1, including possible returns to 1, using exactly
p odd steps and at most e halvings. -/
def Seed (p e : ℕ) : Prop :=
  ∃ (w : List Branch) (y : ℕ), 0 < y ∧ Follows w y ∧
    T^[w.length] y = 1 ∧ oddCount w = p ∧ w.length ≤ p+e

/-- Append the orbit 1 → 2 → 1. This spends one odd step and one halving. -/
private theorem add_loop {p e : ℕ} (seed : Seed p e) : Seed (p+1) (e+1) := by
  obtain ⟨w, y, positive, follows, ends, odds, length⟩ := seed
  have loopAtOne : Follows [.K, .J] (T^[w.length] y) := by
    rw [ends]
    exact ⟨rfl, rfl, trivial⟩
  refine ⟨w ++ [.K, .J], y, positive,
    (follows_append _ _ _).2 ⟨follows, loopAtOne⟩, ?_, ?_, ?_⟩
  · rw [List.length_append, Nat.add_comm, Function.iterate_add_apply, ends]
    decide
  · rw [oddCount_append, odds]
    rfl
  · simpa only [List.length_append, List.length_cons, List.length_nil] using
      (show w.length + 2 ≤ (p + 1) + (e + 1) by omega)

/-- Repeating the loop at 1 witnesses every inverse depth, starting with the empty path. -/
theorem loop_seed (p : ℕ) : Seed p p := by
  induction p with
  | zero => exact ⟨[], 1, by decide, trivial, rfl, rfl, by decide⟩
  | succ p ih => exact add_loop ih

/-- Minimum number of halvings among positive paths to 1 with p odd steps. -/
noncomputable def inverseHalvings (p : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ e, Seed p e from ⟨p, loop_seed p⟩)

theorem minimum_seed (p : ℕ) : Seed p (inverseHalvings p) := by
  classical
  exact Nat.find_spec (p := Seed p) _

private theorem minimum_le {p e : ℕ} (s : Seed p e) : inverseHalvings p ≤ e := by
  classical
  exact Nat.find_min' _ s

/-- Repeating the two-step orbit at 1 gives an even-step budget of one per odd step. -/
theorem inverseHalvings_le_self (p : ℕ) : inverseHalvings p ≤ p := minimum_le (loop_seed p)

theorem inverseHalvings_succ_le (p : ℕ) : inverseHalvings (p+1) ≤ inverseHalvings p+1 :=
  minimum_le (add_loop (minimum_seed p))

theorem oddCount_le_length (w : List Branch) : oddCount w ≤ w.length :=
  Collatz.oddCount_le_length w

theorem inverseHalvings_le_of_path {w : List Branch} {y p : ℕ} (yp : 0 < y)
    (fw : Follows w y) (last : T^[w.length] y = 1) (enough : p ≤ oddCount w) :
    inverseHalvings p ≤ w.length-oddCount w := by
  apply minimum_le
  rcases eq_or_lt_of_le enough with eqn | strict
  · exact ⟨w,y,yp,fw,last,eqn.symm,by have := oddCount_le_length w; omega⟩
  · obtain ⟨a,b,rfl,_,odds⟩ := proper_suffix_count strict
    have follows := ((follows_append a b y).1 fw).2
    rw [List.length_append,Nat.add_comm,Function.iterate_add_apply] at last
    refine ⟨b,_,iterate_pos _ _ yp,follows,last,odds,?_⟩
    rw [List.length_append,oddCount_append,odds]
    have := oddCount_le_length a; omega

/-- A smaller positive start reaches the checkpoint of this particular x at clock j. -/
def MergerAt (r v j x : ℕ) : Prop :=
  ∃ z : ℕ, 0 < z ∧ z < x ∧ padicValNat 2 (x+1) = r ∧
    padicValNat 3 x = v ∧ Follows (List.replicate r .K ++ [.J,.K]) x ∧
    T^[j] z = T^[r+2] x

/-- A merger with both prescribed valuations and the one-halving reset. -/
def Merger (r v j : ℕ) : Prop := ∃ x, MergerAt r v j x

/-- At one fixed clock the cofactor ranges over a reduced progression with
only two and three in its modulus. Every member from the first term onward works. -/
def MergerProgression (r v j : ℕ) : Prop :=
  ∃ a b : ℕ, b.Coprime (3^a*2^(r+2)) ∧
    ∀ q ≥ b, q ≡ b [MOD 3^a*2^(r+2)] → MergerAt r v j (3^v*q)

theorem MergerProgression.merger {r v j : ℕ} (h : MergerProgression r v j) : Merger r v j := by
  obtain ⟨_,b,_,family⟩ := h
  exact ⟨_,family b le_rfl Nat.ModEq.rfl⟩

private theorem lift_parameters {r v a L y : ℕ} (hr : 2 ≤ r) (ap : 0 < a)
    (unit : (y+1)%3 ≠ 0) (bound : ℕ) :
    ∃ b : ℕ, b.Coprime (3^a*2^(r+2)) ∧ ∀ q ≥ b, q ≡ b [MOD 3^a*2^(r+2)] →
      bound < q ∧ q%3 ≠ 0 ∧ 3^a ∣ 2^L*q+y+1 ∧
      padicValNat 2 (3^v*q+1) = r ∧ Follows (List.replicate r .K ++ [.J,.K]) (3^v*q) := by
  let M := 3^a
  let N := 2^(r+2)
  let bin := 2^r*resetQ r-1
  let : NeZero M := ⟨by dsimp [M]; positivity⟩
  let : NeZero N := ⟨by dsimp [N]; positivity⟩
  obtain ⟨u,hu⟩ := exists_mul_modEq_of_coprime M (2^L) ((M-1)*(y+1))
    ((by decide : Nat.Coprime 2 3).pow L a)
  obtain ⟨b,hb⟩ := exists_mul_modEq_of_coprime N (3^v) bin
    ((by decide : Nat.Coprime 3 2).pow v (r+2))
  obtain ⟨q₀,h₃,h₂⟩ := exists_modEq_pair M N u b ((by decide : Nat.Coprime 3 2).pow a (r+2))
  have compatible (q : ℕ) (congr : q ≡ q₀ [MOD M*N]) (big : bin ≤ 3^v*q) :
      q%3 ≠ 0 ∧ 3^a ∣ 2^L*q+y+1 ∧
      padicValNat 2 (3^v*q+1) = r ∧ Follows (List.replicate r .K ++ [.J,.K]) (3^v*q) := by
    have tern := ((congr.of_dvd (dvd_mul_right M N)).trans h₃).mul_left (2^L)
    have binary := (((congr.of_dvd (dvd_mul_left N M)).trans h₂).mul_left (3^v)).trans hb
    have positive : 0 < M := by dsimp [M]; positivity
    have sum : (M-1)*(y+1)+(y+1) = M*(y+1) := by
      rw [← Nat.succ_mul]; congr 1; omega
    have zero : 2^L*q+(y+1) ≡ 0 [MOD M] := by
      calc
        _ ≡ (M-1)*(y+1)+(y+1) [MOD M] := (tern.trans hu).add_right _
        _ = M*(y+1) := sum
        _ ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)
    have qunit : q%3 ≠ 0 := by
      intro bad
      have red := zero.of_dvd (show 3 ∣ M from dvd_pow_self 3 ap.ne')
      rw [Nat.ModEq,Nat.add_mod,Nat.mul_mod,bad] at red
      exact unit (by simpa using red)
    exact ⟨qunit,Nat.modEq_zero_iff_dvd.1 (by simpa only [Nat.add_assoc] using zero),
      reset_of_congruence binary big⟩
  let base := q₀+M*N*(bound+bin+1)
  have congr : base ≡ q₀ [MOD M*N] := by dsimp [base]; rw [Nat.ModEq]; simp [Nat.add_mod]
  have mp : 0 < M*N := by dsimp [M,N]; positivity
  have size : bound+bin+1 ≤ base :=
    (Nat.le_mul_of_pos_left _ mp).trans (Nat.le_add_left _ _)
  have large (q : ℕ) (hq : base ≤ q) : bin ≤ 3^v*q :=
    (show bin ≤ q by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨unit3,_,_,reset⟩ := compatible base congr (large base le_rfl)
  have odd : (3^v*base)%2 = 1 :=
    (follows_replicate_K r _).mp ((follows_append _ _ _).mp reset).1 0 (by omega)
  have unit2 : ¬ 2 ∣ base := fun bad => by
    have := bad.trans (dvd_mul_left base (3^v))
    omega
  have cop2 : base.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.2 unit2).symm
  have cop3 : base.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.2 (by omega)).symm
  refine ⟨base,(cop3.pow_right a).mul_right (cop2.pow_right (r+2)),?_⟩
  intro q hq same
  exact ⟨by omega,compatible q (same.trans congr) (large q hq)⟩

/-- A translated suffix with an all-odd prefix supplies smaller visitors on a
reduced cofactor progression. Its endpoint can be any value on the suffix. -/
theorem smaller_visitors_of_suffix {r v a y : ℕ} {w : List Branch} (hr : 2 ≤ r)
    (ap : 0 < a) (unit : (y+1)%3 ≠ 0) (fw : Follows w y)
    (gain : 2^(a+w.length) < 3^(a+v)) :
    ∃ b : ℕ, b.Coprime (3^a * 2^(r+2)) ∧ ∀ q ≥ b, q ≡ b [MOD 3^a * 2^(r+2)] →
      padicValNat 2 (3^v*q+1) = r ∧ padicValNat 3 (3^v*q) = v ∧
      Follows (List.replicate r .K ++ [.J,.K]) (3^v*q) ∧
      ∃ z, 0 < z ∧ z < 3^v*q ∧ T^[a+w.length] z = 3^oddCount w*q + T^[w.length] y ∧
        3^a*(z+1) = 2^(a+w.length)*q+2^a*(y+1) := by
  obtain ⟨b,cop,parameters⟩ := lift_parameters (v := v) (L := w.length) hr ap unit (2^a*(y+1))
  refine ⟨b,cop,?_⟩
  intro q hq same
  obtain ⟨size,qunit,⟨k,hk⟩,binary,reset⟩ := parameters q hq same
  let x := 3^v*q
  let z := gamma^[a] (k-1)
  have kp : 0 < k := by by_contra! zero; simp [show k=0 by omega] at hk
  have ks : k-1+1 = k := by omega
  have root : z+1 = 2^a*k := by simpa only [ks] using gamma_iter_add_one a (k-1)
  have first : T^[a] z = 2^w.length*q+y := by
    change T^[a] (gamma^[a] (k-1)) = _
    rw [run_complete]
    have shift := rho_iter_add_one a (k-1)
    rw [ks,←hk] at shift; omega
  have zp : 0 < z := by
    have two := Nat.one_lt_pow ap.ne' (by decide : 1 < 2)
    have := Nat.le_mul_of_pos_right (2^a) kp
    omega
  have balance : 3^a*(z+1) = 2^(a+w.length)*q+2^a*(y+1) := by
    calc
      _ = 2^a*(3^a*k) := by rw [root]; ring
      _ = _ := by rw [←hk,pow_add]; ring
  have small : z < x := by
    have slack := Nat.mul_le_mul_right q (show 2^(a+w.length)+1 ≤ 3^(a+v) from gain)
    have bound : 3^a*(z+1) < 3^a*x := by
      rw [balance,show 3^a*x=3^(a+v)*q by dsimp [x]; rw [pow_add]; ring]
      rw [Nat.add_mul,Nat.one_mul] at slack
      omega
    exact (Nat.lt_of_mul_lt_mul_left bound).le
  refine ⟨binary, padicValNat_three_of_three_pow_mul_unit qunit rfl, reset, z, zp, small, ?_, balance⟩
  rw [Nat.add_comm, Function.iterate_add_apply, first, (residue_lift w y q fw).2]

/-- Lift a positive path to 1 with v+1 odd steps to a merger at *any* reset
length. The integer power comparison is the only size requirement. -/
private theorem cofactor_class_of_seed {r v a y : ℕ} {w : List Branch} (hr : 2 ≤ r)
    (ap : 0 < a) (unit : (y+1)%3 ≠ 0) (fw : Follows w y)
    (last : T^[w.length] y = 1) (odds : oddCount w = v+1)
    (gain : 2^(a+w.length) < 3^(a+v)) :
    ∃ b : ℕ, b.Coprime (3^a * 2^(r+2)) ∧ ∀ q ≥ b, q ≡ b [MOD 3^a * 2^(r+2)] →
      MergerAt r v (r+(a+w.length)+2) (3^v*q) := by
  obtain ⟨b, cop, family⟩ := smaller_visitors_of_suffix hr ap unit fw gain
  refine ⟨b, cop, fun q hq same => ?_⟩
  obtain ⟨binary, ternary, reset, z, zp, small, middle, _⟩ := family q hq same
  let x := 3^v*q
  rw [last, odds, pow_succ] at middle
  have odd : x%2 = 1 := (follows_replicate_K r x).mp ((follows_append _ _ x).mp reset).1 0 (by omega)
  have image := two_mul_T_odd odd
  have join : T^[(a+w.length)+1] z = T x := by
    rw [Function.iterate_succ_apply',middle,show 3^v*3*q+1=2*T x by rw [image]; dsimp [x]; ring]
    exact T_eta _
  refine ⟨z,zp,small,binary,ternary,reset,?_⟩
  rw [show r+(a+w.length)+2 = (r+1)+((a+w.length)+1) by omega]
  exact carry_to_checkpoint join

theorem merger_progression_of_seed {r v a y : ℕ} {w : List Branch} (hr : 2 ≤ r)
    (ap : 0 < a) (unit : (y+1)%3 ≠ 0) (fw : Follows w y)
    (last : T^[w.length] y = 1) (odds : oddCount w = v+1)
    (gain : 2^(a+w.length) < 3^(a+v)) : MergerProgression r v (r+(a+w.length)+2) :=
  ⟨a, cofactor_class_of_seed hr ap unit fw last odds gain⟩

theorem merger_of_seed {r v a y : ℕ} {w : List Branch} (hr : 2 ≤ r)
    (ap : 0 < a) (unit : (y+1)%3 ≠ 0) (fw : Follows w y)
    (last : T^[w.length] y = 1) (odds : oddCount w = v+1)
    (gain : 2^(a+w.length) < 3^(a+v)) : Merger r v (r+(a+w.length)+2) :=
  (merger_progression_of_seed hr ap unit fw last odds gain).merger

/-- A minimum path at depth v supplies an admissible path at v+1 at a cost
of at most two shortcuts. A root congruent to 2 modulo 3 already has an odd
predecessor. One doubling can repair the residue of that predecessor. -/
private theorem admissible_seed (v : ℕ) :
    ∃ (w : List Branch) (y : ℕ), 0 < y ∧ (y+1)%3 ≠ 0 ∧ Follows w y ∧
      T^[w.length] y = 1 ∧ oddCount w = v+1 ∧ w.length ≤ v+inverseHalvings v+2 := by
  obtain ⟨w,y,yp,actual,last,count,len⟩ := minimum_seed v
  by_cases unit : (y+1)%3 ≠ 0
  · have loop : Follows [.K,.J] 1 := ⟨rfl,rfl,trivial⟩
    refine ⟨w++[.K,.J],y,yp,unit,(follows_append _ _ _).2 ⟨actual,last ▸ loop⟩,?_,?_,?_⟩
    · rw [List.length_append,Nat.add_comm,Function.iterate_add_apply,last]; decide
    · rw [oddCount_append,count]; rfl
    · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  · let z := gamma (y/3)
    have step : T z = y := by rw [show z = gamma (y/3) from rfl,T_gamma]; unfold rho; omega
    have zpos : 0 < z := by dsimp [z,gamma]; omega
    have first : Follows (.K::w) z :=
      ⟨by dsimp [z,gamma]; omega, step ▸ actual⟩
    have endOne : T^[(.K::w).length] z = 1 := by
      simpa only [List.length_cons,Function.iterate_succ_apply,step] using last
    have odds : oddCount (.K::w) = v+1 := by simp only [oddCount,count]
    by_cases legal : (z+1)%3 ≠ 0
    · exact ⟨_,z,zpos,legal,first,endOne,odds,by simp only [List.length_cons]; omega⟩
    · have half : T (2*z) = z := T_eta _
      refine ⟨.J::.K::w,2*z,by omega,by omega,⟨by omega,by rw [half]; exact first⟩,?_,odds,?_⟩
      · simpa only [List.length_cons,Function.iterate_succ_apply,half,step] using last
      · simp only [List.length_cons]; omega

/-- Every integer clock at or above the real threshold is attainable. The
two starts may be chosen afresh for each clock and each pair of depths. -/
theorem positive_progression_at_clock {r v n : ℕ} (hr : 2 ≤ r)
    (clock : ((inverseHalvings v+2 : ℕ) : ℝ)*depthScale ≤ n) :
    ∃ a : ℕ, 0 < a ∧ ∃ b : ℕ, b.Coprime (3^a * 2^(r+2)) ∧
      ∀ q ≥ b, q ≡ b [MOD 3^a * 2^(r+2)] → MergerAt r v (r+n+2) (3^v*q) := by
  obtain ⟨w,y,yp,unit,fw,last,odds,len⟩ := admissible_seed v
  let D := w.length-v
  have wl := oddCount_le_length w
  have splitL : v+D = w.length := by dsimp [D]; omega
  have bound : 3^D*2^n ≤ 3^n := by
    apply le_trans _ ((log_threshold_iff (inverseHalvings v+2) n).1 clock)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by dsimp [D]; omega))
  have tern : 3^v < 2^w.length := by
    have aff := affine_certificate w y fw
    rw [last,Nat.mul_one,odds,pow_succ] at aff
    have := Nat.le_mul_of_pos_right (3^v*3) yp
    have positive : 0 < (3:ℕ)^v := by positivity
    omega
  have fits : w.length < n := by
    by_contra! short
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le short
    have impossible : 3^w.length < 3^w.length := calc
      _ = 3^D*3^v := by rw [←pow_add, Nat.add_comm, splitL]
      _ < 3^D*2^w.length := Nat.mul_lt_mul_of_pos_left tern (by positivity)
      _ = (3^D*2^n)*2^k := by rw [hk,pow_add]; ring
      _ ≤ 3^n*3^k := Nat.mul_le_mul bound (Nat.pow_le_pow_left (by decide) k)
      _ = _ := by rw [←pow_add,hk]
    exact impossible.false
  have strict : 3^D*2^n < 3^n := by
    apply lt_of_le_of_ne bound
    intro equal
    have twice : 2 ∣ 3^D*2^n :=
      (dvd_pow_self 2 (by omega : n ≠ 0)).trans (dvd_mul_left (2^n) (3^D))
    have odd : 3^n ≡ 1 [MOD 2] := by simpa using (show 3 ≡ 1 [MOD 2] by decide).pow n
    change 3^n%2 = 1 at odd
    rw [equal] at twice
    omega
  let a := n-w.length
  have total : a+w.length = n := Nat.sub_add_cancel fits.le
  have gain : 2^(a+w.length) < 3^(a+v) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 3^D)
    rw [total,←pow_add,show D+(a+v)=n by omega]
    exact strict
  have ap : 0 < a := by dsimp [a]; omega
  refine ⟨a, ap, ?_⟩
  simpa only [total] using cofactor_class_of_seed hr ap unit fw last odds gain

theorem merger_progression_at_clock {r v n : ℕ} (hr : 2 ≤ r)
    (clock : ((inverseHalvings v+2 : ℕ) : ℝ)*depthScale ≤ n) :
    MergerProgression r v (r+n+2) := by
  obtain ⟨a, _, family⟩ := positive_progression_at_clock hr clock
  exact ⟨a, family⟩

theorem merger_at_clock {r v n : ℕ} (hr : 2 ≤ r)
    (clock : ((inverseHalvings v+2 : ℕ) : ℝ)*depthScale ≤ n) :
    Merger r v (r+n+2) :=
  (merger_progression_at_clock hr clock).merger

/-- Taking the first eligible clock gives the improved deadline at every depth. -/
theorem sharp_inverse_tree_deadline {r : ℕ} (hr : 2 ≤ r) (v : ℕ) :
    Merger r v (r+⌈((inverseHalvings v+2 : ℕ) : ℝ)*depthScale⌉₊+2) :=
  merger_at_clock hr (Nat.le_ceil _)

/-- The previously stated exact clock is also attainable. -/
theorem inverse_tree_deadline {r : ℕ} (hr : 2 ≤ r) (v : ℕ) :
    Merger r v (r+⌈((inverseHalvings v+3 : ℕ) : ℝ)*depthScale⌉₊+3) := by
  let n := ⌈((inverseHalvings v+3 : ℕ) : ℝ)*depthScale⌉₊
  have nonneg := depthScale_pos.le
  have le : ((inverseHalvings v+2 : ℕ) : ℝ)*depthScale ≤ (n : ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : inverseHalvings v+2 ≤ inverseHalvings v+3)) nonneg
  have cap : ((inverseHalvings v+2 : ℕ) : ℝ)*depthScale ≤ ((n+1 : ℕ) : ℝ) :=
    le.trans (by exact_mod_cast Nat.le_succ n)
  simpa only [Nat.add_assoc] using merger_at_clock hr cap

/-- One additive constant must work for every prescribed r and v. -/
def UniformCoefficient (c : ℝ) : Prop :=
  ∃ B : ℝ, ∀ r v : ℕ, 2 ≤ r → 1 ≤ v →
    ∃ j : ℕ, Merger r v j ∧ (j : ℝ) ≤ r+c*v+B

end Collatz.CheckpointInverseTree
