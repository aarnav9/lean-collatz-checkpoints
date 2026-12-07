module

public import RankedGap.Obstruction

@[expose] public section

/-! For the decimal endings 1, 3, and 9 we give an all-input logarithmic
deadline, an inverse family with a lower coefficient above one, and an
obstruction to every finite ranked-gap certificate. -/

namespace Collatz.ContractingBlocks

open RankedGap

/-- Decimal endings in the target. -/
def q10Target : Finset ℕ := {1, 3, 9}

/-- After entry to these residues, the next value stays here or hits the target. -/
def q10Component : Finset ℕ := {2, 4, 6, 7, 8}

private theorem core_step {x : ℕ} (hc : x % 10 ∈ q10Component) :
    (T x) % 10 ∈ q10Component ∨ (T x) % 10 ∈ q10Target := by
  simp only [T, q10Component, q10Target, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
  split_ifs <;> omega

private theorem step_from_five {x : ℕ} (hx : x % 10 = 5) :
    (T x) % 10 ∈ q10Component ∨ (T x) % 10 ∈ q10Target := by
  simp only [T, q10Component, q10Target, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> omega

private theorem q10_stays_component (n x : ℕ)
    (h0 : x % 10 ∈ q10Component)
    (havoid : ∀ j ≤ n, (T^[j] x) % 10 ∉ q10Target) :
    ∀ j ≤ n, (T^[j] x) % 10 ∈ q10Component := by
  induction n with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    simpa [this] using h0
  | succ n ih =>
    have hprev := ih (fun j hj => havoid j (by omega))
    have hnext : (T^[n+1] x) % 10 ∈ q10Component := by
      have hs := core_step (hprev n (by omega))
      rcases hs with hC | hT
      · simpa only [Function.iterate_succ_apply'] using hC
      · exact (havoid (n+1) (by omega) (by
          simpa only [Function.iterate_succ_apply'] using hT)).elim
    intro j hj
    by_cases hle : j ≤ n
    · exact hprev j hle
    · have : j = n+1 := by omega
      simpa [this] using hnext

private theorem core_parity_step {x : ℕ} (hc : x % 10 ∈ q10Component) :
    2 * T x = x ∨ (x % 5 = 2 ∧ 2 * T x = 3*x+1) := by
  by_cases even : x % 2 = 0
  · exact Or.inl (two_mul_T_even even)
  · refine Or.inr ⟨?_, two_mul_T_odd (by omega)⟩
    simp [q10Component] at hc
    omega

/-- In four consecutive core steps at most one input is odd. The odd step
has affine offset at most 8 in the four-step numerator. -/
theorem q10_four_step_affine_bound {x : ℕ}
    (core : ∀ j ≤ 4, (T^[j] x) % 10 ∈ q10Component) :
    16 * T^[4] x ≤ 3*x+8 := by
  have h₀ := core_parity_step (core 0 (by decide))
  have h₁ := core_parity_step (core 1 (by decide))
  have h₂ := core_parity_step (core 2 (by decide))
  have h₃ := core_parity_step (core 3 (by decide))
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h₀ h₁ h₂ h₃ ⊢
  rcases h₀ with even₀ | ⟨odd₀, step₀⟩ <;>
    rcases h₁ with even₁ | ⟨odd₁, step₁⟩ <;>
    rcases h₂ with even₂ | ⟨odd₂, step₂⟩ <;>
    rcases h₃ with even₃ | ⟨odd₃, step₃⟩ <;> omega

private noncomputable def decay : ℝ := Real.log ((16:ℝ)/3)

private theorem decay_pos : 0 < decay := Real.log_pos (by norm_num)

private theorem core_two {x : ℕ} (hc : x%10 ∈ q10Component) : 2 ≤ x := by
  simp [q10Component] at hc
  omega

private theorem blocks_log (k x : ℕ) (hc : ∀ j ≤ 4*k, (T^[j] x)%10 ∈ q10Component) :
    (k:ℝ)*decay ≤ Real.log ((x:ℝ)-1) := by
  induction k generalizing x with
  | zero =>
    have hx := core_two (by simpa using hc 0 (by omega))
    have lower : (2:ℝ) ≤ x := by exact_mod_cast hx
    simpa using Real.log_nonneg (show (1:ℝ) ≤ (x:ℝ)-1 by linarith)
  | succ k ih =>
    let y := T^[4] x
    have tail : ∀ j ≤ 4*k, (T^[j] y)%10 ∈ q10Component := by
      intro j hj
      change T^[j] (T^[4] x) % 10 ∈ q10Component
      rw [← Function.iterate_add_apply]
      exact hc (j+4) (by omega)
    have hy := core_two (by simpa using tail 0 (by omega))
    have next := ih y tail
    have ha := q10_four_step_affine_bound (x := x) (fun j hj => hc j (by omega))
    have ar : (16:ℝ)*(y:ℝ) ≤ 3*(x:ℝ)+8 := by exact_mod_cast ha
    have py : 0 < (y:ℝ)-1 := by
      have : (2:ℝ) ≤ y := by exact_mod_cast hy
      linarith
    have smaller : (16/3:ℝ)*((y:ℝ)-1) ≤ (x:ℝ)-1 := by linarith
    have logs := Real.log_le_log (mul_pos (by norm_num) py) smaller
    rw [Real.log_mul (by norm_num) py.ne'] at logs
    dsimp [decay] at next ⊢
    push_cast
    linarith

private theorem first_visit {x : ℕ} (visits : ∃ t : ℕ, (T^[t] x) % 10 ∈ q10Target) :
    ∃ t : ℕ, (T^[t] x) % 10 ∈ q10Target ∧ ∀ j < t, (T^[j] x) % 10 ∉ q10Target :=
  ⟨Nat.find visits, Nat.find_spec visits, fun _ hj => Nat.find_min visits hj⟩

private theorem core_eventually_hits {x : ℕ} (hc : x % 10 ∈ q10Component) :
    ∃ t : ℕ, (T^[t] x) % 10 ∈ q10Target := by
  by_contra! miss
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.log ((x : ℝ)-1) / decay)
  have inside := q10_stays_component (4*k) x hc (fun j _ => miss j)
  exact (not_lt_of_ge ((le_div_iff₀ decay_pos).2 (blocks_log k x inside))) hk

private theorem core_clock (x : ℕ) (hc : x%10 ∈ q10Component) :
    ∃ t : ℕ, (T^[t] x)%10 ∈ q10Target ∧ (t:ℝ)*decay ≤
      4*Real.log ((x:ℝ)-1)+4*decay := by
  have hx := core_two hc
  obtain ⟨t,hit,miss⟩ := first_visit (core_eventually_hits hc)
  refine ⟨t,hit,?_⟩
  cases t with
  | zero =>
    have hxR : (2:ℝ) ≤ x := by exact_mod_cast hx
    have hl := Real.log_nonneg (show (1:ℝ) ≤ (x:ℝ)-1 by linarith)
    push_cast
    linarith [decay_pos]
  | succ n =>
    have inside := q10_stays_component n x hc (fun j hj => miss j (by omega))
    have blocks := blocks_log (n/4) x (fun j hj => inside j (by omega))
    have weight : ((n+1:ℕ):ℝ) ≤ 4*((n/4:ℕ):ℝ)+4 := by
      exact_mod_cast (show n+1 ≤ 4*(n/4)+4 by omega)
    have scale := mul_le_mul_of_nonneg_right weight decay_pos.le
    push_cast at scale ⊢
    nlinarith only [scale,blocks]

/-- All positive inputs hit the three target residues by
(4 / log₂(16/3)) log₂(x) + 6. The quotient below is independent of log base. -/
theorem q10_sharper_first_entry (x : ℕ) (hx : 0 < x) :
    ∃ t : ℕ, (T^[t] x)%10 ∈ q10Target ∧
      (∀ j < t, (T^[j] x)%10 ∉ q10Target) ∧
      (t:ℝ) ≤ 4*Real.log (x:ℝ) / Real.log ((16:ℝ)/3) + 6 := by
  have hits (u : ℕ) (hu : 0 < u) : ∃ t : ℕ, (T^[t] u)%10 ∈ q10Target ∧
      (t:ℝ)*decay ≤ 4*Real.log (u:ℝ) + 6*decay := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      have huR : 0 < (u:ℝ) := by exact_mod_cast hu
      have logu := Real.log_nonneg (show (1:ℝ) ≤ (u:ℝ) by exact_mod_cast hu)
      by_cases already : u%10 ∈ q10Target
      · exact ⟨0,by simpa using already, by push_cast; linarith [decay_pos]⟩
      by_cases even : u%2 = 0
      · let v := u/2
        have h2 : u = 2*v := by dsimp [v]; omega
        obtain ⟨t,hit,small⟩ := ih v (by omega) (by omega)
        have Tu : T u = v := by simp [T,even,v]
        refine ⟨t+1,by simpa only [Function.iterate_succ_apply,Tu] using hit,?_⟩
        have hvR : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
        have eqR : (u:ℝ) = 2*(v:ℝ) := by exact_mod_cast h2
        rw [eqR,Real.log_mul (by norm_num) hvR.ne']
        have dmax : decay ≤ 4*Real.log (2:ℝ) := by
          have hh := Real.log_le_log (by norm_num : (0:ℝ) < 16/3) (by norm_num : (16:ℝ)/3 ≤ 2^4)
          simpa only [decay,Real.log_pow,Nat.cast_ofNat] using hh
        push_cast
        linarith
      by_cases hc : u%10 ∈ q10Component
      · obtain ⟨t,hit,small⟩ := core_clock u hc
        have hu2 : (2:ℝ) ≤ u := by exact_mod_cast core_two hc
        have logs := Real.log_le_log (show (0:ℝ) < (u:ℝ)-1 by linarith) (show (u:ℝ)-1 ≤ u by linarith)
        exact ⟨t, hit, by linarith [decay_pos]⟩
      have five : u%10 = 5 := by
        simp [q10Component] at hc
        simp [q10Target] at already
        omega
      rcases step_from_five five with comp | hit
      · obtain ⟨t,hit,small⟩ := core_clock (T u) comp
        refine ⟨t+1,by simpa only [Function.iterate_succ_apply] using hit,?_⟩
        have eqR : (2:ℝ)*(T u:ℝ) = 3*(u:ℝ)+1 := by exact_mod_cast two_mul_T_odd (x := u) (by omega)
        have hy : (2:ℝ) ≤ T u := by exact_mod_cast core_two comp
        have logs := Real.log_le_log (show (0:ℝ) < (T u:ℝ)-1 by linarith)
          (show (T u:ℝ)-1 ≤ (3/2:ℝ)*(u:ℝ) by linarith)
        rw [Real.log_mul (by norm_num) huR.ne'] at logs
        have shift : 4*Real.log (3/2:ℝ) ≤ decay := by
          have hh := Real.log_le_log (by norm_num : (0:ℝ) < (3/2)^4) (by norm_num : (3/2:ℝ)^4 ≤ 16/3)
          simpa only [decay,Real.log_pow,Nat.cast_ofNat] using hh
        push_cast
        linarith
      · exact ⟨1,by simpa using hit,by push_cast; linarith [decay_pos]⟩
  obtain ⟨w,visit,small⟩ := hits x hx
  obtain ⟨t,hit,first⟩ := first_visit ⟨w,visit⟩
  have before : t ≤ w := by by_contra! h; exact first _ h visit
  have scaled := mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ w by exact_mod_cast before) decay_pos.le
  refine ⟨t,hit,first,?_⟩
  calc
    (t:ℝ) ≤ (4*Real.log (x:ℝ) + 6*decay)/decay :=
      (le_div_iff₀ decay_pos).2 (scaled.trans small)
    _ = 4*Real.log (x:ℝ) / decay + 6 := by field_simp [decay_pos.ne']

private theorem iterate_halvings (k y : ℕ) : T^[k] (2^k*y) = y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : 2^(k+1)*y = eta (2^k*y) := by unfold eta; ring
    rw [Function.iterate_succ_apply, he, T_eta, ih]

/-- The length of the inverse block preserving the class 7 modulo 30.
The three possibilities for a number in that class are 7, 1, and 4 modulo 9. -/
def q10InverseSteps (y : ℕ) : ℕ :=
  if y % 9 = 7 then 4 else if y % 9 = 1 then 8 else 12

/-- The starting value and its number of steps back to the seed 7. -/
def q10LowerFamily : ℕ → ℕ × ℕ
  | 0 => (7, 0)
  | n + 1 =>
    let (y, t) := q10LowerFamily n
    let d := q10InverseSteps y
    ((2^d * y - 1) / 3, t + d)

private theorem inverse_arithmetic {y : ℕ} (r : y % 30 = 7) :
    let d := q10InverseSteps y
    let x := (2^d * y - 1) / 3
    0 < d ∧ d ≤ 12 ∧ x % 30 = 7 ∧ 3*x + 1 = 2^d*y ∧ y < x := by
  dsimp [q10InverseSteps]
  split
  · norm_num; omega
  · split <;> norm_num <;> omega

/-- The odd starting point takes one odd step and then only halvings to y. -/
private theorem inverse_segment {d x y : ℕ} (positive : 0 < d) (r : x % 30 = 7)
    (affine : 3*x + 1 = 2^d*y) :
    T^[d] x = y ∧ ∀ j < d, (T^[j] x) % 10 ∉ q10Target := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  have first : T x = 2^b*y := by
    have parity := two_mul_T_odd (x := x) (by omega)
    have h : 2 * T x = 2 * (2^b*y) := by rw [parity, affine, pow_succ]; ring
    omega
  constructor
  · rw [Function.iterate_succ_apply, first, iterate_halvings]
  · intro j before
    cases j with
    | zero => simp only [Function.iterate_zero_apply, q10Target, Finset.mem_insert,
        Finset.mem_singleton]; omega
    | succ j =>
      have lt : j < b := by omega
      have split : 2^b*y = 2^j*(2^(b-j)*y) := by
        rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le lt.le]
      rw [Function.iterate_succ_apply, first, split, iterate_halvings]
      have even : (2^(b-j)*y) % 2 = 0 := by
        obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b-j ≠ 0)
        simp [hc, pow_succ, Nat.mul_mod]
      simp only [q10Target, Finset.mem_insert, Finset.mem_singleton]
      omega

private structure LowerFacts (n x t : ℕ) : Prop where
  residue : x % 30 = 7
  large : n + 7 ≤ x
  duration : t ≤ 12*n
  height : 3^n*(x+1) ≤ 2^(t+3)
  seed : T^[t] x = 7
  avoids : ∀ j < t, (T^[j] x) % 10 ∉ q10Target

private theorem lower_facts (n : ℕ) :
    LowerFacts n (q10LowerFamily n).1 (q10LowerFamily n).2 := by
  induction n with
  | zero =>
    exact ⟨rfl, by decide, by decide, by decide, rfl, fun _ j => (Nat.not_lt_zero _ j).elim⟩
  | succ n ih =>
    let y := (q10LowerFamily n).1
    let t := (q10LowerFamily n).2
    let d := q10InverseSteps y
    let x := (2^d * y - 1) / 3
    change LowerFacts n y t at ih
    change LowerFacts (n+1) x (t+d)
    obtain ⟨pos, duration, residue, affine, bigger⟩ := inverse_arithmetic ih.residue
    change 0 < d at pos
    change d ≤ 12 at duration
    change x % 30 = 7 at residue
    change 3*x+1 = 2^d*y at affine
    change y < x at bigger
    obtain ⟨endBlock, beforeBlock⟩ := inverse_segment pos residue affine
    have prevLarge := ih.large
    have prevTime := ih.duration
    refine ⟨residue, by omega, by omega, ?_, ?_, ?_⟩
    · have atLeastTwo : 2 ≤ 2^d :=
        (show 2^1 ≤ 2^d from Nat.pow_le_pow_right (by decide) pos)
      have oneBlock : 3*(x+1) ≤ 2^d*(y+1) := by simp only [Nat.mul_add, Nat.mul_one]; omega
      calc
        3^(n+1)*(x+1) = 3^n*(3*(x+1)) := by ring
        _ ≤ 3^n*(2^d*(y+1)) := Nat.mul_le_mul_left _ oneBlock
        _ = 2^d*(3^n*(y+1)) := by ring
        _ ≤ 2^d*2^(t+3) := Nat.mul_le_mul_left _ ih.height
        _ = 2^(t+d+3) := by rw [← pow_add]; congr 1; omega
    · rw [Function.iterate_add_apply, endBlock, ih.seed]
    · intro j hj
      by_cases before : j < d
      · exact beforeBlock j before
      · rw [← Nat.sub_add_cancel (by omega : d ≤ j), Function.iterate_add_apply, endBlock]
        exact ih.avoids (j-d) (by omega)

/-- Every inverse extension strictly increases the starting integer. -/
theorem q10LowerFamily_strictMono : StrictMono (fun n => (q10LowerFamily n).1) :=
  strictMono_nat_of_lt_succ fun n => (inverse_arithmetic (lower_facts n).residue).2.2.2.2

private theorem lower_coefficient {n x t : ℕ} (facts : LowerFacts n x t) :
    (12 / (12 - growthExponent)) * (sizeLog x - 3) ≤ (t : ℝ) := by
  have height : (3:ℝ)^n*((x:ℝ)+1) ≤ (2:ℝ)^(t+3) := by exact_mod_cast facts.height
  have logs := Real.log_le_log (by positivity : (0:ℝ) < 3^n*((x:ℝ)+1)) height
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at logs
  push_cast at logs
  have logTwo : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have baseBound : sizeLog x + (n:ℝ)*growthExponent ≤ t+3 := by
    calc
      sizeLog x + (n:ℝ)*growthExponent =
          (Real.log ((x:ℝ)+1) + (n:ℝ)*Real.log 3) / Real.log 2 := by
            unfold sizeLog growthExponent
            ring
      _ ≤ t+3 := (div_le_iff₀ logTwo).mpr (by linarith only [logs])
  have twoBound : growthExponent ≤ 2 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)≤2^2)
    rw [Real.log_pow] at h
    exact (div_le_iff₀ logTwo).mpr (by simpa using h)
  have span : (t:ℝ) ≤ 12*n := by exact_mod_cast facts.duration
  have scaled := mul_le_mul_of_nonneg_right span (show 0 ≤ growthExponent by
    linarith only [growthExponent_one_le])
  rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < 12-growthExponent by linarith)]
  nlinarith only [scaled, baseBound]

/-- Arbitrarily large explicitly generated inputs first hit the target at 11.
Their first-entry times have lower coefficient 12/(12-log₂ 3). -/
theorem q10_lower_first_entry (n : ℕ) :
    let (x,t) := q10LowerFamily n
    n+7 ≤ x ∧ x % 30 = 7 ∧ T^[t+1] x = 11 ∧
      (∀ j < t+1, (T^[j] x) % 10 ∉ q10Target) ∧
      1 + (12 / (12-growthExponent)) * (sizeLog x - 3) ≤ (t:ℝ)+1 := by
  have facts := lower_facts n
  rcases eq : q10LowerFamily n with ⟨x,t⟩
  rw [eq] at facts
  change LowerFacts n x t at facts
  refine ⟨facts.large, facts.residue, ?_, ?_, by linarith only [lower_coefficient facts]⟩
  · rw [Function.iterate_succ_apply', facts.seed]
    decide
  · intro j hj
    rcases Nat.lt_or_ge j t with before | after
    · exact facts.avoids j before
    · rw [show j=t by omega, facts.seed]
      decide

/-- Every finite ranked-gap certificate is obstructed by the inverse family at 7. -/
theorem q10_no_finite_rank (R : ℕ) :
    ¬ Nonempty (Certificate {x : ℕ | x % 10 ∈ q10Target} R) := by
  let start (n : ℕ) := (q10LowerFamily n).1
  let clock (n : ℕ) := (q10LowerFamily n).2
  apply no_finite_rank_of_nested_paths _ start clock _ _ _ _ R
  · intro n
    have h := (lower_facts n).large
    change 0 < (q10LowerFamily n).1
    omega
  · intro n j hj
    have facts := lower_facts n
    change (T^[j] (start n)) % 10 ∉ q10Target
    rcases Nat.lt_or_ge j (clock n) with before | after
    · exact facts.avoids j before
    · rw [show j = clock n by omega, show T^[clock n] (start n) = 7 from facts.seed]
      decide
  · intro n
    obtain ⟨pos, _, residue, affine, _⟩ := inverse_arithmetic (lower_facts n).residue
    exact ⟨q10InverseSteps (start n), (inverse_segment pos residue affine).1, rfl⟩
  · intro i A
    let n := i + (A+4)
    refine ⟨A+4, ?_⟩
    have height : 2^n * (start n+1) ≤ 2^(clock n+3) :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n)).trans
        (lower_facts n).height
    have power : 2^(budget (start n)+n) ≤ 2^(clock n+3) := by
      rw [pow_add, Nat.mul_comm]
      exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (Nat.succ_ne_zero (start n)))).trans height
    have bound := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp power
    change budget (start n) + A < clock n
    dsimp only [n] at bound ⊢
    omega

end Collatz.ContractingBlocks
