module

public import RankedGap.ModTen
public import ResiduePressure.WindowFrequency
public import ResiduePressure.WindowPotential

@[expose] public section

/-! Decimal visit frequencies for the shortcut map. The checks on five
residues and the even-run memory concern every finite integer orbit.
The decimal set and the run marks are the ones used in the public papers. -/

namespace Collatz.DecimalSwitching

open Branch ResiduePressure EvenWindow
open Filter
open scoped Topology

abbrev decimalVisits := visits (fun x => x%10 ∈ ContractingBlocks.q10Target)

private def hit (d : ℕ) : ℕ := if d ∈ ContractingBlocks.q10Target then 1 else 0
private def bit (d : ℕ) : ℕ := if d%2 = 0 then 0 else 1
private def letter (d : ℕ) : Branch := if d%2 = 0 then J else K

def potential : ℕ → ℕ | 0 => 4 | 2 => 3 | 3 => 1 | 4 => 2 | _ => 0

/-- The edge slack is supported on decimal endings zero, two and nine. -/
def digitLoss : ℕ → ℕ | 0 => 1 | 2 => 4 | 9 => 3 | _ => 0

def lossSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => digitLoss (x%10) + lossSum n (T x)

private def leftPotential (r : ℕ) (j : Fin 4) : ℕ :=
  match r with
  | 0 | 2 => 1
  | 4 => if j.val=0 ∨ j.val=2 then 1 else 0
  | _ => 0

private def rightPotential (r : ℕ) (j : Fin 4) : ℕ :=
  match r with
  | 0 => 3
  | 1 => (j.val+1)/2
  | 2 => 2
  | 3 => if j.val=3 then 2 else 1
  | _ => 1 + run.mark j J

private abbrev edgeClaims (d t : ℕ) (j : Fin 4) : Prop :=
  let r := d%5
  let b := letter d
  let k := advance j b
  4*bit d + digitLoss d + potential t = 1 + 6*hit d + potential r ∧
  bit d + leftPotential t k ≤ 2*hit d + run.mark j b + leftPotential r j ∧
  3*bit d + run.mark j b + rightPotential t k ≤ 1 + 4*hit d + rightPotential r j

private theorem parity_mod (x : ℕ) : x%10%2 = x%2 := Nat.mod_mod_of_dvd x (by decide)
private theorem residue_mod (x : ℕ) : x%10%5 = x%5 := Nat.mod_mod_of_dvd x (by decide)

private theorem edges (x : ℕ) (j : Fin 4) : edgeClaims (x%10) (T x%5) j := by
  have table : ∀ (d : Fin 10) (k : Fin 4), edgeClaims d.val (T d.val%5) k := by decide
  have eq : T x%5 = T (x%10)%5 := by
    unfold T
    rw [parity_mod]
    split <;> omega
  rw [eq]
  exact table ⟨x%10,by omega⟩ j

private theorem odds_succ (n x : ℕ) : oddCount (itinerary (n+1) x) =
    bit (x%10) + oddCount (itinerary n (T x)) := by
  by_cases e : x%2=0 <;> simp [itinerary,oddCount,bit,e,Nat.add_comm]

private theorem marks_succ (n x : ℕ) (j : Fin 4) : run.count j (itinerary (n+1) x) =
    run.mark j (letter (x%10)) + run.count (advance j (letter (x%10))) (itinerary n (T x)) := by
  by_cases e : x%2=0 <;> simp [itinerary,count,letter,e]

private theorem visits_succ (n x : ℕ) : decimalVisits (n+1) x =
    hit (x%10) + decimalVisits n (T x) := rfl

/-- Exact identity including the endpoint correction and every nonnegative slack. -/
theorem decimal_balance (n x : ℕ) :
    4*oddCount (itinerary n x) + lossSum n x + potential (T^[n] x%5) =
      n + 6*decimalVisits n x + potential (x%5) := by
  induction n generalizing x with
  | zero => simp [itinerary,oddCount,lossSum,decimalVisits,visits]
  | succ n ih =>
    have one := (edges x 0).1
    rw [residue_mod] at one
    rw [odds_succ,visits_succ,lossSum,Function.iterate_succ_apply]
    have tail := ih (T x)
    omega

private theorem word_budgets (n x : ℕ) (j : Fin 4) :
    oddCount (itinerary n x) ≤ 2*decimalVisits n x + run.count j (itinerary n x) + leftPotential (x%5) j ∧
    3*oddCount (itinerary n x) + run.count j (itinerary n x) ≤
      n + 4*decimalVisits n x + rightPotential (x%5) j := by
  induction n generalizing x j with
  | zero => simp [itinerary,oddCount,count,decimalVisits,visits]
  | succ n ih =>
    obtain ⟨_,one,two⟩ := edges x j
    rw [residue_mod] at one two
    obtain ⟨l,r⟩ := ih (T x) (advance j (letter (x%10)))
    rw [odds_succ,marks_succ,visits_succ]
    omega

/-- The two sides of the decimal visit / even-run trade-off. -/
theorem decimal_mark_budgets (n x : ℕ) :
    oddCount (itinerary n x) ≤ 2*decimalVisits n x + run.occurrences n x + 1 ∧
    3*oddCount (itinerary n x) + run.occurrences n x ≤ n + 4*decimalVisits n x + 3 := by
  have cap : ∀ r : Fin 5, leftPotential r.val 0 ≤ 1 ∧ rightPotential r.val 0 ≤ 3 := by decide
  obtain ⟨a,b⟩ : leftPotential (x%5) 0 ≤ 1 ∧ rightPotential (x%5) 0 ≤ 3 := cap ⟨_,by omega⟩
  obtain ⟨l,r⟩ := word_budgets n x 0
  unfold occurrences
  omega

/-- Combining the decimal and valuation proofs cancels the unknown run count. -/
theorem joint_budget {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) (n x : ℕ) :
    3*oddCount (itinerary n x) ≤ n + 2*decimalVisits n x + depthTargetVisits D n x +
      (leastDepthSum D-2)*visits20 n x + (leastDepthSum D-1) + 1 := by
  have d := (decimal_mark_budgets n x).1
  have v := run.pressure nonempty depths n x
  simp only [scale,one_mul] at v
  omega


/-- Fifth powers remove the fractional exponent in the height inequality. -/
def height (x : ℕ) : ℕ := 2^(2*potential (x%5)) * x^5

private theorem high_growth {x : ℕ} (large : 32 ≤ x) :
    2^5*(T x)^5 ≤ 2^(8*bit (x%10))*x^5 := by
  by_cases even : x%2=0
  · have eq := congrArg (fun y : ℕ => y^5) (two_mul_T_even even)
    simpa [bit,even,mul_pow] using eq.le
  · have raw := two_mul_T_odd (x := x) (by omega)
    have step : 32*(2*T x) ≤ 97*x := by omega
    have pow : 32^5 * (2*T x)^5 ≤ 32^5 * (2^8*x^5) := calc
      _ = (32*(2*T x))^5 := (mul_pow ..).symm
      _ ≤ (97*x)^5 := Nat.pow_le_pow_left step 5
      _ = 97^5*x^5 := mul_pow ..
      _ ≤ (32^5*2^8)*x^5 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
    have bound := Nat.le_of_mul_le_mul_left pow (by decide)
    simpa [bit,even,mul_pow] using bound

private theorem high_step {x : ℕ} (large : 32 ≤ x) :
    2^3*height (T x) ≤ 2^(12*hit (x%10))*height x := by
  have edge := (edges x 0).1
  rw [residue_mod] at edge
  have exponents : 3+2*potential (T x%5)+8*bit (x%10) ≤ 5+12*hit (x%10)+2*potential (x%5) := by omega
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 2^5)
  calc
    _ = 2^(3+2*potential (T x%5)) * (2^5*(T x)^5) := by simp only [height,pow_add]; ring
    _ ≤ 2^(3+2*potential (T x%5)) * (2^(8*bit (x%10))*x^5) := Nat.mul_le_mul_left _ (high_growth large)
    _ = 2^(3+2*potential (T x%5)+8*bit (x%10))*x^5 := by simp only [pow_add]; ring
    _ ≤ 2^(5+12*hit (x%10)+2*potential (x%5))*x^5 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) exponents)
    _ = _ := by simp only [height,pow_add]; ring

private theorem one_two (n : ℕ) :
    n ≤ 4*decimalVisits n 1 ∧ n ≤ 4*decimalVisits n 2+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [visits_succ,visits_succ]
    change n+1 ≤ 4*(1+decimalVisits n 2) ∧ n+1 ≤ 4*(0+decimalVisits n 1)+1
    omega

/-- Walk to one and record the largest prefix excess of steps over four visits. -/
private def toOneBudget : ℕ → ℕ → Option ℕ
  | 0, x => if x=1 then some 0 else none
  | fuel+1, x => if x=1 then some 0 else
      (toOneBudget fuel (T x)).map fun b => (b+1)-4*hit (x%10)

private theorem budget_sound (fuel x b : ℕ) (cert : toOneBudget fuel x = some b) (n : ℕ) :
    n ≤ 4*decimalVisits n x + b := by
  induction fuel generalizing x b n with
  | zero =>
    by_cases h : x=1
    · subst x
      have : b=0 := by simpa [toOneBudget] using cert.symm
      simpa [this] using (one_two n).1
    · simp [toOneBudget,h] at cert
  | succ f ih =>
    by_cases h : x=1
    · subst x
      have : b=0 := by simpa [toOneBudget] using cert.symm
      simpa [this] using (one_two n).1
    · cases tail : toOneBudget f (T x) with
      | none => simp [toOneBudget,h,tail] at cert
      | some c =>
        have eq : (c+1)-4*hit (x%10) = b := by simpa [toOneBudget,h,tail] using cert
        cases n with
        | zero => omega
        | succ n =>
          have := ih (T x) c tail n
          rw [visits_succ]
          omega

private theorem small_bound {x : ℕ} (hx : 0 < x) (small : x < 32) (n : ℕ) :
    2^(3*n) ≤ 2^(12*decimalVisits n x) * height x := by
  have table : ∀ z : Fin 32, 0 < z.val →
      (toOneBudget 70 z.val).any (fun d => decide (2^(3*d) ≤ height z.val)) = true := by decide
  have test := table ⟨x,small⟩ hx
  change (toOneBudget 70 x).any _ = true at test
  cases cert : toOneBudget 70 x with
  | none => simp [cert] at test
  | some b =>
    have limit : 2^(3*b) ≤ height x := by simpa [cert] using test
    have span := budget_sound 70 x b cert n
    calc
      _ ≤ 2^(12*decimalVisits n x+3*b) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := pow_add ..
      _ ≤ _ := Nat.mul_le_mul_left _ limit

/-- A universal recurrence bound with a logarithmic initial cost, including
every prefix that passes through small inputs or the ordinary cycle. -/
theorem quarter_finite (n x : ℕ) (hx : 0 < x) :
    2^(3*n) ≤ 2^(12*decimalVisits n x + 2*potential (x%5)) * x^5 := by
  suffices h : 2^(3*n) ≤ 2^(12*decimalVisits n x) * height x by
    simpa only [height,pow_add,mul_assoc] using h
  induction n generalizing x with
  | zero =>
    change 0 < 1 * (2^(2*potential (x%5))*x^5)
    positivity
  | succ n ih =>
    by_cases low : x < 32
    · exact small_bound hx low _
    · have tail := ih (T x) (T_pos hx)
      calc
        _ = 2^3 * 2^(3*n) := by rw [Nat.mul_succ,pow_add,Nat.mul_comm]
        _ ≤ 2^3 * (2^(12*decimalVisits n (T x)) * height (T x)) := Nat.mul_le_mul_left _ tail
        _ = 2^(12*decimalVisits n (T x)) * (2^3 * height (T x)) := by ring
        _ ≤ 2^(12*decimalVisits n (T x)) * (2^(12*hit (x%10)) * height x) :=
          Nat.mul_le_mul_left _ (high_step (by omega))
        _ = _ := by rw [visits_succ,Nat.mul_add,pow_add]; ring


/-- Logarithmic initial cost in the all-input quarter bound. -/
theorem quarter_log_bound (n x : ℕ) (hx : 0 < x) :
    3*(n:ℝ) ≤ 12*(decimalVisits n x : ℝ) + 2*potential (x%5) + 5*Real.log x / Real.log 2 := by
  have eqR : (2:ℝ)^(3*n) ≤ 2^(12*decimalVisits n x + 2*potential (x%5))*(x:ℝ)^5 := by
    exact_mod_cast quarter_finite n x hx
  have pos : (0 : ℝ) < x := by exact_mod_cast hx
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have logs := Real.log_le_log (by positivity) eqR
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at logs
  push_cast at logs
  have bound : (3*(n:ℝ)-(12*(decimalVisits n x : ℝ)+2*potential (x%5)))*Real.log 2 ≤
      5*Real.log x := by nlinarith only [logs]
  linarith [(le_div_iff₀ hp).mpr bound]

private theorem count_liminf (z : ℕ → ℝ) (M : ℕ) (upper : ∀ n, z n ≤ M*n) {c : ℝ}
    (floor : ∀ b < c, ∀ᶠ n : ℕ in atTop, b ≤ z n/n) :
    c ≤ liminf (fun n : ℕ => z n/n) atTop := by
  have cap (n : ℕ) : z n/n ≤ M := by
    cases n with
    | zero => simp
    | succ n => exact (div_le_iff₀ (by positivity)).2 (upper (n+1))
  exact (le_liminf_iff' (isCoboundedUnder_ge_of_le atTop cap)
    ⟨_, floor _ (sub_one_lt _)⟩).2 floor

private theorem decimal_le (n x : ℕ) : (decimalVisits n x : ℝ) ≤ n := by
  exact_mod_cast visits_le (fun y => y%10 ∈ ContractingBlocks.q10Target) n x

/-- Every positive orbit spends lower frequency at least a quarter in the
three decimal endings, regardless of its eventual behavior. -/
theorem quarter_liminf (x : ℕ) (hx : 0 < x) :
    (1/4 : ℝ) ≤ liminf (fun n : ℕ => (decimalVisits n x : ℝ)/n) atTop := by
  apply count_liminf _ 1 (fun n => by simpa using decimal_le n x)
  intro b hb
  let C := (2*(potential (x%5) : ℝ)+5*Real.log x/Real.log 2)/12
  have small := (tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const (sub_pos.mpr hb)
  filter_upwards [small,Ici_mem_atTop (1:ℕ)] with n trim hn
  change 1 ≤ n at hn
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  have h : (1/4:ℝ)*n ≤ (decimalVisits n x : ℝ)+C := by
    dsimp [C]
    linarith [quarter_log_bound n x hx]
  have norm := div_le_div_of_nonneg_right h pos.le
  simp only [add_div,mul_div_assoc,div_self pos.ne',mul_one] at norm
  linarith

private theorem floor_of_budget {x : ℕ} (hx : 0 < x)
    (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (z : ℕ → ℝ) (m b C : ℝ) (hm : 0 < m)
    (budget : ∀ n, m*(oddCount (itinerary n x) : ℝ) ≤ b*n + z n + C)
    (v : ℝ) (hv : v < m*ParityFrequency.critical-b) :
    ∀ᶠ n : ℕ in atTop, v ≤ z n/n := by
  have room : (v+b)/m < ParityFrequency.critical := (div_lt_iff₀ hm).2 (by linarith)
  obtain ⟨p,lower,below⟩ := exists_between room
  have margin : 0 < m*p-b-v := by have := (div_lt_iff₀ hm).1 lower; linarith
  have small := (tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const margin
  filter_upwards [ParityFrequency.escaping_odd_floor hx escape below,small,
    Ici_mem_atTop (1:ℕ)] with n odd trim hn
  change 1 ≤ n at hn
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  have norm := div_le_div_of_nonneg_right (budget n) pos.le
  simp only [add_div,mul_div_assoc,div_self pos.ne',mul_one] at norm
  unfold ParityFrequency.oddFraction at odd
  linarith [mul_le_mul_of_nonneg_left odd hm.le]

/-- The decimal frequency lower bound supplied by the five residue states. -/
noncomputable def escapeFloor := (4*ParityFrequency.critical-1)/6

/-- No sparsity assumption on any other residue class. -/
theorem escaping_decimal_liminf {x : ℕ} (hx : 0 < x)
    (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop) :
    escapeFloor ≤ liminf (fun n : ℕ => (decimalVisits n x : ℝ)/n) atTop := by
  apply count_liminf _ 1 (fun n => by simpa using decimal_le n x)
  intro v hv
  apply floor_of_budget hx escape _ (2/3) (1/6) (2/3) (by norm_num) _ v
  · dsimp [escapeFloor] at hv
    linarith
  · intro n
    obtain ⟨l,r⟩ := decimal_mark_budgets n x
    have h : 4*(oddCount (itinerary n x) : ℝ) ≤ n + 6*(decimalVisits n x : ℝ) + 4 := by
      exact_mod_cast (show 4*oddCount (itinerary n x) ≤ n + 6*decimalVisits n x + 4 by omega)
    linarith

/-- Attaining the decimal floor forces the three positive slacks to have zero density. -/
theorem loss_at_decimal_floor {x : ℕ} (hx : 0 < x)
    (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (decimal : Tendsto (fun n : ℕ => (decimalVisits n x : ℝ)/n) atTop (𝓝 escapeFloor)) :
    Tendsto (fun n : ℕ => (lossSum n x : ℝ)/n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε pos
  let δ := ε/12
  have hd : 0 < δ := by dsimp [δ]; positivity
  have digits := decimal.eventually_lt_const (show escapeFloor < escapeFloor+δ by linarith)
  have odd := ParityFrequency.escaping_odd_floor hx escape (sub_lt_self ParityFrequency.critical hd)
  have small := (tendsto_const_div_atTop_nhds_zero_nat (potential (x%5) : ℝ)).eventually_lt_const hd
  filter_upwards [digits, odd, small, Ici_mem_atTop (1 : ℕ)] with n a o c hn
  have np : 0 < (n : ℝ) := by change 1 ≤ n at hn; exact_mod_cast hn
  have balance := decimal_balance n x
  have h : 4*(oddCount (itinerary n x) : ℝ)+(lossSum n x : ℝ) ≤
      n+6*(decimalVisits n x : ℝ)+potential (x%5) := by exact_mod_cast (by omega :
        4*oddCount (itinerary n x)+lossSum n x ≤ n+6*decimalVisits n x+potential (x%5))
  have norm := div_le_div_of_nonneg_right h np.le
  simp only [add_div,mul_div_assoc,div_self np.ne'] at norm
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  dsimp only [escapeFloor,ParityFrequency.oddFraction,δ] at a o c
  linarith


/-- A joint frequency bound without any assumption on the exit or mark frequencies. -/
theorem escaping_joint_liminf {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) {x : ℕ} (hx : 0 < x)
    (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop) :
    3*ParityFrequency.critical-1 ≤ liminf (fun n : ℕ =>
      ((2*decimalVisits n x + depthTargetVisits D n x + (leastDepthSum D-2)*visits20 n x : ℕ) : ℝ)/n) atTop := by
  classical
  let w := leastDepthSum D-2
  let z (n : ℕ) := 2*decimalVisits n x + depthTargetVisits D n x + w*visits20 n x
  change _ ≤ liminf (fun n : ℕ => (z n : ℝ)/n) atTop
  apply count_liminf _ (3+w)
  · intro n
    have ha := visits_le (fun y => y%10 ∈ ContractingBlocks.q10Target) n x
    have hb := visits_le (· ∈ depthTarget D) n x
    have he := Nat.mul_le_mul_left w (visits_le (fun y => y%27=20) n x)
    change decimalVisits n x ≤ n at ha
    change depthTargetVisits D n x ≤ n at hb
    change w*visits20 n x ≤ w*n at he
    exact_mod_cast (show z n ≤ (3+w)*n by dsimp [z]; rw [Nat.add_mul]; omega)
  · intro v hv
    apply floor_of_budget hx escape _ 3 1 ((leastDepthSum D-1 : ℕ)+1) (by norm_num) _ v hv
    intro n
    have h := joint_budget nonempty depths n x
    simp only [one_mul]
    exact_mod_cast (show 3*oddCount (itinerary n x) ≤ n + z n + ((leastDepthSum D-1)+1) by
      dsimp [z,w]; omega)


private theorem normalized_marks (n x : ℕ) (pos : (0:ℝ)<n) :
    ParityFrequency.oddFraction n x ≤
      2*((decimalVisits n x : ℝ)/n) + evenReward n x/n + 1/n ∧
    3*ParityFrequency.oddFraction n x + evenReward n x/n ≤
      1 + 4*((decimalVisits n x : ℝ)/n) + 3/n := by
  obtain ⟨l,r⟩ := decimal_mark_budgets n x
  have a : (oddCount (itinerary n x) : ℝ) ≤ 2*(decimalVisits n x : ℝ)+evenReward n x+1 := by
    unfold evenReward
    exact_mod_cast l
  have b : 3*(oddCount (itinerary n x) : ℝ)+evenReward n x ≤ n+4*(decimalVisits n x : ℝ)+3 := by
    unfold evenReward
    exact_mod_cast r
  simpa only [ParityFrequency.oddFraction,add_div,mul_div_assoc,div_self pos.ne'] using
    And.intro (div_le_div_of_nonneg_right a pos.le) (div_le_div_of_nonneg_right b pos.le)

/-- At the smallest decimal rate permitted by the residue budget the even-run
marks have a limit. No hypothesis about their frequency is needed. -/
theorem marks_at_decimal_floor {x : ℕ} (hx : 0 < x)
    (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (decimal : Tendsto (fun n : ℕ => (decimalVisits n x : ℝ)/n) atTop (𝓝 escapeFloor)) :
    Tendsto (fun n : ℕ => evenReward n x/n) atTop (𝓝 ((1-ParityFrequency.critical)/3)) := by
  rw [Metric.tendsto_nhds]
  intro ε positive
  let δ := ε/10
  have hd : 0 < δ := by dsimp [δ]; positivity
  have digits := decimal.eventually_lt_const (show escapeFloor < escapeFloor+δ by linarith)
  have odd := ParityFrequency.escaping_odd_floor hx escape (sub_lt_self ParityFrequency.critical hd)
  have vanish := (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ)).eventually_lt_const hd
  filter_upwards [digits,odd,vanish,Ici_mem_atTop (1:ℕ)] with n a o c hn
  change 1 ≤ n at hn
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  have one : (1:ℝ)/n ≤ 3/n := div_le_div_of_nonneg_right (by norm_num) pos.le
  obtain ⟨l,r⟩ := normalized_marks n x pos
  rw [Real.dist_eq,abs_lt]
  dsimp only [escapeFloor,δ] at a o c
  constructor <;> linarith

private theorem reward_le_steps (n x : ℕ) : evenReward n x ≤ n := by
  have bitBound : ∀ j : Fin 4, ∀ b, run.mark j b ≤ 1 := by
    intro j b
    cases b <;> revert j <;> decide
  have countBound (w : List Branch) (j : Fin 4) : run.count j w ≤ w.length := by
    induction w generalizing j with
    | nil => simp [count]
    | cons b w ih =>
      simpa only [count,List.length_cons,Nat.add_comm 1] using
        Nat.add_le_add (bitBound j b) (ih (advance j b))
  unfold evenReward occurrences
  exact_mod_cast (itinerary_length n x) ▸ countBound (itinerary n x) 0

/-- When the exit class is sparse, attaining the decimal lower rate raises the
valuation visit floor to (5 log(2)/log(3) − 2)/3 for any nonempty depth union. -/
theorem valuation_at_decimal_floor {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    {x : ℕ} (hx : 0 < x) (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (visits20 n x : ℝ)/n) atTop (𝓝 0))
    (decimal : Tendsto (fun n : ℕ => (decimalVisits n x : ℝ)/n) atTop (𝓝 escapeFloor)) :
    (5*ParityFrequency.critical-2)/3 ≤ liminf (fun n : ℕ => (depthTargetVisits D n x : ℝ)/n) atTop := by
  classical
  have bounded : atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ =>
      ((depthTargetVisits D n x : ℝ)-evenReward n x)/n) := by
    refine ⟨-1, show ∀ᶠ n : ℕ in atTop, (-1:ℝ) ≤
      ((depthTargetVisits D n x : ℝ)-evenReward n x)/n from Eventually.of_forall fun n => ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      apply (le_div_iff₀ (by positivity)).2
      linarith [reward_le_steps (n+1) x,Nat.cast_nonneg (α := ℝ) (depthTargetVisits D (n+1) x)]
  apply count_liminf _ 1 (fun n => by simpa using
    (show (depthTargetVisits D n x : ℝ) ≤ n by exact_mod_cast visits_le (· ∈ depthTarget D) n x))
  intro b hb
  let δ := ((5*ParityFrequency.critical-2)/3-b)/3
  have hd : 0 < δ := by dsimp [δ]; linarith
  have deep := eventually_lt_of_lt_liminf (lt_of_lt_of_le
    (sub_lt_self (2*ParityFrequency.critical-1) hd) (even_window_sparse_liminf nonempty hx escape sparse)) bounded
  have mark := (marks_at_decimal_floor hx escape decimal).eventually_const_lt
    (sub_lt_self ((1-ParityFrequency.critical)/3) hd)
  filter_upwards [deep,mark] with n d m
  rw [sub_div] at d
  dsimp only [δ] at d m
  linarith


/-- False is three even inputs then one odd; true is two odd inputs. Both
return to residue one modulo five and end with empty even-run memory. -/
def switchWord : List Bool → List Branch
  | [] => []
  | false :: bs => J :: J :: J :: K :: switchWord bs
  | true :: bs => K :: K :: switchWord bs

private def nextFive (r : ℕ) : Branch → ℕ
  | J => 3*r%5
  | K => 3*(3*r+1)%5

private def edgeHit (r : ℕ) : Branch → ℕ
  | J => 0
  | K => if r=1 ∨ r=3 ∨ r=4 then 1 else 0

private def symbolicVisits (r : ℕ) : List Branch → ℕ
  | [] => 0
  | b::w => edgeHit r b + symbolicVisits (nextFive r b) w

private theorem trace_visits (w : List Branch) (x : ℕ) (path : Follows w x) :
    decimalVisits w.length x = symbolicVisits (x%5) w := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    have table : ∀ d : Fin 10, hit d.val = edgeHit (d.val%5) (letter d.val) ∧
        T d.val%5 = nextFive (d.val%5) (letter d.val) := by decide
    have eq : T x%5 = T (x%10)%5 := by unfold T; rw [parity_mod]; split <;> omega
    obtain ⟨h,t⟩ := table ⟨x%10,by omega⟩
    change hit (x%10) = edgeHit (x%10%5) (letter (x%10)) at h
    change T (x%10)%5 = nextFive (x%10%5) (letter (x%10)) at t
    rw [residue_mod] at h t
    have active : letter (x%10) = b := by
      cases b with
      | J => simp [letter,path.1]
      | K => have par := path.1; simp [letter,show x%2 ≠ 0 by omega]
    rw [active] at h t
    have tail : Follows w (T x) := by cases b <;> exact path.2
    rw [List.length_cons,visits_succ,symbolicVisits,h,ih _ tail,eq,t]

private theorem switch_stats (bs : List Bool) :
    (switchWord bs).length = 4*bs.count false + 2*bs.count true ∧
    oddCount (switchWord bs) = bs.count false + 2*bs.count true ∧
    symbolicVisits 1 (switchWord bs) = bs.count true ∧
    run.count 0 (switchWord bs) = bs.count false := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    obtain ⟨len,odds,hits,marks⟩ := ih
    cases b with
    | false =>
      simp only [switchWord,List.length_cons,oddCount,List.count_cons_self,
        List.count_cons_of_ne (by decide : false ≠ true)]
      change _ ∧ _ ∧ 0+(0+(0+(0+symbolicVisits 1 (switchWord bs)))) = _ ∧
        0+(1+(0+(0+run.count 0 (switchWord bs)))) = _
      omega
    | true =>
      simp only [switchWord,List.length_cons,oddCount,List.count_cons_self,
        List.count_cons_of_ne (by decide : true ≠ false)]
      change _ ∧ _ ∧ 1+(0+symbolicVisits 1 (switchWord bs)) = _ ∧
        0+(0+run.count 0 (switchWord bs)) = _
      omega

/-- Every finite switch order occurs in arbitrarily large positive integers;
all three counts attain the two linear constraints, without an endpoint error. -/
theorem switch_witness (bs : List Bool) (N : ℕ) :
    ∃ x > N, let n := 4*bs.count false+2*bs.count true
      itinerary n x = switchWord bs ∧ oddCount (itinerary n x) = bs.count false+2*bs.count true ∧
        decimalVisits n x = bs.count true ∧ run.occurrences n x = bs.count false := by
  obtain ⟨x,hx,res,path⟩ := ParityShift.realize_above 5 1 (by decide) (switchWord bs) N
  obtain ⟨len,odds,hits,marks⟩ := switch_stats bs
  have word := ParityShift.word_of_follows _ _ path
  have visits := trace_visits _ _ path
  rw [show x%5=1 from res,hits,len] at visits
  rw [len] at word
  exact ⟨x,hx,word,word ▸ odds,visits,by rwa [occurrences,word]⟩

/-- Even at their separate exact slopes, no shared translation bounds the two
affine maps from above. Each originates and ends at the same residue state. -/
theorem no_common_translation : ¬ ∃ c : ℝ,
    (∃ x : ℝ, (3*x+8)/16+c ≤ (3/16)*(x+c)) ∧
    (∃ y : ℝ, (9*y+5)/4+c ≤ (9/4)*(y+c)) := by
  rintro ⟨c,⟨x,hx⟩,⟨y,hy⟩⟩
  linarith


section WindowFrequency

open ParityShift

/-- Score for one observed window relative to a proposed odd-step allowance
p per step and k per target visit. -/
noncomputable def windowCost {q h : ℕ} (S : WindowState q h → Prop) [DecidablePred S]
    (p k : ℝ) (s : WindowState q h) : ℝ :=
  (if s.2 0=K then 1 else 0) - p - k*(if S s then 1 else 0)

private theorem window_score {q h : ℕ} (S : WindowState q h → Prop) [DecidablePred S]
    (p k : ℝ) (n x : ℕ) :
    orbitScore (windowCost S p k) n x = (oddCount (itinerary n x) : ℝ) - p*n -
      k*(visits (fun y => S (observe q h y)) n x : ℝ) := by
  induction n generalizing x with
  | zero => simp [orbitScore,itinerary,oddCount,visits]
  | succ n ih =>
    have head : (observe q h x).2 0 = letter (x%10) := by
      by_cases e : x%2=0 <;> simp [observe,parityWindow,itinerary,letter,e]
    have digit : (if letter (x%10)=K then (1:ℝ) else 0) = bit (x%10) := by
      by_cases e : x%2=0 <;> simp [bit,letter,e]
    simp only [orbitScore,ih,windowCost,head,digit,odds_succ,visits,Nat.cast_succ,Nat.cast_add]
    by_cases mark : S (observe q h x) <;> simp [mark] <;> ring

/-- Any finite window certificate on any odd modulus gives a lower visit
frequency on each escaping orbit. If its free odd-step allowance p is below
the escape threshold, the resulting lower bound is strictly positive. -/
theorem frequency_of_window_potential {q h : ℕ} (odd : q.Coprime 2)
    (S : WindowState q h → Prop) [DecidablePred S] (p k C : ℝ) (hk : 0 < k)
    (P : WindowState q h → ℝ) (range : ∀ s, 0 ≤ P s ∧ P s ≤ C)
    (edge : ∀ s b, windowCost S p k s + P (windowStep s b) ≤ P s)
    {x : ℕ} (hx : 0 < x) (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop) :
    (ParityFrequency.critical-p)/k ≤ liminf (fun n : ℕ =>
      (visits (fun y => S (observe q h y)) n x : ℝ)/n) atTop := by
  let a (n : ℕ) := visits (fun y => S (observe q h y)) n x
  have bound : ∀ y > 0, ∀ n, orbitScore (windowCost S p k) n y ≤ C := by
    apply (orbit_bound_iff_words odd _ _ 0).2
    intro s w
    have segment := score_add_potential_le windowStep (fun z _ => windowCost S p k z) P edge s w
    exact (le_add_of_nonneg_right (range _).1).trans (segment.trans (range _).2)
  change _ ≤ liminf (fun n : ℕ => (a n : ℝ)/n) atTop
  apply count_liminf _ 1 (fun n => by simpa using
    (show (a n : ℝ) ≤ n by exact_mod_cast visits_le (fun y => S (observe q h y)) n x))
  intro v hv
  apply floor_of_budget hx escape _ (1/k) (p/k) (C/k) (one_div_pos.mpr hk) _ v
  · convert hv using 1
    ring
  · intro n
    have walk := bound x hx n
    rw [window_score] at walk
    change (oddCount (itinerary n x) : ℝ) - p*n - k*a n ≤ C at walk
    calc
      (1/k)*(oddCount (itinerary n x) : ℝ) = (oddCount (itinerary n x) : ℝ)/k := by ring
      _ ≤ (p*n+k*a n+C)/k := (div_le_div_iff_of_pos_right hk).2 (by linarith)
      _ = _ := by field_simp

end WindowFrequency

end Collatz.DecimalSwitching
