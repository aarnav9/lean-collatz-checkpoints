module

public import MergerProofs.InverseTree
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

/-! # Depths at which one more odd step costs no additional halving -/

namespace Collatz.CheckpointInverseTree

open Filter

/-- Trimming a minimum path to its last `u` odd inputs can only save halvings. -/
theorem inverseHalvings_mono : Monotone inverseHalvings := by
  intro u v huv
  obtain ⟨w, y, positive, follows, last, odds, cost⟩ := minimum_seed v
  have trimmed := inverseHalvings_le_of_path positive follows last (odds ▸ huv)
  omega

/-- Count the transitions from depths `k` to `k+1 ≤ v` where the minimum stays flat. -/
noncomputable def flatDepthCount (v : ℕ) : ℕ :=
  ((Finset.range v).filter fun k => inverseHalvings (k + 1) = inverseHalvings k).card

/-- Every increase costs exactly one halving. Counting increases and flats accounts for all depths. -/
theorem flatDepthCount_add_halvings (v : ℕ) : flatDepthCount v + inverseHalvings v = v := by
  induction v with
  | zero =>
    have := inverseHalvings_le_self 0
    simpa [flatDepthCount] using Nat.eq_zero_of_le_zero this
  | succ v ih =>
    have lower : inverseHalvings v ≤ inverseHalvings (v + 1) := inverseHalvings_mono (Nat.le_succ v)
    have upper := inverseHalvings_succ_le v
    by_cases flat : inverseHalvings (v + 1) = inverseHalvings v
    · have next : flatDepthCount (v + 1) = flatDepthCount v + 1 := by
        classical
        simp [flatDepthCount, Finset.range_add_one, Finset.filter_insert, flat]
      omega
    · have next : flatDepthCount (v + 1) = flatDepthCount v := by
        classical
        simp [flatDepthCount, Finset.range_add_one, Finset.filter_insert, flat]
      omega

/-- The optimal coefficient is determined by the lower density of flat depths. -/
theorem optimal_coefficient_eq_flat_density :
    sInf {c : ℝ | UniformCoefficient c} =
      depthScale * (1 - liminf (fun v : ℕ => (flatDepthCount v : ℝ) / v) atTop) := by
  let f (v : ℕ) := (flatDepthCount v : ℝ) / v
  have lower : atTop.IsBoundedUnder (· ≥ ·) f :=
    isBoundedUnder_of_eventually_ge (a := 0) (.of_forall fun v => by dsimp [f]; positivity)
  have upper : atTop.IsBoundedUnder (· ≤ ·) f := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [eventually_ge_atTop 1] with v hv
    have count := flatDepthCount_add_halvings v
    apply (div_le_iff₀ (by exact_mod_cast hv : 0 < (v : ℝ))).2
    simpa using (show (flatDepthCount v : ℝ) ≤ v by exact_mod_cast (by omega : flatDepthCount v ≤ v))
  have complement : (fun v : ℕ => (inverseHalvings v : ℝ) / v) =ᶠ[atTop] fun v => 1 - f v := by
    filter_upwards [eventually_ge_atTop 1] with v hv
    have count : (flatDepthCount v : ℝ) + inverseHalvings v = v := by
      exact_mod_cast flatDepthCount_add_halvings v
    dsimp [f]
    field_simp [show (v : ℝ) ≠ 0 by exact_mod_cast (by omega : v ≠ 0)]
    linarith
  rw [optimal_coefficient_eq_limsup, limsup_congr complement,
    limsup_const_sub atTop f 1 upper.isCoboundedUnder_ge lower]

/-- A coefficient strictly below two is equivalent to exceeding the density threshold. -/
theorem coefficient_lt_two_iff_flat_density :
    sInf {c : ℝ | UniformCoefficient c} < 2 ↔
      1 - 2 / depthScale < liminf (fun v : ℕ => (flatDepthCount v : ℝ) / v) atTop := by
  rw [optimal_coefficient_eq_flat_density, mul_comm depthScale, ← lt_div_iff₀ depthScale_pos]
  constructor <;> intro h <;> linarith

/-- Strict inequality supplies one positive margin and one intercept for every pair of depths. -/
theorem uniform_margin_of_coefficient_lt_two (below : sInf {c : ℝ | UniformCoefficient c} < 2) :
    ∃ ε : ℝ, 0 < ε ∧ UniformCoefficient (2 - ε) := by
  have nonempty : {c : ℝ | UniformCoefficient c}.Nonempty := by
    refine ⟨depthScale, (uniform_coefficient_iff _).2 ⟨0, ?_⟩⟩
    intro v _
    have cost : (inverseHalvings v : ℝ) ≤ v := by exact_mod_cast inverseHalvings_le_self v
    simpa [mul_comm] using mul_le_mul_of_nonneg_left cost depthScale_pos.le
  obtain ⟨c, admissible, gap⟩ := exists_lt_of_csInf_lt nonempty below
  exact ⟨2 - c, sub_pos.mpr gap, by simpa using (show UniformCoefficient c from admissible)⟩

/-- A uniform halving budget on multiples of a single depth supplies every intermediate depth. -/
theorem uniform_coefficient_of_depth_multiples {p h D : ℕ} (hp : 0 < p)
    (budget : ∀ k : ℕ, 1 ≤ k → inverseHalvings (p * k) ≤ h * k + D) :
    UniformCoefficient ((h : ℝ) / p * depthScale) := by
  apply (uniform_coefficient_iff _).2
  refine ⟨((h : ℝ) + D) * depthScale, ?_⟩
  intro v _
  have bound := (inverseHalvings_mono (Nat.lt_mul_div_succ v hp).le).trans
    (budget (v / p + 1) (Nat.succ_pos _))
  have realBound : (inverseHalvings v : ℝ) ≤ h * (((v / p : ℕ) : ℝ) + 1) + D := by
    exact_mod_cast bound
  have quotient : ((v / p : ℕ) : ℝ) ≤ (v : ℝ) / p := Nat.cast_div_le
  calc
    _ ≤ ((h : ℝ) * (v / (p : ℝ) + 1) + D) * depthScale := by
      apply mul_le_mul_of_nonneg_right _ depthScale_pos.le
      exact realBound.trans (by gcongr)
    _ = _ := by ring

/-- A budget of 248 halvings per 336 odd steps, with any fixed allowance, is below two. -/
theorem sub_two_of_block_budget {D : ℕ}
    (budget : ∀ k : ℕ, 1 ≤ k → inverseHalvings (336 * k) ≤ 248 * k + D) :
    UniformCoefficient (31 / 42 * depthScale) ∧ (31 : ℝ) / 42 * depthScale < 2 := by
  constructor
  · convert uniform_coefficient_of_depth_multiples (by decide : 0 < 336) budget using 1
    norm_num
  · have powers : (2 : ℝ)^84 < 3^53 := by exact_mod_cast (by decide : (2 : ℕ)^84 < 3^53)
    have logs := Real.log_lt_log (by positivity : 0 < (2 : ℝ)^84) powers
    rw [Real.log_pow, Real.log_pow] at logs
    norm_num1 at logs
    change 31 / 42 * (Real.log 3 / Real.log (3 / 2)) < 2
    rw [← mul_div_assoc, div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)),
      Real.log_div (by norm_num) (by norm_num)]
    linarith only [logs]

end Collatz.CheckpointInverseTree
