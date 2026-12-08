module

public import MergerProofs.InverseTree
public import MergerProofs.PrimeAtClock

@[expose] public section

namespace Collatz.CheckpointInverseTree

/-- The time allowance is uniform in both depths. After the clock is chosen
there must still be arbitrarily large eligible primes. -/
def PrimeUniformCoefficient (d u : ℕ) (c : ℝ) : Prop :=
  ∃ B : ℝ, ∀ r v : ℕ, 2 ≤ r → 1 ≤ v → ∃ j : ℕ,
    (j : ℝ) ≤ r+c*v+B ∧ ∀ N : ℕ, ∃ p > N, p.Prime ∧ p ≡ u [MOD d] ∧ MergerAt r v j (3^v*p)

/-- Restricting the larger start to a power of three times a prime gives
exactly the same set of uniform coefficients, including endpoint attainment. -/
theorem prime_uniform_coefficient_iff {d u : ℕ} (hd : 0 < d) (away : d.Coprime 6)
    (unit : u.Coprime d) (c : ℝ) : PrimeUniformCoefficient d u c ↔ UniformCoefficient c := by
  constructor
  · rintro ⟨B,supply⟩
    refine ⟨B,fun r v hr hv => ?_⟩
    obtain ⟨j,clock,primes⟩ := supply r v hr hv
    obtain ⟨p,_,_,_,pair⟩ := primes 3
    exact ⟨j,⟨3^v*p,pair⟩,clock⟩
  · intro hc
    obtain ⟨D,halvings⟩ := (uniform_coefficient_iff c).1 hc
    refine ⟨D+2*depthScale+3,fun r v hr hv => ⟨_,?_,
      prime_cofactors_at_clock (v := v) hr (Nat.le_ceil _) hd away unit⟩⟩
    have scale := depthScale_pos.le
    have rounding := Nat.ceil_lt_add_one
      (mul_nonneg (by positivity : (0:ℝ) ≤ (inverseHalvings v+2 : ℕ)) scale)
    have bounded := halvings v hv
    push_cast at rounding ⊢
    linarith only [rounding,bounded]

/-- An excess below the depth-two minimum fails even with unrestricted cofactors. -/
theorem no_depth_two_merger_below_minimum {v k : ℕ}
    (early : k < minExcess 2 v le_rfl) : ¬ Merger 2 v (2 + k) := by
  intro merger
  have lower := (minExcess_spec 2 v le_rfl).2 (2 + k) merger
  omega

/-- Seventeen steps above the depth-two minimum, every integer excess works at
every opening depth, with arbitrarily large prime cofactors in each reduced class. -/
theorem prime_mergers_at_every_excess_from_depth_two {v k : ℕ} (hv : 1 ≤ v)
    (late : minExcess 2 v le_rfl + 17 ≤ k) {r d u : ℕ} (hr : 2 ≤ r)
    (hd : 0 < d) (away : d.Coprime 6) (unit : u.Coprime d) (N : ℕ) :
    ∃ p > N, p.Prime ∧ p ≡ u [MOD d] ∧ MergerAt r v (r + k) (3^v * p) := by
  have gap : inverseHalvings v + 2 ≤ (inverseHalvings v - 4) + 6 := by omega
  have gapReal : ((inverseHalvings v + 2 : ℕ) : ℝ) ≤
      ((inverseHalvings v - 4 : ℕ) : ℝ) + 6 := by exact_mod_cast gap
  have scaledGap := mul_le_mul_of_nonneg_right gapReal depthScale_pos.le
  have allowance : 6 * depthScale ≤ 17 :=
    (CheckpointGrowingDepth.log_threshold_iff 6 17).2 (by decide)
  have room : minExcess 2 v le_rfl + 17 ≤ (k - 2) + 2 := by omega
  have roomReal : (minExcess 2 v le_rfl : ℝ) + 17 ≤ ((k - 2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast room
  have clock : ((inverseHalvings v + 2 : ℕ) : ℝ) * depthScale ≤ ((k - 2 : ℕ) : ℝ) := by
    linarith only [depth_two_lower v hv, scaledGap, allowance, roomReal]
  have primes := prime_cofactors_at_clock hr clock hd away unit N
  rwa [show r + (k - 2) + 2 = r + k by omega] at primes

/-- Any linear bound on the depth-two minimum gives a prime-cofactor clock at
all opening depths, with the same slope and an extra seventeen in the intercept. -/
theorem prime_clocks_of_depth_two_bound {c B : ℝ}
    (bound : ∀ v : ℕ, 1 ≤ v → (minExcess 2 v le_rfl : ℝ) ≤ c * v + B)
    {r v d u : ℕ} (hr : 2 ≤ r) (hv : 1 ≤ v) (hd : 0 < d)
    (away : d.Coprime 6) (unit : u.Coprime d) :
    ∃ j : ℕ, (j : ℝ) ≤ r + c * v + (B + 17) ∧
      ∀ N : ℕ, ∃ p > N, p.Prime ∧ p ≡ u [MOD d] ∧ MergerAt r v j (3^v * p) := by
  refine ⟨r + (minExcess 2 v le_rfl + 17), ?_, fun N =>
    prime_mergers_at_every_excess_from_depth_two hv le_rfl hr hd away unit N⟩
  push_cast
  linarith only [bound v hv]

end Collatz.CheckpointInverseTree
