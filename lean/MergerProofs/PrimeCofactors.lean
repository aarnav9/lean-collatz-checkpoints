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

end Collatz.CheckpointInverseTree
