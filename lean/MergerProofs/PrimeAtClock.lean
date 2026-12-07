module

public import MergerProofs.Construction
public import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section

namespace Collatz.CheckpointInverseTree

/-- Prescribing a reduced cofactor class at any modulus prime to six still
leaves arbitrarily large primes at the same merger clock. -/
theorem MergerProgression.prime_cofactors_in_class {r v j d u : ℕ} (family : MergerProgression r v j)
    (hd : 0 < d) (away : d.Coprime 6) (unit : u.Coprime d) (N : ℕ) :
    ∃ p > N, p.Prime ∧ p ≡ u [MOD d] ∧ MergerAt r v j (3^v*p) := by
  obtain ⟨a,b,cop,works⟩ := family
  let m := 3^a*2^(r+2)
  have md : m.Coprime d :=
    ((away.symm.of_dvd_left (by decide : 3 ∣ 6)).pow_left a).mul_left
      ((away.symm.of_dvd_left (by decide : 2 ∣ 6)).pow_left (r+2))
  obtain ⟨c,cb,cu⟩ := CheckpointGrowingDepth.exists_modEq_pair m d b u md
  have cm : c.Coprime m := cb.gcd_eq.trans cop
  have cd : c.Coprime d := cu.gcd_eq.trans unit
  have modulus : m*d ≠ 0 := by dsimp [m]; positivity
  obtain ⟨p,hp,prime,same⟩ := Nat.forall_exists_prime_gt_and_modEq (max N b) modulus (cm.mul_right cd)
  exact ⟨p,lt_of_le_of_lt (le_max_left _ _) hp,prime,(same.of_dvd (dvd_mul_left d m)).trans cu,
    works p ((le_max_right _ _).trans hp.le) ((same.of_dvd (dvd_mul_right m d)).trans cb)⟩

/-- After fixing the depths and clock, there are arbitrarily large prime cofactors
in every prescribed reduced class of modulus coprime to six. -/
theorem prime_cofactors_at_clock {r v n d u : ℕ} (hr : 2 ≤ r)
    (clock : ((inverseHalvings v+2 : ℕ) : ℝ)*depthScale ≤ n)
    (hd : 0 < d) (away : d.Coprime 6) (unit : u.Coprime d) (N : ℕ) :
    ∃ p > N, p.Prime ∧ p ≡ u [MOD d] ∧ MergerAt r v (r+n+2) (3^v*p) :=
  (merger_progression_at_clock hr clock).prime_cofactors_in_class hd away unit N

/-- A single clock works with unbounded prime cofactors, even at the first
integer clock allowed by the revised inverse-tree estimate. -/
theorem prime_cofactors_at_deadline {r : ℕ} (hr : 2 ≤ r) (v N : ℕ) :
    ∃ p > N, p.Prime ∧
      MergerAt r v (r+⌈((inverseHalvings v+2 : ℕ) : ℝ)*depthScale⌉₊+2) (3^v*p) := by
  obtain ⟨p,hp,prime,_,works⟩ := prime_cofactors_at_clock (v := v) hr (Nat.le_ceil _)
    (by decide : 0 < 1) (by decide) (by decide : Nat.Coprime 0 1) N
  exact ⟨p,hp,prime,works⟩

end Collatz.CheckpointInverseTree
