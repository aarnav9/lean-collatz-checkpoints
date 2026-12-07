module

public import MergerProofs.Orbit
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
Modular lifts prescribe both valuations and the initial branch word. The last lemma
converts the comparison of integer powers into a bound for the number of shortcuts.
-/

namespace Collatz.CheckpointGrowingDepth

open Branch Collatz.TernaryTransport

/-- A natural representative of the inverse of a unit modulo `M`. -/
noncomputable def modInverse (M A : ℕ) (cop : Nat.Coprime A M) : ℕ :=
  (((ZMod.unitOfCoprime A cop)⁻¹ : (ZMod M)ˣ) : ZMod M).val

theorem mul_modInverse_modEq_one (M A : ℕ) [NeZero M] (cop : Nat.Coprime A M) :
    A * modInverse M A cop ≡ 1 [MOD M] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_mul]
  simp [modInverse]

/-- Multiplication by a unit can prescribe any residue. -/
theorem exists_mul_modEq_of_coprime (M A L : ℕ) [NeZero M]
    (cop : Nat.Coprime A M) :
    ∃ δ : ℕ, A * δ ≡ L [MOD M] := by
  let inv := modInverse M A cop
  refine ⟨L * inv, ?_⟩
  calc
    A * (L * inv) = L * (A * inv) := by ring
    _ ≡ L * 1 [MOD M] := (mul_modInverse_modEq_one M A cop).mul_left L
    _ = L := Nat.mul_one L

theorem exists_modEq_pair (m n a b : ℕ) (cop : Nat.Coprime m n) :
    ∃ δ : ℕ, δ ≡ a [MOD m] ∧ δ ≡ b [MOD n] := by
  let d := Nat.chineseRemainder cop a b
  exact ⟨d, d.property.1, d.property.2⟩

theorem padicValNat_two_of_two_pow_mul_odd {r u n : ℕ} (hu : u % 2 = 1)
    (hn : n = 2^r*u) : padicValNat 2 n = r := by
  have hu0 : u ≠ 0 := by omega
  rw [hn, Valuation.mul (pow_ne_zero _ (by decide)) hu0,
    Valuation.prime_pow, Valuation.zero_of_not_dvd (by omega), Nat.add_zero]

theorem padicValNat_three_of_three_pow_mul_unit {v δ x : ℕ}
    (hδ : δ % 3 ≠ 0) (hx : x = 3^v*δ) : padicValNat 3 x = v := by
  have hδ0 : δ ≠ 0 := by omega
  rw [hx, Valuation.mul (pow_ne_zero _ (by decide)) hδ0,
    Valuation.prime_pow, Valuation.zero_of_not_dvd (by omega), Nat.add_zero]

/-- The odd residue modulo four that gives an even step followed by an odd step. -/
def resetQ (r : ℕ) : ℕ := if r % 2 = 0 then 3 else 1

theorem resetQ_odd (r : ℕ) : resetQ r % 2 = 1 := by
  unfold resetQ
  split <;> norm_num

theorem three_pow_mod_four (r : ℕ) :
    3^r % 4 = if r % 2 = 0 then 1 else 3 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases even : r % 2 = 0
    · have next : (r+1) % 2 = 1 := by omega
      simp [even, next]
    · have odd : r % 2 = 1 := by omega
      have next : (r+1) % 2 = 0 := by omega
      simp [odd, next]

theorem three_pow_mul_resetQ_mod_four (r : ℕ) :
    (3^r*resetQ r) % 4 = 3 := by
  rw [Nat.mul_mod, three_pow_mod_four]
  by_cases even : r % 2 = 0
  · simp [resetQ, even]
  · have odd : r % 2 = 1 := by omega
    simp [resetQ, odd]

/-- The single binary congruence used to prescribe the initial odd run and its reset. -/
theorem reset_of_congruence {x r : ℕ}
    (hxmod : x ≡ 2^r*resetQ r-1 [MOD 2^(r+2)]) (hlarge : 2^r*resetQ r-1 ≤ x) :
    padicValNat 2 (x+1) = r ∧ Follows (List.replicate r .K ++ [.J,.K]) x := by
  let Q := resetQ r
  have basePos : 0 < 2^r * Q := by
    have : 0 < Q := by dsimp [Q, resetQ]; split <;> decide
    positivity
  change 2^r * Q - 1 ≤ x at hlarge
  have baseLe : 2^r * Q ≤ x + 1 := by omega
  have shifted := hxmod.add_right 1
  change x + 1 ≡ 2^r * Q - 1 + 1 [MOD 2^(r+2)] at shifted
  rw [Nat.sub_add_cancel basePos] at shifted
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' baseLe).mp shifted.symm

  -- The congruence gives x + 1 = 2^r (Q + 4k), with odd cofactor.
  have factor : x + 1 = 2^r * (Q + 4*k) := calc
    _ = 2^r * Q + ((x + 1) - 2^r * Q) := (Nat.add_sub_of_le baseLe).symm
    _ = _ := by rw [hk, pow_add]; ring
  have cofactorOdd : (Q + 4*k) % 2 = 1 := by
    have : Q % 2 = 1 := resetQ_odd r
    omega
  have valuation := padicValNat_two_of_two_pow_mul_odd cofactorOdd factor
  have initial : Follows (List.replicate r .K) x :=
    (follows_replicate_K r x).2 (by simpa only [valuation] using (maximal_run_valuation x).1)

  -- The odd run ends at 2 modulo 4, so the next two branches are J and K.
  have quotient : (x + 1) / 2^r = Q + 4*k := by
    rw [factor, Nat.mul_div_right _ (by positivity)]
  have endpoint : T^[r] x + 1 = 3^r * (Q + 4*k) := by
    simpa only [valuation, Nat.sub_self, pow_zero, mul_one, quotient] using
      maximal_run_closed_formula x r (by rw [valuation])
  have residue : (T^[r] x + 1) % 4 = 3 := by
    rw [endpoint, Nat.mul_mod, show (Q + 4*k) % 4 = Q % 4 by omega]
    rw [← Nat.mul_mod]
    exact three_pow_mul_resetQ_mod_four r
  have even : (T^[r] x) % 2 = 0 := by omega
  have nextOdd : T (T^[r] x) % 2 = 1 := by
    have half := two_mul_T_even even
    omega
  refine ⟨valuation, (follows_append _ _ _).2 ⟨initial, ?_⟩⟩
  rw [List.length_replicate]
  exact ⟨even, nextOdd, trivial⟩

theorem carry_to_checkpoint {x z m r : ℕ} (meet : T^[m] z = T x) :
    T^[(r+1)+m] z = T^[r+2] x := by
  rw [Function.iterate_add_apply, meet, show r+2 = (r+1)+1 by omega,
    Function.iterate_add_apply]
  rfl

/-- Crossing the logarithmic threshold is equivalent to an integer power comparison. -/
theorem log_threshold_iff (m n : ℕ) :
    (m:ℝ)*(Real.log 3 / Real.log (3/2)) ≤ (n:ℝ) ↔ 3^m*2^n ≤ (3:ℕ)^n := by
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 3/2)
  rw [←mul_div_assoc,div_le_iff₀ pos,Real.log_div (by norm_num) (by norm_num)]
  have comparison := Real.log_le_log_iff
    (by positivity : 0 < (3:ℝ)^m*2^n) (by positivity : 0 < (3:ℝ)^n)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at comparison
  constructor
  · intro h
    have hlog : (m:ℝ)*Real.log 3 + (n:ℝ)*Real.log 2 ≤ (n:ℝ)*Real.log 3 := by
      linarith only [h]
    exact_mod_cast comparison.mp hlog
  · intro h
    have hlog := comparison.mpr (show (3:ℝ)^m*2^n ≤ 3^n by exact_mod_cast h)
    linarith only [hlog]

/-- If a word of length `l` satisfies `3^v ≤ 2^l`, its length is at most
`(l - v) log(3)/log(3/2)`. This lets the constructed odd prefix have positive length. -/
theorem length_le_log_threshold {l v : ℕ} (hv : v ≤ l) (powers : 3^v ≤ 2^l) :
    (l : ℝ) ≤ ((l - v : ℕ) : ℝ) * (Real.log 3 / Real.log (3/2)) := by
  have logBound := Real.log_le_log (by positivity : 0 < (3 : ℝ)^v)
    (show (3 : ℝ)^v ≤ 2^l by exact_mod_cast powers)
  rw [Real.log_pow, Real.log_pow] at logBound
  rw [Nat.cast_sub hv, ← mul_div_assoc, le_div_iff₀ (Real.log_pos (by norm_num)),
    Real.log_div (by norm_num) (by norm_num)]
  linarith only [logBound]

end Collatz.CheckpointGrowingDepth
