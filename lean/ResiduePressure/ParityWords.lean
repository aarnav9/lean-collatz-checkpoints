module

public import MergerProofs.Orbit
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! A prescribed finite parity word and a residue modulo an odd number
select one full arithmetic progression of starting integers. -/

namespace Collatz.ParityShift

/-- The binary residue selecting a chronological word. -/
def binaryResidue (w : List Branch) : ℕ :=
  (((3 ^ oddCount w : ℕ) : ZMod (2 ^ w.length))⁻¹ *
    (-(offset w : ZMod (2 ^ w.length)))).val

private theorem realizes_binaryResidue (w : List Branch) : Follows w (binaryResidue w) := by
  let _ : NeZero (2 ^ w.length) := ⟨pow_ne_zero _ (by decide)⟩
  have hz : ((3 ^ oddCount w * binaryResidue w + offset w : ℕ) : ZMod (2 ^ w.length)) = 0 := by
    simp only [Nat.cast_add, Nat.cast_mul, binaryResidue, ZMod.natCast_zmod_val]
    rw [← mul_assoc, ZMod.coe_mul_inv_eq_one _
      (Nat.Coprime.pow (oddCount w) w.length (by decide : Nat.Coprime 3 2))]
    simp
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  exact (affine_converse w _ _ (Nat.mul_div_cancel' hd)).1

theorem follows_iff_modEq (w : List Branch) (x : ℕ) :
    Follows w x ↔ x ≡ binaryResidue w [MOD 2 ^ w.length] := by
  let b := binaryResidue w
  have hb : Follows w b := realizes_binaryResidue w
  have integral (z : ℕ) : Follows w z ↔ 2 ^ w.length ∣ 3 ^ oddCount w * z + offset w :=
    ⟨fun h => ⟨_, (affine_certificate w z h).symm⟩,
     fun h => (affine_converse w z _ (Nat.mul_div_cancel' h)).1⟩
  have base := Nat.modEq_zero_iff_dvd.mpr ((integral b).mp hb)
  constructor
  · intro path
    have eq := (Nat.modEq_zero_iff_dvd.mpr ((integral x).mp path)).trans base.symm
    exact Nat.ModEq.cancel_left_of_coprime
      (Nat.Coprime.pow w.length (oddCount w) (by decide : Nat.Coprime 2 3))
      (eq.add_right_cancel' (offset w))
  · intro eq
    exact (integral x).mpr <| Nat.modEq_zero_iff_dvd.mp <|
      (((eq.mul_left (3 ^ oddCount w)).add_right (offset w)).trans base)

/-- A cylinder of length |w| over residue r is one residue class modulo q·2^|w|. -/
theorem cylinder (q r : ℕ) (odd : q.Coprime 2) (w : List Branch) :
    ∃ c < q * 2 ^ w.length, ∀ x : ℕ,
      (x ≡ r [MOD q] ∧ Follows w x) ↔ x ≡ c [MOD q * 2 ^ w.length] := by
  have qpos : q ≠ 0 := by rintro rfl; simp at odd
  have cop := odd.pow_right w.length
  let c := Nat.chineseRemainder cop r (binaryResidue w)
  refine ⟨c, Nat.chineseRemainder_lt_mul cop _ _ qpos (pow_ne_zero _ (by decide)), ?_⟩
  intro x
  rw [follows_iff_modEq, ← Nat.modEq_and_modEq_iff_modEq_mul cop]
  exact and_congr ⟨(·.trans c.property.1.symm), (·.trans c.property.1)⟩
    ⟨(·.trans c.property.2.symm), (·.trans c.property.2)⟩

/-- Finite symbolic paths have arbitrarily large positive realizations in the chosen class. -/
theorem realize_above (q r : ℕ) (odd : q.Coprime 2) (w : List Branch) (N : ℕ) :
    ∃ x > N, x ≡ r [MOD q] ∧ Follows w x := by
  obtain ⟨c, hc, spec⟩ := cylinder q r odd w
  let m := q * 2 ^ w.length
  have hm : 0 < m := Nat.zero_lt_of_lt hc
  refine ⟨(N+1)*m+c, ?_, (spec _).mpr ?_⟩
  · have := Nat.le_mul_of_pos_right (N+1) hm
    omega
  · simp [Nat.ModEq, m, Nat.add_mod]

theorem word_of_follows (w : List Branch) (x : ℕ) (path : Follows w x) :
    itinerary w.length x = w := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | J => simp [itinerary, path.1, ih _ path.2]
    | K =>
      have ho := path.1
      simp [itinerary, show x % 2 ≠ 0 by omega, ih _ path.2]

end Collatz.ParityShift
