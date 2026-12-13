module

public import MergerProofs.Construction
public import ResiduePressure.RunCounts

@[expose] public section

/-!
# When one merger generates a progression at the same clock

The affine identities constrain the relative slopes of two incoming paths.
If a smaller visitor has the wrong slope, the larger start lies below an
explicit bound. With the opposite slope inequality both paths lift together.
-/

namespace Collatz.CheckpointInverseTree

private theorem meeting_balance {w p : List Branch} {x z : ℕ}
    (fromX : Follows w x) (fromZ : Follows p z) (meet : T^[p.length] z = T^[w.length] x) :
    (2^p.length*3^oddCount w)*x + 2^p.length*offset w =
      (2^w.length*3^oddCount p)*z + 2^w.length*offset p := by
  have first := affine_certificate w x fromX
  have second := affine_certificate p z fromZ
  rw [meet] at second
  calc
    _ = 2^p.length*(2^w.length*T^[w.length] x) := by rw [first]; ring
    _ = 2^w.length*(2^p.length*T^[w.length] x) := by ring
    _ = _ := by rw [second]; ring

/-- A smaller start whose inverse affine slope is strictly greater than the
larger start's can only occur below the offset bound for its own word. -/
theorem slope_of_large_meeting {w p : List Branch} {x z : ℕ}
    (fromX : Follows w x) (fromZ : Follows p z) (small : z < x)
    (meet : T^[p.length] z = T^[w.length] x) (large : 2^w.length*offset p ≤ x) :
    2^p.length*3^oddCount w ≤ 2^w.length*3^oddCount p := by
  have balance := meeting_balance fromX fromZ meet
  by_contra! wrong
  have gap := Nat.mul_le_mul_right x (Nat.succ_le_of_lt wrong)
  rw [Nat.succ_mul] at gap
  have strict := Nat.mul_lt_mul_of_pos_left small
    (show 0 < 2^w.length*3^oddCount p by positivity)
  omega

private theorem valuation_of_congr {p m n a : ℕ} [Fact p.Prime]
    (hm : m ≠ 0) (hn : n ≠ 0) (old : padicValNat p m = a)
    (same : m ≡ n [MOD p^(a+1)]) : padicValNat p n = a := by
  have low := same.dvd_iff (pow_dvd_pow p (Nat.le_succ a))
  have high := same.dvd_iff (dvd_refl (p^(a+1)))
  rw [Valuation.dvd_iff hm, Valuation.dvd_iff hn, old] at low high
  omega

/-- A fixed pair of parity words with ordered inverse slopes extends to a
whole reduced cofactor progression at its original clock. -/
theorem cofactor_progression_of_ordered_slopes {r v j x z : ℕ} (hr : 1 ≤ r)
    (positive : 0 < z) (small : z < x) (binary : padicValNat 2 (x+1) = r)
    (ternary : padicValNat 3 x = v) (reset : Follows (List.replicate r .K ++ [.J,.K]) x)
    (meet : T^[j] z = T^[r+2] x)
    (slope : 2^j*3^oddCount (List.replicate r .K ++ [.J,.K]) ≤
      2^(r+2)*3^oddCount (itinerary j z)) :
    let m := 3^(oddCount (itinerary j z)+1)*2^(r+2)
    ∃ b, x = 3^v*b ∧ b.Coprime m ∧
      ∀ q ≥ b, q ≡ b [MOD m] → MergerAt r v j (3^v*q) := by
  let w := List.replicate r Branch.K ++ [.J,.K]
  let p := itinerary j z
  have wlen : w.length = r+2 := by simp [w]
  have plen : p.length = j := itinerary_length j z
  obtain ⟨b, xb⟩ : 3^v ∣ x := ternary ▸ Valuation.pow_dvd
  have unit3 : ¬ 3 ∣ b := by
    rintro ⟨t, ht⟩
    have extra : 3^(v+1) ∣ x := ⟨t, by rw [xb, ht, pow_succ]; ring⟩
    have := (Valuation.dvd_iff (by omega : x ≠ 0)).mp extra
    omega
  have unit2 : ¬ 2 ∣ b := by
    have odd : x % 2 = 1 :=
      (follows_replicate_K r x).mp ((follows_append _ _ _).mp reset).1 0 hr
    intro d
    have : 2 ∣ x := xb ▸ d.trans (dvd_mul_left b (3^v))
    omega
  let a := oddCount p + 1
  let m := 3^a*2^(r+2)
  refine ⟨b, xb, ((Nat.prime_three.coprime_iff_not_dvd.mpr unit3).symm.pow_right a).mul_right
    ((Nat.prime_two.coprime_iff_not_dvd.mpr unit2).symm.pow_right _), ?_⟩
  intro q large same
  obtain ⟨k, rfl⟩ := (Nat.modEq_iff_exists_eq_add large).mp same.symm
  let t := 3^(v+1)*k
  let X := 2^(r+2)*(3^oddCount p*t) + x
  let Z := 2^j*(3^oddCount w*t) + z
  have start : 3^v*(b+m*k) = X := by
    dsimp [X, t, m, a]
    rw [xb, pow_succ, pow_succ]
    ring
  have left := residue_lift w x (3^oddCount p*t) reset
  have right := (residue_lift p z (3^oddCount w*t) (follows_itinerary j z)).2
  rw [wlen] at left
  rw [plen] at right
  change Follows w X ∧ T^[r+2] X = _ at left
  change T^[j] Z = _ at right
  have ordered : Z < X := by
    change (2^j*3^oddCount w) ≤ (2^(r+2)*3^oddCount p) at slope
    have scaled := Nat.mul_le_mul_right t slope
    dsimp only [X, Z]
    simpa only [Nat.mul_assoc] using Nat.add_lt_add_of_le_of_lt scaled small
  have xpos : 0 < X := (positive.trans small).trans_le (Nat.le_add_left _ _)
  have binCong : x+1 ≡ X+1 [MOD 2^(r+1)] := by
    apply Nat.ModEq.add_right
    apply (show x ≡ X [MOD 2^(r+2)] from Nat.modEq_modulus_mul_add_iff.mpr Nat.ModEq.rfl).of_dvd
    exact pow_dvd_pow 2 (Nat.le_succ (r+1))
  have ternCong : x ≡ X [MOD 3^(v+1)] := by
    have form : X = 3^(v+1)*(2^(r+2)*3^oddCount p*k)+x := by dsimp [X,t]; ring
    rw [form]
    exact Nat.modEq_modulus_mul_add_iff.mpr Nat.ModEq.rfl
  rw [start]
  refine ⟨Z, positive.trans_le (Nat.le_add_left _ _), ordered,
    valuation_of_congr (by omega) (by omega) binary binCong,
    valuation_of_congr (by omega) xpos.ne' ternary ternCong, left.1, ?_⟩
  rw [left.2, right, meet]
  ring

/-- At fixed depths and clock, a single sufficiently large witness forces a
progression. The bound depends only on the two clocks. -/
theorem MergerAt.cofactor_class_of_large {r v j x : ℕ} (base : MergerAt r v j x) (hr : 1 ≤ r)
    (large : 2^(r+2)*(3^j-2^j) ≤ x) :
    ∃ a b, a ≤ j+1 ∧ x = 3^v*b ∧ b.Coprime (3^a*2^(r+2)) ∧
      ∀ q ≥ b, q ≡ b [MOD 3^a*2^(r+2)] → MergerAt r v j (3^v*q) := by
  obtain ⟨z, positive, small, binary, ternary, reset, meet⟩ := base
  let p := itinerary j z
  have plen : p.length = j := itinerary_length j z
  have offsetBound := (PhaseBounds.word_data_bound p).2
  rw [plen] at offsetBound
  have slope := slope_of_large_meeting reset (follows_itinerary j z) small
    (by simpa [itinerary_length] using meet)
    (by simpa [p] using (Nat.mul_le_mul_left (2^(r+2))
      (show offset p ≤ 3^j-2^j by omega)).trans large)
  obtain ⟨b, xb, cop, family⟩ := cofactor_progression_of_ordered_slopes hr positive small
    binary ternary reset meet (by simpa [itinerary_length] using slope)
  have count := Collatz.oddCount_le_length p
  exact ⟨oddCount p+1, b, by omega, xb, cop, family⟩

theorem MergerAt.progression_of_large {r v j x : ℕ} (base : MergerAt r v j x) (hr : 1 ≤ r)
    (large : 2^(r+2)*(3^j-2^j) ≤ x) : MergerProgression r v j := by
  obtain ⟨a, b, _, _, cop, family⟩ := base.cofactor_class_of_large hr large
  exact ⟨a, b, cop, family⟩

/-- One period works for every sufficiently large witness at these depths and
this clock, irrespective of the smaller visitor's parity word. -/
theorem MergerAt.lifts_of_large {r v j x : ℕ} (base : MergerAt r v j x) (hr : 1 ≤ r)
    (large : 2^(r+2)*(3^j-2^j) ≤ x) (k : ℕ) :
    MergerAt r v j (x + (2^(r+2)*3^(v+j+1))*k) := by
  obtain ⟨a, b, bound, xb, _, family⟩ := base.cofactor_class_of_large hr large
  obtain ⟨d, hd⟩ : 3^a ∣ 3^(j+1) := pow_dvd_pow 3 bound
  let m := 3^a*2^(r+2)
  have same : b+m*(d*k) ≡ b [MOD m] := (Nat.modEq_add_modulus_mul_iff.mpr Nat.ModEq.rfl).symm
  have pair := family (b+m*(d*k)) (by omega) same
  convert pair using 1
  rw [xb, Nat.add_assoc v j 1, pow_add 3 v (j+1), hd]
  dsimp [m]
  ring

/-- A period retaining the reset word, both exact valuations and integrality
of every length-`j` inverse word at the checkpoint. -/
def mergerPeriod (r v j : ℕ) : ℕ := 2^(r+2)*3^(max (v+1) (j-(r+1)))

/-- Past both possible affine offsets, admissibility and strict size order
on a given pair of words are determined by congruences. -/
def mergerCutoff (r j : ℕ) : ℕ :=
  1 + max (2^(r+2)*(3^j-2^j)) (2^j*(3^(r+2)-2^(r+2)))

private theorem smaller_solution_of_congr {A B C D x z y : ℕ}
    (posA : 0 < A) (posB : 0 < B) (slope : A ≤ B)
    (balance : A*x+C = B*z+D) (small : z < x) (aboveC : C < y) (aboveD : D < y)
    (same : A*x+C ≡ A*y+C [MOD B]) :
    ∃ t : ℕ, 0 < t ∧ t < y ∧ A*y+C = B*t+D := by
  have above : D < A*y+C :=
    aboveD.trans_le ((Nat.le_mul_of_pos_left _ posA).trans (Nat.le_add_right _ _))
  have base : D ≡ A*x+C [MOD B] := by
    rw [balance]
    exact Nat.modEq_modulus_mul_add_iff.mpr Nat.ModEq.rfl
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add above.le).mp (base.trans same)
  refine ⟨t, ?_, ?_, ht.trans (Nat.add_comm ..)⟩
  · by_contra! zero
    simp [show t = 0 by omega] at ht
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a := B)
    rcases slope.eq_or_lt with rfl | strict
    · have := Nat.mul_lt_mul_of_pos_left small posB
      omega
    · have gain := Nat.mul_le_mul_right y (Nat.succ_le_of_lt strict)
      rw [Nat.succ_mul] at gain
      omega

private theorem mergerAt_of_congr {r v j x y : ℕ} (base : MergerAt r v j x)
    (hx : mergerCutoff r j ≤ x) (hy : mergerCutoff r j ≤ y)
    (same : x ≡ y [MOD mergerPeriod r v j]) : MergerAt r v j y := by
  obtain ⟨z, positive, small, binary, ternary, reset, meet⟩ := base
  let w := List.replicate r Branch.K ++ [.J,.K]
  let p := itinerary j z
  let h := max (v+1) (j-(r+1))
  have wlen : w.length = r+2 := by simp [w]
  have plen : p.length = j := itinerary_length j z
  have odds : oddCount w = r+1 := by
    simp [w, TernaryTransport.oddCount_append, ResiduePressure.oddCount_replicate_K, oddCount]
  have word : Follows p z := follows_itinerary j z
  have meets : T^[p.length] z = T^[w.length] x := by rwa [plen, wlen]
  have offsetP := (PhaseBounds.word_data_bound p).2
  have offsetW := (PhaseBounds.word_data_bound w).2
  rw [plen] at offsetP
  rw [wlen] at offsetW
  have boundP := Nat.mul_le_mul_left (2^(r+2)) (show offset p ≤ 3^j-2^j by omega)
  have boundW := Nat.mul_le_mul_left (2^j) (show offset w ≤ 3^(r+2)-2^(r+2) by omega)
  unfold mergerCutoff at hx hy
  have slope := slope_of_large_meeting (w := w) reset word small meets (by rw [wlen]; omega)
  have bal := meeting_balance (w := w) reset word meets
  change x ≡ y [MOD 2^(r+2)*3^h] at same
  have bin := same.of_dvd (dvd_mul_right (2^(r+2)) (3^h))
  have fromY : Follows w y := (ParityShift.follows_iff_modEq w y).mpr <|
    (wlen ▸ bin.symm).trans ((ParityShift.follows_iff_modEq w x).mp reset)
  let A := 2^j*3^oddCount w
  let B := 2^(r+2)*3^oddCount p
  have count := Collatz.oddCount_le_length p
  have ternPow : 3^oddCount p ∣ 3^(oddCount w+h) := by
    apply pow_dvd_pow
    dsimp [h]
    omega
  have divides : B ∣ A*(2^(r+2)*3^h) := by
    obtain ⟨d, hd⟩ := ternPow
    use 2^j*d
    dsimp [A,B]
    calc
      _ = (2^(r+2)*2^j)*3^(oddCount w+h) := by rw [pow_add]; ring
      _ = _ := by rw [hd]; ring
  have scaled := ((same.mul_left' A).of_dvd divides).add_right (2^j*offset w)
  rw [plen, wlen] at slope bal
  obtain ⟨t, tp, smaller, eqn⟩ := smaller_solution_of_congr (A := A) (B := B)
    (by dsimp [A]; positivity) (by dsimp [B]; positivity) slope bal small
    (by omega) (by omega) scaled
  have fromX := affine_certificate w y fromY
  rw [wlen] at fromX
  have visit : T^[j] t = T^[r+2] y := by
    have eqWord : 2^p.length*T^[r+2] y = 3^oddCount p*t+offset p := by
      rw [plen]
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^(r+2) by positivity)
      calc
        _ = 2^j*(2^(r+2)*T^[r+2] y) := by ring
        _ = A*y + 2^j*offset w := by rw [fromX]; dsimp [A]; ring
        _ = _ := eqn.trans (by dsimp [B]; ring)
    simpa only [plen] using (affine_converse p t _ eqWord).2
  have ternCong := same.of_dvd ((pow_dvd_pow 3 (le_max_left (v+1) (j-(r+1)))).trans
    (dvd_mul_left (3^h) (2^(r+2))))
  exact ⟨t, tp, smaller,
    valuation_of_congr (by omega) (by omega) binary ((bin.of_dvd (pow_dvd_pow 2 (Nat.le_succ (r+1)))).add_right 1),
    valuation_of_congr (by omega) (by omega) ternary ternCong, fromY, visit⟩

/-- Above the explicit cutoff, the larger starts at a fixed clock are exactly
a union of classes of the stated period. -/
theorem merger_starts_periodic {r v j x y : ℕ} (hx : mergerCutoff r j ≤ x)
    (hy : mergerCutoff r j ≤ y) (same : x ≡ y [MOD mergerPeriod r v j]) :
    MergerAt r v j x ↔ MergerAt r v j y :=
  ⟨fun pair => mergerAt_of_congr pair hx hy same, fun pair => mergerAt_of_congr pair hy hx same.symm⟩

end Collatz.CheckpointInverseTree
