module

public import MergerProofs.InverseWordResidues
public import MergerProofs.TernaryPruning

@[expose] public section

/-! Sharp ternary precision for inverse words with a fixed halving budget. -/

namespace Collatz.CheckpointInverseTree.InversePrecision

open Branch CheckpointInverseTree

/-- Chronological parity words of positive paths ending at y with at most e even steps. -/
def budgetWords (e y : ℕ) : Set (List Branch) :=
  {w | WordEndsAt w y ∧ w.length ≤ oddCount w + e}

/-- One realized word specifies exactly one ternary residue class of positive endpoints. -/
theorem word_iff_modEq {w : List Branch} {y z : ℕ} (atY : WordEndsAt w y) (zp : 0 < z) :
    WordEndsAt w z ↔ z ≡ y [MOD 3 ^ oddCount w] := by
  refine ⟨fun atZ => InverseWordResidues.endpoints_modEq atZ atY, fun h => ?_⟩
  rcases le_total z y with le | le
  · obtain ⟨m, rfl⟩ := (Nat.modEq_iff_exists_eq_add le).mp h
    exact (InverseWordResidues.wordEndsAt_add_period w z m zp).mp atY
  · obtain ⟨m, rfl⟩ := (Nat.modEq_iff_exists_eq_add le).mp h.symm
    obtain ⟨x, xp, path, hit⟩ := atY
    exact (InverseWordResidues.wordEndsAt_add_period w y m (hit ▸ iterate_pos _ _ xp)).mpr
      ⟨x, xp, path, hit⟩

theorem capacity_iff_word {e v y : ℕ} (yp : 0 < y) :
    v ≤ capacity e y ↔ ∃ w ∈ budgetWords e y, oddCount w = v := by
  rw [capacity_iff_incoming yp]
  constructor
  · intro h
    obtain ⟨w, x, xp, path, hit, count, len⟩ := h.exact
    exact ⟨w, ⟨⟨x, xp, path, hit⟩, count ▸ len⟩, count⟩
  · rintro ⟨w, ⟨⟨x, xp, path, hit⟩, len⟩, count⟩
    exact ⟨w, x, xp, path, hit, count.ge, len⟩

/-- Testing a threshold of v odd steps requires at most v ternary digits, at every budget. -/
theorem capacity_test_congr {e v y z : ℕ} (yp : 0 < y) (zp : 0 < z)
    (h : y ≡ z [MOD 3 ^ v]) : v ≤ capacity e y ↔ v ≤ capacity e z := by
  have transfer {a b : ℕ} (bp : 0 < b) (same : a ≡ b [MOD 3 ^ v]) :
      (∃ w ∈ budgetWords e a, oddCount w = v) → ∃ w ∈ budgetWords e b, oddCount w = v := by
    rintro ⟨w, ⟨ends, len⟩, rfl⟩
    exact ⟨w, ⟨(word_iff_modEq ends bp).mpr same.symm, len⟩, rfl⟩
  rw [capacity_iff_word yp, capacity_iff_word zp]
  exact ⟨transfer zp h, transfer yp h.symm⟩

/-- If p is the maximum odd count at y, copying every budgeted word from y
to z is equivalent to matching p ternary digits. One maximizing word suffices. -/
theorem budgetWords_subset_iff {e y z : ℕ} (yp : 0 < y) (zp : 0 < z) :
    budgetWords e y ⊆ budgetWords e z ↔ y ≡ z [MOD 3 ^ capacity e y] := by
  constructor
  · intro sub
    obtain ⟨w, hw, count⟩ := (capacity_iff_word yp).mp (le_refl (capacity e y))
    rw [← count]
    exact InverseWordResidues.endpoints_modEq hw.1 (sub hw).1
  · intro h w hw
    have le := (capacity_iff_word yp).mpr ⟨w, hw, rfl⟩
    exact ⟨(word_iff_modEq hw.1 zp).mpr (h.symm.of_dvd (pow_dvd_pow 3 le)), hw.2⟩

/-- One further digit also rules out every extra word at z. -/
theorem budgetWords_eq_of_next_digit {e y z : ℕ} (yp : 0 < y) (zp : 0 < z)
    (same : y ≡ z [MOD 3 ^ (capacity e y + 1)]) :
    budgetWords e y = budgetWords e z ∧ capacity e y = capacity e z := by
  let p := capacity e y
  have last : y ≡ z [MOD 3 ^ p] := same.of_dvd (pow_dvd_pow 3 (Nat.le_succ p))
  have lower : p ≤ capacity e z := (capacity_test_congr yp zp last).mp le_rfl
  have upper : ¬ (p+1 ≤ capacity e z) := fun h =>
    Nat.not_succ_le_self p ((capacity_test_congr yp zp same).mpr h)
  have eqn : capacity e y = capacity e z := Nat.le_antisymm lower (by omega)
  refine ⟨Set.Subset.antisymm ((budgetWords_subset_iff yp zp).mpr last) ?_, eqn⟩
  exact (budgetWords_subset_iff zp yp).mpr (eqn ▸ last.symm)

/-- Prepending an arbitrary run of odd steps to a maximizing word gives
endpoints with unbounded capacity on the last attained residue class. -/
theorem unbounded_on_last_digit {y : ℕ} (yp : 0 < y) (e k : ℕ) :
    ∃ z > 0, y ≡ z [MOD 3 ^ capacity e y] ∧ capacity e y + k < capacity e z := by
  obtain ⟨w, hw, count⟩ := (capacity_iff_word yp).mp (le_refl (capacity e y))
  let run := List.replicate (k+1) K
  have odds : oddCount run = k+1 := ResiduePressure.oddCount_replicate_K _
  obtain ⟨x, xp, _, path⟩ := ParityShift.realize_above 1 0 (by decide) (run ++ w) 0
  let z := T^[(run ++ w).length] x
  have zp : 0 < z := iterate_pos _ _ xp
  have tail : WordEndsAt w z := by
    refine ⟨_, iterate_pos run.length x xp, ((follows_append ..).mp path).2, ?_⟩
    simp only [z, List.length_append, Nat.add_comm run.length, Function.iterate_add_apply]
  have cost := hw.2
  have len : (run ++ w).length ≤ oddCount (run ++ w) + e := by
    rw [List.length_append, TernaryTransport.oddCount_append, odds]
    simp only [run,List.length_replicate]
    omega
  have high := (capacity_iff_word (e := e) zp).mpr
    ⟨run ++ w, ⟨⟨x, xp, path, rfl⟩, len⟩, rfl⟩
  rw [TernaryTransport.oddCount_append, odds, count] at high
  exact ⟨z, zp, count ▸ InverseWordResidues.endpoints_modEq hw.1 tail, by omega⟩

/-- The least precision on a whole residue class which determines the scalar capacity. -/
theorem exact_precision {y : ℕ} (yp : 0 < y) (e d : ℕ) :
    (∀ z > 0, y ≡ z [MOD 3^d] → capacity e z = capacity e y) ↔ capacity e y < d := by
  constructor
  · intro fixed
    by_contra! small
    obtain ⟨z, zp, same, more⟩ := unbounded_on_last_digit yp e 0
    have eqn := fixed z zp (same.of_dvd (pow_dvd_pow 3 small))
    omega
  · intro big z zp same
    exact (budgetWords_eq_of_next_digit yp zp (same.of_dvd (pow_dvd_pow 3 big))).2.symm

/-- The entire labelled inverse tree has the same sharp precision as its maximum odd count. -/
theorem exact_word_precision {y : ℕ} (yp : 0 < y) (e d : ℕ) :
    (∀ z > 0, y ≡ z [MOD 3^d] → budgetWords e z = budgetWords e y) ↔ capacity e y < d := by
  constructor
  · intro fixed
    apply (exact_precision yp e d).mp
    intro z zp same
    have eqn := fixed z zp same
    apply Nat.le_antisymm
    · apply (capacity_iff_word yp).mpr
      rw [← eqn]
      exact (capacity_iff_word zp).mp le_rfl
    · apply (capacity_iff_word zp).mpr
      rw [eqn]
      exact (capacity_iff_word yp).mp le_rfl
  · intro big z zp same
    exact (budgetWords_eq_of_next_digit yp zp (same.of_dvd (pow_dvd_pow 3 big))).1.symm

end Collatz.CheckpointInverseTree.InversePrecision
