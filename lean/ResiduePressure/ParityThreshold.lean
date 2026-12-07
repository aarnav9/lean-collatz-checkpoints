module

public import ResiduePressure.LogGrowth

@[expose] public section

/-! The exact halving threshold for descent and return. -/

namespace Collatz.ParityFrequency

open Finset

/-- Digit 1 records an odd input and digit 0 records an even input. -/
def parityDigit (y : ℕ) : ℕ := if y % 2 = 0 then 0 else 1

/-- The parity count is the sum of the odd-input indicators in the literature. -/
theorem oddCount_eq_sum_ones (n x : ℕ) :
    oddCount (itinerary n x) = ∑ i ∈ range n, parityDigit (T^[i] x) := by
  induction n generalizing x with
  | zero => simp [itinerary, oddCount]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, itinerary]
    by_cases h : x % 2 = 0
    · simp only [oddCount, ih, parityDigit, h, ite_true, Nat.add_zero]
    · simp only [oddCount, ih, parityDigit, h, ite_false]

/-- Exact real number of extra halvings needed to balance the odd inputs actually observed. -/
noncomputable def halvingThreshold (n x : ℕ) : ℝ :=
  ((oddCount (itinerary n x) : ℝ) * (Real.log 3 - Real.log 2) +
    ∑ i ∈ range n, correction (T^[i] x)) / Real.log 2

private theorem log_balance (n x : ℕ) (hx : 0 < x) :
    Real.log (T^[n] x : ℝ) - Real.log x =
      (halvingThreshold n x - ((n - oddCount (itinerary n x) : ℕ) : ℝ)) * Real.log 2 := by
  have len : oddCount (itinerary n x) ≤ n := by
    simpa only [itinerary_length] using oddCount_le_length (itinerary n x)
  rw [exact_log n x hx, halvingThreshold, Nat.cast_sub len, sub_mul, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  ring

/-- Strict descent holds exactly when the even-input count exceeds the balance threshold. -/
theorem drop_iff (n x : ℕ) (hx : 0 < x) :
    T^[n] x < x ↔ halvingThreshold n x < ((n - oddCount (itinerary n x) : ℕ) : ℝ) := by
  have pos : (0 : ℝ) < T^[n] x := by exact_mod_cast iterate_pos n x hx
  have posx : (0 : ℝ) < x := by exact_mod_cast hx
  have cmp := (Real.log_lt_log_iff pos posx)
  have bal := log_balance n x hx
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro h
    have lt := cmp.2 (by exact_mod_cast h)
    by_contra! le
    have := mul_nonneg (sub_nonneg.2 le) lp.le
    linarith only [lt, bal, this]
  · intro h
    have lt : Real.log (T^[n] x : ℝ) < Real.log x :=
      sub_neg.mp (bal.symm ▸ mul_neg_of_neg_of_pos (sub_neg.mpr h) lp)
    exact_mod_cast cmp.1 lt

/-- Equality in the same test is necessary and sufficient for a return. -/
theorem return_iff (n x : ℕ) (hx : 0 < x) :
    T^[n] x = x ↔ halvingThreshold n x = ((n - oddCount (itinerary n x) : ℕ) : ℝ) := by
  have bal := log_balance n x hx
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro eqn
    rw [eqn, sub_self] at bal
    exact sub_eq_zero.mp ((mul_eq_zero.mp bal.symm).resolve_right lp.ne')
  · intro eqn
    rw [eqn, sub_self, zero_mul] at bal
    have equal := Real.log_injOn_pos (show (0 : ℝ) < T^[n] x by exact_mod_cast iterate_pos n x hx)
      (show (0 : ℝ) < x by exact_mod_cast hx) (sub_eq_zero.mp bal)
    exact_mod_cast equal

end Collatz.ParityFrequency
