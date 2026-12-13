module

public import MergerProofs.Orbit
public import ResiduePressure.SmallerRoot

@[expose] public section

namespace Collatz.CheckpointInverseTree

open Branch

/-- A specified number of consecutive inverse odd steps, on positive integers. -/
def OddAncestor (k y z : ℕ) : Prop :=
  0 < z ∧ Follows (List.replicate k K) z ∧ T^[k] z = y

def ternaryDepth (y : ℕ) := padicValNat 3 (y+1)

/-- The shifted starting height of the full inverse odd run. This is the formula
called inverseRunHeight in the neighboring DecimalCheckpoints experiment. -/
def runHeight (y : ℕ) := 2^(ternaryDepth y) * ((y+1)/3^(ternaryDepth y))

theorem shifted_odd_run {k z : ℕ} (path : Follows (List.replicate k K) z) :
    2^k * (T^[k] z + 1) = 3^k * (z+1) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ] at path
    have step : 2*(T z+1) = 3*(z+1) := by have := two_mul_T_odd path.1; omega
    rw [Function.iterate_succ_apply, pow_succ, pow_succ]
    calc
      _ = 2*(2^k*(T^[k] (T z)+1)) := by ring
      _ = 3^k*(2*(T z+1)) := by rw [ih path.2]; ring
      _ = _ := by rw [step]; ring

theorem oddAncestor_iff {k y z : ℕ} (positive : 0 < y) :
    OddAncestor k y z ↔ 3^k * (z+1) = 2^k * (y+1) := by
  constructor
  · rintro ⟨_,path,hit⟩
    simpa only [hit] using (shifted_odd_run path).symm
  · intro eqn
    have cop := (by decide : Nat.Coprime 3 2).pow k k
    obtain ⟨q,hq⟩ := cop.dvd_of_dvd_mul_left (show 3^k ∣ 2^k*(y+1) from ⟨_,eqn.symm⟩)
    have qp : 0 < q := by by_contra! h; simp [show q = 0 by omega] at hq
    have form : z+1 = 2^k*q := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^k)
      rw [eqn,hq]; ring
    have start : z = gamma^[k] (q-1) := by
      have f := gamma_iter_add_one k (q-1)
      rw [Nat.sub_add_cancel qp] at f
      omega
    have hit : T^[k] z = y := by
      rw [start,run_complete]
      have f := rho_iter_add_one k (q-1)
      rw [Nat.sub_add_cancel qp, ← hq] at f
      omega
    have zp : 0 < z := by
      cases k with
      | zero => change z = y at hit; omega
      | succ k => rw [start,Function.iterate_succ_apply']; unfold gamma; omega
    exact ⟨zp,(follows_replicate_K k z).2 (fun t ht => start ▸ maximal_run_before k t (q-1) ht),hit⟩

theorem oddAncestor_exists_iff {k y : ℕ} (positive : 0 < y) :
    (∃ z, OddAncestor k y z) ↔ 3^k ∣ y+1 := by
  constructor
  · rintro ⟨z,hz⟩
    exact ((by decide : Nat.Coprime 3 2).pow k k).dvd_of_dvd_mul_left
      ⟨z+1,((oddAncestor_iff positive).1 hz).symm⟩
  · rintro ⟨q,eqn⟩
    have qp : 0 < q := by by_contra! h; simp [show q = 0 by omega] at eqn
    have pos : 0 < 2^k*q := by positivity
    refine ⟨2^k*q-1,(oddAncestor_iff positive).2 ?_⟩
    rw [Nat.sub_add_cancel pos,eqn]; ring

theorem runHeight_spec (y : ℕ) :
    3^(ternaryDepth y) * runHeight y = 2^(ternaryDepth y) * (y+1) := by
  unfold runHeight ternaryDepth
  rw [Nat.mul_left_comm, Nat.mul_div_cancel' (Valuation.pow_dvd (p := 3) (n := y+1))]

theorem full_ancestor {y : ℕ} (positive : 0 < y) :
    OddAncestor (ternaryDepth y) y (runHeight y - 1) := by
  have spec := runHeight_spec y
  have pos : 0 < runHeight y := by
    by_contra! zero
    simp [show runHeight y = 0 by omega] at spec
  exact (oddAncestor_iff positive).2 (by rw [Nat.sub_add_cancel pos]; exact spec)

theorem runHeight_odd {y : ℕ} (odd : y%2=1) : runHeight (T y) = runHeight y := by
  have ht : 1 ≤ padicValNat 2 (y+1) := Valuation.one_le_of_dvd (by omega) (by omega)
  have depth : ternaryDepth (T y) = ternaryDepth y+1 := (valuations_during_maximal_run y 1 ht).2
  have step : 2*(T y+1)=3*(y+1) := by have := two_mul_T_odd odd; omega
  have after := runHeight_spec (T y)
  rw [depth] at after
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^(ternaryDepth y+1))
  calc
    _ = 2^(ternaryDepth y+1)*(T y+1) := after
    _ = 2^(ternaryDepth y)*(2*(T y+1)) := by rw [pow_succ]; ring
    _ = 3*(3^(ternaryDepth y)*runHeight y) := by rw [step,runHeight_spec]; ring
    _ = _ := by rw [pow_succ]; ring

end Collatz.CheckpointInverseTree
