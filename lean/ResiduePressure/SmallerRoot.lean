module

public import ResiduePressure.Deadline

@[expose] public section

/-!
# What the checkpoint forces at a least counterexample

All statements about a least counterexample take its existence as a hypothesis.
-/

namespace Collatz

def Reaches (x y : ℕ) : Prop := ∃ k : ℕ, T^[k] x = y
def Converges (x : ℕ) : Prop := Reaches x 1
def Merges (x y : ℕ) : Prop := ∃ z : ℕ, Reaches x z ∧ Reaches y z

theorem reaches_refl (x : ℕ) : Reaches x x := ⟨0, rfl⟩

theorem reaches_trans {x y z : ℕ} (hxy : Reaches x y) (hyz : Reaches y z) :
    Reaches x z := by
  obtain ⟨a, rfl⟩ := hxy
  obtain ⟨b, hb⟩ := hyz
  exact ⟨b+a, by simpa [Function.iterate_add_apply] using hb⟩

theorem reaches_converges {x y : ℕ} (hxy : Reaches x y) (hy : Converges y) :
    Converges x := reaches_trans hxy hy

theorem converges_T {x : ℕ} (hx : Converges x) : Converges (T x) := by
  obtain ⟨k, hk⟩ := hx
  cases k with
  | zero =>
    change x=1 at hk
    subst x
    exact ⟨1, by decide⟩
  | succ k => exact ⟨k, by simpa [Function.iterate_succ_apply] using hk⟩

theorem converges_iterate (k : ℕ) {x : ℕ} (hx : Converges x) : Converges (T^[k] x) := by
  induction k with
  | zero => exact hx
  | succ k ih => simpa [Function.iterate_succ_apply'] using converges_T ih

theorem merges_converges {x y : ℕ} (hm : Merges x y) (hx : Converges x) : Converges y := by
  obtain ⟨z, ⟨k, hk⟩, hy⟩ := hm
  have hz : Converges z := hk ▸ converges_iterate k hx
  exact reaches_converges hy hz

namespace ParityPressure

/-- The least positive integer failing to reach 1, if one exists. -/
structure LeastCounterexample (m : ℕ) : Prop where
  positive : 0 < m
  avoids : ¬ Converges m
  below : ∀ z, 0 < z → z < m → Converges z

/-- Every positive predecessor of a state on this orbit is at least m. -/
theorem LeastCounterexample.le_of_common_state {m y z : ℕ} (least : LeastCounterexample m)
    (visit : Reaches m y) (pred : Reaches z y) (positive : 0 < z) : m ≤ z := by
  by_contra! smaller
  exact least.avoids (merges_converges ⟨y, pred, visit⟩ (least.below z positive smaller))

end ParityPressure

namespace ResiduePressure

/-- An inverse run of `h` odd steps gives an explicit positive predecessor. -/
private theorem shorter_root_or_bound (x y h : ℕ) (positive : 0 < y) (depth : 3^h ∣ y+1) :
    (∃ z, 0 < z ∧ z < x ∧ Reaches z y) ∨ 3^h*(x+1) ≤ 2^h*(y+1) := by
  obtain ⟨u, hu⟩ := depth
  have upos : 0 < u := by by_contra! zero; simp [show u = 0 by omega] at hu
  let z := gamma^[h] (u-1)
  have form : z+1 = 2^h*u := by simpa only [z, Nat.sub_add_cancel upos] using gamma_iter_add_one h (u-1)
  have last : T^[h] z = y := by
    have shift := rho_iter_add_one h (u-1)
    rw [Nat.sub_add_cancel upos, ← hu] at shift
    change T^[h] (gamma^[h] (u-1)) = _
    rw [run_complete]
    omega
  have zp : 0 < z := by
    cases h with
    | zero =>
      change z = y at last
      exact last.symm ▸ positive
    | succ h =>
      change 0 < gamma^[h+1] (u-1)
      rw [Function.iterate_succ_apply']
      unfold gamma
      omega
  by_cases smaller : z < x
  · exact Or.inl ⟨z, zp, smaller, h, last⟩
  right
  calc
    3^h*(x+1) ≤ 3^h*(z+1) := Nat.mul_le_mul_left _ (by omega)
    _ = 2^h*(y+1) := by rw [form, hu]; ring

/-- Every state of a least counterexample has the height forced by its ternary depth. -/
theorem least_height_at_depth {m y : ℕ} (least : ParityPressure.LeastCounterexample m)
    (visit : Reaches m y) (h : ℕ) (depth : 3^h ∣ y+1) :
    3^h*(m+1) ≤ 2^h*(y+1) := by
  obtain ⟨t,ht⟩ := visit
  have pos : 0 < y := ht ▸ iterate_pos t m least.positive
  rcases shorter_root_or_bound m y h pos depth with ⟨z,zpos,smaller,pred⟩ | bound
  · exact (smaller.not_ge (least.le_of_common_state ⟨t,ht⟩ pred zpos)).elim
  · exact bound

/-- At the bounded checkpoint, either a smaller positive root reaches it or
its height above the start is forced by its ternary depth. -/
theorem smaller_root_or_height_sharp (k x : ℕ) (depth : 3 ≤ k) (pos : 1 < x) :
    ∃ t ≤ 2*k+1, let y := T^[t] x
      (∃ z, 0 < z ∧ z < x ∧ Reaches z y) ∨
      (y%27 = 20 ∧ 3*(x+1) ≤ 2*(y+1)) ∨
      (6^k ∣ y+1 ∧ 3^k*(x+1) ≤ 2^k*(y+1)) := by
  obtain ⟨t,time,event⟩ := sharp_reduction_deadline k x depth pos
  let y := T^[t] x
  have positive : 0 < y := iterate_pos t x (by omega)
  refine ⟨t,time,?_⟩
  rcases event with down | residue | deep
  · exact Or.inl ⟨y,positive,down,reaches_refl y⟩
  · change y%27 = 20 at residue
    rcases shorter_root_or_bound x y 1 positive (by change 3 ∣ y+1; omega) with short | bound
    · exact Or.inl short
    · exact Or.inr (Or.inl ⟨residue,by simpa using bound⟩)
  · change 6^k ∣ y+1 at deep
    have divides : 3^k ∣ y+1 := (pow_dvd_pow_of_dvd (by decide : (3:ℕ) ∣ 6) k).trans deep
    rcases shorter_root_or_bound x y k positive divides with short | bound
    · exact Or.inl short
    · exact Or.inr (Or.inr ⟨deep,bound⟩)

/-- The smaller-root alternative is impossible on a least counterexample. -/
theorem least_counterexample_checkpoint_sharp {m : ℕ} (least : ParityPressure.LeastCounterexample m)
    (k : ℕ) (depth : 3 ≤ k) :
    ∃ t ≤ 2*k+1, let y := T^[t] m
      (y%27 = 20 ∧ 3*(m+1) ≤ 2*(y+1)) ∨
      (6^k ∣ y+1 ∧ 3^k*(m+1) ≤ 2^k*(y+1)) := by
  have notOne : m ≠ 1 := fun h => least.avoids (h ▸ reaches_refl m)
  have pos := least.positive
  obtain ⟨t,time,short | hit⟩ := smaller_root_or_height_sharp k m depth (by omega)
  · obtain ⟨z,zpos,smaller,pred⟩ := short
    exact (smaller.not_ge (least.le_of_common_state ⟨t,rfl⟩ pred zpos)).elim
  · exact ⟨t,time,hit⟩

end ResiduePressure
end Collatz
