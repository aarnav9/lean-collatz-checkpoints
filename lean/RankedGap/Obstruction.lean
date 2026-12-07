module

public import RankedGap

@[expose] public section

/-! Nested target-avoiding inverse paths can rule out every finite ranked-gap certificate. -/

namespace Collatz.RankedGap

private theorem rank_along_avoiding {S : Set ℕ} {R : ℕ}
    (c : Certificate S R) {n x : ℕ} (hx : 0 < x)
    (miss : ∀ j < n, T^[j] x ∉ S) : c.rank (T^[n] x) ≤ c.rank x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have pos := iterate_pos n x hx
    have live : 0 < c.rank (T^[n] x) := by
      by_contra! hz
      exact miss n (by omega) ((c.rank_zero_iff _ pos).mp (by omega))
    have prev := ih fun j hj => miss j (by omega)
    rw [Function.iterate_succ_apply']
    rcases c.step _ pos live with drop | ⟨same,_⟩ <;> omega

/-- A nested inverse path with unbounded time in excess of the first stage
budget rules out every finite ranked-gap certificate for the target. -/
theorem no_finite_rank_of_nested_paths (S : Set ℕ) (start clock : ℕ → ℕ)
    (pos : ∀ n, 0 < start n)
    (avoid : ∀ n j, j ≤ clock n → T^[j] (start n) ∉ S)
    (link : ∀ n, ∃ d, T^[d] (start (n+1)) = start n ∧ clock (n+1) = clock n+d)
    (surplus : ∀ i A, ∃ k, budget (start (i+k)) + A < clock (i+k))
    (R : ℕ) : ¬ Nonempty (Certificate S R) := by
  classical
  rintro ⟨c⟩
  have segments (i k : ℕ) :
      ∃ d, T^[d] (start (i+k)) = start i ∧ clock (i+k) = clock i+d := by
    induction k with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨e, he, newTime⟩ := link (i+k)
      obtain ⟨d, hd, oldTime⟩ := ih
      refine ⟨d+e, ?_, ?_⟩
      · rw [Nat.add_succ, Function.iterate_add_apply, he, hd]
      · rw [Nat.add_succ, newTime, oldTime, Nat.add_assoc]
  let deficit (j : ℕ) := R - c.rank (start j)
  have seen : ∃ v, ∃ j, deficit j = v := ⟨_,0,rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec seen
  have maximal (j : ℕ) : c.rank (start j) ≤ c.rank (start i) := by
    have h := Nat.find_min' seen (show ∃ k, deficit k = deficit j from ⟨j,rfl⟩)
    rw [← hi] at h
    dsimp [deficit] at h
    have := c.rank_le (start i)
    have := c.rank_le (start j)
    omega
  obtain ⟨k, long⟩ := surplus i (clock i)
  obtain ⟨d, endPoint, duration⟩ := segments i k
  have live : 0 < c.rank (start (i+k)) := by
    by_contra! hz
    have h := (c.rank_zero_iff _ (pos (i+k))).mp (by omega)
    exact avoid (i+k) 0 (Nat.zero_le _) (by simpa using h)
  obtain ⟨j, short, drop⟩ := c.drop_within_budget (pos (i+k)) live
  have jd : j ≤ d := by omega
  have rest : ∀ l < d-j, T^[l] (T^[j] (start (i+k))) ∉ S := by
    intro l hl
    rw [← Function.iterate_add_apply]
    exact avoid _ _ (by omega)
  have tail := rank_along_avoiding c (iterate_pos j _ (pos (i+k))) rest
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel jd, endPoint] at tail
  have high := maximal (i+k)
  omega

end Collatz.RankedGap
