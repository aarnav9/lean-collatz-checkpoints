module

public import ResiduePressure.Frequency

@[expose] public section

/-! Descent or a visit to a union of binary and ternary valuation conditions. -/

namespace Collatz.ResiduePressure

/-- Each pair (a,b) admits the integers y with 2^a * 3^b dividing y+1. -/
def depthTarget (D : Set (ℕ × ℕ)) : Set ℕ :=
  {y | ∃ p ∈ D, p.1 ≤ padicValNat 2 (y+1) ∧ p.2 ≤ padicValNat 3 (y+1)}

theorem mem_depthTarget_iff {D : Set (ℕ × ℕ)} {y : ℕ} :
    y ∈ depthTarget D ↔ ∃ p ∈ D, 2^p.1 * 3^p.2 ∣ y+1 := by
  constructor
  · rintro ⟨p,hp,two,three⟩
    exact ⟨p,hp,((by decide : Nat.Coprime 2 3).pow _ _).mul_dvd_of_dvd_of_dvd
      ((Valuation.dvd_iff (by omega)).2 two) ((Valuation.dvd_iff (by omega)).2 three)⟩
  · rintro ⟨p,hp,divides⟩
    exact ⟨p,hp,(Valuation.dvd_iff (by omega)).1 ((dvd_mul_right _ _).trans divides),
      (Valuation.dvd_iff (by omega)).1 ((dvd_mul_left _ _).trans divides)⟩

noncomputable def leastDepthSum (D : Set (ℕ × ℕ)) : ℕ :=
  sInf ((fun p : ℕ × ℕ => p.1+p.2) '' D)

private theorem minimizingPair {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty) :
    ∃ p ∈ D, p.1+p.2 = leastDepthSum D :=
  Nat.sInf_mem (nonempty.image _)

/-- Divisibility by three excludes the early exit at time one. Every start with
the indicated binary depth then attains the deadline for the whole union. -/
theorem depth_target_equality_family {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) {x : ℕ} (hx : x%3 = 0)
    (binary : padicValNat 2 (x+1) = leastDepthSum D-1) :
    T^[leastDepthSum D+1] x%27 = 20 ∧ ∀ t ≤ leastDepthSum D,
      x ≤ T^[t] x ∧ T^[t] x%27 ≠ 20 ∧ T^[t] x ∉ depthTarget D := by
  obtain ⟨p,hp,sum⟩ := minimizingPair nonempty
  obtain ⟨ha,hb⟩ := depths p hp
  have ⟨exitAt,early⟩ := depth_witness (by omega : 3 ≤ leastDepthSum D-1) hx binary
  refine ⟨by rwa [show leastDepthSum D+1 = (leastDepthSum D-1)+2 by omega], ?_⟩
  intro t ht
  obtain ⟨above,miss,either⟩ := early t (by omega)
  refine ⟨above,miss,?_⟩
  rintro ⟨q,hq,two,three⟩
  have least : leastDepthSum D ≤ q.1+q.2 := Nat.sInf_le ⟨q,hq,rfl⟩
  have := (depths q hq).2
  omega

/-- For every opening depth r ≥ 3, the start 10^r−1 has the two witness properties. -/
private theorem decimalWitness (r : ℕ) (hr : 3 ≤ r) :
    let x := 10^r-1
    1 < x ∧ x%3 = 0 ∧ padicValNat 2 (x+1) = r := by
  have size : 10 ≤ 10^r := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ r))
  have ternary : 10^r ≡ 1 [MOD 3] := by simpa using (show 10 ≡ 1 [MOD 3] by decide).pow r
  change 10^r%3 = 1 at ternary
  have odd : 5^r ≡ 1 [MOD 2] := by simpa using (show 5 ≡ 1 [MOD 2] by decide).pow r
  change 5^r%2 = 1 at odd
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 10^r), show (10:ℕ) = 2*5 by decide, mul_pow,
    Valuation.mul (by positivity) (by positivity), Valuation.prime_pow,
    Valuation.zero_of_not_dvd (by omega : ¬ 2 ∣ 5^r), Nat.add_zero]

/-- The single residue class of 10^(d−1)−1 modulo 3·2^d attains the
deadline for every family with the same least depth sum d. -/
theorem depth_target_progression {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) {x : ℕ}
    (residue : x ≡ 10^(leastDepthSum D-1)-1 [MOD 3*2^(leastDepthSum D)]) :
    T^[leastDepthSum D+1] x%27 = 20 ∧ ∀ t ≤ leastDepthSum D,
      x ≤ T^[t] x ∧ T^[t] x%27 ≠ 20 ∧ T^[t] x ∉ depthTarget D := by
  obtain ⟨p,hp,sum⟩ := minimizingPair nonempty
  obtain ⟨ha,hb⟩ := depths p hp
  let r := leastDepthSum D-1
  let seed := 10^r-1
  have succ : r+1 = leastDepthSum D := by dsimp [r]; omega
  obtain ⟨_,seedThree,seedTwo⟩ := decimalWitness r (by omega)
  have modThree : x ≡ seed [MOD 3] := residue.of_dvd (dvd_mul_right _ _)
  have shifted : x+1 ≡ seed+1 [MOD 2^(r+1)] := by
    rw [succ]
    exact (residue.of_dvd (dvd_mul_left _ _)).add_right 1
  have same (j : ℕ) (hj : j ≤ r+1) :
      j ≤ padicValNat 2 (x+1) ↔ j ≤ padicValNat 2 (seed+1) := by
    rw [← Valuation.dvd_iff (by omega), ← Valuation.dvd_iff (by omega)]
    exact shifted.dvd_iff (Nat.pow_dvd_pow 2 hj)
  change padicValNat 2 (seed+1) = r at seedTwo
  have low := (same r (by omega)).2 seedTwo.ge
  have high := mt (same (r+1) le_rfl).1 (by omega)
  change x%3 = seed%3 at modThree
  exact depth_target_equality_family nonempty depths (modThree.trans seedThree) (by omega)

/-- The least uniform deadline is one plus the least sum in the family. The
family may be infinite. The time counts a strict drop or membership of either
checkpoint, including at time zero. -/
theorem depth_target_deadline_iff {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) (h : ℕ) :
    (∀ x > 1, ∃ t ≤ h, T^[t] x < x ∨ T^[t] x%27 = 20 ∨ T^[t] x ∈ depthTarget D) ↔
      leastDepthSum D+1 ≤ h := by
  obtain ⟨p,hp,sum⟩ := minimizingPair nonempty
  obtain ⟨ha,hb⟩ := depths p hp
  constructor
  · intro all
    obtain ⟨pos,ternary,binary⟩ := decimalWitness (leastDepthSum D-1) (by omega)
    have ⟨_,early⟩ := depth_target_equality_family nonempty depths ternary binary
    obtain ⟨t,time,hit⟩ := all _ pos
    by_contra! short
    obtain ⟨above,miss,shallow⟩ := early t (by omega)
    rcases hit with drop | exitAt | deep
    · omega
    · exact miss exitAt
    · exact shallow deep
  · intro long x pos
    obtain ⟨t,time,drop | exitAt | pair⟩ := depth_deadline p.1 p.2 x ha hb pos
    · exact ⟨t, by omega, Or.inl drop⟩
    · exact ⟨t, by omega, Or.inr (Or.inl exitAt)⟩
    · exact ⟨t, by omega, Or.inr (Or.inr ⟨p,hp,pair⟩)⟩

/-- Count visits to a possibly infinite union. -/
noncomputable def depthTargetVisits (D : Set (ℕ × ℕ)) (n x : ℕ) : ℕ := by
  classical exact visits (· ∈ depthTarget D) n x

theorem depth_target_pressure {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) (n x : ℕ) :
    2*oddCount (itinerary n x) ≤ n + depthTargetVisits D n x +
      (leastDepthSum D-2)*visits20 n x + (leastDepthSum D-1) := by
  classical
  obtain ⟨p,hp,sum⟩ := minimizingPair nonempty
  obtain ⟨ha,hb⟩ := depths p hp
  have count := parity_pressure_of_contains (· ∈ depthTarget D)
    (fun _ two three => ⟨p,hp,two,three⟩) n x
  have cost : depthLoss p.1 p.2 = leastDepthSum D-4 := by unfold depthLoss; omega
  unfold depthTargetVisits
  rw [cost, show leastDepthSum D-4+2 = leastDepthSum D-2 by omega] at count
  omega

open Filter in
open scoped Topology in
theorem depth_target_frequency {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty) {x : ℕ} (hx : 0 < x)
    (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (visits20 n x : ℝ)/n) atTop (𝓝 0))
    {b : ℝ} (hb : b < 2*ParityFrequency.critical-1) :
    ∀ᶠ n : ℕ in atTop, b ≤ (depthTargetVisits D n x : ℝ)/n := by
  classical
  obtain ⟨p,hp⟩ := nonempty
  exact ParityFrequency.frequency_of_contains (· ∈ depthTarget D)
    (fun _ two three => ⟨p,hp,two,three⟩)
    (fun _ lower => ParityFrequency.escaping_odd_floor hx escape lower) sparse hb

/-- Corollary 4.1. Minimality excludes descent. The ternary depth at the
checkpoint then gives the height bound for the branch that is visited. -/
theorem least_counterexample_depth_target {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) {m : ℕ} (least : ParityPressure.LeastCounterexample m) :
    ∃ t ≤ leastDepthSum D+1, let y := T^[t] m
      (y%27 = 20 ∧ 3*(m+1) ≤ 2*(y+1)) ∨
      ∃ p ∈ D, 2^p.1 * 3^p.2 ∣ y+1 ∧ 3^p.2*(m+1) ≤ 2^p.2*(y+1) := by
  have pos := least.positive
  have ne : m ≠ 1 := fun h => least.avoids (h ▸ reaches_refl m)
  obtain ⟨t,time,hit⟩ := ((depth_target_deadline_iff nonempty depths _).2 le_rfl) m (by omega)
  let y := T^[t] m
  have visit : Reaches m y := ⟨t,rfl⟩
  refine ⟨t,time,?_⟩
  rcases hit with down | exitAt | target
  · exact (down.not_ge (least.le_of_common_state visit (reaches_refl y) (iterate_pos t m pos))).elim
  · change y%27 = 20 at exitAt
    have three : 3^1 ∣ y+1 := by change 3 ∣ y+1; omega
    exact Or.inl ⟨exitAt, by simpa using least_height_at_depth least visit 1 three⟩
  · obtain ⟨p,hp,divides⟩ := mem_depthTarget_iff.mp target
    exact Or.inr ⟨p,hp,divides,least_height_at_depth least visit p.2
      ((dvd_mul_left _ _).trans divides)⟩

open Filter
open scoped Topology

private theorem count_liminf (count : ℕ → ℕ) {M : ℕ} (bound : ∀ n, count n ≤ M*n) {c : ℝ}
    (floor : ∀ b < c, ∀ᶠ n : ℕ in atTop, b ≤ (count n : ℝ)/n) :
    c ≤ liminf (fun n : ℕ => (count n : ℝ)/n) atTop := by
  have nonneg (n : ℕ) : (0 : ℝ) ≤ (count n : ℝ)/n :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine (le_liminf_iff' (isCoboundedUnder_ge_of_le atTop (x := (M : ℝ)) ?_)
    ⟨0, show ∀ᶠ n : ℕ in atTop, 0 ≤ (count n : ℝ)/n from Eventually.of_forall nonneg⟩).2 floor
  intro n
  cases n with
  | zero => simp
  | succ n =>
    exact (div_le_iff₀ (by positivity)).2 (by exact_mod_cast bound (n+1))

/-- Theorem 3.1 in the paper's liminf notation. -/
theorem depth_target_liminf {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty) {x : ℕ} (hx : 0 < x)
    (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (visits20 n x : ℝ)/n) atTop (𝓝 0)) :
    2*ParityFrequency.critical-1 ≤ liminf (fun n : ℕ => (depthTargetVisits D n x : ℝ)/n) atTop := by
  classical
  apply count_liminf (M := 1)
  · intro n
    simpa [depthTargetVisits] using visits_le (· ∈ depthTarget D) n x
  · exact fun _ hb => depth_target_frequency nonempty hx escape sparse hb

/-- Before imposing sparsity of the exit class, each visit to it has weight d−2. -/
theorem depth_target_weighted_liminf {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) {x : ℕ} (hx : 0 < x)
    (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop) :
    2*ParityFrequency.critical-1 ≤ liminf (fun n : ℕ =>
      ((depthTargetVisits D n x + (leastDepthSum D-2)*visits20 n x : ℕ) : ℝ)/n) atTop := by
  classical
  let w := leastDepthSum D-2
  let count (n : ℕ) := depthTargetVisits D n x + w*visits20 n x
  change _ ≤ liminf (fun n : ℕ => (count n : ℝ)/n) atTop
  apply count_liminf (M := 1+w)
  · intro n
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (visits_le (· ∈ depthTarget D) n x)
      (Nat.mul_le_mul_left w (visits_le _ n x))
  · intro b hb
    obtain ⟨p,below,above⟩ := exists_between (show (b+1)/2 < ParityFrequency.critical by linarith)
    let loss : ℝ := (leastDepthSum D-1 : ℕ)
    have small := (tendsto_const_div_atTop_nhds_zero_nat loss).eventually_lt_const
      (show 0 < 2*p-1-b by linarith)
    filter_upwards [ParityFrequency.escaping_odd_floor hx escape above, small,
      Ici_mem_atTop (1 : ℕ)] with n odd trim hn
    change 1 ≤ n at hn
    have pos : (0 : ℝ) < n := by exact_mod_cast hn
    have cap : 2*(oddCount (itinerary n x) : ℝ) ≤ n+(count n : ℝ)+loss := by
      dsimp [count,w,loss]
      exact_mod_cast (show 2*oddCount (itinerary n x) ≤ n+
        (depthTargetVisits D n x+(leastDepthSum D-2)*visits20 n x)+(leastDepthSum D-1) by
          have := depth_target_pressure nonempty depths n x; omega)
    have norm := div_le_div_of_nonneg_right cap pos.le
    simp only [add_div, mul_div_assoc, div_self pos.ne'] at norm
    unfold ParityFrequency.oddFraction at odd
    linarith

end Collatz.ResiduePressure
