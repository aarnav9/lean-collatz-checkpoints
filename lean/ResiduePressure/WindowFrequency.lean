module

public import ResiduePressure.EvenWindows

@[expose] public section

/-! Consecutive even inputs increase the visit frequency required on each
escaping positive orbit. All occurrences lie inside the first n inputs. -/

namespace Collatz.ResiduePressure

open EvenWindow Filter
open scoped Topology

/-- One unit at the second even input and at each even from the fourth onward. -/
noncomputable def evenReward (n x : ℕ) : ℝ := run.occurrences n x

private theorem reward_nonneg (n x : ℕ) : 0 ≤ evenReward n x := Nat.cast_nonneg _

/-- Every finite segment pays the full run reward at the original exit cost. -/
theorem even_reward_pressure {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) (n x : ℕ) :
    2*(oddCount (itinerary n x) : ℝ) + evenReward n x ≤
      n + depthTargetVisits D n x + ((leastDepthSum D-2 : ℕ) : ℝ)*visits20 n x +
        (leastDepthSum D-1 : ℕ) := by
  have h := run.pressure nonempty depths n x
  simp only [scale,one_mul] at h
  unfold evenReward
  exact_mod_cast h

/-- Transfer the parity floor to a real-valued count, allowing a vanishing
normalized error. This applies equally to the weighted and sparse-exit counts. -/
private theorem frequency_of_budget {x : ℕ} (hx : 0 < x)
    (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (count err : ℕ → ℝ) (M : ℕ) (cap : ∀ n, count n ≤ M*n)
    (budget : ∀ n, 2*(oddCount (itinerary n x) : ℝ) ≤ n + count n + err n)
    (vanish : Tendsto (fun n : ℕ => err n/n) atTop (𝓝 0)) :
    2*ParityFrequency.critical-1 ≤ liminf (fun n : ℕ => count n/n) atTop := by
  have floor (b : ℝ) (hb : b < 2*ParityFrequency.critical-1) :
      ∀ᶠ n : ℕ in atTop, b ≤ count n/n := by
    obtain ⟨p,below,above⟩ := exists_between (show (b+1)/2 < ParityFrequency.critical by linarith)
    filter_upwards [ParityFrequency.escaping_odd_floor hx escape above,
      vanish.eventually_lt_const (show 0 < 2*p-1-b by linarith),
      Ici_mem_atTop (1 : ℕ)] with n odd trim hn
    change 1 ≤ n at hn
    have pos : (0 : ℝ) < n := by exact_mod_cast hn
    have norm := div_le_div_of_nonneg_right (budget n) pos.le
    simp only [add_div, mul_div_assoc, div_self pos.ne'] at norm
    unfold ParityFrequency.oddFraction at odd
    linarith
  have upper (n : ℕ) : count n/n ≤ M := by
    cases n with
    | zero => simp
    | succ n => exact (div_le_iff₀ (by positivity)).2 (cap (n+1))
  exact (le_liminf_iff' (isCoboundedUnder_ge_of_le atTop upper)
    ⟨_, floor _ (sub_one_lt _)⟩).2 floor

/-- Every escaping positive orbit obeys the window-corrected weighted floor,
whether or not the exit class or either even pattern has a limiting frequency. -/
theorem even_window_weighted_liminf {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) {x : ℕ} (hx : 0 < x)
    (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop) :
    2*ParityFrequency.critical-1 ≤ liminf (fun n : ℕ =>
      ((depthTargetVisits D n x : ℝ) + ((leastDepthSum D-2 : ℕ) : ℝ)*visits20 n x -
        evenReward n x)/n) atTop := by
  classical
  let w := leastDepthSum D-2
  let C : ℝ := (leastDepthSum D-1 : ℕ)
  apply frequency_of_budget hx escape _ (fun _ => C) (1+w)
  · intro n
    have h₁ : (depthTargetVisits D n x : ℝ) ≤ n := by exact_mod_cast visits_le (· ∈ depthTarget D) n x
    have h₂ : (visits20 n x : ℝ) ≤ n := by exact_mod_cast visits_le (fun y => y%27 = 20) n x
    have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) w)
    change _ ≤ ((1+w : ℕ) : ℝ)*n
    push_cast
    dsimp only [w] at *
    linarith [reward_nonneg n x]
  · intro n
    dsimp only [C]
    linarith [even_reward_pressure nonempty depths n x]
  · exact tendsto_const_div_atTop_nhds_zero_nat C

/-- With a sparse exit class the corrected floor holds for every nonempty
family of nonnegative exponents, including pairs outside the deadline range. -/
theorem even_window_sparse_liminf {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    {x : ℕ} (hx : 0 < x) (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (visits20 n x : ℝ)/n) atTop (𝓝 0)) :
    2*ParityFrequency.critical-1 ≤ liminf (fun n : ℕ =>
      ((depthTargetVisits D n x : ℝ)-evenReward n x)/n) atTop := by
  classical
  obtain ⟨p,hp⟩ := nonempty
  let q : ℕ × ℕ := (max 1 p.1, max 3 p.2)
  let S : Set (ℕ × ℕ) := {q}
  have depths : ∀ z ∈ S, 1 ≤ z.1 ∧ 3 ≤ z.2 := by
    intro z hz
    obtain rfl : z = q := hz
    exact ⟨le_max_left _ _,le_max_left _ _⟩
  have sub : depthTarget S ⊆ depthTarget D := by
    rintro y ⟨z,hz,two,three⟩
    obtain rfl : z = q := hz
    exact ⟨p,hp,(le_max_right _ _).trans two,(le_max_right _ _).trans three⟩
  let w : ℝ := (leastDepthSum S-2 : ℕ)
  let C : ℝ := (leastDepthSum S-1 : ℕ)
  apply frequency_of_budget hx escape _ (fun n => w*visits20 n x+C) 1
  · intro n
    have h : (depthTargetVisits D n x : ℝ) ≤ n := by exact_mod_cast visits_le (· ∈ depthTarget D) n x
    simp only [Nat.cast_one,one_mul]
    linarith [reward_nonneg n x]
  · intro n
    have more : (depthTargetVisits S n x : ℝ) ≤ depthTargetVisits D n x := by
      exact_mod_cast (show depthTargetVisits S n x ≤ depthTargetVisits D n x by
        unfold depthTargetVisits
        rw [visits_card,visits_card]
        apply Finset.card_le_card
        intro t ht
        obtain ⟨range,hit⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨range,sub hit⟩)
    have finite := even_reward_pressure (Set.singleton_nonempty q) depths n x
    dsimp only [w,C]
    linarith
  · simpa only [add_div,mul_div_assoc,mul_zero,add_zero] using
      (sparse.const_mul w).add (tendsto_const_div_atTop_nhds_zero_nat C)

end Collatz.ResiduePressure
