module

public import ResiduePressure.RunCounts

@[expose] public section

/-! Sharp uniform pressure for valuation targets. The witnesses below have
arbitrarily large positive starts and count inputs before each shortcut. -/

namespace Collatz.ResiduePressure

private theorem leastDepthSum_ge_four {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) : 4 ≤ leastDepthSum D := by
  obtain ⟨p,hp,sum⟩ : leastDepthSum D ∈ (fun p : ℕ × ℕ => p.1+p.2) '' D :=
    Nat.sInf_mem (nonempty.image _)
  obtain ⟨ha,hb⟩ := depths p hp
  change p.1+p.2 = leastDepthSum D at sum
  omega

private theorem repeated_counts (D : Set (ℕ × ℕ)) (depths : ∀ p ∈ D, 3 ≤ p.2)
    (r first k N : ℕ) (hr : 3 ≤ r) (hf : 3 ≤ first) (miss : runVisits D r 0 = 0) :
    ∃ x > N, ∃ n, visits20 n x = k ∧ depthTargetVisits D n x = runVisits D first 0 ∧
      2 * oddCount (itinerary n x) = n + first + k*(r-1) := by
  let rs := List.replicate k r
  have long : ∀ t ∈ rs, 3 ≤ t := fun t ht => (List.eq_of_mem_replicate ht) ▸ hr
  obtain ⟨x,hx,word,exits,hits⟩ := schedule_witness D depths first rs hf long N
  refine ⟨x,hx,(runSchedule (first::rs)).length, by simpa [rs] using exits, ?_, ?_⟩
  · simpa [rs, List.map_replicate, miss] using hits
  · rw [word]
    exact repeated_schedule_excess r first k (by omega)

/-- At exactly k exit visits and zero valuation-target visits, the full upper
bound is attained, for every target family with these depth hypotheses. -/
theorem zero_target_frontier {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) (k N : ℕ) :
    ∃ x > N, ∃ n, visits20 n x = k ∧ depthTargetVisits D n x = 0 ∧
      2 * oddCount (itinerary n x) = n + (leastDepthSum D-2)*k + (leastDepthSum D-1) := by
  let d := leastDepthSum D
  have hd : 4 ≤ d := leastDepthSum_ge_four nonempty depths
  have miss : runVisits D (d-1) 0 = 0 := runVisits_below (by change d-1 < d; omega)
  obtain ⟨x,hx,n,exits,hits,excess⟩ := repeated_counts D (fun p hp => (depths p hp).2)
    (d-1) (d-1) k N (by omega) (by omega) miss
  refine ⟨x,hx,n,exits,hits.trans miss,?_⟩
  change 2 * oddCount (itinerary n x) = n + (d-2)*k + (d-1)
  rwa [show d-1-1 = d-2 by omega, Nat.mul_comm k, Nat.add_right_comm] at excess

/-- For one pair, both visit counts are freely prescribed. At h deep visits
and k exits the excess is exactly h+(a+b−2)k+a+b−1. -/
theorem singleton_pressure_frontier (a b : ℕ) (ha : 1 ≤ a) (hb : 3 ≤ b) (h k N : ℕ) :
    ∃ x > N, ∃ n, visits20 n x = k ∧ depthTargetVisits {(a,b)} n x = h ∧
      2 * oddCount (itinerary n x) = n + h + (a+b-2)*k + (a+b-1) := by
  let r := a+b-1
  have hr : 3 ≤ r := by dsimp [r]; omega
  have depth : ∀ p ∈ ({(a,b)} : Set (ℕ × ℕ)), 3 ≤ p.2 := by simpa using hb
  have base : runVisits {(a,b)} r 0 = 0 := by
    rw [singleton_runVisits _ _ _ (by dsimp [r]; omega)]
    dsimp [r]; omega
  have headCount : runVisits {(a,b)} (r+h) 0 = h := by
    rw [singleton_runVisits _ _ _ (by dsimp [r]; omega)]
    dsimp [r]; omega
  obtain ⟨x,hx,n,exits,hits,excess⟩ := repeated_counts {(a,b)} depth r (r+h) k N
    hr (by omega) base
  refine ⟨x,hx,n,exits,hits.trans headCount,?_⟩
  rw [show r-1 = a+b-2 by dsimp [r]; omega, Nat.mul_comm k] at excess
  dsimp [r] at excess
  omega

/-- All n inputs are odd and meet the same allowed pair, at any prescribed length. -/
private theorem deep_stretch {D : Set (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ D) (hb : 3 ≤ p.2) (n : ℕ) :
    ∃ x > 0, oddCount (itinerary n x) = n ∧ visits20 n x = 0 ∧ depthTargetVisits D n x = n := by
  classical
  let x := 2^(n+p.1) * 3^p.2 * 2 - 1
  have pos : 0 < 2^(n+p.1) * 3^p.2 := by positivity
  have shift : x+1 = 2^(n+p.1) * 3^p.2 * 2 := by dsimp [x]; omega
  have v2 : n+p.1 ≤ padicValNat 2 (x+1) := (Valuation.dvd_iff (by omega)).mp (by
    rw [shift]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) 2)
  have v3 : p.2 ≤ padicValNat 3 (x+1) := (Valuation.dvd_iff (by omega)).mp (by
    rw [shift]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) 2)
  have path := (follows_replicate_K n x).mpr fun i hi => (maximal_run_valuation x).1 i (by omega)
  have word := ParityShift.word_of_follows _ _ path
  simp only [List.length_replicate] at word
  have allHits (t : ℕ) (ht : t < n) : T^[t] x ∈ depthTarget D ∧ T^[t] x%27 ≠ 20 := by
    obtain ⟨two,three⟩ := valuations_during_maximal_run x t (by omega)
    have pow3 : 27 ∣ T^[t] x+1 :=
      (Valuation.dvd_iff (p := 3) (n := 3) (by omega)).mpr (by omega)
    exact ⟨⟨p,hp,by omega,by omega⟩,by omega⟩
  refine ⟨x, by dsimp [x]; omega, by rw [word,oddCount_replicate_K], ?_, ?_⟩
  · rw [visits20, visits_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun t ht => (allHits t (Finset.mem_range.mp ht)).2
  · unfold depthTargetVisits
    rw [visits_card, Finset.filter_true_of_mem (fun t ht => (allHits t (Finset.mem_range.mp ht)).1),
      Finset.card_range]

/-- A bound on the excess of odd inputs, with arbitrary real weights and offset. -/
def UniformPressure (D : Set (ℕ × ℕ)) (u v C : ℝ) : Prop :=
  ∀ x > 0, ∀ n : ℕ, 2*(oddCount (itinerary n x) : ℝ) ≤
    n + u * depthTargetVisits D n x + v * visits20 n x + C

theorem slope_le_of_uniform_offset {a b c : ℝ} (h : ∀ k : ℕ, k*a ≤ k*b + c) : a ≤ b := by
  by_contra! less
  obtain ⟨k,hk⟩ := exists_nat_gt (c/(a-b))
  have strict := (div_lt_iff₀ (sub_pos.mpr less)).mp hk
  linarith [h k]

/-- The complete region of real coefficients for uniform finite-segment bounds. -/
theorem uniform_pressure_iff {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) (u v C : ℝ) :
    UniformPressure D u v C ↔
      1 ≤ u ∧ ((leastDepthSum D-2 : ℕ) : ℝ) ≤ v ∧ ((leastDepthSum D-1 : ℕ) : ℝ) ≤ C := by
  let d := leastDepthSum D
  constructor
  · intro bound
    have exitLine (k : ℕ) : ((d-2 : ℕ) : ℝ)*k + (d-1 : ℕ) ≤ v*k+C := by
      obtain ⟨x,hx,n,exits,miss,eq⟩ := zero_target_frontier nonempty depths k 0
      have b := bound x hx n
      rw [exits,miss] at b
      have e : 2*(oddCount (itinerary n x) : ℝ) =
          (n : ℝ) + (d-2 : ℕ)*(k : ℝ) + (d-1 : ℕ) := by exact_mod_cast eq
      push_cast at b
      linarith
    refine ⟨slope_le_of_uniform_offset (c := C) (fun k => ?_),
      slope_le_of_uniform_offset (c := C - (d-1 : ℕ)) (fun k => by linarith [exitLine k]), ?_⟩
    · obtain ⟨p,hp⟩ := nonempty
      obtain ⟨x,hx,odds,exits,hits⟩ := deep_stretch hp (depths p hp).2 k
      have b := bound x hx k
      rw [odds,exits,hits] at b
      push_cast at b
      linarith
    · simpa using exitLine 0
  · rintro ⟨hu,hv,hC⟩ x _ n
    have cap : 2*(oddCount (itinerary n x) : ℝ) ≤ (n : ℝ) + depthTargetVisits D n x +
        ((d-2 : ℕ) : ℝ)*visits20 n x + (d-1 : ℕ) := by
      exact_mod_cast depth_target_pressure nonempty depths n x
    have e := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) (visits20 n x))
    have b := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) (depthTargetVisits D n x))
    linarith

end Collatz.ResiduePressure
