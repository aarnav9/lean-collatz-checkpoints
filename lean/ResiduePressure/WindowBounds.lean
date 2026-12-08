module

public import ResiduePressure.EvenWindows

@[expose] public section

/-! Exact joint weights for overlapping pairs and triples of even inputs,
and a frequency bound on an individual escaping orbit. -/

namespace Collatz.ResiduePressure

open Branch EvenWindow

def fiveWord : ℕ → List Branch
  | 0 => []
  | k+1 => K :: K :: J :: J :: J :: fiveWord k

private theorem five_stats (k : ℕ) (j : Fin 4) :
    (fiveWord k).length = 5*k ∧ oddCount (fiveWord k) = 2*k ∧
    pair.count j (fiveWord k) = 2*k ∧ triple.count j (fiveWord k) = k := by
  induction k generalizing j with
  | zero => decide +revert
  | succ k ih =>
    obtain ⟨len,odds,pairs,triples⟩ := ih 3
    change (fiveWord k).length+1+1+1+1+1 = _ ∧ oddCount (fiveWord k)+1+1 = _ ∧
      0+(0+(0+(1+(1+pair.count 3 (fiveWord k))))) = _ ∧
      0+(0+(0+(0+(1+triple.count 3 (fiveWord k))))) = _
    omega

private theorem odd_image {x r : ℕ} (parity : x%2 = 1) (res : x%27 = r) :
    T x%27 = (14*(3*r+1))%27 := by
  have := two_mul_T_odd parity
  omega

private theorem even_image {x r : ℕ} (parity : x%2 = 0) (res : x%27 = r) :
    T x%27 = (14*r)%27 := by
  have := two_mul_T_even parity
  omega

private theorem misses_depth {D : Set (ℕ × ℕ)} (depths : ∀ p ∈ D, 3 ≤ p.2)
    {y r : ℕ} (res : y%27 = r) (miss : r ≠ 26) : y ∉ depthTarget D := by
  rintro ⟨p,hp,_,val⟩
  have pow3 : 27 ∣ y+1 := (Valuation.dvd_iff (p := 3) (n := 3) (by omega)).mpr
    ((depths p hp).trans val)
  omega

private theorem five_avoids {D : Set (ℕ × ℕ)} (depths : ∀ p ∈ D, 3 ≤ p.2)
    (k x : ℕ) (start : x%27 = 19) (path : Follows (fiveWord k) x) :
    visits20 (5*k) x = 0 ∧ depthTargetVisits D (5*k) x = 0 := by
  classical
  induction k generalizing x with
  | zero => simp [visits20,depthTargetVisits,visits]
  | succ k ih =>
    obtain ⟨p₀,p₁,p₂,p₃,p₄,tail⟩ := path
    have r₁ : T x%27 = 2 := odd_image p₀ start
    have r₂ : T (T x)%27 = 17 := odd_image p₁ r₁
    have r₃ : T (T (T x))%27 = 22 := even_image p₂ r₂
    have r₄ : T (T (T (T x)))%27 = 11 := even_image p₃ r₃
    have r₅ : T (T (T (T (T x))))%27 = 19 := even_image p₄ r₄
    obtain ⟨exits,hits⟩ := ih _ r₅ tail
    have m₀ := misses_depth depths start (by decide)
    have m₁ := misses_depth depths r₁ (by decide)
    have m₂ := misses_depth depths r₂ (by decide)
    have m₃ := misses_depth depths r₃ (by decide)
    have m₄ := misses_depth depths r₄ (by decide)
    unfold visits20 depthTargetVisits at *
    rw [Nat.mul_succ]
    simp [visits, start,r₁,r₂,r₃,r₄,m₀,m₁,m₂,m₃,m₄,exits,hits]

/-- k laps of the word odd, odd, even, even, even in residue 19 avoid both
checkpoints, even for arbitrarily large positive starts. -/
theorem five_step_trace {D : Set (ℕ × ℕ)} (depths : ∀ p ∈ D, 3 ≤ p.2) (k N : ℕ) :
    ∃ x > N, itinerary (5*k) x = fiveWord k ∧ visits20 (5*k) x = 0 ∧
      depthTargetVisits D (5*k) x = 0 ∧ oddCount (fiveWord k) = 2*k := by
  obtain ⟨x,hx,res,path⟩ := ParityShift.realize_above 27 19 (by decide) (fiveWord k) N
  have stats := five_stats k 0
  have word := ParityShift.word_of_follows _ _ path
  rw [stats.1] at word
  exact ⟨x,hx,word,(five_avoids depths k x res path).1,(five_avoids depths k x res path).2,stats.2.1⟩

/-- The five-step trace has exactly two even pairs and one even triple per lap. -/
theorem five_step_witness {D : Set (ℕ × ℕ)} (depths : ∀ p ∈ D, 3 ≤ p.2) (k N : ℕ) :
    ∃ x > N, visits20 (5*k) x = 0 ∧ depthTargetVisits D (5*k) x = 0 ∧
      oddCount (itinerary (5*k) x) = 2*k ∧
      pair.occurrences (5*k) x = 2*k ∧ triple.occurrences (5*k) x = k := by
  obtain ⟨x,hx,word,exits,hits,odds⟩ := five_step_trace depths k N
  obtain ⟨_,_,pairs,triples⟩ := five_stats k 0
  exact ⟨x,hx,exits,hits,word ▸ odds, by rwa [occurrences,word], by rwa [occurrences,word]⟩

def WindowPressure (D : Set (ℕ × ℕ)) (a b u v C : ℝ) : Prop :=
  ∀ x > 0, ∀ n : ℕ, 2*(oddCount (itinerary n x) : ℝ) +
      a*pair.occurrences n x + b*triple.occurrences n x ≤
    n + u*depthTargetVisits D n x + v*visits20 n x + C

/-- A segment of any prescribed length can be entirely even and miss both
targets: prescribe even inputs above residue zero modulo 27. -/
theorem all_even_trace {D : Set (ℕ × ℕ)} (depths : ∀ p ∈ D, 3 ≤ p.2) (n N : ℕ) :
    ∃ x > N, itinerary n x = List.replicate n J ∧ visits20 n x = 0 ∧ depthTargetVisits D n x = 0 := by
  classical
  have counts (m y : ℕ) (res : y%27 = 0) (path : Follows (List.replicate m J) y) :
      visits20 m y = 0 ∧ depthTargetVisits D m y = 0 := by
    induction m generalizing y with
    | zero => simp [visits20,depthTargetVisits,visits]
    | succ m ih =>
      rw [List.replicate_succ] at path
      have next : T y%27 = 0 := even_image path.1 res
      obtain ⟨exit,hit⟩ := ih (T y) next path.2
      have miss := misses_depth depths res (by decide)
      unfold visits20 depthTargetVisits at *
      simp [visits,res,miss,exit,hit]
  obtain ⟨x,hx,res,path⟩ := ParityShift.realize_above 27 0 (by decide) (List.replicate n J) N
  exact ⟨x,hx,by simpa using ParityShift.word_of_follows _ _ path,counts n x res path⟩

/-- Exact feasible region: the original three coefficients are independently
necessary, and the two new nonnegative rewards must satisfy 2a+b ≤ 1. -/
theorem window_pressure_iff {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) (a b u v C : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    WindowPressure D a b u v C ↔ 2*a+b ≤ 1 ∧ 1 ≤ u ∧
      ((leastDepthSum D-2 : ℕ) : ℝ) ≤ v ∧ ((leastDepthSum D-1 : ℕ) : ℝ) ≤ C := by
  constructor
  · intro h
    have plain : UniformPressure D u v C := by
      intro x hx n
      have pairs := mul_nonneg ha (Nat.cast_nonneg (α := ℝ) (pair.occurrences n x))
      have triples := mul_nonneg hb (Nat.cast_nonneg (α := ℝ) (triple.occurrences n x))
      linarith [h x hx n]
    refine ⟨slope_le_of_uniform_offset (c := C) (fun k => ?_),
      (uniform_pressure_iff nonempty depths u v C).mp plain⟩
    obtain ⟨x,hx,exits,hits,odds,pairs,triples⟩ := five_step_witness (fun p hp => (depths p hp).2) k 0
    have bound := h x hx (5*k)
    rw [exits,hits,odds,pairs,triples] at bound
    push_cast at bound
    linarith
  · rintro ⟨mix,hu,hv,hC⟩ x _ n
    let Y : ℝ := n + depthTargetVisits D n x +
      ((leastDepthSum D-2 : ℕ) : ℝ)*visits20 n x + (leastDepthSum D-1 : ℕ)
    let room := Y - 2*(oddCount (itinerary n x) : ℝ)
    have pairs : (pair.occurrences n x : ℝ) ≤ 2*room := by
      have h : 2*(2*(oddCount (itinerary n x) : ℝ)) + pair.occurrences n x ≤ 2*Y := by
        dsimp only [Y]
        exact_mod_cast pair.pressure nonempty depths n x
      dsimp only [room]; linarith
    have triples : (triple.occurrences n x : ℝ) ≤ room := by
      have h : 2*(oddCount (itinerary n x) : ℝ) + triple.occurrences n x ≤ Y := by
        dsimp only [Y]
        have ht := triple.pressure nonempty depths n x
        simp only [scale,one_mul] at ht
        exact_mod_cast ht
      dsimp only [room]; linarith
    have roomPos := (Nat.cast_nonneg (α := ℝ) (triple.occurrences n x)).trans triples
    have gain : a*pair.occurrences n x + b*triple.occurrences n x ≤ room := calc
      _ ≤ a*(2*room) + b*room := add_le_add
        (mul_le_mul_of_nonneg_left pairs ha) (mul_le_mul_of_nonneg_left triples hb)
      _ = (2*a+b)*room := by ring
      _ ≤ 1*room := mul_le_mul_of_nonneg_right mix roomPos
      _ = room := one_mul _
    have e := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) (visits20 n x))
    have d := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) (depthTargetVisits D n x))
    dsimp only [room,Y] at gain
    linarith

end Collatz.ResiduePressure
