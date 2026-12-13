module

public import MergerProofs.ClockEmbedding

@[expose] public section

/-!
# Counting inverse orbits among exact-clock visitors

For a positive target prime to three, compare its full inverse orbit with
the part in a prescribed dyadic progression. The size scale and exact
clock shift are uniform in the targets, observation times and cutoff.
-/

namespace Collatz.CheckpointInverseTree

/-- Positive starts up to and including `X` with the indicated property. -/
noncomputable def startsUpTo (P : ℕ → Prop) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter P

private theorem mem_startsUpTo {P : ℕ → Prop} {X n : ℕ} :
    n ∈ startsUpTo P X ↔ 0 < n ∧ n ≤ X ∧ P n := by
  classical
  simp only [startsUpTo, Finset.mem_filter, Finset.mem_Icc]
  tauto

private theorem startsUpTo_mono {P Q : ℕ → Prop} {X Y : ℕ} (h : X ≤ Y)
    (sub : ∀ n, P n → Q n) : startsUpTo P X ⊆ startsUpTo Q Y := by
  intro n mem
  obtain ⟨pos, small, pred⟩ := mem_startsUpTo.mp mem
  exact mem_startsUpTo.mpr ⟨pos, small.trans h, sub n pred⟩

private theorem reaches_unit {n : ℕ} (pos : 0 < n) : ∃ a, ¬3 ∣ a ∧ Reaches n a := by
  obtain ⟨i, w, ⟨q,hq⟩, split⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  have := two_mul_T_odd (x := w) (by omega)
  exact ⟨T w, by omega, i+1, by rw [Function.iterate_succ_apply', split, halve_to_target]⟩

/-- For each prescribed finite schedule of feasible checkpoint mergers,
convergence of its positive realizations is equivalent to global convergence. -/
theorem convergence_iff_on_checkpoint_itineraries {m : ℕ} (r v k : Fin m → ℕ)
    (hr : ∀ i, 2 ≤ r i) (hv : ∀ i, 1 ≤ v i)
    (feasible : ∀ i, minExcess (r i) (v i) (hr i) ≤ k i) :
    ∃ S : ℕ, ∀ L ≥ S, ∀ (d : ℕ) (w : Fin d → Fin m),
      (∀ n > 0, Converges n) ↔ ∀ z > 0,
        (∀ i : Fin d, let c := w i
          SmallerVisitor (r c) (v c) (r c+k c) (T^[L*i.val] z)) → Converges z := by
  obtain ⟨S, _, schedules⟩ := (checkpoint_itineraries_iff_feasible r v k hr hv).mp feasible
  refine ⟨S, fun L late d w => ⟨fun all z zp _ => all z zp, fun onSchedule n np => ?_⟩⟩
  obtain ⟨_, _, realize⟩ := schedules L late
  obtain ⟨a, unit, fromN⟩ := reaches_unit np
  obtain ⟨z, zu, _, hit, pattern⟩ := realize d w a unit
  exact merges_converges ⟨a, ⟨L*d, hit⟩, fromN⟩ (onSchedule z (by omega) pattern)

private theorem OrbitEmbedding.count_le {C : ℕ → Prop} {L : ℕ} (E : OrbitEmbedding C L)
    {P Q : ℕ → Prop} (copy : ∀ n, P n.val → Q (E.start n)) (X : ℕ) :
    (startsUpTo P X).card ≤ (startsUpTo (fun z => C z ∧ Q z) (E.scale*X)).card := by
  let f (i : ↥(startsUpTo P X)) : ↥(startsUpTo (fun z => C z ∧ Q z) (E.scale*X)) := by
    obtain ⟨pos, small, pred⟩ := mem_startsUpTo.mp i.property
    let n : {n : ℕ // 0 < n} := ⟨i.val, pos⟩
    exact ⟨E.start n, mem_startsUpTo.mpr ⟨E.positive n,
      (E.size n).trans (Nat.mul_le_mul_left _ small), E.mem n, copy n pred⟩⟩
  have inj : Function.Injective f := by
    intro i q eqn
    have vals := congrArg Subtype.val eqn
    change E.start ⟨i.val, _⟩ = E.start ⟨q.val, _⟩ at vals
    exact Subtype.ext (congrArg (fun n : {n : ℕ // 0 < n} => n.val) (E.start.injective vals))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

/-- One injection transfers every observation of a ternary unit at every
prescribed time, including time-dependent sets of targets. -/
theorem OrbitEmbedding.count_at_times {C : ℕ → Prop} {L : ℕ} (E : OrbitEmbedding C L)
    (W : ℕ → ℕ → Prop) (units : ∀ t a, W t a → ¬3 ∣ a) (X : ℕ) :
    (startsUpTo (fun n => ∃ t, W t (T^[t] n)) X).card ≤
      (startsUpTo (fun z => C z ∧ ∃ t, W t (T^[L+t] z)) (E.scale*X)).card := by
  apply E.count_le
  rintro n ⟨t, visit⟩
  exact ⟨t, (E.at_time n t (units _ _ visit)).symm ▸ visit⟩

/-- Every property preserved by merging has at least as many representatives
in the progression after one fixed linear change of cutoff. -/
theorem OrbitEmbedding.count_invariant {C : ℕ → Prop} {L : ℕ} (E : OrbitEmbedding C L)
    {P : ℕ → Prop} (stable : ∀ x y, Merges x y → P x → P y) (X : ℕ) :
    (startsUpTo P X).card ≤ (startsUpTo (fun z => C z ∧ P z) (E.scale*X)).card := by
  apply E.count_le
  intro n pred
  obtain ⟨a, unit, t, hit⟩ := reaches_unit n.property
  have copied := E.at_time n t (hit ▸ unit)
  exact stable _ _ ⟨a, ⟨t,hit⟩, L+t, copied.trans hit⟩ pred

/-- Any set of arrival times translates by the same fixed shift. The cutoff
scale is the only loss and is independent of target, time set and cutoff. -/
theorem dyadic_basin_count_at_times (b j : ℕ) :
    ∃ S : ℕ, ∀ s ≥ S, ∃ A > 0, ∀ a : ℕ, ¬3 ∣ a → ∀ (X : ℕ) (I : Set ℕ),
      (startsUpTo (fun n => ∃ t ∈ I, T^[t] n = a) X).card ≤
        (startsUpTo (fun z => InDyadicClass b j z ∧ ∃ t ∈ I, T^[(j+s)+t] z = a) (A*X)).card := by
  obtain ⟨S, embeddings⟩ := dyadic_orbit_embedding b j
  refine ⟨S, fun s hs => ?_⟩
  obtain ⟨E⟩ := embeddings s hs
  exact ⟨E.scale, E.scale_pos, fun a unit X I =>
    E.count_at_times (fun t y => t ∈ I ∧ y=a) (fun _ _ h => h.2 ▸ unit) X⟩

private theorem dyadic_basin_count (b j : ℕ) :
    ∃ A > 0, ∀ a : ℕ, ¬3 ∣ a → ∀ X : ℕ,
      (startsUpTo (fun n => Reaches n a) X).card ≤
        (startsUpTo (fun z => InDyadicClass b j z ∧ Reaches z a) (A*X)).card := by
  obtain ⟨S, shifts⟩ := dyadic_basin_count_at_times b j
  obtain ⟨A, ap, compare⟩ := shifts S le_rfl
  refine ⟨A, ap, fun a unit X => ?_⟩
  have bound := compare a unit X Set.univ
  simp only [Set.mem_univ, true_and] at bound
  apply bound.trans (Finset.card_le_card (startsUpTo_mono le_rfl ?_))
  rintro z ⟨cls, t, hit⟩
  exact ⟨cls, (j+S)+t, hit⟩

/-- An eventual lower bound of order `X^(p/q)`, in integer arithmetic
when `q > 0`. The constant and the starting cutoff may depend on the set. -/
def PowerLower (p q : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ C > 0, ∃ N : ℕ, ∀ X ≥ N, X^p ≤ C * (startsUpTo P X).card^q

theorem PowerLower.mono {p q : ℕ} {P Q : ℕ → Prop} (lower : PowerLower p q P)
    (sub : ∀ n, P n → Q n) : PowerLower p q Q := by
  obtain ⟨C, cp, N, bound⟩ := lower
  exact ⟨C, cp, N, fun X hx => (bound X hx).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Finset.card_le_card (startsUpTo_mono le_rfl sub)) q))⟩

/-- A uniform finite comparison transfers the same exponent at every
sufficiently large cutoff, including cutoffs between multiples of `A`. -/
private theorem powerLower_of_comparison {p q A : ℕ} {P Q : ℕ → Prop}
    (ap : 0 < A)
    (comparison : ∀ X, (startsUpTo P X).card ≤ (startsUpTo Q (A*X)).card)
    (lower : PowerLower p q P) : PowerLower p q Q := by
  obtain ⟨C, cp, N, bound⟩ := lower
  refine ⟨(2*A)^p*C, by positivity, A*(N+1), fun X hx => ?_⟩
  let Y := X/A
  have hy : N+1 ≤ Y := (Nat.le_div_iff_mul_le ap).2 (by rwa [Nat.mul_comm])
  have low : A*Y ≤ X := Nat.mul_div_le X A
  have high : X ≤ (2*A)*Y := by
    have cut := (Nat.div_lt_iff_lt_mul ap).mp (Nat.lt_succ_self (X/A))
    calc
      X ≤ (Y+1)*A := cut.le
      _ ≤ (2*Y)*A := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have card := (comparison Y).trans (Finset.card_le_card
    (startsUpTo_mono (P := Q) low (fun _ h => h)))
  calc
    X^p ≤ ((2*A)*Y)^p := Nat.pow_le_pow_left high _
    _ = (2*A)^p*Y^p := mul_pow ..
    _ ≤ (2*A)^p*(C*(startsUpTo P Y).card^q) := Nat.mul_le_mul_left _ (bound Y (by omega))
    _ ≤ (2*A)^p*(C*(startsUpTo Q X).card^q) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card _))
    _ = _ := by rw [Nat.mul_assoc]

/-- Restricting a unit target's inverse orbit to any dyadic progression
preserves every rational power lower bound in both directions. -/
theorem dyadic_basin_power_iff (b j p q : ℕ) {a : ℕ} (unit : ¬3 ∣ a) :
    PowerLower p q (fun z => InDyadicClass b j z ∧ Reaches z a) ↔
      PowerLower p q (fun n => Reaches n a) := by
  obtain ⟨A, ap, compare⟩ := dyadic_basin_count b j
  exact ⟨fun h => h.mono (fun _ member => member.2),
    powerLower_of_comparison ap (compare a unit)⟩

/-- All rational growth lower bounds for a merger-invariant property are
equivalent globally and inside any progression of step `2^j*3^h`. -/
theorem invariant_power_iff_in_progression (b j h p q : ℕ) {P : ℕ → Prop}
    (stable : ∀ x y, Merges x y → P x → P y) :
    PowerLower p q (fun z => (∃ t, z = b+(2^j*3^h)*t) ∧ P z) ↔ PowerLower p q P := by
  obtain ⟨L, later⟩ := orbit_embedding_in_progression b j h
  obtain ⟨E⟩ := later L le_rfl
  exact ⟨fun lower => lower.mono (fun _ member => member.2),
    powerLower_of_comparison E.scale_pos (E.count_invariant stable)⟩

/-- The inverse-tree hypothesis can be replaced by any stronger published
or formalized exponent. After deleting a set below that growth rate, the
remaining progression still contains a predecessor of every ternary unit. -/
theorem dyadic_reaches_after_deletion (b j p q : ℕ)
    (growth : ∀ a : ℕ, ¬3 ∣ a → PowerLower p q (fun n => Reaches n a))
    (D : ℕ → Prop) (thin : ¬PowerLower p q (fun z => InDyadicClass b j z ∧ D z))
    {a : ℕ} (unit : ¬3 ∣ a) : ∃ z, 0 < z ∧ InDyadicClass b j z ∧ ¬D z ∧ Reaches z a := by
  by_contra! none
  apply thin
  apply ((dyadic_basin_power_iff b j p q unit).2 (growth a unit)).mono
  rintro z ⟨cls, route⟩
  have zp : 0 < z := by
    by_contra! zero
    have zz : z=0 := by omega
    obtain ⟨t, ht⟩ := route
    have fixed : T^[t] 0 = 0 := Function.iterate_fixed (show T 0 = 0 by decide) t
    rw [zz, fixed] at ht
    exact unit (ht ▸ dvd_zero 3)
  exact ⟨cls, by by_contra bad; exact none z zp cls bad route⟩

/-- Global convergence is equivalent to the exceptions in one binary
progression failing an eventual inverse-orbit lower bound. -/
theorem convergence_iff_sparse_dyadic (b j p q : ℕ) (hq : 0 < q)
    (growth : ∀ a : ℕ, ¬3 ∣ a → PowerLower p q (fun n => Reaches n a)) :
    (∀ n > 0, Converges n) ↔ ¬PowerLower p q (fun z => InDyadicClass b j z ∧ ¬Converges z) := by
  constructor
  · rintro all ⟨C, _, N, bound⟩
    have empty : startsUpTo (fun z => InDyadicClass b j z ∧ ¬Converges z) (N+1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨pos, _, _, fails⟩ := mem_startsUpTo.mp hz
      exact fails (all z pos)
    have limit := bound (N+1) (Nat.le_succ N)
    rw [empty, Finset.card_empty, zero_pow hq.ne', Nat.mul_zero] at limit
    exact (Nat.not_lt_of_ge limit) (by positivity)
  · intro thin n pos
    obtain ⟨a, unit, fromN⟩ := reaches_unit pos
    obtain ⟨z, _, _, good, fromZ⟩ :=
      dyadic_reaches_after_deletion b j p q growth (fun z => ¬Converges z) thin unit
    exact merges_converges ⟨a, fromZ, fromN⟩ (Classical.not_not.mp good)

/-- The ordinary Collatz convention used in positive-density estimates. -/
def ordinaryStep (n : ℕ) := if n%2 = 0 then n/2 else 3*n+1

/-- Ordinary-map predecessors of every ternary unit have positive lower density. -/
def OrdinaryPredecessorDensity : Prop :=
  ∀ y : ℕ, ¬3 ∣ y → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X ≥ N,
    ⌊c*X⌋₊ ≤ (startsUpTo (fun n => ∃ t, ordinaryStep^[t] n = y) X).card

/-- An ordinary visit to `2*a` gives a shortcut visit to `a` with at
most one extra step, including when the shortcut skips the even target. -/
theorem shortcut_of_ordinary_double {n a t : ℕ} (hit : ordinaryStep^[t] n = 2*a) :
    ∃ s ≤ t+1, T^[s] n = a := by
  have shadow (k : ℕ) : ∃ s ≤ k,
      ordinaryStep^[k] n = T^[s] n ∨ ordinaryStep^[k] n = 2*T^[s] n := by
    induction k with
    | zero => exact ⟨0, le_rfl, Or.inl rfl⟩
    | succ k ih =>
      obtain ⟨s, short, eqn | eqn⟩ := ih
      · refine ⟨s+1, by omega, ?_⟩
        rw [Function.iterate_succ_apply', eqn, Function.iterate_succ_apply']
        by_cases even : T^[s] n%2 = 0
        · exact Or.inl (by simp [ordinaryStep, T, even])
        · exact Or.inr (by rw [ordinaryStep, ite_eq_right even, two_mul_T_odd (by omega)])
      · exact ⟨s, by omega, Or.inl (by rw [Function.iterate_succ_apply', eqn]; simp [ordinaryStep])⟩
  obtain ⟨s, short, eqn | eqn⟩ := shadow t
  · exact ⟨s+1, by omega, by rw [Function.iterate_succ_apply', ← eqn, hit]; exact T_eta a⟩
  · exact ⟨s, by omega, by omega⟩

/-- Many ordinary visits by a deadline yield many visitors at one common
shortcut time. The fixed shift is independent of the target and deadline. -/
theorem dyadic_clock_of_ordinary_deadline (b j : ℕ) :
    ∃ L A : ℕ, 0 < A ∧ ∀ a : ℕ, ¬3 ∣ a → ∀ X D : ℕ, ∃ t ≤ D+1,
      (startsUpTo (fun n => ∃ s ≤ D, ordinaryStep^[s] n = 2*a) X).card ≤ (D+2) *
        (startsUpTo (fun z => InDyadicClass b j z ∧ T^[L+t] z = a) (A*X)).card := by
  classical
  obtain ⟨S, shifts⟩ := dyadic_basin_count_at_times b j
  obtain ⟨A, ap, compare⟩ := shifts S le_rfl
  refine ⟨j+S, A, ap, fun a unit X D => ?_⟩
  let times := Finset.range (D+2)
  let V := fun t => startsUpTo (fun z => InDyadicClass b j z ∧ T^[(j+S)+t] z = a) (A*X)
  obtain ⟨t, ht, largest⟩ := times.exists_max_image (fun i => (V i).card)
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨t, Finset.mem_range_succ_iff.mp ht, ?_⟩
  have raw := compare a unit X (Set.Iic (D+1))
  have cover : startsUpTo (fun z => InDyadicClass b j z ∧
      ∃ s ∈ Set.Iic (D+1), T^[(j+S)+s] z = a) (A*X) ⊆ times.biUnion V := by
    intro z hz
    obtain ⟨zp, size, cls, s, small, hit⟩ := mem_startsUpTo.mp hz
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_range_succ_iff.mpr small,
      mem_startsUpTo.mpr ⟨zp, size, cls, hit⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card (startsUpTo_mono le_rfl (Q := fun n =>
        ∃ s ∈ Set.Iic (D+1), T^[s] n = a) (by
      rintro n ⟨t, ht, hit⟩
      obtain ⟨s, hs, route⟩ := shortcut_of_ordinary_double hit
      exact ⟨s, (show s ≤ D+1 by omega), route⟩))
    _ ≤ _ := raw
    _ ≤ (times.biUnion V).card := Finset.card_le_card cover
    _ ≤ ∑ i ∈ times, (V i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ times, (V t).card := Finset.sum_le_sum largest
    _ = (D+2)*(V t).card := by simp [times]

private theorem powerLower_of_floor {P : ℕ → Prop} {c : ℝ} (cp : 0 < c) {N : ℕ}
    (density : ∀ X ≥ N, ⌊c*X⌋₊ ≤ (startsUpTo P X).card) : PowerLower 1 1 P := by
  obtain ⟨C, large⟩ := exists_nat_ge (2/c)
  have coeff := (div_le_iff₀ cp).mp large
  have pos : 0 < C := by
    by_contra! zero
    rw [show C=0 by omega] at coeff
    norm_num at coeff
  refine ⟨C, pos, max N C, fun X hx => ?_⟩
  have bound : (⌊c*X⌋₊ : ℝ) ≤ (startsUpTo P X).card :=
    by exact_mod_cast density X ((le_max_left ..).trans hx)
  have above : (C : ℝ) ≤ X := by exact_mod_cast (le_max_right N C).trans hx
  have enough : 2 ≤ c*X := by linarith only [coeff, mul_le_mul_of_nonneg_left above cp.le]
  have half : c*X ≤ 2*(startsUpTo P X).card := by linarith only [Nat.lt_floor_add_one (c*X), bound, enough]
  simp only [pow_one]
  exact_mod_cast (show (X:ℝ) ≤ C*(startsUpTo P X).card by
    nlinarith only [mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg X),
      mul_le_mul_of_nonneg_left half (Nat.cast_nonneg C)])

/-- The recent ordinary-map positive lower density estimate suffices for
the density-one criterion on any one visitor progression. In this interface
the external density theorem is an explicit hypothesis. -/
theorem convergence_iff_sparse_dyadic_of_ordinary_density (b j : ℕ)
    (density : OrdinaryPredecessorDensity) :
    (∀ n > 0, Converges n) ↔ ¬PowerLower 1 1 (fun z => InDyadicClass b j z ∧ ¬Converges z) := by
  apply convergence_iff_sparse_dyadic b j 1 1 (by decide)
  intro a unit
  have twice : ¬3 ∣ 2*a := fun bad => unit ((Nat.prime_three.dvd_mul.mp bad).resolve_left (by decide))
  obtain ⟨c, cp, N, estimate⟩ := density (2*a) twice
  apply (powerLower_of_floor cp estimate).mono
  rintro n ⟨t, hit⟩
  obtain ⟨s, _, route⟩ := shortcut_of_ordinary_double hit
  exact ⟨s, route⟩

/-- With positive lower density for the ordinary inverse basins, Collatz is
equivalent to lower density zero for the nonconvergent realizations of any
one prescribed finite checkpoint schedule. -/
theorem convergence_iff_sparse_checkpoint_itineraries {m : ℕ} (r v k : Fin m → ℕ)
    (hr : ∀ i, 2 ≤ r i) (hv : ∀ i, 1 ≤ v i)
    (feasible : ∀ i, minExcess (r i) (v i) (hr i) ≤ k i)
    (density : OrdinaryPredecessorDensity) :
    ∃ S : ℕ, ∀ L ≥ S, ∀ (d : ℕ) (w : Fin d → Fin m),
      (∀ n > 0, Converges n) ↔ ¬PowerLower 1 1 (fun z =>
        (∀ i : Fin d, let c := w i
          SmallerVisitor (r c) (v c) (r c+k c) (T^[L*i.val] z)) ∧ ¬Converges z) := by
  obtain ⟨S, classes⟩ := checkpoint_itinerary_contains_dyadic_class r v k hr hv feasible
  refine ⟨S, fun L late d w => ?_⟩
  obtain ⟨b, j, inside⟩ := classes L late d w
  constructor
  · intro all lower
    apply (convergence_iff_sparse_dyadic_of_ordinary_density 0 0 density).mp all
    exact lower.mono (fun z h => ⟨⟨z, by simp⟩, h.2⟩)
  · intro sparse
    apply (convergence_iff_sparse_dyadic_of_ordinary_density b j density).mpr
    exact fun lower => sparse (lower.mono (fun z h => ⟨inside z h.1, h.2⟩))

end Collatz.CheckpointInverseTree
