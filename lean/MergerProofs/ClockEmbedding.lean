module

public import MergerProofs.ClockSufficiency

@[expose] public section

/-!
# Copying Collatz orbits into a prescribed progression at a common clock

After the prescribed binary prefix, place one odd step among halvings.
Moving this step solves the terminal congruence at fixed word length.
-/

namespace Collatz.CheckpointInverseTree

open Branch

/-- The tail of a residue class starting at `b` and having step `2^j`. -/
def InDyadicClass (b j z : ℕ) : Prop := ∃ t : ℕ, z = b + 2^j*t

private theorem unit_power (i : ℕ) : ¬3 ∣ 2^i :=
  fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)

private theorem one_odd_word (e f : ℕ) :
    let w := List.replicate e J ++ K :: List.replicate f J
    oddCount w = 1 ∧ offset w = 2^e := by
  have evenWord : oddCount (List.replicate f J) = 0 ∧ offset (List.replicate f J) = 0 := by
    induction f with
    | zero => exact ⟨rfl, rfl⟩
    | succ f ih => simp [List.replicate_succ, oddCount, offset, ih]
  induction e with
  | zero => simp [oddCount, offset, evenWord]
  | succ e ih =>
    simpa only [List.replicate_succ, List.cons_append, oddCount, offset, pow_succ'] using
      And.intro ih.1 (congrArg (2 * ·) ih.2)

/-- At every sufficiently late clock, every ternary unit has a positive
predecessor in the specified progression of step `2^j * 3^h`. After the
first `j` steps there is precisely one odd step. The linear size bound
is uniform in the target. -/
theorem fixed_time_preimages (b j h : ℕ) :
    ∃ S : ℕ, ∀ s ≥ S, ∃ A > 0, ∀ a : ℕ, ¬3 ∣ a →
      ∃ z : ℕ, (∃ t, z = b + (2^j*3^h)*t) ∧ 0 < z ∧ z ≤ A*a ∧ T^[j+s] z = a ∧
        ∃ e f : ℕ, e+1+f = s ∧ Follows (List.replicate e J ++ K :: List.replicate f J) (T^[j] z) := by
  let C := T^[j] b
  let g := oddCount (itinerary j b) + h
  let p := 2*3^g
  let m := max p (Nat.log 2 (3*C) + 1)
  refine ⟨m+1, fun s hs => ⟨b+(2^j*3^h)*2^s, by positivity, fun a unit => ?_⟩⟩
  have ap : 0 < a := by omega
  have high : 2^p + 3*C < 2^s*a := calc
    2^p + 3*C < 2^m + 2^m := Nat.add_lt_add_of_le_of_lt
      (Nat.pow_le_pow_right (by decide) (le_max_left ..))
      ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
        (Nat.pow_le_pow_right (by decide) (le_max_right ..)))
    _ = 2^(m+1) := by rw [pow_succ]; omega
    _ ≤ 2^s*a := (Nat.pow_le_pow_right (by decide) hs).trans (Nat.le_mul_of_pos_right _ ap)
  let D := 2^s*a - 3*C
  have lowC : 3*C ≤ 2^s*a := (Nat.le_add_left ..).trans high.le
  have splitD : D + 3*C = 2^s*a := Nat.sub_add_cancel lowC
  have scaledUnit : ¬3 ∣ 2^s*a :=
    fun bad => (Nat.prime_three.dvd_mul.mp bad).elim (unit_power s) unit
  have unitD : ¬3 ∣ D := by omega
  obtain ⟨e, short, exponents⟩ := dyadic_exponents_mod_three_pow g (by decide : ¬3 ∣ 1) unitD
  have same : 2^e ≡ D [MOD 3^(g+1)] := by simpa using (exponents e).2 Nat.ModEq.rfl
  have boundE : 2^e ≤ 2^p := Nat.pow_le_pow_right (by decide) short.le
  have below : 2^e < D := by omega
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add below.le).mp same
  have boundT : t ≤ 2^s*a := calc
    t ≤ 3^(g+1)*t := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ D := ht ▸ Nat.le_add_left ..
    _ ≤ 2^s*a := Nat.sub_le ..
  have tp : 0 < t := by by_contra! zero; simp [show t=0 by omega] at ht; omega
  let z := b + (2^j*3^h)*t
  have terminal : T^[j] z = C+3^g*t := by
    have lift := (residue_lift _ b (3^h*t) (follows_itinerary j b)).2
    rw [itinerary_length, Nat.add_comm (2^j*_) b] at lift
    simpa only [z, g, C, pow_add, Nat.mul_assoc, Nat.add_comm b, Nat.add_comm (T^[j] b)] using lift
  have es : e < s := short.trans_le ((le_max_left .. : p ≤ m).trans (by omega))
  let f := s-(e+1)
  have len : e+1+f = s := by dsimp [f]; omega
  let w := List.replicate e J ++ K :: List.replicate f J
  have length : w.length = s := by simpa [w, Nat.add_assoc, Nat.add_comm 1] using len
  have balance : 2^w.length*a = 3^(oddCount w)*T^[j] z + offset w := by
    rw [length, (one_odd_word e f).1, (one_odd_word e f).2, pow_one, terminal]
    rw [pow_succ', Nat.mul_assoc] at ht
    omega
  obtain ⟨path, hit⟩ := affine_converse w _ _ balance
  refine ⟨z, ⟨t,rfl⟩, by dsimp [z]; positivity, ?_, ?_, e, f, len, path⟩
  · dsimp [z]
    rw [Nat.add_mul, Nat.mul_assoc (2^j*3^h) (2^s) a]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ ap) (Nat.mul_le_mul_left _ boundT)
  · rw [Nat.add_comm j s, Function.iterate_add_apply, ← length]
    exact hit

/-- For `n = 2^i*w` with `w` odd this is `2^i*(4*w+1)`. -/
private def sibling (n : ℕ) := 4*n + 2^(padicValNat 2 n)

private theorem sibling_form {n i w : ℕ} (odd : w%2 = 1) (split : n = 2^i*w) :
    sibling n = 2^i*(4*w+1) := by
  rw [sibling, CheckpointGrowingDepth.padicValNat_two_of_two_pow_mul_odd odd split, split]
  ring

private theorem sibling_injective {m n : ℕ} (mp : 0 < m) (np : 0 < n)
    (same : sibling m = sibling n) : m = n := by
  have depth (x : ℕ) (pos : 0 < x) : padicValNat 2 (sibling x) = padicValNat 2 x := by
    obtain ⟨i, w, ⟨q, hq⟩, split⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
    have odd : w%2 = 1 := by omega
    rw [CheckpointGrowingDepth.padicValNat_two_of_two_pow_mul_odd odd split]
    exact CheckpointGrowingDepth.padicValNat_two_of_two_pow_mul_odd (by omega) (sibling_form odd split)
  have eqDepth := congrArg (padicValNat 2) same
  rw [depth m mp, depth n np] at eqDepth
  unfold sibling at same
  rw [eqDepth] at same
  omega

/-- A multiple of three and its sibling coincide, with a two-step
offset, from the first odd step onward. -/
private theorem sibling_spec {n : ℕ} (pos : 0 < n) (three : 3 ∣ n) :
    ¬3 ∣ sibling n ∧ sibling n ≤ 5*n ∧ ∀ t : ℕ, ¬3 ∣ T^[t] n →
      T^[t+2] (sibling n) = T^[t] n := by
  obtain ⟨i, w, ⟨q, hq⟩, split⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  have odd : w%2 = 1 := by omega
  have divides := (Nat.prime_three.dvd_mul.mp (split ▸ three)).resolve_left (unit_power i)
  rw [sibling_form odd split]
  refine ⟨fun bad => ?_, ?_, fun t unit => ?_⟩
  · have := (Nat.prime_three.dvd_mul.mp bad).resolve_left (unit_power i)
    omega
  · rw [split, mul_left_comm 5]
    exact Nat.mul_le_mul_left _ (by omega)
  · have after : i+1 ≤ t := by
      by_contra! early
      have eqn : n = 2^t*(2^(i-t)*w) := by
        rw [split, ← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : t ≤ i)]
      rw [eqn, halve_to_target] at unit
      exact unit (dvd_mul_of_dvd_right divides _)
    have step : T (4*w+1) = 4*T w := by
      have := two_mul_T_odd odd
      have := two_mul_T_odd (x := 4*w+1) (by omega)
      omega
    have merge : T^[3] (4*w+1) = T w := by
      rw [Function.iterate_succ_apply, step]
      exact halve_to_target 2 (T w)
    obtain ⟨l, clock⟩ := Nat.exists_eq_add_of_le after
    rw [show t+2 = l+(3+i) by omega, Function.iterate_add_apply T l,
      Function.iterate_add_apply T 3, halve_to_target, merge,
      show t=l+(1+i) by omega, Function.iterate_add_apply, Function.iterate_add_apply,
      split, halve_to_target, Function.iterate_one]

/-- An injection into a set of positive starts that copies every visit
to a ternary unit with one common time shift and a linear size bound. -/
structure OrbitEmbedding (C : ℕ → Prop) (L : ℕ) where
  start : {n : ℕ // 0 < n} ↪ ℕ
  scale : ℕ
  scale_pos : 0 < scale
  positive : ∀ n, 0 < start n
  mem : ∀ n, C (start n)
  size : ∀ n, start n ≤ scale*n.val
  at_time : ∀ n t, ¬3 ∣ T^[t] n.val → T^[L+t] (start n) = T^[t] n.val

/-- For every progression with step `2^j * 3^h`, every sufficiently large
time shift copies all positive orbits injectively into that progression.
The very same start reproduces every ternary-unit visit of its source. -/
theorem orbit_embedding_in_progression (b j h : ℕ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, Nonempty (OrbitEmbedding (fun z => ∃ t, z = b+(2^j*3^h)*t) L) := by
  let m := 2^j*3^h
  obtain ⟨U, units⟩ := fixed_time_preimages b (j+1) h
  obtain ⟨V, multiples⟩ := fixed_time_preimages (b+m) (j+1) h
  refine ⟨j+1+max U V+2, fun L large => ?_⟩
  let s := L-(j+1)-2
  have enough : max U V ≤ s := by dsimp [s]; omega
  have time : j+1+(s+2) = L := by dsimp [s]; omega
  obtain ⟨A, ap, liftA⟩ := units (s+2) (((le_max_left ..).trans enough).trans (by omega))
  obtain ⟨B, bp, liftB⟩ := multiples s ((le_max_right ..).trans enough)
  let scale := max A (B*5)
  have supply (n : {n : ℕ // 0 < n}) : ∃ z t : ℕ,
      z = b+m*(2*t+(if 3 ∣ n.val then 1 else 0)) ∧ 0 < z ∧ z ≤ scale*n.val ∧
      (if 3 ∣ n.val then T^[j+1+s] z = sibling n.val else T^[L] z = n.val) := by
    by_cases three : 3 ∣ n.val
    · obtain ⟨unit, size, _⟩ := sibling_spec n.property three
      obtain ⟨z, ⟨t, eqn⟩, zp, bound, hit, _⟩ := liftB _ unit
      simp only [ite_eq_left three]
      refine ⟨z, t, ?_, zp, ?_, hit⟩
      · rw [eqn, pow_succ]; dsimp [m]; ring
      · calc
          z ≤ B*(5*n.val) := bound.trans (Nat.mul_le_mul_left _ size)
          _ ≤ scale*n.val := Nat.mul_assoc .. ▸ Nat.mul_le_mul_right _ (le_max_right ..)
    · obtain ⟨z, ⟨t, eqn⟩, zp, bound, hit, _⟩ := liftA _ three
      simp only [ite_eq_right three, Nat.add_zero]
      refine ⟨z, t, ?_, zp, bound.trans (Nat.mul_le_mul_right _ (le_max_left ..)), time ▸ hit⟩
      rw [eqn, pow_succ]; dsimp [m]; ring
  choose f t tag positive size terminal using supply
  have inj : Function.Injective f := by
    intro n q same
    have register := Nat.eq_of_mul_eq_mul_left (by dsimp [m]; positivity : 0 < m)
      (Nat.add_left_cancel ((tag n).symm.trans (same.trans (tag q))))
    have left := terminal n
    have right := terminal q
    rw [same] at left
    apply Subtype.ext
    by_cases hn : 3 ∣ n.val
    · have hq : 3 ∣ q.val := by by_contra bad; simp only [ite_eq_left hn, ite_eq_right bad] at register; omega
      simp only [ite_eq_left hn] at left
      simp only [ite_eq_left hq] at right
      exact sibling_injective n.property q.property (left.symm.trans right)
    · have hq : ¬3 ∣ q.val := by intro bad; simp only [ite_eq_right hn, ite_eq_left bad] at register; omega
      simp only [ite_eq_right hn] at left
      simp only [ite_eq_right hq] at right
      exact left.symm.trans right
  refine ⟨⟨⟨f, inj⟩, scale, ap.trans_le (le_max_left ..), positive, fun n => ⟨_, tag n⟩,
    size, fun n t unit => ?_⟩⟩
  change T^[L+t] (f n) = T^[t] n.val
  have hit := terminal n
  by_cases three : 3 ∣ n.val
  · simp only [ite_eq_left three] at hit
    rw [show L+t=(t+2)+(j+1+s) by omega, Function.iterate_add_apply, hit]
    exact (sibling_spec n.property three).2.2 t unit
  · simp only [ite_eq_right three] at hit
    rw [Nat.add_comm L t, Function.iterate_add_apply, hit]

/-- The dyadic case, with the delay measured after the prescribed prefix. -/
theorem dyadic_orbit_embedding (b j : ℕ) :
    ∃ S : ℕ, ∀ s ≥ S, Nonempty (OrbitEmbedding (InDyadicClass b j) (j+s)) := by
  obtain ⟨S, embed⟩ := orbit_embedding_in_progression b j 0
  refine ⟨S, fun s hs => ?_⟩
  change Nonempty (OrbitEmbedding (fun z => ∃ t : ℕ, z = b+2^j*t) (j+s))
  simpa only [pow_zero, Nat.mul_one] using
    (embed (j+s) (hs.trans (Nat.le_add_left ..)))

/-- The given start is the smaller member of a checkpoint merger at time `j`. -/
def SmallerVisitor (r v j z : ℕ) : Prop :=
  ∃ x, 0 < z ∧ z < x ∧ MergerAt r v j x ∧ T^[j] z = T^[r+2] x

/-- At a feasible merger clock one complete class of genuine smaller
visitors admits a synchronized copy of all positive orbits at every
sufficiently late time shift. -/
theorem synchronized_visitors_at_clock {r v k : ℕ} (hr : 2 ≤ r) (hv : 1 ≤ v)
    (late : minExcess r v hr ≤ k) :
    ∃ b L₀ : ℕ, (∀ z, InDyadicClass b (r+k) z →
        SmallerVisitor r v (r+k) z) ∧
      ∀ L ≥ L₀, Nonempty (OrbitEmbedding (InDyadicClass b (r+k)) ((r+k)+L)) := by
  obtain ⟨b, pairs, _⟩ := sufficient_visitors_at_clock hr hv late
  obtain ⟨S, embed⟩ := dyadic_orbit_embedding b (r+k)
  refine ⟨b, S, ?_, embed⟩
  rintro z ⟨t,rfl⟩
  exact pairs t

/-- Refine any binary progression by one ternary digit so every selected
predecessor can itself be used as the target of another prescribed visit. -/
private theorem dyadic_unit_preimages (b j : ℕ) :
    ∃ S : ℕ, ∀ L ≥ S, ∃ A > 0, ∀ a : ℕ, ¬3 ∣ a →
      ∃ z, InDyadicClass b j z ∧ ¬3 ∣ z ∧ z ≤ A*a ∧ T^[L] z = a := by
  let u := if 3 ∣ b then 1 else 0
  let c := b+2^j*u
  have unitC : ¬3 ∣ c := by
    have := unit_power j
    by_cases three : 3 ∣ b
    · simp only [c, u, ite_eq_left three, Nat.mul_one]
      omega
    · simpa only [c, u, ite_eq_right three, Nat.mul_zero, Nat.add_zero] using three
  obtain ⟨S, lifts⟩ := fixed_time_preimages c j 1
  refine ⟨j+S, fun L late => ?_⟩
  obtain ⟨A, ap, lift⟩ := lifts (L-j) (by omega)
  refine ⟨A, ap, fun a unit => ?_⟩
  obtain ⟨z, ⟨t, eqn⟩, _, size, hit, _⟩ := lift a unit
  have form : z = c+3*(2^j*t) := by rw [eqn, pow_one]; ring
  refine ⟨z, ⟨u+3*t, ?_⟩, ?_, size, (show j+(L-j)=L by omega) ▸ hit⟩
  · rw [form]; dsimp [c]; ring
  · rw [form]; omega

/-- Any finite sequence drawn from a fixed finite family of binary progressions
is realized at equally spaced exact times, ending at any prescribed ternary
unit. The admissible spacings and the cost per visit are uniform in the
sequence, its length and its endpoint. -/
theorem prescribed_dyadic_itinerary {m : ℕ} (b j : Fin m → ℕ) :
    ∃ S : ℕ, ∀ L ≥ S, ∃ A > 0, ∀ (k : ℕ) (w : Fin k → Fin m) (a : ℕ), ¬3 ∣ a →
      ∃ z, ¬3 ∣ z ∧ z ≤ A^k*a ∧ T^[L*k] z = a ∧
        ∀ i : Fin k, InDyadicClass (b (w i)) (j (w i)) (T^[L*i.val] z) := by
  classical
  choose S rules using fun i => dyadic_unit_preimages (b i) (j i)
  refine ⟨Finset.univ.sup S, fun L late => ?_⟩
  have ready (i : Fin m) : S i ≤ L := (Finset.le_sup (Finset.mem_univ i)).trans late
  choose A pos lift using fun i => rules i L (ready i)
  let B := max 1 (Finset.univ.sup A)
  have large (i : Fin m) : A i ≤ B := (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right ..)
  refine ⟨B, Nat.zero_lt_one.trans_le (le_max_left ..), fun k => ?_⟩
  induction k with
  | zero =>
    intro w a unit
    exact ⟨a, unit, by simp, by simp, fun i => i.elim0⟩
  | succ k ih =>
    intro w a unit
    obtain ⟨y, yu, ys, endY, visits⟩ := ih (fun i => w i.succ) a unit
    obtain ⟨z, cls, zu, zs, endZ⟩ := lift (w 0) y yu
    refine ⟨z, zu, ?_, ?_, ?_⟩
    · calc
        z ≤ B*(B^k*a) := zs.trans (Nat.mul_le_mul (large _) ys)
        _ = B^(k+1)*a := by rw [pow_succ', Nat.mul_assoc]
    · rw [Nat.mul_succ, Function.iterate_add_apply, endZ, endY]
    · intro i
      refine Fin.cases (by simpa using cls) (fun u => ?_) i
      simpa only [Fin.val_succ, Nat.mul_succ, Function.iterate_add_apply, endZ] using visits u

/-- Individual feasibility is exactly the condition for realizing every
finite schedule from a family of merger clocks, with an arbitrary prescribed
unit endpoint. Each scheduled merger finishes before the next sampling time. -/
theorem checkpoint_itineraries_iff_feasible {m : ℕ} (r v k : Fin m → ℕ)
    (hr : ∀ i, 2 ≤ r i) (hv : ∀ i, 1 ≤ v i) :
    (∀ i, minExcess (r i) (v i) (hr i) ≤ k i) ↔
      ∃ S : ℕ, (∀ i, r i+k i < S) ∧ ∀ L ≥ S, ∃ A > 0,
        ∀ (d : ℕ) (w : Fin d → Fin m) (a : ℕ), ¬3 ∣ a → ∃ z, ¬3 ∣ z ∧ z ≤ A^d*a ∧
          T^[L*d] z = a ∧ ∀ i : Fin d, let c := w i
            SmallerVisitor (r c) (v c) (r c+k c) (T^[L*i.val] z) := by
  constructor
  · intro feasible
    choose b pairs tails using fun i => sufficient_visitors_at_clock (hr i) (hv i) (feasible i)
    obtain ⟨S, schedules⟩ := prescribed_dyadic_itinerary b (fun i => r i+k i)
    let longest := Finset.univ.sup (fun i => r i+k i)
    refine ⟨max (longest+1) S, fun i => ?_, fun L late => ?_⟩
    · have bound : r i+k i ≤ longest := Finset.le_sup (f := fun q => r q+k q) (Finset.mem_univ i)
      exact (Nat.lt_succ_of_le bound).trans_le (le_max_left ..)
    · obtain ⟨A, ap, realize⟩ := schedules L ((le_max_right ..).trans late)
      refine ⟨A, ap, fun d w a unit => ?_⟩
      obtain ⟨z, zu, size, endpoint, pattern⟩ := realize d w a unit
      refine ⟨z, zu, size, endpoint, fun i => ?_⟩
      obtain ⟨t, eqn⟩ := pattern i
      rw [eqn]
      exact pairs (w i) t
  · rintro ⟨S, _, schedules⟩ i
    obtain ⟨_, _, realize⟩ := schedules S le_rfl
    obtain ⟨_, _, _, _, pattern⟩ := realize 1 (fun _ => i) 1 (by decide)
    obtain ⟨x, _, _, hit, _⟩ := pattern 0
    simpa using (minExcess_spec (r i) (v i) (hr i)).2 _ ⟨x, hit⟩

private theorem dyadic_sample_lift {b j t z M : ℕ} (long : t+j ≤ M)
    (sample : InDyadicClass b j (T^[t] z)) {x : ℕ} (member : InDyadicClass z M x) :
    InDyadicClass b j (T^[t] x) := by
  obtain ⟨q, rfl⟩ := member
  obtain ⟨u, base⟩ := sample
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le long
  let mult := 2^j*(2^d*q)
  have lifted := (residue_lift _ z mult (follows_itinerary t z)).2
  rw [itinerary_length, Nat.add_comm (2^t*mult) z] at lifted
  have split : 2^(t+j+d)*q = 2^t*mult := by dsimp [mult]; rw [pow_add, pow_add]; ring
  refine ⟨u+3^oddCount (itinerary t z)*(2^d*q), ?_⟩
  rw [split, lifted, base]; dsimp [mult]; ring

/-- Every prescribed schedule contains a full dyadic progression of starts.
Prescribing additional binary digits keeps all the sampled visitors in
their original classes. -/
theorem checkpoint_itinerary_contains_dyadic_class {m : ℕ} (r v k : Fin m → ℕ)
    (hr : ∀ i, 2 ≤ r i) (hv : ∀ i, 1 ≤ v i)
    (feasible : ∀ i, minExcess (r i) (v i) (hr i) ≤ k i) :
    ∃ S : ℕ, ∀ L ≥ S, ∀ (d : ℕ) (w : Fin d → Fin m), ∃ b j : ℕ,
      ∀ z, InDyadicClass b j z → ∀ i : Fin d, let c := w i
        SmallerVisitor (r c) (v c) (r c+k c) (T^[L*i.val] z) := by
  choose b pairs tails using fun i => sufficient_visitors_at_clock (hr i) (hv i) (feasible i)
  obtain ⟨S, schedules⟩ := prescribed_dyadic_itinerary b (fun i => r i+k i)
  let longest := Finset.univ.sup (fun i => r i+k i)
  refine ⟨max (longest+1) S, fun L late d w => ?_⟩
  obtain ⟨_, _, realize⟩ := schedules L ((le_max_right ..).trans late)
  obtain ⟨z, _, _, _, samples⟩ := realize d w 1 (by decide)
  let horizon (p : Fin d) := L*p.val+(r (w p)+k (w p))
  refine ⟨z, Finset.univ.sup horizon, fun x cls i => ?_⟩
  obtain ⟨t, eqn⟩ := dyadic_sample_lift (Finset.le_sup (f := horizon) (Finset.mem_univ i)) (samples i) cls
  rw [eqn]
  exact pairs (w i) t

end Collatz.CheckpointInverseTree
