module

public import MergerProofs.Runs

@[expose] public section

namespace Collatz

/-! ## Chronological trajectories -/

inductive Branch where
  | J | K
  deriving DecidableEq

open Branch

def oddCount : List Branch → ℕ
  | [] => 0
  | J :: w => oddCount w
  | K :: w => oddCount w + 1

theorem oddCount_le_length (w : List Branch) : oddCount w ≤ w.length := by
  induction w with
  | nil => simp [oddCount]
  | cons b w ih => cases b <;> simp [oddCount] <;> omega

/-- The offset in `2^|w| * T^[|w|] x = 3^(oddCount w) * x + offset w`. -/
def offset : List Branch → ℕ
  | [] => 0
  | J :: w => 2 * offset w
  | K :: w => 3 ^ oddCount w + 2 * offset w

/-- Every letter must agree with the parity of the input at that time. -/
def Follows : List Branch → ℕ → Prop
  | [], _ => True
  | J :: w, x => x % 2 = 0 ∧ Follows w (T x)
  | K :: w, x => x % 2 = 1 ∧ Follows w (T x)

/-- Zero stays even forever, so any realized word containing an odd step starts positive. -/
theorem positive_of_follows_odd {w : List Branch} {x : ℕ} (path : Follows w x)
    (hasOdd : 0 < oddCount w) : 0 < x := by
  induction w generalizing x with
  | nil => simp [oddCount] at hasOdd
  | cons b w ih =>
    cases b with
    | J =>
      have tailPositive := ih path.2 hasOdd
      have evenStep := two_mul_T_even path.1
      omega
    | K =>
      have odd := path.1
      omega

/-- Record the first `n` actual branches of the orbit from `x`. -/
def itinerary : ℕ → ℕ → List Branch
  | 0, _ => []
  | n+1, x => (if x % 2 = 0 then J else K) :: itinerary n (T x)

theorem itinerary_length (m x : ℕ) : (itinerary m x).length = m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp [itinerary, ih]

theorem follows_itinerary (m x : ℕ) : Follows (itinerary m x) x := by
  induction m generalizing x with
  | zero => trivial
  | succ m ih =>
    simp only [itinerary]
    split
    · exact ⟨by assumption, ih _⟩
    · exact ⟨by omega, ih _⟩

/-- Division-free form of the affine certificate, for every admissible word. -/
theorem affine_certificate (w : List Branch) (x : ℕ) (hw : Follows w x) :
    2^w.length * T^[w.length] x = 3^oddCount w * x + offset w := by
  induction w generalizing x with
  | nil => simp [oddCount, offset]
  | cons b w ih =>
    cases b with
    | J =>
      obtain ⟨hx, hw⟩ := hw
      have h := ih (T x) hw
      have ht := two_mul_T_even hx
      simp only [List.length_cons, Function.iterate_succ_apply, oddCount, offset, pow_succ]
      nlinarith [congrArg (fun n => 3^oddCount w * n) ht]
    | K =>
      obtain ⟨hx, hw⟩ := hw
      have h := ih (T x) hw
      have ht := two_mul_T_odd hx
      simp only [List.length_cons, Function.iterate_succ_apply, oddCount, offset, pow_succ]
      nlinarith [congrArg (fun n => 3^oddCount w * n) ht]

/-- Reading the affine equation modulo two recovers the first branch.
Repeating this argument recovers the itinerary and its endpoint. -/
theorem affine_converse (w : List Branch) (x y : ℕ)
    (h : 2^w.length * y = 3^oddCount w * x + offset w) :
    Follows w x ∧ T^[w.length] x = y := by
  induction w generalizing x y with
  | nil => simpa [oddCount, offset, Follows] using h.symm
  | cons b w ih =>
    have h3 : 3^oddCount w % 2 = 1 := by simp [Nat.pow_mod]
    have h2 : 2^(w.length+1) % 2 = 0 := by simp [pow_succ]
    have hm := congrArg (· % 2) h
    cases b with
    | J =>
      have hx : x % 2 = 0 := by
        simpa [List.length_cons, oddCount, offset, Nat.add_mod, Nat.mul_mod, h3,
          h2] using hm.symm
      have ht := two_mul_T_even hx
      have he : 2^w.length * y = 3^oddCount w * T x + offset w := by
        simp only [List.length_cons, oddCount, offset, pow_succ] at h
        nlinarith [congrArg (fun n => 3^oddCount w * n) ht]
      obtain ⟨hf, hi⟩ := ih (T x) y he
      exact ⟨⟨hx, hf⟩, by simpa [Function.iterate_succ_apply] using hi⟩
    | K =>
      have hx : x % 2 = 1 := by
        simp [List.length_cons, oddCount, offset, Nat.add_mod, Nat.mul_mod,
          Nat.pow_mod] at hm
        omega
      have ht := two_mul_T_odd hx
      have he : 2^w.length * y = 3^oddCount w * T x + offset w := by
        simp only [List.length_cons, oddCount, offset, pow_succ] at h
        nlinarith [congrArg (fun n => 3^oddCount w * n) ht]
      obtain ⟨hf, hi⟩ := ih (T x) y he
      exact ⟨⟨hx, hf⟩, by simpa [Function.iterate_succ_apply] using hi⟩

theorem residue_lift (w : List Branch) (r q : ℕ) (hr : Follows w r) :
    Follows w (2^w.length*q+r) ∧
      T^[w.length] (2^w.length*q+r) = 3^oddCount w*q+T^[w.length] r := by
  apply affine_converse
  have h := affine_certificate w r hr
  nlinarith

/-- Moving the start by `2^|w| * q` moves the endpoint by `3^(oddCount w) * q`.
Subtracting the same multiples recovers an actual orbit on the original word. -/
theorem residue_lift_iff (w : List Branch) (q y d : ℕ) :
    (Follows w (2^w.length * q + y) ∧
      T^[w.length] (2^w.length * q + y) = 3^oddCount w * q + d) ↔
    (Follows w y ∧ T^[w.length] y = d) := by
  constructor
  · rintro ⟨path, endpoint⟩
    apply affine_converse
    have identity := affine_certificate w _ path
    rw [endpoint] at identity
    nlinarith only [identity]
  · rintro ⟨path, endpoint⟩
    simpa only [endpoint] using residue_lift w y q path

theorem follows_append (u v : List Branch) (x : ℕ) :
    Follows (u ++ v) x ↔ Follows u x ∧ Follows v (T^[u.length] x) := by
  induction u generalizing x with
  | nil => simp [Follows]
  | cons b u ih =>
    cases b <;> simp [Follows, ih, Function.iterate_succ_apply, and_assoc]

theorem follows_replicate_K (r x : ℕ) :
    Follows (List.replicate r K) x ↔ ∀ t < r, (T^[t] x) % 2 = 1 := by
  induction r generalizing x with
  | zero => simp [Follows]
  | succ r ih =>
    simp only [List.replicate_succ, Follows, ih]
    constructor
    · rintro ⟨hx, ht⟩ t htr
      cases t with
      | zero => exact hx
      | succ t => simpa [Function.iterate_succ_apply] using ht t (by omega)
    · intro h
      refine ⟨h 0 (by omega), ?_⟩
      intro t ht
      simpa [Function.iterate_succ_apply] using h (t+1) (by omega)

/-- One shortcut step satisfies the sharp upper bound `2 * T x ≤ 3 * x + 1`. -/
theorem immediate_linear_bound (x : ℕ) : 2 * T x ≤ 3*x+1 := by
  by_cases h : x % 2 = 0
  · rw [two_mul_T_even h]; omega
  · exact le_of_eq (two_mul_T_odd (by omega))

end Collatz

namespace Collatz.PhaseBounds

theorem word_data_bound (w : List Branch) :
    3^oddCount w ≤ 3^w.length ∧ offset w + 2^w.length ≤ 3^w.length := by
  induction w with
  | nil => norm_num [oddCount, offset]
  | cons b w ih =>
    cases b <;> simp only [oddCount, offset, List.length_cons, pow_succ]
    all_goals constructor <;> nlinarith [ih.1, ih.2, Nat.zero_le (3^w.length)]

theorem shifted_step_growth (x : ℕ) : 2*(T x+1) ≤ 3*(x+1) := by
  have he := immediate_linear_bound x
  omega

theorem shifted_iterate_growth (t x : ℕ) :
    2^t*(T^[t] x+1) ≤ 3^t*(x+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hs := shifted_step_growth (T^[t] x)
    have hm := Nat.mul_le_mul_left (2^t) hs
    rw [Function.iterate_succ_apply']
    simp only [pow_succ]
    nlinarith

end Collatz.PhaseBounds

namespace Collatz.TernaryTransport

theorem oddCount_append (u v : List Branch) :
    oddCount (u ++ v) = oddCount u + oddCount v := by
  induction u with
  | nil => simp [oddCount]
  | cons b u ih => cases b <;> simp [oddCount, ih, Nat.add_assoc, Nat.add_comm]

end Collatz.TernaryTransport

namespace Collatz.CheckpointDepthBarrier

open Branch

/-- Cut immediately after the last odd step in excess of the requested suffix count. -/
theorem split_at_excess_odd {m : ℕ} {u : List Branch} (h : m < oddCount u) :
    ∃ p w : List Branch, u = (p ++ [K]) ++ w ∧ oddCount w = m := by
  induction u with
  | nil => simp [oddCount] at h
  | cons b u ih =>
    by_cases atTail : oddCount u = m
    · cases b with
      | J => exact False.elim ((show m < oddCount u from h).ne atTail.symm)
      | K => exact ⟨[], u, rfl, atTail⟩
    · have rest : m < oddCount u := by cases b <;> simp only [oddCount] at h <;> omega
      obtain ⟨p, w, split, count⟩ := ih rest
      exact ⟨b :: p, w, congrArg (b :: ·) split, count⟩

/-- Count odd steps from the end of a word until exactly m have been
included. At least one step remains before the suffix. -/
theorem proper_suffix_count {m : ℕ} {u : List Branch} (h : m < oddCount u) :
    ∃ p w : List Branch, u = p++w ∧ p ≠ [] ∧ oddCount w = m := by
  obtain ⟨p, w, split, odds⟩ := split_at_excess_odd h
  exact ⟨p ++ [K], w, split, by simp, odds⟩

end Collatz.CheckpointDepthBarrier
