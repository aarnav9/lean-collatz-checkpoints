module

public import ResiduePressure.ParityWords
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-! Exact finite-horizon and uniform potentials for a finite state space
with two possible transitions. Rational and integer weights can be evaluated. -/

namespace Collatz.ParityShift

open Branch

variable {S W : Type*} (step : S → Branch → S)
variable [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W] (cost : S → Branch → W)

def endpoint (s : S) : List Branch → S
  | [] => s
  | b :: w => endpoint (step s b) w

def score (s : S) : List Branch → W
  | [] => 0
  | b :: w => cost s b + score (step s b) w

private theorem endpoint_append (s : S) (u v : List Branch) :
    endpoint step s (u++v) = endpoint step (endpoint step s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => exact ih _

omit [LinearOrder W] [IsOrderedAddMonoid W] in
private theorem score_append (s : S) (u v : List Branch) :
    score step cost s (u++v) = score step cost s u + score step cost (endpoint step s u) v := by
  induction u generalizing s with
  | nil => simp [score, endpoint]
  | cons b u ih => simp [score, endpoint, ih, add_assoc]

/-- Maximum future score, with permission to stop after any of at most n steps. -/
def allowance : ℕ → S → W
  | 0, _ => 0
  | n+1, s => max 0 (max (cost s J + allowance n (step s J))
                           (cost s K + allowance n (step s K)))

/-- For numbered states, each round reads the preceding vector and computes
one new entry per state. This evaluates the recurrence without re-expanding paths. -/
def allowanceTable {m : ℕ} (next : Fin m → Branch → Fin m) (weight : Fin m → Branch → W) :
    ℕ → Vector W m
  | 0 => Vector.replicate m 0
  | n+1 =>
    let previous := allowanceTable next weight n
    Vector.ofFn fun s => max 0 (max (weight s J + previous[(next s J).val])
                                     (weight s K + previous[(next s K).val]))

omit [IsOrderedAddMonoid W] in
theorem allowanceTable_entry {m : ℕ} (next : Fin m → Branch → Fin m) (weight : Fin m → Branch → W)
    (n : ℕ) (s : Fin m) : (allowanceTable next weight n)[s.val] = allowance next weight n s := by
  induction n generalizing s with
  | zero => simp [allowanceTable,allowance]
  | succ n ih => simp [allowanceTable,allowance,ih]

theorem allowance_le_iff (n : ℕ) (s : S) (L : W) :
    allowance step cost n s ≤ L ↔
      ∀ w : List Branch, w.length ≤ n → score step cost s w ≤ L := by
  induction n generalizing s L with
  | zero =>
    constructor
    · intro h w hw
      obtain rfl : w = [] := List.length_eq_zero_iff.mp (by omega)
      exact h
    · exact fun h => h [] le_rfl
  | succ n ih =>
    have extra (b : Branch) : cost s b + allowance step cost n (step s b) ≤ L ↔
        ∀ w : List Branch, w.length ≤ n → cost s b + score step cost (step s b) w ≤ L := by
      simp_rw [← le_sub_iff_add_le', ih]
    rw [allowance, max_le_iff, max_le_iff, extra, extra]
    constructor
    · rintro ⟨zero,even,odd⟩ (_ | ⟨b,w⟩) hw
      · exact zero
      · have len : w.length ≤ n := by simpa using hw
        cases b
        · exact even w len
        · exact odd w len
    · intro h
      exact ⟨h [] (by simp), fun w hw => h (J::w) (by simpa using hw),
        fun w hw => h (K::w) (by simpa using hw)⟩

/-- The endpoint term retains the unused allowance on this particular segment. -/
theorem score_add_potential_le (P : S → W)
    (edge : ∀ s b, cost s b + P (step s b) ≤ P s) (s : S) (w : List Branch) :
    score step cost s w + P (endpoint step s w) ≤ P s := by
  induction w generalizing s with
  | nil => simp [score, endpoint]
  | cons b w ih =>
    rw [score, endpoint, add_assoc]
    exact (add_le_add_right (ih (step s b)) _).trans (edge s b)

private theorem nonpositive_of_bounded [Archimedean W] {C : W}
    (bounded : ∀ s w, score step cost s w ≤ C) (s : S) (w : List Branch)
    (loop : endpoint step s w = s) : score step cost s w ≤ 0 := by
  have pump (k : ℕ) : ∃ v, score step cost s v = k • score step cost s w := by
    induction k with
    | zero => exact ⟨[], by simp [score]⟩
    | succ k ih =>
      obtain ⟨v,hv⟩ := ih
      exact ⟨w++v, by rw [score_append, loop, hv, succ_nsmul, add_comm]⟩
  by_contra! positive
  obtain ⟨k,hk⟩ := Archimedean.arch (C + score step cost s w) positive
  obtain ⟨v,hv⟩ := pump k
  exact (not_lt_of_ge (hk.trans (hv ▸ bounded s v))) (lt_add_of_pos_right C positive)

variable [Fintype S]

/-- Cut out a repeated-state subword among the first |S| steps. -/
private theorem erase_loop
    (cycles : ∀ s w, w.length ≤ Fintype.card S → endpoint step s w = s → score step cost s w ≤ 0)
    (s : S) (w : List Branch) (long : Fintype.card S ≤ w.length) :
    ∃ v : List Branch, v.length < w.length ∧ score step cost s w ≤ score step cost s v := by
  let vertex (i : Fin (Fintype.card S + 1)) := endpoint step s (w.take i.val)
  obtain ⟨i,j,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt vertex (by simp)
  have ordered : ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card S ∧
      endpoint step s (w.take a) = endpoint step s (w.take b) := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨i,j,h,by have := j.isLt; omega,same⟩
    · exact ⟨j,i,h,by have := i.isLt; omega,same.symm⟩
  obtain ⟨a,b,ab,bmax,eq⟩ := ordered
  let u := w.take a
  let cycle := (w.drop a).take (b-a)
  let tail := w.drop b
  have prefixEq : u ++ cycle = w.take b := by
    dsimp [u,cycle]
    rw [← List.take_add, Nat.add_sub_of_le ab.le]
  have split : (u ++ cycle) ++ tail = w := by rw [prefixEq]; exact List.take_append_drop _ _
  have closes : endpoint step (endpoint step s u) cycle = endpoint step s u := by
    rw [← endpoint_append, prefixEq]; exact eq.symm
  have clen : cycle.length = b-a := by
    simp only [cycle,List.length_take,List.length_drop]; omega
  have nonpos := cycles _ cycle (by omega) closes
  refine ⟨u++tail, ?_, ?_⟩
  · have lens := congrArg List.length split
    simp only [List.length_append] at lens ⊢
    omega
  · conv_lhs => rw [← split, score_append, score_append, endpoint_append, closes]
    rw [score_append]
    exact add_le_add_left (add_le_of_nonpos_right nonpos) _

private theorem score_le_short_allowance
    (cycles : ∀ s w, w.length ≤ Fintype.card S → endpoint step s w = s → score step cost s w ≤ 0)
    (s : S) (w : List Branch) : score step cost s w ≤ allowance step cost (Fintype.card S-1) s := by
  by_cases short : w.length ≤ Fintype.card S - 1
  · exact ((allowance_le_iff step cost _ _ _).mp le_rfl) w short
  · obtain ⟨v,len,higher⟩ := erase_loop step cost cycles s w (by omega)
    exact higher.trans (score_le_short_allowance cycles s v)
termination_by w.length

/-- It suffices to inspect closed words of length at most |S| and open
words of length at most |S|−1. A positive closed word can be repeated. -/
theorem bounded_iff_short_cycles [Archimedean W] (C : W) :
    (∀ s w, score step cost s w ≤ C) ↔
      (∀ s w, w.length ≤ Fintype.card S → endpoint step s w = s → score step cost s w ≤ 0) ∧
      ∀ s, allowance step cost (Fintype.card S-1) s ≤ C := by
  constructor
  · intro h
    exact ⟨fun s w _ => nonpositive_of_bounded step cost h s w,
      fun s => (allowance_le_iff step cost _ s C).mpr fun w _ => h s w⟩
  · rintro ⟨cycles,short⟩ s w
    exact (score_le_short_allowance step cost cycles s w).trans (short s)

/-- A finite Bellman test for a uniform bound C. The last round tests the
edge inequalities for the least nonnegative potential; it handles arbitrary
switching and any number of cycles inside one component. -/
theorem bounded_iff_finite_potential [Archimedean W] (C : W) :
    (∀ s w, score step cost s w ≤ C) ↔
      ∀ s, let P := allowance step cost (Fintype.card S-1)
        P s ≤ C ∧ allowance step cost ((Fintype.card S-1)+1) s ≤ P s := by
  constructor
  · intro h s
    obtain ⟨cycles,cap⟩ := (bounded_iff_short_cycles step cost C).mp h
    exact ⟨cap s,(allowance_le_iff step cost _ _ _).mpr fun w _ =>
      score_le_short_allowance step cost cycles s w⟩
  · intro test
    let P := allowance step cost (Fintype.card S-1)
    have edge (s : S) (b : Branch) : cost s b + P (step s b) ≤ P s := by
      have both := (test s).2
      rw [allowance, max_le_iff, max_le_iff] at both
      cases b
      · exact both.2.1
      · exact both.2.2
    have nonneg (s : S) : 0 ≤ P s :=
      ((allowance_le_iff step cost _ s _).mp le_rfl) [] (by simp)
    intro s w
    exact (le_add_of_nonneg_right (nonneg _)).trans
      ((score_add_potential_le step cost P edge s w).trans (test s).1)

end Collatz.ParityShift
