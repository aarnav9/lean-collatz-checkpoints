module

public import ResiduePressure.PathPotential
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! The finite graph of a residue modulo q and a sliding window of h+1 parities.
Each finite graph walk is realized by an arithmetic progression. This gives a
finite test for a universal Collatz inequality with any such local score. -/

namespace Collatz.ParityShift

open Branch

instance : Fintype Branch := Fintype.ofList [J,K] (by intro b; cases b <;> simp)

abbrev WindowState (q h : ℕ) := ZMod q × (Fin (h+1) → Branch)

def parityWindow (n x : ℕ) (i : Fin n) : Branch :=
  (itinerary n x)[i.val]'(by rw [itinerary_length]; exact i.isLt)

def observe (q h x : ℕ) : WindowState q h :=
  ((x : ZMod q), parityWindow (h+1) x)

/-- The head of the window prescribes the shortcut. The new letter enters at
the far end and may be chosen freely for a finite continuation. -/
def windowStep {q h : ℕ} (s : WindowState q h) (b : Branch) : WindowState q h :=
  ((match s.2 0 with | J => s.1 | K => 3*s.1+1) * (2 : ZMod q)⁻¹,
    Fin.snoc (Fin.tail s.2) b)

private theorem ofFn_itinerary (n x : ℕ) :
    List.ofFn (parityWindow n x) = itinerary n x := by
  apply List.ext_getElem
  · simp [itinerary_length]
  · intro i hi hj
    simp [parityWindow]

private theorem shift_letters {q h : ℕ} (s : WindowState q h) (b : Branch) :
    List.ofFn (windowStep s b).2 = List.ofFn (Fin.tail s.2) ++ [b] := by
  rw [List.ofFn_succ']
  simp [windowStep, List.concat_eq_append]

variable {W : Type*} [AddCommGroup W]

/-- Add the observed weight at the actual positive-integer inputs 0 through n−1. -/
def orbitScore {q h : ℕ} (cost : WindowState q h → W) : ℕ → ℕ → W
  | 0, _ => 0
  | n+1, x => cost (observe q h x) + orbitScore cost n (T x)

private theorem trace_score {q h : ℕ} (odd : q.Coprime 2) (cost : WindowState q h → W)
    (w : List Branch) (s : WindowState q h) (x : ℕ) (res : (x : ZMod q) = s.1)
    (path : Follows (List.ofFn s.2 ++ w) x) :
    score windowStep (fun z _ => cost z) s w = orbitScore cost w.length x := by
  induction w generalizing s x with
  | nil => rfl
  | cons b w ih =>
    have front := ((follows_append _ _ _).mp path).1
    have obs : observe q h x = s := by
      apply Prod.ext res
      apply List.ofFn_injective
      have eq := word_of_follows _ _ front
      simpa only [observe,ofFn_itinerary,List.length_ofFn] using eq
    rw [List.ofFn_succ] at path
    change Follows ((s.2 0) :: (List.ofFn (Fin.tail s.2) ++ b :: w)) x at path
    have nextPath : Follows (List.ofFn (windowStep s b).2 ++ w) (T x) := by
      rw [shift_letters, List.append_assoc, List.singleton_append]
      cases branch : s.2 0 <;> rw [branch] at path <;> exact path.2
    have nextRes : (T x : ZMod q) = (windowStep s b).1 := by
      have unit := ZMod.coe_mul_inv_eq_one 2 odd.symm
      push_cast at unit
      cases branch : s.2 0 with
      | J =>
        rw [branch] at path
        have he : (2 : ZMod q) * (T x : ZMod q) = (x : ZMod q) := by
          exact_mod_cast congrArg (fun n : ℕ => (n : ZMod q)) (two_mul_T_even path.1)
        simp only [windowStep,branch]
        rw [← res, ← he, mul_comm (2 : ZMod q), mul_assoc, unit, mul_one]
      | K =>
        rw [branch] at path
        have he : (2 : ZMod q) * (T x : ZMod q) = 3*(x : ZMod q)+1 := by
          exact_mod_cast congrArg (fun n : ℕ => (n : ZMod q)) (two_mul_T_odd path.1)
        simp only [windowStep,branch]
        rw [← res, ← he, mul_comm (2 : ZMod q), mul_assoc, unit, mul_one]
    rw [score, List.length_cons, orbitScore, obs, ih _ _ nextRes nextPath]

/-- The answer is identical if we quantify over every finite symbolic walk
or over actual trajectories from positive starts above any fixed cutoff. -/
theorem orbit_bound_iff_words {q h : ℕ} (odd : q.Coprime 2)
    (cost : WindowState q h → W) [LE W] (C : W) (N : ℕ) :
    (∀ x > N, ∀ n, orbitScore cost n x ≤ C) ↔
      ∀ s w, score windowStep (fun z _ => cost z) s w ≤ C := by
  let _ : NeZero q := ⟨by rintro rfl; simp at odd⟩
  constructor
  · intro bound s w
    obtain ⟨x,hx,res,path⟩ := realize_above q s.1.val odd (List.ofFn s.2 ++ w) N
    have eq : (x : ZMod q) = s.1 :=
      ((ZMod.natCast_eq_natCast_iff _ _ _).mpr res).trans (ZMod.natCast_zmod_val _)
    rw [trace_score odd cost w s x eq path]
    exact bound x hx _
  · intro bound x _ n
    let s := observe q h x
    let w := itinerary n (T^[h+1] x)
    have path : Follows (List.ofFn s.2 ++ w) x := by
      apply (follows_append _ _ _).mpr
      exact ⟨by simpa only [s,observe,ofFn_itinerary] using follows_itinerary (h+1) x,
        by simpa only [List.length_ofFn] using follows_itinerary n (T^[h+1] x)⟩
    have hscore := bound s w
    simpa only [trace_score odd cost w s x rfl path,w,itinerary_length] using hscore

/-- An exact finite test. There are q·2^(h+1) states. Iterate the maximum
recurrence for one fewer rounds, then test the cap and one more update. -/
theorem orbit_bound_iff_finite {q h : ℕ} (odd : q.Coprime 2)
    [LinearOrder W] [IsOrderedAddMonoid W] [Archimedean W]
    (cost : WindowState q h → W) (C : W) (N : ℕ) :
    (∀ x > N, ∀ n, orbitScore cost n x ≤ C) ↔
      ∀ s, let count := q * 2^(h+1)
        let P := allowance windowStep (fun z _ => cost z) (count-1)
        P s ≤ C ∧ allowance windowStep (fun z _ => cost z) ((count-1)+1) s ≤ P s := by
  let _ : NeZero q := ⟨by rintro rfl; simp at odd⟩
  have card : Fintype.card (WindowState q h) = q * 2^(h+1) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin]
    rw [show Fintype.card Branch = 2 by decide]
  rw [orbit_bound_iff_words odd cost C N, bounded_iff_finite_potential, card]

end Collatz.ParityShift
