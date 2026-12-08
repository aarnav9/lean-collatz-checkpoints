module

public import ResiduePressure.SharpPressure
public import ResiduePressure.PathPotential

@[expose] public section

/-! A finite automaton remembers up to three preceding even inputs. It charges
for overlapping all-even windows that lie entirely inside the observed word. -/

namespace Collatz.ResiduePressure

open Branch

inductive EvenWindow where
  | pair | triple | run
  deriving DecidableEq

namespace EvenWindow

/-- Pair weights are measured in half units, and triple weights in whole units. -/
def scale : EvenWindow → ℕ | pair => 2 | triple | run => 1

def memory (j : ℕ) : Fin 4 := ⟨min 3 j, by omega⟩

def advance (j : Fin 4) : Branch → Fin 4
  | K => 0
  | J => memory (j.val+1)

def mark (m : EvenWindow) (j : Fin 4) : Branch → ℕ
  | K => 0
  | J => match m with
    | pair => if 1 ≤ j.val then 1 else 0
    | triple => if 2 ≤ j.val then 1 else 0
    | run => if j.val = 1 ∨ j.val = 3 then 1 else 0

def count (m : EvenWindow) (j : Fin 4) : List Branch → ℕ
  | [] => 0
  | b :: w => m.mark j b + m.count (advance j b) w

/-- Count overlapping windows in the first n inputs, starting with empty memory. -/
def occurrences (m : EvenWindow) (n x : ℕ) := m.count 0 (itinerary n x)

/-- The run reward dominates both earlier corrections, even when the optimal
choice between pairs and triples varies between runs of the same word. -/
theorem run_dominates (n x : ℕ) :
    pair.occurrences n x ≤ 2*run.occurrences n x ∧
    triple.occurrences n x ≤ run.occurrences n x := by
  let saved (j : Fin 4) : ℕ := if j.val=2 then 1 else 0
  have edge : ∀ j b, pair.mark j b + saved (advance j b) ≤ 2*run.mark j b + saved j ∧
      triple.mark j b + saved (advance j b) ≤ run.mark j b + saved j := by
    intro j b
    cases b <;> revert j <;> decide
  have bound (w : List Branch) (j : Fin 4) :
      pair.count j w ≤ 2*run.count j w + saved j ∧ triple.count j w ≤ run.count j w + saved j := by
    induction w generalizing j with
    | nil => simp [count]
    | cons b w ih =>
      obtain ⟨p,t⟩ := ih (advance j b)
      obtain ⟨ep,et⟩ := edge j b
      simp only [count]
      omega
  exact bound (itinerary n x) 0

private def oddBit : Branch → ℕ | J => 0 | K => 1
private def nextResidue (r : ℕ) : Branch → ℕ
  | J => 14*r%27
  | K => 14*(3*r+1)%27

/-- The future allowances from six rounds on the residue and memory graph.
The edge check below is independent of how this table was found. -/
private def reserve (r : ℕ) (j : Fin 4) : ℕ :=
  match r with
  | 20 | 26 => run.mark j J
  | 13 => 1
  | 8 | 17 => (j.val+1)/2+1
  | 4 | 22 => if j.val=3 then 3 else 2
  | 2 | 5 | 11 | 14 | 23 => 2+run.mark j J
  | _ => 3

private theorem reserve_le : ∀ r : Fin 27, ∀ j, reserve r.val j ≤ 3 := by decide

private theorem edge (b : Branch) : ∀ r : Fin 27, ∀ j,
    2*oddBit b + run.mark j b + reserve (nextResidue r b) (advance j b) ≤
      1 + 2*(if r.val=20 then 1 else 0) + (if b=K ∧ r.val=26 then 1 else 0) + reserve r j := by
  cases b <;> decide

private theorem residue_budget (w : List Branch) (x : ℕ) (j : Fin 4) (path : Follows w x) :
    2*oddCount w + run.count j w +
      reserve ((T^[w.length] x)%27) (ParityShift.endpoint advance j w) ≤
    w.length + 2*visits20 w.length x + odd26Visits w.length x + reserve (x%27) j := by
  induction w generalizing x j with
  | nil => simp [oddCount,count,visits20,odd26Visits,visits,ParityShift.endpoint]
  | cons b w ih =>
    have one := edge b ⟨x%27,Nat.mod_lt _ (by decide)⟩ j
    cases b with
    | J =>
      have tail := ih (T x) (advance j J) path.2
      have even := path.1
      have next : nextResidue (x%27) J = T x%27 := by
        have := two_mul_T_even even
        change 14*(x%27)%27 = T x%27
        omega
      have hn : x%2 ≠ 1 := by omega
      simp only [List.length_cons,oddCount,count,ParityShift.endpoint,Function.iterate_succ_apply,
        visits20,odd26Visits,visits,hn,false_and,ite_false,zero_add]
      simp only [oddBit,next,reduceCtorEq,false_and,ite_false] at one
      unfold visits20 odd26Visits at tail
      omega
    | K =>
      have tail := ih (T x) (advance j K) path.2
      have odd := path.1
      have next : nextResidue (x%27) K = T x%27 := by
        have := two_mul_T_odd odd
        change 14*(3*(x%27)+1)%27 = T x%27
        omega
      simp only [List.length_cons,oddCount,count,ParityShift.endpoint,Function.iterate_succ_apply,
        visits20,odd26Visits,visits,odd,true_and]
      simp only [oddBit,next,true_and] at one
      unfold visits20 odd26Visits at tail
      omega

/-- Each alternative fits the original budget. In the run version every
second, fourth and later even in a run earns one unit. -/
theorem pressure (m : EvenWindow) {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) (n x : ℕ) :
    m.scale*(2*oddCount (itinerary n x)) + m.occurrences n x ≤
      m.scale*(n + depthTargetVisits D n x + (leastDepthSum D-2)*visits20 n x + (leastDepthSum D-1)) := by
  classical
  obtain ⟨p,hp,sum⟩ : leastDepthSum D ∈ (fun p : ℕ × ℕ => p.1+p.2) '' D := Nat.sInf_mem (nonempty.image _)
  change p.1+p.2 = leastDepthSum D at sum
  obtain ⟨ha,hb⟩ := depths p hp
  have runs := odd26_le_target_visits (· ∈ depthTarget D)
    (fun y two three => ⟨p,hp,two,three⟩) n x
  have localBudget := residue_budget _ _ 0 (follows_itinerary n x)
  have upper : reserve (x%27) 0 ≤ 3 := reserve_le ⟨x%27,Nat.mod_lt _ (by decide)⟩ 0
  have hcost : depthLoss p.1 p.2 + 2 = leastDepthSum D-2 := by unfold depthLoss; omega
  have hoff : depthLoss p.1 p.2 + 3 = leastDepthSum D-1 := by unfold depthLoss; omega
  simp only [itinerary_length] at localBudget
  change odd26Visits n x ≤ depthTargetVisits D n x + _ at runs
  rw [Nat.mul_succ] at runs
  rw [← hcost, ← hoff, Nat.add_mul]
  obtain ⟨pairs,triples⟩ := run_dominates n x
  unfold occurrences at *
  cases m <;> simp only [scale] <;> omega

end EvenWindow
end Collatz.ResiduePressure
