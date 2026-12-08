module

public import ResiduePressure.Targets
public import ResiduePressure.ParityWords

@[expose] public section

/-! Exact counts along prescribed maximal odd runs. The final even input is
included in each run. A schedule ends with one more odd input. -/

namespace Collatz.ResiduePressure

open Branch TernaryTransport

theorem visits_add (p : ℕ → Prop) [DecidablePred p] (m n x : ℕ) :
    visits p (m+n) x = visits p m x + visits p n (T^[m] x) := by
  induction m generalizing x with
  | zero => simp [visits]
  | succ m ih => simp only [Nat.succ_add, visits, ih, Function.iterate_succ_apply, Nat.add_assoc]

theorem visits_card (p : ℕ → Prop) [DecidablePred p] (n x : ℕ) :
    visits p n x = ((Finset.range n).filter fun i => p (T^[i] x)).card := by
  have sumForm (m y : ℕ) : visits p m y =
      ∑ i ∈ Finset.range m, (if p (T^[i] y) then 1 else 0 : ℕ) := by
    induction m generalizing y with
    | zero => simp [visits]
    | succ m ih =>
      rw [visits, Finset.sum_range_succ', ih]
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
      ac_rfl
  rw [sumForm, Finset.sum_boole, Nat.cast_id]

/-- Number of visits in a run starting with valuations (r,s), including its even endpoint.
Overlapping target conditions count once. -/
noncomputable def runVisits (D : Set (ℕ × ℕ)) (r s : ℕ) : ℕ := by
  classical exact ((Finset.range (r+1)).filter fun t =>
    ∃ p ∈ D, p.1+t ≤ r ∧ p.2 ≤ s+t).card

theorem visits_in_maximal_run (D : Set (ℕ × ℕ)) (x : ℕ) :
    let r := padicValNat 2 (x+1)
    let s := padicValNat 3 (x+1)
    depthTargetVisits D (r+1) x = runVisits D r s := by
  classical
  dsimp only
  unfold depthTargetVisits runVisits
  rw [visits_card]
  congr 1
  apply Finset.filter_congr
  intro t ht
  have before := Finset.mem_range.mp ht
  obtain ⟨two,three⟩ := valuations_during_maximal_run x t (by omega)
  change (∃ p ∈ D, p.1 ≤ _ ∧ p.2 ≤ _) ↔ _
  rw [two,three]
  exact exists_congr fun p => and_congr_right' (and_congr_left' (by omega))

theorem runVisits_below {D : Set (ℕ × ℕ)} {r : ℕ} (h : r < leastDepthSum D) :
    runVisits D r 0 = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  rintro t _ ⟨p,hp,ha,hb⟩
  have least : leastDepthSum D ≤ p.1+p.2 := Nat.sInf_le ⟨p,hp,rfl⟩
  omega

theorem singleton_runVisits (a b r : ℕ) (fits : a ≤ r) :
    runVisits {(a,b)} r 0 = r-a+1-b := by
  classical
  unfold runVisits
  have interval : ((Finset.range (r+1)).filter fun t =>
      ∃ p ∈ ({(a,b)} : Set (ℕ × ℕ)), p.1+t ≤ r ∧ p.2 ≤ 0+t) =
      Finset.Ico b (r-a+1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_singleton_iff,
      exists_eq_left, Nat.zero_add, Finset.mem_Ico]
    omega
  rw [interval, Nat.card_Ico]

def runWord (r : ℕ) : List Branch := List.replicate r K ++ [J]

private theorem run_depth {r x : ℕ} (path : Follows (runWord r) x) :
    padicValNat 2 (x+1) = r := by
  obtain ⟨before,after⟩ := (follows_append _ _ _).mp path
  have odd := (follows_replicate_K r x).mp before
  have even : (T^[r] x)%2 = 0 := by simpa only [List.length_replicate] using after.1
  obtain ⟨odd',even'⟩ := maximal_run_valuation x
  rcases lt_trichotomy (padicValNat 2 (x+1)) r with h | h | h
  · have := odd _ h
    omega
  · exact h
  · have := odd' _ h
    omega

/-- After r ≥ 3 odd steps and one halving the residue is 13. The exit is
visited once from residue 13 and zero times from residue zero. -/
private theorem run_counts {D : Set (ℕ × ℕ)} {r x : ℕ} (hr : 3 ≤ r)
    (start : x%27 = 0 ∨ x%27 = 13) (path : Follows (runWord r) x) :
    T^[r+1] x%27 = 13 ∧
    visits20 (r+1) x = (if x%27 = 13 then 1 else 0) ∧
    depthTargetVisits D (r+1) x = runVisits D r 0 := by
  have two := run_depth path
  have three := Valuation.zero_of_not_dvd (p := 3) (a := x+1) (by omega)
  have vals (t : ℕ) (ht : t ≤ r) : padicValNat 3 (T^[t] x+1) = t := by
    have h := (valuations_during_maximal_run x t (by omega)).2
    omega
  have atEnd : 27 ∣ T^[r] x+1 :=
    (Valuation.dvd_iff (p := 3) (n := 3) (by omega)).mpr (by rw [vals r le_rfl]; exact hr)
  have last := (maximal_run_valuation x).2
  rw [two] at last
  refine ⟨?_, ?_, by simpa only [two,three] using visits_in_maximal_run D x⟩
  · rw [Function.iterate_succ_apply']
    exact (even_twenty_six_exit last (by omega)).1
  · have first := (maximal_run_valuation x).1 0 (by omega)
    change x%2 = 1 at first
    have step := two_mul_T_odd first
    have exitAt (t : ℕ) (ht : t ≤ r) : T^[t] x%27 = 20 ↔ t = 1 ∧ x%27 = 13 := by
      constructor
      · intro hit
        have low : 1 ≤ padicValNat 3 (T^[t] x+1) := Valuation.one_le_of_dvd (by omega) (by omega)
        have high : ¬ 2 ≤ padicValNat 3 (T^[t] x+1) := fun h =>
          (show ¬ 9 ∣ T^[t] x+1 by omega) ((Valuation.dvd_iff (by omega)).mpr h)
        have index : t = 1 := by have := vals t ht; omega
        subst t
        change T x%27 = 20 at hit
        exact ⟨rfl, by omega⟩
      · rintro ⟨rfl,h⟩
        change T x%27 = 20
        omega
    unfold visits20
    rw [visits_card]
    have mask : ((Finset.range (r+1)).filter fun t => T^[t] x % 27 = 20) =
        (if x%27 = 13 then {1} else ∅) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      by_cases h : t ≤ r
      · rw [exitAt t h]
        split_ifs <;> simp_all
      · split_ifs <;> simp_all
        omega
    rw [mask]
    split_ifs <;> simp

/-- Each listed length specifies a full odd run and its halving.
The final letter is the first odd input of the next run. -/
def runSchedule : List ℕ → List Branch
  | [] => [K]
  | r :: rs => runWord r ++ runSchedule rs

@[simp] theorem runWord_length (r : ℕ) : (runWord r).length = r+1 := by simp [runWord]

theorem oddCount_replicate_K (n : ℕ) : oddCount (List.replicate n K) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, oddCount, ih]

private theorem runWord_odds (r : ℕ) : oddCount (runWord r) = r := by
  simp [runWord, oddCount_append, oddCount, oddCount_replicate_K]

private theorem tail_counts (D : Set (ℕ × ℕ)) (depths : ∀ p ∈ D, 3 ≤ p.2)
    (rs : List ℕ) (long : ∀ r ∈ rs, 3 ≤ r) {x : ℕ} (start : x%27 = 13)
    (path : Follows (runSchedule rs) x) :
    visits20 (runSchedule rs).length x = rs.length ∧
    depthTargetVisits D (runSchedule rs).length x = (rs.map (fun r => runVisits D r 0)).sum := by
  classical
  induction rs generalizing x with
  | nil =>
    have miss : x ∉ depthTarget D := by
      rintro ⟨p,hp,_,three⟩
      have := depths p hp
      have := Valuation.zero_of_not_dvd (p := 3) (a := x+1) (by omega)
      omega
    simp [runSchedule, visits20, depthTargetVisits, visits, start, miss]
  | cons r rs ih =>
    obtain ⟨block,tail⟩ := (follows_append _ _ _).mp path
    obtain ⟨finish,exits,hits⟩ := run_counts (D := D) (long r (.head _)) (.inr start) block
    simp only [runWord_length] at tail
    obtain ⟨later,rest⟩ := ih (fun t ht => long t (.tail _ ht)) finish tail
    simp only [runSchedule, List.length_append, runWord_length, List.length_cons,
      List.map_cons, List.sum_cons]
    unfold visits20 depthTargetVisits at *
    simp only [visits_add _ (r+1) (runSchedule rs).length, exits, hits, later, rest,
      ite_eq_left start, Nat.add_comm 1, and_self]

/-- Prescribing any list of long odd runs gives exact exit and valuation-target
counts, for arbitrarily large positive integers. -/
theorem schedule_witness (D : Set (ℕ × ℕ)) (depths : ∀ p ∈ D, 3 ≤ p.2)
    (r : ℕ) (rs : List ℕ) (hr : 3 ≤ r) (long : ∀ t ∈ rs, 3 ≤ t) (N : ℕ) :
    ∃ x > N, let w := runSchedule (r::rs)
      itinerary w.length x = w ∧ visits20 w.length x = rs.length ∧
      depthTargetVisits D w.length x = ((r::rs).map (fun t => runVisits D t 0)).sum := by
  classical
  obtain ⟨x,hx,res,path⟩ := ParityShift.realize_above 27 0 (by decide) (runSchedule (r::rs)) N
  have start : x%27 = 0 := res
  obtain ⟨block,tail⟩ := (follows_append _ _ _).mp path
  obtain ⟨finish,exits,hits⟩ := run_counts (D := D) hr (.inl start) block
  simp only [runWord_length] at tail
  obtain ⟨later,rest⟩ := tail_counts D depths rs long finish tail
  refine ⟨x,hx,ParityShift.word_of_follows _ _ path, ?_⟩
  simp only [runSchedule, List.length_append, runWord_length, List.map_cons, List.sum_cons]
  unfold visits20 depthTargetVisits at *
  simp only [visits_add _ (r+1) (runSchedule rs).length, exits, hits, later, rest,
    ite_eq_right (by omega : x%27 ≠ 13), Nat.zero_add, and_self]

/-- In the pressure witness, k further blocks of r odds and one even follow
the first block. This counts the letters independently of the starting state. -/
theorem repeated_schedule_excess (r first k : ℕ) (positive : 0 < r) :
    2 * oddCount (runSchedule (first :: List.replicate k r)) =
      (runSchedule (first :: List.replicate k r)).length + first + k*(r-1) := by
  have count (rs : List ℕ) :
      oddCount (runSchedule rs) = rs.sum+1 ∧
      (runSchedule rs).length = rs.sum+rs.length+1 := by
    induction rs with
    | nil => decide
    | cons t rs ih =>
      simp only [runSchedule, oddCount_append, runWord_odds, List.length_append,
        runWord_length, List.sum_cons, List.length_cons, ih.1, ih.2]
      omega
  obtain ⟨odds,len⟩ := count (first :: List.replicate k r)
  rw [odds, len]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [List.sum_cons, List.sum_replicate, nsmul_eq_mul, Nat.cast_id,
    List.length_cons, List.length_replicate, Nat.succ_sub_one, Nat.mul_succ]
  omega

end Collatz.ResiduePressure
