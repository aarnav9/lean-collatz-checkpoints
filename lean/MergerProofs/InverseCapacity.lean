module

public import MergerProofs.FlatSources

@[expose] public section

namespace Collatz.CheckpointInverseTree

open Branch CheckpointInverseTree

/-- Only indices i ≤ ternaryDepth y are used as inverse moves. -/
def rootAt (i y : ℕ) := 2^i*((y+1)/3^i)-1

@[simp] theorem rootAt_zero (y : ℕ) : rootAt 0 y = y := by simp [rootAt]

theorem rootAt_spec {i y : ℕ} (yp : 0 < y) (fits : i ≤ ternaryDepth y) :
    OddAncestor i y (rootAt i y) := by
  obtain ⟨q,hq⟩ := (Valuation.dvd_iff (p:=3) (by omega : y+1≠0)).2 fits
  have qp : 0 < q := by by_contra! hz; simp [show q = 0 by omega] at hq
  apply (oddAncestor_iff yp).2
  simp only [rootAt,hq,Nat.mul_div_cancel_left q (by positivity : 0 < 3^i),
    Nat.sub_add_cancel (by positivity : 0 < 2^i*q)]
  ring

theorem oddAncestor_depth {i y z : ℕ} (a : OddAncestor i y z) :
    ternaryDepth y = ternaryDepth z + i := by
  obtain ⟨_,run,hit⟩ := a
  have fits : i ≤ padicValNat 2 (z+1) := by
    by_contra! early
    have := (follows_replicate_K i z).1 run _ early
    have := (maximal_run_valuation z).2
    omega
  simpa only [ternaryDepth,← hit] using (valuations_during_maximal_run z i fits).2

theorem oddAncestor_unique {i y z : ℕ} (yp : 0 < y) (a : OddAncestor i y z) :
    z = rootAt i y := by
  have depth := oddAncestor_depth a
  have other := rootAt_spec yp (show i ≤ ternaryDepth y by omega)
  have eqn := ((oddAncestor_iff yp).1 a).trans ((oddAncestor_iff yp).1 other).symm
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^i) eqn
  omega

/-- The exact maximum number of inverse odd steps available with e reverse
halvings (doublings). The state is the actual integer at the end of the path. -/
def capacity : ℕ → ℕ → ℕ
  | 0, y => ternaryDepth y
  | e+1, y => (Finset.range (ternaryDepth y+1)).sup
      (fun i => i + capacity e (2*rootAt i y))

theorem capacity_branch {i y : ℕ} (hi : i ≤ ternaryDepth y) (e : ℕ) :
    i + capacity e (2*rootAt i y) ≤ capacity (e+1) y :=
  Finset.le_sup (f := fun j => j + capacity e (2*rootAt j y))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Existence of an ordinary finite parity word, with at least v odd inputs and
at most e even inputs, ending at this prescribed integer. -/
def Incoming (e v y : ℕ) : Prop :=
  ∃ (w : List Branch) (z : ℕ), 0 < z ∧ Follows w z ∧ T^[w.length] z = y ∧
    v ≤ oddCount w ∧ w.length ≤ oddCount w+e

private theorem last_halving (w : List Branch) :
    w = List.replicate w.length K ∨ ∃ a j, w = a ++ J :: List.replicate j K := by
  induction w with
  | nil => exact Or.inl rfl
  | cons b w ih =>
    rcases ih with allOdds | ⟨a,j,rfl⟩
    · cases b with
      | J => exact Or.inr ⟨[],w.length, congrArg (List.cons J) allOdds⟩
      | K => exact Or.inl (by simpa only [List.length_cons,List.replicate_succ] using congrArg (List.cons K) allOdds)
    · exact Or.inr ⟨b::a,j,rfl⟩

private theorem origin_bound {w : List Branch} {z y e : ℕ}
    (zp : 0 < z) (path : Follows w z) (hit : T^[w.length] z = y)
    (cost : w.length ≤ oddCount w+e) : oddCount w ≤ capacity e y := by
  induction e generalizing w z y with
  | zero =>
    rcases last_halving w with pure | ⟨a,j,split⟩
    · have count := congrArg oddCount pure
      rw [ResiduePressure.oddCount_replicate_K] at count
      have anc : OddAncestor w.length y z := ⟨zp,pure ▸ path,hit⟩
      have := oddAncestor_depth anc
      change oddCount w ≤ ternaryDepth y; omega
    · rw [split,List.length_append,List.length_cons,List.length_replicate,
        TernaryTransport.oddCount_append,oddCount,ResiduePressure.oddCount_replicate_K] at cost
      have := Collatz.oddCount_le_length a
      omega
  | succ e ih =>
    rcases last_halving w with pure | ⟨a,j,rfl⟩
    · have count := congrArg oddCount pure
      rw [ResiduePressure.oddCount_replicate_K] at count
      have anc : OddAncestor w.length y z := ⟨zp,pure ▸ path,hit⟩
      have dep := oddAncestor_depth anc
      have := capacity_branch (i := w.length) (show w.length ≤ ternaryDepth y by omega) e
      omega
    · let p := T^[a.length] z
      let q := T p
      obtain ⟨front,rest⟩ := (follows_append _ _ _).1 path
      have even : 2*q=p := two_mul_T_even rest.1
      have join : T^[j] q = y := by
        simpa only [p,q,List.length_append,List.length_cons,List.length_replicate,
          Nat.add_comm a.length,Function.iterate_add_apply,Function.iterate_succ_apply] using hit
      have qp : 0 < q := T_pos (iterate_pos a.length z zp)
      have anc : OddAncestor j y q := ⟨qp,rest.2,join⟩
      have yp : 0 < y := hit ▸ iterate_pos _ _ zp
      have dep := oddAncestor_depth anc
      have root := oddAncestor_unique yp anc
      simp only [List.length_append,List.length_cons,List.length_replicate,
        TernaryTransport.oddCount_append,oddCount,ResiduePressure.oddCount_replicate_K] at cost ⊢
      have left : oddCount a ≤ capacity e p := ih zp front rfl (by omega)
      have best := capacity_branch (show j ≤ ternaryDepth y by omega) e
      rw [← root,even] at best
      omega

private theorem attain_capacity (e y : ℕ) (yp : 0 < y) : Incoming e (capacity e y) y := by
  induction e generalizing y with
  | zero =>
    obtain ⟨zp,run,hit⟩ := rootAt_spec yp (le_refl (ternaryDepth y))
    exact ⟨_,_,zp,run,by simpa using hit,by simp [capacity,ResiduePressure.oddCount_replicate_K],
      by simp [ResiduePressure.oddCount_replicate_K]⟩
  | succ e ih =>
    let score := fun i => i + capacity e (2*rootAt i y)
    obtain ⟨i,member,best⟩ := Finset.exists_max_image (Finset.range (ternaryDepth y+1)) score
      ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have upper : capacity (e+1) y ≤ score i := Finset.sup_le best
    obtain ⟨rp,run,hit⟩ := rootAt_spec yp (Nat.le_of_lt_succ (Finset.mem_range.mp member))
    obtain ⟨w,z,zp,path,join,count,cost⟩ := ih (2*rootAt i y) (by positivity)
    let tail := J :: List.replicate i K
    have half : T (2*rootAt i y) = rootAt i y := T_eta _
    have rest : Follows tail (2*rootAt i y) := ⟨by omega,by rwa [half]⟩
    have last : T^[tail.length] (2*rootAt i y) = y := by
      simpa only [tail,List.length_cons,List.length_replicate,Function.iterate_succ_apply,half] using hit
    refine ⟨w++tail,z,zp,(follows_append _ _ _).2 ⟨path,join ▸ rest⟩,?_,?_,?_⟩
    · rw [List.length_append,Nat.add_comm,Function.iterate_add_apply,join,last]
    · simp only [TernaryTransport.oddCount_append,tail,oddCount,ResiduePressure.oddCount_replicate_K]
      dsimp [score] at upper; omega
    · simp only [List.length_append,tail,List.length_cons,List.length_replicate,
        TernaryTransport.oddCount_append,oddCount,ResiduePressure.oddCount_replicate_K]
      omega

theorem capacity_iff_incoming {e v y : ℕ} (yp : 0 < y) :
    v ≤ capacity e y ↔ Incoming e v y := by
  constructor
  · intro h
    obtain ⟨w,z,zp,path,hit,count,cost⟩ := attain_capacity e y yp
    exact ⟨w,z,zp,path,hit,h.trans count,cost⟩
  · rintro ⟨w,z,zp,path,hit,count,cost⟩
    exact count.trans (origin_bound zp path hit cost)

/-- This weighted inverse tree computes exactly the paper's optimizer at every
depth and budget, including paths which run around the terminal cycle. -/
theorem inverseHalvings_le_iff_capacity (v e : ℕ) :
    inverseHalvings v ≤ e ↔ v ≤ capacity e 1 := by
  rw [capacity_iff_incoming (by decide : 0 < 1)]
  constructor
  · intro h
    obtain ⟨w,z,zp,path,hit,count,cost⟩ := minimum_seed v
    exact ⟨w,z,zp,path,hit,count.ge,by omega⟩
  · rintro ⟨w,z,zp,path,hit,count,cost⟩
    have := inverseHalvings_le_of_path zp path hit count
    omega

end Collatz.CheckpointInverseTree
