module

public import MergerProofs.OddFibres
public import MergerProofs.FlatDepths
public import ResiduePressure.RunCounts

@[expose] public section

namespace Collatz.CheckpointInverseTree

open Branch CheckpointInverseTree
open scoped Classical

/-- All sources attaining the exact minimum at depth v, with terminal laps allowed. -/
def OptimalStart (v y : ℕ) : Prop :=
  ∃ w : List Branch, 0 < y ∧ Follows w y ∧ T^[w.length] y = 1 ∧
    oddCount w = v ∧ w.length = v + inverseHalvings v

theorem exists_optimal_start (v : ℕ) : ∃ y, OptimalStart v y := by
  obtain ⟨w,y,hp,path,hit,count,length⟩ := minimum_seed v
  have lower := inverseHalvings_le_of_path hp path hit count.ge
  have := Collatz.oddCount_le_length w
  exact ⟨y,w,hp,path,hit,count,by omega⟩

private theorem only_odds {w : List Branch} (allOdd : w.length = oddCount w) :
    w = List.replicate w.length K := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | J =>
      have := Collatz.oddCount_le_length w
      simp only [List.length_cons,oddCount] at allOdd
      omega
    | K =>
      simp only [List.length_cons,oddCount] at allOdd
      simp only [List.length_cons,List.replicate_succ]
      exact congrArg (List.cons K) (ih (by omega))

/-- A whole plateau occurs precisely when ONE optimum at its left endpoint has
enough ternary depth to prepend the entire free run. -/
theorem plateau_iff_optimal_source (v k : ℕ) :
    inverseHalvings (v+k) = inverseHalvings v ↔
      ∃ y, OptimalStart v y ∧ 3^k ∣ y+1 := by
  constructor
  · intro flat
    by_cases zero : k = 0
    · obtain ⟨y,opt⟩ := exists_optimal_start v
      exact ⟨y,opt,by simp [zero]⟩
    obtain ⟨z,w,hp,path,hit,count,length⟩ := exists_optimal_start (v+k)
    obtain ⟨a,b,rfl,_,ob⟩ := CheckpointDepthBarrier.proper_suffix_count
      (show v < oddCount w by omega)
    obtain ⟨left,right⟩ := (follows_append a b z).1 path
    let y := T^[a.length] z
    have yp : 0 < y := iterate_pos a.length z hp
    have last : T^[b.length] y = 1 := by
      simpa only [y,List.length_append,Nat.add_comm a.length,Function.iterate_add_apply] using hit
    have lower := inverseHalvings_le_of_path yp right last ob.ge
    rw [TernaryTransport.oddCount_append] at count
    rw [List.length_append,flat] at length
    have cap := Collatz.oddCount_le_length a
    have suffixCap := Collatz.oddCount_le_length b
    have ak : a.length = k := by omega
    have shape : a = List.replicate k K := ak ▸ only_odds (w := a) (by omega)
    have anc : OddAncestor k y z := ⟨hp,shape ▸ left,by simp [y,ak]⟩
    exact ⟨y,⟨b,yp,right,last,ob,by omega⟩,(oddAncestor_exists_iff yp).1 ⟨z,anc⟩⟩
  · rintro ⟨y,⟨w,yp,path,hit,count,length⟩,depth⟩
    obtain ⟨z,hp,spine,join⟩ := (oddAncestor_exists_iff yp).2 depth
    let a := List.replicate k K
    have len : a.length = k := List.length_replicate ..
    have oa : oddCount a = k := ResiduePressure.oddCount_replicate_K k
    have both : Follows (a++w) z := (follows_append a w z).2 ⟨spine,by rwa [len,join]⟩
    have last : T^[(a++w).length] z = 1 := by
      rw [List.length_append,Nat.add_comm a.length,Function.iterate_add_apply,len,join,hit]
    have total : oddCount (a++w) = v+k := by rw [TernaryTransport.oddCount_append,oa,count]; omega
    have upper := inverseHalvings_le_of_path hp both last total.ge
    rw [List.length_append,len,total,length] at upper
    have lower := CheckpointInverseTree.inverseHalvings_mono (show v ≤ v+k by omega)
    omega

open Filter in
/-- The strict coefficient test counts an actual valuation target on the sets of
optimal sources. Its quantifier over sources is existential at each depth. -/
theorem sub_two_iff_optimal_source_density :
    sInf {c : ℝ | UniformCoefficient c} < 2 ↔
      1 - 2 / depthScale < liminf (fun n : ℕ =>
        (((Finset.range n).filter fun v => ∃ y, OptimalStart v y ∧ 3 ∣ y+1).card : ℝ) / n) atTop := by
  classical
  rw [CheckpointInverseTree.coefficient_lt_two_iff_flat_density]
  have same (n : ℕ) : CheckpointInverseTree.flatDepthCount n =
      ((Finset.range n).filter fun v => ∃ y, OptimalStart v y ∧ 3 ∣ y+1).card := by
    unfold CheckpointInverseTree.flatDepthCount
    congr 1
    apply Finset.filter_congr
    intro v _
    simpa using plateau_iff_optimal_source v 1
  simp_rw [same]

end Collatz.CheckpointInverseTree
