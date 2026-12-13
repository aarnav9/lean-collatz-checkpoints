module

public import MergerProofs.TernaryPruning
public import RankedGap

@[expose] public section

namespace Collatz.CheckpointInverseTree

/-- Exact odd count at the one signed endpoint -2. -/
def NegativeBudget (e d : ℕ) : Prop :=
  ∃ (w : List Branch) (m : ℕ), 2 ≤ m ∧ NegativePath w m 2 ∧
    oddCount w=d ∧ w.length ≤ d+e

/-- Every positive endpoint congruent to -2 to d ternary digits has precisely
the same feasibility for d odds as -2 itself. -/
theorem signed_budget_iff {a e d : ℕ} (ap : 0<a) (digits : 3^d ∣ a+1) :
    d ≤ capacity e (2*a) ↔ NegativeBudget e d := by
  have prec : 3^d ∣ 2*a+2 := by
    rw [show 2*a+2=2*(a+1) by ring]
    exact dvd_mul_of_dvd_right digits 2
  rw [capacity_iff_incoming (by positivity : 0<2*a)]
  constructor
  · intro route
    obtain ⟨w,z,_,path,hit,cnt,cost⟩ := route.exact
    obtain ⟨m,mp,neg,_,_⟩ := negative_endpoint_bound path hit prec cnt.le (le_refl 2)
    exact ⟨w,m,mp,neg,cnt,cost⟩
  · rintro ⟨w,m,_,neg,cnt,cost⟩
    obtain ⟨z,zp,path,hit,_⟩ := positive_of_negative (by positivity : 0<2*a) neg prec cnt.le
    exact ⟨w,z,zp,path,hit,cnt.ge,by omega⟩

/-- The exact gap exchanges on the paired word. The binary valuation is the
integer countdown appearing in a same-rank stage of RankedGap.Certificate. -/
theorem paired_valuations {w : List Branch} {z m n : ℕ} (zp : 0<z) (follow : Follows w z)
    (neg : NegativePath w m n) :
    padicValNat 2 (z+m) = w.length + padicValNat 2 (T^[w.length] z+n) ∧
    oddCount w + padicValNat 3 (z+m) = padicValNat 3 (T^[w.length] z+n) := by
  have eqn := paired_gap follow neg
  have hp := iterate_pos w.length z zp
  have vals (p : ℕ) [Fact p.Prime] :=
    congrArg (padicValNat p) eqn
  have evalP (p : ℕ) [Fact p.Prime] :
      padicValNat p (3^oddCount w) + padicValNat p (z+m) =
        padicValNat p (2^w.length) + padicValNat p (T^[w.length] z+n) := by
    simpa only [Valuation.mul (pow_ne_zero _ (by decide : (3:ℕ)≠0)) (by omega : z+m≠0),
      Valuation.mul (pow_ne_zero _ (by decide : (2:ℕ)≠0)) (by omega : T^[w.length] z+n≠0)] using vals p
  exact ⟨by simpa [Valuation.prime_pow, Valuation.other_prime_pow _ (by decide : 2 ≠ 3)] using evalP 2,
    by simpa [Valuation.prime_pow, Valuation.other_prime_pow _ (by decide : 3 ≠ 2)] using evalP 3⟩

theorem paired_rank_budget {w : List Branch} {z m n : ℕ} (zp : 0<z) (follow : Follows w z)
    (neg : NegativePath w m n) : w.length ≤ RankedGap.budget (z+m-1) := by
  have countdown := (paired_valuations zp follow neg).1
  have powBound := Nat.le_of_dvd (show 0<z+m by omega) (Valuation.pow_dvd (p:=2) (n:=z+m))
  unfold RankedGap.budget
  rw [Nat.sub_add_cancel (by omega : 1≤z+m)]
  apply Nat.le_log_of_pow_le (by decide)
  exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : w.length≤padicValNat 2 (z+m))).trans powBound

/-- Buy one more ternary digit than can be spent anywhere in the -2 tree
within e doublings. The probe is an ordinary positive integer. -/
def probe (e : ℕ) := 2*3^(3*e+1)-1

private theorem probe_spec (e : ℕ) : 0 < probe e ∧ 3^(3*e+1) ∣ probe e+1 := by
  have pos : 0 < 3^(3*e+1) := by positivity
  refine ⟨by dsimp [probe]; omega,2,?_⟩
  dsimp [probe]
  omega

/-- One scalar per halving budget. It measures exactly how many unspent
ternary digits a branch may leave on the table and still match the full run. -/
def negativeFrontier (e : ℕ) := capacity e (2*probe e)

private theorem power_barrier (e : ℕ) : 3^(3*e+1)*2^e < 4^(3*e+1) := by
  have p : (54:ℕ)^e ≤ 64^e := Nat.pow_le_pow_left (by decide) _
  have z : 0 < (64:ℕ)^e := by positivity
  rw [pow_succ,pow_succ,pow_mul,pow_mul]
  have combine : ((3:ℕ)^3)^e * 3 * 2^e = 54^e*3 := by
    rw [Nat.mul_right_comm,← mul_pow]; norm_num
  rw [combine]
  norm_num1
  omega

theorem negativeFrontier_le (e : ℕ) : negativeFrontier e ≤ 3*e := by
  have ⟨pos,deep⟩ := probe_spec e
  by_contra! h
  exact (power_barrier e).not_ge (postponed_odds_require_budget pos deep h)

theorem negativeBudget_iff_frontier (e d : ℕ) :
    NegativeBudget e d ↔ d ≤ negativeFrontier e := by
  have ⟨pos,deep⟩ := probe_spec e
  by_cases fits : d ≤ 3*e+1
  · exact (signed_budget_iff pos ((pow_dvd_pow 3 fits).trans deep)).symm
  · have frontier := negativeFrontier_le e
    have large : 3*e+1 ≤ d := by omega
    have positive : 0 < 3^d := by positivity
    have a : 0 < 2*3^d-1 := by omega
    have dd : 3^d ∣ (2*3^d-1)+1 := ⟨2,by omega⟩
    constructor
    · intro possible
      have cap := (signed_budget_iff a dd).2 possible
      have lower := postponed_odds_require_budget a ((pow_dvd_pow 3 large).trans dd) (large.trans cap)
      exact ((power_barrier e).not_ge lower).elim
    · omega

/-- An exact test of EVERY branch against the available all-odd run.
The choice is competitive precisely in a final interval of indices. -/
theorem branch_matches_iff {y i : ℕ} (yp : 0<y) (hi : i ≤ ternaryDepth y) (e : ℕ) :
    ternaryDepth y ≤ i + capacity e (2*rootAt i y) ↔
      ternaryDepth y-i ≤ negativeFrontier e := by
  have anc := rootAt_spec yp hi
  have remain := oddAncestor_depth anc
  have dg : 3^(ternaryDepth y-i) ∣ rootAt i y+1 :=
    (Valuation.dvd_iff (p:=3) (by omega : rootAt i y+1≠0)).2
      (show ternaryDepth y-i ≤ ternaryDepth (rootAt i y) by omega)
  rw [← negativeBudget_iff_frontier,← signed_budget_iff anc.1 dg]
  omega

/-- All deeper positive lifts agree on the exact value of the optimization,
including the last attainable odd step. -/
theorem capacity_stabilizes {a e : ℕ} (ap : 0<a) (deep : 3^(negativeFrontier e+1) ∣ a+1) :
    capacity e (2*a) = negativeFrontier e := by
  have sub := (pow_dvd_pow 3 (Nat.le_succ (negativeFrontier e))).trans deep
  have yes := (signed_budget_iff (e:=e) ap sub).trans (negativeBudget_iff_frontier e _)
  have no := (signed_budget_iff (e:=e) ap deep).trans (negativeBudget_iff_frontier e _)
  exact Nat.le_antisymm (by_contra fun h => (Nat.not_succ_le_self _) (no.1 (Nat.lt_of_not_ge h)))
    (yes.2 le_rfl)

/-- A computable recursion using at most negativeFrontier(e)+1 branches,
independent of the position and its ternary depth. -/
theorem capacity_exact_window (e y : ℕ) (yp : 0<y) :
    capacity (e+1) y =
      (Finset.Icc (ternaryDepth y-negativeFrontier e) (ternaryDepth y)).sup
        (fun i => i + capacity e (2*rootAt i y)) := by
  let h := ternaryDepth y
  let score := fun i => i + capacity e (2*rootAt i y)
  let window := Finset.Icc (h-negativeFrontier e) h
  have atEnd : h ∈ window := Finset.mem_Icc.2 ⟨Nat.sub_le _ _,le_rfl⟩
  have base : h ≤ window.sup score :=
    (Nat.le_add_right _ _).trans (Finset.le_sup (f:=score) atEnd)
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro i member
    have hi : i ≤ h := Nat.le_of_lt_succ (Finset.mem_range.mp member)
    by_cases inside : h-negativeFrontier e ≤ i
    · exact Finset.le_sup (f:=score) (Finset.mem_Icc.2 ⟨inside,hi⟩)
    · have miss := (branch_matches_iff yp hi e).not.2 (show ¬ h-i ≤ negativeFrontier e by omega)
      exact (Nat.le_of_lt (Nat.lt_of_not_ge miss)).trans base
  · apply Finset.sup_le
    intro i member
    exact capacity_branch (Finset.mem_Icc.mp member).2 e

private theorem negative_halves (k n : ℕ) : NegativePath (List.replicate k .J) (2^k*n) n := by
  induction k with
  | zero => simp [NegativePath]
  | succ k ih => rw [List.replicate_succ]; exact ⟨_,by rw [pow_succ]; ring,ih⟩

private theorem negative_append {a b : List Branch} {x y z : ℕ} (p : NegativePath a x y)
    (q : NegativePath b y z) : NegativePath (a++b) x z := by
  induction a generalizing x with
  | nil => exact (show x=y from p) ▸ q
  | cons c a ih =>
    cases c <;> obtain ⟨s,edge,rest⟩ := p <;> exact ⟨s,edge,ih rest⟩

private theorem negative_unit_step (n : ℕ) (large : 2≤n) (unit : ¬3∣n) :
    ∃ k ≤ 3, ∃ m ≥ 2, ¬3∣m ∧ 3*m=2*(2^k*n)+1 := by
  have choice : ∃ k ≤ 3, (2^k*n)%9=1 ∨ (2^k*n)%9=7 := by
    rcases (by omega : n%9=1 ∨ n%9=2 ∨ n%9=4 ∨ n%9=5 ∨ n%9=7 ∨ n%9=8) with
      h | h | h | h | h | h
    · exact ⟨0,by decide,Or.inl (by simpa using h)⟩
    · exact ⟨3,by decide,Or.inr (by norm_num; omega)⟩
    · exact ⟨2,by decide,Or.inr (by norm_num; omega)⟩
    · exact ⟨1,by decide,Or.inl (by norm_num; omega)⟩
    · exact ⟨0,by decide,Or.inr (by simpa using h)⟩
    · exact ⟨1,by decide,Or.inr (by norm_num; omega)⟩
  obtain ⟨k,bound,res⟩ := choice
  have big : 2 ≤ 2^k*n := large.trans (Nat.le_mul_of_pos_left _ (by positivity))
  exact ⟨k,bound,(2*(2^k*n)+1)/3,by omega,by omega,by omega⟩

private theorem negative_supply (v n : ℕ) (hp : 2 ≤ n) (unit : ¬ 3∣n) :
    ∃ (w : List Branch) (z : ℕ), 2 ≤ z ∧ NegativePath w z n ∧ oddCount w=v ∧ w.length≤4*v := by
  induction v generalizing n with
  | zero => exact ⟨[],n,hp,rfl,rfl,by simp⟩
  | succ v ih =>
    obtain ⟨k,short,m,mp,live,edge⟩ := negative_unit_step n hp unit
    obtain ⟨w,z,zp,path,count,cost⟩ := ih m mp live
    let suffix := Branch.K :: List.replicate k Branch.J
    have tail : NegativePath suffix m n := ⟨_,edge,negative_halves k n⟩
    have zero (j : ℕ) : oddCount (List.replicate j Branch.J)=0 := by
      induction j with | zero => rfl | succ j ih => simpa [List.replicate_succ,oddCount] using ih
    exact ⟨w++suffix,z,zp,negative_append path tail,
      by simp [suffix,TernaryTransport.oddCount_append,count,oddCount,zero],
      by simp only [List.length_append,suffix,List.length_cons,List.length_replicate]; omega⟩

/-- The signed window itself is unbounded. Every three doublings buy at least
one odd step on an incoming path to -2, at every depth. -/
theorem negativeFrontier_supply (v : ℕ) : v ≤ negativeFrontier (3*v) := by
  obtain ⟨w,z,zp,neg,count,cost⟩ := negative_supply v 2 le_rfl (by decide)
  exact (negativeBudget_iff_frontier _ _).1 ⟨w,z,zp,neg,count,by omega⟩

end Collatz.CheckpointInverseTree
