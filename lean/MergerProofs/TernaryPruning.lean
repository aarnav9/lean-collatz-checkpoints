module

public import MergerProofs.InverseCapacity

@[expose] public section

namespace Collatz.CheckpointInverseTree

open Branch

/-- The same shortcut word on negative integers, writing positive magnitudes.
On an odd input m, the next magnitude s satisfies 2s+1=3m. -/
def NegativePath : List Branch → ℕ → ℕ → Prop
  | [], m, n => m=n
  | J::w, m, n => ∃ s, m=2*s ∧ NegativePath w s n
  | K::w, m, n => ∃ s, 3*m=2*s+1 ∧ NegativePath w s n

/-- Transfer an inverse word to a negative endpoint -n as long as it has not
consumed the common ternary precision. The variable m is the absolute value
of the transferred source. Every negative odd inverse edge used here contracts
absolute value by a factor at most 3/4. -/
theorem negative_endpoint_bound {z y n d : ℕ} {w : List Branch}
    (path : Follows w z) (hit : T^[w.length] z = y)
    (precision : 3^d ∣ y+n) (fits : oddCount w ≤ d) (away : 2 ≤ n) :
    ∃ m ≥ 2, NegativePath w m n ∧ 3^(d-oddCount w) ∣ z+m ∧
      4^(oddCount w)*m ≤ 3^(oddCount w)*2^(w.length-oddCount w)*n := by
  induction w generalizing z with
  | nil =>
    change z=y at hit
    exact ⟨n,away,rfl,by simpa [hit,oddCount] using precision,by simp [oddCount]⟩
  | cons b w ih =>
    have tail : T^[w.length] (T z) = y := by
      simpa only [List.length_cons,Function.iterate_succ_apply] using hit
    have remFits : oddCount w ≤ d := by cases b <;> simp only [oddCount] at fits <;> omega
    have tailPath : Follows w (T z) := by cases b <;> exact path.2
    obtain ⟨m,mp,neg,divides,bound⟩ := ih tailPath tail remFits
    have length := Collatz.oddCount_le_length w
    cases b with
    | J =>
      have half := two_mul_T_even path.1
      simp only [oddCount,List.length_cons]
      refine ⟨2*m,by omega,⟨m,rfl,neg⟩,?_,?_⟩
      · rw [show z+2*m = 2*(T z+m) by omega]
        exact dvd_mul_of_dvd_right divides _
      · rw [show w.length+1-oddCount w=(w.length-oddCount w)+1 by omega,pow_succ]
        calc
          _ = (4^oddCount w*m)*2 := by ring
          _ ≤ _ := (Nat.mul_le_mul_right 2 bound).trans_eq (by ring)
    | K =>
      simp only [oddCount] at fits
      obtain ⟨q,divq⟩ := divides
      have exp : d-oddCount w = (d-(oddCount w+1))+1 := by omega
      rw [exp,pow_succ] at divq
      let s := 3^(d-(oddCount w+1))*q
      have tern : T z + m = 3*s := by dsimp [s]; rw [divq]; ring
      have step := two_mul_T_odd path.1
      let a := (2*m+1)/3
      have inv : 3*a=2*m+1 := by dsimp [a]; omega
      have contraction : 4*a ≤ 3*m := by omega
      simp only [oddCount,List.length_cons]
      refine ⟨a,by omega,⟨m,inv,neg⟩,⟨2*q,?_⟩,?_⟩
      · calc
          z+a = 2*s := by omega
          _ = _ := by dsimp [s]; ring
      · rw [Nat.add_sub_add_right,pow_succ,pow_succ]
        calc
          _ = 4^oddCount w*(4*a) := by ring
          _ ≤ 4^oddCount w*(3*m) := Nat.mul_le_mul_left _ contraction
          _ = 3*(4^oddCount w*m) := by ring
          _ ≤ _ := (Nat.mul_le_mul_left 3 bound).trans_eq (by ring)

/-- Transport the same finite word back from the negative tree. Positivity of
the lifted odd predecessor follows from the forced residue 2 modulo 3. -/
theorem positive_of_negative {y n m d : ℕ} {w : List Branch} (yp : 0 < y)
    (path : NegativePath w m n) (precision : 3^d ∣ y+n) (fits : oddCount w ≤ d) :
    ∃ z > 0, Follows w z ∧ T^[w.length] z = y ∧ 3^(d-oddCount w) ∣ z+m := by
  induction w generalizing m with
  | nil =>
    change m = n at path
    exact ⟨y,yp,trivial,rfl,by simpa [path,oddCount] using precision⟩
  | cons b w ih =>
    have tailFits : oddCount w ≤ d := by cases b <;> simp only [oddCount] at fits <;> omega
    cases b with
    | J =>
      obtain ⟨s,rfl,rest⟩ := path
      obtain ⟨z,zp,follow,hit,divides⟩ := ih rest tailFits
      have half : T (2*z) = z := T_eta z
      refine ⟨2*z,by omega,⟨by omega,by rwa [half]⟩,?_,?_⟩
      · simpa only [List.length_cons,Function.iterate_succ_apply,half] using hit
      · rw [oddCount,← Nat.mul_add]
        exact dvd_mul_of_dvd_right divides _
    | K =>
      obtain ⟨s,edge,rest⟩ := path
      obtain ⟨z,zp,follow,hit,q,dq⟩ := ih rest tailFits
      simp only [oddCount] at fits
      have exp : d-oddCount w = d-(oddCount w+1)+1 := by omega
      rw [exp,pow_succ] at dq
      let t := 3^(d-(oddCount w+1))*q
      have tern : z+s = 3*t := by dsimp [t]; rw [dq]; ring
      let a := (2*z-1)/3
      have lift : 3*a+1=2*z := by dsimp [a]; omega
      have odd : a%2=1 := by omega
      have step : T a=z := by have := two_mul_T_odd odd; omega
      refine ⟨a,by omega,⟨odd,by rwa [step]⟩,?_,⟨2*q,?_⟩⟩
      · simpa only [List.length_cons,Function.iterate_succ_apply,step] using hit
      · change a+m = 3^(d-(oddCount w+1))*(2*q)
        calc
          _ = 2*t := by omega
          _ = _ := by dsimp [t]; ring

/-- On a parallel positive/negative pair the gap obeys exactly the two
same-rank equations of RankedGap.Certificate, at every length. -/
theorem paired_gap {w : List Branch} {z m n : ℕ} (pos : Follows w z)
    (neg : NegativePath w m n) :
    3^(oddCount w)*(z+m) = 2^w.length*(T^[w.length] z+n) := by
  induction w generalizing z m with
  | nil => simp only [NegativePath] at neg; simp [oddCount,neg]
  | cons b w ih =>
    cases b with
    | J =>
      obtain ⟨s,rfl,rest⟩ := neg
      have step := two_mul_T_even pos.1
      have gap : z+2*s=2*(T z+s) := by omega
      have tail := ih pos.2 rest
      simp only [oddCount,List.length_cons,Function.iterate_succ_apply,pow_succ]
      calc
        _ = 2*(3^(oddCount w)*(T z+s)) := by rw [gap]; ring
        _ = _ := by rw [tail]; ring
    | K =>
      obtain ⟨s,edge,rest⟩ := neg
      have step := two_mul_T_odd pos.1
      have gap : 3*(z+m)=2*(T z+s) := by omega
      have tail := ih pos.2 rest
      simp only [oddCount,List.length_cons,Function.iterate_succ_apply,pow_succ]
      rw [Nat.mul_assoc,gap,← Nat.mul_assoc,Nat.mul_comm (3^oddCount w) 2,Nat.mul_assoc,tail]
      ring

/-- An "at least" witness can always be cut to the exact odd count without
increasing its halving cost or changing its endpoint. -/
theorem Incoming.exact {e v y : ℕ} (route : Incoming e v y) :
    ∃ (w : List Branch) (z : ℕ), 0 < z ∧ Follows w z ∧ T^[w.length] z=y ∧
      oddCount w=v ∧ w.length ≤ v+e := by
  obtain ⟨w,z,zp,path,hit,odds,cost⟩ := route
  rcases eq_or_lt_of_le odds with exactCount | more
  · exact ⟨w,z,zp,path,hit,exactCount.symm,by omega⟩
  obtain ⟨a,b,rfl,_,cnt⟩ := CheckpointDepthBarrier.proper_suffix_count more
  have tail := ((follows_append a b z).1 path).2
  rw [List.length_append,Nat.add_comm a.length,Function.iterate_add_apply] at hit
  rw [List.length_append,TernaryTransport.oddCount_append,cnt] at cost
  have := Collatz.oddCount_le_length a
  exact ⟨b,_,iterate_pos a.length z zp,tail,hit,cnt,by omega⟩

/-- Abandoning d unspent ternary digits and doubling cannot recover those d
odds with e further doublings unless (4/3)^d ≤ 2^e. -/
theorem postponed_odds_require_budget {a d e : ℕ} (ap : 0 < a) (digits : 3^d ∣ a+1)
    (recover : d ≤ capacity e (2*a)) : 4^d ≤ 3^d*2^e := by
  obtain ⟨w,z,_,path,hit,cnt,cost⟩ :=
    ((capacity_iff_incoming (by positivity : 0<2*a)).1 recover).exact
  have prec : 3^d ∣ 2*a+2 := by
    rw [show 2*a+2=2*(a+1) by ring]
    exact dvd_mul_of_dvd_right digits 2
  obtain ⟨m,mp,_,_,bound⟩ := negative_endpoint_bound path hit prec cnt.le (le_refl 2)
  rw [cnt] at bound
  apply Nat.le_of_mul_le_mul_right (c:=2) _ (by decide)
  calc
    _ ≤ 4^d*m := Nat.mul_le_mul_left _ mp
    _ ≤ _ := bound
    _ ≤ _ := by gcongr; omega

/-- Exact Bellman recursion with the branches that can reach the current full
odd run. Only the final O(e) indices can contribute, regardless of depth y. -/
theorem capacity_pruned (e y : ℕ) (yp : 0 < y) :
    capacity (e+1) y =
      ((Finset.range (ternaryDepth y+1)).filter (fun i =>
        4^(ternaryDepth y-i) ≤ 3^(ternaryDepth y-i)*2^e)).sup
        (fun i => i + capacity e (2*rootAt i y)) := by
  let h := ternaryDepth y
  let choices := (Finset.range (h+1)).filter (fun i => 4^(h-i) ≤ 3^(h-i)*2^e)
  let score := fun i => i + capacity e (2*rootAt i y)
  have member : h ∈ choices := Finset.mem_filter.2 ⟨Finset.mem_range_succ_iff.2 le_rfl,
    by simp [Nat.one_le_pow]⟩
  have base : h ≤ choices.sup score := (Nat.le_add_right _ _).trans
    (Finset.le_sup (f:=score) member)
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro i hi
    change score i ≤ choices.sup score
    have within : i ≤ h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    by_cases allowed : 4^(h-i) ≤ 3^(h-i)*2^e
    · exact Finset.le_sup (f:=score) (Finset.mem_filter.2 ⟨hi,allowed⟩)
    · have anc := rootAt_spec yp within
      have leftover := oddAncestor_depth anc
      change h = ternaryDepth (rootAt i y)+i at leftover
      have digits : 3^(h-i) ∣ rootAt i y+1 :=
        (Valuation.dvd_iff (p:=3) (by omega : rootAt i y+1≠0)).2
          (show h-i ≤ ternaryDepth (rootAt i y) by omega)
      have no : ¬ h-i ≤ capacity e (2*rootAt i y) := fun recover =>
        allowed (postponed_odds_require_budget anc.1 digits recover)
      exact (show score i ≤ h by dsimp [score]; omega).trans base
  · apply Finset.sup_le
    intro i hi
    exact capacity_branch (Finset.mem_range_succ_iff.mp (Finset.mem_filter.mp hi).1) e

end Collatz.CheckpointInverseTree
