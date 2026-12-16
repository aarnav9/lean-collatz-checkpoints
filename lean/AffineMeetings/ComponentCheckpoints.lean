module

public import AffineMeetings.CheckpointMeetingClocks

@[expose] public section

/-!
# The checkpoint reached by the minimum of an orbit component

Two starts lie in the same component when their forward orbits meet, with
independent clocks. A component minimum is taken over all positive starts
in the component, including every positive predecessor of its forward orbit.
-/

namespace Collatz.AffineMeetings.ComponentCheckpoints

open CheckpointMeetingClocks

private theorem meet_refl (a : ℕ) : Merges a a := ⟨a,reaches_refl a,reaches_refl a⟩

private theorem meet_symm {a b : ℕ} (h : Merges a b) : Merges b a := by
  obtain ⟨z,l,r⟩ := h
  exact ⟨z,r,l⟩

private theorem forward_order {a b c : ℕ} (ab : Reaches a b) (ac : Reaches a c) :
    Reaches b c ∨ Reaches c b := by
  obtain ⟨i,rfl⟩ := ab
  obtain ⟨j,rfl⟩ := ac
  rcases le_total i j with le | le
  · exact Or.inl ⟨j-i,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel le]⟩
  · exact Or.inr ⟨i-j,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel le]⟩

private theorem meet_trans {a b c : ℕ} (ab : Merges a b) (bc : Merges b c) : Merges a c := by
  obtain ⟨v,av,bv⟩ := ab
  obtain ⟨w,bw,cw⟩ := bc
  rcases forward_order bv bw with vw | wv
  · exact ⟨w,reaches_trans av vw,cw⟩
  · exact ⟨v,av,reaches_trans cw wv⟩

def ComponentMinimum (m : ℕ) : Prop := 0 < m ∧ ∀ z > 0, Merges z m → m ≤ z

theorem component_has_minimum {n : ℕ} (pos : 0 < n) :
    ∃ m, ComponentMinimum m ∧ Merges m n := by
  classical
  have ex : ∃ z, 0 < z ∧ Merges z n := ⟨n,pos,meet_refl n⟩
  obtain ⟨mp,mn⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex,⟨mp,fun z zp zm => Nat.find_min' ex ⟨zp,meet_trans zm mn⟩⟩,mn⟩

private theorem min_le_pred {m z y : ℕ} (h : ComponentMinimum m) (pos : 0 < z)
    (fromZ : Reaches z y) (fromM : Reaches m y) : m ≤ z := h.2 z pos ⟨y,fromZ,fromM⟩

private theorem after_run (i h : ℕ) (hp : 0 < h) :
    T^[i] (2^i*h-1)+1 = 3^i*h := by
  have a := gamma_iter_add_one i (h-1)
  rw [Nat.sub_add_cancel hp] at a
  have b := rho_iter_add_one i (h-1)
  rw [Nat.sub_add_cancel hp] at b
  rw [show 2^i*h-1=gamma^[i] (h-1) by omega,run_complete]
  exact b

private theorem two_halves (q : ℕ) : T^[2] (4*q)=q := by
  change T (T (4*q))=q
  rw [show 4*q=eta (eta q) by unfold eta; omega,T_eta,T_eta]

private theorem half_odd (q : ℕ) : T^[2] (4*q+2)=3*q+2 := by
  change T (T (4*q+2))=3*q+2
  rw [show 4*q+2=eta (gamma q) by unfold eta gamma; omega,T_eta,T_gamma]
  rfl

/-- All opening depths and all odd cores are allowed. The two binary
neighbors k and 2k+1 enter the two displayed checkpoint orbits. -/
private theorem split_paths {r h t : ℕ} (hp : 0<h) (form : 3^r*h=4*t+3) :
    T^[r+3] (2^(r+1)*h-1) = 3*t+2 ∧ T^[r+4] (2^(r+2)*h-1) = 27*t+20 := by
  have l := after_run (r+1) h hp
  have s := after_run (r+2) h hp
  rw [pow_succ' 3 r,Nat.mul_assoc 3,form] at l
  rw [show 3^(r+2)=9*3^r by rw [pow_add]; ring,Nat.mul_assoc,form] at s
  have ll : T^[r+1] (2^(r+1)*h-1)=4*(3*t+2) := by omega
  have ss : T^[r+2] (2^(r+2)*h-1)=4*(9*t+6)+2 := by omega
  rw [show r+3=2+(r+1) by omega,show r+4=2+(r+2) by omega,
    Function.iterate_add_apply T 2 (r+1),Function.iterate_add_apply T 2 (r+2),ll,ss,two_halves,half_odd]
  omega

private theorem joined_paths {r h t : ℕ} (hp : 0<h) (form : 3^r*h=4*t+1) :
    Merges (2^(r+1)*h-1) (2^(r+2)*h-1) := by
  have l := after_run (r+1) h hp
  have s := after_run (r+2) h hp
  rw [pow_succ' 3 r,Nat.mul_assoc 3,form] at l
  rw [show 3^(r+2)=9*3^r by rw [pow_add]; ring,Nat.mul_assoc,form] at s
  refine ⟨9*t+2,⟨2+(r+1),?_⟩,⟨2+(r+2),?_⟩⟩
  · rw [Function.iterate_add_apply,show T^[r+1] (2^(r+1)*h-1)=4*(3*t)+2 by omega,half_odd]
    omega
  · rw [Function.iterate_add_apply,show T^[r+2] (2^(r+2)*h-1)=4*(9*t+2) by omega,two_halves]

/-- The orbit of the least positive member of any component above one visits
the retained set itself. -/
theorem minimum_visits_test_set {m : ℕ} (hm : ComponentMinimum m) (big : 1 < m) :
    ∃ y, TestStart y ∧ Reaches m y := by
  obtain ⟨i,a,even,mi⟩ := exists_gamma_decomposition m
  have power := gamma_iter_add_one i a
  rw [← mi] at power
  have two : 2 ≤ i := by
    by_contra! small
    interval_cases i
    · simp only [pow_zero,one_mul] at power
      have me : m%2=0 := by omega
      have step := two_mul_T_even me
      have le := min_le_pred hm (T_pos hm.1) (reaches_refl (T m)) (show Reaches m (T m) from ⟨1,rfl⟩)
      omega
    · simp only [pow_one] at power
      have first := two_mul_T_odd (x:=m) (by omega)
      have second := two_mul_T_even (x:=T m) (by omega)
      have le := min_le_pred hm (T_pos (T_pos hm.1)) (reaches_refl (T (T m)))
        (show Reaches m (T (T m)) from ⟨2,rfl⟩)
      omega
  obtain ⟨r,ir⟩ := Nat.exists_eq_add_of_le two
  have ir' : i=r+2 := by omega
  let h := a+1
  have hp : 0<h := by dsimp [h]; omega
  have odd : h%2=1 := by dsimp [h]; omega
  have rep : m+1=2^(r+2)*h := by simpa only [ir'] using power
  let k := 2^(r+1)*h-1
  have basePos : 0<2^r*h := by positivity
  have powOne : 2^(r+1)*h=2*(2^r*h) := by rw [pow_succ',Nat.mul_assoc]
  have twice : 2^(r+2)*h=2*(2^(r+1)*h) := by rw [pow_succ',Nat.mul_assoc]
  have kp : 0<k := by dsimp [k]; omega
  have ksmall : k<m := by dsimp [k]; omega
  have mform : m=2^(r+2)*h-1 := by omega
  let t := 3^r*h/4
  have par : (3^r*h)%2=1 := by simp [Nat.mul_mod,Nat.pow_mod,odd]
  have forms : 3^r*h=4*t+1 ∨ 3^r*h=4*t+3 := by dsimp [t]; omega
  rcases forms with joined | split
  · exact False.elim (ksmall.not_ge (hm.2 k kp (mform ▸ joined_paths hp joined)))
  · obtain ⟨l,s⟩ := split_paths hp split
    rw [← mform] at s
    change T^[r+3] k = _ at l
    have apart : ¬ Merges (3*t+2) (27*t+20) := by
      rintro ⟨z, lz, sz⟩
      exact ksmall.not_ge (min_le_pred hm kp (reaches_trans ⟨_,l⟩ lz) (reaches_trans ⟨_,s⟩ sz))
    have keep : ClockResidual t := fun same => apart ⟨_, ⟨_,same⟩, ⟨_,rfl⟩⟩
    exact ⟨27*t+20, ⟨by omega, by rwa [show (27*t+20)/27 = t by omega]⟩, ⟨_,s⟩⟩

/-- Every positive orbit meets the orbit of a retained start, with independent clocks. -/
theorem test_set_meets_each_component {n : ℕ} (pos : 0 < n) :
    ∃ y, TestStart y ∧ Merges n y := by
  obtain ⟨m, hm, mn⟩ := component_has_minimum pos
  by_cases one : m = 1
  · subst m
    exact ⟨20, by decide, meet_trans (meet_symm mn) ⟨1, reaches_refl 1, 6, by decide⟩⟩
  obtain ⟨y, keep, hit⟩ := minimum_visits_test_set hm (by have := hm.1; omega)
  exact ⟨y, keep, meet_trans (meet_symm mn) ⟨y, hit, reaches_refl y⟩⟩

end Collatz.AffineMeetings.ComponentCheckpoints
