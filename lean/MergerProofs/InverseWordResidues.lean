module

public import ResiduePressure.ParityWords
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace Collatz.CheckpointInverseTree

/-- Positive realizability of a prescribed chronological word ending at y. -/
def WordEndsAt (w : List Branch) (y : ℕ) : Prop :=
  ∃ x, 0 < x ∧ Follows w x ∧ T^[w.length] x = y

namespace InverseWordResidues

open Branch

/-- All chronological words of length n with exactly p odd inputs. -/
def words : ℕ → ℕ → List (List Branch)
  | 0, 0 => [[]]
  | 0, _+1 => []
  | n+1, 0 => (words n 0).map (J :: ·)
  | n+1, p+1 => (words n (p+1)).map (J :: ·) ++ (words n p).map (K :: ·)

theorem mem_words {w : List Branch} {n p : ℕ} :
    w ∈ words n p ↔ w.length = n ∧ oddCount w = p := by
  induction n generalizing p w with
  | zero =>
    cases p <;> cases w <;> simp [words,oddCount]
  | succ n ih =>
    cases p <;> cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words,ih,oddCount]

theorem words_length (n p : ℕ) : (words n p).length = n.choose p := by
  induction n generalizing p with
  | zero => cases p <;> rfl
  | succ n ih =>
    cases p <;> simp [words,ih,Nat.choose_succ_succ,Nat.add_comm]

/-- Every endpoint of a fixed word has the same ternary residue at exactly
the precision spent by the inverse odd steps. -/
theorem endpoints_modEq {w : List Branch} {y z : ℕ} (a : WordEndsAt w y) (b : WordEndsAt w z) :
    y ≡ z [MOD 3^oddCount w] := by
  obtain ⟨x,_,px,hx⟩ := a
  obtain ⟨u,_,pu,hu⟩ := b
  have first := affine_certificate _ _ px
  have second := affine_certificate _ _ pu
  rw [hx] at first
  rw [hu] at second
  apply Nat.ModEq.cancel_left_of_coprime
    ((by decide : Nat.Coprime 3 2).pow (oddCount w) w.length)
  rw [first,second]
  simp [Nat.ModEq, Nat.add_mod]

/-- A prescribed word ending at a positive lower endpoint can be recovered
by subtracting a whole ternary period. Positivity holds for every inverse edge. -/
theorem lower_positive_endpoint {w : List Branch} {x b t : ℕ} (bp : 0<b)
    (path : Follows w x) (hit : T^[w.length] x = b+3^(oddCount w)*t) :
    ∃ z, 0<z ∧ Follows w z ∧ T^[w.length] z=b ∧ x=z+2^w.length*t := by
  induction w generalizing x t with
  | nil =>
    simp only [List.length_nil,Function.iterate_zero,Function.id_def,oddCount,pow_zero,one_mul] at hit ⊢
    exact ⟨b,bp,trivial,rfl,hit⟩
  | cons a w ih =>
    cases a with
    | J =>
      simp only [List.length_cons,Function.iterate_succ_apply,oddCount] at hit
      obtain ⟨z,zp,rest,atB,atX⟩ := ih path.2 hit
      have h0 := two_mul_T_even path.1
      have edge : T (2*z)=z := T_eta z
      refine ⟨2*z,by omega,⟨by omega,by rw [edge]; exact rest⟩,?_,?_⟩
      · simpa only [List.length_cons,Function.iterate_succ_apply,edge] using atB
      · rw [List.length_cons,pow_succ]
        nlinarith only [h0,atX]
    | K =>
      simp only [List.length_cons,Function.iterate_succ_apply,oddCount,pow_succ] at hit
      rw [Nat.mul_assoc] at hit
      obtain ⟨z,zp,rest,atB,atX⟩ := ih path.2 hit
      let shift := 2^(w.length+1)*t
      have step := two_mul_T_odd path.1
      have eqn : 3*x+1=2*z+3*shift := by
        dsimp [shift]; rw [pow_succ]; nlinarith only [atX,step]
      let u := x-shift
      have orig : x=u+shift := by dsimp [u]; omega
      have valid : 0<u ∧ 3*u+1=2*z := by omega
      have odd : u%2=1 := by omega
      have edge : T u=z := by have := two_mul_T_odd odd; omega
      exact ⟨u,valid.1,⟨odd,by rw [edge]; exact rest⟩,
        by simpa only [List.length_cons,Function.iterate_succ_apply,edge] using atB,orig⟩

/-- Over positive integers the ternary endpoint cylinder of a realized word
is exact in both directions. -/
theorem wordEndsAt_add_period (w : List Branch) (b m : ℕ) (bp : 0<b) :
    WordEndsAt w (b+3^(oddCount w)*m) ↔ WordEndsAt w b := by
  constructor
  · rintro ⟨x,_,path,hit⟩
    obtain ⟨z,zp,run,atB,_⟩ := lower_positive_endpoint bp path hit
    exact ⟨z,zp,run,atB⟩
  · rintro ⟨z,zp,run,atB⟩
    obtain ⟨path,endAt⟩ := residue_lift w z m run
    exact ⟨_,by omega,path,by simpa only [atB,Nat.add_comm (3^(oddCount w)*m) b] using endAt⟩

end InverseWordResidues
end Collatz.CheckpointInverseTree
