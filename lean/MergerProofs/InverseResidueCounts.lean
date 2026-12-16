module

public import MergerProofs.InversePrecision

@[expose] public section

/-!
# Counting ternary endpoint classes at an odd depth and halving budget

The density among positive endpoints with at least v incoming odd steps and
at most e even steps is the number of admissible classes divided by 3^v.
Padding with initial even steps gives the upper count. For a lower count
use v blocks, each K or KJ. The terminal residue modulo three identifies
the last block, then its unique predecessor lets us read the next one.

-/

namespace Collatz.CheckpointInverseTree.InverseResidueCounts

open Branch InverseWordResidues InversePrecision

/-- Endpoint of a positive representative of the word's binary start class. -/
def sampleEnd (w : List Branch) : ℕ :=
  T^[w.length] (2^w.length + ParityShift.binaryResidue w)

private theorem sample_spec (w : List Branch) : WordEndsAt w (sampleEnd w) := by
  refine ⟨_, by positivity, (ParityShift.follows_iff_modEq ..).mpr ?_, rfl⟩
  simp [Nat.ModEq]

/-- The residue shared by all positive endpoints of the word. -/
def residue (w : List Branch) := sampleEnd w % 3 ^ oddCount w

/-- The distinct endpoint residues of words with v odds and e even steps. -/
def endpointResidues (v e : ℕ) : Finset ℕ :=
  ((words (v+e) v).map residue).toFinset

private theorem pad_even {w : List Branch} {y : ℕ} (atY : WordEndsAt w y) (h : ℕ) :
    ∃ u, WordEndsAt u y ∧ oddCount u = oddCount w ∧ u.length = w.length + h := by
  induction h with
  | zero => exact ⟨w, atY, rfl, rfl⟩
  | succ h ih =>
    obtain ⟨u, ⟨x, xp, path, hit⟩, count, len⟩ := ih
    have half : T (2*x) = x := T_eta x
    refine ⟨J :: u, ⟨2*x, by positivity, ⟨by omega, by simpa only [half] using path⟩, ?_⟩,
      count, by simp [len, Nat.add_assoc]⟩
    simpa only [List.length_cons, Function.iterate_succ_apply, half] using hit

/-- Membership characterizes every positive endpoint including the least one in a class. -/
theorem mem_endpointResidues {v e y : ℕ} (yp : 0 < y) :
    y % 3^v ∈ endpointResidues v e ↔ v ≤ capacity e y := by
  rw [capacity_iff_word yp]
  constructor
  · intro h
    obtain ⟨w, listed, eqn⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨len, count⟩ := mem_words.mp listed
    have same : y ≡ sampleEnd w [MOD 3 ^ oddCount w] := by
      simpa only [Nat.ModEq, residue, count] using eqn.symm
    exact ⟨w, ⟨(word_iff_modEq (sample_spec w) yp).mpr same, by omega⟩, count⟩
  · rintro ⟨w, ⟨atY, cost⟩, count⟩
    obtain ⟨u, ends, odds, len⟩ := pad_even atY (v+e-w.length)
    have uCount := odds.trans count
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨u, mem_words.mpr ⟨by omega, uCount⟩, ?_⟩
    simpa only [residue, Nat.ModEq, uCount] using InverseWordResidues.endpoints_modEq (sample_spec u) ends

private def block : Branch → List Branch
  | J => [K]
  | K => [K, J]

-- The first list entry describes the last block, which is the first one decoded.
private def expand : List Branch → List Branch
  | [] => []
  | b :: rest => expand rest ++ block b

private theorem expand_counts (s : List Branch) :
    oddCount (expand s) = s.length ∧ (expand s).length = s.length + oddCount s := by
  induction s with
  | nil => exact ⟨rfl, rfl⟩
  | cons b s ih =>
    cases b <;> simp [expand, block, TernaryTransport.oddCount_append, oddCount, ih] <;> omega

private def scale : Branch → ℕ
  | J => 2
  | K => 4

private theorem read_block {b : Branch} {s : List Branch} {y : ℕ}
    (h : WordEndsAt (expand (b :: s)) y) :
    ∃ x, WordEndsAt (expand s) x ∧ 3*x + 1 = scale b * y := by
  obtain ⟨z, zp, path, hit⟩ := h
  obtain ⟨front, tail⟩ := (follows_append (expand s) (block b) z).mp path
  let x := T^[(expand s).length] z
  have last : T^[(block b).length] x = y := by
    simpa only [x, expand, List.length_append, Nat.add_comm (expand s).length,
      Function.iterate_add_apply] using hit
  have eqn := affine_certificate (block b) x tail
  rw [last] at eqn
  refine ⟨x, ⟨z, zp, front, rfl⟩, ?_⟩
  cases b <;> exact eqn.symm

private theorem decode_unique {s t : List Branch} {y : ℕ} (len : s.length = t.length)
    (left : WordEndsAt (expand s) y) (right : WordEndsAt (expand t) y) : s = t := by
  induction s generalizing t y with
  | nil => simpa using len.symm
  | cons b s ih =>
    cases t with
    | nil => simp at len
    | cons c t =>
      obtain ⟨x, hx, ex⟩ := read_block left
      obtain ⟨z, hz, ez⟩ := read_block right
      have counts : s.length = t.length := by simpa using len
      cases b <;> cases c <;> simp only [scale] at ex ez
      all_goals first
        | exact False.elim (by omega)
        | obtain rfl : x = z := by omega
          simp only [ih counts hx hz]

private theorem words_nodup (v e : ℕ) : (words v e).Nodup := by
  have distinct (b : Branch) : Function.Injective (List.cons b : List Branch → List Branch) :=
    fun _ _ h => (List.cons.inj h).2
  induction v generalizing e with
  | zero => cases e <;> simp [words]
  | succ v ih =>
    cases e with
    | zero => exact (ih 0).map (distinct J)
    | succ e =>
      apply List.nodup_append'.mpr
      refine ⟨(ih _).map (distinct J), (ih _).map (distinct K), ?_⟩
      intro w left right
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp left
      simp at right

private def flags (v : ℕ) : ℕ → List (List Branch)
  | 0 => words v 0
  | e+1 => flags v e ++ words v (e+1)

private theorem mem_flags {s : List Branch} {v e : ℕ} :
    s ∈ flags v e ↔ s.length = v ∧ oddCount s ≤ e := by
  induction e with
  | zero => simp [flags, mem_words]
  | succ e ih =>
    simp only [flags, List.mem_append, ih, mem_words]
    omega

private theorem flags_nodup (v e : ℕ) : (flags v e).Nodup := by
  induction e with
  | zero => exact words_nodup v 0
  | succ e ih =>
    refine List.nodup_append'.mpr ⟨ih, words_nodup .., ?_⟩
    intro s old fresh
    have := (mem_flags.mp old).2
    have := (mem_words.mp fresh).2
    omega

private theorem flags_length (v e : ℕ) :
    (flags v e).length = ∑ h ∈ Finset.range (e+1), v.choose h := by
  induction e with
  | zero => simp [flags, words_length]
  | succ e ih => rw [flags, List.length_append, ih, words_length, Finset.sum_range_succ (n := e+1)]

/-- For every depth and budget, all placements of at most e optional halvings
in v separate blocks are distinguishable. All words together give the upper bound. -/
theorem endpoint_count_bounds (v e : ℕ) :
    (∑ h ∈ Finset.range (e+1), v.choose h) ≤ (endpointResidues v e).card ∧
      (endpointResidues v e).card ≤ (v+e).choose e := by
  let probe (s : List Branch) := residue (expand s)
  let probes := (flags v e).map probe
  have unique : probes.Nodup := by
    apply (flags_nodup v e).map_on
    intro s hs t ht eqn
    have lens := (mem_flags.mp hs).1.trans (mem_flags.mp ht).1.symm
    have odds : oddCount (expand s) = oddCount (expand t) :=
      (expand_counts s).1.trans (lens.trans (expand_counts t).1.symm)
    have same : sampleEnd (expand s) ≡ sampleEnd (expand t) [MOD 3 ^ oddCount (expand t)] := by
      simpa only [probe, residue, odds, Nat.ModEq] using eqn
    obtain ⟨_, xp, _, hit⟩ := sample_spec (expand s)
    exact decode_unique lens (sample_spec _) ((word_iff_modEq (sample_spec _) (hit ▸ iterate_pos _ _ xp)).mpr same)
  have sub : probes.toFinset ⊆ endpointResidues v e := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
    obtain ⟨len, marked⟩ := mem_flags.mp hs
    obtain ⟨odds, size⟩ := expand_counts s
    have ends := sample_spec (expand s)
    obtain ⟨x, xp, _, hit⟩ := ends
    have yp := hit ▸ iterate_pos (expand s).length x xp
    change sampleEnd (expand s) % 3 ^ oddCount (expand s) ∈ endpointResidues v e
    rw [odds, len, mem_endpointResidues yp, capacity_iff_word yp]
    exact ⟨expand s, ⟨sample_spec _, by omega⟩, odds.trans len⟩
  constructor
  · simpa only [List.toFinset_card_of_nodup unique, probes, List.length_map, flags_length]
      using Finset.card_le_card sub
  · simpa only [endpointResidues, List.length_map, words_length, Nat.choose_symm_add (a := v)]
      using List.toFinset_card_le ((words (v+e) v).map residue)

private theorem choose_increment (v h i : ℕ) :
    (v+i+1).choose (h+1) ≤ v.choose (h+1) + (i+1)*(v+i).choose h := by
  induction i with
  | zero => simp [Nat.choose_succ_succ, Nat.add_comm]
  | succ i ih =>
    rw [Nat.choose_succ_succ]
    have mono := Nat.choose_le_choose h (Nat.le_succ (v+i))
    have bound := Nat.mul_le_mul_left (i+1) mono
    simp only [Nat.add_succ] at ih bound ⊢
    nlinarith only [ih, bound]

/-- The relative loss from words that specify the same residue is at most
e²/(v+e). In particular the fraction of distinct classes tends to one whenever
e²=o(v), including budgets growing with v. This is relative to the word count. -/
theorem collision_bound (v e : ℕ) :
    (v+e) * ((v+e).choose e - (endpointResidues v e).card) ≤ e^2 * (v+e).choose e := by
  obtain ⟨sumBound, upper⟩ := endpoint_count_bounds v e
  have lower : v.choose e ≤ (endpointResidues v e).card := le_trans
    (Finset.single_le_sum (f := v.choose) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self e))) sumBound
  cases e with
  | zero =>
    have eqn : (endpointResidues v 0).card = 1 := le_antisymm
      (by simpa only [Nat.choose_zero_right] using upper) (by simpa only [Nat.choose_zero_right] using lower)
    simp [eqn]
  | succ e =>
    have inc : (v+(e+1)).choose (e+1) ≤ v.choose (e+1) + (e+1)*(v+e).choose e := by
      simpa only [Nat.add_assoc] using choose_increment v e e
    have loss : (v+(e+1)).choose (e+1) - (endpointResidues v (e+1)).card ≤
        (e+1)*(v+e).choose e := by omega
    calc
      _ ≤ (v+(e+1)) * ((e+1)*(v+e).choose e) := Nat.mul_le_mul_left _ loss
      _ = (e+1)*((v+e+1)*(v+e).choose e) := by ring
      _ = _ := by rw [Nat.add_one_mul_choose_eq, Nat.add_assoc v e 1]; ring

open Filter Topology in
/-- For a varying budget with e(v)²/v tending to zero, the number of occupied
classes is asymptotic to the total number of candidate words. -/
theorem sparse_budget_limit (e : ℕ → ℕ)
    (sparse : Tendsto (fun v : ℕ => (e v : ℝ)^2 / v) atTop (𝓝 0)) :
    Tendsto (fun v : ℕ => ((endpointResidues v (e v)).card : ℝ) / ((v+e v).choose (e v) : ℝ))
      atTop (𝓝 1) := by
  have lo : Tendsto (fun v : ℕ => 1 - (e v : ℝ)^2 / v) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub sparse
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with v hv
    let C := (v+e v).choose (e v)
    let R := (endpointResidues v (e v)).card
    have fits : R ≤ C := (endpoint_count_bounds v (e v)).2
    have lhs : v * (C-R) ≤ (e v)^2*C :=
      (Nat.mul_le_mul_right _ (Nat.le_add_right v (e v))).trans (collision_bound v (e v))
    have real := (show (v : ℝ) * ((C-R : ℕ) : ℝ) ≤ (e v : ℝ)^2 * C by exact_mod_cast lhs)
    rw [Nat.cast_sub fits] at real
    have vp : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
    have cp : (0 : ℝ) < C := by exact_mod_cast Nat.choose_pos (Nat.le_add_left (e v) v)
    change 1 - (e v : ℝ)^2 / v ≤ (R : ℝ) / C
    field_simp
    nlinarith only [real]
  · apply Eventually.of_forall
    intro v
    apply (div_le_one (by exact_mod_cast Nat.choose_pos (Nat.le_add_left (e v) v))).mpr
    exact_mod_cast (endpoint_count_bounds v (e v)).2

end Collatz.CheckpointInverseTree.InverseResidueCounts
