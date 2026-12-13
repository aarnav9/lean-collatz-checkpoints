module

public import RankedGap.OrbitRecords

@[expose] public section

/-! A finite-state information inequality for disjoint blocks of one integer orbit. -/

namespace Collatz.TransferPacking

open Branch Finset ParityShift ParityPacking

/-- Each state offers two positive code weights, with total weight at most one. -/
structure Code (S : Type*) where
  next : S → Branch → S
  weight : S → Branch → ℝ
  pos : ∀ r b, 0 < weight r b
  row : ∀ r, weight r J + weight r K ≤ 1

variable {S : Type*}

private noncomputable def mass (C : Code S) (r : S) : List Branch → ℝ
  | [] => 1
  | b::w => C.weight r b * mass C (C.next r b) w

private theorem mass_pos (C : Code S) (r : S) (w : List Branch) : 0 < mass C r w := by
  induction w generalizing r with
  | nil => exact zero_lt_one
  | cons b w ih => exact mul_pos (C.pos r b) (ih _)

private def prepend (b : Branch) : List Branch ↪ List Branch :=
  ⟨List.cons b, fun _ _ h => (List.cons.inj h).2⟩

private theorem prepend_apply (b : Branch) (w : List Branch) : prepend b w = b::w := rfl

private def words : ℕ → Finset (List Branch)
  | 0 => {[]}
  | m+1 => (words m).map (prepend J) ∪ (words m).map (prepend K)

private theorem mem_words (w : List Branch) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons b w ih =>
    cases b
    · exact mem_union_left _ (mem_map.mpr ⟨w, ih, rfl⟩)
    · exact mem_union_right _ (mem_map.mpr ⟨w, ih, rfl⟩)

private theorem total_mass (C : Code S) (r : S) (m : ℕ) : ∑ w ∈ words m, mass C r w ≤ 1 := by
  induction m generalizing r with
  | zero => simp [words,mass]
  | succ m ih =>
    have dis : Disjoint ((words m).map (prepend J)) ((words m).map (prepend K)) := by
      simp [Finset.disjoint_left, prepend_apply]
    rw [words, sum_union dis]
    simp only [sum_map, prepend_apply, mass, ← Finset.mul_sum]
    calc
      _ ≤ C.weight r J * 1 + C.weight r K * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (ih _) (C.pos ..).le)
          (mul_le_mul_of_nonneg_left (ih _) (C.pos ..).le)
      _ ≤ _ := by simpa using C.row r

private theorem sampled_mass [Fintype S] (C : Code S) (r : ℕ → S) {m k x : ℕ}
    (separate : DistinctBlocks x m k) (small : ∀ i < k, T^[m*i] x < 2^m) :
    ∑ i ∈ range k, mass C (r i) (itinerary m (T^[m*i] x)) ≤ Fintype.card S := by
  classical
  let w i := itinerary m (T^[m*i] x)
  have inj : Set.InjOn w ↑(range k) := by
    intro i hi j hj eq
    apply separate hi hj
    have left := follows_itinerary m (T^[m*i] x)
    have right := follows_itinerary m (T^[m*j] x)
    change itinerary m (T^[m*i] x) = itinerary m (T^[m*j] x) at eq
    rw [← eq] at right
    have modEq := ((follows_iff_modEq _ _).mp left).trans ((follows_iff_modEq _ _).mp right).symm
    simpa [itinerary_length, Nat.ModEq, Nat.mod_eq_of_lt (small i (mem_range.mp hi)),
      Nat.mod_eq_of_lt (small j (mem_range.mp hj))] using modEq
  have sub : (range k).image w ⊆ words m := by
    rintro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    simpa only [w,itinerary_length] using mem_words (w i)
  calc
    _ ≤ ∑ i ∈ range k, ∑ s : S, mass C s (w i) := by
      apply sum_le_sum
      intro i _
      exact single_le_sum (f := fun s => mass C s (w i))
        (fun s _ => (mass_pos C s _).le) (mem_univ (r i))
    _ = ∑ u ∈ (range k).image w, ∑ s : S, mass C s u :=
      (sum_image (f := fun u => ∑ s : S, mass C s u) inj).symm
    _ ≤ ∑ u ∈ words m, ∑ s : S, mass C s u :=
      sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => sum_nonneg (fun s _ => (mass_pos C s u).le))
    _ = ∑ s : S, ∑ u ∈ words m, mass C s u := sum_comm
    _ ≤ ∑ _s : S, (1:ℝ) := sum_le_sum (fun s _ => total_mass C s m)
    _ = _ := by simp

def branchAt (x : ℕ) : Branch := if x%2=0 then J else K

/-- Sum an actual one-step score along a forward segment. -/
noncomputable def scoreSum (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, x => f x + scoreSum f n (T x)

private theorem split_sum (f : ℕ → ℝ) (a b x : ℕ) :
    scoreSum f (a+b) x = scoreSum f a x + scoreSum f b (T^[a] x) := by
  induction a generalizing x with
  | zero => simp [scoreSum]
  | succ a ih =>
    rw [Nat.succ_add, scoreSum, scoreSum, Function.iterate_succ_apply, ih, add_assoc]

/-- Every collection of distinct block starts below 2^m satisfies the information
bound for every positive finite-state code compatible with the orbit. Logs are natural. -/
theorem finite_orbit_information [Fintype S] [Nonempty S] (C : Code S) (state : ℕ → S)
    (compatible : ∀ y, state (T y) = C.next (state y) (branchAt y))
    (score : ℕ → ℝ) (edge : ∀ y, score y ≤ Real.log (C.weight (state y) (branchAt y)))
    {m k x : ℕ} (hk : 0 < k) (separate : DistinctBlocks x m k)
    (small : ∀ i < k, T^[m*i] x < 2^m) :
    (k:ℝ)*Real.log ((k:ℝ)/Fintype.card S) + scoreSum score (m*k) x ≤ 0 := by
  have block (n y : ℕ) :
      scoreSum score n y ≤ Real.log (mass C (state y) (itinerary n y)) := by
    induction n generalizing y with
    | zero => simp [scoreSum,itinerary,mass]
    | succ n ih =>
      change score y + scoreSum score n (T y) ≤
        Real.log (C.weight (state y) (branchAt y) * mass C (C.next (state y) (branchAt y))
          (itinerary n (T y)))
      rw [← compatible, Real.log_mul (C.pos ..).ne' (mass_pos ..).ne']
      exact add_le_add (edge _) (ih _)
  have sums (j : ℕ) : ∑ i ∈ range j, scoreSum score m (T^[m*i] x) = scoreSum score (m*j) x := by
    induction j with
    | zero => simp [scoreSum]
    | succ j ih => rw [sum_range_succ, ih, Nat.mul_succ, split_sum]
  let r i := state (T^[m*i] x)
  let w i := itinerary m (T^[m*i] x)
  let d : ℝ := Fintype.card S
  have dp : 0 < d := by dsimp [d]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card S)
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have tangent (i : ℕ) :
      Real.log ((k:ℝ)/d) + scoreSum score m (T^[m*i] x) ≤ (k/d)*mass C (r i) (w i) - 1 := by
    calc
      _ ≤ Real.log ((k:ℝ)/d) + Real.log (mass C (r i) (w i)) := add_le_add_right (block ..) _
      _ = Real.log ((k/d)*mass C (r i) (w i)) := (Real.log_mul (div_pos kp dp).ne' (mass_pos ..).ne').symm
      _ ≤ _ := Real.log_le_sub_one_of_pos (mul_pos (div_pos kp dp) (mass_pos ..))
  have all := sum_le_sum (s := range k) (fun i _ => tangent i)
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, sums] at all
  have budget := mul_le_mul_of_nonneg_left (sampled_mass C r separate small) (div_pos kp dp).le
  change (k/d)*(∑ i ∈ range k, mass C (r i) (w i)) ≤ (k/d)*d at budget
  rw [div_mul_cancel₀ _ dp.ne'] at budget
  change (k:ℝ)*Real.log ((k:ℝ)/d) + scoreSum score (m*k) x ≤ 0
  linarith only [all, budget]

/-- A positive function on the states converts a row bound on unnormalised
transition weights into admissible code weights. -/
noncomputable def transferCode (next : S → Branch → S) (raw : S → Branch → ℝ)
    (z : S → ℝ) (L : ℝ) (rawPos : ∀ r b, 0 < raw r b) (zPos : ∀ r, 0 < z r)
    (lPos : 0 < L)
    (rows : ∀ r, raw r J * z (next r J) + raw r K * z (next r K) ≤ L*z r) : Code S where
  next := next
  weight r b := raw r b * z (next r b) / (L*z r)
  pos r b := div_pos (mul_pos (rawPos ..) (zPos _)) (mul_pos lPos (zPos _))
  row r := by
    rw [← add_div, div_le_one (mul_pos lPos (zPos r))]
    exact rows r

private theorem score_coboundary (g z : ℕ → ℝ) (n x : ℕ) :
    scoreSum (fun y => g y + z (T y) - z y) n x =
      scoreSum g n x + z (T^[n] x) - z x := by
  induction n generalizing x with
  | zero => simp [scoreSum]
  | succ n ih => rw [scoreSum,scoreSum,ih,Function.iterate_succ_apply]; ring

/-- An orbit satisfies the transfer bound with both endpoint terms retained. -/
theorem finite_transfer_bound [Fintype S] [Nonempty S] (next : S → Branch → S)
    (raw : S → Branch → ℝ) (z : S → ℝ) (L : ℝ)
    (rawPos : ∀ r b, 0 < raw r b) (zPos : ∀ r, 0 < z r) (lPos : 0 < L)
    (rows : ∀ r, raw r J*z (next r J) + raw r K*z (next r K) ≤ L*z r)
    (state : ℕ → S) (compatible : ∀ y, state (T y) = next (state y) (branchAt y))
    {m k x : ℕ} (hk : 0 < k) (separate : DistinctBlocks x m k)
    (small : ∀ i < k, T^[m*i] x < 2^m) :
    (k:ℝ)*Real.log ((k:ℝ)/Fintype.card S) +
      scoreSum (fun y => Real.log (raw (state y) (branchAt y)) - Real.log L) (m*k) x ≤
        Real.log (z (state x)) - Real.log (z (state (T^[m*k] x))) := by
  let C := transferCode next raw z L rawPos zPos lPos rows
  let g y := Real.log (raw (state y) (branchAt y)) - Real.log L
  let h y := Real.log (z (state y))
  have edge (y : ℕ) : g y + h (T y) - h y ≤ Real.log (C.weight (state y) (branchAt y)) := by
    change _ ≤ Real.log (raw (state y) (branchAt y)*z (next (state y) (branchAt y))/(L*z (state y)))
    rw [← compatible, Real.log_div (mul_pos (rawPos ..) (zPos _)).ne' (mul_pos lPos (zPos _)).ne',
      Real.log_mul (rawPos ..).ne' (zPos _).ne', Real.log_mul lPos.ne' (zPos _).ne']
    dsimp [g,h]
    linarith
  have bound := finite_orbit_information C state compatible _ edge hk separate small
  rw [score_coboundary g h] at bound
  change _ + scoreSum g (m*k) x ≤ h x - h (T^[m*k] x)
  linarith

def state27 (x : ℕ) : Fin 27 := ⟨x%27, Nat.mod_lt _ (by decide)⟩

def next27 (r : Fin 27) : Branch → Fin 27
  | J => state27 (14*r.val)
  | K => state27 (14*(3*r.val+1))

private theorem actual27 (y : ℕ) : state27 (T y) = next27 (state27 y) (branchAt y) := by
  have table : ∀ i : Fin 54, state27 (T i.val) = next27 (state27 i.val) (branchAt i.val) := by decide
  have mod2 : y%54%2 = y%2 := Nat.mod_mod_of_dvd _ (by decide)
  have reduced : state27 (T y) = state27 (T (y%54)) := by
    apply Fin.ext
    change T y%27 = T (y%54)%27
    unfold T
    rw [mod2]
    split <;> omega
  have rem : state27 (y%54) = state27 y := Fin.ext (Nat.mod_mod_of_dvd _ (by decide))
  have bit : branchAt (y%54) = branchAt y := by simp only [branchAt,mod2]
  rw [reduced, table ⟨y%54,by omega⟩]
  change next27 (state27 (y%54)) (branchAt (y%54)) = _
  rw [rem,bit]

def raw27 (r : Fin 27) (b : Branch) : ℚ :=
  (if b = J then 1 else 19/10) / (if r.val = 20 then 512 else 1)

def z27 : Fin 27 → ℚ :=
  ![2000000,716662,511849,2000000,261348,436861,2000000,563828,154629,
    2000000,716958,503147,2000000,1475,436278,2000000,564974,152377,
    2000000,699555,1000,2000000,256921,402651,2000000,497723,22430]

private theorem raw27_pos (r : Fin 27) (b : Branch) : 0 < raw27 r b := by
  cases b <;> unfold raw27 <;> split_ifs <;> norm_num

/-- The rational row certificate for the visit-frequency bound at 20 mod 27.
It applies to all positive starts, including those divisible by three. -/
theorem checkpoint_rows (r : Fin 27) :
    raw27 r J * z27 (next27 r J) + raw27 r K * z27 (next27 r K) ≤ (116/59)*z27 r := by
  exact (by decide +kernel : ∀ s : Fin 27, raw27 s J * z27 (next27 s J) +
    raw27 s K * z27 (next27 s K) ≤ (116/59)*z27 s) r

/-- The finite information bound for the actual checkpoint observation. The
unnormalised weight is 19/10 on odd inputs and 1 on even inputs, with an
additional factor 1/512 on every input congruent to 20 modulo 27. -/
theorem checkpoint_information {m k x : ℕ} (hk : 0 < k) (separate : DistinctBlocks x m k)
    (small : ∀ i < k, T^[m*i] x < 2^m) :
    (k:ℝ)*Real.log ((k:ℝ)/27) +
      scoreSum (fun y => Real.log (raw27 (state27 y) (branchAt y)) - Real.log (116/59)) (m*k) x ≤
        Real.log (z27 (state27 x)) - Real.log (z27 (state27 (T^[m*k] x))) := by
  have zp : ∀ r : Fin 27, 0 < z27 r := by decide
  apply finite_transfer_bound next27 (fun r b => (raw27 r b:ℝ)) (fun r => (z27 r:ℝ))
    (116/59) _ _ (by norm_num) _ state27 actual27 hk separate small
  · intro r b
    exact_mod_cast raw27_pos r b
  · intro r
    exact_mod_cast zp r
  · intro r
    have bound := Rat.cast_le (K := ℝ) |>.mpr (checkpoint_rows r)
    push_cast at bound
    exact bound

private abbrev checkpointVisits := ResiduePressure.visits (fun x => x%27=20)

private theorem score27_eq (n x : ℕ) :
    scoreSum (fun y => Real.log (raw27 (state27 y) (branchAt y)) - Real.log (116/59)) n x =
      (oddCount (itinerary n x):ℝ)*Real.log (19/10) -
      (checkpointVisits n x:ℝ)*Real.log 512 - n*Real.log (116/59) := by
  induction n generalizing x with
  | zero => simp [scoreSum,itinerary,oddCount,checkpointVisits,ResiduePressure.visits]
  | succ n ih =>
    rw [scoreSum,ih]
    by_cases e : x%2=0 <;> by_cases t : x%27=20 <;>
      simp [raw27,state27,branchAt,e,t,itinerary,oddCount,checkpointVisits,
        ResiduePressure.visits,Real.log_div] <;> ring

/-- Count odd inputs and visits to 20 mod 27 directly, with an absolute endpoint
constant. This inequality uses natural logarithms and applies to finite paths. -/
theorem checkpoint_visit_bound {m k x : ℕ} (hk : 0 < k) (separate : DistinctBlocks x m k)
    (small : ∀ i < k, T^[m*i] x < 2^m) :
    (k:ℝ)*Real.log ((k:ℝ)/27) +
      (oddCount (itinerary (m*k) x):ℝ)*Real.log (19/10) -
      (ResiduePressure.visits (fun y => y%27=20) (m*k) x:ℝ)*Real.log 512 ≤
        (m*k:ℕ)*Real.log (116/59) + Real.log 2000 := by
  have limits : ∀ r : Fin 27, (1000:ℚ) ≤ z27 r ∧ z27 r ≤ 2000000 := by decide +kernel
  let i := state27 x
  let j := state27 (T^[m*k] x)
  have lo : (1000:ℝ) ≤ z27 j := by exact_mod_cast (limits j).1
  have hi : (z27 i:ℝ) ≤ 2000000 := by exact_mod_cast (limits i).2
  have pos : 0 < (z27 j:ℝ) := by linarith
  have pos' : 0 < (z27 i:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) (limits i).1)
  have ratio : (z27 i:ℝ)/z27 j ≤ 2000 := (div_le_iff₀ pos).mpr (by linarith)
  have bound := Real.log_le_log (div_pos pos' pos) ratio
  rw [Real.log_div pos'.ne' pos.ne'] at bound
  have info := checkpoint_information hk separate small
  rw [score27_eq] at info
  change _ ≤ Real.log (z27 i) - Real.log (z27 j) at info
  dsimp only [checkpointVisits] at info
  linarith only [info,bound]

end Collatz.TransferPacking
