module

public import MergerProofs
public import RankedGap.OrbitRecords
public import ResiduePressure.Targets
public import ResiduePressure.ParityThreshold
public import ResiduePressure.EvenRunWeights
public import ResiduePressure.WindowFrequency
public import ResiduePressure.WindowPotential

/-!
# Main results

Aarnav Devulapalli. AI assistance from DeepSeek V4.1 Flash and GPT-6.2 Astra.
Each statement below is checked against its named proof. One odd input counts as one shortcut step.
-/

open Collatz Filter
open scoped Topology

section CheckpointMergers

open Collatz.CheckpointInverseTree

local notation "H" => inverseHalvings
local notation "M" => worstExcess
local notation "γ" => depthScale

/-- M is the worst over opening depths of the least merger excess at ternary
depth v. H is the fewest even steps on a path to 1 with v odd steps. -/
example :
    (∀ v : ℕ, 1 ≤ v →
      γ * ((H v - 4 : ℕ) : ℝ) + 2 ≤ (M v : ℝ) ∧
      M v ≤ ⌈γ * ((H v + 2 : ℕ) : ℝ)⌉₊ + 2) ∧
    sInf {c : ℝ | ∃ B : ℝ, ∀ v : ℕ, 1 ≤ v → (M v : ℝ) ≤ c * v + B} =
      γ * limsup (fun v : ℕ => (H v : ℝ) / v) atTop :=
  sharp_checkpoint_merger_theorem

/-- At any eligible clock an entire arithmetic progression of cofactors works. -/
example {r v n : ℕ} (hr : 2 ≤ r) (clock : ((H v + 2 : ℕ) : ℝ) * γ ≤ n) :
    MergerProgression r v (r + n + 2) :=
  merger_progression_at_clock hr clock

/-- Every excess at least seventeen above the depth-two minimum gives prime
cofactors at that clock for all opening depths and admissible residue classes. -/
example {v k r d u : ℕ} (hv : 1 ≤ v) (late : minExcess 2 v le_rfl + 17 ≤ k)
    (hr : 2 ≤ r) (hd : 0 < d) (away : d.Coprime 6) (unit : u.Coprime d) (N : ℕ) :
    ∃ p > N, p.Prime ∧ p ≡ u [MOD d] ∧ MergerAt r v (r + k) (3^v * p) :=
  prime_mergers_at_every_excess_from_depth_two hv late hr hd away unit N

end CheckpointMergers

/-! ## Ranked first visits -/

/-- The ranked-gap theorem bounds the first actual visit to any
target S admitting a certificate of rank at most R. -/
example {S : Set ℕ} {R : ℕ} (certificate : RankedGap.Certificate S R) (x : ℕ) (hx : 0 < x) :
    ∃ t : ℕ, T^[t] x ∈ S ∧ (∀ j < t, T^[j] x ∉ S) ∧
      (t : ℝ) ≤ (∑ i ∈ Finset.range R, (Real.log 3 / Real.log 2)^i) *
        (Real.log ((x:ℝ)+1) / Real.log 2) :=
  certificate.first_entry_geometric x hx

section ModTen

local notation "A₁₀" => ({1, 3, 9} : Finset ℕ)

/-- Every positive start has a first visit to the three decimal endings by this deadline. -/
example (x : ℕ) (hx : 0 < x) :
    ∃ t : ℕ, (T^[t] x) % 10 ∈ A₁₀ ∧ (∀ j < t, (T^[j] x) % 10 ∉ A₁₀) ∧
      (t : ℝ) ≤ 4 * Real.log (x : ℝ) / Real.log ((16 : ℝ) / 3) + 6 :=
  ContractingBlocks.q10_sharper_first_entry x hx

example : StrictMono (fun n => (ContractingBlocks.q10LowerFamily n).1) :=
  ContractingBlocks.q10LowerFamily_strictMono

/-- Each member of the inverse family first visits at 11 and satisfies the lower bound. -/
example (n : ℕ) :
    let (x, t) := ContractingBlocks.q10LowerFamily n
    n + 7 ≤ x ∧ x % 30 = 7 ∧ T^[t+1] x = 11 ∧
      (∀ j < t+1, (T^[j] x) % 10 ∉ A₁₀) ∧
      1 + (12 / (12 - RankedGap.growthExponent)) * (RankedGap.sizeLog x - 3) ≤ (t : ℝ) + 1 :=
  ContractingBlocks.q10_lower_first_entry n

/-- No choice of rank and gap works for this target at any finite rank. -/
example (R : ℕ) : ¬ Nonempty (RankedGap.Certificate {x : ℕ | x % 10 ∈ A₁₀} R) :=
  ContractingBlocks.q10_no_finite_rank R

end ModTen

/-- For any target, nested avoiding paths with unbounded excess over the
one-stage allowance on each tail obstruct every finite ranked-gap certificate. -/
example (S : Set ℕ) (start clock : ℕ → ℕ) (pos : ∀ n, 0 < start n)
    (avoid : ∀ n j, j ≤ clock n → T^[j] (start n) ∉ S)
    (link : ∀ n, ∃ d, T^[d] (start (n+1)) = start n ∧ clock (n+1) = clock n + d)
    (surplus : ∀ i A, ∃ k, RankedGap.budget (start (i+k)) + A < clock (i+k)) (R : ℕ) :
    ¬ Nonempty (RankedGap.Certificate S R) :=
  RankedGap.no_finite_rank_of_nested_paths S start clock pos avoid link surplus R

/-! ## Valuation targets -/

/-- For a nonempty collection of depth pairs, the least uniform deadline for
descent or a checkpoint is one plus the smallest sum of a pair. -/
example {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) (h : ℕ) :
    (∀ x > 1, ∃ t ≤ h, T^[t] x < x ∨ T^[t] x % 27 = 20 ∨
      T^[t] x ∈ ResiduePressure.depthTarget D) ↔ ResiduePressure.leastDepthSum D + 1 ≤ h :=
  ResiduePressure.depth_target_deadline_iff nonempty depths h

/-- The diagonal depth pair (k,k) gives the class −1 modulo 6^k. -/
example (k b : ℕ) (hk : 3 ≤ k) :
    (∀ x > 1, ∃ t ≤ b,
      T^[t] x < x ∨ T^[t] x % 27 = 20 ∨ 6 ^ k ∣ T^[t] x + 1) ↔ 2 * k + 1 ≤ b :=
  ResiduePressure.reduction_deadline_iff k b hk

/-- Theorem 3.1 counts inputs at times 0 through n−1. -/
example {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) (n x : ℕ) :
    2*oddCount (itinerary n x) ≤ n + ResiduePressure.depthTargetVisits D n x +
      (ResiduePressure.leastDepthSum D-2)*ResiduePressure.visits20 n x +
      (ResiduePressure.leastDepthSum D-1) :=
  ResiduePressure.depth_target_pressure nonempty depths n x

/-- The lower visit frequency for the entire target union on an escaping orbit
with zero visit frequency in the exit class. -/
example {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty) {x : ℕ} (hx : 0 < x)
    (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (ResiduePressure.visits20 n x : ℝ) / n) atTop (𝓝 0)) :
    2*(Real.log 2 / Real.log 3)-1 ≤
      liminf (fun n : ℕ => (ResiduePressure.depthTargetVisits D n x : ℝ) / n) atTop :=
  ResiduePressure.depth_target_liminf nonempty hx escape sparse

section ParityWindows

open ResiduePressure

/-- Weight i counts overlapping windows of i+2 even inputs. This is the
complete region of nonnegative window weights and real checkpoint coefficients. -/
example {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty)
    (depths : ∀ p ∈ D, 1 ≤ p.1 ∧ 3 ≤ p.2) (g : ℕ → ℝ) (nonneg : ∀ i, 0 ≤ g i) (u v C : ℝ) :
    (∀ x > 0, ∀ n : ℕ, 2*(oddCount (itinerary n x) : ℝ) +
        ∑ i ∈ Finset.range n, g i * EvenRunWeights.windowCount i 0 (itinerary n x) ≤
      n + u*depthTargetVisits D n x + v*visits20 n x + C) ↔
      (2*g 0+g 1 ≤ 1) ∧ (∀ k, EvenRunWeights.partialWeight g k ≤ 1) ∧
      1 ≤ u ∧ ((leastDepthSum D-2 : ℕ) : ℝ) ≤ v ∧ ((leastDepthSum D-1 : ℕ) : ℝ) ≤ C :=
  EvenRunWeights.counts_iff nonempty depths g nonneg u v C

/-- On a single escaping orbit with a sparse exit class, subtract the even-run
reward from target visits before taking the same positive lower frequency. -/
example {D : Set (ℕ × ℕ)} (nonempty : D.Nonempty) {x : ℕ} (hx : 0 < x)
    (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (visits20 n x : ℝ)/n) atTop (𝓝 0)) :
    2*(Real.log 2 / Real.log 3)-1 ≤ liminf (fun n : ℕ =>
      ((depthTargetVisits D n x : ℝ)-evenReward n x)/n) atTop :=
  even_window_sparse_liminf nonempty hx escape sparse

end ParityWindows

section DecimalVisitsAndRecords

open DecimalSwitching ParityPacking

/-- Count visits to last digits 1, 3 or 9 among the first n inputs, including
the starting value. The explicit initial cost is fixed for a given x. -/
example (n x : ℕ) (hx : 0 < x) :
    3*(n : ℝ) ≤ 12*(decimalVisits n x : ℝ) + 2*potential (x%5) + 5*Real.log x / Real.log 2 :=
  quarter_log_bound n x hx

example (x : ℕ) (hx : 0 < x) :
    (1/4 : ℝ) ≤ liminf (fun n : ℕ => (decimalVisits n x : ℝ)/n) atTop :=
  quarter_liminf x hx

example {x : ℕ} (hx : 0 < x) (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop) :
    ((4 * ParityFrequency.critical - 1)/6) ≤
      liminf (fun n : ℕ => (decimalVisits n x : ℝ)/n) atTop :=
  escaping_decimal_liminf hx escape

/-- The finite entropy estimate only compares the sampled values in this
prefix. The orbit may repeat a value later. -/
example {m k x : ℕ} (hk : 0 < k) (distinct : DistinctBlocks x m k)
    (small : ∀ i < k, T^[m*i] x < 2^m) (e : ℝ) (he : 0 < e) (he' : e < 1) :
    (k : ℝ)*Real.log k ≤ k*Real.log 5 + (k : ℝ)*Real.log 2 +
      (k : ℝ)*m*(Real.log 2/2 - Real.log (1-e)) - (lossSum (m*k) x : ℝ)*Real.log e :=
  decimal_block_entropy hk distinct small e he he'

local notation "θ" => ParityFrequency.critical

/-- With no digit-frequency hypothesis every exponent a/b below the inverse
binary entropy at θ is eventually reached by the running maximum. -/
example {x : ℕ} (hx : 0 < x) (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (a b : ℕ) (hb : 0 < b)
    (rate : a*(-(θ*Real.log θ + (1-θ)*Real.log (1-θ))) < b*Real.log 2) :
    ∀ᶠ n : ℕ in atTop, ∃ i < n, n^a ≤ (T^[i] x)^b :=
  escaping_records hx escape a b hb rate

/-- At the certified decimal visit rate, every rational exponent below two
is eventually reached by the largest value among the first n inputs. -/
example {x : ℕ} (hx : 0 < x) (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (frequency : Tendsto (fun n : ℕ => (decimalVisits n x : ℝ)/n) atTop (𝓝 escapeFloor))
    (a b : ℕ) (hb : 0 < b) (rate : a < 2*b) :
    ∀ᶠ n : ℕ in atTop, ∃ i < n, n^a ≤ (T^[i] x)^b :=
  records_at_decimal_floor hx escape frequency a b hb rate

end DecimalVisitsAndRecords
