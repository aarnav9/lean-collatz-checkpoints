module

public import MergerProofs
public import ResiduePressure.Frequency
public import ResiduePressure.ParityThreshold

/-!
# Main results

Aarnav Devulapalli, with AI assistance from DeepSeek V4.1 Flash and GPT-6.2 Astra.
Each statement below is checked against its named proof. One odd input counts as one shortcut step.
-/

open Collatz Filter
open scoped Topology

/-- The least uniform deadline for descent or one of the two checkpoint conditions. -/
example (k b : ℕ) (hk : 3 ≤ k) :
    (∀ x > 1, ∃ t ≤ b,
      T^[t] x < x ∨ T^[t] x % 27 = 20 ∨ 6 ^ k ∣ T^[t] x + 1) ↔ 2 * k + 1 ≤ b :=
  ResiduePressure.reduction_deadline_iff k b hk

/-- On an escaping orbit with zero visit frequency at 20 modulo 27, the lower
frequency of inputs equal to −1 modulo 6^k is at least 2 log(2)/log(3) − 1. -/
example {x : ℕ} (hx : 0 < x) (k : ℕ)
    (escape : Tendsto (fun n : ℕ => T^[n] x) atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (ResiduePressure.visits20 n x : ℝ) / n)
      atTop (𝓝 0)) {b : ℝ} (hb : b < 2 * (Real.log 2 / Real.log 3) - 1) :
    ∀ᶠ n : ℕ in atTop, b ≤ (ResiduePressure.deepVisits k n x : ℝ) / n :=
  ParityFrequency.deep_frequency_of_sparse_twenty hx k escape sparse hb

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
