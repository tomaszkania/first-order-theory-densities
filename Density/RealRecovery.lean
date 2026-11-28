import Density.Recovery
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Single-summand decoding with real limits and rational oracle answers

This file specialises the executable search to the paper's actual comparison
of rational numbers. The density is an infinite sum, and the lower stream
is assumed to approximate the sum obtained by removing **one index only**.
Whether any other representative is equivalent to the queried sentence is
irrelevant.
-/

open Filter Topology
open scoped BigOperators

namespace Density.RealRecovery

/-- Compare rational values only; the unknown density is never queried for
an exact equality or supplied as a computational input. -/
def stage (seen : ℕ → Bool) (lower upper : ℕ → ℚ) (r : ℚ) (s : ℕ) : Option Bool :=
  if seen s then some true
  else if upper s < lower s + r then some false else none

/-- Delete the distinguished context's contribution, not its equivalence class. -/
noncomputable def omitted (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑' n, if n = i then 0 else a n

/-- Semantic specification for the computable streams and a rational number
strictly between zero and the known positive weight. No convergence rate is
assumed for the lower stream. -/
structure Data (P : Prop) (a : ℕ → ℝ) (i : ℕ) (weight : ℝ)
    (seen : ℕ → Bool) (lower upper : ℕ → ℚ) (r : ℚ) : Prop where
  summable : Summable a
  termYes : P → a i = weight
  termNo : ¬ P → a i = 0
  gapPos : 0 < (r : ℝ)
  gapLt : (r : ℝ) < weight
  seenSound : ∀ s, seen s = true → P
  seenComplete : P → ∃ s, seen s = true
  lowerBound : ∀ s, (lower s : ℝ) ≤ omitted a i
  upperBound : ∀ s, (∑' n, a n) ≤ (upper s : ℝ)
  lowerLimit : Tendsto (fun s => (lower s : ℝ)) atTop (𝓝 (omitted a i))
  upperLimit : Tendsto (fun s => (upper s : ℝ)) atTop (𝓝 (∑' n, a n))

variable {P : Prop} {a : ℕ → ℝ} {i : ℕ} {weight : ℝ} {seen : ℕ → Bool}
  {lower upper : ℕ → ℚ} {r : ℚ}

private theorem split_sum (h : Data P a i weight seen lower upper r) :
    ∑' n, a n = a i + omitted a i :=
  h.summable.tsum_eq_add_tsum_ite i

/-- The threshold test cannot generate a false negative. -/
theorem stage_sound (h : Data P a i weight seen lower upper r)
    {s : ℕ} {b : Bool} (ans : stage seen lower upper r s = some b) :
    (b = true ↔ P) := by
  by_cases e : seen s = true
  · simp [stage, e] at ans
    subst b
    exact ⟨fun _ => h.seenSound s e, fun _ => rfl⟩
  · by_cases v : upper s < lower s + r
    · simp [stage, e, v] at ans
      subst b
      simp only [Bool.false_eq_true, false_iff]
      intro p
      have hv : (upper s : ℝ) < (lower s : ℝ) + (r : ℝ) := by exact_mod_cast v
      linarith [h.lowerBound s, h.upperBound s, split_sum h, h.termYes p, h.gapLt]
    · simp [stage, e, v] at ans

/-- Under non-theoremhood, the rational threshold test eventually answers
because both approximants tend to the same real, with positive slack r. -/
theorem eventually_answers (h : Data P a i weight seen lower upper r) :
    ∃ s b, stage seen lower upper r s = some b := by
  by_cases p : P
  · obtain ⟨s,hs⟩ := h.seenComplete p
    exact ⟨s,true,by simp [stage,hs]⟩
  · have e := split_sum h
    rw [h.termNo p,zero_add] at e
    have lp : 0 < (r : ℝ)/3 := by linarith [h.gapPos]
    obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp h.lowerLimit _ lp
    obtain ⟨m,hm⟩ := Metric.tendsto_atTop.mp h.upperLimit _ lp
    let s := max n m
    have hl := hn s (le_max_left _ _)
    have hu := hm s (le_max_right _ _)
    simp only [Real.dist_eq, abs_lt] at hl hu
    have hv : (upper s : ℝ) < (lower s : ℝ) + (r : ℝ) := by
      linarith [hl.1, hu.2, h.gapPos]
    have vr : upper s < lower s + r := by exact_mod_cast hv
    have ns : seen s ≠ true := fun hseen => p (h.seenSound s hseen)
    exact ⟨s,false,by simp [stage,ns,vr]⟩

/-- The oracle decision program. All sequences used by its stage function
are rational- or Boolean-valued; contributions and real limits are used
solely in its erased termination and correctness arguments. -/
def recover (seen : ℕ → Bool) (lower upper : ℕ → ℚ) (r : ℚ)
    (h : Data P a i weight seen lower upper r) : Bool :=
  (Recovery.firstAnswer (stage seen lower upper r) (eventually_answers h)).val

theorem recover_iff (h : Data P a i weight seen lower upper r) :
    recover seen lower upper r h = true ↔ P := by
  obtain ⟨s,hs⟩ :=
    (Recovery.firstAnswer (stage seen lower upper r) (eventually_answers h)).property
  exact stage_sound h hs

end Density.RealRecovery
