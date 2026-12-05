import Density.SentenceAsymptotics
import Density.RelativeTheorem
import Density.TheoremB

/-!
# The main theorems from sentence asymptotics alone

The scalar model (Appendices A–B) and the side masses are constructed in
`SeriesModel`; the asymptotics at every depth follow from those for sentences
by `SentenceAsymptotics.all_levels`. Each statement below therefore has a
single analytic hypothesis, `SentenceAsymptotics`: for r = 1/(2+√(1+2√2)),
the number of sentences of size n is asymptotic to C r^(-n) n^(-3/2) with C > 0.
This is the conclusion of the singularity analysis in the paper (the
square-root expansion and coefficient transfer at depth zero).
-/

namespace Density.Main
open Filter Topology Density Density.Comparisons Density.Packing Density.Gap Density.Witness
open Density.Sentences Density.IndexedSyntax

variable (h : SentenceAsymptotics)

/-- The counting input of the comparison theorems. -/
noncomputable abbrev A : OpenCounts SeriesModel.model := OpenCounts.ofSentences h

/-- Theorem A: uniform convergence over all events to the limiting measure,
with total mass one. -/
theorem theorem_A :
    let c := fun m => SeriesModel.model.d m * (A h).scale
    HasSum (w SeriesModel.r c) 1 ∧
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ E : Meaning → Bool,
      |Empirical.freq (Sentences.sentences n) (fun f => E (denote f)) -
        RealLimits.classMass (w SeriesModel.r c) (label ∘ indexedContext) E| < ε := by
  intro c
  have hr := SeriesModel.r_pos
  have hr1 : SeriesModel.r ≤ 1 := SeriesModel.r_lt_one.le
  have hc (j : ℕ) : 0 < c j :=
    mul_pos (by rw [SeriesModel.model_d]; exact SeriesModel.amp_pos j) (A h).pos
  have bal (m : ℕ) : 2*(SeriesModel.r*c (m+1)/c m)+SeriesModel.r*(1+4*SeriesModel.v m) = 1 := by
    have e := SeriesModel.model.balance m
    have d0 : SeriesModel.model.d m ≠ 0 := by rw [SeriesModel.model_d]; exact (SeriesModel.amp_pos m).ne'
    simp only [c]; rw [e]
    rw [SeriesModel.model_r, SeriesModel.model_a]
    field_simp [hr.ne', (A h).pos.ne']; ring
  exact ⟨weight_sum _ hr hr1 c SeriesModel.v hc SeriesModel.sides bal,
    total_variation_of_counting _ hr hr1 c SeriesModel.v hc (A h).count SeriesModel.sides bal⟩

/-- Theorem B for classes of nonempty relational models. -/
theorem theorem_B (K : RelModel.{0} → Prop) :
    let t := TheoryDensity.ofOpenCounts SeriesModel.model (A h) K
    Tendsto (frequency (theoryOf K)) atTop (𝓝 t.value) ∧
      0 < t.value ∧ t.value ≤ 1 ∧ (t.value = 1 ↔ ¬ ∃ M, K M) :=
  theorem_B_of_open_counts _ (A h) K

/-- Theorem D: the relative density, its lower bound 0.76097779 and the
separating-sentence upper bound. -/
theorem theorem_D {T U : RelModel.{0} → Prop}
    (included : ∀ p : Formula, p.Scoped 0 → theoryOf T p → theoryOf U p)
    (consistent : ∃ M, U M) :
    let t := TheoryDensity.ofOpenCounts SeriesModel.model (A h) T
    let u := TheoryDensity.ofOpenCounts SeriesModel.model (A h) U
    (∀ᶠ n : ℕ in atTop, 0 < theoremCount (theoryOf U) n) ∧
    Tendsto (fun n : ℕ => theoremCount (theoryOf T) n / theoremCount (theoryOf U) n)
      atTop (𝓝 (t.value/u.value)) ∧
    (theoryOf T irreflSentence → theoryOf T containerSentence →
      (76097779:ℝ)/100000000 < t.value/u.value) ∧
    (∀ p : Formula, p.Scoped 0 → theoryOf U p → ¬ theoryOf T p →
      t.value/u.value ≤ 1-SeriesModel.r^(p.size+1)) :=
  theoremD _ (A h) included consistent

/-- The ZF/ZFC application, with independence of graph choice as a hypothesis. -/
theorem choice {ZF ZFC : RelModel.{0} → Prop}
    (extension : ∀ M, ZFC M → ZF M) (consistent : ∃ M, ZFC M)
    (irr : theoryOf ZF irreflSentence) (cnt : theoryOf ZF containerSentence)
    (sg : ∀ M, ZF M → HasSingletons M.rel)
    (tags : ∀ M, ZF M → Choice.TagSets M.rel)
    (ac : ∀ M (hM : ZFC M), Choice.GraphChoice M.rel (tags M (extension M hM)).pair)
    (independence : ∃ M, ∃ hM : ZF M, ¬ Choice.GraphChoice M.rel (tags M hM).pair) :
    let t := TheoryDensity.ofOpenCounts SeriesModel.model (A h) ZF
    let u := TheoryDensity.ofOpenCounts SeriesModel.model (A h) ZFC
    (76097779:ℝ)/100000000 < t.value/u.value ∧ t.value/u.value ≤ 1-SeriesModel.r^96 ∧
      1-SeriesModel.r^96 < 1 :=
  choice_of_open_counts _ (A h) extension consistent irr cnt sg tags ac independence

/-- The chain of large-cardinal comparisons, with the proper extensions as
hypotheses. -/
theorem chain {Z Inacc Meas Super : RelModel.{0} → Prop}
    (ZI : Proper Z Inacc) (IM : Proper Inacc Meas) (MS : Proper Meas Super)
    (consistent : ∃ M, Super M) (irr : theoryOf Z irreflSentence)
    (cnt : theoryOf Z containerSentence) :
    let z := TheoryDensity.ofOpenCounts SeriesModel.model (A h) Z
    let i := TheoryDensity.ofOpenCounts SeriesModel.model (A h) Inacc
    let m := TheoryDensity.ofOpenCounts SeriesModel.model (A h) Meas
    let s := TheoryDensity.ofOpenCounts SeriesModel.model (A h) Super
    z.value < i.value ∧ i.value < m.value ∧ m.value < s.value ∧
    z.value/i.value < 1 ∧ z.value/m.value < z.value/i.value ∧
    z.value/s.value < z.value/m.value ∧ (76097779:ℝ)/100000000 < z.value/s.value :=
  chain_of_open_counts _ (A h) ZI IM MS consistent irr cnt

end Density.Main
