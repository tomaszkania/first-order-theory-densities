import Density.FinalComparison

/-! The comparison results from the unlabelled counting proposition alone.
Labelled limits, initial masses and theory densities are all constructed. -/
namespace Density.Comparisons
open Density Density.Packing Density.Witness

/-- Construct the analytic input for the fixed classifier on sentences from
the square-root counting estimates and the values of the unlabelled series. -/
noncomputable def SyntaxInput.ofOpenCounts (W : InputSound.Model) (A : OpenCounts W) : SyntaxInput :=
  let I := Density.ClassifierLimits.input_of_raw W Gap.totalCount A.base A.grow A.full
  let h := Density.ClassifierLimits.root_frequencies W I 120 120
  SyntaxInput.ofTable W A (Density.ClassifierLimits.table W 120 120) h.1 h.2

/-- Both numerical bounds for the sentence densities in two theories. -/
theorem ratio_of_open_counts (W : InputSound.Model) (A : OpenCounts W)
    {T U : RelModel.{0} → Prop} (extension : ∀ M, U M → T M) (consistent : ∃ M, U M)
    (irr : theoryOf T irreflSentence) (cnt : theoryOf T containerSentence)
    {p : Formula} (closed : p.Scoped 0) (inside : theoryOf U p) (outside : ¬theoryOf T p) :
    let t := TheoryDensity.ofOpenCounts W A T
    let u := TheoryDensity.ofOpenCounts W A U
    (76097779:ℝ)/100000000 < t.value/u.value ∧ t.value/u.value ≤ 1-W.r^(p.size+1) :=
  two_sided_of_counting (SyntaxInput.ofOpenCounts W A) A extension consistent irr cnt closed inside outside

/-- The size-95 choice witness yields the stated upper bound for ZF/ZFC. -/
theorem choice_of_open_counts (W : InputSound.Model) (A : OpenCounts W)
    {ZF ZFC : RelModel.{0} → Prop}
    (extension : ∀ M, ZFC M → ZF M) (consistent : ∃ M, ZFC M)
    (irr : theoryOf ZF irreflSentence) (cnt : theoryOf ZF containerSentence)
    (sg : ∀ M, ZF M → HasSingletons M.rel)
    (tags : ∀ M, ZF M → Choice.TagSets M.rel)
    (ac : ∀ M (h : ZFC M), Choice.GraphChoice M.rel (tags M (extension M h)).pair)
    (independence : ∃ M, ∃ h : ZF M, ¬ Choice.GraphChoice M.rel (tags M h).pair) :
    let t := TheoryDensity.ofOpenCounts W A ZF
    let u := TheoryDensity.ofOpenCounts W A ZFC
    (76097779:ℝ)/100000000 < t.value/u.value ∧ t.value/u.value ≤ 1-W.r^96 ∧ 1-W.r^96 < 1 :=
  choice_comparison (SyntaxInput.ofOpenCounts W A) _ _ extension consistent irr cnt sg tags ac independence

/-- The chain of large-cardinal comparisons, using the same unlabelled counts. -/
theorem chain_of_open_counts (W : InputSound.Model) (A : OpenCounts W)
    {Z Inacc Meas Super : RelModel.{0} → Prop}
    (ZI : Proper Z Inacc) (IM : Proper Inacc Meas) (MS : Proper Meas Super)
    (consistent : ∃ M, Super M) (irr : theoryOf Z irreflSentence) (cnt : theoryOf Z containerSentence) :
    let z := TheoryDensity.ofOpenCounts W A Z
    let i := TheoryDensity.ofOpenCounts W A Inacc
    let m := TheoryDensity.ofOpenCounts W A Meas
    let s := TheoryDensity.ofOpenCounts W A Super
    z.value < i.value ∧ i.value < m.value ∧ m.value < s.value ∧
    z.value/i.value < 1 ∧ z.value/m.value < z.value/i.value ∧
    z.value/s.value < z.value/m.value ∧ (76097779:ℝ)/100000000 < z.value/s.value :=
  large_cardinal_chain (SyntaxInput.ofOpenCounts W A) _ _ _ _ ZI IM MS consistent irr cnt

end Density.Comparisons
