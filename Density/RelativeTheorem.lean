import Density.ClassifierComparison

/-! The three conclusions of Theorem D in one statement. Inclusion is required
only for closed theorems. In particular, the upper bound does not require the
two weak axioms, and the lower bound also applies when both theorem sets agree.
The denominator in the conditional experiment is eventually positive. -/
namespace Density.Comparisons
open Density Density.Packing Density.Gap Density.Witness Filter Topology

/-- Theorem D for the semantic theorem sets of classes of nonempty structures,
given the unlabelled counting data of Appendix A. -/
theorem theoremD (W : InputSound.Model) (A : OpenCounts W)
    {T U : RelModel.{0} → Prop}
    (included : ∀ p : Formula, p.Scoped 0 → theoryOf T p → theoryOf U p)
    (consistent : ∃ M, U M) :
    let t := TheoryDensity.ofOpenCounts W A T
    let u := TheoryDensity.ofOpenCounts W A U
    (∀ᶠ n : ℕ in atTop, 0 < theoremCount (theoryOf U) n) ∧
    Tendsto (fun n : ℕ => theoremCount (theoryOf T) n / theoremCount (theoryOf U) n)
      atTop (𝓝 (t.value/u.value)) ∧
    (theoryOf T irreflSentence → theoryOf T containerSentence →
      (76097779:ℝ)/100000000 < t.value/u.value) ∧
    (∀ p : Formula, p.Scoped 0 → theoryOf U p → ¬ theoryOf T p →
      t.value/u.value ≤ 1-W.r^(p.size+1)) := by
  classical
  let t := TheoryDensity.ofOpenCounts W A T
  let u := TheoryDensity.ofOpenCounts W A U
  let I := SyntaxInput.ofOpenCounts W A
  -- The union of the two model classes has exactly T's closed theorems.
  -- This removes the stronger assumption of literal inclusion of model classes.
  let K : RelModel.{0} → Prop := fun M => T M ∨ U M
  have extn : ∀ M, U M → K M := fun _ h => Or.inr h
  have same (p : Formula) (h : p.Scoped 0) : theoryOf K p ↔ theoryOf T p := by
    constructor
    · exact fun hk M ht => hk M (Or.inl ht)
    · intro ht M hk
      rcases hk with hT | hU
      · exact ht M hT
      · exact included p h ht M hU
  have fibre (n : ℕ) : theorems (theoryOf K) n = theorems (theoryOf T) n := by
    ext p
    simp only [theorems, Finset.mem_filter]
    constructor
    · rintro ⟨s,h⟩; exact ⟨s,(same p (mem_sentences.mp s).1).1 h⟩
    · rintro ⟨s,h⟩; exact ⟨s,(same p (mem_sentences.mp s).1).2 h⟩
  have freq : frequency (theoryOf K) = frequency (theoryOf T) := by
    funext n; simp only [frequency,theoremCount,fibre]
  have kl : Tendsto (frequency (theoryOf K)) atTop (𝓝 t.value) := by
    rw [freq]; exact t.limit
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [u.limit.eventually_const_lt u.pos] with n hn
    change 0 < theoremCount (theoryOf U) n / totalCount n at hn
    have h := (div_pos_iff.mp hn)
    exact h.elim And.left (fun e => ((not_lt_of_ge (Nat.cast_nonneg _)) e.1).elim)
  · apply (t.limit.div u.limit u.pos.ne').congr'
    filter_upwards [A.grow (eventually_gt_atTop (0:ℝ))] with n hn
    exact div_div_div_cancel_right₀ hn.ne' _ _
  · intro irr cnt
    exact concrete_lower_bound W K U extn consistent
      ((same _ (by simp [irreflSentence, Formula.Scoped] : irreflSentence.Scoped 0)).2 irr)
      ((same _ (by simp [containerSentence, Formula.Scoped] : containerSentence.Scoped 0)).2 cnt)
      I.cpos u.pos I.asymp kl u.limit I.alim I.blim I.labels
  · intro p closed inside outside
    have rules (P : RelModel.{0} → Prop) : ConjunctionRules (theoryOf P) :=
      ⟨fun hp hq M h v => ⟨hp M h v,hq M h v⟩,fun hy M h v => (hy M h v).1⟩
    exact upper_ratio (rules K) (rules U) (fun _ hk M h => hk M (extn M h))
      closed inside (fun h => outside ((same p closed).1 h))
      (InputSound.rpos W) A.pos u.pos A.total_amplitude kl u.limit

end Density.Comparisons
