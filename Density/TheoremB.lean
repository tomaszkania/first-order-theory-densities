import Density.FinalComparison

/-! # The semantic form of Theorem B in the three-connective language

The class of models need not be definable or effectively enumerable.
Consistency here means existence of a model. To read this as a result about
a deductive calculus, one also uses classical first-order completeness. -/

namespace Density.Comparisons
open Density.Packing Density.Witness Density.Gap Filter Topology

/-- Frequency of a property true of every formula: from size four onwards
the sentence sample is nonempty. Hence the limiting frequency is one. -/
private theorem all_frequency_limit (P : Formula → Prop) (all : ∀ f, P f) :
    Tendsto (frequency P) atTop (𝓝 1) := by
  classical
  apply (tendsto_add_atTop_iff_nat 4).mp
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  have eq : theorems P (n+4) = Gap.sentences (n+4) := by
    ext f
    simp [theorems, all f]
  have ne : (Gap.sentences (n+4)).card ≠ 0 :=
    (Finset.card_pos.mpr (Sentences.sentences_nonempty n)).ne'
  simp [frequency, theoremCount, totalCount, eq, ne]

private theorem conj_of_models (K : RelModel.{0} → Prop) : ConjunctionRules (theoryOf K) :=
  ⟨fun hp hq M hm v => ⟨hp M hm v, hq M hm v⟩, fun h M hm v => (h M hm v).1⟩

/-- Deductive inclusion on sentences (expressed semantically), together
with one closed separating sentence, gives strict growth. -/
theorem strict_of_model_extension (W : InputSound.Model) (A : OpenCounts W)
    {K L : RelModel.{0} → Prop} (sub : ∀ f, f.Scoped 0 → theoryOf K f → theoryOf L f)
    {s : Formula} (closed : s.Scoped 0) (outside : ¬ theoryOf K s) (inside : theoryOf L s) :
    (TheoryDensity.ofOpenCounts W A K).value < (TheoryDensity.ofOpenCounts W A L).value := by
  let t := TheoryDensity.ofOpenCounts W A K
  let u := TheoryDensity.ofOpenCounts W A L
  -- The finite-gap lemma quantifies over all formulae. Restrict both predicates
  -- to sentences explicitly, so no inclusion assumption for open formulae is needed.
  let T : Formula → Prop := fun p => p.Scoped 0 ∧ theoryOf K p
  let U : Formula → Prop := fun p => p.Scoped 0 ∧ theoryOf L p
  have rc (K' : RelModel.{0} → Prop) : ConjunctionRules (fun p => p.Scoped 0 ∧ theoryOf K' p) :=
    ⟨fun h g => ⟨⟨h.1,g.1⟩,(conj_of_models K').introConj h.2 g.2⟩,
     fun h => ⟨h.1.1,(conj_of_models K').left h.2⟩⟩
  have freqs (K' : RelModel.{0} → Prop) :
      frequency (fun p => p.Scoped 0 ∧ theoryOf K' p) = frequency (theoryOf K') := by
    classical
    funext n
    have eq : theorems (fun p => p.Scoped 0 ∧ theoryOf K' p) n = theorems (theoryOf K') n := by
      apply Finset.ext
      intro p
      simp only [theorems, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(Gap.mem_sentences.mp h.1).1,h.2⟩⟩
    simp only [frequency,theoremCount,eq]
  have tlim : Tendsto (frequency T) atTop (𝓝 t.value) := by simpa only [T, freqs] using t.limit
  have ulim : Tendsto (frequency U) atTop (𝓝 u.value) := by simpa only [U, freqs] using u.limit
  have bound := upper_ratio (T := T) (U := U) (rc K) (rc L)
    (fun p h => ⟨h.1,sub p h.1 h.2⟩) closed ⟨closed,inside⟩ (fun h => outside h.2)
    (InputSound.rpos W) A.pos u.pos A.total_amplitude tlim ulim
  exact (div_lt_one u.pos).mp (bound.trans_lt (sub_lt_self _ (pow_pos (InputSound.rpos W) _)))

/-- In the concrete syntax and under the scalar counting estimates,
the actual limiting density is positive, at most one and equal to one
exactly when the specified class has no model. -/
theorem theorem_B_of_open_counts (W : InputSound.Model) (A : OpenCounts W)
    (K : RelModel.{0} → Prop) :
    let t := TheoryDensity.ofOpenCounts W A K
    Tendsto (frequency (theoryOf K)) atTop (𝓝 t.value) ∧
      0 < t.value ∧ t.value ≤ 1 ∧ (t.value = 1 ↔ ¬ ∃ M, K M) := by
  let t := TheoryDensity.ofOpenCounts W A K
  have emptyLimit (L : RelModel.{0} → Prop) (hL : ¬ ∃ M, L M) :
      (TheoryDensity.ofOpenCounts W A L).value = 1 :=
    tendsto_nhds_unique (TheoryDensity.ofOpenCounts W A L).limit
      (all_frequency_limit _ (fun _ M hm _ => False.elim (hL ⟨M,hm⟩)))
  by_cases hK : ∃ M, K M
  · have no : ¬ theoryOf K falseSentence := by
      obtain ⟨M,hm⟩ := hK
      intro h
      have bad := h M hm (fun _ => M.point)
      simp [falseSentence,Formula.eval] at bad
    let L : RelModel.{0} → Prop := fun _ => False
    have sep := strict_of_model_extension W A (K := K) (L := L)
      (fun _ _ _ _ hL _ => False.elim hL) (s := falseSentence)
      (by simp [falseSentence,Formula.Scoped]) no (fun _ hL _ => False.elim hL)
    rw [emptyLimit L (by simp [L])] at sep
    exact ⟨t.limit,t.pos,sep.le,⟨fun h => False.elim (sep.ne h),fun h => False.elim (h hK)⟩⟩
  · have eq := emptyLimit K hK
    exact ⟨t.limit,t.pos,eq.le,⟨fun _ => hK,fun _ => eq⟩⟩

end Density.Comparisons
