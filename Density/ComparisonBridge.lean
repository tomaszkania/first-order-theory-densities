import Density.Comparisons
import Density.IndexedSyntax
import Density.ArrayBridge

/-! The analytic data of the counting proposition simultaneously give a
positive theorem density for every class of relational models. The class
itself need not be consistent, or decidable. -/
namespace Density.Comparisons
open Filter Topology Density.Packing Density.Sentences Density.IndexedSyntax

/-- The unnormalised coefficient at level zero fixes the common scale of
the positive amplitude ratios in the numerical model. -/
structure OpenCounts (W : InputSound.Model) where
  scale : ℝ
  pos : 0 < scale
  count : ∀ m, Tendsto (Ratio.amplitude W.r (openCount m)) atTop (𝓝 (W.d m * scale))
  sides : ∀ m, HasSum (LocalBalance.side m W.r) (W.a m)

private theorem dpositive (W : InputSound.Model) (m : ℕ) : 0 < W.d m := by
  have hr := InputSound.rpos W
  induction m with
  | zero => rw [W.d0]; exact zero_lt_one
  | succ m ih =>
    rw [W.balance]
    have h := (le_div_iff₀ (by positivity : 0 < 4*W.r)).1 (W.upper m)
    have h' : 1 + 2*W.a m ≤ (1-W.r)/(2*W.r) :=
      (le_div_iff₀ (by positivity)).2 (by nlinarith only [h])
    exact mul_pos (by linarith) ih

private theorem scaleBalance (W : InputSound.Model) (A : OpenCounts W) (m : ℕ) :
    2*(W.r * (W.d (m+1)*A.scale)/(W.d m*A.scale)) + W.r*(1+4*W.a m) = 1 := by
  have r0 := (InputSound.rpos W).ne'
  have d0 := (dpositive W m).ne'
  rw [W.balance]
  field_simp [r0,d0,A.pos.ne']
  ring

private theorem stable (K : RelModel.{0} → Prop) (f g : Formula) (h : meaning.r f g) :
    theoryOf K f ↔ theoryOf K g :=
  ⟨fun hf M hM v => (h M.carrier M.rel v).1 (hf M hM v),
   fun hg M hM v => (h M.carrier M.rel v).2 (hg M hM v)⟩

/-- Construct the input needed by the comparison theorems; there is no
hypothesis on any individual theory's limiting probability or its sign. -/
noncomputable def TheoryDensity.ofOpenCounts (W : InputSound.Model) (A : OpenCounts W)
    (K : RelModel.{0} → Prop) : TheoryDensity K := by
  let c := fun j => W.d j * A.scale
  have hc (j : ℕ) : 0 < c j := mul_pos (dpositive W j) A.pos
  have hr := InputSound.rpos W
  have hr1 : W.r ≤ 1 := by linarith only [InputSound.rsmall W]
  have bal := scaleBalance W A
  refine ⟨theoryMass W.r c (theoryOf K) (stable K), ?_,
    theory_limit W.r hr hr1 c W.a hc A.count A.sides bal _ (stable K)⟩
  let τ : Formula := .neg falseSentence
  have tau_closed : τ.Scoped 0 := by simp [τ,Formula.Scoped,falseSentence]
  have taut : theoryOf K τ := by
    intro M _ v; simp [τ,falseSentence,Formula.eval]
  obtain ⟨i,hi,wi⟩ := supported W.r hr c hc τ tau_closed
  refine wi.trans_le (RealLimits.positive_atom_le (w := w W.r c)
    (fun j => by rw [weight_formula W.r c hc]; exact (mul_pos (div_pos (hc _) (hc _)) (pow_pos hr _)).le)
    (weight_sum W.r hr hr1 c W.a hc A.sides bal).summable
    (label ∘ indexedContext) (eventOf _ (stable K)) i ?_)
  rw [Function.comp_apply,hi,supporting_label]
  exact (eventOf_denote _ (stable K) _).2 taut

/-- The recurrence identity in the numerical interface follows by induction
from the scalar table; the two remaining classifier inputs are the actual
frequency limits at its top row. -/
noncomputable def SyntaxInput.ofTable (W : InputSound.Model) (A : OpenCounts W)
    (tab : ArrayBridge.Table W 120 120)
    (alim : Tendsto (frequency (yes 120 121)) atTop (𝓝 (tab.S 121 0).p))
    (blim : Tendsto (frequency (no 120 121)) atTop (𝓝 (tab.S 121 0).q)) : SyntaxInput := by
  have eq : openCount 0 = Gap.totalCount := by
    funext n; simp [openCount,openForms_zero,Gap.totalCount]
  exact ⟨W,A.scale,(tab.S 121 0).p,(tab.S 121 0).q,A.pos,
    by simpa [eq,W.d0] using A.count 0,alim,blim,ArrayBridge.amplitudes_eq W tab (by decide)⟩

/-- The two-sided numerical comparison with all theory-dependent limits
constructed from the same counting data. -/
theorem two_sided_of_counting (I : SyntaxInput) (A : OpenCounts I.W)
    {T U : RelModel.{0} → Prop} (extension : ∀ M, U M → T M) (consistent : ∃ M, U M)
    (irr : theoryOf T irreflSentence) (cnt : theoryOf T containerSentence)
    {p : Formula} (closed : p.Scoped 0) (inside : theoryOf U p) (outside : ¬theoryOf T p) :
    let t := TheoryDensity.ofOpenCounts I.W A T
    let u := TheoryDensity.ofOpenCounts I.W A U
    (76097779:ℝ)/100000000 < t.value/u.value ∧ t.value/u.value ≤ 1-I.W.r^(p.size+1) :=
  two_sided I _ _ extension consistent irr cnt closed inside outside

end Density.Comparisons
