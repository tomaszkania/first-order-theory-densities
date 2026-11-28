import Density.ClassifierLimits
import Density.ComparisonBridge
import Density.Normalisation

/-! Identification of the unlabelled input to the classifier with the same
open-sentence counts used in total-variation convergence: the series by
size is obtained by regrouping the weights of the individual side formulae. -/
namespace Density.Comparisons

open Filter Topology Density.Sentences Density.ClassifierLimits Density.FiniteCounts
open scoped BigOperators

private def grouped (m : ℕ) :
    (Σ n : ℕ, ↥(fibre m n)) ≃ {f : Formula // f.Scoped m} where
  toFun z := ⟨z.2.1,(mem_fibre.mp z.2.2).1⟩
  invFun f := ⟨f.1.size,⟨f.1,mem_fibre.mpr ⟨f.2,rfl⟩⟩⟩
  left_inv := by
    rintro ⟨n,f,h⟩
    obtain ⟨_,rfl⟩ := mem_fibre.mp h
    rfl
  right_inv _ := rfl

theorem series_by_size (m : ℕ) (r v : ℝ) (h : HasSum (LocalBalance.side m r) v) :
    HasSum (fun n => r^n * fm m n) v := by
  classical
  let q : Formula → ℝ := fun f => r^f.size
  have hscope : HasSum (fun f : {f : Formula // f.Scoped m} => q f.1) v := by
    apply (hasSum_subtype_iff_indicator (f := q) (s := {f : Formula | f.Scoped m})).mpr
    exact h
  have hs := (grouped m).hasSum_iff.mpr hscope
  apply hs.sigma
  intro n
  have hconst := hasSum_fintype (fun _ : ↥(fibre m n) => r^n)
  convert hconst using 1
  · funext f
    change r^f.1.size = r^n
    rw [(mem_fibre.mp f.2).2]
  · simp [fm,mul_comm]

private theorem fm_eq_openCount (m : ℕ) : fm m = openCount m := by
  funext n
  have eq : fibre m n = openForms m n := by ext f; rw [mem_fibre,mem_openForms]
  simp only [fm,openCount,eq]

theorem OpenCounts.total_amplitude {W : InputSound.Model} (A : OpenCounts W) :
    Tendsto (Ratio.amplitude W.r Gap.totalCount) atTop (𝓝 A.scale) := by
  have eq : openCount 0 = Gap.totalCount := by
    funext n; simp [openCount,openForms_zero,Gap.totalCount]
  simpa only [eq,W.d0,one_mul] using A.count 0

theorem OpenCounts.full {W : InputSound.Model} (A : OpenCounts W) (m : ℕ) :
    Moment W.r Gap.totalCount (fm m) (W.a m) (W.d m) := by
  refine ⟨series_by_size _ _ _ (A.sides m), ?_⟩
  rw [fm_eq_openCount]
  simpa [A.pos.ne'] using
    Ratio.fixed_shift 0 (InputSound.rpos W) A.pos.ne' (A.count m) A.total_amplitude

theorem OpenCounts.base {W : InputSound.Model} (A : OpenCounts W) :
    Base W.r Gap.totalCount :=
  ⟨InputSound.rpos W, A.scale, A.pos, Normalisation.amplitude_iff.mp A.total_amplitude⟩

theorem OpenCounts.grow {W : InputSound.Model} (A : OpenCounts W) :
    Tendsto Gap.totalCount atTop atTop :=
  Normalisation.counts_atTop (InputSound.rpos W) (by linarith only [InputSound.rsmall W])
    A.pos A.total_amplitude

end Density.Comparisons
