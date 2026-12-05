import Density.FinalComparison
import Density.SeriesModel

/-!
# From sentence asymptotics to every depth

The exact-size recursion for m-scoped formulae involves (m+1)-scoped formulae
only through the two quantifiers. Dividing it by the m-scoped count, the
Cauchy-product limit and the one-step shift show that a square-root asymptotic
at depth m forces one at depth m+1, with amplitude ratio
(1-r)/(2r) - 2a_m. This is the balance recursion of the scalar model.

Consequently all the counting input of Appendix A reduces to one statement:
the number of sentences of size n is asymptotic to C r^(-n) n^(-3/2)
for some C > 0, where r = 1/(2+√(1+2√2)).
-/

namespace Density.Comparisons
open Filter Topology Density.Sentences Density.ClassifierLimits Density.FiniteCounts
open Density.SeriesModel

theorem fm_eq_openCount' (m : ℕ) : fm m = openCount m := by
  funext n
  have eq : fibre m n = openForms m n := by ext f; rw [mem_fibre,mem_openForms]
  simp only [fm,openCount,eq]

/-- The series of m-scoped formula counts at the radius sums to a_m. -/
theorem fm_series (m : ℕ) : HasSum (fun n => r^n * fm m n) (v m) :=
  series_by_size m r (v m) (SeriesModel.sides m)

theorem level_step (m : ℕ) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (Ratio.amplitude r (fm m)) atTop (𝓝 c)) :
    Tendsto (Ratio.amplitude r (fm (m+1))) atTop (𝓝 (((1-r)/(2*r) - 2*v m) * c)) := by
  have hr := r_pos
  have hr1 := r_lt_one
  set f := fm m with hf
  have grow : Tendsto f atTop atTop := Normalisation.counts_atTop hr hr1 hc h
  have fpos : ∀ᶠ n in atTop, 0 < f n := grow.eventually_gt_atTop 0
  -- The one-step ratio.
  have sh := Ratio.fixed_shift 1 hr hc.ne' h h
  have sh' : Tendsto (fun n => f (n+1) / f n) atTop (𝓝 (1/r)) := by
    have := sh.inv₀ (by simp [hc.ne', hr.ne'])
    simp only [div_self hc.ne', one_mul, pow_one, inv_div] at this
    simpa [one_div] using this
  -- The Cauchy product.
  have base := Normalisation.amplitude_iff.mp h
  have one : Tendsto (fun n => f n / f n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (fpos.mono fun n hn => (div_self hn.ne').symm)
  have conv := Convolution.product_amplitude r f f f hr hc base one one
  rw [(fm_series m).tsum_eq] at conv
  -- The atoms are bounded in number.
  have at0 : Tendsto (fun n => ((atoms m (n+1)).card : ℝ) / f n) atTop (𝓝 0) := by
    have up : Tendsto (fun n => ((m*m : ℕ) : ℝ) / f n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop grow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
    · filter_upwards [fpos] with n hn; positivity
    · filter_upwards [fpos] with n hn
      gcongr
      calc (atoms m (n+1)).card ≤ (Finset.range m ×ˢ Finset.range m).card :=
            Finset.card_filter_le _ _
        _ = m*m := by simp
  -- Solve the recursion for the next depth.
  have q : Tendsto (fun n => fm (m+1) n / f n) atTop
      (𝓝 ((1/r - 1 - 2*(v m * 1 + v m * 1) - 0)/2)) := by
    refine ((((sh'.sub_const 1).sub (conv.const_mul 2)).sub at0).div_const 2).congr' ?_
    filter_upwards [fpos] with n hn
    have hrec := card_succ m n
    simp only [hf, fm, Convolution.productCoeff] at hrec hn ⊢
    field_simp
    linarith
  have amp : ∀ᶠ n in atTop, Ratio.amplitude r (fm (m+1)) n =
      fm (m+1) n / f n * Ratio.amplitude r f n := by
    filter_upwards [fpos] with n hn
    simp only [Ratio.amplitude]; field_simp
  refine ((q.mul h).congr' (amp.mono fun n hn => hn.symm)).trans (le_of_eq ?_)
  congr 1; field_simp; ring

/-- The remaining analytic input: the sentence counts are asymptotic to
C r^(-n) n^(-3/2) with C > 0. -/
def SentenceAsymptotics : Prop :=
  ∃ C : ℝ, 0 < C ∧ Tendsto (Ratio.amplitude r Gap.totalCount) atTop (𝓝 C)

theorem all_levels {C : ℝ} (hC : 0 < C) (h : Tendsto (Ratio.amplitude r Gap.totalCount) atTop (𝓝 C))
    (m : ℕ) : Tendsto (Ratio.amplitude model.r (openCount m)) atTop (𝓝 (model.d m * C)) := by
  rw [← fm_eq_openCount', model_r]
  induction m with
  | zero =>
    have eq : fm 0 = Gap.totalCount := by
      rw [fm_eq_openCount']; funext n; simp [openCount,openForms_zero,Gap.totalCount]
    rw [eq, model.d0, one_mul]; exact h
  | succ m ih =>
    have pos : 0 < model.d m * C := mul_pos (by rw [model_d]; exact amp_pos m) hC
    have := level_step m pos ih
    rw [model.balance]
    convert this using 2
    rw [model_r, model_a]; ring

/-- The `OpenCounts` structure of the comparison theorems, from sentence
asymptotics alone. -/
noncomputable def OpenCounts.ofSentences (h : SentenceAsymptotics) : OpenCounts model :=
  ⟨h.choose, h.choose_spec.1, all_levels h.choose_spec.1 h.choose_spec.2, SeriesModel.sides⟩

end Density.Comparisons
