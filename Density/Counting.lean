import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Algebra and approximation in Appendix A

The characteristic equations, once obtained from singularity analysis, determine the
root equation used for computation. The final result is the approximation argument for
normalised coefficients: its hypotheses are the comparison estimates for the finite
truncations, not the existence of a limit for the sequence being approximated.
-/

namespace Density.Counting

open Filter Topology

/-- Eliminate the radius from the two characteristic equations, with
`P0 = P(a)` and `D = P'(a)`. -/
theorem characteristic_elimination {r a P0 D : ℝ}
    (hr : 0 < r) (hD : 0 ≤ D)
    (hf : a = r^3 / (1-r)^2 + 2*r*a + r*P0)
    (hc : 1 = 2*r + r*D) :
    a*D - P0 = 1 / (1+D)^2 ∧ r = 1 / (2+D) := by
  have h1 : (1:ℝ)-r = r*(1+D) := by linarith
  have hD1 : (0:ℝ) < 1+D := by linarith
  have hD2 : (0:ℝ) < 2+D := by linarith
  have hA : r^3 / (1-r)^2 = r/(1+D)^2 := by
    rw [h1]
    field_simp
  rw [hA] at hf
  have hmul : a = 2*r*a + r*a*D := by
    calc
      a = a*1 := (mul_one _).symm
      _ = _ := by rw [hc]; ring
  constructor
  · apply (mul_left_cancel₀ hr.ne' : ∀ {b c : ℝ}, r*b = r*c → b=c)
    rw [mul_one_div]
    linarith [show r*(a*D-P0) = r*a*D-r*P0 by ring]
  · apply (eq_div_iff hD2.ne').2
    linarith [show r*(2+D) = 2*r+r*D by ring]

/-- A strictly increasing left side and an antitone right side have at most
one common root on the positive half-line. -/
theorem characteristic_unique {L R : ℝ → ℝ}
    (hL : StrictMonoOn L (Set.Ioi 0)) (hR : AntitoneOn R (Set.Ioi 0))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ex : L x = R x) (ey : L y = R y) :
    x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have h₁ := hL hx hy h
    have h₂ := hR hx hy h.le
    linarith
  · exact h
  · have h₁ := hL hy hx h
    have h₂ := hR hy hx h.le
    linarith

/-- Polynomial associated with a finite family of connectives. -/
def basisPolynomial {ι : Type*} (s : Finset ι) (arity : ι → ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, x^(arity i)

/-- The formal derivative evaluated at a point. -/
def basisSlope {ι : Type*} (s : Finset ι) (arity : ι → ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, (arity i : ℝ)*x^(arity i-1)

private theorem effectiveTerm (k : ℕ) (x : ℝ) :
    x*((k : ℝ)*x^(k-1)) - x^k = ((k : ℝ)-1)*x^k := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.cast_succ, Nat.add_sub_cancel, pow_succ]
    ring

private theorem effectiveSum {ι : Type*} (s : Finset ι) (ar : ι → ℕ) (x : ℝ) :
    x*basisSlope s ar x-basisPolynomial s ar x =
      ∑ i ∈ s, ((ar i : ℝ)-1)*x^(ar i) := by
  unfold basisSlope basisPolynomial
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => effectiveTerm (ar i) x

/-- For a finite basis having an arity at least two, the eliminated characteristic
equation has at most one positive solution. Monotonicity here is proved directly
from the monomials, including the case of arity zero. -/
theorem basis_characteristic_unique {ι : Type*} (s : Finset ι) (ar : ι → ℕ)
    (hn : ∃ i ∈ s, 2 ≤ ar i) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ex : x*basisSlope s ar x - basisPolynomial s ar x = 1/(1+basisSlope s ar x)^2)
    (ey : y*basisSlope s ar y - basisPolynomial s ar y = 1/(1+basisSlope s ar y)^2) :
    x = y := by
  apply characteristic_unique (L := fun z => z*basisSlope s ar z - basisPolynomial s ar z)
      (R := fun z => 1/(1+basisSlope s ar z)^2) _ _ hx hy ex ey
  · intro z hz w _ hzw
    change 0 < z at hz
    change z * _ - _ < w * _ - _
    rw [effectiveSum, effectiveSum]
    apply Finset.sum_lt_sum
    · intro i _
      by_cases ha : ar i = 0
      · simp [ha]
      · have : (1 : ℝ) ≤ ar i := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ha)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hzw.le _) (by linarith)
    · obtain ⟨i,hi,har⟩ := hn
      have ht : (2 : ℝ) ≤ ar i := by exact_mod_cast har
      exact ⟨i,hi,mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hzw hz.le (by omega)) (by linarith)⟩
  · intro z hz w _ hzw
    change 0 < z at hz
    have hD : basisSlope s ar z ≤ basisSlope s ar w := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hzw _) (Nat.cast_nonneg _)
    have hzD : 0 ≤ basisSlope s ar z := by
      apply Finset.sum_nonneg
      intro i _
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz.le _)
    apply one_div_le_one_div_of_le (sq_pos_of_pos (by linarith : 0 < 1+basisSlope s ar z))
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- Differentiating the scalar equation on the positive interval gives
`(1 - Phi_w) * F' = Phi_z`. Positivity excludes a derivative at or above one. -/
theorem subcritical_slope {w f' z' : ℝ} (hf : 0 ≤ f') (hz : 0 < z')
    (h : (1-w)*f'=z') : w < 1 := by
  by_contra! hneg
  have hx := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hneg) hf
  linarith

/-- The value chosen by the backwards recursion is the smaller quadratic root.
Here `B = A_m(r) + 2*r*u_(m+1)`. -/
theorem smaller_quadratic_root {r a B u : ℝ} (hr : 0 < r)
    (ha : a = (1-3*r)/(4*r)) (hu : u ≤ a)
    (heq : 2*r*u^2 + (r-1)*u + B = 0) :
    u = (1-r-Real.sqrt ((1-r)^2-8*r*B))/(4*r) := by
  have h4 : 0 < 4*r := by linarith
  have hcent := (eq_div_iff h4.ne').mp ha
  have hsign : 0 ≤ 1-r-4*r*u := by nlinarith [mul_le_mul_of_nonneg_left hu h4.le]
  have hdis : (1-r)^2 - 8*r*B = (1-r-4*r*u)^2 := by
    nlinarith [congrArg (fun q : ℝ => 8*r*q) heq]
  rw [hdis, Real.sqrt_sq hsign]
  apply (eq_div_iff h4.ne').2
  ring

/-- An eventually narrow one-sided comparison with a convergent sequence, for
every tolerance, implies convergence of the target sequence. In Appendix A
the approximating sequences are normalised coefficients of finite truncations. -/
theorem finite_truncation_limit (f : ℕ → ℝ)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ (g : ℕ → ℝ) (b : ℝ),
      Tendsto g atTop (𝓝 b) ∧ ∀ᶠ n in atTop, g n - ε ≤ f n ∧ f n ≤ g n) :
    ∃ c : ℝ, Tendsto f atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨g,b,hg,hb⟩ := approx (ε/4) (by linarith)
  have hc := Metric.cauchySeq_iff.mp hg.cauchySeq (ε/4) (by linarith)
  obtain ⟨N,hN⟩ := hc
  obtain ⟨K,hK⟩ := eventually_atTop.1 hb
  refine ⟨max N K, ?_⟩
  intro m hm n hn
  obtain ⟨h₁,h₂⟩ := hK m (le_trans (le_max_right _ _) hm)
  obtain ⟨h₃,h₄⟩ := hK n (le_trans (le_max_right _ _) hn)
  have hdist := hN m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  constructor <;> linarith [hdist.1, hdist.2]

/-- The explicit envelope amplitude in Appendix A tends to zero. Factoring
the finite shift in the real coefficient avoids a separate case for `M<m`. -/
theorem envelope_amplitude_tendsto_zero {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (d l v : ℝ) (m : ℕ) :
    Tendsto (fun M : ℕ => r^M * (d + ((M:ℝ)-m)*l*v)) atTop (𝓝 0) := by
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1
  have h₁ := tendsto_self_mul_const_pow_of_lt_one hr hr1
  have h₂ := (h₀.mul_const (d-(m:ℝ)*l*v)).add (h₁.mul_const (l*v))
  convert h₂ using 1
  · ext M
    ring
  · simp

/-- Adjacent inputs in the backward implicit recursion are not amplified.
The slope bound for the primitive polynomial is supplied on the interval of
interest. -/
theorem backward_nonexpansive {r A u v y z D : ℝ} {P : ℝ → ℝ} (hr : 0 < r)
    (hu : u = A + 2*r*y + r*P u) (hv : v = A + 2*r*z + r*P v)
    (hP : |P u-P v| ≤ D*|u-v|) (hcrit : r*D ≤ 1-2*r) :
    |u-v| ≤ |y-z| := by
  have hid : u-v = (2*r)*(y-z)+r*(P u-P v) := by linarith
  have h := abs_add_le ((2*r)*(y-z)) (r*(P u-P v))
  rw [← hid] at h
  simp only [abs_mul, abs_of_nonneg hr.le, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  nlinarith [mul_le_mul_of_nonneg_left hP hr.le,
    mul_le_mul_of_nonneg_right hcrit (abs_nonneg (u-v))]

/-- The two-limit passage for fixed openness level. Write `g M n` for the
normalised coefficient of the finite truncation, and `err M n` for that of
its error envelope. Their fixed-`M` transfer limits are `amp M` and `E M`.
A vanishing envelope amplitude and a uniform positive amplitude lower bound
give both a positive limiting coefficient for the target and convergence
of the truncation amplitudes to that same number. -/
theorem positive_coefficient_limit_of_truncations
    (f amp E : ℕ → ℝ) (g err : ℕ → ℕ → ℝ)
    (hg : ∀ M, Tendsto (g M) atTop (𝓝 (amp M)))
    (he : ∀ M, Tendsto (err M) atTop (𝓝 (E M)))
    (hE : Tendsto E atTop (𝓝 0))
    (hs : ∀ M n, g M n - err M n ≤ f n ∧ f n ≤ g M n)
    {d : ℝ} (hd : 0 < d) (hp : ∀ M, d ≤ amp M) :
    ∃ c : ℝ, 0 < c ∧ Tendsto f atTop (𝓝 c) ∧ Tendsto amp atTop (𝓝 c) := by
  obtain ⟨c,hc⟩ := finite_truncation_limit f (by
    intro ε hε
    obtain ⟨M,hM⟩ := (hE.eventually_lt_const hε).exists
    refine ⟨g M,amp M,hg M,?_⟩
    exact ((he M).eventually_lt_const hM).mono fun n h =>
      ⟨by linarith [(hs M n).1], (hs M n).2⟩)
  have hLo (M : ℕ) : c ≤ amp M :=
    le_of_tendsto_of_tendsto' hc (hg M) (fun n => (hs M n).2)
  have hHi (M : ℕ) : amp M ≤ c + E M := by
    have h := le_of_tendsto_of_tendsto' ((hg M).sub (he M)) hc (fun n => (hs M n).1)
    linarith
  have hAmp : Tendsto amp atTop (𝓝 c) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ hLo hHi
    simpa using (tendsto_const_nhds (x := c)).add hE
  exact ⟨c, lt_of_lt_of_le hd (le_of_tendsto_of_tendsto' tendsto_const_nhds hAmp hp),
    hc, hAmp⟩

end Density.Counting
