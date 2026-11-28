import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The convolution step in Appendix B

After multiplying the coefficients by the appropriate powers of the radius,
the convolution splits into two halves; Tannery's theorem gives the limit
of each. The diagonal term is counted exactly once. -/

namespace Density.Convolution

open Filter Topology

/-- Finite Cauchy product. -/
def productCoeff (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), f j*g (n-j)

private noncomputable def half (s : ℕ) (w f g : ℕ → ℝ) (n j : ℕ) : ℝ :=
  if 2*j + s ≤ n then f j * g (n-j) / w n else 0

private theorem sub_atTop (j : ℕ) : Tendsto (fun n : ℕ => n-j) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  exact eventually_atTop.mpr ⟨k+j, fun n h => by omega⟩

private theorem half_limit (s : ℕ) (w f g : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (hshift : ∀ j, Tendsto (fun n => w (n-j)/w n) atTop (𝓝 1))
    {C D b : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hhalf : ∀ n j, 2*j ≤ n → w (n-j)/w n ≤ C)
    (hs : Summable (fun k => |f k|))
    (hbound : ∀ n, |g n| / w n ≤ D)
    (hlim : Tendsto (fun n => g n / w n) atTop (𝓝 b)) :
    Tendsto (fun n => ∑' j, half s w f g n j) atTop (𝓝 ((∑' j, f j)*b)) := by
  rw [← tsum_mul_right]
  apply tendsto_tsum_of_dominated_convergence (hs.mul_right (D*C))
  · intro j
    have hn := ((hlim.comp (sub_atTop j)).mul (hshift j)).const_mul (f j)
    simp only [mul_one, Function.comp_def] at hn
    apply hn.congr'
    filter_upwards [eventually_ge_atTop (2*j+s)] with n hn
    simp only [half, if_pos hn]
    field_simp [(hw (n-j)).ne', (hw n).ne']
  · apply Filter.Eventually.of_forall
    intro n j
    by_cases h : 2*j+s ≤ n
    · simp only [half, if_pos h, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hw n)]
      calc
        _ = |f j| * ((|g (n-j)| /w (n-j)) * (w (n-j)/w n)) := by
          field_simp [(hw (n-j)).ne', (hw n).ne']
        _ ≤ |f j| *(D*C) := mul_le_mul_of_nonneg_left
          (mul_le_mul (hbound _) (hhalf n j (by omega)) (div_nonneg (hw _).le (hw _).le) hD) (abs_nonneg _)
    · simp only [half, if_neg h, norm_zero]
      exact mul_nonneg (abs_nonneg _) (mul_nonneg hD hC)

private theorem half_as_finset (s : ℕ) (w f g : ℕ → ℝ) (n : ℕ) :
    (∑' j, half s w f g n j) = ∑ j ∈ Finset.range (n+1), half s w f g n j := by
  apply tsum_eq_sum
  intro j hj
  simp only [Finset.mem_range] at hj
  simp [half, show ¬2*j+s ≤ n by omega]

private theorem split_halves (w f g : ℕ → ℝ) (n : ℕ) :
    (∑' j, half 0 w f g n j) + (∑' j, half 1 w g f n j) =
      productCoeff f g n / w n := by
  rw [half_as_finset, half_as_finset, ← Finset.sum_flip (half 1 w g f n),
    ← Finset.sum_add_distrib]
  unfold productCoeff
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  have hid : n-(n-j)=j := by omega
  by_cases h0 : 2*j ≤ n
  · have h1 : ¬ 2*(n-j)+1 ≤ n := by omega
    simp [half,h0,h1,div_eq_mul_inv]
  · have h1 : 2*(n-j)+1 ≤ n := by omega
    simp only [half, Nat.add_zero, if_neg h0, if_pos h1, hid, zero_add, div_eq_mul_inv]
    ring

/-- The coefficient convolution law for a positive reference sequence. The
shift and half-index bound describe the reference weight alone. -/
theorem convolution_limit (w f g : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (hshift : ∀ j, Tendsto (fun n => w (n-j)/w n) atTop (𝓝 1))
    {C Df Dg a b : ℝ} (hC : 0 ≤ C) (hDf : 0 ≤ Df) (hDg : 0 ≤ Dg)
    (hhalf : ∀ n j, 2*j ≤ n → w (n-j)/w n ≤ C)
    (hfs : Summable (fun k => |f k|)) (hgs : Summable (fun k => |g k|))
    (hfb : ∀ n, |f n| / w n ≤ Df) (hgb : ∀ n, |g n| / w n ≤ Dg)
    (hlf : Tendsto (fun n => f n / w n) atTop (𝓝 a))
    (hlg : Tendsto (fun n => g n / w n) atTop (𝓝 b)) :
    Tendsto (fun n => productCoeff f g n / w n) atTop
      (𝓝 ((∑' k, f k)*b + (∑' k, g k)*a)) := by
  have left := half_limit 0 w f g hw hshift hC hDg hhalf hfs hgb hlg
  have right := half_limit 1 w g f hw hshift hC hDf hhalf hgs hfb hlf
  exact (left.add right).congr' (Filter.Eventually.of_forall (split_halves w f g))

/-- A positive power-law reference weight at every index, including zero. -/
noncomputable def reference (p : ℝ) (n : ℕ) : ℝ := (1 / ((n:ℝ)+1))^p

theorem reference_pos (p : ℝ) (n : ℕ) : 0 < reference p n := by
  exact Real.rpow_pos_of_pos (by positivity) _

private theorem reference_ratio (p : ℝ) (m n : ℕ) :
    reference p m / reference p n = (((n:ℝ)+1)/((m:ℝ)+1))^p := by
  unfold reference
  rw [← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

theorem reference_shift (p : ℝ) (j : ℕ) :
    Tendsto (fun n => reference p (n-j) / reference p n) atTop (𝓝 1) := by
  have h₀ := (tendsto_one_div_add_atTop_nhds_zero_nat.comp (sub_atTop j)).const_mul (j:ℝ)
  have h₁ : Tendsto (fun n : ℕ => 1 + (j:ℝ)*(1/((↑(n-j):ℝ)+1))) atTop (𝓝 1) := by
    simpa using h₀.const_add 1
  have h₂ := h₁.rpow_const (p := p) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h₂
  apply h₂.congr'
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [reference_ratio]
  congr 1
  have hh : ((n-j:ℕ):ℝ) + j = n := by exact_mod_cast Nat.sub_add_cancel hn
  field_simp
  linarith

theorem reference_half (p : ℝ) (hp : 0 ≤ p) (n j : ℕ) (hj : 2*j ≤ n) :
    reference p (n-j) / reference p n ≤ (2:ℝ)^p := by
  rw [reference_ratio]
  apply Real.rpow_le_rpow (by positivity) _ hp
  apply (div_le_iff₀ (by positivity : 0 < (↑(n-j):ℝ)+1)).mpr
  have h : (n:ℝ) ≤ (2:ℝ)*((n-j:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 2*(n-j) by omega)
  linarith

/-- Rescaling the ordinary Cauchy product by `r^n` is exactly the Cauchy
product of the two rescaled coefficient sequences, at every index. -/
theorem productCoeff_scaled (r : ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    r^n * productCoeff f g n =
      productCoeff (fun j => r^j*f j) (fun j => r^j*g j) n := by
  unfold productCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  have he : j + (n-j) = n := by omega
  calc
    _ = (r^j * r^(n-j)) * (f j*g (n-j)) := by rw [← pow_add, he]
    _ = _ := by ring

/-- Appendix B's convolution formula for real coefficients, with
normaliser `(n+1)^(-3/2)` after rescaling by `r^n`. The hypotheses
are the individual coefficient bounds, sums at the radius and individual
normalised limits. No convolution estimate is an input. -/
theorem convolution_three_halves (r : ℝ) (f g : ℕ → ℝ)
    (hfs : Summable (fun n => |r^n*f n|)) (hgs : Summable (fun n => |r^n*g n|))
    {Df Dg a b : ℝ} (hDf : 0 ≤ Df) (hDg : 0 ≤ Dg)
    (hfb : ∀ n, |r^n*f n| /reference (3/2) n ≤ Df)
    (hgb : ∀ n, |r^n*g n| /reference (3/2) n ≤ Dg)
    (hlf : Tendsto (fun n => r^n*f n/reference (3/2) n) atTop (𝓝 a))
    (hlg : Tendsto (fun n => r^n*g n/reference (3/2) n) atTop (𝓝 b)) :
    Tendsto (fun n => r^n*productCoeff f g n/reference (3/2) n) atTop
      (𝓝 ((∑' n, r^n*f n)*b + (∑' n, r^n*g n)*a)) := by
  simp only [productCoeff_scaled]
  apply convolution_limit (reference (3/2)) _ _ (reference_pos _) (reference_shift _)
      (C := (2:ℝ)^(3/2:ℝ)) (by positivity) hDf hDg (reference_half _ (by norm_num))
      hfs hgs hfb hgb hlf hlg

/-- Appendix B in its stated normalisation. The asymptotic of the denominator
is given by the nonzero limit `c`. Rescaling `n^{-3/2}` as `(n+1)^{-3/2}`
avoids a singular value at zero. -/
theorem convolution_relative (r : ℝ) (f₀ f g : ℕ → ℝ)
    (hr : 0 < r)
    (hfs : Summable (fun n => |r^n*f n|)) (hgs : Summable (fun n => |r^n*g n|))
    {Df Dg a b c : ℝ} (hc : 0 < c) (hDf : 0 ≤ Df) (hDg : 0 ≤ Dg)
    (hfb : ∀ n, |r^n*f n| /reference (3/2) n ≤ Df)
    (hgb : ∀ n, |r^n*g n| /reference (3/2) n ≤ Dg)
    (hbase : Tendsto (fun n => r^n*f₀ n/reference (3/2) n) atTop (𝓝 c))
    (hlf : Tendsto (fun n => f n/f₀ n) atTop (𝓝 a))
    (hlg : Tendsto (fun n => g n/f₀ n) atTop (𝓝 b)) :
    Tendsto (fun n => productCoeff f g n/f₀ n) atTop
      (𝓝 ((∑' n, r^n*f n)*b + (∑' n, r^n*g n)*a)) := by
  have hnon : ∀ᶠ n in atTop, f₀ n ≠ 0 := by
    filter_upwards [hbase.eventually_const_lt hc] with n hn h
    simp [h] at hn
  have transfer (F : ℕ → ℝ) (t : ℝ)
      (ht : Tendsto (fun n => F n/f₀ n) atTop (𝓝 t)) :
      Tendsto (fun n => r^n*F n/reference (3/2) n) atTop (𝓝 (t*c)) := by
    apply (ht.mul hbase).congr'
    filter_upwards [hnon] with n hn
    field_simp [hn, (reference_pos (3/2) n).ne']
  have hprod := convolution_three_halves r f g hfs hgs hDf hDg
    hfb hgb (transfer f a hlf) (transfer g b hlg)
  have quot := hprod.div hbase hc.ne'
  have hsimp (u v : ℝ) : (u*(b*c)+v*(a*c))/c=u*b+v*a := by field_simp
  rw [hsimp] at quot
  apply quot.congr'
  filter_upwards [hnon] with n hn
  dsimp
  field_simp [hn,(reference_pos (3/2) n).ne',(pow_pos hr n).ne']

/-- For powers strictly greater than one the positive reference weight is summable. -/
theorem reference_summable {p : ℝ} (hp : 1 < p) : Summable (reference p) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => ((n:ℝ)^p)⁻¹) 1).2
    (Real.summable_nat_rpow_inv.mpr hp)
  have eqn (n : ℕ) : reference p n = ((((n+1:ℕ):ℝ))^p)⁻¹ := by
    simp only [reference, one_div, Nat.cast_add, Nat.cast_one]
    exact Real.inv_rpow (by positivity) p
  simpa only [funext eqn] using h

/-- The normalised limits alone, together with the asymptotic of the positive
denominator, imply the Cauchy product limit. In particular no uniform bounds
or summability assumptions need to be supplied separately. -/
theorem product_amplitude (r : ℝ) (f₀ f g : ℕ → ℝ)
    (hr : 0 < r) {a b c : ℝ} (hc : 0 < c)
    (hbase : Tendsto (fun n => r^n*f₀ n/reference (3/2) n) atTop (𝓝 c))
    (hlf : Tendsto (fun n => f n/f₀ n) atTop (𝓝 a))
    (hlg : Tendsto (fun n => g n/f₀ n) atTop (𝓝 b)) :
    Tendsto (fun n => productCoeff f g n/f₀ n) atTop
      (𝓝 ((∑' n, r^n*f n)*b + (∑' n, r^n*g n)*a)) := by
  have hnon : ∀ᶠ n in atTop, f₀ n ≠ 0 := by
    filter_upwards [hbase.eventually_const_lt hc] with n hn h
    simp [h] at hn
  have bound (F : ℕ → ℝ) (t : ℝ)
      (ht : Tendsto (fun n => F n/f₀ n) atTop (𝓝 t)) :
      ∃ K : ℝ, 0 ≤ K ∧ (∀ n, |r^n*F n| / reference (3/2) n ≤ K) ∧
        Summable (fun n => |r^n*F n|) := by
    have lim : Tendsto (fun n => r^n*F n/reference (3/2) n) atTop (𝓝 (t*c)) := by
      apply (ht.mul hbase).congr'
      filter_upwards [hnon] with n hn
      field_simp [hn, (reference_pos (3/2) n).ne']
    obtain ⟨K,hK⟩ := lim.abs.bddAbove_range
    have hbound (n : ℕ) : |r^n*F n| / reference (3/2) n ≤ max 0 K := by
      have hl := hK (Set.mem_range_self n)
      simp only [abs_div, abs_of_pos (reference_pos (3/2) n)] at hl
      exact hl.trans (le_max_right _ _)
    refine ⟨max 0 K,le_max_left _ _,hbound,?_⟩
    apply Summable.of_nonneg_of_le (fun n => abs_nonneg _)
      (fun n => (div_le_iff₀ (reference_pos (3/2) n)).mp (hbound n))
    exact (reference_summable (p := 3/2) (by norm_num)).mul_left _
  obtain ⟨K,hK,hf,hs⟩ := bound f a hlf
  obtain ⟨L,hL,hg,hu⟩ := bound g b hlg
  exact convolution_relative r f₀ f g hr hs hu hc hK hL hf hg hbase hlf hlg

end Density.Convolution
