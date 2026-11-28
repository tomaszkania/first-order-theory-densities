import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The real-valued density estimates in the paper. The inputs to the numerical
corollary are the finite-prefix packing inequalities and the three lower
endpoints computed by interval arithmetic; no numerical assertion about the
classifier is assumed without being exposed as a hypothesis. -/
namespace Density.Ratio
open Filter
open scoped Topology BigOperators

noncomputable def estimate (a b θ : ℝ) : ℝ := (1+θ)*a / (1-b+θ*a)

private lemma den_pos {a b θ : ℝ} (ha : 0 ≤ a) (hb : b < 1) (hθ : 0 ≤ θ) :
    0 < 1-b+θ*a := add_pos_of_pos_of_nonneg (sub_pos.mpr hb) (mul_nonneg hθ ha)

/-- Monotonicity in the three independent inputs on their actual domain. -/
theorem estimate_mono {a₀ b₀ θ₀ a b θ : ℝ} (ha₀ : 0 ≤ a₀) (hθ₀ : 0 ≤ θ₀)
    (ha : a₀ ≤ a) (hb : b₀ ≤ b) (hθ : θ₀ ≤ θ) (hab : a+b < 1) :
    estimate a₀ b₀ θ₀ ≤ estimate a b θ := by
  have aN := le_trans ha₀ ha
  have bLt : b < 1 := by linarith only [aN, hab]
  have b₀Lt := lt_of_le_of_lt hb bLt
  unfold estimate
  calc
    _ ≤ (1+θ₀)*a / (1-b₀+θ₀*a) := by
      apply (div_le_div_iff₀ (den_pos ha₀ b₀Lt hθ₀) (den_pos aN b₀Lt hθ₀)).2
      nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha)
        (show 0 ≤ 1+θ₀ by linarith)) (sub_nonneg.mpr (le_of_lt b₀Lt))]
    _ ≤ (1+θ₀)*a / (1-b+θ₀*a) := by
      apply (div_le_div_iff₀ (den_pos aN b₀Lt hθ₀) (den_pos aN bLt hθ₀)).2
      nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ 1+θ₀ by linarith) aN)
        (sub_nonneg.mpr hb)]
    _ ≤ (1+θ)*a / (1-b+θ*a) := by
      apply (div_le_div_iff₀ (den_pos aN bLt hθ₀) (den_pos aN bLt (le_trans hθ₀ hθ))).2
      nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ) aN)
        (show 0 ≤ 1-a-b by linarith)]

/-- Sum over the two choices for each of k prefix quantifiers. -/
theorem prefix_weight_limit {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : 2*ρ < 1) :
    Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, (2:ℝ)^k * ρ^(k+1))
      atTop (𝓝 (ρ/(1-2*ρ))) := by
  have hg := (hasSum_geometric_of_lt_one (show 0 ≤ 2*ρ by linarith) hsmall).tendsto_sum_nat
  have h := hg.const_mul ρ
  simpa [div_eq_mul_inv, Finset.mul_sum, mul_pow, pow_succ, mul_assoc, mul_left_comm, mul_comm]
    using h

/-- Passing to the limit is justified from finite disjoint prefix families:
we do not presume countable additivity of asymptotic density. -/
theorem prefix_packing {ρ a b u : ℝ} (hρ : 0 ≤ ρ) (hsmall : 2*ρ < 1)
    (finitePack : ∀ K : ℕ,
      u+b+(∑ k ∈ Finset.range K, (2:ℝ)^k * ρ^(k+1))*(u-a) ≤ 1) :
    u+b+(ρ/(1-2*ρ))*(u-a) ≤ 1 := by
  apply le_of_tendsto_of_tendsto' (b := atTop) (f := fun K : ℕ =>
    u+b+(∑ k ∈ Finset.range K, (2:ℝ)^k * ρ^(k+1))*(u-a)) (g := fun _ => 1)
    _ tendsto_const_nhds finitePack
  exact tendsto_const_nhds.add ((prefix_weight_limit hρ hsmall).mul_const (u-a))

/-- Algebraic conclusion of the prefix-packing lemma. -/
theorem estimate_le_ratio {a b θ t u : ℝ} (ha : 0 ≤ a) (hb : b < 1) (hθ : 0 ≤ θ)
    (ht : a ≤ t) (hu : 0 < u) (hpack : u+b+θ*(u-a) ≤ 1) :
    estimate a b θ ≤ t/u := by
  have hd := den_pos ha hb hθ
  apply (div_le_div_iff₀ hd hu).2
  calc
    (1+θ)*a*u = a*((1+θ)*u) := by ring
    _ ≤ a*(1-b+θ*a) := mul_le_mul_of_nonneg_left (by nlinarith only [hpack]) ha
    _ ≤ t*(1-b+θ*a) := mul_le_mul_of_nonneg_right ht hd.le

/-- Endpoints are exact rational literals in ℝ, not floating-point data. -/
theorem rational_endpoint_check :
    estimate (3973255/10000000) (4140923/10000000) (5110810/10000000) =
      1200782027731/1577946427731 ∧
    (7609/10000 : ℝ) < 1200782027731/1577946427731 := by
  constructor <;> norm_num [estimate]

theorem numerical_lower_bound {ρ a b t u : ℝ}
    (hρ : 0 ≤ ρ) (hsmall : 2*ρ < 1) (ht : a ≤ t) (hu : 0 < u)
    (ha : 3973255/10000000 ≤ a) (hb : 4140923/10000000 ≤ b)
    (hθ : 5110810/10000000 ≤ ρ/(1-2*ρ)) (hab : a+b < 1)
    (finitePack : ∀ K : ℕ,
      u+b+(∑ k ∈ Finset.range K, (2:ℝ)^k * ρ^(k+1))*(u-a) ≤ 1) :
    7609/10000 < t/u := by
  have aN : 0 ≤ a := le_trans (by norm_num : (0:ℝ) ≤ 3973255/10000000) ha
  have h := estimate_mono (by norm_num) (by norm_num) ha hb hθ hab
  rw [rational_endpoint_check.1] at h
  exact lt_of_lt_of_le rational_endpoint_check.2 (le_trans h
    (estimate_le_ratio aN (by linarith) (by linarith) ht hu (prefix_packing hρ hsmall finitePack)))

/-- Rewriting the limiting gap from a size shift gives the upper ratio bound. -/
theorem upper_bound {ρ t u : ℝ} (s : ℕ) (hu : 0 < u) (gap : ρ^(s+1)*u ≤ u-t) :
    t/u ≤ 1-ρ^(s+1) := by
  apply (div_le_iff₀ hu).2
  nlinarith only [gap]


/-- The paper's normalisation: f(n) ∼ c·ρ⁻ⁿ n⁻³ᐟ² precisely when
this sequence tends to c (for c nonzero). -/
noncomputable def amplitude (ρ : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  f n * ρ^n * (n:ℝ) * Real.sqrt n

/-- Translation by any fixed size s in the counting asymptotic. Here f and g
may count different openness levels, with limiting amplitudes c and d. -/
theorem fixed_shift {ρ c d : ℝ} {f g : ℕ → ℝ} (s : ℕ) (hρ : 0 < ρ)
    (hd : d ≠ 0) (hf : Tendsto (amplitude ρ f) atTop (𝓝 c))
    (hg : Tendsto (amplitude ρ g) atTop (𝓝 d)) :
    Tendsto (fun n => f n / g (n+s)) atTop (𝓝 ((c/d)*ρ^s)) := by
  have hg' := (tendsto_add_atTop_iff_nat (f := amplitude ρ g) s).2 hg
  have h1 : Tendsto (fun n : ℕ => ((n+s:ℕ):ℝ) / (n:ℝ)) atTop (𝓝 1) := by
    simpa only [Nat.cast_add, inv_div, inv_one] using
      (tendsto_natCast_div_add_atTop (s:ℝ)).inv₀ one_ne_zero
  have h2 : Tendsto (fun n : ℕ => Real.sqrt (((n+s:ℕ):ℝ)/(n:ℝ))) atTop (𝓝 1) := by
    simpa only [Real.sqrt_one, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 1).comp h1
  have hlim := ((((hf.div hg' hd).mul_const (ρ^s)).mul h1).mul h2)
  apply Filter.Tendsto.congr' (f₁ := fun n =>
    amplitude ρ f n / amplitude ρ g (n+s) * ρ^s *
      (((n+s:ℕ):ℝ)/(n:ℝ)) * Real.sqrt (((n+s:ℕ):ℝ)/(n:ℝ))) _ (by simpa using hlim)
  filter_upwards [eventually_gt_atTop (0:ℕ), hg'.eventually_ne hd] with n hn hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hns : (0:ℝ) < ((n+s:ℕ):ℝ) := by exact_mod_cast (show 0 < n+s by omega)
  have hgn : g (n+s) ≠ 0 := by
    intro hz
    exact hG (by simp [amplitude, hz])
  rw [Real.sqrt_div hns.le]
  simp only [amplitude, pow_add]
  field_simp [hgn, hρ.ne', hn'.ne', hns.ne',
    (Real.sqrt_pos.2 hn').ne', (Real.sqrt_pos.2 hns).ne']

/-- The upper-gap proof after counting the injection. Input 'counts' is the
pointwise finite-size comparison, before any passage to limiting densities. -/
theorem gap_from_counts {ρ c t u : ℝ} {F T U : ℕ → ℝ} (s : ℕ)
    (hρ : 0 < ρ) (hc : 0 < c) (hu : 0 < u)
    (hF : Tendsto (amplitude ρ F) atTop (𝓝 c))
    (hT : Tendsto (fun n => T n / F n) atTop (𝓝 t))
    (hU : Tendsto (fun n => U n / F n) atTop (𝓝 u))
    (counts : ∀ n, U n ≤ U (n+s) - T (n+s)) :
    t/u ≤ 1-ρ^s := by
  have hshift : Tendsto (fun n => F n / F (n+s)) atTop (𝓝 (ρ^s)) := by
    simpa [hc.ne'] using fixed_shift s hρ hc.ne' hF hF
  have hnonneg : ∀ᶠ n in atTop, 0 < F n := by
    filter_upwards [hF.eventually_const_lt hc] with n hn
    by_contra! hn'
    exact hn.not_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn'
        (pow_nonneg hρ.le n)) (Nat.cast_nonneg n)) (Real.sqrt_nonneg _))
  have hshiftPos : ∀ᶠ n in atTop, 0 < F (n+s) :=
    (tendsto_add_atTop_iff_nat (f := id) s).2 tendsto_id hnonneg
  have hlim := (hU.mul hshift)
  have hdiff := ((tendsto_add_atTop_iff_nat (f := fun n => U n / F n) s).2 hU).sub
    ((tendsto_add_atTop_iff_nat (f := fun n => T n / F n) s).2 hT)
  have gap : u * ρ^s ≤ u-t := by
    apply le_of_tendsto_of_tendsto hlim hdiff
    filter_upwards [hnonneg, hshiftPos] with n hn hs
    change U n / F n * (F n / F (n+s)) ≤ U (n+s)/F (n+s) - T (n+s)/F (n+s)
    rw [← sub_div]
    calc
      _ = U n / F (n+s) := by field_simp [hn.ne',hs.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (counts n) hs.le
  apply (div_le_iff₀ hu).2
  nlinarith only [gap]

end Density.Ratio
