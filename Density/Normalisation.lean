import Density.Ratio
import Density.Convolution

/-! The two coefficient normalisations used in the counting and convolution
arguments have the same limit. Positive amplitudes entail divergent counts. -/
namespace Density.Normalisation

open Filter Topology

private theorem identity (r : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    r^n*f n / Convolution.reference (3/2) n *
      (((n:ℝ)/(n+1))^(3/2:ℝ)) = Ratio.amplitude r f n := by
  have hplus : 0 < (n:ℝ)+1 := by positivity
  rw [Convolution.reference, Real.div_rpow (by positivity) hplus.le,
    Real.div_rpow (by positivity) hplus.le, Real.one_rpow]
  have hne := (Real.rpow_pos_of_pos hplus (3/2)).ne'
  have he : (n:ℝ)^(3/2:ℝ) = n*Real.sqrt n := by
    rcases Nat.eq_zero_or_pos n with e|hn
    · simp [e, Real.zero_rpow (by norm_num : (3/2:ℝ)≠0)]
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    rw [show (3/2:ℝ)=1+(1/2) by norm_num, Real.rpow_add hp,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [he, Ratio.amplitude]
  field_simp

theorem amplitude_iff {r c : ℝ} {f : ℕ → ℝ} :
    Tendsto (Ratio.amplitude r f) atTop (𝓝 c) ↔
    Tendsto (fun n => r^n*f n / Convolution.reference (3/2) n) atTop (𝓝 c) := by
  let w := fun n : ℕ => ((n:ℝ)/(n+1))^(3/2:ℝ)
  have hw0 := (tendsto_natCast_div_add_atTop (1:ℝ)).rpow_const (p:=(3/2:ℝ)) (Or.inl one_ne_zero)
  have hw : Tendsto w atTop (𝓝 1) := by simpa [w] using hw0
  constructor
  · intro h
    have ht := h.div hw one_ne_zero
    apply Filter.Tendsto.congr' _ (by simpa only [div_one] using ht)
    filter_upwards [hw.eventually_ne one_ne_zero] with n hn
    change Ratio.amplitude r f n / w n = _
    apply (div_eq_iff hn).mpr
    exact (identity r f n).symm
  · intro h
    have ht := h.mul hw
    apply Filter.Tendsto.congr' (Filter.Eventually.of_forall (identity r f)) (by simpa using ht)

theorem counts_atTop {r c : ℝ} {f : ℕ → ℝ} (hr : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (h : Tendsto (Ratio.amplitude r f) atTop (𝓝 c)) : Tendsto f atTop atTop := by
  let d := fun n : ℕ => r^n*(n:ℝ)*Real.sqrt n
  have hd0 : Tendsto d atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_const_mul_const_pow_of_lt_one 2 hr.le hr1)
    · exact Filter.Eventually.of_forall (fun n => by dsimp [d]; positivity)
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hs : Real.sqrt n ≤ n := by
        apply (Real.sqrt_le_left (by positivity)).mpr
        nlinarith [mul_nonneg (show (0:ℝ) ≤ n-1 by linarith) (Nat.cast_nonneg (α:=ℝ) n)]
      change r^n*n*Real.sqrt n ≤ (n:ℝ)^2*r^n
      calc
        _ ≤ r^n*n*n := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = _ := by ring
  have hdpos : ∀ᶠ n in atTop, 0 < d n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    dsimp [d]; positivity
  have hd : Tendsto d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hd0, hdpos⟩
  have ht := h.pos_mul_atTop hc hd.inv_tendsto_nhdsGT_zero
  apply ht.congr'
  filter_upwards [hdpos] with n hn
  change Ratio.amplitude r f n * (d n)⁻¹ = f n
  rw [← div_eq_mul_inv]
  exact (div_eq_iff hn.ne').mpr (by unfold Ratio.amplitude d; ring)

end Density.Normalisation
