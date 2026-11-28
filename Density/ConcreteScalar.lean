import Density.InputSound
import Density.Counting

/-! Algebraic identification of the numerical inputs from the characteristic
equations of the unrestricted series with P(y)=y+2y². -/
namespace Density.ConcreteScalar

theorem characteristic {r a : ℝ} (hr : 0 < r) (hsmall : r < 1/2)
    (ha : 0 ≤ a) (value : a = r^3/(1-r)^2 + 3*r*a + 2*r*a^2)
    (critical : 1 = 3*r + 4*r*a) :
    r = 1/(2+Real.sqrt (1+2*Real.sqrt 2)) ∧ a = (1-3*r)/(4*r) := by
  have h1 : 0 < 1-r := by linarith
  have s : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have b0 : 0 ≤ a*(1-r) := mul_nonneg ha h1.le
  have b1 : 0 ≤ r*Real.sqrt 2/2 := by positivity
  have v : 2*r*a^2 = r^3/(1-r)^2 := by nlinarith only [value,congrArg (fun x : ℝ => a*x) critical]
  have v' := (eq_div_iff (pow_ne_zero 2 h1.ne')).1 v
  have vv : (a*(1-r))^2 = (r*Real.sqrt 2/2)^2 := by
    have h := (mul_left_cancel₀ hr.ne' (show r*(2*(a*(1-r))^2) = r*(r^2) by nlinarith only [v']))
    nlinarith only [h,congrArg (fun x : ℝ => r^2*x) sq]
  have ab : a*(1-r) = r*Real.sqrt 2/2 := (sq_eq_sq₀ b0 b1).mp vv
  have ca := congrArg (fun x : ℝ => x*(1-r)) critical
  have cb := congrArg (fun x : ℝ => 4*r*x) ab
  have cc : (1-2*r)^2 = r^2*(1+2*Real.sqrt 2) := by nlinarith only [ca,cb]
  let x : ℝ := Real.sqrt (1+2*Real.sqrt 2)
  have x0 : 0 ≤ x := Real.sqrt_nonneg _
  have xsq : x^2 = 1+2*Real.sqrt 2 := Real.sq_sqrt (by linarith)
  have eq : (1-2*r)^2 = (r*x)^2 := by
    rw [mul_pow,xsq]; exact cc
  have rx : 1-2*r = r*x := (sq_eq_sq₀ (by linarith) (mul_nonneg hr.le x0)).mp eq
  constructor
  · apply (eq_div_iff (by positivity : 2+x ≠ 0)).mpr; linarith
  · apply (eq_div_iff (by positivity : 4*r ≠ 0)).mpr; linarith

/-- The more precise tail bound r^m V(r) of Appendix A implies the simpler
uniform bound used in the fixed-point integer implementation. -/
theorem tail_factor {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1/3) :
    r^2/(1-r)^3 ≤ 1 := by
  have t : 2/3 ≤ 1-r := by linarith
  have a := pow_le_pow_left₀ h0 h1 2
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3) t 3
  apply (div_le_iff₀ (pow_pos (by linarith) 3)).mpr
  nlinarith only [a,b]

theorem geometric {r : ℝ} (hr : r ≠ 1) (m : ℕ) :
    InputSound.geom r m = r*(1-r^m)/(1-r) := by
  induction m with
  | zero => simp [InputSound.geom]
  | succ m ih =>
    rw [InputSound.geom,ih,pow_succ]
    field_simp [sub_ne_zero.mpr (Ne.symm hr)]; ring

/-- Build the exact input accepted by the numerical prover from the scalar
identities in the counting proposition and its tail estimate. -/
noncomputable def model (r a : ℝ) (v c : ℕ → ℝ) (hr : 0 < r) (hsmall : r < 1/2)
    (ha : 0 ≤ a) (v0 : ∀ m, 0 ≤ v m) (vb : ∀ m, v m ≤ a) (cp : ∀ m, 0 < c m)
    (value : a = r^3/(1-r)^2 + 3*r*a + 2*r*a^2) (crit : 1 = 3*r+4*r*a)
    (tail : ∀ m, a-v m ≤ r^m * (r^2/(1-r)^3))
    (fixp : ∀ m, v m = r^3*(1-r^m)^2/(1-r)^2 + 2*r*v (m+1) +r*v m + 2*r*(v m)^2)
    (bal : ∀ m, 1 = 2*r*c (m+1)/c m + r*(1+4*v m)) : InputSound.Model where
  r := r
  radius := (characteristic hr hsmall ha value crit).1
  a := v
  d := fun m => c m / c 0
  nonneg := v0
  upper m := (vb m).trans_eq (characteristic hr hsmall ha value crit).2
  tail m := by
    rw [← (characteristic hr hsmall ha value crit).2]
    have t : r ≤ 1/3 := by nlinarith only [crit,mul_nonneg hr.le ha]
    exact (tail m).trans (by simpa using mul_le_mul_of_nonneg_left (tail_factor hr.le t) (pow_nonneg hr.le m))
  fixed m := by
    have h1 : 1-r ≠ 0 := by linarith
    unfold InputSound.atomic
    rw [geometric (by linarith)]
    convert fixp m using 1
    field_simp [h1]
  d0 := div_self (cp 0).ne'
  balance m := by
    have h := (bal m)
    field_simp [(cp m).ne'] at h
    field_simp [(cp 0).ne',hr.ne']
    nlinarith only [h]

/-- With the literal size-95 witness the excluded mass fraction is at least
r^96. These rational endpoints justify the mantissa printed in the paper. -/
theorem choice_gap_decimal (W : InputSound.Model) :
    (453614927:ℝ)/10^66 < W.r^96 ∧ W.r^96 < (453614928:ℝ)/10^66 := by
  have lo := pow_le_pow_left₀ (GridBounds.val_nonneg _) (InputSound.bracket W).1 96
  have hi := pow_le_pow_left₀ (InputSound.rpos W).le (InputSound.bracket W).2 96
  constructor
  · apply lt_of_lt_of_le _ lo
    norm_num [GridBounds.val,Computation.rLo,Computation.scale]
  · apply lt_of_le_of_lt hi
    norm_num [GridBounds.val,Computation.rHi,Computation.scale]

end Density.ConcreteScalar
