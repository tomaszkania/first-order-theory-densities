import Density.ConcreteScalar
import Density.LocalBalance
import Density.GridBounds

/-!
# The scalar model from the actual formula series

For each depth m the series a_m = Σ r^(size f) over m-scoped formulae is
evaluated at the algebraic radius r = 1/(2+√(1+2√2)). We prove that it is
finite, satisfies the scalar fixed-point system, increases to the double root
(1-3r)/(4r), and obeys the tail estimate. This builds an `InputSound.Model`
with no hypotheses, whose side masses are the actual series, so the
`sides` field of `OpenCounts` is discharged as well.
-/

namespace Density.SeriesModel
open Filter Topology ENNReal
open scoped BigOperators

/-! ## The radius -/

noncomputable def r : ℝ := 1/(2+Real.sqrt (1+2*Real.sqrt 2))
noncomputable def top : ℝ := (1-3*r)/(4*r)
noncomputable def atomLimit : ℝ := r^3/(1-r)^2

theorem r_bounds : (1/4:ℝ) < r ∧ r < 1/3 := by
  obtain ⟨lo,hi⟩ := GridBounds.radius_bracket
  constructor
  · refine lt_of_lt_of_le ?_ lo
    norm_num [GridBounds.val,Computation.rLo,Computation.scale]
  · refine lt_of_le_of_lt hi ?_
    norm_num [GridBounds.val,Computation.rHi,Computation.scale]

theorem r_pos : 0 < r := lt_trans (by norm_num) r_bounds.1
theorem r_lt_one : r < 1 := lt_trans r_bounds.2 (by norm_num)

theorem top_nonneg : 0 ≤ top := by
  unfold top
  exact div_nonneg (by linarith [r_bounds.2]) (by linarith [r_pos])

theorem crit : 1 = 3*r + 4*r*top := by
  unfold top; field_simp [r_pos.ne']; ring

/-- (1-3r)(1-r) = 2√2 r², the characteristic identity at the radius. -/
private theorem char_id : (1-3*r)*(1-r) = 2*Real.sqrt 2*r^2 := by
  set x := Real.sqrt (1+2*Real.sqrt 2) with hx
  have xsq : x^2 = 1+2*Real.sqrt 2 := Real.sq_sqrt (by positivity)
  have x0 : 0 ≤ x := Real.sqrt_nonneg _
  have rx : r*(2+x) = 1 := by
    unfold r; rw [← hx]; field_simp
  have h : 1-2*r = r*x := by linarith
  linear_combination (1-2*r+r*x) * h + r^2 * xsq

theorem atom_eq : atomLimit = 2*r*top^2 := by
  have h1 : (1-r) ≠ 0 := by linarith [r_lt_one]
  have s2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have c := char_id
  unfold atomLimit top
  rw [div_eq_iff (pow_ne_zero 2 h1)]
  field_simp [r_pos.ne']
  nlinarith only [congrArg (fun t => t^2) c, s2]

theorem value : top = atomLimit + 3*r*top + 2*r*top^2 := by
  rw [atom_eq]; linear_combination top * crit

/-! ## Weights in `ℝ≥0∞` -/

noncomputable def R : ℝ≥0∞ := ENNReal.ofReal r

open Classical in
noncomputable def wt (m : ℕ) (f : Formula) : ℝ≥0∞ := if f.Scoped m then R^f.size else 0

open Classical in
noncomputable def twt (m N : ℕ) (f : Formula) : ℝ≥0∞ :=
  if f.Scoped m ∧ f.size ≤ N then R^f.size else 0

noncomputable def V (m : ℕ) : ℝ≥0∞ := ∑' f, wt m f
noncomputable def T (m N : ℕ) : ℝ≥0∞ := ∑' f, twt m N f

/-- Decomposition of a sum over formulae by the outermost constructor. -/
private def split : Formula ≃ (ℕ × ℕ) ⊕ (Formula ⊕ ((Formula × Formula) ⊕
    ((Formula × Formula) ⊕ (Formula ⊕ Formula)))) where
  toFun
    | .mem i j => .inl (i,j)
    | .neg f => .inr (.inl f)
    | .conj f g => .inr (.inr (.inl (f,g)))
    | .disj f g => .inr (.inr (.inr (.inl (f,g))))
    | .all f => .inr (.inr (.inr (.inr (.inl f))))
    | .ex f => .inr (.inr (.inr (.inr (.inr f))))
  invFun
    | .inl p => .mem p.1 p.2
    | .inr (.inl f) => .neg f
    | .inr (.inr (.inl p)) => .conj p.1 p.2
    | .inr (.inr (.inr (.inl p))) => .disj p.1 p.2
    | .inr (.inr (.inr (.inr (.inl f)))) => .all f
    | .inr (.inr (.inr (.inr (.inr f)))) => .ex f
  left_inv f := by cases f <;> rfl
  right_inv s := by
    rcases s with p | f | p | p | f | f <;> rfl

theorem decomp (g : Formula → ℝ≥0∞) :
    ∑' f, g f = ∑' p : ℕ × ℕ, g (.mem p.1 p.2) + (∑' f, g (.neg f) +
      (∑' p : Formula × Formula, g (.conj p.1 p.2) +
      (∑' p : Formula × Formula, g (.disj p.1 p.2) +
      (∑' f, g (.all f) + ∑' f, g (.ex f))))) := by
  rw [← split.symm.tsum_eq g]
  simp only [ENNReal.summable.tsum_sum ENNReal.summable]
  rfl

/-- The product of two sums over formulae. -/
private theorem tsum_pair (u v : Formula → ℝ≥0∞) :
    ∑' p : Formula × Formula, u p.1 * v p.2 = (∑' f, u f) * ∑' g, v g := by
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]

noncomputable def atomSum (m : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, R^(i+j+3)

private theorem atoms_exact (m : ℕ) :
    ∑' p : ℕ × ℕ, wt m (.mem p.1 p.2) = atomSum m := by
  rw [tsum_eq_sum (s := Finset.range m ×ˢ Finset.range m)]
  · rw [atomSum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    simp [wt, Formula.Scoped, Formula.size, hi, hj]
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
    simp only [wt, Formula.Scoped]
    rw [if_neg]; omega

theorem V_eq (m : ℕ) : V m = atomSum m + 2*R*V (m+1) + R*V m + 2*R*(V m)^2 := by
  have neg : ∀ f, wt m (.neg f) = R * wt m f := by
    intro f; simp only [wt, Formula.Scoped, Formula.size]
    split_ifs <;> simp [pow_succ, mul_comm]
  have conj : ∀ f g, wt m (.conj f g) = R * (wt m f * wt m g) := by
    intro f g; simp only [wt, Formula.Scoped, Formula.size]
    split_ifs <;> simp_all [pow_succ, pow_add]; ring
  have disj : ∀ f g, wt m (.disj f g) = R * (wt m f * wt m g) := by
    intro f g; simp only [wt, Formula.Scoped, Formula.size]
    split_ifs <;> simp_all [pow_succ, pow_add]; ring
  have all : ∀ f, wt m (.all f) = R * wt (m+1) f := by
    intro f; simp only [wt, Formula.Scoped, Formula.size]
    split_ifs <;> simp [pow_succ, mul_comm]
  have ex : ∀ f, wt m (.ex f) = R * wt (m+1) f := by
    intro f; simp only [wt, Formula.Scoped, Formula.size]
    split_ifs <;> simp [pow_succ, mul_comm]
  unfold V
  conv_lhs => rw [decomp (wt m), atoms_exact]
  simp only [neg, conj, disj, all, ex, ENNReal.tsum_mul_left]
  rw [tsum_pair (wt m) (wt m)]
  ring


/-! ## Finiteness through truncation by size -/

theorem size_pos (f : Formula) : 0 < f.size := by
  cases f <;> simp [Formula.size]

theorem T_zero (m : ℕ) : T m 0 = 0 := by
  unfold T; apply ENNReal.tsum_eq_zero.mpr; intro f
  have := size_pos f
  simp only [twt]; rw [if_neg]; omega

theorem T_step (m N : ℕ) :
    T m (N+1) ≤ atomSum m + 2*R*T (m+1) N + R*T m N + 2*R*(T m N)^2 := by
  have atom : ∀ p : ℕ × ℕ, twt m (N+1) (.mem p.1 p.2) ≤ wt m (.mem p.1 p.2) := by
    intro p; simp only [twt, wt]; split_ifs <;> simp_all
  have neg : ∀ f, twt m (N+1) (.neg f) ≤ R * twt m N f := by
    intro f; simp only [twt, Formula.Scoped, Formula.size]
    split_ifs <;> simp_all [pow_succ, mul_comm]
  have bin : ∀ f g, (f.Scoped m ∧ g.Scoped m) ∧ f.size + g.size + 1 ≤ N+1 →
      R^(f.size+g.size+1) ≤ R * (twt m N f * twt m N g) := by
    intro f g h
    simp only [twt]; rw [if_pos ⟨h.1.1, by omega⟩, if_pos ⟨h.1.2, by omega⟩]
    rw [pow_succ, pow_add]; exact le_of_eq (by ring)
  have conj : ∀ f g, twt m (N+1) (.conj f g) ≤ R * (twt m N f * twt m N g) := by
    intro f g; simp only [twt.eq_1 m (N+1), Formula.Scoped, Formula.size]
    split_ifs with h
    · exact bin f g h
    · exact zero_le _
  have disj : ∀ f g, twt m (N+1) (.disj f g) ≤ R * (twt m N f * twt m N g) := by
    intro f g; simp only [twt.eq_1 m (N+1), Formula.Scoped, Formula.size]
    split_ifs with h
    · exact bin f g h
    · exact zero_le _
  have all : ∀ f, twt m (N+1) (.all f) ≤ R * twt (m+1) N f := by
    intro f; simp only [twt, Formula.Scoped, Formula.size]
    split_ifs <;> simp_all [pow_succ, mul_comm]
  have ex : ∀ f, twt m (N+1) (.ex f) ≤ R * twt (m+1) N f := by
    intro f; simp only [twt, Formula.Scoped, Formula.size]
    split_ifs <;> simp_all [pow_succ, mul_comm]
  unfold T
  rw [decomp (twt m (N+1))]
  calc _ ≤ atomSum m + (∑' f, R * twt m N f + (∑' p : Formula × Formula, R * (twt m N p.1 * twt m N p.2) +
        (∑' p : Formula × Formula, R * (twt m N p.1 * twt m N p.2) +
        (∑' f, R * twt (m+1) N f + ∑' f, R * twt (m+1) N f)))) := by
        rw [← atoms_exact]
        gcongr with p f p p f f
        exacts [atom p, neg f, conj _ _, disj _ _, all f, ex f]
    _ = _ := by
        simp only [ENNReal.tsum_mul_left]
        rw [tsum_pair (twt m N) (twt m N)]
        ring

noncomputable def realAtom (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, r^(i+j+3)

theorem atomSum_eq (m : ℕ) : atomSum m = ENNReal.ofReal (realAtom m) := by
  have r0 := r_pos
  unfold atomSum realAtom R
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_pow r_pos.le _).symm

theorem realAtom_eq (m : ℕ) : realAtom m = r^3*(1-r^m)^2/(1-r)^2 := by
  have h1 : (1-r) ≠ 0 := by linarith [r_lt_one]
  have g : ∑ i ∈ Finset.range m, r^i = (1-r^m)/(1-r) := by
    rw [geom_sum_eq (by linarith [r_lt_one]), ← neg_div_neg_eq]
    congr 1 <;> ring
  have e : realAtom m = r^3 * ((∑ i ∈ Finset.range m, r^i) * (∑ j ∈ Finset.range m, r^j)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]; unfold realAtom
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, g]
  field_simp

theorem realAtom_nonneg (m : ℕ) : 0 ≤ realAtom m :=
  have r0 := r_pos
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem realAtom_le (m : ℕ) : realAtom m ≤ atomLimit := by
  rw [realAtom_eq, atomLimit]
  have p0 : 0 ≤ r^m := pow_nonneg r_pos.le m
  have p1 : r^m ≤ 1 := pow_le_one₀ r_pos.le r_lt_one.le
  have : (1-r^m)^2 ≤ 1 := by nlinarith
  have h1 : 0 < (1-r)^2 := by have := r_lt_one; nlinarith
  rw [div_le_div_iff_of_pos_right h1]
  nlinarith [pow_pos r_pos 3]

/-- The right-hand side of the scalar system, transported to `ℝ≥0∞`. -/
theorem combo {A x y : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal A + 2*R*ENNReal.ofReal y + R*ENNReal.ofReal x + 2*R*(ENNReal.ofReal x)^2 =
      ENNReal.ofReal (A + 2*r*y + r*x + 2*r*x^2) := by
  have r0 := r_pos
  unfold R
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hx, ENNReal.ofReal_ofNat]

theorem T_le (N m : ℕ) : T m N ≤ ENNReal.ofReal top := by
  induction N generalizing m with
  | zero => rw [T_zero]; exact zero_le _
  | succ N ih =>
    refine (T_step m N).trans ?_
    calc _ ≤ ENNReal.ofReal atomLimit + 2*R*ENNReal.ofReal top + R*ENNReal.ofReal top +
          2*R*(ENNReal.ofReal top)^2 := by
          rw [atomSum_eq]
          gcongr
          · exact realAtom_le m
          · exact ih _
          · exact ih _
          · exact ih _
      _ = ENNReal.ofReal top := by
          have r1 := r_lt_one
          rw [combo (by unfold atomLimit; exact div_nonneg (pow_pos r_pos 3).le (sq_nonneg _))
            top_nonneg top_nonneg]
          congr 1; linear_combination (-1:ℝ) * value

theorem V_le (m : ℕ) : V m ≤ ENNReal.ofReal top := by
  unfold V
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let N := s.sup Formula.size
  calc ∑ f ∈ s, wt m f = ∑ f ∈ s, twt m N f := by
        refine Finset.sum_congr rfl fun f hf => ?_
        have : f.size ≤ N := Finset.le_sup (f := Formula.size) hf
        simp only [wt, twt]; split_ifs <;> simp_all
    _ ≤ T m N := ENNReal.sum_le_tsum s
    _ ≤ _ := T_le N m

theorem V_ne_top (m : ℕ) : V m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (V_le m)


/-! ## The real sequence -/

noncomputable def v (m : ℕ) : ℝ := (V m).toReal

theorem v_nonneg (m : ℕ) : 0 ≤ v m := ENNReal.toReal_nonneg

theorem V_eq_ofReal (m : ℕ) : V m = ENNReal.ofReal (v m) :=
  (ENNReal.ofReal_toReal (V_ne_top m)).symm

theorem v_le (m : ℕ) : v m ≤ top :=
  (ENNReal.toReal_le_of_le_ofReal top_nonneg (V_le m))

theorem v_fixed (m : ℕ) : v m = realAtom m + 2*r*v (m+1) + r*v m + 2*r*(v m)^2 := by
  have h := V_eq m
  rw [V_eq_ofReal, V_eq_ofReal, atomSum_eq, combo (realAtom_nonneg m) (v_nonneg m) (v_nonneg _)] at h
  have r0 := r_pos
  exact (ENNReal.ofReal_eq_ofReal_iff (v_nonneg m)
    (by have := v_nonneg m; have := v_nonneg (m+1); have := realAtom_nonneg m; positivity)).1 h

private theorem scoped_mono {p : Formula} {m n : ℕ} (hmn : m ≤ n) (hp : p.Scoped m) :
    p.Scoped n := by
  induction p generalizing m n with
  | mem => exact ⟨Nat.lt_of_lt_of_le hp.1 hmn, Nat.lt_of_lt_of_le hp.2 hmn⟩
  | neg _ ih => exact ih hmn hp
  | conj _ _ ih jh | disj _ _ ih jh => exact ⟨ih hmn hp.1, jh hmn hp.2⟩
  | all _ ih | ex _ ih => exact ih (Nat.succ_le_succ hmn) hp

theorem v_mono : Monotone v := by
  refine monotone_nat_of_le_succ fun m => ?_
  refine ENNReal.toReal_mono (V_ne_top _) (ENNReal.tsum_le_tsum fun f => ?_)
  simp only [wt]
  split_ifs with h h'
  · exact le_rfl
  · exact absurd (scoped_mono (Nat.le_succ m) h) h'
  · exact zero_le _
  · exact le_rfl

theorem realAtom_tendsto : Tendsto realAtom atTop (𝓝 atomLimit) := by
  have p : Tendsto (fun m : ℕ => r^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one r_pos.le r_lt_one
  have := ((tendsto_const_nhds (x := (1:ℝ))).sub p).pow 2
  have := ((tendsto_const_nhds (x := r^3)).mul this).div_const ((1-r)^2)
  simp only [sub_zero, one_pow, mul_one] at this
  have e : realAtom = fun m => r^3*(1-r^m)^2/(1-r)^2 := funext realAtom_eq
  rw [e, atomLimit]; exact this

/-- The series increase to the double root of the unrestricted equation. -/
theorem v_tendsto : Tendsto v atTop (𝓝 top) := by
  have bdd : BddAbove (Set.range v) := ⟨top, by rintro _ ⟨m,rfl⟩; exact v_le m⟩
  have hL := tendsto_atTop_ciSup v_mono bdd
  set L := ⨆ m, v m
  have h1 : Tendsto (fun m => v (m+1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  have rhs := ((realAtom_tendsto.add (h1.const_mul (2*r))).add (hL.const_mul r)).add
    ((hL.pow 2).const_mul (2*r))
  have eq : L = atomLimit + 2*r*L + r*L + 2*r*L^2 :=
    tendsto_nhds_unique hL (by
      refine rhs.congr fun m => ?_
      exact (v_fixed m).symm)
  have sq : 2*r*(L-top)^2 = 0 := by
    have a := atom_eq
    linear_combination (-1:ℝ) * eq + L * crit - a
  have : L - top = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((mul_eq_zero.1 sq).resolve_left (by linarith [r_pos]))
    exact this
  rwa [sub_eq_zero.1 this] at hL

/-- One step of the tail estimate. -/
theorem tail_step (m : ℕ) :
    top - v m ≤ (top - v (m+1)) + r^2/(1-r)^2 * r^m := by
  have r0 := r_pos
  have r1 := r_lt_one
  have h1 : 0 < 1-r := by linarith
  have fm := v_fixed m
  have val := value
  have cr := crit
  have vl := v_le m
  have v0 := v_nonneg m
  have dA : atomLimit - realAtom m ≤ 2*r*(r^2/(1-r)^2 * r^m) := by
    rw [realAtom_eq, atomLimit]
    have p0 : 0 ≤ r^m := pow_nonneg r0.le m
    have e : r^3/(1-r)^2 - r^3*(1-r^m)^2/(1-r)^2 = r^3/(1-r)^2*(2*r^m - (r^m)^2) := by ring
    rw [e]
    have : r^3/(1-r)^2*(2*r^m - (r^m)^2) ≤ r^3/(1-r)^2*(2*r^m) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    refine this.trans (le_of_eq ?_); ring
  -- e_m (1 - r - 2r(top + v_m)) = ΔA + 2r e_(m+1), and the factor is at least 2r.
  have key : (top - v m)*(1 - r - 2*r*(top + v m)) = (atomLimit - realAtom m) + 2*r*(top - v (m+1)) := by
    linear_combination val - fm
  have fac : 2*r ≤ 1 - r - 2*r*(top + v m) := by nlinarith
  have e0 : 0 ≤ top - v m := by linarith
  have : 2*r*(top - v m) ≤ 2*r*((top - v (m+1)) + r^2/(1-r)^2 * r^m) := by
    nlinarith [mul_le_mul_of_nonneg_left fac e0]
  exact le_of_mul_le_mul_left this (by linarith)

theorem tail (m : ℕ) : top - v m ≤ r^m * (r^2/(1-r)^3) := by
  have r0 := r_pos
  have r1 := r_lt_one
  have h1 : 0 < 1-r := by linarith
  set K := r^2/(1-r)^2
  have ind : ∀ k, top - v m ≤ K * r^m * (1 - r^k)/(1-r) + (top - v (m+k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have st := tail_step (m+k)
      have e : K * r^m * (1 - r^(k+1))/(1-r) = K * r^m * (1 - r^k)/(1-r) + K * r^(m+k) := by
        field_simp; ring
      rw [e, ← add_assoc m k 1]; linarith
  have lim : Tendsto (fun k => K * r^m * (1 - r^k)/(1-r) + (top - v (m+k))) atTop
      (𝓝 (K * r^m * (1 - 0)/(1-r) + (top - top))) := by
    have h2 : Tendsto (fun k => v (m+k)) atTop (𝓝 top) := by
      simpa [add_comm] using v_tendsto.comp (tendsto_add_atTop_nat m)
    refine ((((tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1)).const_mul _).div_const _)).add
      (tendsto_const_nhds.sub h2)
  have := ge_of_tendsto' lim ind
  refine this.trans (le_of_eq ?_)
  unfold K; field_simp; ring


/-! ## The scalar model -/

/-- The quantifier-weight recursion c_(m+1) = c_m (1 - r(1+4a_m))/(2r). -/
noncomputable def amp : ℕ → ℝ
  | 0 => 1
  | m+1 => amp m * (1 - r*(1+4*v m))/(2*r)

theorem factor_pos (m : ℕ) : 0 < 1 - r*(1+4*v m) := by
  have := v_le m; have := crit; have := r_pos; nlinarith

theorem amp_pos (m : ℕ) : 0 < amp m := by
  induction m with
  | zero => simp [amp]
  | succ m ih => have := r_pos; have := factor_pos m; simp only [amp]; positivity

theorem amp_balance (m : ℕ) : 1 = 2*r*amp (m+1)/amp m + r*(1+4*v m) := by
  have := (amp_pos m).ne'; have := r_pos.ne'
  simp only [amp]; field_simp; ring

/-- The numerical input of Appendices A and B, built from the actual series. -/
noncomputable def model : InputSound.Model :=
  ConcreteScalar.model r top v amp r_pos (by linarith [r_bounds.2]) top_nonneg v_nonneg v_le
    amp_pos (by have h := value; rwa [atomLimit] at h) crit tail
    (fun m => by rw [← realAtom_eq]; exact v_fixed m) amp_balance

theorem model_r : model.r = r := rfl
theorem model_a : model.a = v := rfl
theorem model_d (m : ℕ) : model.d m = amp m := by
  show amp m / amp 0 = amp m; simp [amp]

/-- The side masses of the local balance are the actual formula series. -/
theorem sides (m : ℕ) : HasSum (LocalBalance.side m model.r) (model.a m) := by
  rw [model_r, model_a]
  have e : LocalBalance.side m r = fun f => (wt m f).toReal := by
    funext f
    by_cases h : f.Scoped m <;> simp [LocalBalance.side, wt, h, R, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal r_pos.le]
  rw [e]
  have := ENNReal.hasSum_toReal (V_ne_top m)
  rwa [← ENNReal.tsum_toReal_eq (fun f => ne_top_of_le_ne_top (V_ne_top m)
    (ENNReal.le_tsum (f := wt m) f))] at this

end Density.SeriesModel
