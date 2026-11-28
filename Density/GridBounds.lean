import Density.Computation
import Density.Ratio

/-! Soundness of the interval grid, the monotone fixed-point iteration, and
the two-dimensional finite amplitude computation. The hypotheses on inputs
to `amplitudes_sound` specify exactly the remaining boundary with the analytic
coefficient data of Appendix B. -/
namespace Density.GridBounds
open Density.Computation

noncomputable def val (n : Nat) : ℝ := n/(scale:ℝ)
private theorem spos : 0 < scale := by decide
private theorem sRpos : (0:ℝ) < scale := by exact_mod_cast spos
theorem val_nonneg (x : Nat) : 0 ≤ val x := div_nonneg (Nat.cast_nonneg x) sRpos.le
@[simp] theorem val_zero : val 0 = 0 := by simp [val]
@[simp] theorem val_add (x y : Nat) : val (x+y) = val x + val y := by simp [val,add_div]
theorem val_two_mul (x : Nat) : val (2*x) = 2*val x := by simp [val]; ring

theorem down_le (x y : Nat) : val (down x y) ≤ val x * val y := by
  have h : (down x y : ℝ)*(scale:ℝ) ≤ (x:ℝ)*y := by
    exact_mod_cast (Nat.div_mul_le_self (x*y) scale)
  unfold val
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ sRpos (mul_pos sRpos sRpos)).2
  nlinarith only [mul_le_mul_of_nonneg_right h sRpos.le]

theorem le_up (x y : Nat) : val x * val y ≤ val (up x y) := by
  have hN : x*y ≤ up x y * scale := by
    by_cases hxy : x*y=0
    · simp [hxy]
    · have hpos := spos
      have h := Nat.lt_div_mul_self (x := x*y+scale-1) (k := scale) hpos (by omega)
      change x*y ≤ (x*y+scale-1)/scale*scale
      omega
  have h : (x:ℝ)*y ≤ (up x y : ℝ)*(scale:ℝ) := by exact_mod_cast hN
  unfold val
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos sRpos sRpos) sRpos).2
  nlinarith only [mul_le_mul_of_nonneg_right h sRpos.le]

/-- Grid and real maps need only trap the target fixed point at each iterate.
No convergence-rate hypothesis on the 64 Picard iterates is required. -/
theorem picard_lower {g : Nat → Nat} {u : ℝ}
    (step : ∀ x, val x ≤ u → val (g x) ≤ u) (k x : Nat) (hx : val x ≤ u) :
    val (picard g k x) ≤ u := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (g x) (step x hx)

theorem picard_upper {g : Nat → Nat} {u : ℝ}
    (step : ∀ x, u ≤ val x → u ≤ val (g x)) (k x : Nat) (hx : u ≤ val x) :
    u ≤ val (picard g k x) := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (g x) (step x hx)

/-- The exact algebraic radius lies between the grid endpoints. -/
theorem radius_bracket :
    val rLo ≤ 1/(2+Real.sqrt (1+2*Real.sqrt 2)) ∧
    1/(2+Real.sqrt (1+2*Real.sqrt 2)) ≤ val rHi := by
  have l : (141421356237309504880 : ℝ)/10^20 ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have u : Real.sqrt 2 ≤ (141421356237309504881 : ℝ)/10^20 :=
    Real.sqrt_le_iff.mpr (by norm_num)
  have l' : (195663668695703191284 : ℝ)/10^20 ≤ Real.sqrt (1+2*Real.sqrt 2) := by
    apply (Real.le_sqrt (by norm_num) (by linarith)).2
    nlinarith only [l]
  have u' : Real.sqrt (1+2*Real.sqrt 2) ≤ (195663668695703191285 : ℝ)/10^20 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · nlinarith only [u]
  constructor
  · calc
      _ ≤ 1/(2+(195663668695703191285:ℝ)/10^20) := by norm_num [val,rLo,scale]
      _ ≤ _ := one_div_le_one_div_of_le (by linarith) (by linarith)
  · calc
      _ ≤ 1/(2+(195663668695703191284:ℝ)/10^20) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ ≤ _ := by norm_num [val,rHi,scale]

structure Coeff where
  t : ℝ
  f : ℝ
  a : ℝ
  d : ℝ

structure State where
  t : ℝ
  f : ℝ
  p : ℝ
  q : ℝ

def coeffLE (k : Params) (l : Coeff) : Prop :=
  val k.t ≤ l.t ∧ val k.f ≤ l.f ∧ val k.a ≤ l.a ∧ val k.d ≤ l.d

def stateLE (x : Entry) (y : State) : Prop :=
  val x.t ≤ y.t ∧ val x.f ≤ y.f ∧ val x.p ≤ y.p ∧ val x.q ≤ y.q

def zState : State := ⟨0,0,0,0⟩
theorem zero_le : stateLE zero zState := by simp [stateLE, zero, zState]

noncomputable def exactStep (r : ℝ) (k : Coeff) (h n : State) : State :=
  ⟨k.t+2*r*n.t+r*h.f+k.a*h.t, k.f+2*r*n.f+r*h.t+k.a*h.f,
   2*r*n.p+r*h.q+k.a*h.p+k.d*h.t, 2*r*n.q+r*h.p+k.a*h.q+k.d*h.f⟩

def gridStep (k : Params) (h n : Entry) : Entry :=
  ⟨k.t+down (2*rLo) n.t+down rLo h.f+down k.a h.t,
   k.f+down (2*rLo) n.f+down rLo h.t+down k.a h.f,
   down (2*rLo) n.p+down rLo h.q+down k.a h.p+down k.d h.t,
   down (2*rLo) n.q+down rLo h.p+down k.a h.q+down k.d h.f⟩

private theorem term {x y : Nat} {a b : ℝ} (hx : val x ≤ a) (hy : val y ≤ b) :
    val (down x y) ≤ a*b :=
  (down_le x y).trans (mul_le_mul hx hy (val_nonneg _) ((val_nonneg _).trans hx))

private theorem term_up {x y : Nat} {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a ≤ val x) (hy : b ≤ val y) : a*b ≤ val (up x y) :=
  (mul_le_mul hx hy hb (val_nonneg x)).trans (le_up x y)

theorem scale_one : val scale = 1 := by norm_num [val,scale]

/-- Truncated subtraction preserves a lower difference bound if the true
quantity is nonnegative. -/
theorem sub_lower {x y : Nat} {b : ℝ} (b0 : 0 ≤ b) (h : val x - val y ≤ b) :
    val (x-y) ≤ b := by
  by_cases hxy : y ≤ x
  · simpa [val,Nat.cast_sub hxy,sub_div] using h
  · simpa [Nat.sub_eq_zero_of_le (by omega : x ≤ y)] using b0

theorem a_bracket {r : ℝ} (hr : val rLo ≤ r ∧ r ≤ val rHi) :
    val aLo ≤ (1-3*r)/(4*r) ∧ (1-3*r)/(4*r) ≤ val aHi := by
  have rl : 0 < val rLo := by norm_num [val,rLo,scale]
  have ru : 0 < val rHi := by norm_num [val,rHi,scale]
  have r0 := rl.trans_le hr.1
  constructor
  · calc
      _ ≤ (1-3*val rHi)/(4*val rHi) := by norm_num [val,aLo,rHi,scale]
      _ ≤ _ := (div_le_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith only [hr.2])
  · calc
      _ ≤ (1-3*val rLo)/(4*val rLo) :=
        (div_le_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith only [hr.1])
      _ ≤ _ := by norm_num [val,aHi,rLo,scale,ceilDiv]

theorem power_upper {r : ℝ} (hr : 0 ≤ r) (h : r ≤ val rHi) (n : ℕ) :
    r^n ≤ val (powerUpper n) := by
  induction n with
  | zero => simp [powerUpper,scale_one]
  | succ n ih =>
    rw [pow_succ',powerUpper]
    exact term_up hr (pow_nonneg hr _) h ih

/-- Terminal enclosure used at M: the comparison with the formula series
supplies a_M ≤ a and a - a_M ≤ rho^M, since V(rho) < 1. -/
theorem terminal_bracket {r aM : ℝ} (rbr : val rLo ≤ r ∧ r ≤ val rHi)
    (m : ℕ) (a0 : 0 ≤ aM) (ub : aM ≤ (1-3*r)/(4*r))
    (tail : (1-3*r)/(4*r)-aM ≤ r^m) :
    val (aLo - powerUpper m) ≤ aM ∧ aM ≤ val aHi := by
  have ⟨al,au⟩ := a_bracket rbr
  have pw := power_upper ((val_nonneg _).trans rbr.1) rbr.2 m
  exact ⟨sub_lower a0 (by linarith only [al,tail,pw]),ub.trans au⟩

/-- The grid balance step is bounded below because the exact factor decreases
in both the radius and the preceding series value. -/
theorem balance_lower {r a d : ℝ} {au dg : Nat}
    (rbr : val rLo ≤ r ∧ r ≤ val rHi) (aub : a ≤ val au) (dl : val dg ≤ d)
    (nonneg : 0 ≤ (1-r)/(2*r)-2*a) :
    val (down (scale*(scale-rHi)/(2*rHi)-2*au) dg) ≤ ((1-r)/(2*r)-2*a)*d := by
  let base := scale*(scale-rHi)/(2*rHi)
  have rlo : 0 < val rLo := by norm_num [val,scale,rLo]
  have r0 := rlo.trans_le rbr.1
  have rhi : 0 < val rHi := by norm_num [val,rHi,scale]
  have bb : val base ≤ (1-r)/(2*r) := by
    calc
      _ ≤ (1-val rHi)/(2*val rHi) := by norm_num [val,base,rHi,scale]
      _ ≤ _ := (div_le_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith only [rbr.2])
  apply term _ dl
  apply sub_lower nonneg
  rw [val_two_mul]
  linarith only [aub,bb]

/-- Every finite-depth step of the actual lower and upper Picard algorithms
traps the scalar solution. The premises are the defining fixed-point equation,
the input bracket from the next depth, and the atomic and radius brackets. -/
theorem scalar_bracket {r u y A : ℝ} {s : Seeds} {yl yu : Nat}
    (rbr : val rLo ≤ r ∧ r ≤ val rHi) (u0 : 0 ≤ u)
    (umax : u ≤ val aHi) (ybr : val yl ≤ y ∧ y ≤ val yu)
    (abr : val s.al ≤ A ∧ A ≤ val s.au)
    (fixed : u = A + 2*r*y + r*u + 2*r*(u*u)) (k : ℕ) :
    val (picard (fun x => s.al + down (2*rLo) yl + down rLo x +
      down (2*rLo) (down x x)) k 0) ≤ u ∧
    u ≤ val (picard (fun x => s.au + up (2*rHi) yu + up rHi x +
      up (2*rHi) (up x x)) k aHi) := by
  have r0 := (val_nonneg _).trans rbr.1
  have y0 := (val_nonneg _).trans ybr.1
  have l2 : val (2*rLo) ≤ 2*r := by rw [val_two_mul]; linarith [rbr.1]
  have u2 : 2*r ≤ val (2*rHi) := by rw [val_two_mul]; linarith [rbr.2]
  constructor
  · apply picard_lower _ _ _ (by simpa using u0)
    intro x hx
    simp only [val_add]
    calc
      _ ≤ A + 2*r*y + r*u + 2*r*(u*u) :=
        add_le_add (add_le_add (add_le_add abr.1 (term l2 ybr.1)) (term rbr.1 hx))
          (term l2 (term hx hx))
      _ = _ := fixed.symm
  · apply picard_upper _ _ _ umax
    intro x hx
    simp only [val_add]
    calc
      _ = _ := fixed
      _ ≤ _ := add_le_add (add_le_add (add_le_add abr.2
        (term_up (by linarith) y0 u2 ybr.2)) (term_up r0 u0 rbr.2 hx))
        (term_up (by linarith) (mul_nonneg u0 u0) u2 (term_up u0 u0 hx hx))

theorem step_sound {r : ℝ} (hr : val rLo ≤ r) {k l h i n j}
    (hk : coeffLE k l) (hh : stateLE h i) (hn : stateLE n j) :
    stateLE (gridStep k h n) (exactStep r l i j) := by
  obtain ⟨kt,kf,ka,kd⟩ := hk
  obtain ⟨ht,hf,hp,hq⟩ := hh
  obtain ⟨nt,nf,np,nq⟩ := hn
  have h2 : val (2*rLo) ≤ 2*r := by rw [val_two_mul]; linarith
  simp only [stateLE, gridStep, exactStep, val_add]
  exact ⟨add_le_add (add_le_add (add_le_add kt (term h2 nt)) (term hr hf)) (term ka ht),
    add_le_add (add_le_add (add_le_add kf (term h2 nf)) (term hr ht)) (term ka hf),
    add_le_add (add_le_add (add_le_add (term h2 np) (term hr hq)) (term ka hp)) (term kd ht),
    add_le_add (add_le_add (add_le_add (term h2 nq) (term hr hp)) (term ka hq)) (term kd hf)⟩

noncomputable def exactRow (r : ℝ) : List Coeff → List State → State → List State
  | k::ks,h::hs,n =>
    let w := exactStep r k h n
    w :: exactRow r ks hs w
  | _,_,_ => []

theorem row_sound {r : ℝ} (hr : val rLo ≤ r) {ks ls}
    (hk : List.Forall₂ coeffLE ks ls) {hs is} (hh : List.Forall₂ stateLE hs is)
    {n j} (hn : stateLE n j) :
    List.Forall₂ stateLE (nextRow ks hs n) (exactRow r ls is j) := by
  induction hk generalizing hs is n j with
  | nil => exact .nil
  | cons hkl _ ih =>
    cases hh with
    | nil => exact .nil
    | cons hhi htail =>
      have hstep := step_sound hr hkl hhi hn
      exact .cons hstep (ih htail hstep)

noncomputable def exactRows (r : ℝ) (ks : List Coeff) : Nat → List State → List State
  | 0, hs => hs
  | h+1, hs => exactRows r ks h (exactRow r ks hs zState)

theorem rows_sound {r : ℝ} (hr : val rLo ≤ r) {ks ls}
    (hk : List.Forall₂ coeffLE ks ls) (h : Nat) {hs is} (hh : List.Forall₂ stateLE hs is) :
    List.Forall₂ stateLE (rows ks h hs) (exactRows r ls h is) := by
  induction h generalizing hs is with
  | zero => exact hh
  | succ h ih => exact ih (row_sound hr hk hh zero_le)

def inputs (n m : Nat) : List Params :=
  parameters ((formulaBounds (seeds m 0 0 0 0 []) (aLo-powerUpper m) aHi []).take n) scale []

noncomputable def exactAmplitudes (r : ℝ) (ks : List Coeff) (n h : Nat) : ℝ × ℝ :=
  let root := (exactRows r ks (h+1) (List.replicate n zState)).getLast?.getD zState
  (root.p,root.q)

private theorem last_sound {xs ys} (h : List.Forall₂ stateLE xs ys) :
    stateLE (xs.getLast?.getD zero) (ys.getLast?.getD zState) := by
  induction h with
  | nil => exact zero_le
  | @cons x y xs ys he ht ih =>
    cases ht with
    | nil => exact he
    | cons _ _ => exact ih

/-- Supply the analytic input coefficients in decreasing depth order:
true and false seeds, 2*rho*a_m, and 2*rho*d_m, bounded below by the
computed grid. The whole finite double recurrence is then sound. -/
theorem amplitudes_sound {r : ℝ} (hr : val rLo ≤ r) (n h m : Nat) {ks}
    (hk : List.Forall₂ coeffLE (inputs n m) ks) :
    val (amplitudes n h m).1 ≤ (exactAmplitudes r ks n h).1 ∧
    val (amplitudes n h m).2 ≤ (exactAmplitudes r ks n h).2 := by
  have hz : List.Forall₂ stateLE (List.replicate n zero) (List.replicate n zState) := by
    clear hk
    induction n with
    | zero => exact .nil
    | succ n ih => simpa only [List.replicate_succ] using List.Forall₂.cons zero_le ih
  have h' := last_sound (rows_sound hr hk (h+1) hz)
  exact h'.2.2

/-- From the four coefficient bounds at each depth to the strengthened
relative-density estimate. All packing and analytic inputs are explicit. -/
theorem lower_bound_of_coefficients {r a b t u : ℝ} {ks : List Coeff}
    (hr : val rLo ≤ r) (hsmall : 2*r < 1)
    (coeff : List.Forall₂ coeffLE (inputs 120 140) ks)
    (class_values : exactAmplitudes r ks 120 120 = (a,b))
    (ht : a ≤ t) (hu : 0 < u) (hab : a+b < 1)
    (pack : u+b+(r/(1-2*r))*(u-a) ≤ 1) :
    (76097779:ℝ)/100000000 < t/u := by
  obtain ⟨hp,hq⟩ := amplitudes_sound hr 120 120 140 coeff
  rw [amplitudes_120,class_values] at hp hq
  change val 397325528245311065 ≤ a at hp
  change val 414092355557236674 ≤ b at hq
  have hθ : val thetaLo ≤ r/(1-2*r) := by
    calc
      _ ≤ val rLo / (1-2*val rLo) := by norm_num [val,thetaLo,scale,rLo]
      _ ≤ _ := (div_le_div_iff₀ (by norm_num [val,rLo,scale]) (by linarith)).2
                  (by nlinarith only [hr])
  have hmono := Density.Ratio.estimate_mono (val_nonneg _) (val_nonneg _) hp hq hθ hab
  have ha := (val_nonneg _).trans hp
  have hbound := Density.Ratio.estimate_le_ratio ha (by linarith) ((val_nonneg _).trans hθ) ht hu pack
  apply lt_of_lt_of_le _ (hmono.trans hbound)
  norm_num [Density.Ratio.estimate,val,scale,thetaLo,rLo]

end Density.GridBounds
