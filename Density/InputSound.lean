import Density.GridBounds

/-! Numerical input soundness, from the scalar counting and balance relations. -/
namespace Density.InputSound
open Density.Computation Density.GridBounds

noncomputable def geom (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => r*(1+geom r n)
noncomputable def atomic (r : ℝ) (n : ℕ) := r*(geom r n*geom r n)
noncomputable def diagonal (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => r^3 + r^2*diagonal r n
noncomputable def literal (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => r^5/(1-r^2)+r*literal r n
noncomputable def ts (r : ℝ) (n : ℕ) := (1+2*r)*literal r n
noncomputable def fs (r : ℝ) (n : ℕ) := diagonal r n + (2+r)*literal r n

/-- The analytic input from Appendices A and B: the series values solve
the scalar equations, are in the truncation interval, and their amplitudes
satisfy the balance equation. No computed decimal data are assumed. -/
structure Model where
  r : ℝ
  radius : r = 1/(2+Real.sqrt (1+2*Real.sqrt 2))
  a : ℕ → ℝ
  d : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ a i
  upper : ∀ i, a i ≤ (1-3*r)/(4*r)
  tail : ∀ i, (1-3*r)/(4*r)-a i ≤ r^i
  fixed : ∀ i, a i = atomic r i + 2*r*a (i+1) + r*a i + 2*r*(a i*a i)
  d0 : d 0 = 1
  balance : ∀ i, d (i+1) = ((1-r)/(2*r)-2*a i)*d i

noncomputable def coefficient (W : Model) (i : ℕ) : Coeff :=
  ⟨ts W.r i, fs W.r i, 2*W.r*W.a i, 2*W.r*W.d i⟩

private lemma mulL {x y : Nat} {a b : ℝ} (hx : val x ≤ a) (hy : val y ≤ b) :
    val (down x y) ≤ a*b :=
  (down_le x y).trans (mul_le_mul hx hy (val_nonneg _) ((val_nonneg _).trans hx))

private lemma mulU {x y : Nat} {a b : ℝ} (hb : 0 ≤ b)
    (hx : a ≤ val x) (hy : b ≤ val y) : a*b ≤ val (up x y) :=
  (mul_le_mul hx hy hb (val_nonneg x)).trans (le_up x y)

theorem bracket (W : Model) : val rLo ≤ W.r ∧ W.r ≤ val rHi := by
  rw [W.radius]; exact radius_bracket

theorem rpos (W : Model) : 0 < W.r :=
  lt_of_lt_of_le (by norm_num [val,rLo,scale]) (bracket W).1

theorem rsmall (W : Model) : W.r < 1/2 :=
  lt_of_le_of_lt (bracket W).2 (by norm_num [val,rHi,scale])

private lemma seed_constants (W : Model) :
    val seed0 ≤ W.r^3 ∧ val seed1 ≤ W.r^5/(1-W.r^2) := by
  have r0 := (rpos W).le
  have r1 := rsmall W
  have rl := (bracket W).1
  have gl := val_nonneg rLo
  have g1 : val rLo < 1 := by norm_num [val,rLo,scale]
  have rw1 : W.r < 1 := by linarith
  have d1 : 0 < 1-W.r^2 := by nlinarith only [sq_lt_sq' (by linarith : -(1:ℝ)<W.r) rw1]
  have q1 : 0 < 1-(val rLo)^2 := by
    norm_num [val,rLo,scale]
  have r5 := pow_le_pow_left₀ gl rl 5
  have h2 := pow_le_pow_left₀ gl rl 2
  constructor
  · exact (by norm_num [val,seed0,down,rLo,scale] : val seed0 ≤ (val rLo)^3).trans
      (pow_le_pow_left₀ gl rl 3)
  · calc
      _ ≤ (val rLo)^5/(1-(val rLo)^2) := by norm_num [val,seed1,seed0,down,rLo,scale]
      _ ≤ _ := div_le_div₀ (pow_nonneg r0 5) r5 d1 (by linarith only [h2])

def SeedAt (W : Model) (s : Seeds) (i : ℕ) : Prop :=
  val s.al ≤ atomic W.r i ∧ atomic W.r i ≤ val s.au ∧
  val s.t ≤ ts W.r i ∧ val s.f ≤ fs W.r i

private lemma seed_list (W : Model) (n i sl su dl el : Nat) (acc : List Seeds)
    (hs : val sl ≤ geom W.r i ∧ geom W.r i ≤ val su)
    (hd : val dl ≤ diagonal W.r i) (he : val el ≤ literal W.r i)
    (prev : List.Forall₂ (SeedAt W) acc (List.range i).reverse) :
    List.Forall₂ (SeedAt W) (seeds n sl su dl el acc) (List.range (i+n)).reverse := by
  induction n generalizing i sl su dl el acc with
  | zero => simpa [seeds] using prev
  | succ n ih =>
    obtain ⟨rl,ru⟩ := bracket W
    have gv := (val_nonneg _).trans hs.1
    have sl' : val (down rLo (scale+sl)) ≤ geom W.r (i+1) := by
      apply mulL rl
      rw [val_add,scale_one]; linarith [hs.1]
    have su' : geom W.r (i+1) ≤ val (up rHi (scale+su)) := by
      apply mulU (by linarith) ru
      rw [val_add,scale_one]; linarith [hs.2]
    have di : val (seed0+down (down rLo rLo) dl) ≤ diagonal W.r (i+1) := by
      rw [val_add,diagonal,pow_two]
      exact add_le_add (seed_constants W).1 (mulL (mulL rl rl) hd)
    have ei : val (seed1+down rLo el) ≤ literal W.r (i+1) := by
      rw [val_add,literal]
      exact add_le_add (seed_constants W).2 (mulL rl he)
    let new : Seeds := ⟨down rLo (down sl sl),up rHi (up su su),
      down (scale+2*rLo) el, dl+down (2*scale+rLo) el⟩
    have made : SeedAt W new i := by
      unfold SeedAt
      refine ⟨mulL rl (mulL hs.1 hs.1),mulU (mul_nonneg gv gv) ru (mulU gv hs.2 hs.2),?_,?_⟩
      · apply mulL _ he
        rw [val_add,scale_one,val_two_mul]; linarith
      · change val (dl+down (2*scale+rLo) el) ≤ diagonal W.r i + (2+W.r)*literal W.r i
        rw [val_add]
        apply add_le_add hd (mulL _ he)
        rw [val_add,val_two_mul,scale_one]; linarith
    have result := ih (i+1) _ _ _ _ (new::acc) ⟨sl',su'⟩ di ei
      (by simpa [List.range_succ] using List.Forall₂.cons made prev)
    simpa [seeds,new,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using result

def FormAt (W : Model) (f : FormulaBounds) (i : ℕ) : Prop :=
  SeedAt W f.row i ∧ val f.al ≤ W.a i ∧ W.a i ≤ val f.au

set_option maxRecDepth 12000 in
private lemma form_list (W : Model) (n : ℕ) {ss : List Seeds}
    (hs : List.Forall₂ (SeedAt W) ss (List.range n).reverse)
    {yl yu : ℕ} (hy : val yl ≤ W.a n ∧ W.a n ≤ val yu)
    {acc js} (prev : List.Forall₂ (FormAt W) acc js) :
    List.Forall₂ (FormAt W) (formulaBounds ss yl yu acc) (List.range n ++ js) := by
  induction n generalizing ss yl yu acc js with
  | zero =>
    cases hs
    simpa [formulaBounds] using prev
  | succ n ih =>
    rw [List.range_succ,List.reverse_append] at hs
    obtain ⟨s,ss,head,ht,rfl⟩ := List.forall₂_cons_right_iff.mp hs
    have al := head.1
    have au := head.2.1
    have hb := scalar_bracket (bracket W) (W.nonneg n)
      ((W.upper n).trans (a_bracket (bracket W)).2) hy ⟨al,au⟩ (W.fixed n) 64
    have result := ih ht hb (List.Forall₂.cons (show FormAt W ⟨s,_,_⟩ n from ⟨head,hb⟩) prev)
    simpa [formulaBounds,List.range_succ,List.append_assoc] using result

private lemma takeF {α β} {R : α → β → Prop} {xs ys} (h : List.Forall₂ R xs ys)
    (n : ℕ) : List.Forall₂ R (xs.take n) (ys.take n) := by
  induction h generalizing n with
  | nil => simp
  | cons h _ ih =>
    cases n with
    | zero => exact .nil
    | succ n => exact .cons h (ih n)

private lemma params_list (W : Model) (n i : ℕ) {xs}
    (hx : List.Forall₂ (FormAt W) xs (List.range' i n))
    {dg : ℕ} (hd : val dg ≤ W.d i) {acc js}
    (prev : List.Forall₂ coeffLE acc js) :
    List.Forall₂ coeffLE (parameters xs dg acc)
      (((List.range' i n).map (coefficient W)).reverse ++ js) := by
  induction n generalizing i xs dg acc js with
  | zero =>
    cases hx
    simpa [parameters] using prev
  | succ n ih =>
    rw [List.range'_succ] at hx
    obtain ⟨x,xs,head,ht,rfl⟩ := List.forall₂_cons_right_iff.mp hx
    obtain ⟨hs,al,au⟩ := head
    have h2 : val (2*rLo) ≤ 2*W.r := by rw [val_two_mul]; linarith [(bracket W).1]
    have hfactor : 0 ≤ (1-W.r)/(2*W.r)-2*W.a i := by
      have h := W.upper i
      have r0 := rpos W
      have id : (1-W.r)/(2*W.r)-2*((1-3*W.r)/(4*W.r)) = 1 := by field_simp; ring
      linarith only [h,id]
    have dnext := balance_lower (bracket W) au hd hfactor
    rw [← W.balance i] at dnext
    have row : coeffLE ⟨x.row.t,x.row.f,down (2*rLo) x.al,down (2*rLo) dg⟩
        (coefficient W i) := ⟨hs.2.2.1,hs.2.2.2,mulL h2 al,mulL h2 hd⟩
    have result := ih (i+1) ht dnext (List.Forall₂.cons row prev)
    simpa [parameters,List.range'_succ,List.append_assoc] using result

/-- All input coefficient bounds for the executable recurrence, with no
rational parameters assumed to bound any intermediate depth. -/
theorem input_sound (W : Model) (n m : ℕ) (hn : n ≤ m) :
    List.Forall₂ coeffLE (inputs n m) (((List.range n).map (coefficient W)).reverse) := by
  have hS := seed_list W m 0 0 0 0 0 []
    (by simp [geom]) (by simp [diagonal]) (by simp [literal]) List.Forall₂.nil
  simp only [Nat.zero_add] at hS
  have hy := terminal_bracket (bracket W) m (W.nonneg m) (W.upper m) (W.tail m)
  have hF := form_list W m hS hy (show List.Forall₂ (FormAt W) [] [] from .nil)
  simp only [List.append_nil] at hF
  have hT := takeF hF n
  rw [List.take_range,Nat.min_eq_left hn] at hT
  rw [List.range_eq_range'] at hT
  have hp := params_list W n 0 hT (dg:=scale) (by simp [W.d0,scale_one])
    (show List.Forall₂ coeffLE [] [] from .nil)
  simpa [inputs,List.range_eq_range'] using hp

/-- The strengthened numerical inequality from the analytic series equations
and the finite classifier/packing identifications. No numerical lower
endpoints, intermediate inequalities, or results of the Python script are
hypotheses. -/
theorem lower_bound (W : Model) {a b t u : ℝ}
    (labels : exactAmplitudes W.r (((List.range 120).map (coefficient W)).reverse)
      120 120 = (a,b))
    (ht : a ≤ t) (hu : 0 < u) (hab : a+b < 1)
    (pack : u+b+W.r/(1-2*W.r)*(u-a) ≤ 1) :
    (76097779:ℝ)/100000000 < t/u := by
  apply lower_bound_of_coefficients (bracket W).1 _ (input_sound W 120 140 (by decide))
    labels ht hu hab pack
  linarith only [rsmall W]

end Density.InputSound
