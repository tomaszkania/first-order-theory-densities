import Density.InputSound

/-! The finite real calculation is indexed by depth and Boolean budget.
Level zero in the first argument is the exhausted Boolean budget; step
one corresponds to the paper's budget zero. -/
namespace Density.ArrayBridge
open Density.GridBounds Density.InputSound

private def descending {α : Type} (f : ℕ → α) (n : ℕ) : List α :=
  ((List.range n).map f).reverse

private theorem desc_succ {α : Type} (f : ℕ → α) (n : ℕ) :
    descending f (n+1) = f n :: descending f n := by
  simp [descending,List.range_succ]

private theorem single_row (r : ℝ) (c : ℕ → Coeff) (v w : ℕ → State) (n : ℕ)
    (hstep : ∀ i < n, w i = exactStep r (c i) (v i) (w (i+1))) :
    exactRow r (descending c n) (descending v n) (w n) = descending w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [desc_succ,desc_succ,desc_succ]
    simp only [exactRow,←hstep n (by omega)]
    rw [ih (fun i hi => hstep i (by omega))]

private theorem rows_from (r : ℝ) (c : ℕ → Coeff) (n top : ℕ) (S : ℕ → ℕ → State)
    (hstep : ∀ b < top, ∀ i < n,
      S (b+1) i = exactStep r (c i) (S b i) (S (b+1) (i+1)))
    (cut : ∀ b ≤ top, S b n = zState) (b k : ℕ) (ok : b+k ≤ top) :
    exactRows r (descending c n) k (descending (S b) n) = descending (S (b+k)) n := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    have row := single_row r c (S b) (S (b+1)) n (hstep b (by omega))
    rw [cut _ (by omega)] at row
    rw [exactRows,row,ih (b+1) (by omega)]
    rw [show b+1+k=b+(k+1) by omega]

private theorem desc_bottom (v : ℕ → State) (n : ℕ) (h : ∀ i < n, v i = zState) :
    descending v n = List.replicate n zState := by
  induction n with
  | zero => rfl
  | succ n ih => rw [desc_succ,List.replicate_succ,h n (by omega),ih (fun i hi => h i (by omega))]

private theorem last_desc {α : Type} (f : ℕ → α) (n : ℕ) :
    (descending f (n+1)).getLast? = some (f 0) := by
  simp [descending,List.range_succ_eq_map]

/-- This interface uses the four individual scalar equations of Appendix B,
with the true/false values and the two normalised amplitudes in that order. -/
structure Table (W : Model) (n h : ℕ) where
  S : ℕ → ℕ → State
  exhausted : ∀ i < n, S 0 i = zState
  depth : ∀ b ≤ h+1, S b n = zState
  t : ∀ b < h+1, ∀ i < n, (S (b+1) i).t =
    ts W.r i + 2*W.r*(S (b+1) (i+1)).t + W.r*(S b i).f + 2*W.r*W.a i*(S b i).t
  f : ∀ b < h+1, ∀ i < n, (S (b+1) i).f =
    fs W.r i + 2*W.r*(S (b+1) (i+1)).f + W.r*(S b i).t + 2*W.r*W.a i*(S b i).f
  p : ∀ b < h+1, ∀ i < n, (S (b+1) i).p =
    2*W.r*(S (b+1) (i+1)).p + W.r*(S b i).q + 2*W.r*W.a i*(S b i).p + 2*W.r*W.d i*(S b i).t
  q : ∀ b < h+1, ∀ i < n, (S (b+1) i).q =
    2*W.r*(S (b+1) (i+1)).q + W.r*(S b i).p + 2*W.r*W.a i*(S b i).q + 2*W.r*W.d i*(S b i).f

private theorem state_ext {x y : State} (t : x.t = y.t) (f : x.f = y.f)
    (p : x.p = y.p) (q : x.q = y.q) : x=y := by
  cases x; cases y; congr

theorem amplitudes_eq (W : Model) {n h : ℕ} (tab : Table W n h) (hn : 0<n) :
    exactAmplitudes W.r (((List.range n).map (coefficient W)).reverse) n h =
      ((tab.S (h+1) 0).p,(tab.S (h+1) 0).q) := by
  have hstep : ∀ b < h+1, ∀ i < n, tab.S (b+1) i =
      exactStep W.r (coefficient W i) (tab.S b i) (tab.S (b+1) (i+1)) :=
    fun b hb i hi => state_ext (tab.t b hb i hi) (tab.f b hb i hi) (tab.p b hb i hi) (tab.q b hb i hi)
  have sol := rows_from W.r (coefficient W) n (h+1) tab.S hstep tab.depth 0 (h+1) (by omega)
  rw [desc_bottom (tab.S 0) n tab.exhausted,zero_add] at sol
  unfold exactAmplitudes
  change _ = _
  rw [show ((List.range n).map (coefficient W)).reverse = descending (coefficient W) n from rfl,sol]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [last_desc]
  rfl

/-- The numerical bound using the scalar equations directly. -/
theorem lower_bound (W : Model) (tab : Table W 120 120) {t u : ℝ}
    (ht : (tab.S 121 0).p ≤ t) (hu : 0 < u)
    (hab : (tab.S 121 0).p + (tab.S 121 0).q < 1)
    (pack : u + (tab.S 121 0).q + W.r/(1-2*W.r)*(u-(tab.S 121 0).p) ≤ 1) :
    (76097779:ℝ)/100000000 < t/u :=
  InputSound.lower_bound W (amplitudes_eq W tab (by decide)) ht hu hab pack

end Density.ArrayBridge
