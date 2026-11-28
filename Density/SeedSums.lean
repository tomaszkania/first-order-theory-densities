import Density.InputSound
import Density.FiniteCounts
import Density.LiteralFibre
import Mathlib.Analysis.SpecificLimits.Basic

/-! The diagonal and literal seeds of the classifier, as sums of the
actual slice coefficients at any real weight strictly between zero and one. -/
namespace Density.SeedSums
open Finset Density.InputSound Density.FiniteCounts Density.LiteralFibre
open scoped BigOperators

private def pulse (i n : ℕ) : Prop := ∃ k, i+5+2*k=n

open Classical in
private theorem projection (m n : ℕ) : eCoeff m n =
    ((range m).filter (pulse · n)).card := by
  classical
  have hi : Set.InjOn Prod.fst (evenPairs m n : Set (ℕ×ℕ)) := by
    rintro ⟨a,b⟩ hx ⟨a',b'⟩ hy h
    simp only [evenPairs,mem_coe,mem_filter] at hx hy
    change a=a' at h
    simp only [Prod.mk.injEq]
    exact ⟨h,by omega⟩
  have im : (evenPairs m n).image Prod.fst = (range m).filter (pulse · n) := by
    ext i
    simp only [mem_image, evenPairs,mem_filter,mem_product,mem_range, pulse]
    constructor
    · rintro ⟨⟨j,k⟩,⟨⟨hj,_⟩,h⟩,rfl⟩
      exact ⟨hj,k,h⟩
    · rintro ⟨hi,k,hk⟩
      exact ⟨(i,k),⟨⟨hi,by omega⟩,hk⟩,rfl⟩
  rw [←im,card_image_of_injOn hi]
  rfl

theorem literal_le (m n : ℕ) : eCoeff m n ≤ m := by
  classical
  rw [projection]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range m)

theorem diagonal_le (m n : ℕ) : diag m n ≤ m :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range m)

private noncomputable def piece (r : ℝ) (i n : ℕ) : ℝ := by
  classical
  exact if pulse i n then r^n else 0

private theorem pulse_sum (r : ℝ) (hr : 0 < r) (h1 : r < 1) (i : ℕ) :
    HasSum (piece r i) (r^(i+5)/(1-r^2)) := by
  classical
  let g := fun k : ℕ => i+5+2*k
  have hi : Function.Injective g := by intro k l h; dsimp [g] at h; omega
  have hz : ∀ n ∉ Set.range g, piece r i n = 0 := by
    intro n hn
    have h : ¬pulse i n := hn
    simp [piece,h]
  apply (hi.hasSum_iff hz).1
  have heq : (piece r i) ∘ g = (fun k : ℕ => r^(i+5)*(r^2)^k) := by
    funext k
    have hk : pulse i (g k) := ⟨k,rfl⟩
    simp [piece,hk,g,pow_add,pow_mul]
  rw [heq,div_eq_mul_inv]
  apply HasSum.mul_left
  apply hasSum_geometric_of_lt_one (sq_nonneg r)
  nlinarith [mul_pos hr (sub_pos.mpr h1)]

private theorem literal_eq (r : ℝ) (m : ℕ) :
    literal r m = ∑ i ∈ range m, r^(i+5)/(1-r^2) := by
  induction m with
  | zero => simp [literal]
  | succ m ih =>
    rw [literal,ih,sum_range_succ',Finset.mul_sum]
    have mul (i : ℕ) : r*(r^(i+5)/(1-r^2)) = r^(i+1+5)/(1-r^2) := by
      rw [show i+1+5=i+5+1 by omega,pow_succ]; ring
    simp only [mul,Nat.zero_add]
    ring

private theorem diagonal_eq (r : ℝ) (m : ℕ) :
    diagonal r m = ∑ i ∈ range m, r^(2*i+3) := by
  induction m with
  | zero => simp [diagonal]
  | succ m ih =>
    rw [diagonal,ih,sum_range_succ',Finset.mul_sum]
    have mul (i : ℕ) : r^2*r^(2*i+3) = r^(2*(i+1)+3) := by
      rw [show 2*(i+1)+3=2+(2*i+3) by omega,pow_add r 2 (2*i+3)]
    simp only [mul,Nat.mul_zero,Nat.zero_add]
    ring

theorem literal_hasSum (r : ℝ) (hr : 0 < r) (h1 : r < 1) (m : ℕ) :
    HasSum (fun n : ℕ => (eCoeff m n : ℝ)*r^n) (literal r m) := by
  classical
  have hs := hasSum_sum (s:=range m) (fun i _ => pulse_sum r hr h1 i)
  rw [literal_eq]
  convert hs using 1
  funext n
  rw [projection,←Finset.sum_boole,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases h : pulse i n <;> simp [piece,h]

theorem diagonal_hasSum (r : ℝ) (m : ℕ) :
    HasSum (fun n : ℕ => (diag m n : ℝ)*r^n) (diagonal r m) := by
  have hs := hasSum_sum (s:=range m) (fun i _ => hasSum_ite_eq (2*i+3) (r^(2*i+3)))
  rw [diagonal_eq]
  convert hs using 1
  funext n
  change ((range m).filter (fun i => 2*i+3=n)).card * r^n = _
  rw [←Finset.sum_boole,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases h : 2*i+3=n
  · simp [h]
  · simp [h,Ne.symm h]

end Density.SeedSums
