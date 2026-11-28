import Density.Sentences
import Mathlib.Tactic.FinCases

/-!
# Local balance of actual elementary contexts, in the numerical basis

The scalar ratio of quantifier weights and the series of side-argument masses
are the numerical inputs. The derivative term counts one unary negation and
four choices of binary constructor and hole position. Removing the one
absorbing frame leaves exactly 1−δ for the nonterminal frames. Invalid side
arguments carry weight zero throughout.
-/

namespace Density.LocalBalance
open scoped BigOperators

abbrev Code := Fin 3 ⊕ (Fin 4 × Formula)

private def decode : Code → Frame
  | .inl i => match i.val with | 0 => .neg | 1 => .all | _ => .ex
  | .inr (i,f) => match i.val with
    | 0 => .conjL f | 1 => .conjR f | 2 => .disjL f | _ => .disjR f

private def encode : Frame → Code
  | .neg => .inl 0 | .all => .inl 1 | .ex => .inl 2
  | .conjL f => .inr (0,f) | .conjR f => .inr (1,f)
  | .disjL f => .inr (2,f) | .disjR f => .inr (3,f)

def codeEquiv : Code ≃ Frame where
  toFun := decode
  invFun := encode
  left_inv x := by
    rcases x with i|⟨i,f⟩ <;> fin_cases i <;> rfl
  right_inv x := by cases x <;> rfl

noncomputable def side (m : ℕ) (ρ : ℝ) (f : Formula) : ℝ := by
  classical exact if f.Scoped m then ρ^f.size else 0

/-- Each quantifier has weight u = ρ c_(m+1)/c_m. -/
noncomputable def edge (m : ℕ) (ρ u : ℝ) : Frame → ℝ
  | .neg => ρ | .all | .ex => u
  | .conjL f | .conjR f | .disjL f | .disjR f => ρ * side m ρ f

theorem all_frames (m : ℕ) {ρ u a : ℝ} (hρ : 0 ≤ ρ)
    (sides : HasSum (side m ρ) a) (balance : 2*u+ρ*(1+4*a) = 1) :
    HasSum (edge m ρ u) 1 := by
  let W := edge m ρ u ∘ codeEquiv
  have unary : HasSum (W ∘ Sum.inl) (ρ + 2*u) := by
    convert hasSum_fintype (W ∘ Sum.inl) using 1
    simp [Fin.sum_univ_succ, W, codeEquiv, decode, edge]
    ring
  have cls (i : Fin 4) : HasSum (fun f => W (.inr (i,f))) (ρ*a) := by
    fin_cases i <;> exact sides.mul_left ρ
  have sums (i : Fin 4) : ∑' f, W (.inr (i,f)) = ρ*a := (cls i).tsum_eq
  have nonneg (p : Fin 4 × Formula) : 0 ≤ W (.inr p) := by
    obtain ⟨i,f⟩ := p
    have hf : 0 ≤ side m ρ f := by unfold side; split <;> simp [pow_nonneg hρ]
    fin_cases i <;> exact mul_nonneg hρ hf
  have binSummable : Summable (W ∘ Sum.inr) := by
    apply (summable_prod_of_nonneg (f := W ∘ Sum.inr) nonneg).2
    exact ⟨fun i => (cls i).summable, (hasSum_fintype _).summable⟩
  have binary : HasSum (W ∘ Sum.inr) (4*(ρ*a)) := by
    apply binSummable.hasSum_iff.mpr
    rw [binSummable.tsum_prod]
    simp only [Function.comp_apply, sums]
    simp
  have h : HasSum W ((ρ+2*u)+4*(ρ*a)) := unary.sum binary
  apply codeEquiv.hasSum_iff.mp
  convert h using 1
  nlinarith [balance]

theorem nonterminal_frames (m : ℕ) {ρ u a : ℝ} (hρ : 0 ≤ ρ)
    (sides : HasSum (side m ρ) a) (balance : 2*u+ρ*(1+4*a) = 1) :
    HasSum (fun x : {x : Frame // x ≠ falseFrame} => edge m ρ u x) (1-ρ^falseFrame.cost) := by
  classical
  have stop : edge m ρ u falseFrame = ρ^falseFrame.cost := by
    simp [edge, falseFrame, Frame.cost, falseSentence, side, Formula.Scoped, Formula.size]
    ring
  have h := (all_frames m hρ sides balance).sub (hasSum_ite_eq falseFrame (ρ^falseFrame.cost))
  apply (hasSum_subtype_iff_indicator (s := {x : Frame | x ≠ falseFrame}) (f := edge m ρ u)).mpr
  convert h using 1
  funext x
  by_cases h : x = falseFrame
  · subst x; simp [stop]
  · simp [h]

end Density.LocalBalance
