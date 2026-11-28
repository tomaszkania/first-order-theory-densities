import Density.Syntax

/-! Semantics of replacing primitive equality by coextensionality in the
membership language. The substitution axiom gives compatibility in the
remaining argument. The proof uses an actual quotient, including at quantifiers. -/
namespace Density.Extensional
open Density

def Coext (R : α → α → Prop) (x y : α) := ∀ z, R z x ↔ R z y
def Substitutes (R : α → α → Prop) := ∀ x y, Coext R x y → ∀ z, R x z ↔ R y z

def membershipSetoid (R : α → α → Prop) : Setoid α where
  r := Coext R
  iseqv := ⟨fun _ _ => Iff.rfl, fun h z => (h z).symm, fun h g z => (h z).trans (g z)⟩

abbrev Collapse (R : α → α → Prop) := Quotient (membershipSetoid R)
def project (R : α → α → Prop) (x : α) : Collapse R := Quotient.mk _ x

def quotientMem (R : α → α → Prop) (hs : Substitutes R) : Collapse R → Collapse R → Prop :=
  Quotient.lift₂ R (fun a b c _d hac hbd => propext ((hs a c hac b).trans (hbd c)))

inductive EFormula where
  | mem (i j : Nat) | eq (i j : Nat)
  | neg (t : EFormula) | conj (t s : EFormula) | disj (t s : EFormula)
  | all (t : EFormula) | ex (t : EFormula)

def EFormula.eval (R : α → α → Prop) (v : Nat → α) : EFormula → Prop
  | .mem i j => R (v i) (v j)
  | .eq i j => v i = v j
  | .neg f => ¬f.eval R v
  | .conj f g => f.eval R v ∧ g.eval R v
  | .disj f g => f.eval R v ∨ g.eval R v
  | .all f => ∀ x, f.eval R (push x v)
  | .ex f => ∃ x, f.eval R (push x v)

def bi (x y : Formula) : Formula := .conj (.disj (.neg x) y) (.disj (.neg y) x)
def eqFormula (i j : Nat) : Formula := .all (bi (.mem 0 (i+1)) (.mem 0 (j+1)))

theorem eqFormula_correct (R : α → α → Prop) (v : Nat → α) (i j : Nat) :
    (eqFormula i j).eval R v ↔ Coext R (v i) (v j) := by
  classical
  simp only [eqFormula,bi,Formula.eval,push,Coext]
  constructor
  · intro h z; obtain ⟨a,b⟩ := h z; exact ⟨fun x => a.resolve_left (not_not_intro x),
                                           fun y => b.resolve_left (not_not_intro y)⟩
  · intro h z; constructor
    · by_cases x : R z (v i)
      · exact Or.inr ((h z).mp x)
      · exact Or.inl x
    · by_cases y : R z (v j)
      · exact Or.inr ((h z).mpr y)
      · exact Or.inl y

def translate : EFormula → Formula
  | .mem i j => .mem i j | .eq i j => eqFormula i j
  | .neg f => .neg (translate f)
  | .conj f g => .conj (translate f) (translate g)
  | .disj f g => .disj (translate f) (translate g)
  | .all f => .all (translate f) | .ex f => .ex (translate f)

private theorem push_project (R : α → α → Prop) (x : α) (v : Nat → α) :
    (fun i => project R (push x v i)) = push (project R x) (fun i => project R (v i)) := by
  funext i; cases i <;> rfl

theorem quotient_truth (R : α → α → Prop) (hs : Substitutes R) (f : EFormula) (v : Nat → α) :
    (translate f).eval R v ↔ f.eval (quotientMem R hs) (fun i => project R (v i)) := by
  induction f generalizing v with
  | mem i j => rfl
  | eq i j =>
    apply (eqFormula_correct R v i j).trans
    change Coext R (v i) (v j) ↔ Quotient.mk (membershipSetoid R) (v i) = Quotient.mk _ (v j)
    exact ⟨fun h => Quotient.sound (s:=membershipSetoid R) h,fun h => Quotient.exact h⟩
  | neg f h => exact not_congr (h v)
  | conj f g hf hg => exact and_congr (hf v) (hg v)
  | disj f g hf hg => exact or_congr (hf v) (hg v)
  | all f h =>
    constructor
    · intro hall q; induction q using Quotient.inductionOn with
      | _ x => simpa only [push_project] using (h (push x v)).mp (hall x)
    · intro hall x; apply (h (push x v)).mpr; simpa only [push_project] using hall (project R x)
  | ex f h =>
    constructor
    · rintro ⟨x,hx⟩; exact ⟨project R x, by simpa only [push_project] using (h (push x v)).mp hx⟩
    · rintro ⟨q,hq⟩
      induction q using Quotient.inductionOn with
      | _ x => exact ⟨x,(h (push x v)).mpr (by simpa only [push_project] using hq)⟩

/-- In an ordinary extensional model (e.g. the rank models used in §7), truth
of an ordinary formula is the truth of its translated formula in the same model. -/
theorem extensional_truth (R : α → α → Prop) (hext : ∀ x y, Coext R x y → x=y)
    (f : EFormula) (v : Nat → α) : (translate f).eval R v ↔ f.eval R v := by
  induction f generalizing v with
  | mem i j => rfl
  | eq i j => exact (eqFormula_correct R v i j).trans ⟨hext _ _, fun h => h ▸ fun _ => Iff.rfl⟩
  | neg f ih => exact not_congr (ih v)
  | conj f g hf hg => exact and_congr (hf v) (hg v)
  | disj f g hf hg => exact or_congr (hf v) (hg v)
  | all f ih => exact forall_congr' (fun x => ih (push x v))
  | ex f ih => exact exists_congr (fun x => ih (push x v))

end Density.Extensional
