import Std

/-! Formulae in the paper's numerical basis. An assignment is a stream indexed by
de Bruijn indices; a quantifier adds its witness at the head of the stream. -/
namespace Density

inductive Formula where
  | mem (i j : Nat)
  | neg (f : Formula)
  | conj (f g : Formula)
  | disj (f g : Formula)
  | all (f : Formula)
  | ex (f : Formula)
  deriving DecidableEq, Repr

/-- A unary de Bruijn index i costs i+1; every other constructor costs one. -/
def Formula.size : Formula → Nat
  | .mem i j => i + j + 3
  | .neg f | .all f | .ex f => f.size + 1
  | .conj f g | .disj f g => f.size + g.size + 1

def push {α : Type u} (x : α) (v : Nat → α) : Nat → α
  | 0 => x
  | n+1 => v n

def Formula.eval {α : Type u} (R : α → α → Prop) (v : Nat → α) : Formula → Prop
  | .mem i j => R (v i) (v j)
  | .neg f => ¬ f.eval R v
  | .conj f g => f.eval R v ∧ g.eval R v
  | .disj f g => f.eval R v ∨ g.eval R v
  | .all f => ∀ x, f.eval R (push x v)
  | .ex f => ∃ x, f.eval R (push x v)

/-- A well-scoped formula at depth m can refer only to its m external binders. -/
def Formula.Scoped (m : Nat) : Formula → Prop
  | .mem i j => i < m ∧ j < m
  | .neg f => f.Scoped m
  | .conj f g | .disj f g => f.Scoped m ∧ g.Scoped m
  | .all f | .ex f => f.Scoped (m + 1)

end Density
