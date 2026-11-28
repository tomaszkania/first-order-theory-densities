import Density.Syntax

/-! Soundness of the classifier in Appendix B. The argument is semantic and
applies equally to open formulae under any assignment. No set-theoretic
axioms (in particular no extensionality, empty set or pairing) are assumed. -/
namespace Density

inductive Label where
  | yes | no | unknown
  deriving DecidableEq, Repr

def Label.Sound : Label → Prop → Prop
  | .yes, p => p
  | .no, p => ¬ p
  | .unknown, _ => True

def Label.neg : Label → Label
  | .yes => .no | .no => .yes | .unknown => .unknown

def Label.conj : Label → Label → Label
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def Label.disj : Label → Label → Label
  | .yes, _ | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

private theorem neg_sound {a : Label} {p : Prop} (h : a.Sound p) :
    a.neg.Sound (¬ p) := by
  cases a <;> simp_all [Label.neg, Label.Sound]

private theorem conj_sound {a b : Label} {p r : Prop} (h : a.Sound p)
    (k : b.Sound r) : (a.conj b).Sound (p ∧ r) := by
  cases a <;> cases b <;> simp_all [Label.conj, Label.Sound]

private theorem disj_sound {a b : Label} {p r : Prop} (h : a.Sound p)
    (k : b.Sound r) : (a.disj b).Sound (p ∨ r) := by
  cases a <;> cases b <;> simp_all [Label.disj, Label.Sound]

inductive Quant where
  | univ | exist
  deriving DecidableEq, Repr

def Quant.holds {α : Type u} : Quant → (α → Prop) → Prop
  | .univ, p => ∀ x, p x
  | .exist, p => ∃ x, p x

private def signed : Bool → Prop → Prop
  | false, p => p
  | true, p => ¬ p

/-- Index 0 in the *left* argument; Boolean flag records odd negation parity. -/
private def incoming : Quant → Bool → Label
  | .univ, false => .no
  | .exist, true => .yes
  | _, _ => .unknown

/-- Index 0 in the *right* argument. -/
private def outgoing : Quant → Bool → Label
  | .univ, _ => .no
  | .exist, _ => .yes

/-- Recognise precisely a chain of negations on 0 ∈ (j+1) or (j+1) ∈ 0.
A matched unknown label is distinct from failure to match. -/
def literal? : Formula → Quant → Bool → Option Label
  | .mem 0 (.succ _), q, s => some (incoming q s)
  | .mem (.succ _) 0, q, s => some (outgoing q s)
  | .neg f, q, s => literal? f q (!s)
  | _, _, _ => none

private theorem incoming_sound {α : Type u} {R : α → α → Prop}
    (irr : ∀ x, ¬ R x x) (y : α) (op : Quant) (s : Bool) :
    (incoming op s).Sound (op.holds (fun x => signed s (R x y))) := by
  cases op <;> cases s
  · exact fun h => irr y (h y)
  · exact True.intro
  · exact True.intro
  · exact ⟨y, irr y⟩

private theorem outgoing_sound {α : Type u} {R : α → α → Prop}
    (irr : ∀ x, ¬ R x x) (out : ∀ y, ∃ x, R y x) (y : α)
    (op : Quant) (s : Bool) :
    (outgoing op s).Sound (op.holds (fun x => signed s (R y x))) := by
  cases op <;> cases s
  · exact fun h => irr y (h y)
  · obtain ⟨x, hx⟩ := out y
    exact fun h => h x hx
  · exact out y
  · exact ⟨y, irr y⟩

private theorem literal_sound {α : Type u} {R : α → α → Prop}
    (irr : ∀ x, ¬ R x x) (out : ∀ y, ∃ x, R y x) (v : Nat → α)
    (f : Formula) (op : Quant) (s : Bool) (l : Label)
    (h : literal? f op s = some l) :
    l.Sound (op.holds (fun x => signed s (f.eval R (push x v)))) := by
  classical
  induction f generalizing s with
  | mem i j =>
    cases i <;> cases j <;> simp only [literal?, Option.some.injEq] at h
    · contradiction
    · subst l
      exact incoming_sound irr _ op s
    · subst l
      exact outgoing_sound irr out _ op s
    · contradiction
  | neg f ih =>
    cases s <;> simp only [literal?, Bool.not_false, Bool.not_true] at h
    · simpa [Formula.eval, signed] using ih true h
    · simpa [Formula.eval, signed] using ih false h
  | conj | disj | all | ex => contradiction

/-- When the child's known label is independent of the chosen witness, both
quantifiers preserve it in a nonempty domain. The assignment supplies w. -/
private theorem pass_sound {α : Type u} (w : α) (l : Label) (op : Quant)
    (p : α → Prop) (h : ∀ x, l.Sound (p x)) : l.Sound (op.holds p) := by
  cases l with
  | yes =>
    cases op with
    | univ => exact h
    | exist => exact ⟨w, h w⟩
  | no =>
    cases op with
    | univ => exact fun hall => h w (hall w)
    | exist => exact fun ⟨x,hx⟩ => h x hx
  | unknown => exact True.intro

/-- q = N-m and b = h+1; zero in either coordinate is the unknown boundary.
Quantified literals take precedence over the generic quantifier rule. -/
def classify : Formula → Nat → Nat → Label
  | _, 0, _ | _, _, 0 => .unknown
  | .mem i j, _+1, _+1 => if i = j then .no else .unknown
  | .neg f, q+1, b+1 => (classify f (q+1) b).neg
  | .conj f g, q+1, b+1 => (classify f (q+1) b).conj (classify g (q+1) b)
  | .disj f g, q+1, b+1 => (classify f (q+1) b).disj (classify g (q+1) b)
  | .all f, q+1, b+1 => (literal? f .univ false).getD (classify f q (b+1))
  | .ex f, q+1, b+1 => (literal? f .exist false).getD (classify f q (b+1))

private theorem quant_sound {α : Type u} {R : α → α → Prop}
    (irr : ∀ x, ¬ R x x) (out : ∀ y, ∃ x, R y x) (v : Nat → α)
    (f : Formula) (op : Quant) (l : Label)
    (h : ∀ x, l.Sound (f.eval R (push x v))) :
    ((literal? f op false).getD l).Sound (op.holds (fun x => f.eval R (push x v))) := by
  cases hx : literal? f op false with
  | none => exact pass_sound (v 0) l op _ h
  | some t => exact literal_sound irr out v f op false t hx

/-- Definite classifications are sound:
yes entails truth, no entails falsity, and unknown promises nothing. -/
theorem classify_sound {α : Type u} {R : α → α → Prop}
    (irr : ∀ x, ¬ R x x) (out : ∀ y, ∃ x, R y x)
    (f : Formula) (v : Nat → α) (q b : Nat) :
    (classify f q b).Sound (f.eval R v) := by
  induction f generalizing v q b with
  | mem i j =>
    cases q <;> cases b <;> try exact True.intro
    by_cases h : i = j
    · subst j
      simpa [classify, Label.Sound, Formula.eval] using irr (v i)
    · simp [classify, h, Label.Sound]
  | neg f ih =>
    cases q <;> cases b <;> try exact True.intro
    exact neg_sound (ih v _ _)
  | conj f g ihf ihg =>
    cases q <;> cases b <;> try exact True.intro
    exact conj_sound (ihf v _ _) (ihg v _ _)
  | disj f g ihf ihg =>
    cases q <;> cases b <;> try exact True.intro
    exact disj_sound (ihf v _ _) (ihg v _ _)
  | all f ih =>
    cases q <;> cases b <;> try exact True.intro
    exact quant_sound irr out v f .univ _ (fun x => ih (push x v) _ _)
  | ex f ih =>
    cases q <;> cases b <;> try exact True.intro
    exact quant_sound irr out v f .exist _ (fun x => ih (push x v) _ _)

-- The literal rule works at the last available quantifier level even when no
-- generic Boolean descent is left. Negation chains are read modulo parity.
example : classify (.ex (.neg (.neg (.mem 1 0)))) 1 1 = .yes := rfl
example : classify (.all (.neg (.mem 0 1))) 1 1 = .unknown := rfl
example : classify (.ex (.mem 1 0)) 0 1 = .unknown := rfl
example : classify (.conj (.mem 0 0) (.mem 0 1)) 1 2 = .no := rfl

/-- The two-point directed cycle satisfies both hypotheses but has no empty
element. This directly separates the classifier assumptions from ZF. -/
theorem twoPoint_model :
    (∀ x : Bool, ¬ x ≠ x) ∧ (∀ y : Bool, ∃ x : Bool, y ≠ x) ∧
    ¬ (∃ y : Bool, ∀ x : Bool, ¬ x ≠ y) := by
  have other : ∀ y : Bool, (!y) ≠ y := by intro y; cases y <;> decide
  refine ⟨fun _ h => h rfl, fun y => ⟨!y, Ne.symm (other y)⟩, ?_⟩
  intro ⟨y, hy⟩
  exact hy (!y) (other y)

end Density
