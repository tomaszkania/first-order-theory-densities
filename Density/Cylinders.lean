import Density.Syntax

/-! Syntactic cylinder arguments for the numerical Boolean basis. Two different
paths terminating at the first occurrence of the same elementary context
have at most one common formula. No scoping or semantic assumption is needed
for the intersection bound, so it also holds on restricting to sentences. -/
namespace Density

inductive Frame where
  | neg | all | ex
  | conjL (right : Formula) | conjR (left : Formula)
  | disjL (right : Formula) | disjR (left : Formula)
  deriving DecidableEq, Repr

def Frame.fill : Frame → Formula → Formula
  | .neg, f => f.neg
  | .all, f => f.all
  | .ex, f => f.ex
  | .conjL g, f => f.conj g
  | .conjR g, f => g.conj f
  | .disjL g, f => f.disj g
  | .disjR g, f => g.disj f

theorem frame_injective (a : Frame) {f g : Formula}
    (h : a.fill f = a.fill g) : f = g := by
  cases a <;> simp_all [Frame.fill]

/-- If unequal frames can match the same root, it must be a binary node with
different selected children. Each frame fixes the other one's selected child. -/
theorem distinct_frame_unique (a b : Frame) (hab : a ≠ b)
    (f g f' g' : Formula) (h : a.fill f = b.fill g) (h' : a.fill f' = b.fill g') :
    a.fill f = a.fill f' := by
  cases a <;> cases b <;> simp_all [Frame.fill]

/-- A path stops exactly on the first frame equal to E. -/
inductive Terminal (E : Frame) where
  | stop
  | more (a : Frame) (different : a ≠ E) (next : Terminal E)

def Terminal.fill {E : Frame} : Terminal E → Formula → Formula
  | .stop, f => E.fill f
  | .more a _ next, f => a.fill (next.fill f)

/-- Different terminal contexts agree on at most one outer formula. -/
theorem terminal_intersection {E : Frame} (c d : Terminal E) (hcd : c ≠ d)
    (f g f' g' : Formula) (h : c.fill f = d.fill g) (h' : c.fill f' = d.fill g') :
    c.fill f = c.fill f' := by
  induction c generalizing d with
  | stop =>
    cases d with
    | stop => exact False.elim (hcd rfl)
    | more b hb t =>
      exact distinct_frame_unique E b (fun e => hb e.symm) f (t.fill g) f' (t.fill g') h h'
  | more a ha s ih =>
    cases d with
    | stop => exact distinct_frame_unique a E ha (s.fill f) g (s.fill f') g' h h'
    | more b hb t =>
      by_cases ab : a = b
      · subst b
        have st : s ≠ t := fun e => hcd (by cases e; rfl)
        exact congrArg a.fill (ih t st (frame_injective a h) (frame_injective a h'))
      · exact distinct_frame_unique a b ab (s.fill f) (t.fill g) (s.fill f') (t.fill g') h h'

def Terminal.accepts {E : Frame} (c : Terminal E) (x : Formula) : Prop :=
  ∃ f, c.fill f = x

theorem cylinder_intersection_subsingleton {E : Frame} (c d : Terminal E) (hne : c ≠ d)
    {x y : Formula} (hcx : c.accepts x) (hdx : d.accepts x)
    (hcy : c.accepts y) (hdy : d.accepts y) : x = y := by
  obtain ⟨f, hf⟩ := hcx
  obtain ⟨g, hg⟩ := hdx
  obtain ⟨f', hf'⟩ := hcy
  obtain ⟨g', hg'⟩ := hdy
  exact hf.symm.trans ((terminal_intersection c d hne f g f' g'
    (hf.trans hg.symm) (hf'.trans hg'.symm)).trans hf')

private theorem frame_congr {α : Type u} {R : α → α → Prop} (a : Frame)
    {f g : Formula} (h : ∀ v, f.eval R v ↔ g.eval R v) (v : Nat → α) :
    (a.fill f).eval R v ↔ (a.fill g).eval R v := by
  cases a <;> simp [Frame.fill, Formula.eval, h]

/-- Every filling of a terminal path has the same semantics, whenever E
absorbs its argument in the given interpretation. -/
theorem terminal_absorbs {α : Type u} {R : α → α → Prop} {E : Frame}
    (absorbs : ∀ f g v, (E.fill f).eval R v ↔ (E.fill g).eval R v)
    (c : Terminal E) (f g : Formula) (v : Nat → α) :
    (c.fill f).eval R v ↔ (c.fill g).eval R v := by
  induction c generalizing v with
  | stop => exact absorbs f g v
  | more a ha s ih => exact frame_congr a ih v

/-- A closed contradiction and its single-hole absorbing frame. This uses
only first-order logic: it does not presume that membership is irreflexive. -/
def falseSentence : Formula := .ex (.conj (.mem 0 0) (.neg (.mem 0 0)))
def falseFrame : Frame := .conjL falseSentence

theorem falseFrame_absorbs {α : Type u} (R : α → α → Prop)
    (f g : Formula) (v : Nat → α) :
    (falseFrame.fill f).eval R v ↔ (falseFrame.fill g).eval R v := by
  simp [falseFrame, falseSentence, Frame.fill, Formula.eval]

/-- Fixed overhead of the path, excluding its one formula hole. -/
def Frame.cost : Frame → Nat
  | .neg | .all | .ex => 1
  | .conjL g | .conjR g | .disjL g | .disjR g => g.size + 1

def Terminal.cost {E : Frame} : Terminal E → Nat
  | .stop => E.cost
  | .more a _ s => s.cost + a.cost

theorem frame_size (a : Frame) (f : Formula) :
    (a.fill f).size = f.size + a.cost := by
  cases a <;> simp [Frame.cost, Frame.fill, Formula.size] <;> omega

theorem terminal_size {E : Frame} (c : Terminal E) (f : Formula) :
    (c.fill f).size = f.size + c.cost := by
  induction c with
  | stop => exact frame_size E f
  | more a ha t ih =>
    simp [Terminal.fill, Terminal.cost, frame_size, ih, Nat.add_assoc]

theorem terminal_injective {E : Frame} (c : Terminal E) (f g : Formula)
    (h : c.fill f = c.fill g) : f = g := by
  induction c with
  | stop => exact frame_injective E h
  | more a ha t ih => exact ih (frame_injective a h)

/-- In this basis a terminal representative of σ can always use exactly two
frames: the formula formed is σ ∨ (f ∧ falseSentence). -/
def supportPath (σ : Formula) : Terminal falseFrame :=
  .more (.disjR σ) (by intro e; cases e) .stop

theorem supportPath_equivalent {α : Type u} (R : α → α → Prop) (σ f : Formula)
    (v : Nat → α) : ((supportPath σ).fill f).eval R v ↔ σ.eval R v := by
  simp [supportPath, Terminal.fill, falseFrame, falseSentence, Frame.fill, Formula.eval]

theorem supportPath_closed {σ f : Formula} (hσ : σ.Scoped 0) (hf : f.Scoped 0) :
    ((supportPath σ).fill f).Scoped 0 := by
  simp [supportPath, Terminal.fill, falseFrame, falseSentence, Frame.fill,
    Formula.Scoped, hσ, hf]

end Density
