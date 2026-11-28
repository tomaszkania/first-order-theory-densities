import Std

/-! A basis which represents binary AND has an elementary constant edge:
if a primitive has no such edge, it preserves the ternary affine operation
on Boolean vectors, and this property is preserved under composition.
The conclusion supplies a single changing coordinate even for nonlinear bases. -/
namespace Density.Basis

def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

/-- Two vertices differing in exactly one coordinate. -/
inductive Edge : {n : Nat} → Cube n → Cube n → Prop where
  | head (xs : Cube n) : Edge (n:=n+1) (false,xs) (true,xs)
  | tail (c : Bool) {xs ys : Cube n} : Edge xs ys → Edge (n:=n+1) (c,xs) (c,ys)

def tri (a b c : Bool) := (a ^^ b) ^^ c

def triCube : (n : Nat) → Cube n → Cube n → Cube n → Cube n
  | 0, _, _, _ => ()
  | n+1, x, y, z => (tri x.1 y.1 z.1, triCube n x.2 y.2 z.2)

def NoConstantEdge {n : Nat} (f : Cube n → Bool) :=
  ∀ {x y}, Edge x y → f x ≠ f y

private theorem split_head {f : Cube (n+1) → Bool} (h : NoConstantEdge f)
    (a : Bool) (xs : Cube n) : f (a,xs) = (a ^^ f (false,xs)) := by
  cases a with
  | false => simp
  | true =>
    have hn := h (Edge.head xs)
    cases h₀ : f (false,xs) <;> cases h₁ : f (true,xs) <;> simp_all

private theorem shuffle (a b c d e f : Bool) :
    (tri a b c ^^ tri d e f) = tri (a ^^ d) (b ^^ e) (c ^^ f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem affine_of_noConstantEdge : ∀ {n} (f : Cube n → Bool), NoConstantEdge f →
    ∀ x y z, f (triCube n x y z) = tri (f x) (f y) (f z) := by
  intro n
  induction n with
  | zero =>
    intro f _ x y z
    cases x; cases y; cases z
    change f () = tri (f ()) (f ()) (f ())
    cases f () <;> rfl
  | succ n ih =>
    intro f h x y z
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    obtain ⟨c,z⟩ := z
    have hf : NoConstantEdge (fun t : Cube n => f (false,t)) :=
      fun hxy => h (Edge.tail false hxy)
    have he := ih (fun t => f (false,t)) hf x y z
    change f (tri a b c, triCube n x y z) = tri (f (a,x)) (f (b,y)) (f (c,z))
    rw [split_head h (tri a b c), he, split_head h a, split_head h b, split_head h c]
    exact shuffle _ _ _ _ _ _

def tabulate : (n : Nat) → (Fin n → Bool) → Cube n
  | 0, _ => ()
  | n+1, g => (g 0, tabulate n (fun i => g i.succ))

private theorem tab_tri (n : Nat) (a b c : Fin n → Bool) :
    tabulate n (fun i => tri (a i) (b i) (c i)) =
    triCube n (tabulate n a) (tabulate n b) (tabulate n c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (Prod.mk (tri (a 0) (b 0) (c 0)))
      (ih (fun i => a i.succ) (fun i => b i.succ) (fun i => c i.succ))

inductive Term (Op : Type u) (arity : Op → Nat) where
  | left | right
  | app (g : Op) (args : Fin (arity g) → Term Op arity)

def Term.eval {Op : Type u} {ar : Op → Nat} (F : (g : Op) → Cube (ar g) → Bool) :
    Term Op ar → Bool → Bool → Bool
  | .left, x, _ => x
  | .right, _, y => y
  | .app g v, x, y => F g (tabulate (ar g) (fun i => (v i).eval F x y))

theorem term_affine {Op : Type u} {ar : Op → Nat} (F : (g : Op) → Cube (ar g) → Bool)
    (h : ∀ g, NoConstantEdge (F g)) (t : Term Op ar) :
    t.eval F true true =
    tri (t.eval F false false) (t.eval F false true) (t.eval F true false) := by
  induction t with
  | left => rfl
  | right => rfl
  | app g v ih =>
    simp only [Term.eval]
    have hh : (fun i => (v i).eval F true true) =
        (fun i => tri ((v i).eval F false false) ((v i).eval F false true) ((v i).eval F true false)) :=
      funext ih
    rw [hh, tab_tri]
    apply affine_of_noConstantEdge _ (h g)

/-- Functional completeness supplies the term t. Identical output at the ends
of this edge means that the other coordinates can be fixed to closed truth constants. -/
theorem constant_edge_of_and {Op : Type u} {ar : Op → Nat} (F : (g : Op) → Cube (ar g) → Bool)
    (t : Term Op ar) (ht : ∀ x y, t.eval F x y = (x && y)) :
    ∃ g, ∃ x y : Cube (ar g), Edge x y ∧ F g x = F g y := by
  apply Classical.byContradiction
  intro hn
  have h : ∀ g, NoConstantEdge (F g) := by
    intro g x y e eq
    exact hn ⟨g,x,y,e,eq⟩
  have := term_affine F h t
  simp [ht,tri] at this

end Density.Basis
