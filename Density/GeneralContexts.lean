import Std

/-! The tree shape used here accepts every fixed finite arity and any alphabet;
the alphabet may include the atom labels and the two unary binders. A frame
stores only the other children; no unused "dummy child" can make frames unequal.
All intersection results are syntactic, so remain valid after restricting
fillings to any openness level. -/
namespace Density.AritySyntax

inductive Tree {S : Type u} (r : S → Nat) where
  | node (s : S) (arg : Fin (r s) → Tree r)

def Tree.head {S : Type u} {r : S → Nat} : Tree r → S
  | .node s _ => s

structure Frame {S : Type u} (r : S → Nat) where
  symbol : S
  pos : Fin (r symbol)
  side : (j : Fin (r symbol)) → j ≠ pos → Tree r

variable {S : Type u} {r : S → Nat}

private def assemble {n : Nat} (i : Fin n) (side : (j : Fin n) → j ≠ i → Tree r)
    (f : Tree r) (j : Fin n) : Tree r :=
  if h : j = i then f else side j h

def Frame.fill (a : Frame r) (f : Tree r) : Tree r :=
  .node a.symbol (assemble a.pos a.side f)

private theorem arg_eq {s : S} {x y : Fin (r s) → Tree r}
    (h : Tree.node s x = .node s y) : x = y := by
  cases h
  rfl

theorem frame_injective (a : Frame r) {f g : Tree r} (h : a.fill f = a.fill g) :
    f = g := by
  have h' := congrFun (arg_eq h) a.pos
  simpa [assemble] using h'

/-- Different root labels are incompatible. At equal root labels, equal hole
positions force identical fixed data; different positions force the two fillings. -/
theorem distinct_frame_unique (a b : Frame r) (hab : a ≠ b)
    (f g f' g' : Tree r) (h : a.fill f = b.fill g) (h' : a.fill f' = b.fill g') :
    a.fill f = a.fill f' := by
  rcases a with ⟨s, i, left⟩
  rcases b with ⟨t, j, right⟩
  have hst : s = t := congrArg Tree.head h
  subst t
  have hc := arg_eq h
  have hc' := arg_eq h'
  by_cases ij : i = j
  · subst j
    have eqSides : left = right := by
      funext k hk
      simpa [assemble, hk] using congrFun hc k
    exact False.elim (hab (by cases eqSides; rfl))
  · have h1 : f = right i ij := by simpa [assemble, ij] using congrFun hc i
    have h2 : f' = right i ij := by simpa [assemble, ij] using congrFun hc' i
    exact congrArg (Frame.fill ⟨s,i,left⟩) (h1.trans h2.symm)

inductive Terminal (E : Frame r) where
  | stop
  | more (a : Frame r) (different : a ≠ E) (rest : Terminal E)

def Terminal.fill {E : Frame r} : Terminal E → Tree r → Tree r
  | .stop, f => E.fill f
  | .more a _ c, f => a.fill (c.fill f)

theorem terminal_intersection {E : Frame r} (c d : Terminal E) (cd : c ≠ d)
    (f g f' g' : Tree r) (h : c.fill f = d.fill g) (h' : c.fill f' = d.fill g') :
    c.fill f = c.fill f' := by
  induction c generalizing d with
  | stop =>
    cases d with
    | stop => exact False.elim (cd rfl)
    | more b hb t =>
      exact distinct_frame_unique E b (fun e => hb e.symm) f (t.fill g) f' (t.fill g') h h'
  | more a ha s ih =>
    cases d with
    | stop => exact distinct_frame_unique a E ha (s.fill f) g (s.fill f') g' h h'
    | more b hb t =>
      by_cases ab : a = b
      · subst b
        have st : s ≠ t := fun e => cd (by cases e; rfl)
        exact congrArg a.fill (ih t st (frame_injective a h) (frame_injective a h'))
      · exact distinct_frame_unique a b ab (s.fill f) (t.fill g) (s.fill f') (t.fill g') h h'

theorem terminal_injective {E : Frame r} (c : Terminal E) {f g : Tree r}
    (h : c.fill f = c.fill g) : f = g := by
  induction c with
  | stop => exact frame_injective E h
  | more a ha s ih => exact ih (frame_injective a h)

/-- Entire surrounding path, outermost frame first. -/
def fillPath : List (Frame r) → Tree r → Tree r
  | [], f => f
  | a :: p, f => a.fill (fillPath p f)

/-- Stop at the earliest E, using the deliberate final E if no earlier E was
present in the outer basis expression. Only syntactic comparison is needed. -/
def truncate (E : Frame r) [DecidablePred (fun a => a = E)] :
    List (Frame r) → Terminal E
  | [] => .stop
  | a :: p => if h : a = E then .stop else .more a h (truncate E p)

/-- The discarded suffix is itself a legitimate filling of the shorter path. -/
theorem truncate_extends (E : Frame r) [DecidablePred (fun a => a = E)]
    (outer : List (Frame r)) (f : Tree r) :
    ∃ g, (truncate E outer).fill g = fillPath outer (E.fill f) := by
  induction outer with
  | nil => exact ⟨f,rfl⟩
  | cons a p ih =>
    by_cases ha : a = E
    · subst a
      exact ⟨fillPath p (E.fill f), by simp [truncate, fillPath, Terminal.fill]⟩
    · obtain ⟨g,hg⟩ := ih
      exact ⟨g, by simpa [truncate, ha, fillPath, Terminal.fill] using congrArg a.fill hg⟩

/-- Semantic statements are parametric in the semantics. In the application
the equivalence relates formulae under every interpretation and assignment. -/
theorem terminal_absorbs (eqv : Tree r → Tree r → Prop) (E : Frame r)
    (congr : ∀ (a : Frame r) {f g}, eqv f g → eqv (a.fill f) (a.fill g))
    (absorb : ∀ f g, eqv (E.fill f) (E.fill g)) (c : Terminal E)
    (f g : Tree r) : eqv (c.fill f) (c.fill g) := by
  induction c with
  | stop => exact absorb f g
  | more a ha t ih => exact congr a ih

/-- A single witness for the longer construction suffices. Early accidental
occurrences of E and arbitrarily many other *fixed* copies cause no problem. -/
theorem truncated_represents (eqv : Tree r → Tree r → Prop) (E : Frame r)
    [DecidablePred (fun a => a = E)] (trans : ∀ {x y z}, eqv x y → eqv y z → eqv x z)
    (congr : ∀ (a : Frame r) {f g}, eqv f g → eqv (a.fill f) (a.fill g))
    (absorb : ∀ f g, eqv (E.fill f) (E.fill g)) (outer : List (Frame r))
    (f σ : Tree r) (hf : eqv (fillPath outer (E.fill f)) σ) :
    ∀ x, eqv ((truncate E outer).fill x) σ := by
  obtain ⟨g,hg⟩ := truncate_extends E outer f
  exact fun x => trans (terminal_absorbs eqv E congr absorb (truncate E outer) x g) (hg ▸ hf)

end Density.AritySyntax
