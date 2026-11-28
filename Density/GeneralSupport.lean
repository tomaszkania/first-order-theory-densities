import Density.Basis
import Density.GeneralContexts

/-! The full-support witness for an arbitrary finite-arity Boolean basis. The
propositional term may repeat both variables. A marked occurrence is replaced,
while the other occurrences of the right variable remain fixed. Then the path
is cut at its first absorbing frame. -/
namespace Density.AritySyntax

open Density.Basis

variable {Op : Type u} {ar : Op → Nat}

/-- An actual occurrence of the second variable. -/
inductive RightAt : Term Op ar → Type u where
  | here : RightAt .right
  | down (o : Op) (v : Fin (ar o) → Term Op ar) (i : Fin (ar o)) :
      RightAt (v i) → RightAt (.app o v)

/-- Search the finitely many children from left to right. There is no
semantic decision procedure hidden in the selection. -/
def findRight : (t : Term Op ar) → Option (RightAt t)
  | .left => none
  | .right => some .here
  | .app o v => (List.ofFn (fun i : Fin (ar o) => i)).findSome?
      (fun i => (findRight (v i)).map (.down o v i))

theorem findRight_complete {t : Term Op ar} (p : RightAt t) :
    findRight t ≠ none := by
  induction p with
  | here => intro h; contradiction
  | down o v i p ih =>
    intro absent
    simp only [findRight, List.findSome?_eq_none_iff] at absent
    have h := absent i (List.mem_ofFn.mpr ⟨i,rfl⟩)
    cases he : findRight (v i) with
    | none => exact ih he
    | some a => simp [he] at h

theorem independent_of_no_right (F : (o : Op) → Cube (ar o) → Bool)
    (t : Term Op ar) (h : ¬ Nonempty (RightAt t)) (a b c : Bool) :
    t.eval F a b = t.eval F a c := by
  induction t with
  | left => rfl
  | right => exact False.elim (h ⟨.here⟩)
  | app o v ih =>
    have e : (fun i => (v i).eval F a b) = (fun i => (v i).eval F a c) := by
      funext i
      exact ih i (fun ⟨p⟩ => h ⟨.down o v i p⟩)
    simp only [Term.eval, e]

/-- Dependence on the second input forces a marked occurrence to exist. -/
theorem right_of_dependence (F : (o : Op) → Cube (ar o) → Bool)
    (t : Term Op ar) (dep : ∃ a, t.eval F a false ≠ t.eval F a true) :
    Nonempty (RightAt t) := by
  apply Classical.byContradiction
  intro absent
  obtain ⟨a,h⟩ := dep
  exact h (independent_of_no_right F t absent a false true)

variable {S : Type v} {r : S → Nat} (tag : Op → S)

/-- Instantiate the two variables of a Boolean term with fixed syntax trees;
primitive Boolean operators form a subsignature of the full alphabet. -/
def instantiate (x y : Tree r) : Term Op (fun o => r (tag o)) → Tree r
  | .left => x
  | .right => y
  | .app o v => .node (tag o) (fun i => instantiate x y (v i))

/-- Path to one marked occurrence; all other occurrences are fixed. -/
def markedPath (x y : Tree r) {t : Term Op (fun o => r (tag o))} :
    RightAt t → List (Frame r)
  | .here => []
  | .down o v i rest =>
      ⟨tag o, i, fun j _ => instantiate tag x y (v j)⟩ :: markedPath x y rest

theorem markedPath_fills (x y : Tree r) {t : Term Op (fun o => r (tag o))}
    (p : RightAt t) : fillPath (markedPath tag x y p) y = instantiate tag x y t := by
  induction p with
  | here => rfl
  | down o v i rest ih =>
    apply congrArg (Tree.node (tag o))
    funext j
    by_cases ji : j = i
    · subst j
      exact (dif_pos rfl).trans ih
    · exact dif_neg ji

/-- Executable witness: select the first second-variable occurrence and
truncate at the first absorbing elementary frame. -/
def support? (E : Frame r) [DecidablePred (fun a => a = E)]
    (σ τ : Tree r) (t : Term Op (fun o => r (tag o))) : Option (Terminal E) :=
  (findRight t).map (fun p => truncate E (markedPath tag σ τ p))

variable {Ω : Type w} (truth : Ω → Tree r → Bool)

theorem inst_semantics (F : (o : Op) → Cube (r (tag o)) → Bool)
    (hs : ∀ ω o v, truth ω (.node (tag o) v) =
      F o (tabulate (r (tag o)) (fun i => truth ω (v i))))
    (x y : Tree r) (ω : Ω) (t : Term Op (fun o => r (tag o))) :
    truth ω (instantiate tag x y t) = t.eval F (truth ω x) (truth ω y) := by
  induction t with
  | left | right => rfl
  | app o v ih =>
    simp only [instantiate, Term.eval, hs]
    exact congrArg (fun f => F o (tabulate (r (tag o)) f)) (funext ih)

/-- Complete semantic witness construction for arbitrary repeated-variable
Boolean terms: a representation neutral at the absorber truth value and
depending on its second argument gives a positive-mass candidate for every σ.
No assumption about contextual equivalence is used to select the marked slot
or locate the truncation point. -/
theorem support_from_basis (F : (o : Op) → Cube (r (tag o)) → Bool)
    (hs : ∀ ω o v, truth ω (.node (tag o) v) =
      F o (tabulate (r (tag o)) (fun i => truth ω (v i))))
    (congr : ∀ (a : Frame r) {x y}, (∀ ω, truth ω x = truth ω y) →
      ∀ ω, truth ω (a.fill x) = truth ω (a.fill y))
    (E : Frame r) [DecidablePred (fun a => a = E)] (b : Bool) (τ : Tree r)
    (hτ : ∀ ω, truth ω τ = b) (hE : ∀ x ω, truth ω (E.fill x) = b)
    (t : Term Op (fun o => r (tag o))) (neutral : ∀ a, t.eval F a b = a)
    (dep : ∃ a, t.eval F a false ≠ t.eval F a true) (σ : Tree r) :
    ∃ c : Terminal E, support? tag E σ τ t = some c ∧
      ∀ f ω, truth ω (c.fill f) = truth ω σ := by
  obtain ⟨p, hfound⟩ : ∃ p, findRight t = some p := by
    cases h : findRight t with
    | some p => exact ⟨p,rfl⟩
    | none =>
      obtain ⟨p⟩ := right_of_dependence F t dep
      exact False.elim (findRight_complete p h)
  let path := markedPath tag σ τ p
  have path_congr (path' : List (Frame r)) {x y : Tree r}
      (hxy : ∀ ω, truth ω x = truth ω y) :
      ∀ ω, truth ω (fillPath path' x) = truth ω (fillPath path' y) := by
    induction path' with
    | nil => exact hxy
    | cons a s ih => exact congr a ih
  have core : ∀ ω, truth ω (fillPath path (E.fill τ)) = truth ω σ := by
    intro ω
    rw [path_congr path (fun ω => (hE τ ω).trans (hτ ω).symm) ω]
    change truth ω (fillPath (markedPath tag σ τ p) τ) = truth ω σ
    rw [markedPath_fills, inst_semantics tag truth F hs, hτ, neutral]
  refine ⟨truncate E path, by simp [support?, hfound, path], ?_⟩
  exact truncated_represents (fun x y => ∀ ω, truth ω x = truth ω y) E
    (fun ha hb ω => (ha ω).trans (hb ω)) congr
    (fun x y ω => (hE x ω).trans (hE y ω).symm) path τ σ core

private def bits : (n : Nat) → Cube n → Fin n → Bool
  | 0, _, j => Fin.elim0 j
  | n+1, x, j => Fin.cases x.1 (bits n x.2) j

private theorem tabulate_bits : ∀ n (x : Cube n), tabulate n (bits n x) = x := by
  intro n
  induction n with
  | zero => intro x; cases x; rfl
  | succ n ih =>
    intro x
    obtain ⟨h,t⟩ := x
    exact congrArg (Prod.mk h) (ih t)

private def withBit {n : Nat} (i : Fin n) (side : Fin n → Bool) (b : Bool)
    (j : Fin n) := if j = i then b else side j

private theorem edge_coordinates {n : Nat} {x y : Cube n} (e : Edge x y) :
    ∃ (i : Fin n) (side : Fin n → Bool),
      tabulate n (withBit i side false) = x ∧ tabulate n (withBit i side true) = y := by
  induction e with
  | @head n tail =>
    refine ⟨0, Fin.cases false (bits n tail), ?_, ?_⟩ <;>
      simp [tabulate, withBit, tabulate_bits, Fin.succ_ne_zero]
  | @tail n c x y e ih =>
    obtain ⟨i,side,lo,hi⟩ := ih
    refine ⟨i.succ, Fin.cases c side, ?_, ?_⟩
    · have z : (0 : Fin (n+1)) ≠ i.succ := fun e => Fin.succ_ne_zero i e.symm
      change (withBit i.succ (Fin.cases c side) false 0, tabulate n _) = _
      apply Prod.ext
      · simp [withBit, z]
      · apply Eq.trans _ lo
        apply congrArg (tabulate n)
        funext j
        simp [withBit]
    · have z : (0 : Fin (n+1)) ≠ i.succ := fun e => Fin.succ_ne_zero i e.symm
      change (withBit i.succ (Fin.cases c side) true 0, tabulate n _) = _
      apply Prod.ext
      · simp [withBit, z]
      · apply Eq.trans _ hi
        apply congrArg (tabulate n)
        funext j
        simp [withBit]

/-- Convert the Boolean constant-edge theorem into an actual elementary
absorber of the syntax. The entire hole occurs exactly once. -/
theorem absorber_with_sides (F : (o : Op) → Cube (r (tag o)) → Bool)
    (hs : ∀ ω o v, truth ω (.node (tag o) v) =
      F o (tabulate (r (tag o)) (fun i => truth ω (v i))))
    (τ : Bool → Tree r) (hτ : ∀ b ω, truth ω (τ b) = b)
    (andTerm : Term Op (fun o => r (tag o)))
    (andSpec : ∀ a b, andTerm.eval F a b = (a && b)) :
    ∃ (E : Frame r) (b : Bool), (∃ o, E.symbol = tag o) ∧
      (∀ j hj, ∃ t, E.side j hj = τ t) ∧ (∀ f ω, truth ω (E.fill f) = b) := by
  obtain ⟨o,x,y,edge,hxy⟩ := constant_edge_of_and F andTerm andSpec
  obtain ⟨i,side,lo,hi⟩ := edge_coordinates edge
  let E : Frame r := ⟨tag o, i, fun j _ => τ (side j)⟩
  refine ⟨E, F o x, ⟨o, rfl⟩, (fun j _ => ⟨side j, rfl⟩), ?_⟩
  intro f ω
  have evalFrame : truth ω (E.fill f) =
      F o (tabulate (r (tag o)) (withBit i side (truth ω f))) := by
    change truth ω (Tree.node (tag o) _) = _
    rw [hs]
    apply congrArg (F o)
    apply congrArg (tabulate (r (tag o)))
    funext j
    change truth ω (if _h : j = i then f else τ (side j)) = withBit i side (truth ω f) j
    by_cases h : j = i <;> simp [h, withBit, hτ]
  cases v : truth ω f with
  | false => simpa [v,lo] using evalFrame
  | true => simpa [v,hi,hxy] using evalFrame

theorem absorber_from_basis (F : (o : Op) → Cube (r (tag o)) → Bool)
    (hs : ∀ ω o v, truth ω (.node (tag o) v) =
      F o (tabulate (r (tag o)) (fun i => truth ω (v i))))
    (τ : Bool → Tree r) (hτ : ∀ b ω, truth ω (τ b) = b)
    (andTerm : Term Op (fun o => r (tag o)))
    (andSpec : ∀ a b, andTerm.eval F a b = (a && b)) :
    ∃ (E : Frame r) (b : Bool), ∀ f ω, truth ω (E.fill f) = b := by
  obtain ⟨E,b,_,_,h⟩ := absorber_with_sides tag truth F hs τ hτ andTerm andSpec
  exact ⟨E,b,h⟩

end Density.AritySyntax
