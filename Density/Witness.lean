import Density.Syntax

/-! The concrete choice witness, its size and semantics, and the syntactic
injection used for the upper bound in Theorem D. All formulae use only the
constructors of the sampling model. -/
namespace Density.Witness
open Density Formula

/-- The indices refer to the context outside the new universal quantifier. -/
def outgoingTest (p q : Nat) : Formula :=
  .all (.disj (.neg (.mem (p+1) 0)) (.mem (q+1) 0))

/-- The outer context is [a,Y,A]. -/
def uniqueHit : Formula :=
  .ex (.conj (.mem 0 1) (.conj (.mem 0 2)
    (.all (.disj (.neg (.conj (.mem 0 2) (.mem 0 3))) (outgoingTest 0 1)))))

/-- The outer context is [A]. -/
def overlap : Formula :=
  .ex (.ex (.conj
    (.conj (.mem 1 2) (.conj (.mem 0 2) (.ex (.conj (.mem 0 2) (.mem 0 1)))))
    (.ex (.conj (.mem 2 0) (.neg (.mem 1 0))))))

def consequent : Formula :=
  .ex (.all (.disj (.neg (.conj (.mem 0 2) (.ex (.mem 0 1)))) uniqueHit))

def choiceSentence : Formula := .all (.disj overlap consequent)

theorem uniqueHit_size : uniqueHit.size = 39 := rfl
theorem overlap_size : overlap.size = 39 := rfl
theorem consequent_size : consequent.size = 54 := rfl
theorem choiceSentence_size : choiceSentence.size = 95 := rfl
theorem choiceSentence_closed : choiceSentence.Scoped 0 := by
  simp [choiceSentence, overlap, consequent, uniqueHit, outgoingTest, Formula.Scoped]

section Semantics
variable {α : Type u}

/-- This interpretation applies in an ordinary extensional set model, or in
the extensional quotient of the paper's equality-free presentation. -/
def HasSingletons (R : α → α → Prop) : Prop :=
  ∀ p, ∃ s, ∀ z, R z s ↔ z = p

private def Outgoing (R : α → α → Prop) (p q : α) : Prop :=
  ∀ u, ¬ R p u ∨ R q u

private def OverlapRaw (R : α → α → Prop) (A : α) : Prop :=
  ∃ a b, (R a A ∧ R b A ∧ ∃ z, R z a ∧ R z b) ∧ ∃ u, R a u ∧ ¬ R b u

private def HitRaw (R : α → α → Prop) (a Y : α) : Prop :=
  ∃ x, R x a ∧ R x Y ∧ ∀ y, ¬ (R y a ∧ R y Y) ∨ Outgoing R y x

/-- Any two members of A that have a common element are equal. -/
def DisjointFamily (R : α → α → Prop) (A : α) : Prop :=
  ∀ a b, R a A → R b A → (∃ z, R z a ∧ R z b) → a = b

/-- Y has exactly one element in common with a. -/
def SingleHit (R : α → α → Prop) (a Y : α) : Prop :=
  ∃ x, R x a ∧ R x Y ∧ ∀ y, R y a → R y Y → y = x

/-- Selector formulation of choice for disjoint families, ignoring empty members. -/
def SelectorChoice (R : α → α → Prop) : Prop :=
  ∀ A, DisjointFamily R A → ∃ Y, ∀ a, R a A → (∃ z, R z a) → SingleHit R a Y

private theorem outgoing_iff {R : α → α → Prop} (sing : HasSingletons R)
    (p q : α) : Outgoing R p q ↔ p = q := by
  classical
  constructor
  · intro h
    obtain ⟨s, hs⟩ := sing p
    have hp : R p s := (hs p).2 rfl
    exact ((hs q).1 ((h s).resolve_left (fun hn => hn hp))).symm
  · intro h
    subst q
    intro u
    by_cases hu : R p u
    · exact Or.inr hu
    · exact Or.inl hu

private theorem hit_iff {R : α → α → Prop} (sing : HasSingletons R)
    (a Y : α) : HitRaw R a Y ↔ SingleHit R a Y := by
  classical
  constructor
  · rintro ⟨x, ha, hY, h⟩
    refine ⟨x, ha, hY, ?_⟩
    intro y hya hyY
    exact (outgoing_iff sing y x).1 ((h y).resolve_left (fun hn => hn ⟨hya, hyY⟩))
  · rintro ⟨x, ha, hY, h⟩
    refine ⟨x, ha, hY, ?_⟩
    intro y
    by_cases hy : R y a ∧ R y Y
    · exact Or.inr ((outgoing_iff sing y x).2 (h y hy.1 hy.2))
    · exact Or.inl hy

private theorem overlap_iff {R : α → α → Prop} (sing : HasSingletons R)
    (A : α) : OverlapRaw R A ↔ ¬ DisjointFamily R A := by
  classical
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hz⟩, u, hu, hnu⟩ hd
    exact hnu (hd a b ha hb hz ▸ hu)
  · intro h
    apply Classical.byContradiction
    intro noOverlap
    apply h
    intro a b ha hb hz
    apply Classical.byContradiction
    intro hne
    obtain ⟨s, hs⟩ := sing a
    exact noOverlap ⟨a, b, ⟨ha, hb, hz⟩, s, (hs a).2 rfl,
      fun hbS => hne ((hs b).1 hbS).symm⟩

/-- Decode the actual size-95 syntax, not a named-variable surrogate.
Singletons suffice for both the equality and inequality tests in the formula. -/
theorem eval_choiceSentence_iff {R : α → α → Prop} (sing : HasSingletons R)
    (v : Nat → α) : choiceSentence.eval R v ↔ SelectorChoice R := by
  classical
  change (∀ A, OverlapRaw R A ∨
    ∃ Y, ∀ a, ¬ (R a A ∧ ∃ z, R z a) ∨ HitRaw R a Y) ↔ SelectorChoice R
  constructor
  · intro h A hdis
    obtain ⟨Y, hY⟩ := (h A).resolve_left (fun hov => (overlap_iff sing A).1 hov hdis)
    refine ⟨Y, ?_⟩
    intro a ha hz
    exact (hit_iff sing a Y).1 ((hY a).resolve_left (fun hn => hn ⟨ha, hz⟩))
  · intro h A
    by_cases hd : DisjointFamily R A
    · obtain ⟨Y, hY⟩ := h A hd
      refine Or.inr ⟨Y, ?_⟩
      intro a
      by_cases ha : R a A ∧ ∃ z, R z a
      · exact Or.inr ((hit_iff sing a Y).2 (hY a ha.1 ha.2))
      · exact Or.inl ha
    · exact Or.inl ((overlap_iff sing A).2 hd)
end Semantics

/-- The proof-theoretic interface needed by the conjunction injection. -/
structure ConjunctionRules (Th : Formula → Prop) : Prop where
  introConj : ∀ {p q}, Th p → Th q → Th (.conj p q)
  left : ∀ {p q}, Th (.conj p q) → Th p

def gapMap (s p : Formula) : Formula := .conj s p

theorem gapMap_injective (s : Formula) {p q : Formula}
    (h : gapMap s p = gapMap s q) : p = q :=
  (Formula.conj.inj h).2

theorem gapMap_size (s p : Formula) : (gapMap s p).size = p.size + (s.size + 1) := by
  change s.size + p.size + 1 = p.size + (s.size + 1)
  omega

theorem gapMap_scoped {m : Nat} {s p : Formula} (hs : s.Scoped m) (hp : p.Scoped m) :
    (gapMap s p).Scoped m := ⟨hs, hp⟩

theorem gapMap_lands_in_difference {T U : Formula → Prop}
    (t : ConjunctionRules T) (u : ConjunctionRules U) {s p : Formula}
    (hsU : U s) (hsT : ¬ T s) (hp : U p) : U (gapMap s p) ∧ ¬ T (gapMap s p) :=
  ⟨u.introConj hsU hp, fun h => hsT (t.left h)⟩

/-- An injection sends size-n U-sentences into the size-(n+96) difference as
soon as U proves this choice sentence and T does not. The next step of the
paper uses the asymptotic counting theorem and is not needed for the injection. -/
theorem choice_gap_injection {T U : Formula → Prop} (t : ConjunctionRules T)
    (u : ConjunctionRules U) (hsU : U choiceSentence) (hsT : ¬ T choiceSentence)
    (n : Nat) :
    ∃ F : Formula → Formula,
      (∀ p q, F p = F q → p = q) ∧ ∀ p, p.Scoped 0 → p.size = n → U p →
        (F p).Scoped 0 ∧ (F p).size = n + 96 ∧ U (F p) ∧ ¬ T (F p) := by
  refine ⟨gapMap choiceSentence, fun _ _ => gapMap_injective _, ?_⟩
  intro p hp hn hu
  exact ⟨gapMap_scoped choiceSentence_closed hp,
    by rw [gapMap_size, choiceSentence_size, hn],
    gapMap_lands_in_difference t u hsU hsT hu⟩

end Density.Witness
