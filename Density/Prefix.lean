import Density.Classifier

/-! The information order and the prefix condition used by the ratio lemma.
A quantifier word is represented verbatim as a list rather than a set of
quantifiers; repeated quantifiers and the empty word are allowed. -/
namespace Density

/-- The smaller budget may forget a label but cannot reverse a definite one. -/
def Label.Below (a b : Label) : Prop := a = .unknown ∨ a = b

private theorem neg_mono {a b : Label} (h : a.Below b) : a.neg.Below b.neg := by
  cases a <;> cases b <;> simp_all [Label.Below, Label.neg]

private theorem conj_mono {a b c d : Label} (h : a.Below c) (k : b.Below d) :
    (a.conj b).Below (c.conj d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [Label.Below, Label.conj]

private theorem disj_mono {a b c d : Label} (h : a.Below c) (k : b.Below d) :
    (a.disj b).Below (c.disj d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [Label.Below, Label.disj]

private theorem useLiteral_mono (lit : Option Label) {a b : Label} (h : a.Below b) :
    (lit.getD a).Below (lit.getD b) := by
  cases lit with
  | some l => exact Or.inr rfl
  | none => exact h

/-- Enlarging either resource preserves every definite classification. -/
theorem classify_mono (f : Formula) (q b q' b' : Nat)
    (hq : q ≤ q') (hb : b ≤ b') :
    (classify f q b).Below (classify f q' b') := by
  induction f generalizing q b q' b' with
  | mem i j =>
    cases q <;> cases b <;> cases q' <;> cases b' <;>
      first | exact Or.inl rfl | exact Or.inr rfl | omega
  | neg f ih =>
    cases q <;> cases b <;> cases q' <;> cases b' <;>
      first | exact Or.inl rfl | omega |
        exact neg_mono (ih _ _ _ _ hq (Nat.le_of_succ_le_succ hb))
  | conj f g ihf ihg =>
    cases q <;> cases b <;> cases q' <;> cases b' <;>
      first | exact Or.inl rfl | omega |
        exact conj_mono (ihf _ _ _ _ hq (Nat.le_of_succ_le_succ hb))
          (ihg _ _ _ _ hq (Nat.le_of_succ_le_succ hb))
  | disj f g ihf ihg =>
    cases q <;> cases b <;> cases q' <;> cases b' <;>
      first | exact Or.inl rfl | omega |
        exact disj_mono (ihf _ _ _ _ hq (Nat.le_of_succ_le_succ hb))
          (ihg _ _ _ _ hq (Nat.le_of_succ_le_succ hb))
  | all f ih =>
    cases q <;> cases b <;> cases q' <;> cases b' <;>
      first | exact Or.inl rfl | omega |
        exact useLiteral_mono (literal? f .univ false)
          (ih _ _ _ _ (Nat.le_of_succ_le_succ hq) hb)
  | ex f ih =>
    cases q <;> cases b <;> cases q' <;> cases b' <;>
      first | exact Or.inl rfl | omega |
        exact useLiteral_mono (literal? f .exist false)
          (ih _ _ _ _ (Nat.le_of_succ_le_succ hq) hb)

theorem smaller_unknown {f : Formula} {q b q' b' : Nat}
    (hq : q ≤ q') (hb : b ≤ b') (h : classify f q' b' = .unknown) :
    classify f q b = .unknown := by
  rcases classify_mono f q b q' b' hq hb with h' | h'
  · exact h'
  · exact h'.trans h

private theorem literal_closed (f : Formula) (hf : f.Scoped 0) (op : Quant) (s : Bool) :
    literal? f op s = none := by
  induction f generalizing s with
  | mem i j => exact False.elim (Nat.not_lt_zero i hf.1)
  | neg f ih => exact ih hf (!s)
  | conj | disj | all | ex => rfl

/-- A word of quantifiers wrapped around the negation of a formula. -/
def prefixNeg : List Quant → Formula → Formula
  | [], f => .neg f
  | .univ :: rest, f => .all (prefixNeg rest f)
  | .exist :: rest, f => .ex (prefixNeg rest f)

private theorem literal_prefix (w : List Quant) (f : Formula) (hf : f.Scoped 0)
    (op : Quant) : literal? (prefixNeg w f) op false = none := by
  cases w with
  | nil => exact literal_closed f hf op true
  | cons q w => cases q <;> rfl

/-- A closed unknown input stays unknown after negation and any word of
quantifiers. This is the classifier hypothesis in the relative-density lemma. -/
theorem prefixNeg_unknown (w : List Quant) (f : Formula) (hf : f.Scoped 0)
    (q b : Nat) (h : classify f q b = .unknown) :
    classify (prefixNeg w f) q b = .unknown := by
  induction w generalizing q b with
  | nil =>
    cases q <;> cases b <;> try rfl
    rename_i q b
    have h' := smaller_unknown (f := f) (Nat.le_refl (q+1)) (Nat.le_succ b) h
    simp only [prefixNeg, classify, h', Label.neg]
  | cons op w ih =>
    cases q <;> cases b <;> try (cases op <;> rfl)
    rename_i q b
    have child := ih q (b+1) (smaller_unknown (Nat.le_succ q) (Nat.le_refl (b+1)) h)
    cases op <;> simp only [prefixNeg, classify, literal_prefix w f hf, Option.getD, child]

end Density
