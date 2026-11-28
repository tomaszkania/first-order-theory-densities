import Density.Cylinders
import Density.TreeMass
import Density.Gap

/-!
# Closed formulae of exactly the specified size

Here the sample spaces are actual finite sets of de Bruijn sentences (the
first sample is size four). They are all nonempty. We quotient formulae
by agreement in all interpretations and assignments, then specialise the
uniform limit theorem to the verified syntax and absorbing contexts.
-/

open Filter Topology
open Density.Empirical Density.TreeMass Density.RealLimits

namespace Density.Sentences

noncomputable def sentences (n : ℕ) : Finset Formula := Gap.sentences (n+4)

theorem mem_sentences (n : ℕ) (f : Formula) :
    f ∈ sentences n ↔ f.Scoped 0 ∧ f.size = n+4 := Gap.mem_sentences

private def pad : ℕ → Formula
  | 0 => .all (.mem 0 0)
  | n+1 => .neg (pad n)

private theorem pad_ok (n : ℕ) : (pad n).Scoped 0 ∧ (pad n).size = n+4 := by
  induction n with
  | zero => simp [pad, Formula.Scoped, Formula.size]
  | succ n ih => simpa [pad, Formula.Scoped, Formula.size] using ih

theorem sentences_nonempty (n : ℕ) : (sentences n).Nonempty :=
  ⟨pad n,(mem_sentences n _).2 (pad_ok n)⟩

theorem sentences_escape (f : Formula) : ∀ᶠ n in atTop, f ∉ sentences n := by
  filter_upwards [eventually_gt_atTop f.size] with n hn
  intro hf
  have := ((mem_sentences n f).1 hf).2
  omega

def meaning : Setoid Formula where
  r f g := ∀ (α : Type) (R : α → α → Prop) (v : ℕ → α), f.eval R v ↔ g.eval R v
  iseqv := ⟨fun _ _ _ _ => Iff.rfl, fun h α R v => (h α R v).symm,
    fun h₁ h₂ α R v => (h₁ α R v).trans (h₂ α R v)⟩

abbrev Meaning := Quotient meaning

def denote (f : Formula) : Meaning := Quotient.mk meaning f
def label (c : Terminal falseFrame) : Meaning := denote (c.fill falseSentence)
def cyl (c : Terminal falseFrame) : Set Formula := {f | c.accepts f}

theorem label_agrees (c : Terminal falseFrame) (f : Formula) (hf : f ∈ cyl c) :
    denote f = label c := by
  obtain ⟨g,rfl⟩ := hf
  apply Quotient.sound (s := meaning)
  intro α R v
  exact terminal_absorbs (falseFrame_absorbs R) c g falseSentence v

theorem supporting_label (σ : Formula) : label (supportPath σ) = denote σ := by
  apply Quotient.sound (s := meaning)
  intro α R v
  exact supportPath_equivalent R σ falseSentence v

/-- Concrete sentences and semantic classes. The remaining inputs encode a
one-to-one indexing of admissible terminal contexts, their balanced branch
weights, and the fixed-cylinder counting limits. There is no convergence or
disjointness hypothesis on the events of semantic classes. -/
theorem sentence_law (ctxt : ℕ → Terminal falseFrame) (injective : Function.Injective ctxt)
    (e : ℕ ≃ Stopped) (q : Edges) (δ : ℝ) (hpos : 0 < δ) (hone : δ ≤ 1)
    (hq : ∀ k x i, 0 ≤ q k x i) (row : ∀ k x, HasSum (q k x) (1-δ))
    (single : ∀ i, Tendsto (fun n => freq (sentences n) (· ∈ cyl (ctxt i)))
      atTop (𝓝 (stopWeight q δ (e i)))) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ A : Meaning → Bool,
      |freq (sentences n) (fun f => A (denote f)) -
        classMass (stopWeight q δ ∘ e) (label ∘ ctxt) A| < ε := by
  apply absorption_convergence sentences sentences_nonempty sentences_escape e q δ
    hpos hone hq row (fun i => cyl (ctxt i)) denote (label ∘ ctxt)
    (fun i => label_agrees (ctxt i)) _ single
  intro i j hij f hf g hg
  exact cylinder_intersection_subsingleton _ _ (fun h => hij (injective h))
    hf.1 hf.2 hg.1 hg.2

def nextLevel (m : ℕ) : Frame → ℕ
  | .all | .ex => m+1
  | _ => m

def frameGood (m : ℕ) : Frame → Prop
  | .conjL g | .conjR g | .disjL g | .disjR g => g.Scoped m
  | _ => True

private theorem frame_scope (m : ℕ) (a : Frame) (h : frameGood m a) (f : Formula) :
    (a.fill f).Scoped m ↔ f.Scoped (nextLevel m a) := by
  cases a <;> simp_all [frameGood, Frame.fill, Formula.Scoped, nextLevel]

def holeLevel (m : ℕ) : Terminal falseFrame → ℕ
  | .stop => m
  | .more a _ t => holeLevel (nextLevel m a) t

def admissible (m : ℕ) : Terminal falseFrame → Prop
  | .stop => True
  | .more a _ t => frameGood m a ∧ admissible (nextLevel m a) t

theorem terminal_scope (c : Terminal falseFrame) (m : ℕ) (h : admissible m c) (f : Formula) :
    (c.fill f).Scoped m ↔ f.Scoped (holeLevel m c) := by
  induction c generalizing m with
  | stop => simp [Terminal.fill, falseFrame, Frame.fill, Formula.Scoped, falseSentence, holeLevel]
  | more a _ t ih =>
    exact (frame_scope m a h.1 (t.fill f)).trans (ih _ h.2)

noncomputable def openForms (m n : ℕ) : Finset Formula :=
  slice (Gap.cover n) (fun f => f.Scoped m ∧ f.size = n)

theorem mem_openForms (m n : ℕ) (f : Formula) :
    f ∈ openForms m n ↔ f.Scoped m ∧ f.size = n :=
  ⟨fun h => (mem_slice.mp h).2, fun h => mem_slice.mpr ⟨Gap.mem_cover_of_size_le h.2.le, h⟩⟩

theorem openForms_zero (n : ℕ) : openForms 0 n = Gap.sentences n := by
  ext f; rw [mem_openForms, Gap.mem_sentences]

theorem cylinder_size_slice (c : Terminal falseFrame) (h : admissible 0 c) (n : ℕ) :
    slice (Gap.sentences (n+c.cost)) (· ∈ cyl c) =
      (openForms (holeLevel 0 c) n).image c.fill := by
  ext f; rw [mem_slice, Gap.mem_sentences, Finset.mem_image]
  constructor
  · rintro ⟨⟨sc, sz⟩, g, rfl⟩
    exact ⟨g, (mem_openForms _ _ _).2 ⟨(terminal_scope _ _ h _).1 sc,
      Nat.add_right_cancel ((terminal_size c g).symm.trans sz)⟩, rfl⟩
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨sc,sz⟩ := (mem_openForms _ _ _).1 hg
    exact ⟨⟨(terminal_scope _ _ h _).2 sc, by rw [terminal_size, sz]⟩, g, rfl⟩

noncomputable def openCount (m n : ℕ) : ℝ := (openForms m n).card

/-- The existence of the individual cylinder limits follows from the
enumerative estimate on m-open formulas in Proposition 2.1. -/
theorem one_cylinder_limit (c : Terminal falseFrame) (ok : admissible 0 c)
    (ρ : ℝ) (hr : 0 < ρ) (a : ℕ → ℝ) (h0 : a 0 ≠ 0)
    (count : ∀ m, Tendsto (Ratio.amplitude ρ (openCount m)) atTop (𝓝 (a m))) :
    Tendsto (fun n => freq (sentences n) (· ∈ cyl c)) atTop (𝓝 ((a (holeLevel 0 c)/a 0)*ρ^c.cost)) := by
  have shift := Ratio.fixed_shift c.cost hr h0 (count (holeLevel 0 c)) (count 0)
  let F := fun n => freq (Gap.sentences n) (· ∈ cyl c)
  have shifted : Tendsto (fun n => F (n+c.cost)) atTop (𝓝 ((a (holeLevel 0 c)/a 0)*ρ^c.cost)) := by
    convert shift using 1
    funext n
    simp [F, freq, cylinder_size_slice c ok, openCount, openForms_zero,
      Finset.card_image_of_injective _ (terminal_injective c)]
  exact (tendsto_add_atTop_iff_nat (f := F) 4).2 ((tendsto_add_atTop_iff_nat c.cost).1 shifted)

/-- Numerical-basis version with open-formula coefficient asymptotics as
input instead of the limiting density of each cylinder. The weight identity
identifies a product of branch probabilities with its telescoped value. -/
theorem sentence_law_of_counts (ctxt : ℕ → Terminal falseFrame) (injective : Function.Injective ctxt)
    (ok : ∀ i, admissible 0 (ctxt i))
    (e : ℕ ≃ Stopped) (q : Edges) (δ : ℝ) (hpos : 0 < δ) (hone : δ ≤ 1)
    (hq : ∀ k x i, 0 ≤ q k x i) (row : ∀ k x, HasSum (q k x) (1-δ))
    (ρ : ℝ) (hr : 0 < ρ) (a : ℕ → ℝ) (h0 : a 0 ≠ 0)
    (count : ∀ m, Tendsto (Ratio.amplitude ρ (openCount m)) atTop (𝓝 (a m)))
    (product_id : ∀ i, stopWeight q δ (e i) = (a (holeLevel 0 (ctxt i)) / a 0) * ρ^(ctxt i).cost) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ A : Meaning → Bool,
      |freq (sentences n) (fun f => A (denote f)) -
        classMass (stopWeight q δ ∘ e) (label ∘ ctxt) A| < ε := by
  apply sentence_law ctxt injective e q δ hpos hone hq row
  intro i
  rw [product_id i]
  exact one_cylinder_limit _ (ok i) ρ hr a h0 count

/-- A syntactic context for a sentence witnesses strict increase between
two nested theorem sets as soon as that one context has positive weight. -/
theorem strict_theory_mass (ctxt : ℕ → Terminal falseFrame) {w : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (T U : Meaning → Bool)
    (extends_ : ∀ b, T b = true → U b = true) (σ : Formula)
    (old : T (denote σ) = false) (new : U (denote σ) = true)
    (support : ∃ i, ctxt i = supportPath σ ∧ 0 < w i) :
    classMass w (label ∘ ctxt) T < classMass w (label ∘ ctxt) U := by
  obtain ⟨i,hi,hpos⟩ := support
  apply strict_inclusion hw hs (label ∘ ctxt) T U extends_ i hpos <;>
    simpa [Function.comp_apply, hi, supporting_label] using (by first | exact old | exact new)

/-- Extensional sets of syntax descend to (possibly undecidable) events on
semantic classes. Classical decidability is used only to *describe* the
event, not to test theoremhood algorithmically. -/
noncomputable def eventOf (T : Formula → Prop)
    (stable : ∀ f g, meaning.r f g → (T f ↔ T g)) : Meaning → Bool := by
  classical
  exact Quotient.lift (fun f => decide (T f)) (fun f g h => by simp [propext (stable f g h)])

theorem eventOf_denote (T : Formula → Prop)
    (stable : ∀ f g, meaning.r f g → (T f ↔ T g)) (f : Formula) :
    eventOf T stable (denote f) = true ↔ T f := by
  classical exact decide_eq_true_iff

/-- The endpoint assertion of Theorem B for every set of sentences closed
under logical equivalence, using the same concrete numerator and
denominator as in the upper-density-ratio argument. -/
theorem theorem_density_exists (M : (Meaning → Bool) → ℝ)
    (law : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ A : Meaning → Bool,
      |freq (sentences n) (fun f => A (denote f)) - M A| < ε)
    (T : Formula → Prop) (stable : ∀ f g, meaning.r f g → (T f ↔ T g)) :
    Tendsto (fun n => Gap.theoremCount T n / Gap.totalCount n) atTop (𝓝 (M (eventOf T stable))) := by
  apply (tendsto_add_atTop_iff_nat 4).1
  have ht := tendsto_event (nu := fun n A => freq (sentences n) (fun f => A (denote f)))
    law (eventOf T stable)
  have eqn (n : ℕ) :
      slice (sentences n) (fun f => eventOf T stable (denote f) = true) = Gap.theorems T (n+4) := by
    classical
    ext f; simp [Gap.theorems, eventOf_denote, sentences]
  simp only [freq, eqn] at ht
  exact ht

end Density.Sentences
