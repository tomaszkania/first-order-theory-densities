import Density.Classifier
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Counting identities for the actual classifier, on finite sets of formulae. -/
namespace Density.Rules
open Density Formula
open scoped BigOperators

def indicator (v tag : Label) : ℕ := if v = tag then 1 else 0

/-- Both Boolean constructors taken together count one contribution for each
qualifying child. This identity even holds for the unknown label. -/
theorem and_or_indicator (v w tag : Label) :
    indicator (v.conj w) tag + indicator (v.disj w) tag =
      indicator v tag + indicator w tag := by
  cases v <;> cases w <;> cases tag <;> rfl

/-- The cancellation holds for exact sizes of both subformulae independently.
Summing the displayed result over complementary child sizes gives the two
identical copies of the convolution in (B.2) and (B.3). -/
theorem and_or_fibre_sum (A B : Finset Formula) (q b : ℕ) (tag : Label) :
    (∑ f ∈ A, ∑ g ∈ B,
      (indicator (classify (.conj f g) (q+1) (b+1)) tag +
       indicator (classify (.disj f g) (q+1) (b+1)) tag)) =
    (∑ f ∈ A, indicator (classify f (q+1) b) tag) * B.card +
      A.card * (∑ g ∈ B, indicator (classify g (q+1) b) tag) := by
  simp only [classify, and_or_indicator, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · exact Nat.mul_comm _ _
  · rfl

def signedLit (evenPairs : ℕ) (odd : Bool) (f : Formula) : Formula :=
  match evenPairs with
  | 0 => if odd then .neg f else f
  | k+1 => .neg (.neg (signedLit k odd f))

def quant : Quant → Formula → Formula
  | .univ => .all
  | .exist => .ex

def orientation (incoming : Bool) (j : ℕ) : Formula :=
  if incoming then .mem 0 (j+1) else .mem (j+1) 0

def seed (q : Quant) (incoming : Bool) (j k : ℕ) (odd : Bool) : Formula :=
  quant q (signedLit k odd (orientation incoming j))

/-- De Bruijn j+1 must exist outside the new binder. -/
theorem seed_scope (op : Quant) (inc : Bool) (j k : ℕ) (odd : Bool) (m : ℕ) :
    (seed op inc j k odd).Scoped m ↔ j < m := by
  have aux {f : Formula} {d : ℕ} :
      (signedLit k odd f).Scoped d ↔ f.Scoped d := by
    induction k with
    | zero => cases odd <;> rfl
    | succ k ih => exact ih
  cases op <;> cases inc <;>
    simp [seed,quant, Formula.Scoped, aux, orientation]

theorem seed_size (op : Quant) (inc : Bool) (j k : ℕ) (odd : Bool) :
    (seed op inc j k odd).size = j+5+2*k+(if odd then 1 else 0) := by
  have aux {f : Formula} : (signedLit k odd f).size =
      f.size + 2*k + (if odd then 1 else 0) := by
    induction k with
    | zero => cases odd <;> simp [signedLit, Formula.size]
    | succ k ih => simp only [signedLit, Formula.size, ih]; omega
  cases op <;> cases inc <;> simp [seed,quant,orientation,Formula.size,aux] <;> omega

private theorem literal_pairs (k : ℕ) (odd : Bool) (f : Formula) (op : Quant) (s : Bool) :
    literal? (signedLit k odd f) op s = literal? f op (if odd then !s else s) := by
  induction k with
  | zero => cases odd <;> rfl
  | succ k ih => simpa only [signedLit, literal?, Bool.not_not] using ih

/-- For a fixed free index and negation chain, count both orientations and
both quantifiers. Even chains have one true and two false possibilities;
odd chains have two true and one false. The formula is evaluated by the
actual classifier, including at quantifier budget one. -/
theorem seed_classes (j k q b : ℕ) (odd : Bool) :
    let val := fun op inc => classify (seed op inc j k odd) (q+1) (b+1)
    let count := fun tag => indicator (val .univ true) tag + indicator (val .univ false) tag +
      indicator (val .exist true) tag + indicator (val .exist false) tag
    count .yes = (if odd then 2 else 1) ∧ count .no = (if odd then 1 else 2) := by
  cases odd <;> simp only [seed, quant, classify, literal_pairs] <;> constructor <;> rfl

theorem diagonal_seed (i q b : ℕ) :
    classify (.mem i i) (q+1) (b+1) = .no ∧ Formula.size (.mem i i) = 2*i+3 := by
  simp [classify,Formula.size]; omega


private theorem geom {z : ℝ} (hz : z < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, z^j = (1-z^m)/(1-z) := by
  apply (eq_div_iff (ne_of_gt (sub_pos.mpr hz))).2
  linarith only [geom_sum_mul z m]

/-- Generating series of the diagonal seeds in the false class. -/
theorem diagonal_series {z : ℝ} (hz : 0 ≤ z) (h1 : z < 1) (m : ℕ) :
    (∑ j ∈ Finset.range m, z^(Formula.size (.mem j j))) =
      z^3*(1-z^(2*m))/(1-z^2) := by
  have h2 : z^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 1+z by linarith)]
  calc
    _ = (∑ j ∈ Finset.range m, (z^2)^j) * z^3 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [← pow_mul, ← pow_add, (diagonal_seed j 0 0).2]
    _ = _ := by rw [geom h2, ← pow_mul]; ring

/-- The common even-chain series of the quantified literal seeds. -/
theorem even_seed_series {z : ℝ} (hz : 0 ≤ z) (h1 : z < 1) (m : ℕ) :
    HasSum (fun k : ℕ => ∑ j ∈ Finset.range m, z^(j+5+2*k))
      (z^5*(1-z^m)/((1-z)*(1-z^2))) := by
  have h2 : z^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 1+z by linarith)]
  have h := (hasSum_geometric_of_lt_one (sq_nonneg z) h2).mul_left
    ((∑ j ∈ Finset.range m, z^j) * z^5)
  convert h.congr_fun (g := fun k : ℕ => ∑ j ∈ Finset.range m, z^(j+5+2*k)) (by
    intro k
    simp only [← pow_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [pow_add]) using 1
  rw [geom h1]
  simp [div_eq_mul_inv]; ring

def seedCount (tag : Label) (j k q b : ℕ) (odd : Bool) : ℕ :=
  let val := fun op inc => classify (seed op inc j k odd) (q+1) (b+1)
  indicator (val .univ true) tag + indicator (val .univ false) tag +
    indicator (val .exist true) tag + indicator (val .exist false) tag

noncomputable def seedWeight (tag : Label) (z : ℝ) (j k q b : ℕ) : ℝ :=
  (seedCount tag j k q b false : ℝ)*z^(j+5+2*k) +
    (seedCount tag j k q b true : ℝ)*z^(j+5+2*k+1)

/-- The exact true and false seed series at every interior resource pair. -/
theorem true_false_seed_series {z : ℝ} (hz : 0 ≤ z) (h1 : z < 1) (q b m : ℕ) :
    let e := z^5*(1-z^m)/((1-z)*(1-z^2))
    HasSum (fun k : ℕ => ∑ j ∈ Finset.range m, seedWeight .yes z j k q b) ((1+2*z)*e) ∧
    HasSum (fun k : ℕ => ∑ j ∈ Finset.range m, seedWeight .no z j k q b) ((2+z)*e) := by
  dsimp only
  have evenT (j k) : seedCount .yes j k q b false = 1 := (seed_classes j k q b false).1
  have oddT (j k) : seedCount .yes j k q b true = 2 := (seed_classes j k q b true).1
  have evenF (j k) : seedCount .no j k q b false = 2 := (seed_classes j k q b false).2
  have oddF (j k) : seedCount .no j k q b true = 1 := (seed_classes j k q b true).2
  constructor
  · apply ((even_seed_series hz h1 m).mul_left (1+2*z)).congr_fun
    intro k
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [seedWeight,evenT,oddT,pow_succ]
    push_cast
    ring
  · apply ((even_seed_series hz h1 m).mul_left (2+z)).congr_fun
    intro k
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [seedWeight,evenF,oddF,pow_succ]
    push_cast
    ring

end Density.Rules
