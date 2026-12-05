import Density.LiteralFibre
import Density.Gap

/-! Coefficient recurrences on the actual exact-size sets of well-scoped syntax.
The root partition is an equivalence, so no disjointness or completeness of
syntactic enumeration is assumed. -/
namespace Density.FiniteCounts
open Density Formula Rules Finset
open scoped BigOperators

noncomputable def fibre (m n : ℕ) : Finset Formula := by
  classical exact (Gap.cover n).filter (fun f => f.Scoped m ∧ f.size = n)

@[simp] theorem mem_fibre {m n : ℕ} {f : Formula} :
    f ∈ fibre m n ↔ f.Scoped m ∧ f.size = n := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · exact fun h => Finset.mem_filter.mpr ⟨Gap.mem_cover_of_size_le h.2.le,h⟩

def atoms (m k : ℕ) := ((range m) ×ˢ (range m)).filter (fun p => p.1+p.2+3=k)

noncomputable def pairs (m k : ℕ) : Finset (Formula × Formula) := by
  classical
  exact ((Gap.cover k) ×ˢ (Gap.cover k)).filter (fun p => p.1.Scoped m ∧ p.2.Scoped m ∧ p.1.size+p.2.size=k)

@[simp] theorem mem_pairs {m k : ℕ} {f g : Formula} :
    (f,g) ∈ pairs m k ↔ f.Scoped m ∧ g.Scoped m ∧ f.size+g.size=k := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,h⟩
    · exact Gap.mem_cover_of_size_le (by dsimp; omega)
    · exact Gap.mem_cover_of_size_le (by dsimp; omega)

private abbrev Root := (ℕ × ℕ) ⊕ Formula ⊕ Formula ⊕ Formula ⊕
      (Formula × Formula) ⊕ (Formula × Formula)

private def parse : Formula → Root
  | .mem i j => .inl (i,j)
  | .neg f => .inr (.inl f)
  | .all f => .inr (.inr (.inl f))
  | .ex f => .inr (.inr (.inr (.inl f)))
  | .conj f g => .inr (.inr (.inr (.inr (.inl (f,g)))))
  | .disj f g => .inr (.inr (.inr (.inr (.inr (f,g)))))

private def assemble : Root → Formula
  | .inl (i,j) => .mem i j
  | .inr (.inl f) => .neg f
  | .inr (.inr (.inl f)) => .all f
  | .inr (.inr (.inr (.inl f))) => .ex f
  | .inr (.inr (.inr (.inr (.inl (f,g))))) => .conj f g
  | .inr (.inr (.inr (.inr (.inr (f,g))))) => .disj f g

private def rootEquiv : Root ≃ Formula where
  toFun := assemble
  invFun := parse
  right_inv := by intro f; cases f <;> rfl
  left_inv := by
    rintro (p | f | f | f | p | p) <;> rfl

private noncomputable def roots (m n : ℕ) :=
  (atoms m (n+1)).disjSum ((fibre m n).disjSum ((fibre (m+1) n).disjSum
    ((fibre (m+1) n).disjSum ((pairs m n).disjSum (pairs m n)))))

private theorem fibre_root (m n : ℕ) :
    fibre m (n+1) = (roots m n).map rootEquiv.toEmbedding := by
  ext f
  rw [Finset.mem_map_equiv]
  cases f <;> simp [roots, atoms, rootEquiv, parse, Formula.Scoped, Formula.size,
    and_assoc]

private theorem root_sum (m n : ℕ) (w : Formula → ℕ) :
    ∑ f ∈ fibre m (n+1), w f =
      (∑ p ∈ atoms m (n+1), w (.mem p.1 p.2)) +
      (∑ f ∈ fibre m n, w (.neg f)) +
      (∑ f ∈ fibre (m+1) n, (w (.all f) + w (.ex f))) +
      ∑ p ∈ pairs m n, (w (.conj p.1 p.2) + w (.disj p.1 p.2)) := by
  rw [fibre_root, Finset.sum_map]
  simp only [roots, Finset.sum_disjSum, Finset.sum_add_distrib]
  simp [rootEquiv, assemble, Nat.add_assoc]

theorem convolution (m n : ℕ) (w : Formula → Formula → ℕ) :
    (∑ p ∈ pairs m n, w p.1 p.2) =
    ∑ k ∈ range (n+1), ∑ f ∈ fibre m k, ∑ g ∈ fibre m (n-k), w f g := by
  have into : ∀ p ∈ pairs m n, p.1.size ∈ range (n+1) := by
    rintro ⟨f,g⟩ hp
    obtain ⟨_,_,hs⟩ := mem_pairs.mp hp
    exact Finset.mem_range.mpr (by dsimp; omega)
  rw [← Finset.sum_fiberwise_of_maps_to (g:=fun p : Formula × Formula => p.1.size)
    into (fun p => w p.1 p.2)]
  apply Finset.sum_congr rfl
  intro k hk
  have bounds := Finset.mem_range.mp hk
  have split : (pairs m n).filter (fun p => p.1.size = k) =
      ((fibre m k) ×ˢ (fibre m (n-k))) := by
    ext ⟨f,g⟩
    simp only [Finset.mem_filter,mem_pairs, Finset.mem_product, mem_fibre]
    constructor <;> rintro ⟨h,j⟩
    · exact ⟨⟨h.1,j⟩,⟨h.2.1,by omega⟩⟩
    · exact ⟨⟨h.1,j.1,by omega⟩,h.2⟩
  rw [split, Finset.sum_product]

/-- The unlabelled size recursion: atoms, negation, the two quantifiers at the
next depth, and the two binary connectives as a Cauchy product. -/
theorem card_succ (m n : ℕ) :
    ((fibre m (n+1)).card : ℝ) = (atoms m (n+1)).card + (fibre m n).card +
      2*(fibre (m+1) n).card +
      2*∑ k ∈ range (n+1), ((fibre m k).card : ℝ) * (fibre m (n-k)).card := by
  have h := root_sum m n (fun _ => 1)
  have c := convolution m n (fun _ _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h c
  have e : (fibre m (n+1)).card = (atoms m (n+1)).card + (fibre m n).card +
      2*(fibre (m+1) n).card +
      2*∑ k ∈ range (n+1), (fibre m k).card * (fibre m (n-k)).card := by
    rw [h, ← c]; ring
  rw [e]; push_cast; ring

/-- Numerical size coefficients of the labelled sets, equivalently their
cardinalities (via card_filter below). The logical relation is not used. -/
noncomputable def count (m n q b : ℕ) (tag : Label) : ℕ :=
  ∑ f ∈ fibre m n, indicator (classify f q b) tag

theorem count_eq_card (m n q b : ℕ) (tag : Label) :
    count m n q b tag = ((fibre m n).filter (fun f => classify f q b = tag)).card := by
  simp only [count, Finset.card_filter, Rules.indicator]

private theorem literal_child_unknown (f : Formula) (op : Quant) (s : Bool)
    (l : Label) (hl : literal? f op s = some l) (q b : ℕ) :
    classify f q b = .unknown := by
  induction f generalizing s q b with
  | mem i j =>
    cases i <;> cases j <;> simp only [literal?] at hl <;> try contradiction
    all_goals cases q <;> cases b <;> simp [classify]
  | neg f ih =>
    cases q <;> cases b <;> try rfl
    simp only [classify, ih (!s) hl, Label.neg]
  | conj | disj | all | ex => contradiction

def litWeight (f : Formula) (tag : Label) :=
  indicator ((literal? f .univ false).getD .unknown) tag +
  indicator ((literal? f .exist false).getD .unknown) tag

private theorem quant_piece (f : Formula) (op : Quant) (q b : ℕ) (tag : Label)
    (ht : tag ≠ .unknown) :
    indicator ((literal? f op false).getD (classify f q b)) tag =
    indicator ((literal? f op false).getD .unknown) tag + indicator (classify f q b) tag := by
  cases hh : literal? f op false with
  | none => simp [indicator,Ne.symm ht]
  | some l => simp [indicator, literal_child_unknown f op false l hh q b, Ne.symm ht]

private theorem quant_sum (m n q b : ℕ) (tag : Label) (ht : tag ≠ .unknown) :
    (∑ f ∈ fibre (m+1) n, (indicator (classify (.all f) (q+1) (b+1)) tag +
      indicator (classify (.ex f) (q+1) (b+1)) tag)) =
    (∑ f ∈ fibre (m+1) n, litWeight f tag) + 2 * count (m+1) n q (b+1) tag := by
  simp only [classify, quant_piece _ _ _ _ _ ht, litWeight, count, Finset.sum_add_distrib]
  omega

private theorem neg_piece (v tag : Label) :
    indicator v.neg tag = indicator v tag.neg := by cases v <;> cases tag <;> rfl

private theorem binary_sum (m n q b : ℕ) (tag : Label) :
    (∑ p ∈ pairs m n, (indicator (classify (.conj p.1 p.2) (q+1) (b+1)) tag +
      indicator (classify (.disj p.1 p.2) (q+1) (b+1)) tag)) =
    2 * ∑ k ∈ range (n+1), (fibre m k).card * count m (n-k) (q+1) b tag := by
  rw [convolution m n (fun f g => indicator (classify (.conj f g) (q+1) (b+1)) tag +
      indicator (classify (.disj f g) (q+1) (b+1)) tag)]
  simp_rw [and_or_fibre_sum]
  rw [Finset.sum_add_distrib]
  let h := fun k => (fibre m k).card * count m (n-k) (q+1) b tag
  have rev : (∑ k ∈ range (n+1), count m k (q+1) b tag * (fibre m (n-k)).card) =
      ∑ k ∈ range (n+1), h k := by
    rw [← Finset.sum_range_reflect h (n+1)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have ek : n-(n-k)=k := by omega
    simp [h,ek,Nat.mul_comm]
  change (∑ k ∈ range (n+1), count m k (q+1) b tag * (fibre m (n-k)).card) +
    (∑ k ∈ range (n+1), h k) = 2 * (∑ k ∈ range (n+1), h k)
  rw [rev]
  omega

/-- Exact finite recurrence for either definite label. The first two sums are
the diagonal-atom and quantified-literal seeds; the remaining three summands
are the generic quantifier, negation, and complementary-size convolution. -/
theorem count_succ (m n q b : ℕ) (tag : Label) (ht : tag ≠ .unknown) :
    count m (n+1) (q+1) (b+1) tag =
      (∑ p ∈ atoms m (n+1), indicator (if p.1=p.2 then .no else .unknown) tag) +
      (∑ f ∈ fibre (m+1) n, litWeight f tag) + 2 * count (m+1) n q (b+1) tag +
      count m n (q+1) b tag.neg +
      2 * ∑ k ∈ range (n+1), (fibre m k).card * count m (n-k) (q+1) b tag := by
  rw [count, root_sum]
  rw [quant_sum _ _ _ _ _ ht, binary_sum]
  simp only [classify, neg_piece, count]
  omega

/-- Coefficient of the diagonal-atom series: sum of z^(2i+3) for i<m. -/
def diag (m n : ℕ) := ((range m).filter (fun i => 2*i+3=n)).card

private theorem atom_yes (m n : ℕ) :
    (∑ p ∈ atoms m n, indicator (if p.1=p.2 then .no else .unknown) .yes) = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  by_cases h : p.1=p.2 <;> simp [h,indicator]

private theorem atom_no (m n : ℕ) :
    (∑ p ∈ atoms m n, indicator (if p.1=p.2 then .no else .unknown) .no) = diag m n := by
  classical
  have ei (p : ℕ × ℕ) : indicator (if p.1=p.2 then .no else .unknown) .no =
      (if p.1=p.2 then 1 else 0) := by
    by_cases h : p.1=p.2 <;> simp [h,indicator]
  simp only [ei,Finset.sum_boole,Nat.cast_id,diag]
  let t := (range m).filter (fun i => 2*i+3=n)
  have de : ((atoms m n).filter (fun p => p.1=p.2)) = t.image (fun i => (i,i)) := by
    ext ⟨i,j⟩
    change ((i,j) ∈ (atoms m n).filter _ ↔ (i,j) ∈ t.image _)
    simp only [Finset.mem_filter,atoms, Finset.mem_product, Finset.mem_range,
      t,Finset.mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hi,hj⟩,hn⟩,ij⟩
      exact ⟨i,⟨hi,by omega⟩,rfl,ij⟩
    · rintro ⟨k,⟨hk,he⟩,rfl,rfl⟩
      exact ⟨⟨⟨hk,hk⟩,by omega⟩,rfl⟩
  rw [de,Finset.card_image_of_injective]
  exact fun _ _ e => congrArg Prod.fst e

/-- Size zero and the resource cutoffs give no definite formulae. -/
theorem count_zero_size (m q b : ℕ) (tag : Label) : count m 0 q b tag = 0 := by
  have e : fibre m 0 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro f h
    have hsize := (mem_fibre.mp h).2
    cases f <;> simp [Formula.size] at hsize
  simp [count,e]

theorem count_quant_cutoff (m n b : ℕ) (tag : Label) (ht : tag ≠ .unknown) :
    count m n 0 b tag = 0 := by
  apply Finset.sum_eq_zero
  intro f _
  cases f <;> cases b <;> simp [classify,indicator,Ne.symm ht]

theorem count_bool_cutoff (m n q : ℕ) (tag : Label) (ht : tag ≠ .unknown) :
    count m n q 0 tag = 0 := by
  apply Finset.sum_eq_zero
  intro f _
  cases f <;> cases q <;> simp [classify,indicator,Ne.symm ht]

/-- The true coefficient recurrence (B.2) at degree n+1, for the actual
size fibres. Boolean resource zero denotes the paper's budget -1. -/
theorem true_coeff (m n q b : ℕ) :
    count m (n+1) (q+1) (b+1) .yes =
      (LiteralFibre.eCoeff m (n+1) + 2*LiteralFibre.eCoeff m n) +
      2*count (m+1) n q (b+1) .yes + count m n (q+1) b .no +
      2*∑ k ∈ range (n+1), (fibre m k).card * count m (n-k) (q+1) b .yes := by
  have hs : (∑ f ∈ fibre (m+1) n, litWeight f .yes) = _ :=
    LiteralFibre.yes_fibre _ m n (fun _ => mem_fibre)
  rw [count_succ _ _ _ _ _ (by decide),atom_yes,hs,zero_add]
  rfl

/-- The false coefficient recurrence (B.3), including the diagonal atoms. -/
theorem false_coeff (m n q b : ℕ) :
    count m (n+1) (q+1) (b+1) .no =
      (diag m (n+1) + (2*LiteralFibre.eCoeff m (n+1) + LiteralFibre.eCoeff m n)) +
      2*count (m+1) n q (b+1) .no + count m n (q+1) b .yes +
      2*∑ k ∈ range (n+1), (fibre m k).card * count m (n-k) (q+1) b .no := by
  have hs : (∑ f ∈ fibre (m+1) n, litWeight f .no) = _ :=
    LiteralFibre.no_fibre _ m n (fun _ => mem_fibre)
  rw [count_succ _ _ _ _ _ (by decide),atom_no,hs]
  rfl

end Density.FiniteCounts
