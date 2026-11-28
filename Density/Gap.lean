import Density.Witness
import Density.Ratio

/-! Finite size slices of the actual syntax, and the analytic upper bound from
a separating sentence. The construction of finite slices is used for proof,
not as an efficient enumerator. -/
namespace Density.Gap
open Density Formula Witness Filter
open scoped Topology

/-- Covers every formula of size at most n. The temporary set may include
larger formulae; filtering for exact size below removes these. -/
def cover : ℕ → Finset Formula
  | 0 => ∅
  | n+1 =>
    let s := cover n
    ((Finset.range (n+1)).product (Finset.range (n+1))).image
      (fun x => mem x.1 x.2) ∪
    (s.image neg ∪ (s.image all ∪ (s.image ex ∪
      ((s.product s).image (fun x => conj x.1 x.2) ∪
       (s.product s).image (fun x => disj x.1 x.2)))))

theorem mem_cover_of_size_le {n : ℕ} {p : Formula} (h : p.size ≤ n) : p ∈ cover n := by
  induction n generalizing p with
  | zero => cases p <;> simp [Formula.size] at h
  | succ n ih =>
    simp only [cover, Finset.mem_union, Finset.mem_image]
    cases p with
    | mem i j =>
      change i+j+3 ≤ n+1 at h
      exact Or.inl ⟨(i,j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_range.mpr (by dsimp; omega)⟩, rfl⟩
    | neg f => exact Or.inr (Or.inl ⟨f, ih (by simpa [Formula.size] using h), rfl⟩)
    | all f => exact Or.inr (Or.inr (Or.inl ⟨f, ih (by simpa [Formula.size] using h), rfl⟩))
    | ex f => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨f, ih (by simpa [Formula.size] using h), rfl⟩)))
    | conj f g =>
      change f.size+g.size+1 ≤ n+1 at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(f,g),
        Finset.mem_product.mpr ⟨ih (by change f.size ≤ n; omega), ih (by change g.size ≤ n; omega)⟩, rfl⟩))))
    | disj f g =>
      change f.size+g.size+1 ≤ n+1 at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(f,g),
        Finset.mem_product.mpr ⟨ih (by change f.size ≤ n; omega), ih (by change g.size ≤ n; omega)⟩, rfl⟩))))

noncomputable def sentences (n : ℕ) : Finset Formula := by
  classical exact (cover n).filter (fun p => p.Scoped 0 ∧ p.size = n)

theorem mem_sentences {p : Formula} {n : ℕ} : p ∈ sentences n ↔ p.Scoped 0 ∧ p.size = n := by
  classical
  constructor
  · exact fun hp => (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨mem_cover_of_size_le hp.2.le, hp⟩

noncomputable def theorems (T : Formula → Prop) (n : ℕ) : Finset Formula := by
  classical exact (sentences n).filter T

theorem theorems_mono {T U : Formula → Prop} (h : ∀ p, T p → U p) (n : ℕ) :
    theorems T n ⊆ theorems U n := by
  classical
  intro p hp
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,h p (Finset.mem_filter.mp hp).2⟩

/-- Cardinal inequality induced by adjoining the separating conjunct. -/
theorem finite_gap {T U : Formula → Prop} (rt : ConjunctionRules T) (ru : ConjunctionRules U)
    (sub : ∀ p, T p → U p) {s : Formula} (hs : s.Scoped 0) (hU : U s) (hT : ¬T s)
    (n : ℕ) : (theorems U n).card ≤
      (theorems U (n+(s.size+1))).card - (theorems T (n+(s.size+1))).card := by
  classical
  rw [← Finset.card_sdiff (theorems_mono sub _)]
  apply Finset.card_le_card_of_injOn (gapMap s)
  · intro p hp
    obtain ⟨hsc, hth⟩ := Finset.mem_filter.mp hp
    obtain ⟨hcp, hpSize⟩ := mem_sentences.mp hsc
    obtain ⟨hu, ht⟩ := gapMap_lands_in_difference rt ru hU hT hth
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mem_sentences.mpr
      ⟨gapMap_scoped hs hcp, by rw [gapMap_size, hpSize]⟩, hu⟩,
      fun h => ht (Finset.mem_filter.mp h).2⟩
  · intro p _ q _ heq
    exact gapMap_injective s heq

noncomputable def totalCount (n : ℕ) : ℝ := (sentences n).card
noncomputable def theoremCount (T : Formula → Prop) (n : ℕ) : ℝ := (theorems T n).card

/-- Upper bound in Theorem D for the actual size counts of equality-free
sentences. Only coefficient asymptotics, existence of the two densities and
the displayed logical data enter as hypotheses. -/
theorem upper_ratio {T U : Formula → Prop} (rt : ConjunctionRules T) (ru : ConjunctionRules U)
    (sub : ∀ p, T p → U p) {s : Formula} (hs : s.Scoped 0) (hU : U s) (hT : ¬T s)
    {ρ c t u : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hu : 0 < u)
    (asymp : Tendsto (Ratio.amplitude ρ totalCount) atTop (𝓝 c))
    (htlim : Tendsto (fun n => theoremCount T n / totalCount n) atTop (𝓝 t))
    (hulim : Tendsto (fun n => theoremCount U n / totalCount n) atTop (𝓝 u)) :
    t/u ≤ 1-ρ^(s.size+1) := by
  apply Ratio.gap_from_counts _ hρ hc hu asymp htlim hulim
  intro n
  have h := finite_gap rt ru sub hs hU hT n
  have subcnt := Finset.card_le_card (theorems_mono sub (n+(s.size+1)))
  unfold theoremCount
  rw [← Nat.cast_sub subcnt]
  exact_mod_cast h

end Density.Gap
