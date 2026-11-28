import Density.RealLimits

/-!
# Finite cylinder disjointness and Theorem A

The empirical probabilities here are genuine ratios of finite cardinalities.
A pair of cylinders may have one common object, but each fixed object
eventually disappears from the size slices. This yields the finite-family
domination needed by `uniform_class_convergence`. Repetitions of semantic
labels are allowed; repetitions of nontrivial cylinders are not.
-/

open Filter Topology
open scoped BigOperators
open Density.Limits Density.RealLimits

namespace Density.Empirical

noncomputable def slice {Ω : Type*} (s : Finset Ω) (P : Ω → Prop) : Finset Ω := by
  classical exact s.filter P

@[simp] theorem mem_slice {Ω : Type*} {s : Finset Ω} {P : Ω → Prop} {x : Ω} :
    x ∈ slice s P ↔ x ∈ s ∧ P x := by
  classical exact Finset.mem_filter

noncomputable def freq {Ω : Type*} (s : Finset Ω) (P : Ω → Prop) : ℝ :=
  ((slice s P).card : ℝ) / s.card

theorem freq_complement {Ω : Type*} {s : Finset Ω} (hn : s.Nonempty) (P : Ω → Prop) :
    freq s P + freq s (fun x => ¬P x) = 1 := by
  classical
  have hd : Disjoint (slice s P) (slice s (fun x => ¬P x)) :=
    Finset.disjoint_left.mpr fun _ hx hy => (mem_slice.mp hy).2 (mem_slice.mp hx).2
  have hu : slice s P ∪ slice s (fun x => ¬P x) = s := by
    ext x
    by_cases hp : P x <;> simp [hp]
  unfold freq
  rw [← add_div, ← Nat.cast_add, ← Finset.card_union_of_disjoint hd, hu]
  exact div_self (by exact_mod_cast Finset.card_ne_zero.mpr hn)

/-- Sets meeting in at most one object have disjoint restrictions to all
sufficiently late slices. -/
theorem eventually_disjoint {Ω : Type*} (samples : ℕ → Finset Ω)
    (escapes : ∀ x, ∀ᶠ n in atTop, x ∉ samples n) (C D : Set Ω)
    (overlap : (C ∩ D).Subsingleton) :
    ∀ᶠ n in atTop, Disjoint (slice (samples n) (· ∈ C)) (slice (samples n) (· ∈ D)) := by
  by_cases h : (C ∩ D).Nonempty
  · obtain ⟨z, hz⟩ := h
    filter_upwards [escapes z] with n hn
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨inS, inC⟩ := mem_slice.mp hx
    exact hn (overlap ⟨inC, (mem_slice.mp hy).2⟩ hz ▸ inS)
  · apply Filter.Eventually.of_forall
    intro n
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact h ⟨x, (mem_slice.mp hx).2, (mem_slice.mp hy).2⟩

theorem finite_domination {Ω B : Type*} (samples : ℕ → Finset Ω)
    (escapes : ∀ x, ∀ᶠ n in atTop, x ∉ samples n)
    (cyl : ℕ → Set Ω) (classOf : Ω → B) (label : ℕ → B)
    (label_ok : ∀ i x, x ∈ cyl i → classOf x = label i)
    (overlap : ∀ i j, i ≠ j → (cyl i ∩ cyl j).Subsingleton) (k : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ A : B → Bool,
      part (fun i => freq (samples n) (· ∈ cyl i)) (fun i => A (label i)) k ≤
        freq (samples n) (fun x => A (classOf x)) := by
  classical
  let r := Finset.range k
  have ev : ∀ᶠ n in atTop, ∀ i ∈ r, ∀ j ∈ r, i ≠ j →
      Disjoint (slice (samples n) (· ∈ cyl i)) (slice (samples n) (· ∈ cyl j)) := by
    apply r.eventually_all.mpr
    intro i _
    apply r.eventually_all.mpr
    intro j _
    by_cases h : i = j
    · exact Filter.Eventually.of_forall (fun _ hij => False.elim (hij h))
    · filter_upwards [eventually_disjoint samples escapes (cyl i) (cyl j) (overlap i j h)]
        with n hn using fun _ => hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  refine ⟨N, fun n hn A => ?_⟩
  let t := r.filter (fun i => A (label i))
  let pieces := fun i => slice (samples n) (· ∈ cyl i)
  have disj : t.toSet.PairwiseDisjoint pieces := by
    intro i hi j hj hij
    exact hN n hn i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
  have subset : t.biUnion pieces ⊆ slice (samples n) (fun x => A (classOf x)) := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨mem, inC⟩ := mem_slice.mp hx
    exact mem_slice.mpr ⟨mem, by rw [label_ok i x inC]; exact (Finset.mem_filter.mp hi).2⟩
  have hcard := Finset.card_le_card subset
  rw [Finset.card_biUnion disj] at hcard
  rw [part, psum_eq_range, ← Finset.sum_filter]
  change (∑ i ∈ t, (pieces i).card / ((samples n).card : ℝ)) ≤ _
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hcard

/-- The uniform law on finite samples converges to the weighted class law in
total variation (expressed without a supremum, uniformly over events).
The remaining analytic inputs are exactly the individual cylinder limits
and the assertion that their nonnegative weights sum to one. -/
theorem from_counted_cylinders {Ω B : Type*} (samples : ℕ → Finset Ω)
    (nonempty : ∀ n, (samples n).Nonempty) (escapes : ∀ x, ∀ᶠ n in atTop, x ∉ samples n)
    (cyl : ℕ → Set Ω) (classOf : Ω → B) (label : ℕ → B)
    (label_ok : ∀ i x, x ∈ cyl i → classOf x = label i)
    (overlap : ∀ i j, i ≠ j → (cyl i ∩ cyl j).Subsingleton)
    (w : ℕ → ℝ) (nonneg : ∀ i, 0 ≤ w i) (mass_one : HasSum w 1)
    (cyl_limit : ∀ i, Tendsto (fun n => freq (samples n) (· ∈ cyl i)) atTop (𝓝 (w i))) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ A : B → Bool,
      |freq (samples n) (fun x => A (classOf x)) - classMass w label A| < ε := by
  apply uniform_class_convergence label w (fun n i => freq (samples n) (· ∈ cyl i))
    _ nonneg mass_one _ cyl_limit
    (finite_domination samples escapes cyl classOf label label_ok overlap)
  intro n A
  simpa using freq_complement (nonempty n) (fun x => A (classOf x))

end Density.Empirical
