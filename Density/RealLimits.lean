import Density.Limits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The real limiting distribution

The limiting law is constructed as a series, not supplied as an input.
The hypotheses of `uniform_class_convergence` are: nonnegative context
weights summing to one; convergence of the individual cylinder frequencies;
complementarity of the empirical probability; and an eventual bound for
each finite family of cylinders by the probability of its event. The proof
does not require decidability of logical equivalence. `strict_inclusion`
proves strict growth from a single positively weighted distinguishing class.
-/

open Filter Topology
open scoped BigOperators

namespace Density.RealLimits

open Density.Limits

noncomputable def dyadic : MassScale ℝ where
  tol k := (1/2:ℝ)^k
  tol_nonneg _ := pow_nonneg (by norm_num) _
  split_tol k := by rw [pow_succ]; linarith
  refl := le_refl
  trans := le_trans
  mono := add_le_add
  cancel := by intro a b c h; linarith
  comm := add_comm
  assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero

variable {B : Type*}

def pick (w : ℕ → ℝ) (label : ℕ → B) (A : B → Bool) (i : ℕ) : ℝ :=
  if A (label i) then w i else 0

noncomputable def classMass (w : ℕ → ℝ) (label : ℕ → B) (A : B → Bool) : ℝ :=
  ∑' i, pick w label A i

theorem pick_nonneg {w : ℕ → ℝ} (h : ∀ i, 0 ≤ w i) (label : ℕ → B)
    (A : B → Bool) (i : ℕ) : 0 ≤ pick w label A i := by
  unfold pick; split <;> simp [h]

theorem pick_summable {w : ℕ → ℝ} (h : ∀ i, 0 ≤ w i) (hs : Summable w)
    (label : ℕ → B) (A : B → Bool) : Summable (pick w label A) := by
  apply Summable.of_nonneg_of_le (pick_nonneg h label A) _ hs
  intro i; unfold pick; split <;> simp [h]

theorem classMass_complement {w : ℕ → ℝ} (h : ∀ i, 0 ≤ w i) (hw : HasSum w 1)
    (label : ℕ → B) (A : B → Bool) :
    classMass w label A + classMass w label (fun x => !(A x)) = 1 := by
  unfold classMass
  rw [← (pick_summable h hw.summable label A).tsum_add
    (pick_summable h hw.summable label (fun x => !(A x)))]
  refine (tsum_congr (g := w) fun i => ?_).trans hw.tsum_eq
  cases ha : A (label i) <;> simp [pick, ha]

theorem psum_eq_range (f : ℕ → ℝ) (k : ℕ) :
    psum f k = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp [psum]
  | succ k ih => rw [psum, ih, Finset.sum_range_succ]

theorem finite_submass {w : ℕ → ℝ} (h : ∀ i, 0 ≤ w i) (hs : Summable w)
    (label : ℕ → B) (A : B → Bool) (k : ℕ) :
    part w (fun i => A (label i)) k ≤ classMass w label A := by
  change psum (pick w label A) k ≤ _
  rw [psum_eq_range]
  exact (pick_summable h hs label A).sum_le_tsum _
    (fun i _ => pick_nonneg h label A i)

theorem uniform_class_convergence (label : ℕ → B) (w : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (nu : ℕ → (B → Bool) → ℝ)
    (nonneg : ∀ i, 0 ≤ w i) (mass_one : HasSum w 1)
    (balance : ∀ n A, nu n A + nu n (fun b => !(A b)) = 1)
    (cylinder : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (w i)))
    (empirical : ∀ k, ∃ N, ∀ n ≥ N, ∀ A, part (p n) (fun i => A (label i)) k ≤ nu n A) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ A,
      |nu n A - classMass w label A| < ε := by
  have dpos (e : ℕ) : 0 < dyadic.tol e := pow_pos (by norm_num : 0<(1/2:ℝ)) e
  have coord (i e : ℕ) : ∃ N, ∀ n ≥ N, w i ≤ p n i + dyadic.tol e := by
    obtain ⟨N, h⟩ := Metric.tendsto_atTop.1 (cylinder i) _ (dpos e)
    refine ⟨N, fun n hn => ?_⟩
    have h' := (abs_lt.mp (show |p n i - w i| < _ by simpa [Real.dist_eq] using h n hn)).1
    linarith
  have ex (e : ℕ) : ∃ k, (1:ℝ) ≤ psum w k + dyadic.tol e := by
    obtain ⟨N, h⟩ := Metric.tendsto_atTop.1 mass_one.tendsto_sum_nat _ (dpos e)
    refine ⟨N, ?_⟩
    have h' := h N le_rfl
    rw [Real.dist_eq] at h'
    have := (abs_lt.mp h').1
    rw [psum_eq_range]
    linarith
  have allE := uniform_exhaustion dyadic 1 label w p (classMass w label) nu
    (classMass_complement nonneg mass_one label) balance coord
    (fun k A => finite_submass nonneg mass_one.summable label A k) ex empirical
  intro ε hε
  have hz : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hz).2 ε hε).exists
  obtain ⟨N, hN⟩ := allE k
  refine ⟨N, fun n hn A => ?_⟩
  obtain ⟨hl, hr⟩ := hN n hn A
  change dyadic.tol k < ε at hk
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- An identified positive atom makes inclusion of the two sets strict in
limiting mass, even if arbitrarily many other contexts carry its label. -/
theorem strict_inclusion {w : ℕ → ℝ} (nonneg : ∀ i, 0 ≤ w i) (hs : Summable w)
    (label : ℕ → B) (A C : B → Bool) (incl : ∀ b, A b = true → C b = true)
    (i : ℕ) (wi : 0 < w i) (outside : A (label i) = false)
    (inside : C (label i) = true) : classMass w label A < classMass w label C := by
  apply (pick_summable nonneg hs label A).tsum_lt_tsum (i := i) _ _
    (pick_summable nonneg hs label C)
  · intro j
    cases ha : A (label j) with
    | true => simp [pick, ha, incl _ ha]
    | false => simpa [pick, ha] using pick_nonneg nonneg label C j
  · simpa [pick, outside, inside] using wi

/-- The limit for an individual event follows from the uniform statement. -/
theorem tendsto_event {nu : ℕ → (B → Bool) → ℝ} {mu : (B → Bool) → ℝ}
    (unif : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ A, |nu n A - mu A| < ε)
    (A : B → Bool) : Tendsto (fun n => nu n A) atTop (𝓝 (mu A)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,h⟩ := unif ε hε
  exact ⟨N, fun n hn => by simpa [Real.dist_eq] using h n hn A⟩

/-- A single recognised class gives a positive lower bound for an event.
Combined with the preceding theorem this applies to theorem sets, which
contain the valid class. A missed class gives the complementary upper gap. -/
theorem positive_atom_le {w : ℕ → ℝ} (nonneg : ∀ i, 0 ≤ w i) (hs : Summable w)
    (label : ℕ → B) (A : B → Bool) (i : ℕ) (hi : A (label i) = true) :
    w i ≤ classMass w label A := by
  have hp := (pick_summable nonneg hs label A).sum_le_tsum ({i} : Finset ℕ)
    (fun j _ => pick_nonneg nonneg label A j)
  simpa [pick, hi, classMass] using hp

theorem omitted_atom_gap {w : ℕ → ℝ} (nonneg : ∀ i, 0 ≤ w i) (hw : HasSum w 1)
    (label : ℕ → B) (A : B → Bool) (i : ℕ) (hi : A (label i) = false) :
    classMass w label A ≤ 1 - w i := by
  have h := positive_atom_le nonneg hw.summable label (fun b => !(A b)) i (by simp [hi])
  have hh := classMass_complement nonneg hw label A
  linarith

/-- Summing the first-hit masses over all depths gives one. The factor δ is
paid exactly once, after a string of nonterminal steps. -/
theorem first_hit_mass {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    HasSum (fun k : ℕ => δ * (1-δ)^k) 1 := by
  have hg := hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1-δ) (by linarith : 1-δ<1)
  convert hg.mul_left δ using 1; simp [ne_of_gt hδ]

end Density.RealLimits
