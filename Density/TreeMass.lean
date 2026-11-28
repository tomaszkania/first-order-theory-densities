import Density.Empirical

/-!
# The stopping tree of absorbing contexts

A live path with k nonabsorbing frames is an ordered k-tuple of natural
numbers. The nonabsorbing children of a node may be indexed in *any* order.
Their weights may depend on the entire history. A missing child can be
represented by weight zero. The node's remaining child stops with weight δ.
Nonnegative summation first over children, then over depths, proves mass one
for all stopped paths. Thus the class convergence theorem at the end does
not assume that the terminal cylinders cover asymptotically all the mass.
-/

open Filter Topology
open scoped BigOperators
open Density.RealLimits Density.Empirical

namespace Density.TreeMass

def History : ℕ → Type
  | 0 => Unit
  | k+1 => History k × ℕ

abbrev Edges := (k : ℕ) → History k → ℕ → ℝ
abbrev Stopped := (k : ℕ) × History k

noncomputable def weight (q : Edges) : (k : ℕ) → History k → ℝ
  | 0, _ => 1
  | k+1, (x,i) => weight q k x * q k x i

theorem weight_nonneg (q : Edges) (hq : ∀ k x i, 0 ≤ q k x i) :
    ∀ k (x : History k), 0 ≤ weight q k x := by
  intro k
  induction k with
  | zero => intro _; exact zero_le_one
  | succ k ih => rintro ⟨x,i⟩; exact mul_nonneg (ih _) (hq _ _ _)

theorem level_mass (q : Edges) {δ : ℝ} (hq : ∀ k x i, 0 ≤ q k x i)
    (row : ∀ k x, HasSum (q k x) (1-δ)) :
    ∀ k, HasSum (weight q k) ((1-δ)^k) := by
  intro k
  induction k with
  | zero =>
    simp [History, weight]
  | succ k ih =>
    let W (p : History k × ℕ) := weight q k p.1 * q k p.1 p.2
    have inner (a : History k) : HasSum (fun i => W (a,i)) (weight q k a * (1-δ)) :=
      (row k a).mul_left _
    have eqinner (a : History k) : ∑' i, W (a,i) = weight q k a * (1-δ) := (inner _).tsum_eq
    have outer := ih.mul_right (1-δ)
    have hs : Summable W := by
      apply (summable_prod_of_nonneg (f := W) (fun p =>
        mul_nonneg (weight_nonneg q hq k p.1) (hq _ _ _))).2
      exact ⟨fun p => (inner p).summable, by simpa only [eqinner] using outer.summable⟩
    change HasSum W ((1-δ)^(k+1))
    apply hs.hasSum_iff.mpr
    rw [hs.tsum_prod]
    simpa only [eqinner, pow_succ] using outer.tsum_eq

noncomputable def stopWeight (q : Edges) (δ : ℝ) (p : Stopped) : ℝ :=
  δ * weight q p.1 p.2

theorem stopped_mass_one (q : Edges) {δ : ℝ} (hpos : 0 < δ) (hone : δ ≤ 1)
    (hq : ∀ k x i, 0 ≤ q k x i) (row : ∀ k x, HasSum (q k x) (1-δ)) :
    HasSum (stopWeight q δ) 1 := by
  have inner (k : ℕ) : HasSum (fun x : History k => stopWeight q δ ⟨k,x⟩) (δ * (1-δ)^k) :=
    (level_mass q hq row k).mul_left δ
  have eqinner (k : ℕ) : ∑' (x : History k), stopWeight q δ ⟨k,x⟩ = δ * (1-δ)^k :=
    (inner k).tsum_eq
  have outer := first_hit_mass hpos hone
  have hs : Summable (stopWeight q δ) := by
    apply (summable_sigma_of_nonneg (f := stopWeight q δ) (fun p =>
      mul_nonneg hpos.le (weight_nonneg q hq _ _))).2
    exact ⟨fun k => (inner k).summable, by simpa only [eqinner] using outer.summable⟩
  exact outer.sigma_of_hasSum inner hs

/-- The general absorption-to-convergence theorem for size slices. Its
analytic inputs are local branch balance and the limiting frequency of each
fixed cylinder; its syntactic inputs are label constancy and at most one
common filling for distinct cylinders. -/
theorem absorption_convergence {Ω B : Type*} (samples : ℕ → Finset Ω)
    (nonempty : ∀ n, (samples n).Nonempty) (escapes : ∀ x, ∀ᶠ n in atTop, x ∉ samples n)
    (e : ℕ ≃ Stopped) (q : Edges) (δ : ℝ) (hpos : 0 < δ) (hone : δ ≤ 1)
    (hq : ∀ k x i, 0 ≤ q k x i) (row : ∀ k x, HasSum (q k x) (1-δ))
    (cyl : ℕ → Set Ω) (classOf : Ω → B) (label : ℕ → B)
    (label_ok : ∀ i x, x ∈ cyl i → classOf x = label i)
    (overlap : ∀ i j, i ≠ j → (cyl i ∩ cyl j).Subsingleton)
    (single : ∀ i, Tendsto (fun n => freq (samples n) (· ∈ cyl i))
      atTop (𝓝 (stopWeight q δ (e i)))) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ A : B → Bool,
      |freq (samples n) (fun x => A (classOf x)) -
        classMass (stopWeight q δ ∘ e) label A| < ε := by
  exact from_counted_cylinders samples nonempty escapes cyl classOf label label_ok overlap
    _ (fun i => mul_nonneg hpos.le (weight_nonneg q hq _ _))
    (e.hasSum_iff.mpr (stopped_mass_one q hpos hone hq row)) single

end Density.TreeMass
