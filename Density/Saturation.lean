import Density.Prefix
import Density.Counting
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The quantitative squeeze behind unlimited classifier budgets. The two
arguments of an error table are the remaining quantifier and Boolean resources.
The inputs are exactly the two scalar majorisations of the positive counts and
amplitude recurrences, not a convergence rate. -/
namespace Density.Saturation
open Filter Topology

private theorem grid_ind {P : Nat → Nat → Prop}
    (left : ∀ j, P 0 j) (right : ∀ i, P i 0)
    (step : ∀ i j, P i (j+1) → P (i+1) j → P (i+1) (j+1)) :
    ∀ i j, P i j := by
  intro i
  induction i with
  | zero => exact left
  | succ i ih =>
    intro j
    induction j with
    | zero => exact right _
    | succ j hj => exact step i j (ih _) hj

theorem finite_budget_gap (e d : Nat → Nat → ℝ) {q c a D : ℝ}
    (hq : 0 < q) (h1 : q < 1) (hc : 0 ≤ c) (ha : 0 ≤ a) (hD : 0 ≤ D)
    (bnd : ∀ i j, i=0 ∨ j=0 → e i j ≤ a ∧ d i j ≤ D)
    (sv : ∀ i j, e (i+1) (j+1) ≤ q * max (e i (j+1)) (e (i+1) j))
    (sa : ∀ i j, d (i+1) (j+1) ≤ q * max (d i (j+1)) (d (i+1) j) +
                                    c * max (e i (j+1)) (e (i+1) j)) :
    ∀ k i j : Nat, k ≤ i → k ≤ j →
      e i j ≤ q^k*a ∧
      d i j ≤ q^k*(D+c*a/(1-q)) + ((k:ℝ)*q^k)*(c*a/q) := by
  let B := D+c*a/(1-q)
  have hpos : 0 < 1-q := by linarith
  have hDB : D ≤ B := by
    dsimp [B]; linarith [div_nonneg (mul_nonneg hc ha) hpos.le]
  have hB : q*B+c*a ≤ B := by
    dsimp [B]
    have hx := div_mul_cancel₀ (c*a) hpos.ne'
    nlinarith [mul_nonneg hD hpos.le]
  have bounded : ∀ i j, e i j ≤ a ∧ d i j ≤ B := by
    apply grid_ind
    · intro j; have h := bnd 0 j (Or.inl rfl); exact ⟨h.1, h.2.trans hDB⟩
    · intro i; have h := bnd i 0 (Or.inr rfl); exact ⟨h.1, h.2.trans hDB⟩
    · intro i j hx hy
      have hE := max_le hx.1 hy.1
      have hd := max_le hx.2 hy.2
      constructor
      · exact (sv i j).trans ((mul_le_mul_of_nonneg_left hE hq.le).trans (by nlinarith [mul_nonneg ha hpos.le]))
      · exact (sa i j).trans ((add_le_add (mul_le_mul_of_nonneg_left hd hq.le)
          (mul_le_mul_of_nonneg_left hE hc)).trans hB)
  intro k
  induction k with
  | zero => simpa [B] using fun i j (_ : 0 ≤ i) (_ : 0 ≤ j) => bounded i j
  | succ k ih =>
    intro i j hi hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hL := ih i (j+1) (by omega) (by omega)
    have hR := ih (i+1) j (by omega) (by omega)
    have hE := max_le hL.1 hR.1
    constructor
    · calc
        _ ≤ _ := (sv i j).trans (mul_le_mul_of_nonneg_left hE hq.le)
        _ = _ := by rw [pow_succ]; ring
    · calc
        _ ≤ _ := (sa i j).trans (add_le_add (mul_le_mul_of_nonneg_left (max_le hL.2 hR.2) hq.le)
                                             (mul_le_mul_of_nonneg_left hE hc))
        _ = _ := by push_cast; rw [pow_succ]; field_simp; ring

theorem bound_vanishes {q c a D : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Tendsto (fun k : ℕ => q^k*(D+c*a/(1-q)) + ((k:ℝ)*q^k)*(c*a/q)) atTop (𝓝 0) := by
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have hk := tendsto_self_mul_const_pow_of_lt_one h0 h1
  simpa using (hq.mul_const (D+c*a/(1-q))).add (hk.mul_const (c*a/q))

/-- With each cutoff the actual frequency lies between two finite-computation
frequencies. Vanishing amplitude gaps give both the limiting actual frequency
and its identification with the supremum of the lower approximants. -/
theorem unlimited_density (freq : ℕ → ℝ) (lo hi : ℕ → ℕ → ℝ) (l u : ℕ → ℝ)
    (lower : ∀ k n, lo k n ≤ freq n) (upper : ∀ k n, freq n ≤ hi k n)
    (ll : ∀ k, Tendsto (lo k) atTop (𝓝 (l k))) (ul : ∀ k, Tendsto (hi k) atTop (𝓝 (u k)))
    (gap : Tendsto (fun k => u k-l k) atTop (𝓝 0)) :
    ∃ a, Tendsto freq atTop (𝓝 a) ∧ Tendsto l atTop (𝓝 a) ∧ Tendsto u atTop (𝓝 a)
      ∧ IsLUB (Set.range l) a := by
  obtain ⟨a,ha⟩ := Density.Counting.finite_truncation_limit freq (by
    intro ε hε
    obtain ⟨k,hk⟩ := (gap.eventually_lt_const hε).exists
    refine ⟨hi k,u k,ul k,?_⟩
    have he := ((ul k).sub (ll k)).eventually_lt_const hk
    exact he.mono fun n hn => ⟨by
      have := lower k n
      change hi k n - lo k n < ε at hn
      linarith, upper k n⟩)
  have hl (k : ℕ) : l k ≤ a := le_of_tendsto_of_tendsto' (ll k) ha (lower k)
  have hu (k : ℕ) : a ≤ u k := le_of_tendsto_of_tendsto' ha (ul k) (upper k)
  have limits : Tendsto l atTop (𝓝 a) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds
      (fun k => show a-(u k-l k) ≤ l k by linarith [hu k]) hl
    simpa using (tendsto_const_nhds (x := a)).sub gap
  have limitu : Tendsto u atTop (𝓝 a) := by
    have h := limits.add gap
    simpa [add_sub_cancel] using h
  refine ⟨a,ha,limits,limitu,?_,?_⟩
  · rintro _ ⟨k,rfl⟩; exact hl k
  · intro b hb
    exact le_of_tendsto_of_tendsto' limits tendsto_const_nhds (fun k => hb ⟨k,rfl⟩)

/-- The unlimited classifier on actual formulae, without any fuel counter. -/
def unlimited : Formula → Label
  | .mem i j => if i=j then .no else .unknown
  | .neg f => (unlimited f).neg
  | .conj f g => (unlimited f).conj (unlimited g)
  | .disj f g => (unlimited f).disj (unlimited g)
  | .all f => (literal? f .univ false).getD (unlimited f)
  | .ex f => (literal? f .exist false).getD (unlimited f)

theorem classify_enough (f : Formula) (q b : ℕ) (hq : f.size ≤ q) (hb : f.size ≤ b) :
    classify f q b = unlimited f := by
  induction f generalizing q b with
  | mem i j =>
    cases q <;> cases b <;> first | rfl | simp [Formula.size] at *
  | neg f ih =>
    cases q <;> cases b <;> simp only [Formula.size] at hq hb <;> try omega
    rename_i q b
    simp only [classify, unlimited, ih (q+1) b (by omega) (by omega)]
  | conj f g ihf ihg | disj f g ihf ihg =>
    cases q <;> cases b <;> simp only [Formula.size] at hq hb <;> try omega
    rename_i q b
    simp only [classify, unlimited, ihf (q+1) b (by omega) (by omega), ihg (q+1) b (by omega) (by omega)]
  | all f ih | ex f ih =>
    cases q <;> cases b <;> simp only [Formula.size] at hq hb <;> try omega
    rename_i q b
    simp only [classify, unlimited, ih q (b+1) (by omega) (by omega)]

theorem unlimited_sound {α : Type u} {R : α → α → Prop}
    (hir : ∀ x, ¬ R x x) (hcont : ∀ y, ∃ x, R y x) (f : Formula) (v : ℕ → α) :
    (unlimited f).Sound (f.eval R v) := by
  rw [← classify_enough f f.size f.size le_rfl le_rfl]
  exact classify_sound hir hcont f v _ _

/-- A true or false unlimited label occurs already at a finite pair of budgets. -/
theorem known_iff_finite (f : Formula) (l : Label) (hl : l ≠ .unknown) :
    unlimited f = l ↔ ∃ k, classify f k k = l := by
  constructor
  · intro he
    exact ⟨f.size,(classify_enough f _ _ le_rfl le_rfl).trans he⟩
  · rintro ⟨k,hk⟩
    let K := max k f.size
    obtain h|h := classify_mono f k k K K (le_max_left _ _) (le_max_left _ _)
    · exact False.elim (hl (hk.symm.trans h))
    · rw [classify_enough f K K (le_max_right _ _) (le_max_right _ _)] at h
      exact h.symm.trans hk

end Density.Saturation
