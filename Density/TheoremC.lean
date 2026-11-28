import Density.IndexedSyntax
import Density.Semicomputation

/-! # From the first-order sentence density to the two oracle procedures

For the concrete three-connective syntax, the same effective enumeration of
terminal contexts is used in the probability law and the reductions. Each
closed sentence has a computable distinguished index. An increasing rational
name for every context weight is an input; the numerical construction of
these names for a general complete basis is given in the manuscript. The
stagewise theorem enumerator is supplied, not a hidden theoremhood decider.
-/
namespace Density.TheoremC
open Density.IndexedSyntax Density.Sentences Density.Semicomputation
open Filter Topology

/-- The sentence on which to query a theorem oracle for the i-th summand. -/
def representative (i : ℕ) : Formula := (indexedContext i).fill falseSentence

theorem representative_closed (i : ℕ) : (representative i).Scoped 0 := by
  apply (terminal_scope _ _ (path_good 0 (words (numbering i))) _).2
  simp [Formula.Scoped, falseSentence]

/-- The only outside frame of the two-frame witness is disjunction with σ. -/
def witnessIndex (σ : Formula) (hσ : σ.Scoped 0) : ℕ :=
  let f : Good 0 := ⟨⟨.disjR σ, by intro h; cases h⟩, hσ⟩
  numbering.symm (words.symm [(frameIndex 0).symm f])

theorem witness_correct (σ : Formula) (hσ : σ.Scoped 0) :
    indexedContext (witnessIndex σ hσ) = supportPath σ := by
  simp [witnessIndex,indexedContext,path,child,supportPath]

/-- Termwise rational lower names, constructed from names for the radius
and for c_m/c₀. Both the size and hole level are computed from the index. -/
def termName (rq : ℕ → ℚ) (dq : ℕ → ℕ → ℚ) (i n : ℕ) : ℚ :=
  let t := indexedContext i
  dq (holeLevel 0 t) n * rq n ^ t.cost

theorem termName_valid {r : ℝ} {c : ℕ → ℝ} (hc : ∀ m, 0 < c m)
    {rq : ℕ → ℚ} {dq : ℕ → ℕ → ℚ}
    (R : Names (fun _ => r) (fun _ n => rq n))
    (D : Names (fun m => c m / c 0) dq) :
    Names (w r c) (termName rq dq) where
  pos i n := mul_nonneg (D.pos _ n) (pow_nonneg (R.pos 0 n) _)
  le i n := by
    simp only [termName,Rat.cast_mul,Rat.cast_pow,weight_formula r c hc]
    exact mul_le_mul (D.le _ n) (pow_le_pow_left₀ (by exact_mod_cast R.pos 0 n) (R.le 0 n) _)
      (pow_nonneg (by exact_mod_cast R.pos 0 n) _) (div_nonneg (hc _).le (hc 0).le)
  mono i n m hnm :=
    mul_le_mul (D.mono _ hnm) (pow_le_pow_left₀ (R.pos 0 n) (R.mono 0 hnm) _)
      (pow_nonneg (R.pos 0 n) _) (D.pos _ m)
  lim i := by
    simp only [termName,Rat.cast_mul,Rat.cast_pow,weight_formula r c hc]
    exact (D.lim _).mul ((R.lim 0).pow _)

abbrev Stable (T : Formula → Prop) := ∀ f g, meaning.r f g → (T f ↔ T g)

/-- Tags are specifications, not subroutines of the reverse reduction. -/
noncomputable def accepts (T : Formula → Prop) (s : Stable T) (i : ℕ) : Bool :=
  eventOf T s (label (indexedContext i))

theorem accepts_iff (T : Formula → Prop) (s : Stable T) (i : ℕ) :
    accepts T s i = true ↔ T (representative i) := eventOf_denote _ _ _

theorem accepts_witness (T : Formula → Prop) (s : Stable T) (σ : Formula)
    (hσ : σ.Scoped 0) : accepts T s (witnessIndex σ hσ) = true ↔ T σ := by
  rw [accepts,witness_correct,supporting_label]
  exact eventOf_denote _ _ _

/-- The density from the sentence law is exactly this selected sum, term by term. -/
theorem mass_sum (r : ℝ) (c : ℕ → ℝ) (T : Formula → Prop) (s : Stable T) :
    theoryMass r c T s = ∑' i, picked (accepts T s i) (w r c i) := rfl

/-- A stagewise proof search on *sentences*, with no assumption on open formulae. -/
structure ProofStages (T : Formula → Prop) (proofs : Formula → ℕ → Bool) : Prop where
  sound : ∀ f, f.Scoped 0 → ∀ n, proofs f n = true → T f
  complete : ∀ f, f.Scoped 0 → T f → ∃ n, proofs f n = true
  permanent : ∀ f, f.Scoped 0 → ∀ n m, n ≤ m → proofs f n = true → proofs f m = true

private theorem observed {T : Formula → Prop} (s : Stable T) {proofs} (h : ProofStages T proofs) :
    Enumeration (accepts T s) (fun i => proofs (representative i)) where
  sound i n hn := (accepts_iff T s i).2 (h.sound _ (representative_closed i) n hn)
  complete i hi := h.complete _ (representative_closed i) ((accepts_iff T s i).1 hi)
  permanent i := h.permanent _ (representative_closed i)

/-- The left approximation in the paper, now for its actual theory mass. -/
theorem lowerName {r : ℝ} {c : ℕ → ℝ} {T : Formula → Prop} (s : Stable T)
    {q proofs} (names : Names (w r c) q) (stages : ProofStages T proofs)
    (hw : Summable (w r c)) :
    let L := approx q (fun i => proofs (representative i))
    Monotone L ∧ (∀ n, (L n : ℝ) ≤ theoryMass r c T s) ∧
      Tendsto (fun n => (L n : ℝ)) atTop (𝓝 (theoryMass r c T s)) := by
  exact approximates_selected names (observed s stages) hw

/-- From a theoremhood oracle on closed sentences to a density enclosure of
prescribed rational width. No proof enumerator is an input in this direction. -/
def enclose {r : ℝ} {c : ℕ → ℝ} {T : Formula → Prop} (s : Stable T)
    {q} (names : Names (w r c) q) (sum : HasSum (w r c) 1)
    (oracle : Formula → Bool) (valid : ∀ f, f.Scoped 0 → (oracle f = true ↔ T f))
    (ε : ℚ) (hε : 0 < ε) :
    {p : ℚ × ℚ // (p.1 : ℝ) ≤ theoryMass r c T s ∧ theoryMass r c T s ≤ (p.2 : ℝ) ∧ p.2-p.1 < ε} := by
  let bits := fun i => oracle (representative i)
  have facts := window_correct names sum.summable sum.tsum_eq bits
  have hit : ∃ n, (window q bits n).2-(window q bits n).1 < ε :=
    ((facts.2.2.2 ε hε)).exists
  let n := Nat.find hit
  have same (i : ℕ) : bits i = accepts T s i := Bool.eq_iff_iff.mpr
    ((valid _ (representative_closed i)).trans (accepts_iff T s i).symm)
  have hx : (∑' i, picked (bits i) (w r c i)) = theoryMass r c T s := by
    simp only [same,← mass_sum]
  exact ⟨window q bits n,(facts.1 n).1.trans_eq hx,hx ▸ (facts.1 n).2,Nat.find_spec hit⟩

/-- A Cauchy name with the prescribed dyadic error, in the paper's convention. -/
def CauchyName (x : ℝ) (o : ℕ → ℚ) := ∀ n, |(o n : ℝ)-x| ≤ (1/2:ℝ)^n

def upper (o : ℕ → ℚ) (n : ℕ) : ℚ := o n+(1/2:ℚ)^n

theorem upper_spec {x : ℝ} {o : ℕ → ℚ} (h : CauchyName x o) :
    (∀ n, x ≤ (upper o n : ℝ)) ∧ Tendsto (fun n => (upper o n : ℝ)) atTop (𝓝 x) := by
  have eq (n : ℕ) : (upper o n : ℝ) = (o n : ℝ) + (1/2:ℝ)^n := by simp [upper]
  have above n : x ≤ (upper o n : ℝ) := by
    rw [eq]; linarith [(abs_le.mp (h n)).1]
  refine ⟨above,?_⟩
  have pow0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ)<1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n : ℕ => x + 2*(1/2:ℝ)^n) atTop (𝓝 x) by
      simpa using (tendsto_const_nhds (x := x)).add (pow0.const_mul 2)) above
  intro n; change (upper o n : ℝ) ≤ x + 2*(1/2:ℝ)^n
  rw [eq]; linarith [(abs_le.mp (h n)).2]

/-- From a Cauchy oracle for the density to a decision about an actual closed
sentence. The index and one-sided oracle are computed internally. -/
def decideSentence {r : ℝ} {c : ℕ → ℝ} {T : Formula → Prop} (s : Stable T)
    (hr : 0 < r) (hc : ∀ i, 0 < c i) {q proofs}
    (names : Names (w r c) q) (stages : ProofStages T proofs) (hw : Summable (w r c))
    (oracle : ℕ → ℚ) (valid : CauchyName (theoryMass r c T s) oracle)
    (σ : Formula) (hσ : σ.Scoped 0) : {b : Bool // b = true ↔ T σ} := by
  let i := witnessIndex σ hσ
  have pos : 0 < w r c i := by
    rw [weight_formula r c hc]
    exact mul_pos (div_pos (hc _) (hc _)) (pow_pos hr _)
  have found : ∃ n, 0 < q i n := by
    obtain ⟨n,hn⟩ := ((tendsto_order.mp (names.lim i)).1 _ pos).exists
    exact ⟨n, by exact_mod_cast hn⟩
  let k := Nat.find found
  let d := q i k / 2
  have qpos : 0 < q i k := Nat.find_spec found
  have dpos : 0 < d := div_pos qpos (by norm_num)
  have dlt : (d : ℝ) < w r c i := by
    have hq : 0 < (q i k : ℝ) := by exact_mod_cast qpos
    dsimp [d]; push_cast; linarith [names.le i k]
  let seen := fun j => proofs (representative j)
  let obs := seen i
  let lo := approx q (fun j n => dropAt i (fun k => seen k n) j)
  let hi := upper oracle
  have spec := reduction_data names (observed s stages) hw i dpos dlt hi
    (upper_spec valid).1 (upper_spec valid).2
  let out := Recovery.firstAnswer (RealRecovery.stage obs lo hi d) (RealRecovery.eventually_answers spec)
  refine ⟨out.val,?_⟩
  obtain ⟨n,hn⟩ := out.property
  exact (RealRecovery.stage_sound spec hn).trans (accepts_witness _ s σ hσ)

end Density.TheoremC
