import Density.RealRecovery

/-!
# Summing positive computable weights over an enumerable set

The rational number produced at stage `s` is a finite sum over the first
`s` indices. It uses only the available rational lower approximants and the
Boolean observations of a monotone proof enumeration. The truth set and the
real weights occur in its specification, never in its executable definition.
-/

open Filter Topology
open scoped BigOperators
namespace Density.Semicomputation

def picked {α : Type*} [Zero α] (tag : Bool) (x : α) : α := if tag then x else 0

def approx (q : ℕ → ℕ → ℚ) (seen : ℕ → ℕ → Bool) (s : ℕ) : ℚ :=
  ∑ i ∈ Finset.range s, picked (seen i s) (q i s)

/-- Coordinatewise lower names with no convergence moduli. -/
structure Names (w : ℕ → ℝ) (q : ℕ → ℕ → ℚ) : Prop where
  pos : ∀ i s, 0 ≤ q i s
  le : ∀ i s, (q i s : ℝ) ≤ w i
  mono : ∀ i, Monotone (q i)
  lim : ∀ i, Tendsto (fun s => (q i s : ℝ)) atTop (𝓝 (w i))

/-- A monotone enumeration of those indices marked by the semantic predicate. -/
structure Enumeration (tag : ℕ → Bool) (seen : ℕ → ℕ → Bool) : Prop where
  sound : ∀ i s, seen i s = true → tag i = true
  complete : ∀ i, tag i = true → ∃ s, seen i s = true
  permanent : ∀ i s t, s ≤ t → seen i s = true → seen i t = true

variable {w : ℕ → ℝ} {q : ℕ → ℕ → ℚ} {tag : ℕ → Bool} {seen : ℕ → ℕ → Bool}

private theorem actual_nonneg (h : Names w q) (i : ℕ) : 0 ≤ w i :=
  le_trans (by exact_mod_cast h.pos i 0) (h.le i 0)

private theorem picked_pos {A : Type*} [Zero A] [Preorder A] {x : A}
    (hx : 0 ≤ x) (b : Bool) : 0 ≤ picked b x := by cases b <;> simp [picked,hx]

private theorem cast_picked (x : ℚ) (b : Bool) :
    ((picked b x : ℚ) : ℝ) = picked b (x : ℝ) := by cases b <;> simp [picked]

private theorem approximation_mono (h : Names w q) (e : Enumeration tag seen) :
    Monotone (approx q seen) := by
  intro s t hst
  apply le_trans (Finset.sum_le_sum (g := fun i => picked (seen i t) (q i t)) ?_)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hst)
      (fun i _ _ => picked_pos (h.pos i t) _)
  · intro i _
    cases hs : seen i s with
    | false => simpa [picked] using picked_pos (h.pos i t) (seen i t)
    | true => simp [e.permanent i s t hst hs,picked,h.mono i hst]

private theorem coord (h : Names w q) (e : Enumeration tag seen) (i : ℕ) :
    Tendsto (fun s => picked (seen i s) (q i s : ℝ)) atTop (𝓝 (picked (tag i) (w i))) := by
  cases ht : tag i with
  | true =>
    obtain ⟨k,hk⟩ := e.complete i ht
    simp only [picked,ite_true]
    apply (h.lim i).congr'
    filter_upwards [eventually_ge_atTop k] with s hs
    simp [e.permanent i k s hs hk]
  | false =>
    simp only [picked,Bool.false_eq_true,if_false]
    apply tendsto_const_nhds.congr'
    filter_upwards with s
    have hs : seen i s ≠ true := fun his => by have := e.sound i s his; simp_all
    simp [hs]

private theorem bounded_term (h : Names w q) (e : Enumeration tag seen) (i s : ℕ) :
    picked (seen i s) (q i s : ℝ) ≤ picked (tag i) (w i) := by
  cases hs : seen i s with
  | false => simpa [picked] using picked_pos (actual_nonneg h i) (tag i)
  | true => simp [picked,e.sound i s hs,h.le i s]

private theorem summable_picked (h : Names w q) (hw : Summable w) (tag : ℕ → Bool) :
    Summable (fun i => picked (tag i) (w i)) := by
  apply Summable.of_nonneg_of_le (fun i => picked_pos (actual_nonneg h i) _) _ hw
  intro i
  cases tag i <;> simp [picked,actual_nonneg h i]

private theorem approx_cast (s : ℕ) : ((approx q seen s : ℚ) : ℝ) =
    ∑ i ∈ Finset.range s, picked (seen i s) (q i s : ℝ) := by
  change (Rat.castHom ℝ) _ = _
  unfold approx
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => cast_picked _ _

/-- A concrete increasing rational approximation to the selected mass,
including proof of convergence of the diagonal dovetailing process. -/
theorem approximates_selected (h : Names w q) (e : Enumeration tag seen)
    (hw : Summable w) :
    Monotone (approx q seen) ∧
    (∀ s, (approx q seen s : ℝ) ≤ ∑' i, picked (tag i) (w i)) ∧
    Tendsto (fun s => (approx q seen s : ℝ)) atTop (𝓝 (∑' i, picked (tag i) (w i))) := by
  have ht := summable_picked h hw tag
  have bound (s : ℕ) : (approx q seen s : ℝ) ≤ ∑' i, picked (tag i) (w i) := by
    rw [approx_cast]
    exact le_trans (Finset.sum_le_sum (fun i _ => bounded_term h e i s))
      (ht.sum_le_tsum _ (fun i _ => picked_pos (actual_nonneg h i) _))
  refine ⟨approximation_mono h e, bound, tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    obtain ⟨k,hk⟩ := ((tendsto_order.mp ht.hasSum.tendsto_sum_nat).1 b hb).exists
    have hc := tendsto_finset_sum (Finset.range k) (fun i _ => coord h e i)
    filter_upwards [((tendsto_order.mp hc).1 b hk), eventually_ge_atTop k] with s hs hks
    rw [approx_cast]
    exact lt_of_lt_of_le hs (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hks)
      (fun i _ _ => picked_pos (by exact_mod_cast h.pos i s) _))
  · intro b hb
    exact Filter.Eventually.of_forall (fun s => lt_of_le_of_lt (bound s) hb)

/-- Rational lower and upper answers from membership decisions, requiring
neither an effective convergence rate nor a test of equality with a real. -/
def window (q : ℕ → ℕ → ℚ) (tag : ℕ → Bool) (s : ℕ) : ℚ × ℚ :=
  (approx q (fun i _ => tag i) s, 1 - approx q (fun i _ => !(tag i)) s)

private theorem constant_enumeration (tag : ℕ → Bool) :
    Enumeration tag (fun i _ => tag i) :=
  ⟨fun _ _ e => e, fun _ e => ⟨0,e⟩, fun _ _ _ _ e => e⟩

/-- Enclosure and convergence of the oracle answers: the interval contains
the real selected mass at *every* stage, and both endpoints converge to it.
Thus strict comparison of its rational width with any requested positive
rational precision eventually succeeds, without requiring the theory c.e. -/
theorem window_correct (h : Names w q) (hw : Summable w) (full : ∑' i, w i = 1)
    (tag : ℕ → Bool) :
    let mass := ∑' i, picked (tag i) (w i)
    (∀ s, ((window q tag s).1 : ℝ) ≤ mass ∧ mass ≤ ((window q tag s).2 : ℝ)) ∧
    Tendsto (fun s => ((window q tag s).1 : ℝ)) atTop (𝓝 mass) ∧
    Tendsto (fun s => ((window q tag s).2 : ℝ)) atTop (𝓝 mass) ∧
    (∀ ε : ℚ, 0 < ε → ∀ᶠ s in atTop, (window q tag s).2 - (window q tag s).1 < ε) := by
  dsimp only
  have hlo := approximates_selected h (constant_enumeration tag) hw
  have hhi := approximates_selected h (constant_enumeration (fun i => !(tag i))) hw
  have hsplit : (∑' i, picked (tag i) (w i)) + (∑' i, picked (!(tag i)) (w i)) = 1 := by
    rw [← (summable_picked h hw tag).tsum_add (summable_picked h hw (fun i => !(tag i)))]
    convert full using 1
    apply tsum_congr
    intro i
    cases tag i <;> simp [picked]
  have upper : Tendsto (fun s => ((window q tag s).2 : ℝ)) atTop (𝓝 (∑' i, picked (tag i) (w i))) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))).sub hhi.2.2
    have he : (1:ℝ) - (∑' i, picked (!(tag i)) (w i)) = ∑' i, picked (tag i) (w i) := by linarith
    rw [he] at hh
    simpa [window] using hh
  refine ⟨?_, hlo.2.2, upper, ?_⟩
  · intro s
    refine ⟨hlo.2.1 s, ?_⟩
    simp only [window,Rat.cast_sub,Rat.cast_one]
    linarith [hhi.2.1 s]
  · intro ε hp
    have hz := upper.sub hlo.2.2
    rw [sub_self] at hz
    have eh : (0:ℝ) < ε := by exact_mod_cast hp
    filter_upwards [(tendsto_order.mp hz).2 _ eh] with s hs
    change ((window q tag s).2 : ℝ) - ((window q tag s).1 : ℝ) < ε at hs
    exact_mod_cast hs

/-- Ignore one precise enumeration index; retain all equivalent representatives. -/
def dropAt (i : ℕ) (a : ℕ → Bool) (j : ℕ) : Bool := if j = i then false else a j

private theorem drop_enumeration (e : Enumeration tag seen) (i : ℕ) :
    Enumeration (dropAt i tag) (fun j s => dropAt i (fun k => seen k s) j) := by
  constructor
  · intro j s
    by_cases v : j = i <;> simp [dropAt,v]
    exact e.sound j s
  · intro j
    by_cases v : j = i <;> simp [dropAt,v]
    exact e.complete j
  · intro j s t hst
    by_cases v : j = i <;> simp [dropAt,v]
    exact e.permanent j s t hst

private theorem omitted_eq (i : ℕ) : RealRecovery.omitted (fun j => picked (tag j) (w j)) i =
    ∑' j, picked (dropAt i tag j) (w j) := by
  apply tsum_congr
  intro j
  by_cases v : j = i <;> simp [v,dropAt,picked]

/-- Construct the correctness hypotheses of the rational threshold decoder
from the c.e. marker, weight names, and the upper half of a total-mass oracle.
In particular, the lower name for the omitted sum is constructed, not supplied. -/
theorem reduction_data (h : Names w q) (e : Enumeration tag seen) (hw : Summable w)
    (i : ℕ) {r : ℚ} (hr : 0 < r) (hwgt : (r : ℝ) < w i) (upper : ℕ → ℚ)
    (hu : ∀ s, (∑' j, picked (tag j) (w j)) ≤ (upper s : ℝ))
    (ulim : Tendsto (fun s => (upper s : ℝ)) atTop (𝓝 (∑' j, picked (tag j) (w j)))) :
    RealRecovery.Data (tag i = true) (fun j => picked (tag j) (w j)) i (w i)
      (seen i) (approx q (fun j s => dropAt i (fun k => seen k s) j)) upper r where
  summable := summable_picked h hw tag
  termYes p := by simp [picked,p]
  termNo p := by simp [picked,p]
  gapPos := by exact_mod_cast hr
  gapLt := hwgt
  seenSound := e.sound i
  seenComplete := e.complete i
  lowerBound := by simpa only [omitted_eq] using (approximates_selected h (drop_enumeration e i) hw).2.1
  upperBound := hu
  lowerLimit := by simpa only [omitted_eq] using (approximates_selected h (drop_enumeration e i) hw).2.2
  upperLimit := ulim

/-- Search for a successful finite test. The existential proof supplies only
a termination argument; no modulus or bound is requested from the caller. -/
private def searchAt (test : ℕ → Bool) (existsHit : ∃ s, test s = true)
    (i : ℕ) (bound : i ≤ Classical.choose existsHit) : {s : ℕ // test s = true} :=
  if h : test i = true then ⟨i,h⟩ else
    have hi : i < Classical.choose existsHit := by
      have ne : i ≠ Classical.choose existsHit := fun e => h (e ▸ Classical.choose_spec existsHit)
      omega
    searchAt test existsHit (i+1) (by omega)
termination_by Classical.choose existsHit - i
decreasing_by omega

private def search (test : ℕ → Bool) (existsHit : ∃ s, test s = true) :
    {s : ℕ // test s = true} := searchAt test existsHit 0 (Nat.zero_le _)

/-- Find a strictly interior rational threshold from the lower name of a
positive weight. The real weight and its positivity proof are erased. -/
def threshold (h : Names w q) (i : ℕ) (pos : 0 < w i) :
    {r : ℚ // 0 < r ∧ (r : ℝ) < w i} :=
  let test : ℕ → Bool := fun s => decide (0 < q i s)
  have term : ∃ s, test s = true := by
    obtain ⟨s,hs⟩ := ((tendsto_order.mp (h.lim i)).1 _ pos).exists
    refine ⟨s,decide_eq_true ?_⟩
    exact_mod_cast hs
  let s := search test term
  have hr : 0 < q i s.val := of_decide_eq_true s.property
  ⟨q i s.val / 2, by constructor
                     · exact div_pos hr (by decide)
                     · have hh : (0 : ℝ) < q i s.val := by exact_mod_cast hr
                       push_cast
                       linarith [h.le i s.val]⟩

/-- Relative to a total-mass upper oracle, decide membership using only a
weight name and the c.e. observations. The threshold and omitted approximants
are both obtained by executable subroutines. -/
def member (h : Names w q) (e : Enumeration tag seen) (hw : Summable w)
    (i : ℕ) (pos : 0 < w i) (upper : ℕ → ℚ)
    (hu : ∀ s, (∑' j, picked (tag j) (w j)) ≤ (upper s : ℝ))
    (ulim : Tendsto (fun s => (upper s : ℝ)) atTop (𝓝 (∑' j, picked (tag j) (w j)))) :
    {b : Bool // b = true ↔ tag i = true} :=
  let r := threshold h i pos
  let d := reduction_data h e hw i r.property.1 r.property.2 upper hu ulim
  ⟨RealRecovery.recover _ _ _ _ d, RealRecovery.recover_iff d⟩

/-- Relative to the membership oracle, return an actual interval of any
requested positive rational width. No oracle for a proof enumeration is used. -/
def densityInterval (h : Names w q) (hw : Summable w) (full : ∑' i, w i = 1)
    (tag : ℕ → Bool) (ε : ℚ) (pos : 0 < ε) :
    {I : ℚ × ℚ // (I.1 : ℝ) ≤ ∑' i, picked (tag i) (w i) ∧
      (∑' i, picked (tag i) (w i)) ≤ (I.2 : ℝ) ∧ I.2 - I.1 < ε} :=
  let test : ℕ → Bool := fun s => decide ((window q tag s).2 - (window q tag s).1 < ε)
  have facts := window_correct h hw full tag
  have term : ∃ s, test s = true := by
    obtain ⟨s,hs⟩ := (facts.2.2.2 ε pos).exists
    exact ⟨s,decide_eq_true hs⟩
  let s := search test term
  ⟨window q tag s.val, (facts.1 s.val).1, (facts.1 s.val).2, of_decide_eq_true s.property⟩

end Density.Semicomputation
