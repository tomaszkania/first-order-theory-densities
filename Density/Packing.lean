import Density.Gap
import Density.InputSound
import Density.Prefix

/-! The finite disjoint families behind the lower ratio estimate. -/
namespace Density.Packing
open Density Gap Formula Filter
open scoped Topology BigOperators

theorem prefix_inj {v w : List Quant} {p q : Formula}
    (h : prefixNeg v p = prefixNeg w q) : v=w ∧ p=q := by
  induction v generalizing w with
  | nil => cases w with
    | nil => exact ⟨rfl, Formula.neg.inj h⟩
    | cons op w => cases op <;> cases h
  | cons op v ih => cases w with
    | nil => cases op <;> cases h
    | cons op' w =>
      cases op <;> cases op' <;> simp [prefixNeg] at h ⊢ <;> exact ih h

theorem prefix_size (w : List Quant) (p : Formula) :
    (prefixNeg w p).size = p.size + (w.length+1) := by
  induction w with
  | nil => rfl
  | cons op w ih => cases op <;> simp [prefixNeg, Formula.size, ih] <;> omega

private theorem scoped_mono {p : Formula} {m n : ℕ} (hmn : m ≤ n) (hp : p.Scoped m) :
    p.Scoped n := by
  induction p generalizing m n with
  | mem => exact ⟨Nat.lt_of_lt_of_le hp.1 hmn, Nat.lt_of_lt_of_le hp.2 hmn⟩
  | neg _ ih => exact ih hmn hp
  | conj _ _ ih jh | disj _ _ ih jh => exact ⟨ih hmn hp.1, jh hmn hp.2⟩
  | all _ ih | ex _ ih => exact ih (Nat.succ_le_succ hmn) hp

theorem prefix_scoped {p : Formula} {m : ℕ} (w : List Quant) (hp : p.Scoped m) :
    (prefixNeg w p).Scoped m := by
  induction w generalizing m with
  | nil => exact hp
  | cons op w ih => cases op <;> exact ih (scoped_mono (Nat.le_succ _) hp)

def yes (Q H : ℕ) (p : Formula) : Prop := classify p Q H = .yes
def no (Q H : ℕ) (p : Formula) : Prop := classify p Q H = .no

def missing (U : Formula → Prop) (Q H : ℕ) (p : Formula) : Prop := U p ∧ ¬yes Q H p

def imagePred (U : Formula → Prop) (Q H : ℕ) (w : List Quant) (q : Formula) : Prop :=
  ∃ p, p.Scoped 0 ∧ missing U Q H p ∧ q = prefixNeg w p

private theorem mem_th {P : Formula → Prop} {n : ℕ} {p : Formula} :
    p ∈ theorems P n ↔ p.Scoped 0 ∧ p.size = n ∧ P p := by
  classical simp [theorems, mem_sentences, and_assoc]

theorem image_count (U : Formula → Prop) (Q H n : ℕ) (w : List Quant) :
    (theorems (imagePred U Q H w) (n+(w.length+1))).card = (theorems (missing U Q H) n).card := by
  classical
  have heq : theorems (imagePred U Q H w) (n+(w.length+1)) =
      (theorems (missing U Q H) n).image (prefixNeg w) := by
    ext x
    constructor
    · intro hx
      obtain ⟨_, sz, p, sc, hm, rfl⟩ := mem_th.mp hx
      rw [prefix_size] at sz
      exact Finset.mem_image.mpr ⟨p, mem_th.mpr ⟨sc, by omega, hm⟩, rfl⟩
    · intro hx
      obtain ⟨p, hs, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨sc, sz, hm⟩ := mem_th.mp hs
      exact mem_th.mpr ⟨prefix_scoped w sc, by rw [prefix_size, sz], p, sc, hm, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (prefix_inj h).2)]

private theorem missing_card {U : Formula → Prop} {Q H : ℕ}
    (known : ∀ p, p.Scoped 0 → yes Q H p → U p) (n : ℕ) :
    (theorems (missing U Q H) n).card = (theorems U n).card - (theorems (yes Q H) n).card := by
  classical
  have hsub : theorems (yes Q H) n ⊆ theorems U n := by
    intro p hp
    obtain ⟨hsc, hsz, hy⟩ := mem_th.mp hp
    exact mem_th.mpr ⟨hsc,hsz,known p hsc hy⟩
  rw [← Finset.card_sdiff hsub]
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_sdiff,mem_th,missing]
  tauto

/-- One finite packing, at one size, prior to any limit. True classifier labels
must be provable, false labels incompatible with the stronger theory, and a
negated closed theorem under vacuous quantifiers cannot be a theorem. -/
theorem packed_at_size {U : Formula → Prop} (Q H n : ℕ) (W : Finset (List Quant))
    (falseOut : ∀ p, p.Scoped 0 → no Q H p → ¬U p)
    (prefixOut : ∀ w p, p.Scoped 0 → U p → ¬U (prefixNeg w p)) :
    (theorems U n).card + (theorems (no Q H) n).card +
      (∑ w ∈ W, (theorems (imagePred U Q H w) n).card) ≤ (sentences n).card := by
  classical
  let A := theorems U n
  let B := theorems (no Q H) n
  let C := fun w => theorems (imagePred U Q H w) n
  have dAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p ha hb
    exact falseOut p (mem_th.mp hb).1 (mem_th.mp hb).2.2 (mem_th.mp ha).2.2
  have dC : W.toSet.PairwiseDisjoint C := by
    intro v _ w _ hne
    apply Finset.disjoint_left.mpr
    intro x hv hw
    obtain ⟨p, _, _, hp⟩ := (mem_th.mp hv).2.2
    obtain ⟨q, _, _, hq⟩ := (mem_th.mp hw).2.2
    exact hne (prefix_inj (hp.symm.trans hq)).1
  have dABC : Disjoint (A ∪ B) (W.biUnion C) := by
    apply Finset.disjoint_left.mpr
    intro p hab hc
    obtain ⟨w, _, hx⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨x, sc, ⟨hu, hnot⟩, rfl⟩ := (mem_th.mp hx).2.2
    cases Finset.mem_union.mp hab with
    | inl h => exact prefixOut w x sc hu (mem_th.mp h).2.2
    | inr h =>
      have hunk : classify x Q H = .unknown := by
        cases hh : classify x Q H with
        | unknown => rfl
        | yes => exact False.elim (hnot hh)
        | no => exact False.elim (falseOut x sc hh hu)
      have hp := prefixNeg_unknown w x sc Q H hunk
      have hno : classify (prefixNeg w x) Q H = .no := (mem_th.mp h).2.2
      rw [hp] at hno
      contradiction
  have hsub : (A ∪ B) ∪ (W.biUnion C) ⊆ sentences n := by
    intro x hx
    have rule (D : Formula → Prop) (h : x ∈ theorems D n) : x ∈ sentences n :=
      mem_sentences.mpr ⟨(mem_th.mp h).1,(mem_th.mp h).2.1⟩
    rcases Finset.mem_union.mp hx with hab | hc
    · rcases Finset.mem_union.mp hab with ha | hb
      · exact rule _ ha
      · exact rule _ hb
    · obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp hc
      exact rule _ hw
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint dABC, Finset.card_union_of_disjoint dAB, Finset.card_biUnion dC] at hcard
  exact hcard

/-- All quantifier words of exactly k letters. -/
def words : ℕ → Finset (List Quant)
  | 0 => {[]}
  | k+1 => (words k).image (List.cons .univ) ∪ (words k).image (List.cons .exist)

theorem word_length {w : List Quant} {k : ℕ} (h : w ∈ words k) : w.length = k := by
  induction k generalizing w with
  | zero =>
    have heq : w=[] := Finset.mem_singleton.mp h
    simp [heq]
  | succ k ih =>
    rcases Finset.mem_union.mp h with hv | hv <;>
      obtain ⟨v, hw, rfl⟩ := Finset.mem_image.mp hv <;> simp [ih hw]

theorem words_card (k : ℕ) : (words k).card = 2^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    have dis : Disjoint ((words k).image (List.cons .univ)) ((words k).image (List.cons .exist)) := by
      apply Finset.disjoint_left.mpr
      intro w h1 h2
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨u, _, heq⟩ := Finset.mem_image.mp h2
      cases heq
    rw [words,Finset.card_union_of_disjoint dis,
      Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih, pow_succ]
    omega

noncomputable def frequency (P : Formula → Prop) (n : ℕ) : ℝ := theoremCount P n / totalCount n

private theorem missing_limit {U : Formula → Prop} {Q H : ℕ} {a u : ℝ}
    (hU : Tendsto (frequency U) atTop (𝓝 u)) (ha : Tendsto (frequency (yes Q H)) atTop (𝓝 a))
    (known : ∀ p, p.Scoped 0 → yes Q H p → U p) :
    Tendsto (frequency (missing U Q H)) atTop (𝓝 (u-a)) := by
  apply (hU.sub ha).congr
  intro n
  have hsub : theorems (yes Q H) n ⊆ theorems U n := by
    intro p hp
    obtain ⟨sc, sz, hy⟩ := mem_th.mp hp
    exact mem_th.mpr ⟨sc,sz,known p sc hy⟩
  unfold frequency theoremCount
  rw [missing_card known, Nat.cast_sub (Finset.card_le_card hsub), sub_div]

private theorem total_eventually_pos {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hF : Tendsto (Ratio.amplitude ρ totalCount) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 0 < totalCount n := by
  filter_upwards [hF.eventually_const_lt hc] with n hn
  by_contra! hn'
  exact hn.not_ge (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn'
      (pow_nonneg hρ.le n)) (Nat.cast_nonneg n)) (Real.sqrt_nonneg _))

/-- Prepend exactly as many negations as there are remaining Boolean steps. -/
private def pad : ℕ → Formula → Formula
  | 0, p => p
  | h+1, p => .neg (pad h p)

private theorem pad_unknown (Q H : ℕ) (p : Formula) : classify (pad H p) Q H = .unknown := by
  induction H with
  | zero => cases Q <;> cases p <;> rfl
  | succ h ih => cases Q with
    | zero => rfl
    | succ q => simp only [pad, classify, ih, Label.neg]

private theorem pad_size (H : ℕ) (p : Formula) : (pad H p).size = p.size+H := by
  induction H with
  | zero => rfl
  | succ h ih => simp only [pad, Formula.size, ih]; omega

private theorem pad_scoped (H : ℕ) {p : Formula} (hp : p.Scoped 0) : (pad H p).Scoped 0 := by
  induction H with
  | zero => exact hp
  | succ _ ih => exact ih

private theorem pad_injective (H : ℕ) : Function.Injective (pad H) := by
  induction H with
  | zero => exact fun _ _ h => h
  | succ _ ih => exact fun _ _ heq => ih (Formula.neg.inj heq)

private theorem finite_unknown_gap (Q H n : ℕ) :
    (theorems (yes Q H) (n+H)).card + (theorems (no Q H) (n+H)).card +
      (sentences n).card ≤ (sentences (n+H)).card := by
  classical
  let A := theorems (yes Q H) (n+H)
  let B := theorems (no Q H) (n+H)
  let C := (sentences n).image (pad H)
  have dAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p ha hb
    have hy : classify p Q H = .yes := (mem_th.mp ha).2.2
    have hn : classify p Q H = .no := (mem_th.mp hb).2.2
    rw [hy] at hn
    contradiction
  have dC : Disjoint (A∪B) C := by
    apply Finset.disjoint_left.mpr
    intro p hab hc
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hc
    rcases Finset.mem_union.mp hab with ha|hb
    · have h : classify (pad H q) Q H = .yes := (mem_th.mp ha).2.2
      rw [pad_unknown] at h
      contradiction
    · have h : classify (pad H q) Q H = .no := (mem_th.mp hb).2.2
      rw [pad_unknown] at h
      contradiction
  have hsub : (A∪B)∪C ⊆ sentences (n+H) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hab|hc
    · rcases Finset.mem_union.mp hab with ha|hb
      · exact (Finset.mem_filter.mp ha).1
      · exact (Finset.mem_filter.mp hb).1
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hsc,hsz⟩ := mem_sentences.mp hq
      exact mem_sentences.mpr ⟨pad_scoped H hsc,by rw [pad_size,hsz]⟩
  have hn := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint dC,Finset.card_union_of_disjoint dAB] at hn
  simpa only [A,B,C,Finset.card_image_of_injective _ (pad_injective H)] using hn

/-- Regardless of the quantifier budget, a Boolean counter H leaves a family
of limiting density at least ρ^H unknown. Thus the strict monotonicity domain
is a consequence of the classifier, not a numerical assumption. -/
theorem unknown_mass (Q H : ℕ) {ρ c a b : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (asymp : Tendsto (Ratio.amplitude ρ totalCount) atTop (𝓝 c))
    (alim : Tendsto (frequency (yes Q H)) atTop (𝓝 a))
    (blim : Tendsto (frequency (no Q H)) atTop (𝓝 b)) :
    a+b+ρ^H ≤ 1 := by
  have shift : Tendsto (fun n => totalCount n / totalCount (n+H)) atTop (𝓝 (ρ^H)) := by
    simpa [hc.ne'] using Ratio.fixed_shift H hρ hc.ne' asymp asymp
  have pos : ∀ᶠ n : ℕ in atTop, 0 < totalCount (n+H) :=
    (tendsto_add_atTop_iff_nat (f := id) H).2 tendsto_id (total_eventually_pos hρ hc asymp)
  apply le_of_tendsto_of_tendsto ((((tendsto_add_atTop_iff_nat H).2 alim).add
      ((tendsto_add_atTop_iff_nat H).2 blim)).add shift) tendsto_const_nhds
  filter_upwards [pos] with n hn
  change frequency (yes Q H) (n+H) + frequency (no Q H) (n+H) +
    totalCount n / totalCount (n+H) ≤ 1
  simp only [frequency, ← add_div]
  apply (div_le_one hn).2
  unfold theoremCount totalCount
  exact_mod_cast finite_unknown_gap Q H n

theorem image_limit {U : Formula → Prop} {Q H : ℕ} {ρ c a u : ℝ}
    (w : List Quant) (hρ : 0 < ρ) (hc : 0 < c)
    (hF : Tendsto (Ratio.amplitude ρ totalCount) atTop (𝓝 c))
    (hU : Tendsto (frequency U) atTop (𝓝 u)) (ha : Tendsto (frequency (yes Q H)) atTop (𝓝 a))
    (known : ∀ p, p.Scoped 0 → yes Q H p → U p) :
    Tendsto (frequency (imagePred U Q H w)) atTop (𝓝 ((u-a)*ρ^(w.length+1))) := by
  let s := w.length+1
  have hr : Tendsto (fun n => totalCount n / totalCount (n+s)) atTop (𝓝 (ρ^s)) := by
    simpa [hc.ne'] using Ratio.fixed_shift s hρ hc.ne' hF hF
  apply (tendsto_add_atTop_iff_nat s).1
  apply Filter.Tendsto.congr' _ ((missing_limit hU ha known).mul hr)
  filter_upwards [total_eventually_pos hρ hc hF] with n hn
  unfold frequency theoremCount
  simp only [s, image_count]
  field_simp [hn.ne']

private theorem pack_set_limit {U : Formula → Prop} {Q H : ℕ} {ρ c a b u : ℝ}
    (W : Finset (List Quant)) (hρ : 0 < ρ) (hc : 0 < c)
    (hF : Tendsto (Ratio.amplitude ρ totalCount) atTop (𝓝 c))
    (hU : Tendsto (frequency U) atTop (𝓝 u)) (ha : Tendsto (frequency (yes Q H)) atTop (𝓝 a))
    (hb : Tendsto (frequency (no Q H)) atTop (𝓝 b))
    (known : ∀ p, p.Scoped 0 → yes Q H p → U p)
    (falseOut : ∀ p, p.Scoped 0 → no Q H p → ¬U p)
    (prefixOut : ∀ w p, p.Scoped 0 → U p → ¬U (prefixNeg w p)) :
    u+b+∑ w ∈ W, (u-a)*ρ^(w.length+1) ≤ 1 := by
  have hsum := tendsto_finset_sum W (fun w _ => image_limit w hρ hc hF hU ha known)
  apply le_of_tendsto_of_tendsto ((hU.add hb).add hsum) tendsto_const_nhds
  filter_upwards [total_eventually_pos hρ hc hF] with n hn
  change frequency U n + frequency (no Q H) n +
    (∑ w ∈ W, frequency (imagePred U Q H w) n) ≤ 1
  simp only [frequency, div_eq_mul_inv, ← Finset.sum_mul, ← add_mul]
  rw [← div_eq_mul_inv]
  apply (div_le_one hn).2
  unfold theoremCount totalCount
  exact_mod_cast packed_at_size Q H n W falseOut prefixOut

/-- The finite-prefix inequality used by the numerical lower bound follows
from an actual packing of finite sentence sets, for every length bound K. -/
theorem finite_prefix_limit {U : Formula → Prop} {Q H : ℕ} {ρ c a b u : ℝ}
    (K : ℕ) (hρ : 0 < ρ) (hc : 0 < c)
    (hF : Tendsto (Ratio.amplitude ρ totalCount) atTop (𝓝 c))
    (hU : Tendsto (frequency U) atTop (𝓝 u)) (ha : Tendsto (frequency (yes Q H)) atTop (𝓝 a))
    (hb : Tendsto (frequency (no Q H)) atTop (𝓝 b))
    (known : ∀ p, p.Scoped 0 → yes Q H p → U p)
    (falseOut : ∀ p, p.Scoped 0 → no Q H p → ¬U p)
    (prefixOut : ∀ w p, p.Scoped 0 → U p → ¬U (prefixNeg w p)) :
    u+b+(∑ k ∈ Finset.range K, (2:ℝ)^k * ρ^(k+1))*(u-a) ≤ 1 := by
  classical
  have dis : (Finset.range K).toSet.PairwiseDisjoint words := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro w hi hj
    exact hne ((word_length hi).symm.trans (word_length hj))
  have h := pack_set_limit ((Finset.range K).biUnion words) hρ hc hF hU ha hb known falseOut prefixOut
  rw [Finset.sum_biUnion dis] at h
  rw [Finset.sum_mul]
  convert h using 2
  apply Finset.sum_congr rfl
  intro k _
  calc
    (2:ℝ)^k * ρ^(k+1) * (u-a) = ∑ _w ∈ words k, (u-a)*ρ^(k+1) := by
      simp [words_card, nsmul_eq_mul]; ring
    _ = _ := Finset.sum_congr rfl (fun w hw => by rw [word_length hw])

universe v

/-- A first-order relation with a nonempty domain, presented by a base point. -/
structure RelModel where
  carrier : Type v
  point : carrier
  rel : carrier → carrier → Prop

/-- Semantic consequence in a class of models. Restriction to sentences occurs
in the finite counts; this predicate may also be evaluated on open formulae. -/
def theoryOf (K : RelModel.{v} → Prop) (p : Formula) : Prop :=
  ∀ M, K M → ∀ v, p.eval M.rel v

def irreflSentence : Formula := .all (.neg (.mem 0 0))
def containerSentence : Formula := .all (.ex (.mem 1 0))

private theorem prefix_false {M : RelModel} {p : Formula}
    (hp : ∀ a, p.eval M.rel a) (w : List Quant) (v : Nat → M.carrier) :
    ¬ (prefixNeg w p).eval M.rel v := by
  induction w generalizing v with
  | nil => exact fun h => h (hp v)
  | cons op w ih =>
    cases op with
    | univ => intro h; exact ih _ (h M.point)
    | exist => rintro ⟨x, hx⟩; exact ih _ hx

/-- The semantic two-axiom hypotheses imply both a ≤ t and the geometric
packing inequality. No asymptotic density is assigned to an infinite union. -/
theorem model_packing (T U : RelModel.{v} → Prop) (Q H : ℕ)
    (extension : ∀ M, U M → T M) (consistent : ∃ M, U M)
    (irreflexive : theoryOf T irreflSentence) (containers : theoryOf T containerSentence)
    {ρ c a b t u : ℝ} (hρ : 0 < ρ) (hsmall : 2*ρ < 1) (hc : 0 < c)
    (asymp : Tendsto (Ratio.amplitude ρ totalCount) atTop (𝓝 c))
    (tlim : Tendsto (frequency (theoryOf T)) atTop (𝓝 t))
    (ulim : Tendsto (frequency (theoryOf U)) atTop (𝓝 u))
    (alim : Tendsto (frequency (yes Q H)) atTop (𝓝 a))
    (blim : Tendsto (frequency (no Q H)) atTop (𝓝 b))
    : a ≤ t ∧ u+b+(ρ/(1-2*ρ))*(u-a) ≤ 1 := by
  classical
  have base (M) (hM : T M) : (∀ x, ¬M.rel x x) ∧ (∀ y, ∃ x, M.rel y x) :=
    ⟨irreflexive M hM (fun _ => M.point), containers M hM (fun _ => M.point)⟩
  have known : ∀ p, yes Q H p → theoryOf T p := by
    intro p hy M hM env
    have ht := classify_sound (base M hM).1 (base M hM).2 p env Q H
    change classify p Q H = .yes at hy
    rw [hy] at ht
    exact ht
  have sub : ∀ p, theoryOf T p → theoryOf U p :=
    fun _ hp M hM => hp M (extension M hM)
  have hat : a ≤ t := by
    apply le_of_tendsto_of_tendsto' alim tlim
    intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold theoremCount
    exact_mod_cast Finset.card_le_card (theorems_mono known n)
  obtain ⟨M,hM⟩ := consistent
  refine ⟨hat, Ratio.prefix_packing hρ.le hsmall ?_⟩
  intro K
  apply finite_prefix_limit K hρ hc asymp ulim alim blim (fun p _ hy => sub p (known p hy))
  · intro p _ hno hprov
    let env := fun _ : ℕ => M.point
    have ht := classify_sound (base M (extension M hM)).1 (base M (extension M hM)).2 p env Q H
    change classify p Q H = .no at hno
    rw [hno] at ht
    exact ht (hprov M hM env)
  · intro w p _ hp hpr
    exact prefix_false (hp M hM) w (fun _ => M.point) (hpr M hM (fun _ => M.point))

/-- The strengthened lower bound for concrete semantic theorem counts.
The numerical estimate uses the kernel-checked 120×120 recurrence. The
inputs are the scalar counting and balance identities, size and classified
density limits, and their agreement with the amplitude recurrence.
Boolean budget 120 is represented by the classifier counter 121. -/
theorem concrete_lower_bound (W : InputSound.Model) (T U : RelModel.{v} → Prop)
    (extension : ∀ M, U M → T M) (consistent : ∃ M, U M)
    (irreflexive : theoryOf T irreflSentence) (containers : theoryOf T containerSentence)
    {c a b t u : ℝ} (hc : 0 < c) (hu : 0 < u)
    (asymp : Tendsto (Ratio.amplitude W.r totalCount) atTop (𝓝 c))
    (tlim : Tendsto (frequency (theoryOf T)) atTop (𝓝 t))
    (ulim : Tendsto (frequency (theoryOf U)) atTop (𝓝 u))
    (alim : Tendsto (frequency (yes 120 121)) atTop (𝓝 a))
    (blim : Tendsto (frequency (no 120 121)) atTop (𝓝 b))
    (labels : GridBounds.exactAmplitudes W.r (((List.range 120).map (InputSound.coefficient W)).reverse)
        120 120 = (a,b)) :
    (76097779:ℝ)/100000000 < t/u := by
  obtain ⟨hat, hp⟩ := model_packing T U 120 121 extension consistent irreflexive containers
    (InputSound.rpos W) (by linarith only [InputSound.rsmall W]) hc asymp tlim ulim alim blim
  have gap := unknown_mass 120 121 (InputSound.rpos W) hc asymp alim blim
  have pos : 0 < W.r^121 := pow_pos (InputSound.rpos W) _
  exact InputSound.lower_bound W labels hat hu (by linarith only [gap,pos]) hp

end Density.Packing
