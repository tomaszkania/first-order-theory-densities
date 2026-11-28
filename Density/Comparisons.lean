import Density.Packing
import Density.Choice

/-! Consequences for the set-theoretic examples. The ordinary set-theoretic
input is explicit: there is no formalisation here of forcing, incompleteness
or the construction of the large-cardinal models. -/
namespace Density.Comparisons
open Density Formula Witness Packing Gap Filter
open scoped Topology

universe v

/-- Identification of the two classifier limits with the recurrence. -/
def ClassifierLimits (W : InputSound.Model) (a b : ℝ) : Prop :=
  GridBounds.exactAmplitudes W.r (((List.range 120).map (InputSound.coefficient W)).reverse)
      120 120 = (a,b)

/-- The analytic inputs shared by all theory comparisons in this syntax. -/
structure SyntaxInput where
  W : InputSound.Model
  c : ℝ
  a : ℝ
  b : ℝ
  cpos : 0 < c
  asymp : Tendsto (Ratio.amplitude W.r totalCount) atTop (𝓝 c)
  alim : Tendsto (frequency (yes 120 121)) atTop (𝓝 a)
  blim : Tendsto (frequency (no 120 121)) atTop (𝓝 b)
  labels : ClassifierLimits W a b

/-- Existence and positivity of a limiting theorem density, from Theorems A–B. -/
structure TheoryDensity (K : RelModel.{v} → Prop) where
  value : ℝ
  pos : 0 < value
  limit : Tendsto (frequency (theoryOf K)) atTop (𝓝 value)

private theorem conjunctionRules (K : RelModel.{v} → Prop) : ConjunctionRules (theoryOf K) :=
  ⟨fun hp hq M hM v => ⟨hp M hM v,hq M hM v⟩,fun h M hM v => (h M hM v).1⟩

/-- The two inequalities together for an arbitrary separating sentence. -/
theorem two_sided (I : SyntaxInput) {T U : RelModel.{v} → Prop}
    (t : TheoryDensity T) (u : TheoryDensity U)
    (extension : ∀ M, U M → T M) (consistent : ∃ M, U M)
    (irr : theoryOf T irreflSentence) (cnt : theoryOf T containerSentence)
    {p : Formula} (closed : p.Scoped 0) (inside : theoryOf U p) (outside : ¬theoryOf T p) :
    (76097779:ℝ)/100000000 < t.value/u.value ∧ t.value/u.value ≤ 1-I.W.r^(p.size+1) := by
  constructor
  · exact concrete_lower_bound I.W T U extension consistent irr cnt I.cpos u.pos
      I.asymp t.limit u.limit I.alim I.blim I.labels
  · exact upper_ratio (conjunctionRules T) (conjunctionRules U)
      (fun _ h M hM => h M (extension M hM)) closed inside outside (InputSound.rpos I.W)
      I.cpos u.pos I.asymp t.limit u.limit

/-- ZF versus ZFC, in ordinary extensional models (or their quotients).
The two model assumptions express the external facts used: ZFC has graph
choice, and there is a ZF model without it. -/
theorem choice_comparison (I : SyntaxInput) {ZF ZFC : RelModel.{v} → Prop}
    (t : TheoryDensity ZF) (u : TheoryDensity ZFC)
    (extension : ∀ M, ZFC M → ZF M) (consistent : ∃ M, ZFC M)
    (irr : theoryOf ZF irreflSentence) (cnt : theoryOf ZF containerSentence)
    (sg : ∀ M, ZF M → HasSingletons M.rel)
    (tags : ∀ M, ZF M → Choice.TagSets M.rel)
    (ac : ∀ M (h : ZFC M), Choice.GraphChoice M.rel (tags M (extension M h)).pair)
    (independence : ∃ M, ∃ h : ZF M, ¬ Choice.GraphChoice M.rel (tags M h).pair) :
    (76097779:ℝ)/100000000 < t.value/u.value ∧
      t.value/u.value ≤ 1-I.W.r^96 ∧ 1-I.W.r^96 < 1 := by
  have inside : theoryOf ZFC choiceSentence := fun M h v =>
    (Choice.choice95_iff_graphChoice (sg M (extension M h)) (tags M (extension M h)) v).2 (ac M h)
  have outside : ¬ theoryOf ZF choiceSentence := by
    rintro hyp
    obtain ⟨M,h,neg⟩ := independence
    exact neg ((Choice.choice95_iff_graphChoice (sg M h) (tags M h) (fun _ => M.point)).1
      (hyp M h (fun _ => M.point)))
  obtain ⟨lo,hi⟩ := two_sided I t u extension consistent irr cnt choiceSentence_closed inside outside
  exact ⟨lo,hi,sub_lt_self _ (pow_pos (InputSound.rpos I.W) _)⟩

/-- Logical data for one link in a proper extension chain. -/
structure Proper (T U : RelModel.{v} → Prop) where
  extension : ∀ M, U M → T M
  p : Formula
  closed : p.Scoped 0
  inside : theoryOf U p
  outside : ¬theoryOf T p

private theorem strict_step (I : SyntaxInput) {T U : RelModel.{v} → Prop}
    (t : TheoryDensity T) (u : TheoryDensity U) (e : Proper T U) : t.value < u.value := by
  have h := upper_ratio (conjunctionRules T) (conjunctionRules U)
      (fun _ h M hM => h M (e.extension M hM)) e.closed e.inside e.outside (InputSound.rpos I.W)
      I.cpos u.pos I.asymp t.limit u.limit
  exact (div_lt_one u.pos).1 (lt_of_le_of_lt h (sub_lt_self _ (pow_pos (InputSound.rpos I.W) _)))

/-- ZFC, inaccessible, measurable and supercompact. The three proper
extension witnesses are supplied by the set-theoretic argument of §7. The
lower bound is applied only once, to the two endpoints. -/
theorem large_cardinal_chain (I : SyntaxInput) {Z Inacc Meas Super : RelModel.{v} → Prop}
    (z : TheoryDensity Z) (i : TheoryDensity Inacc) (m : TheoryDensity Meas) (s : TheoryDensity Super)
    (ZI : Proper Z Inacc) (IM : Proper Inacc Meas) (MS : Proper Meas Super)
    (consistent : ∃ M, Super M) (irr : theoryOf Z irreflSentence) (cnt : theoryOf Z containerSentence) :
    z.value < i.value ∧ i.value < m.value ∧ m.value < s.value ∧
    z.value/i.value < 1 ∧ z.value/m.value < z.value/i.value ∧
    z.value/s.value < z.value/m.value ∧ (76097779:ℝ)/100000000 < z.value/s.value := by
  have hzi := strict_step I z i ZI
  have him := strict_step I i m IM
  have hms := strict_step I m s MS
  exact ⟨hzi,him,hms,(div_lt_one i.pos).2 hzi,div_lt_div_of_pos_left z.pos i.pos him,
    div_lt_div_of_pos_left z.pos m.pos hms,concrete_lower_bound I.W Z Super
      (fun M hM => ZI.extension M (IM.extension M (MS.extension M hM))) consistent irr cnt
      I.cpos s.pos I.asymp z.limit s.limit I.alim I.blim I.labels⟩

end Density.Comparisons
