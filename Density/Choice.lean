import Density.Witness

/-! The tagged-family proof of choice, working internally with a membership
relation. The closure hypotheses describe only the particular definable sets
needed in this argument, not separation for arbitrary external predicates. -/
namespace Density.Choice
open Density Density.Witness

/-- Ordered pairs, tagged copies, and three definable set constructions in ZF. -/
structure TagSets (R : α → α → Prop) where
  pair : α → α → α
  pair_inj : ∀ {a x b y}, pair a x = pair b y → a=b ∧ x=y
  fiber : α → α
  mem_fiber : ∀ z a, R z (fiber a) ↔ ∃ x, R x a ∧ z=pair a x
  family : ∀ A, ∃ F, ∀ f, R f F ↔ ∃ a, R a A ∧ f=fiber a
  restrictTags : ∀ A Y, ∃ G, ∀ z, R z G ↔ R z Y ∧ ∃ a x, R a A ∧ R x a ∧ z=pair a x
  nonemptyMembers : ∀ A, ∃ B, ∀ a, R a B ↔ R a A ∧ ∃ x, R x a
  rangeSet : ∀ G, ∃ Y, ∀ x, R x Y ↔ ∃ a, R (pair a x) G

/-- Every family of nonempty sets has a choice function coded by its graph. -/
def GraphChoice (R : α → α → Prop) (p : α → α → α) : Prop :=
  ∀ A, (∀ a, R a A → ∃ x, R x a) → ∃ G,
    (∀ z, R z G → ∃ a x, R a A ∧ R x a ∧ z=p a x) ∧
    ∀ a, R a A → ∃ x, R x a ∧ R (p a x) G ∧ ∀ y, R (p a y) G → y=x

theorem selectors_iff_graphs {R : α → α → Prop} (t : TagSets R) :
    SelectorChoice R ↔ GraphChoice R t.pair := by
  constructor
  · intro sel A hA
    obtain ⟨F,hF⟩ := t.family A
    have dis : DisjointFamily R F := by
      intro f g hf hg hz
      obtain ⟨a,ha,rfl⟩ := (hF _).mp hf
      obtain ⟨b,hb,rfl⟩ := (hF _).mp hg
      obtain ⟨z,hza,hzb⟩ := hz
      obtain ⟨x,_,hx⟩ := (t.mem_fiber _ _).mp hza
      obtain ⟨y,_,hy⟩ := (t.mem_fiber _ _).mp hzb
      exact congrArg t.fiber (t.pair_inj (hx.symm.trans hy)).1
    obtain ⟨Y,hY⟩ := sel F dis
    obtain ⟨G,hG⟩ := t.restrictTags A Y
    refine ⟨G,fun z hz => ((hG z).mp hz).2,?_⟩
    intro a ha
    obtain ⟨v,hv⟩ := hA a ha
    obtain ⟨z,hza,hzY,uniq⟩ := hY (t.fiber a) ((hF _).mpr ⟨a,ha,rfl⟩)
      ⟨t.pair a v,(t.mem_fiber _ _).mpr ⟨v,hv,rfl⟩⟩
    obtain ⟨x,hx,rfl⟩ := (t.mem_fiber _ _).mp hza
    refine ⟨x,hx,(hG _).mpr ⟨hzY,a,x,ha,hx,rfl⟩,?_⟩
    intro y hgy
    obtain ⟨hyY,b,v,hb,hv,he⟩ := (hG _).mp hgy
    obtain ⟨rfl,rfl⟩ := t.pair_inj he
    exact (t.pair_inj (uniq _ ((t.mem_fiber _ _).mpr ⟨y,hv,rfl⟩) hyY)).2
  · intro gc A dis
    obtain ⟨B,hB⟩ := t.nonemptyMembers A
    obtain ⟨G,hpair,hpick⟩ := gc B (fun a ha => ((hB a).mp ha).2)
    obtain ⟨Y,hY⟩ := t.rangeSet G
    refine ⟨Y,?_⟩
    intro a ha ne
    obtain ⟨x,hxa,hxg,hxuniq⟩ := hpick a ((hB _).mpr ⟨ha,ne⟩)
    refine ⟨x,hxa,(hY x).mpr ⟨a,hxg⟩,?_⟩
    intro y hya hyY
    obtain ⟨b,hby⟩ := (hY y).mp hyY
    obtain ⟨c,z,hc,hz,he⟩ := hpair _ hby
    obtain ⟨rfl,rfl⟩ := t.pair_inj he
    have heq : a=b := dis _ _ ha ((hB b).mp hc).1 ⟨y,hya,hz⟩
    exact hxuniq y (heq ▸ hby)

theorem choice95_iff_graphChoice {R : α → α → Prop} (sg : HasSingletons R)
    (t : TagSets R) (v : Nat → α) :
    choiceSentence.eval R v ↔ GraphChoice R t.pair :=
  (eval_choiceSentence_iff sg v).trans (selectors_iff_graphs t)

end Density.Choice
