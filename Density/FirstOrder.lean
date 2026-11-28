import Density.GeneralSupport

/-! Concrete first-order instantiation for arbitrary primitive Boolean
connectives. Semantic equivalence is tested in all structures and assignments
in any chosen universe. Domains with an assignment are necessarily nonempty;
every nonempty domain admits an assignment. -/
namespace Density.FirstOrder

open Density.Basis Density.AritySyntax

inductive Head (Op : Type u) where
  | mem (i j : Nat)
  | all | ex
  | boolean (o : Op)
  deriving DecidableEq

def rank {Op : Type u} (ar : Op → Nat) : Head Op → Nat
  | .mem _ _ => 0
  | .all | .ex => 1
  | .boolean o => ar o

structure State where
  Dom : Type u
  rel : Dom → Dom → Prop
  val : Nat → Dom

def State.assign (ω : State) (x : ω.Dom) : State :=
  { ω with val := fun | 0 => x | n+1 => ω.val n }

private noncomputable def truthOf (P : Prop) : Bool := @decide P (Classical.propDecidable P)

variable {Op : Type u} {ar : Op → Nat}
abbrev Form (ar : Op → Nat) := Tree (rank ar)

noncomputable def eval (F : (o : Op) → Cube (ar o) → Bool) : Form ar → State.{w} → Bool
  | .node (.mem i j) _, ω => truthOf (ω.rel (ω.val i) (ω.val j))
  | .node .all v, ω => truthOf (∀ x, eval F (v ⟨0,Nat.zero_lt_succ 0⟩) (ω.assign x) = true)
  | .node .ex v, ω => truthOf (∃ x, eval F (v ⟨0,Nat.zero_lt_succ 0⟩) (ω.assign x) = true)
  | .node (.boolean o) v, ω => F o (tabulate (ar o) (fun i => eval F (v i) ω))

/-- Node congruence uses equivalence at *all* assignments; it is thus valid
under quantifiers as well as under the Boolean primitives. -/
theorem node_congr (F : (o : Op) → Cube (ar o) → Bool) (s : Head Op)
    (v v' : Fin (rank ar s) → Form ar)
    (h : ∀ i (ω : State.{w}), eval F (v i) ω = eval F (v' i) ω)
    (ω : State.{w}) : eval F (.node s v) ω = eval F (.node s v') ω := by
  cases s <;> simp [eval, h]

theorem frame_congr (F : (o : Op) → Cube (ar o) → Bool) (a : Frame (rank ar))
    {f g : Form ar} (h : ∀ ω : State.{w}, eval F f ω = eval F g ω)
    (ω : State.{w}) : eval F (a.fill f) ω = eval F (a.fill g) ω := by
  apply node_congr
  intro j ω'
  change eval F (if h : j = a.pos then f else a.side j h) ω' =
    eval F (if h : j = a.pos then g else a.side j h) ω'
  by_cases e : j = a.pos <;> simp [e, h]

private def rootOK (m : Nat) : Head Op → Prop
  | .mem i j => i < m ∧ j < m
  | _ => True

def childDepth (m : Nat) : Head Op → Nat
  | .all | .ex => m+1
  | _ => m

/-- Well-scoped de Bruijn formula at ambient depth m. -/
def Scoped : Form ar → Nat → Prop
  | .node s v, m => rootOK m s ∧ ∀ i, Scoped (v i) (childDepth m s)

def FrameOK (a : Frame (rank ar)) (m : Nat) : Prop :=
  rootOK m a.symbol ∧ ∀ j hj, Scoped (a.side j hj) (childDepth m a.symbol)

theorem frame_scope (a : Frame (rank ar)) (f : Form ar) (m : Nat) :
    Scoped (a.fill f) m ↔ FrameOK a m ∧ Scoped f (childDepth m a.symbol) := by
  change (rootOK m a.symbol ∧ ∀ j,
    Scoped (if h : j = a.pos then f else a.side j h) (childDepth m a.symbol)) ↔ _
  constructor
  · rintro ⟨hr, hc⟩
    exact ⟨⟨hr, fun j hj => by simpa [hj] using hc j⟩, by simpa using hc a.pos⟩
  · rintro ⟨⟨hr, hc⟩, hf⟩
    refine ⟨hr,fun j => ?_⟩
    by_cases hj : j = a.pos
    · simpa [hj] using hf
    · simpa [hj] using hc j hj

def holeDepth {E : Frame (rank ar)} : Terminal E → Nat → Nat
  | .stop, m => childDepth m E.symbol
  | .more a _ t, m => holeDepth t (childDepth m a.symbol)

def Admissible {E : Frame (rank ar)} : Terminal E → Nat → Prop
  | .stop, m => FrameOK E m
  | .more a _ t, m => FrameOK a m ∧ Admissible t (childDepth m a.symbol)

/-- Exact scoping criterion for every terminal path, including arbitrary
alternation of quantifiers, connective frames and non-closed side arguments. -/
theorem terminal_scope {E : Frame (rank ar)} (c : Terminal E) (f : Form ar) (m : Nat) :
    Scoped (c.fill f) m ↔ Admissible c m ∧ Scoped f (holeDepth c m) := by
  induction c generalizing m with
  | stop => exact frame_scope E f m
  | more a ha t ih =>
    simp [Terminal.fill, frame_scope, Admissible, holeDepth, ih, and_assoc]

def seed (ar : Op → Nat) : Form ar :=
  .node .all (fun _ => .node (.mem 0 0) (fun j => Fin.elim0 j))

theorem seed_closed : Scoped (seed ar) 0 := by
  refine ⟨True.intro,fun _ => ?_⟩
  exact ⟨⟨Nat.zero_lt_succ 0,Nat.zero_lt_succ 0⟩,fun j => Fin.elim0 j⟩

private theorem instantiate_closed (x y : Form ar) (hx : Scoped x 0) (hy : Scoped y 0)
    (t : Term Op ar) : Scoped (instantiate Head.boolean x y t) 0 := by
  induction t with
  | left => exact hx
  | right => exact hy
  | app o v ih => exact ⟨True.intro,ih⟩

private theorem markedPath_closed (x y : Form ar) (hx : Scoped x 0) (hy : Scoped y 0)
    {t : Term Op ar} (p : RightAt t) (f : Form ar) (hf : Scoped f 0) :
    Scoped (fillPath (markedPath Head.boolean x y p) f) 0 := by
  induction p with
  | here => exact hf
  | down o v i p ih =>
    apply (frame_scope _ _ 0).mpr
    exact ⟨⟨True.intro, fun j _ => instantiate_closed x y hx hy (v j)⟩, ih⟩

/-- A general-basis absorber and truth-equivalent terminal representative for
every input, under actual first-order semantics. The four term realisers are
immediate from functional completeness and are the only expressive assumptions. -/
theorem full_support_witness (F : (o : Op) → Cube (ar o) → Bool)
    (const : Bool → Term Op ar) (hc : ∀ b x y, (const b).eval F x y = b)
    (andTerm orTerm : Term Op ar)
    (hand : ∀ x y, andTerm.eval F x y = (x && y))
    (hor : ∀ x y, orTerm.eval F x y = (x || y)) :
    ∃ E : Frame (rank ar), ∀ σ : Form ar, ∃ c : Terminal E,
      (Scoped σ 0 → Admissible c 0) ∧
      (∀ f (ω : State.{w}), eval F (c.fill f) ω = eval F σ ω) := by
  classical
  let tr : State.{w} → Form ar → Bool := fun ω f => eval F f ω
  have hs : ∀ ω o (v : Fin (ar o) → Form ar), tr ω (.node (.boolean o) v) =
      F o (tabulate (ar o) (fun i => tr ω (v i))) := by intros; rfl
  let τ : Bool → Form ar := fun b => instantiate Head.boolean (seed ar) (seed ar) (const b)
  have hτ (b : Bool) (ω : State.{w}) : tr ω (τ b) = b := by
    exact (inst_semantics Head.boolean tr F hs (seed ar) (seed ar) ω (const b)).trans (hc _ _ _)
  have τcl (b : Bool) : Scoped (τ b) 0 := instantiate_closed _ _ seed_closed seed_closed _
  obtain ⟨E,b,⟨o,hop⟩,hside,hE⟩ :=
    absorber_with_sides Head.boolean tr F hs τ hτ andTerm hand
  have hbase : Scoped (E.fill (τ b)) 0 := by
    apply (frame_scope _ _ 0).mpr
    have hdepth : childDepth 0 E.symbol = 0 := by rw [hop]; rfl
    have hr : rootOK 0 E.symbol := by rw [hop]; exact True.intro
    refine ⟨⟨hr,fun j hj => ?_⟩, by simpa [hdepth] using τcl b⟩
    obtain ⟨z,hz⟩ := hside j hj
    simpa [hdepth,hz] using τcl z
  refine ⟨E, fun σ => ?_⟩
  have aux (t : Term Op ar) (neutral : ∀ a, t.eval F a b = a)
      (dep : ∃ a, t.eval F a false ≠ t.eval F a true) :
      ∃ c : Terminal E, (Scoped σ 0 → Admissible c 0) ∧
        (∀ f ω, tr ω (c.fill f) = tr ω σ) := by
    obtain ⟨c,hfound,hc'⟩ := support_from_basis Head.boolean tr F hs (frame_congr F)
      E b (τ b) (hτ b) hE t neutral dep σ
    refine ⟨c, ?_, hc'⟩
    intro hσ
    cases hp : findRight t with
    | none => simp [support?,hp] at hfound
    | some mark =>
      have ec : truncate E (markedPath Head.boolean σ (τ b) mark) = c := by
        simpa [support?,hp] using hfound
      obtain ⟨g,hg⟩ := truncate_extends E (markedPath Head.boolean σ (τ b) mark) (τ b)
      have full := markedPath_closed σ (τ b) hσ (τcl b) mark (E.fill (τ b)) hbase
      rw [← hg,ec] at full
      exact ((terminal_scope c g 0).mp full).1
  cases b with
  | false => exact aux orTerm (fun a => by simp [hor]) ⟨false,by simp [hor]⟩
  | true => exact aux andTerm (fun a => by simp [hand]) ⟨true,by simp [hand]⟩

end Density.FirstOrder
