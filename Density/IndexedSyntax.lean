import Density.LocalBalance
import Mathlib.Logic.Denumerable
import Mathlib.Tactic.DeriveEncodable

/-! # Constructing the tree of admissible de Bruijn contexts

At each openness level the nonabsorbing, admissible frames form a countably
infinite type. Reindexing that type by natural numbers supplies the branches;
different branch histories give different contexts. The probability of a
history telescopes to the ratio of the two endpoint amplitudes times the
radius raised to its overhead. Thus the concrete theorem does not postulate
an indexing of paths or an identity between two preassigned weight systems.
-/

open Filter Topology
open Density.Sentences Density.TreeMass Density.LocalBalance Density.Empirical Density.RealLimits

namespace Density.IndexedSyntax

deriving instance Encodable for Formula
deriving instance Encodable for Frame

private def scopedDecidable (f : Formula) (m : ℕ) : Decidable (f.Scoped m) :=
  match f with
  | .mem i j => inferInstanceAs (Decidable (i < m ∧ j < m))
  | .neg g => scopedDecidable g m
  | .conj g h | .disj g h =>
    letI := scopedDecidable g m
    letI := scopedDecidable h m
    inferInstanceAs (Decidable (g.Scoped m ∧ h.Scoped m))
  | .all g | .ex g => scopedDecidable g (m+1)

abbrev Live := {a : Frame // a ≠ falseFrame}
abbrev Good (m : ℕ) := {a : Live // frameGood m a.1}

private def goodDecidable (m : ℕ) (a : Frame) : Decidable (frameGood m a) :=
  match a with
  | .conjL g | .conjR g | .disjL g | .disjR g => scopedDecidable g m
  | .neg | .all | .ex => isTrue trivial

private def closed (n : ℕ) : Formula :=
  match n with
  | 0 => .all (.mem 0 0)
  | k+1 => .neg (closed k)

private theorem closed_ok (m n : ℕ) : (closed n).Scoped m ∧ (closed n).size = n+4 := by
  induction n with
  | zero => simp [closed, Formula.Scoped, Formula.size]
  | succ n ih => simpa [closed, Formula.Scoped, Formula.size] using ih

private def distinct (m i : ℕ) : Good m :=
  ⟨⟨.disjL (closed i), by intro h; cases h⟩, (closed_ok m i).1⟩

private instance (m : ℕ) : Infinite (Good m) := by
  apply Infinite.of_injective (distinct m)
  intro i j h
  have eq : closed i = closed j := by
    have hf := congrArg (fun a : Good m => a.1.1) h
    simpa [distinct] using hf
  have hh := congrArg Formula.size eq
  rw [(closed_ok 0 i).2, (closed_ok 0 j).2] at hh
  omega

/-- Rank and unrank admissible frames using their decidable syntactic encodings.
The proof that infinitely many frames exist is erased on execution. -/
@[irreducible] def frameIndex (m : ℕ) : ℕ ≃ Good m := by
  letI : DecidablePred (fun a : Live => frameGood m a.val) := fun a => goodDecidable m a.val
  letI := Denumerable.ofEncodableOfInfinite (Good m)
  exact (Denumerable.eqv (Good m)).symm

def child (m i : ℕ) : Frame := (frameIndex m i).1.1
theorem child_ne (m i : ℕ) : child m i ≠ falseFrame := (frameIndex m i).1.2
theorem child_good (m i : ℕ) : frameGood m (child m i) := (frameIndex m i).2

theorem child_injective (m : ℕ) : Function.Injective (child m) := by
  intro i j h
  exact (frameIndex m).injective (Subtype.ext (Subtype.ext h))

private theorem edge_bad (m : ℕ) (ρ u : ℝ) (a : Frame) (h : ¬frameGood m a) :
    edge m ρ u a = 0 := by
  cases a <;> simp_all [frameGood, edge, side]

private theorem row_good (m : ℕ) {ρ u a : ℝ} (hr : 0 ≤ ρ)
    (sides : HasSum (side m ρ) a) (balance : 2*u + ρ*(1+4*a) = 1) :
    HasSum (fun i => edge m ρ u (child m i)) (1-ρ^falseFrame.cost) := by
  let f : Live → ℝ := fun i => edge m ρ u i.1
  have hf : HasSum f (1-ρ^falseFrame.cost) := nonterminal_frames m hr sides balance
  have eqind : ({x : Live | frameGood m x.1} : Set Live).indicator f = f := by
    funext x
    by_cases h : frameGood m x.1
    · simp [h]
    · simp [h,f,edge_bad m ρ u x.1 h]
  have hsub : HasSum (fun i : Good m => f i.1) (1-ρ^falseFrame.cost) := by
    apply (hasSum_subtype_iff_indicator (f := f) (s := {x : Live | frameGood m x.1})).mpr
    rwa [eqind]
  exact (frameIndex m).hasSum_iff.mpr hsub

def revWord : (k : ℕ) → History k → List ℕ
  | 0, _ => []
  | k+1, (x,i) => i :: revWord k x

def fromRev : List ℕ → Stopped
  | [] => ⟨0,()⟩
  | i::l => let p := fromRev l; ⟨p.1+1,(p.2,i)⟩

theorem rev_fromRev (l : List ℕ) : revWord (fromRev l).1 (fromRev l).2 = l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [fromRev,revWord,ih]

theorem fromRev_rev (k : ℕ) (p : History k) : fromRev (revWord k p) = ⟨k,p⟩ := by
  induction k with
  | zero => cases p; rfl
  | succ k ih =>
    obtain ⟨x,i⟩ := p
    exact congrArg (fun y : Stopped => (⟨y.1+1, (y.2,i)⟩ : Stopped)) (ih x)

def words : Stopped ≃ List ℕ where
  toFun p := (revWord p.1 p.2).reverse
  invFun l := fromRev l.reverse
  left_inv p := by simp [fromRev_rev]
  right_inv l := by simp [rev_fromRev]

@[irreducible] def numbering : ℕ ≃ Stopped := by
  letI := Denumerable.ofEncodableOfInfinite (List ℕ)
  exact (Denumerable.eqv (List ℕ)).symm.trans words.symm

def finish : ℕ → List ℕ → ℕ
  | m, [] => m
  | m, i::p => finish (nextLevel m (child m i)) p

def overhead : ℕ → List ℕ → ℕ
  | _, [] => 0
  | m, i::p => (child m i).cost + overhead (nextLevel m (child m i)) p

def path : ℕ → List ℕ → Terminal falseFrame
  | _, [] => .stop
  | m, i::p => .more (child m i) (child_ne m i) (path (nextLevel m (child m i)) p)

theorem path_good (m : ℕ) (p : List ℕ) : admissible m (path m p) := by
  induction p generalizing m with
  | nil => trivial
  | cons i p ih => exact ⟨child_good m i, ih _⟩

theorem path_injective (m : ℕ) : Function.Injective (path m) := by
  intro p
  induction p generalizing m with
  | nil => intro p h; cases p <;> simp_all [path]
  | cons i p ih =>
    intro v h
    cases v with
    | nil => cases h
    | cons j v =>
      have h' : child m i = child m j ∧
          path (nextLevel m (child m i)) p = path (nextLevel m (child m j)) v := by
        simpa [path] using h
      have e := child_injective m h'.1
      subst j
      exact congrArg (i :: ·) (ih _ h'.2)

theorem covers (m : ℕ) (t : Terminal falseFrame) (ht : admissible m t) :
    ∃ p, path m p = t := by
  induction t generalizing m with
  | stop => exact ⟨[],rfl⟩
  | more a ne t ih =>
    let g : Good m := ⟨⟨a,ne⟩, ht.1⟩
    let i := (frameIndex m).symm g
    have hi : child m i = a := congrArg (fun b : Good m => b.1.1) ((frameIndex m).apply_symm_apply g)
    obtain ⟨p,hp⟩ := ih _ ht.2
    exact ⟨i :: p, by simp [path, hi, hp]⟩

theorem path_level (m : ℕ) (p : List ℕ) : holeLevel m (path m p) = finish m p := by
  induction p generalizing m with
  | nil => rfl
  | cons i p ih => exact ih _

theorem path_cost (m : ℕ) (p : List ℕ) :
    (path m p).cost = overhead m p + falseFrame.cost := by
  induction p generalizing m with
  | nil => simp [path, overhead, Terminal.cost]
  | cons i p ih => simp [path, overhead, Terminal.cost, ih, Nat.add_left_comm, Nat.add_comm]

private theorem edge_formula (m : ℕ) (a : Frame) (ok : frameGood m a)
    (ρ : ℝ) (c : ℕ → ℝ) (hc : ∀ j, 0 < c j) :
    edge m ρ (ρ*c (m+1)/c m) a = ρ^a.cost * c (nextLevel m a) / c m := by
  cases a <;> simp_all [frameGood, nextLevel, Frame.cost, edge, side, pow_succ, (hc m).ne', mul_comm]

noncomputable def product (ρ : ℝ) (c : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | m, i::p => edge m ρ (ρ*c (m+1)/c m) (child m i) * product ρ c (nextLevel m (child m i)) p

theorem product_telescope (ρ : ℝ) (c : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (m : ℕ) (p : List ℕ) :
    product ρ c m p = ρ^(overhead m p) * c (finish m p) / c m := by
  induction p generalizing m with
  | nil => simp [product,overhead,finish,(hc m).ne']
  | cons i p ih =>
    rw [product,edge_formula _ _ (child_good m i) _ _ hc, ih]
    simp only [overhead,finish,pow_add]
    field_simp [(hc (nextLevel m (child m i))).ne', (hc m).ne']

theorem product_append (ρ : ℝ) (c : ℕ → ℝ) (m : ℕ) (p v : List ℕ) :
    product ρ c m (p ++ v) = product ρ c m p * product ρ c (finish m p) v := by
  induction p generalizing m with
  | nil => simp [product,finish]
  | cons i p ih => simp [product,finish,ih,mul_assoc]

noncomputable def edges (ρ : ℝ) (c : ℕ → ℝ) : Edges := fun k p i =>
  let m := finish 0 (words ⟨k,p⟩)
  edge m ρ (ρ*c (m+1)/c m) (child m i)

private theorem words_succ (k : ℕ) (p : History k) (i : ℕ) :
    words ⟨k+1,(p,i)⟩ = words ⟨k,p⟩ ++ [i] := List.reverse_cons

theorem weight_product (ρ : ℝ) (c : ℕ → ℝ) (k : ℕ) (p : History k) :
    weight (edges ρ c) k p = product ρ c 0 (words ⟨k,p⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x,i⟩ := p
    rw [weight, ih, words_succ, product_append]
    simp [product,edges]

def indexedContext (i : ℕ) : Terminal falseFrame := path 0 (words (numbering i))

noncomputable def w (ρ : ℝ) (c : ℕ → ℝ) : ℕ → ℝ :=
  stopWeight (edges ρ c) (ρ^falseFrame.cost) ∘ numbering

theorem weight_formula (ρ : ℝ) (c : ℕ → ℝ) (hc : ∀ j, 0 < c j) (i : ℕ) :
    w ρ c i = c (holeLevel 0 (indexedContext i)) / c 0 * ρ^(indexedContext i).cost := by
  simp only [w,Function.comp_apply,stopWeight,weight_product,product_telescope ρ c hc,
    indexedContext,path_level,path_cost,pow_add]
  ring

theorem edges_nonneg (ρ : ℝ) (hr : 0 < ρ) (c : ℕ → ℝ) (hc : ∀ j, 0 < c j) :
    ∀ k p i, 0 ≤ edges ρ c k p i := by
  intro k p i
  simp only [edges,edge_formula _ _ (child_good _ _) ρ c hc]
  exact div_nonneg (mul_nonneg (pow_nonneg hr.le _) (hc _).le) (hc _).le

/-- For negation, conjunction and disjunction, the uniform convergence
of all class-event probabilities follows from the scalar analytic data.
The branch enumeration, balance of infinite rows, product identity,
stopping law and finite-sample approximation are derived. -/
theorem total_variation_of_counting (ρ : ℝ) (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (c a : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (count : ∀ m, Tendsto (Ratio.amplitude ρ (openCount m)) atTop (𝓝 (c m)))
    (sides : ∀ m, HasSum (side m ρ) (a m))
    (balance : ∀ m, 2*(ρ*c (m+1)/c m)+ρ*(1+4*a m) = 1) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ A : Meaning → Bool,
      |freq (sentences n) (fun f => A (denote f)) -
        classMass (w ρ c) (label ∘ indexedContext) A| < ε := by
  exact sentence_law_of_counts indexedContext
    ((path_injective 0).comp (words.injective.comp numbering.injective))
    (fun _ => path_good _ _) numbering (edges ρ c) (ρ^falseFrame.cost)
    (pow_pos hr _) (pow_le_one₀ hr.le hr1) (edges_nonneg ρ hr c hc)
    (fun _ _ => row_good _ hr.le (sides _) (balance _)) ρ hr c (hc 0).ne' count
    (weight_formula ρ c hc)

/-- Every closed formula has a terminal witness of strictly positive mass. -/
theorem supported (ρ : ℝ) (hr : 0 < ρ) (c : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (σ : Formula) (hσ : σ.Scoped 0) :
    ∃ i, indexedContext i = supportPath σ ∧ 0 < w ρ c i := by
  obtain ⟨p,hp⟩ := covers 0 (supportPath σ) ⟨hσ, trivial⟩
  refine ⟨numbering.symm (words.symm p), ?_, ?_⟩
  · simpa [indexedContext] using hp
  · rw [weight_formula ρ c hc]
    exact mul_pos (div_pos (hc _) (hc _)) (pow_pos hr _)

theorem weight_sum (ρ : ℝ) (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (c a : ℕ → ℝ) (hc : ∀ j, 0 < c j) (sides : ∀ m, HasSum (side m ρ) (a m))
    (balance : ∀ m, 2*(ρ*c (m+1)/c m)+ρ*(1+4*a m) = 1) : HasSum (w ρ c) 1 :=
  numbering.hasSum_iff.mpr (stopped_mass_one _ (pow_pos hr _) (pow_le_one₀ hr.le hr1)
    (edges_nonneg ρ hr c hc) (fun _ _ => row_good _ hr.le (sides _) (balance _)))

noncomputable def theoryMass (ρ : ℝ) (c : ℕ → ℝ) (T : Formula → Prop)
    (stable : ∀ f g, meaning.r f g → (T f ↔ T g)) : ℝ :=
  classMass (w ρ c) (label ∘ indexedContext) (eventOf T stable)

/-- The density measured by the actual theorem and sentence counts. -/
theorem theory_limit (ρ : ℝ) (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (c a : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (count : ∀ m, Tendsto (Ratio.amplitude ρ (openCount m)) atTop (𝓝 (c m)))
    (sides : ∀ m, HasSum (side m ρ) (a m))
    (balance : ∀ m, 2*(ρ*c (m+1)/c m)+ρ*(1+4*a m) = 1)
    (T : Formula → Prop) (stable : ∀ f g, meaning.r f g → (T f ↔ T g)) :
    Tendsto (fun n => Gap.theoremCount T n / Gap.totalCount n) atTop (𝓝 (theoryMass ρ c T stable)) :=
  theorem_density_exists _ (total_variation_of_counting ρ hr hr1 c a hc count sides balance) _ stable

theorem strict_theory_extension (ρ : ℝ) (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (c a : ℕ → ℝ) (hc : ∀ j, 0 < c j) (sides : ∀ m, HasSum (side m ρ) (a m))
    (balance : ∀ m, 2*(ρ*c (m+1)/c m)+ρ*(1+4*a m) = 1)
    (T U : Formula → Prop) (st : ∀ f g, meaning.r f g → (T f ↔ T g))
    (su : ∀ f g, meaning.r f g → (U f ↔ U g)) (extends_ : ∀ f, T f → U f)
    (σ : Formula) (closed_ : σ.Scoped 0) (old : ¬T σ) (new : U σ) :
    theoryMass ρ c T st < theoryMass ρ c U su := by
  apply strict_theory_mass indexedContext
      (fun i => by rw [weight_formula ρ c hc]; exact (mul_pos (div_pos (hc _) (hc _)) (pow_pos hr _)).le)
      (weight_sum ρ hr hr1 c a hc sides balance).summable (eventOf T st) (eventOf U su) _ σ _ _
      (supported ρ hr c hc σ closed_)
  · intro b
    induction b using Quotient.inductionOn with
    | _ f => exact fun h => (eventOf_denote U su f).2 (extends_ f ((eventOf_denote T st f).1 h))
  · exact Bool.eq_false_iff.mpr (fun h => old ((eventOf_denote T st σ).1 h))
  · exact (eventOf_denote U su σ).2 new

end Density.IndexedSyntax
