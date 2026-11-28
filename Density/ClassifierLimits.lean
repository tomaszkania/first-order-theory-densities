import Density.Convolution
import Density.FiniteCounts
import Density.InputSound
import Density.SeedSums
import Density.ArrayBridge
import Density.Packing
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Evaluation at the radius and normalised coefficient limits for the actual
finite-budget classifier. -/
namespace Density.ClassifierLimits
open Filter Topology Finset Convolution FiniteCounts
open scoped BigOperators
noncomputable section

abbrev Seq := ℕ → ℝ

structure Moment (r : ℝ) (base f : Seq) (v a : ℝ) : Prop where
  val : HasSum (fun n => r^n * f n) v
  amp : Tendsto (fun n => f n / base n) atTop (𝓝 a)

structure Base (r : ℝ) (base : Seq) : Prop where
  pos : 0 < r
  asymptotic : ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => r^n*base n / reference (3/2) n) atTop (𝓝 c)

def shift (f : Seq) : Seq
  | 0 => 0
  | n+1 => f n

private theorem Base.ratio {r : ℝ} {base : Seq} (B : Base r base) :
    Tendsto (fun n => base n / base (n+1)) atTop (𝓝 r) := by
  obtain ⟨c,hc,h⟩ := B.asymptotic
  have hs := (tendsto_add_atTop_iff_nat 1).2 h
  have hr := (tendsto_add_atTop_iff_nat 1).2 (reference_shift (3/2) 1)
  simp only [Nat.add_sub_cancel] at hr
  have hq := ((h.div hs hc.ne').mul hr).const_mul r
  rw [div_self hc.ne',one_mul,mul_one] at hq
  apply hq.congr'
  filter_upwards [hs.eventually_const_lt hc] with n hn
  have hn' : base (n+1) ≠ 0 := by intro he; simp [he] at hn
  simp only [Pi.div_apply]
  field_simp [hn',B.pos.ne',(reference_pos (3/2) n).ne',(reference_pos (3/2) (n+1)).ne',pow_succ]
  ring

theorem Moment.zero (r : ℝ) (base : Seq) : Moment r base 0 0 0 := by
  constructor <;> simp [hasSum_zero]

theorem Moment.add {r : ℝ} {base f g : Seq} {v a w b : ℝ}
    (F : Moment r base f v a) (G : Moment r base g w b) :
    Moment r base (fun n => f n + g n) (v+w) (a+b) := by
  constructor
  · simpa [mul_add] using F.val.add G.val
  · simpa [add_div] using F.amp.add G.amp

theorem Moment.smul {r : ℝ} {base f : Seq} {v a : ℝ}
    (s : ℝ) (F : Moment r base f v a) :
    Moment r base (fun n => s*f n) (s*v) (s*a) := by
  constructor
  · simpa only [mul_left_comm] using F.val.mul_left s
  · simpa only [mul_div_assoc] using F.amp.const_mul s

theorem Moment.unshifted {r : ℝ} {base f : Seq} {v a : ℝ}
    (B : Base r base) (F : Moment r base f v a) :
    Moment r base (shift f) (r*v) (r*a) := by
  constructor
  · have ht := (hasSum_nat_add_iff 1 (f := fun n => r^n*shift f n)).mp
      (show HasSum (fun n : ℕ => r^(n+1)*shift f (n+1)) (r*v) by
        simpa only [shift,pow_succ,mul_assoc,mul_left_comm,mul_comm] using F.val.mul_left r)
    simpa [shift] using ht
  · apply (tendsto_add_atTop_iff_nat 1).mp
    rw [mul_comm r a]
    apply (F.amp.mul B.ratio).congr'
    obtain ⟨c,hc,h⟩ := B.asymptotic
    filter_upwards [h.eventually_const_lt hc] with n hn
    have hne : base n ≠ 0 := by intro he; simp [he] at hn
    dsimp [shift]
    field_simp [hne]

theorem Moment.prod {r : ℝ} {base f g : Seq} {v a w b : ℝ}
    (B : Base r base) (F : Moment r base f v a) (G : Moment r base g w b) :
    Moment r base (productCoeff f g) (v*w) (v*b+w*a) := by
  have h := hasSum_sum_range_mul_of_summable_norm (f := fun n => r^n*f n) (g := fun n => r^n*g n) (by simpa only [Real.norm_eq_abs] using F.val.summable.abs) (by simpa only [Real.norm_eq_abs] using G.val.summable.abs)
  rw [F.val.tsum_eq,G.val.tsum_eq] at h
  constructor
  · simp_rw [productCoeff_scaled]
    exact h
  · obtain ⟨c,hc,hc'⟩ := B.asymptotic
    simpa only [F.val.tsum_eq,G.val.tsum_eq] using
      product_amplitude r base f g B.pos hc hc' F.amp G.amp


def fm (m : ℕ) : Seq := fun n => (fibre m n).card
def labelled (m q b : ℕ) (tag : Label) : Seq := fun n => count m n q b tag
def e (m : ℕ) : Seq := fun n => LiteralFibre.eCoeff m n
def d (m : ℕ) : Seq := fun n => diag m n
def tseed (m : ℕ) : Seq := fun n => e m n + 2*shift (e m) n
def fseed (m : ℕ) : Seq := fun n => d m n + (2*e m n + shift (e m) n)

def stepSeq (s child opp full prev : Seq) : Seq := fun n =>
  s n + shift (fun k => 2*child k) n + shift opp n +
  shift (fun k => 2*productCoeff full prev k) n

private theorem recYes (m q b : ℕ) :
    labelled m (q+1) (b+1) .yes = stepSeq (tseed m) (labelled (m+1) q (b+1) .yes)
        (labelled m (q+1) b .no) (fm m) (labelled m (q+1) b .yes) := by
  funext n
  cases n with
  | zero => simp [labelled,count_zero_size,stepSeq,shift,tseed,e,LiteralFibre.eCoeff,LiteralFibre.evenPairs]
  | succ n =>
    simpa only [labelled,stepSeq,tseed,shift,e,fm,productCoeff,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_sum] using congrArg (fun k : ℕ => (k:ℝ)) (true_coeff m n q b)

private theorem recNo (m q b : ℕ) :
    labelled m (q+1) (b+1) .no = stepSeq (fseed m) (labelled (m+1) q (b+1) .no)
        (labelled m (q+1) b .yes) (fm m) (labelled m (q+1) b .no) := by
  funext n
  cases n with
  | zero => simp [labelled,count_zero_size,stepSeq,shift,fseed,d,FiniteCounts.diag,e,LiteralFibre.eCoeff,LiteralFibre.evenPairs]
  | succ n =>
    simpa only [labelled,stepSeq,fseed,shift,e,d,fm,productCoeff,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_sum] using congrArg (fun k : ℕ => (k:ℝ)) (false_coeff m n q b)

theorem Moment.step {r : ℝ} {base s child opp full prev : Seq} (B : Base r base)
    {v w a x b y c z d : ℝ} (S : Moment r base s v 0) (C : Moment r base child w a)
    (O : Moment r base opp x b) (F : Moment r base full y c) (P : Moment r base prev z d) :
    Moment r base (stepSeq s child opp full prev)
      (v+2*r*w+r*x+2*r*y*z) (2*r*a+r*b+2*r*y*d+2*r*c*z) := by
  have h := ((S.add (Moment.unshifted B (C.smul 2))).add (Moment.unshifted B O)).add
    (Moment.unshifted B ((Moment.prod B F P).smul 2))
  convert h using 1 <;> ring

open GridBounds InputSound

/-- A state gives both generating-function values and both actual density limits. -/
def Valid (W : Model) (base : Seq) (m q b : ℕ) (s : State) : Prop :=
  Moment W.r base (labelled m q b .yes) s.t s.p ∧
  Moment W.r base (labelled m q b .no) s.f s.q

/-- The only arrays supplied are the unlabelled generating functions and the
two rational seeds; there is no hypothesis about any labelled limit. -/
structure Input (W : Model) (base : Seq) : Prop where
  radius : Base W.r base
  full : ∀ m, Moment W.r base (fm m) (W.a m) (W.d m)
  lit : ∀ m, Moment W.r base (e m) (literal W.r m) 0
  diag : ∀ m, Moment W.r base (d m) (diagonal W.r m) 0

theorem valid_step {W : Model} {base : Seq} (I : Input W base) {m q b : ℕ} {h n : State}
    (H : Valid W base m (q+1) b h) (N : Valid W base (m+1) q (b+1) n) :
    Valid W base m (q+1) (b+1) (exactStep W.r (coefficient W m) h n) := by
  have E := I.lit m
  have Z := Moment.unshifted I.radius E
  have Ts : Moment W.r base (tseed m) (ts W.r m) 0 := by
    convert E.add (Z.smul 2) using 1 <;> simp [ts]; ring
  have Fs : Moment W.r base (fseed m) (fs W.r m) 0 := by
    convert (I.diag m).add ((E.smul 2).add Z) using 1 <;> simp [fs]; ring
  constructor
  · rw [recYes]
    exact Moment.step I.radius Ts N.1 H.2 (I.full m) H.1
  · rw [recNo]
    exact Moment.step I.radius Fs N.2 H.1 (I.full m) H.2

theorem valid_quant_cutoff (W : Model) (base : Seq) (m b : ℕ) : Valid W base m 0 b zState := by
  have eqn (tag : Label) (ht : tag ≠ .unknown) : labelled m 0 b tag = 0 := by
    funext n
    simp [labelled,count_quant_cutoff _ _ _ _ ht]
  unfold Valid
  rw [eqn .yes (by decide),eqn .no (by decide)]
  exact ⟨Moment.zero _ _,Moment.zero _ _⟩

theorem valid_bool_cutoff (W : Model) (base : Seq) (m q : ℕ) : Valid W base m q 0 zState := by
  have eqn (tag : Label) (ht : tag ≠ .unknown) : labelled m q 0 tag = 0 := by
    funext n
    simp [labelled,count_bool_cutoff _ _ _ _ ht]
  unfold Valid
  rw [eqn .yes (by decide),eqn .no (by decide)]
  exact ⟨Moment.zero _ _,Moment.zero _ _⟩


/-- All rational seed conditions follow from the two exact literal/diagonal
sums and the bounded number of contributing indices at each fixed depth. -/
theorem input_of_raw (W : Model) (base : Seq) (B : Base W.r base)
    (grow : Tendsto base atTop atTop) (full : ∀ m, Moment W.r base (fm m) (W.a m) (W.d m)) :
    Input W base := by
  refine ⟨B,full,?_,?_⟩
  · intro m
    constructor
    · simpa only [e,mul_comm] using
        SeedSums.literal_hasSum W.r B.pos (by linarith only [rsmall W]) m
    · apply tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := (m:ℝ)) _ _ grow
      · exact Eventually.of_forall fun _ => Nat.cast_nonneg _
      · exact Eventually.of_forall fun n => by unfold e; exact_mod_cast SeedSums.literal_le m n
  · intro m
    constructor
    · simpa only [d,mul_comm] using SeedSums.diagonal_hasSum W.r m
    · apply tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := (m:ℝ)) _ _ grow
      · exact Eventually.of_forall fun _ => Nat.cast_nonneg _
      · exact Eventually.of_forall fun n => by unfold d; exact_mod_cast SeedSums.diagonal_le m n

/-- Actual scalar solution indexed by the two *remaining* resources. -/
def state (W : Model) (m q b : ℕ) : State :=
  match q,b with
  | 0,_ => zState
  | _+1,0 => zState
  | q+1,b+1 => exactStep W.r (coefficient W m) (state W m (q+1) b) (state W (m+1) q (b+1))
termination_by q+b

theorem state_valid (W : Model) {base : Seq} (I : Input W base) (m q b : ℕ) :
    Valid W base m q b (state W m q b) := by
  cases q with
  | zero => simpa only [state] using valid_quant_cutoff W base m b
  | succ q =>
    cases b with
    | zero => simpa only [state] using valid_bool_cutoff W base m (q+1)
    | succ b =>
      rw [state]
      exact valid_step I (state_valid W I m (q+1) b) (state_valid W I (m+1) q (b+1))
termination_by q+b

/-- The four recurrence identities in the indexing used by the grid. -/
def table (W : Model) (n h : ℕ) : ArrayBridge.Table W n h where
  S b m := state W m (n-m) b
  exhausted i hi := by
    rw [show n-i=n-(i+1)+1 by omega,state]
  depth b _ := by rw [Nat.sub_self,state]
  t b _ i hi := by rw [show n-i=n-(i+1)+1 by omega,state]; rfl
  f b _ i hi := by rw [show n-i=n-(i+1)+1 by omega,state]; rfl
  p b _ i hi := by rw [show n-i=n-(i+1)+1 by omega,state]; rfl
  q b _ i hi := by rw [show n-i=n-(i+1)+1 by omega,state]; rfl

/-- The arrays used by the numeric grid give both frequency limits for
sentences of the *actual* classifier, with no labelled-limit hypotheses. -/
theorem root_frequencies (W : Model) (I : Input W Gap.totalCount) (N H : ℕ) :
    let tab := table W N H
    Tendsto (Packing.frequency (Packing.yes N (H+1))) atTop (𝓝 (tab.S (H+1) 0).p) ∧
    Tendsto (Packing.frequency (Packing.no N (H+1))) atTop (𝓝 (tab.S (H+1) 0).q) := by
  have V := state_valid W I 0 N (H+1)
  have eqn (tag : Label) (n : ℕ) : labelled 0 N (H+1) tag n =
      Gap.theoremCount (fun f => classify f N (H+1) = tag) n := by
    unfold labelled Gap.theoremCount Gap.theorems
    have he : fibre 0 n = Gap.sentences n := by ext p; simp only [mem_fibre,Gap.mem_sentences]
    rw [count_eq_card,he]
    congr 2
    ext f
    simp only [Finset.mem_filter]
  exact ⟨by simpa only [table,Nat.sub_zero,Packing.frequency,Packing.yes,eqn] using V.1.amp,
         by simpa only [table,Nat.sub_zero,Packing.frequency,Packing.no,eqn] using V.2.amp⟩

end
end Density.ClassifierLimits
