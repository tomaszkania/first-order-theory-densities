import Std

/-!
# Recovering a theorem set from a density oracle

The positive real summand attached to the test sentence allows one to choose a
dyadic unit small enough that the summand exceeds four units. All the numerical
inputs of the executable test below are **natural number numerators at this
one precision**. The oracle supplies an upper approximation to the total;
proof enumeration supplies lower approximations to the sum omitting the
single designated context. The two integer ranks used in the correctness
specification are not inputs to the algorithm.

This is the search argument in the reverse reduction of Theorem C. The
construction of a distinguished positive summand and left semicomputability
of the omitted sum are inputs, not conclusions of this file.
-/

namespace Density.Recovery

/-- One-stage oracle machine: observe the proof search, then test the gap. -/
def stage (proofSeen : Nat → Bool) (lower : Nat → Nat) (upper s : Nat) : Option Bool :=
  if proofSeen s then some true
  else if upper < lower s + 3 then some false else none

/-- Specification of observations at one fixed dyadic precision.

Take totalRank and omittedRank to be the ceilings of true masses in dyadic
units. A density oracle with an upper error of at most one unit supplies
upper. Rounding an increasing lower approximation down can lose a unit even
when its limit is an integer, hence the +1 in lowerCofinal. If a theorem's
designated mass exceeds four units, its deletion separates the ranks by at
least four. -/
structure Specification (P : Prop) (proofSeen : Nat → Bool) (lower : Nat → Nat)
    (upper totalRank omittedRank : Nat) : Prop where
  proofSound : ∀ s, proofSeen s = true → P
  proofComplete : P → ∃ s, proofSeen s = true
  upperSound : totalRank ≤ upper
  upperClose : upper ≤ totalRank + 1
  lowerSound : ∀ s, lower s ≤ omittedRank
  lowerCofinal : ∃ s, omittedRank ≤ lower s + 1
  gapWhenYes : P → omittedRank + 4 ≤ totalRank
  equalWhenNo : ¬ P → omittedRank = totalRank

/-- A positive or negative answer, whenever issued, is correct. -/
theorem stage_sound {P : Prop} {seen : Nat → Bool} {L : Nat → Nat}
    {U t o s : Nat} (h : Specification P seen L U t o)
    {b : Bool} (ans : stage seen L U s = some b) : (b = true ↔ P) := by
  by_cases e : seen s = true
  · simp [stage, e] at ans
    subst b
    exact ⟨fun _ => h.proofSound s e, fun _ => rfl⟩
  · by_cases v : U < L s + 3
    · simp [stage, e, v] at ans
      subst b
      simp only [Bool.false_eq_true, false_iff]
      intro p
      have := h.gapWhenYes p
      have := h.lowerSound s
      have := h.upperSound
      omega
    · simp [stage, e, v] at ans

/-- One of the tests eventually answers, including when there is no proof. -/
theorem stage_eventually_answers {P : Prop} {seen : Nat → Bool} {L : Nat → Nat}
    {U t o : Nat} (h : Specification P seen L U t o) :
    ∃ s b, stage seen L U s = some b := by
  by_cases p : P
  · obtain ⟨s, hs⟩ := h.proofComplete p
    exact ⟨s, true, by simp [stage, hs]⟩
  · obtain ⟨s, hs⟩ := h.lowerCofinal
    have he : ¬seen s = true := fun hs => p (h.proofSound s hs)
    have hu := h.upperClose
    have ho := h.equalWhenNo p
    have hv : U < L s + 3 := by omega
    exact ⟨s, false, by simp [stage, he, hv]⟩

private theorem before_witness (observe : Nat → Option Bool) (i : Nat)
    (term : ∃ s b, observe s = some b)
    (hi : i ≤ Classical.choose term) (he : observe i = none) :
    i < Classical.choose term := by
  obtain ⟨b, hb⟩ := Classical.choose_spec term
  by_cases h : i = Classical.choose term
  · rw [h, hb] at he
    contradiction
  · omega

/-- Read stages in increasing order, stopping at the first answer.
A logically chosen witness appears only in the termination proof; neither
the executable loop nor its caller computes a waiting-time bound. -/
def runAt (observe : Nat → Option Bool) (term : ∃ s b, observe s = some b)
    (i : Nat) (hi : i ≤ Classical.choose term) :
    {b : Bool // ∃ j, observe j = some b} :=
  match he : observe i with
  | some b => ⟨b, i, he⟩
  | none => runAt observe term (i+1) (before_witness observe i term hi he)
termination_by Classical.choose term - i
decreasing_by
  have := before_witness observe i term hi he
  omega

/-- Unbounded, terminating search from stage zero. The existence hypothesis
is a proposition, not a supplied witness or a computable modulus. -/
def firstAnswer (observe : Nat → Option Bool) (term : ∃ s b, observe s = some b) :
    {b : Bool // ∃ j, observe j = some b} :=
  runAt observe term 0 (Nat.zero_le _)

/-- The actual relative decision algorithm. Only the proof-search stream, the
lower-approximation stream, and the upper approximation survive erasure. -/
def recover {P : Prop} (seen : Nat → Bool) (L : Nat → Nat) (U : Nat)
    {t o : Nat} (h : Specification P seen L U t o) : Bool :=
  (firstAnswer (stage seen L U) (stage_eventually_answers h)).val

theorem recover_correct {P : Prop} (seen : Nat → Bool) (L : Nat → Nat) (U : Nat)
    {t o : Nat} (h : Specification P seen L U t o) :
    recover seen L U h = true ↔ P := by
  obtain ⟨j,hj⟩ := (firstAnswer (stage seen L U) (stage_eventually_answers h)).property
  exact stage_sound h hj

end Density.Recovery
