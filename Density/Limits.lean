import Std

/-!
# Passing from finite context families to uniform convergence

The argument is independent of the construction of real numbers. `MassScale`
records the ordered-addition rules and a sequence of shrinking tolerances.
Events are predicates with Boolean values; on classical sets the membership
predicate is available by classical decidability. No disjointness of the
infinite family at a fixed size is required.
-/

namespace Density.Limits

universe u v

structure MassScale (R : Type u) [Add R] [LE R] [OfNat R 0] where
  tol : Nat → R
  tol_nonneg : ∀ k, 0 ≤ tol k
  split_tol : ∀ k, tol (k+1) + tol (k+1) ≤ tol k
  refl : ∀ a : R, a ≤ a
  trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  mono : ∀ {a b c d : R}, a ≤ b → c ≤ d → a+c ≤ b+d
  cancel : ∀ {a b c : R}, a+c ≤ b+c → a ≤ b
  comm : ∀ a b : R, a+b = b+a
  assoc : ∀ a b c : R, (a+b)+c = a+(b+c)
  zero_add : ∀ a : R, 0+a = a
  add_zero : ∀ a : R, a+0 = a

variable {R : Type u} [Add R] [LE R] [OfNat R 0]

def psum (f : Nat → R) : Nat → R
  | 0 => 0
  | k+1 => psum f k + f k

def part (f : Nat → R) (hit : Nat → Bool) (k : Nat) : R :=
  psum (fun i => if hit i then f i else 0) k

private theorem exchange (D : MassScale R) (a b c d : R) :
    (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [D.assoc a b (c+d), ← D.assoc b c d, D.comm b c, D.assoc c b d,
    ← D.assoc a c (b+d)]

theorem part_split (D : MassScale R) (f : Nat → R) (hit : Nat → Bool)
    (k : Nat) :
    part f hit k + part f (fun i => !(hit i)) k = psum f k := by
  induction k with
  | zero => exact D.zero_add 0
  | succ k ih =>
    change (part f hit k + (if hit k then f k else 0)) +
      (part f (fun i => !(hit i)) k + (if !(hit k) then f k else 0)) = _
    rw [exchange D, ih]
    cases hit k <;> simp [psum, D.zero_add, D.add_zero]

/-- Given a lower approximation for each individual coordinate, one cutoff
works for every selected subsum of any prescribed finite initial segment. -/
theorem finite_subsum_lower (D : MassScale R) (w : Nat → R) (p : Nat → Nat → R)
    (point : ∀ i e, ∃ N, ∀ n ≥ N, w i ≤ p n i + D.tol e) (k e : Nat) :
    ∃ N, ∀ n ≥ N, ∀ hit : Nat → Bool, part w hit k ≤ part (p n) hit k + D.tol e := by
  induction k generalizing e with
  | zero =>
    refine ⟨0, fun _ _ _ => ?_⟩
    change 0 ≤ 0 + D.tol e
    rw [D.zero_add]
    exact D.tol_nonneg _
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih (e+1)
    obtain ⟨M, hM⟩ := point k (e+1)
    refine ⟨max N M, fun n hn hit => ?_⟩
    have left := hN n (Nat.le_trans (Nat.le_max_left ..) hn) hit
    have right : (if hit k then w k else 0) ≤
        (if hit k then p n k else 0) + D.tol (e+1) := by
      cases h : hit k with
      | false => simpa [h, D.zero_add] using D.tol_nonneg (e+1)
      | true => simpa [h] using hM n (Nat.le_trans (Nat.le_max_right ..) hn)
    have h := D.mono left right
    rw [exchange D] at h
    exact D.trans h (D.mono (D.refl _) (D.split_tol e))

private theorem bound_from_complement (D : MassScale R)
    {x xc y yc t : R} (bal : x+xc = y+yc) (h : yc ≤ xc+t) : x ≤ y+t := by
  apply D.cancel (c := xc)
  rw [bal, D.assoc y t xc, D.comm t xc]
  exact D.mono (D.refl _) h

private theorem approximate_from_below (D : MassScale R)
    {x xc s sc total t : R}
    (bal : x+xc = total) (covered : total ≤ (s+sc)+t) (subcomp : sc ≤ xc) :
    x ≤ s+t := by
  apply D.cancel (c := sc)
  have hh := D.trans (D.mono (D.refl x) subcomp) (bal ▸ covered)
  rw [D.assoc s sc t, D.comm sc t, ← D.assoc] at hh
  exact hh

/-- The finite-family exhaustion argument in Theorem A. `point` is only a
one-sided limit for *individual* cylinder frequencies. `empirical` is the
eventual disjointness estimate for each fixed finite family; `limitSub` and
`exhaust` are the corresponding limiting submeasure and mass-one properties.
The result is uniform over all events, even though different contexts may
have the same label. -/
theorem uniform_exhaustion {B : Type v} (D : MassScale R)
    (total : R) (label : Nat → B) (w : Nat → R) (p : Nat → Nat → R)
    (mu : (B → Bool) → R) (nu : Nat → (B → Bool) → R)
    (mu_bal : ∀ A, mu A + mu (fun b => !(A b)) = total)
    (nu_bal : ∀ n A, nu n A + nu n (fun b => !(A b)) = total)
    (point : ∀ i e, ∃ N, ∀ n ≥ N, w i ≤ p n i + D.tol e)
    (limitSub : ∀ k A, part w (fun i => A (label i)) k ≤ mu A)
    (exhaust : ∀ e, ∃ k, total ≤ psum w k + D.tol e)
    (empirical : ∀ k, ∃ N, ∀ n ≥ N, ∀ A,
      part (p n) (fun i => A (label i)) k ≤ nu n A) :
    ∀ e, ∃ N, ∀ n ≥ N, ∀ A,
      mu A ≤ nu n A + D.tol e ∧ nu n A ≤ mu A + D.tol e := by
  intro e
  obtain ⟨k, hk⟩ := exhaust (e+1)
  obtain ⟨N, hN⟩ := finite_subsum_lower D w p point k (e+1)
  obtain ⟨M, hM⟩ := empirical k
  refine ⟨max N M, fun n hn => ?_⟩
  have lower (A : B → Bool) : mu A ≤ nu n A + D.tol e := by
    let hit := fun i => A (label i)
    have hc : total ≤ (part w hit k + part w (fun i => !(hit i)) k) + D.tol (e+1) := by
      rw [part_split D]; exact hk
    have h₁ := approximate_from_below D (mu_bal A) hc (limitSub k (fun b => !(A b)))
    have h₂ := hN n (Nat.le_trans (Nat.le_max_left ..) hn) hit
    have h₃ := hM n (Nat.le_trans (Nat.le_max_right ..) hn) A
    have h₄ := D.trans h₁ (D.mono (D.trans h₂ (D.mono h₃ (D.refl _))) (D.refl _))
    rw [D.assoc] at h₄
    exact D.trans h₄ (D.mono (D.refl _) (D.split_tol e))
  intro A
  exact ⟨lower A, bound_from_complement D ((nu_bal n A).trans (mu_bal A).symm)
    (lower (fun b => !(A b)))⟩

/-- Omitted-summand test from Theorem C: a positive rational reserve is held
out for the distinguished context. The ordered test uses *only* the stage
bounds `L`, `U` and the reserve `r`. It can never reject a theorem, and if
the statement is not a theorem it eventually rejects it. -/
theorem omitted_summand (D : MassScale R) (P : Prop) (m r : R) (L U : Nat → R)
    (upper : ∀ s, m ≤ U s)
    (yesGap : P → ∀ s, L s + r ≤ m)
    (noLimit : ¬P → ∀ e, ∃ N, ∀ s ≥ N, m ≤ L s + D.tol e)
    (upperLimit : ∀ e, ∃ N, ∀ s ≥ N, U s ≤ m + D.tol e)
    (reserve : ∃ e, ∀ x : R, ¬ (x+r ≤ x+(D.tol e+D.tol e))) :
    (P → ∀ s, L s + r ≤ U s) ∧
    (¬P → ∃ N, ∀ s ≥ N, ¬ (L s + r ≤ U s)) := by
  constructor
  · intro h s; exact D.trans (yesGap h s) (upper s)
  · intro h
    obtain ⟨e, hr⟩ := reserve
    obtain ⟨N, hN⟩ := noLimit h e
    obtain ⟨M, hM⟩ := upperLimit e
    refine ⟨max N M, fun s hs contra => ?_⟩
    have a := hN s (Nat.le_trans (Nat.le_max_left ..) hs)
    have b := hM s (Nat.le_trans (Nat.le_max_right ..) hs)
    have c := D.trans (D.trans contra b) (D.mono a (D.refl _))
    rw [D.assoc] at c
    exact hr _ c

end Density.Limits
