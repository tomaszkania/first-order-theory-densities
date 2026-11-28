import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Formal coefficient comparisons for the two error bounds in Appendix A. -/
noncomputable section
namespace Density.Tails
open PowerSeries

abbrev Series := PowerSeries ℝ
abbrev z : Series := X

def Below (f g : Series) : Prop := ∀ n, coeff n f ≤ coeff n g
local infix:50 " ≼ " => Below

theorem trans {f g h : Series} (hf : f ≼ g) (hg : g ≼ h) : f ≼ h :=
  fun n => (hf n).trans (hg n)

theorem add_mono {f g u v : Series} (hf : f ≼ g) (hu : u ≼ v) : f+u ≼ g+v := by
  intro n
  simpa using add_le_add (hf n) (hu n)

private theorem coeff_mul_mono {d f g : Series} (hd : 0 ≼ d) (n : ℕ)
    (h : ∀ i ≤ n, coeff i f ≤ coeff i g) : coeff n (d*f) ≤ coeff n (d*g) := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_le_sum
  rintro ⟨i,j⟩ hij
  have he : i+j=n := Finset.mem_antidiagonal.mp hij
  have hd' : 0 ≤ coeff i d := by simpa using hd i
  exact mul_le_mul_of_nonneg_left (h j (by omega)) hd'

theorem mul_mono {d f g : Series} (hd : 0 ≼ d) (h : f ≼ g) : d*f ≼ d*g :=
  fun n => coeff_mul_mono hd n (fun i _ => h i)

private theorem nonneg_two : 0 ≼ (2 : Series) := by
  intro n
  rw [show (2:Series)=1+1 by ring]
  simp only [map_zero, map_add, coeff_one]
  split <;> norm_num

private theorem shift_succ (p : Series) (n : ℕ) : coeff (n+1) (z*p) = coeff n p := by
  simpa only [pow_one] using coeff_X_pow_mul p 1 n

private theorem shift_zero (p : Series) : coeff 0 (z*p) = 0 := by
  simp [z, coeff_zero_eq_constantCoeff]

/-- One factor of the variable makes comparison simultaneous in the level index:
a coefficient of degree n+1 depends only on coefficients of degree at most n. -/
theorem delayed_comparison (u v s : ℕ → Series) (D Q : Series)
    (hD : 0 ≼ D) (hQ : 0 ≼ Q)
    (hu : ∀ m, u m ≼ s m + z*(D*u m + Q*u (m+1)))
    (hv : ∀ m, s m + z*(D*v m + Q*v (m+1)) ≼ v m) : ∀ m, u m ≼ v m := by
  have hall : ∀ n m, coeff n (u m) ≤ coeff n (v m) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro m
      apply (hu m n).trans
      refine le_trans ?_ (hv m n)
      simp only [map_add]
      apply add_le_add_left
      cases n with
      | zero => simp [shift_zero]
      | succ k =>
        rw [shift_succ, shift_succ, map_add, map_add]
        exact add_le_add (coeff_mul_mono hD k (fun i hi => ih i (by omega) m))
          (coeff_mul_mono hQ k (fun i hi => ih i (by omega) (m+1)))
  exact fun m n => hall n m

/-- Infinite hierarchy: the implicit equation for V is its denominator identity. -/
theorem infinite_tail (u : ℕ → Series) (A D V : Series) (hD : 0 ≼ D)
    (hstep : ∀ m, u m ≼ 2*A*z^m + z*(D*u m + 2*u (m+1)))
    (hV : V = 2*A + z*(D*V+2*z*V)) : ∀ m, u m ≼ z^m*V := by
  apply delayed_comparison u (fun m => z^m*V) (fun m => 2*A*z^m) D 2 hD nonneg_two hstep
  intro m
  have he : 2*A*z^m+z*(D*(z^m*V)+2*(z^(m+1)*V)) = z^m*V := by
    calc
      _ = z^m*(2*A+z*(D*V+2*z*V)) := by rw [pow_succ]; ring
      _ = _ := congrArg (z^m * ·) hV.symm
  rw [he]
  exact fun _ => le_rfl

/-- Each level of the finite truncation contributes precisely one factor L. -/
theorem backward_step {u t B D L : Series} (hD : 0 ≼ D) (hnext : t ≼ B)
    (hu : u ≼ 2*z*t + z*(D*u)) (hL : L = 2*z + z*(D*L)) : u ≼ L*B := by
  have hz : 0 ≼ z := by intro n; simp [z, coeff_X]; split <;> norm_num
  have h2z : 0 ≼ (2*z) := by simpa using mul_mono nonneg_two hz
  have hs := add_mono (mul_mono h2z hnext) (show z*(D*u) ≼ z*(D*u) from fun _ => le_rfl)
  have hsource := trans hu hs
  have he : 2*z*B + z*(D*(L*B)) = L*B := by
    calc
      _ = (2*z+z*(D*L))*B := by ring
      _ = _ := congrArg (· * B) hL.symm
  have h := delayed_comparison (fun _ => u) (fun _ => L*B) (fun _ => 2*z*B) D 0 hD
    (fun _ => le_rfl) (fun _ => by simpa using hsource)
    (fun _ => by simpa [he] using (show L*B ≼ L*B from fun _ => le_rfl))
  exact h 0

theorem finite_tail (e : ℕ → Series) (M : ℕ) (D L V : Series) (hD : 0 ≼ D)
    (hL : L = 2*z+z*(D*L)) (hM : e M ≼ z^M*V)
    (hs : ∀ j < M, e j ≼ 2*z*e (j+1)+z*(D*e j)) :
    ∀ j ≤ M, e j ≼ L^(M-j)*(z^M*V) := by
  have aux : ∀ k j, j+k=M → e j ≼ L^k*(z^M*V) := by
    intro k
    induction k with
    | zero => intro j hj; simp at hj; subst j; simpa using hM
    | succ k ih =>
      intro j hj
      have hp := backward_step hD (ih (j+1) (by omega)) (hs j (by omega)) hL
      simpa [pow_succ', mul_assoc] using hp
  exact fun j hj => aux (M-j) j (by omega)

private theorem refl (f : Series) : f ≼ f := fun _ => le_rfl
private theorem nonneg_one : 0 ≼ (1 : Series) := by
  intro n
  simp only [map_zero, coeff_one]
  split <;> norm_num

private theorem nonneg_z : 0 ≼ z := by
  intro n
  simp only [map_zero, z, coeff_X]
  split <;> norm_num

private theorem nonneg_mul {f g : Series} (hf : 0 ≼ f) (hg : 0 ≼ g) : 0 ≼ f*g := by
  simpa using mul_mono hf hg

private theorem nonneg_add {f g : Series} (hf : 0 ≼ f) (hg : 0 ≼ g) : 0 ≼ f+g := by
  simpa using add_mono hf hg

private theorem nonneg_sub {f g : Series} (h : f ≼ g) : 0 ≼ g-f := by
  intro n
  simpa using sub_nonneg.mpr (h n)

private theorem pow_nonneg {f : Series} (h : 0 ≼ f) : ∀ k : ℕ, 0 ≼ f^k := by
  intro k
  induction k with
  | zero => simpa using nonneg_one
  | succ k ih => simpa [pow_succ] using nonneg_mul ih h

private theorem pow_le {f g : Series} (h0 : 0 ≼ f) (h : f ≼ g) : ∀ k : ℕ, f^k ≼ g^k := by
  intro k
  induction k with
  | zero => simp [refl]
  | succ k ih =>
    rw [pow_succ, pow_succ, mul_comm (g^k) g]
    exact trans (mul_mono (pow_nonneg h0 k) h) (by simpa [mul_comm] using mul_mono (trans h0 h) ih)

/-- Formal derivative of one monomial, evaluated at c. -/
def monDeriv (c : Series) : ℕ → Series
  | 0 => 0
  | k+1 => c^k + c*monDeriv c k

theorem monDeriv_succ (c : Series) (k : ℕ) : monDeriv c (k+1) = (k+1 : ℕ) * c^k := by
  induction k with
  | zero => simp [monDeriv]
  | succ k ih => rw [monDeriv, ih, pow_succ]; push_cast; ring

private theorem monDeriv_nonneg {c : Series} (h : 0 ≼ c) : ∀ k, 0 ≼ monDeriv c k := by
  intro k
  induction k with
  | zero => exact refl 0
  | succ k ih => exact nonneg_add (pow_nonneg h k) (nonneg_mul h ih)

private theorem monomial_linearisation {v u c : Series} (hv : 0 ≼ v) (hvu : v ≼ u)
    (hc : u ≼ c) : ∀ k, u^k-v^k ≼ monDeriv c k*(u-v) := by
  have hu := trans hv hvu
  have h0 := trans hu hc
  intro k
  induction k with
  | zero => simp [monDeriv, refl]
  | succ k ih =>
    have hf : u^k*(u-v) ≼ c^k*(u-v) := by
      simpa [mul_comm] using mul_mono (nonneg_sub hvu) (pow_le hu hc k)
    have hg : v*(u^k-v^k) ≼ c*(monDeriv c k*(u-v)) :=
      trans (by simpa [mul_comm] using mul_mono (nonneg_sub (pow_le hv hvu k)) (trans hvu hc))
        (mul_mono h0 ih)
    convert add_mono hf hg using 1 <;> simp only [monDeriv, pow_succ] <;> ring

/-- A finite list of connective arities; repetitions supply the integer coefficients. -/
def poly (sizes : List ℕ) (x : Series) : Series :=
  match sizes with
  | [] => 0
  | r :: rs => x^r + poly rs x

def deriv (sizes : List ℕ) (x : Series) : Series :=
  match sizes with
  | [] => 0
  | r :: rs => monDeriv x r + deriv rs x

theorem deriv_nonneg (sizes : List ℕ) {c : Series} (hc : 0 ≼ c) : 0 ≼ deriv sizes c := by
  induction sizes with
  | nil => exact refl 0
  | cons r rs ih => exact nonneg_add (monDeriv_nonneg hc r) ih

theorem polynomial_linearisation (sizes : List ℕ) {v u c : Series} (hv : 0 ≼ v)
    (hvu : v ≼ u) (hc : u ≼ c) : poly sizes u-poly sizes v ≼ deriv sizes c*(u-v) := by
  induction sizes with
  | nil => simp [poly, deriv, refl]
  | cons r rs ih =>
    convert add_mono (monomial_linearisation hv hvu hc r) ih using 1 <;>
      simp only [poly, deriv] <;> ring

/-- The truncated atomic series is A(1−z^m)^2. -/
theorem atom_gap (A : Series) (m : ℕ) (hA : 0 ≼ A) : A-A*(1-z^m)^2 ≼ 2*A*z^m := by
  have he : A-A*(1-z^m)^2 = 2*A*z^m-A*(z^m)^2 := by ring
  have h := nonneg_mul hA (pow_nonneg (pow_nonneg nonneg_z m) 2)
  intro n
  rw [he, map_sub]
  simpa using h n

/-- Both the infinite bound and the finite truncation bound from the counting
recurrences, with the coefficientwise inclusions of the underlying languages. -/
theorem counting_bounds (sizes : List ℕ) (A F L V : Series) (f U : ℕ → Series) (M : ℕ)
    (hA : 0 ≼ A) (hF : 0 ≼ F) (hf : ∀ m, 0 ≼ f m) (hfc : ∀ m, f m ≼ F)
    (hUf : ∀ j < M, f j ≼ U j) (hUc : ∀ j < M, U j ≼ F)
    (h0 : F = A + 2*z*F+z*poly sizes F)
    (hrec : ∀ m, f m = A*(1-z^m)^2 + 2*z*f (m+1)+z*poly sizes (f m))
    (htop : U M = F)
    (htr : ∀ j < M, U j = A*(1-z^j)^2 + 2*z*U (j+1)+z*poly sizes (U j))
    (hV : V = 2*A + z*(deriv sizes F*V+2*z*V))
    (hL : L = 2*z+z*(deriv sizes F*L)) :
    (∀ m, F-f m ≼ z^m*V) ∧ (∀ j ≤ M, U j-f j ≼ L^(M-j)*(z^M*V)) := by
  have hD := deriv_nonneg sizes hF
  have hinf : ∀ m, F-f m ≼ z^m*V := by
    apply infinite_tail (fun m => F-f m) A (deriv sizes F) V hD _ hV
    intro m
    have he : F-f m = (A-A*(1-z^m)^2) + z*(poly sizes F-poly sizes (f m)+2*(F-f (m+1))) := by
      calc
        _ = (A + 2*z*F+z*poly sizes F) - (A*(1-z^m)^2+2*z*f (m+1)+z*poly sizes (f m)) :=
          congrArg₂ (· - ·) h0 (hrec m)
        _ = _ := by ring
    change F-f m ≼ _
    rw [he]
    exact add_mono (atom_gap A m hA) (mul_mono nonneg_z (add_mono
      (polynomial_linearisation sizes (hf m) (hfc m) (refl F)) (refl _)))
  refine ⟨hinf, finite_tail (fun j => U j-f j) M _ _ _ hD hL (by simpa [htop] using hinf M) ?_⟩
  intro j hj
  have he : U j-f j = 2*z*(U (j+1)-f (j+1))+z*(poly sizes (U j)-poly sizes (f j)) := by
    calc
      _ = (A*(1-z^j)^2+2*z*U (j+1)+z*poly sizes (U j)) -
            (A*(1-z^j)^2+2*z*f (j+1)+z*poly sizes (f j)) :=
        congrArg₂ (· - ·) (htr j hj) (hrec j)
      _ = _ := by ring
  change U j-f j ≼ _
  rw [he]
  exact add_mono (refl _) (mul_mono nonneg_z (polynomial_linearisation sizes (hf j) (hUf j hj) (hUc j hj)))

private theorem coeff_poly_mono (sizes : List ℕ) {u v : Series} (hu : 0 ≼ u) (hv : 0 ≼ v)
    (n : ℕ) (h : ∀ i ≤ n, coeff i u ≤ coeff i v) :
    coeff n (poly sizes u) ≤ coeff n (poly sizes v) := by
  have hpow : ∀ k i, i ≤ n → coeff i (u^k) ≤ coeff i (v^k) := by
    intro k
    induction k with
    | zero => intro i _; simp
    | succ k ih =>
      intro i hi
      simp only [pow_succ]
      refine (coeff_mul_mono (pow_nonneg hu k) i (fun l hl => h l (hl.trans hi))).trans ?_
      rw [mul_comm (u^k), mul_comm (v^k)]
      exact coeff_mul_mono hv i (fun l hl => ih l (hl.trans hi))
  induction sizes with
  | nil => exact le_rfl
  | cons r rs ih => simpa [poly] using add_le_add (hpow r n le_rfl) ih

private theorem hierarchy_compare (sizes : List ℕ) (u v s t : ℕ → Series)
    (hu : ∀ j, 0 ≼ u j) (hv : ∀ j, 0 ≼ v j) (hst : ∀ j, s j ≼ t j)
    (huE : ∀ j, u j = s j + z*(2*u (j+1)+poly sizes (u j)))
    (hvE : ∀ j, v j = t j + z*(2*v (j+1)+poly sizes (v j))) : ∀ j, u j ≼ v j := by
  have hall : ∀ n j, coeff n (u j) ≤ coeff n (v j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j
      calc
        _ = coeff n (s j + z*(2*u (j+1)+poly sizes (u j))) := congrArg _ (huE j)
        _ ≤ coeff n (t j + z*(2*v (j+1)+poly sizes (v j))) := by
          simp only [map_add]
          apply add_le_add (hst j n)
          cases n with
          | zero => simp [shift_zero]
          | succ k =>
            rw [shift_succ, shift_succ, map_add, map_add]
            exact add_le_add (coeff_mul_mono nonneg_two k (fun i hi => ih i (by omega) (j+1)))
              (coeff_poly_mono sizes (hu j) (hv j) k (fun i hi => ih i (by omega) j))
        _ = _ := congrArg _ (hvE j).symm
  exact fun j n => hall n j

private theorem root_compare (sizes : List ℕ) {u v s t : Series}
    (hu : 0 ≼ u) (hv : 0 ≼ v) (hst : s ≼ t)
    (huE : u = s+z*poly sizes u) (hvE : v = t+z*poly sizes v) : u ≼ v := by
  have hall : ∀ n, coeff n u ≤ coeff n v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      calc
        _ = coeff n (s+z*poly sizes u) := congrArg _ huE
        _ ≤ coeff n (t+z*poly sizes v) := by
          simp only [map_add]
          apply add_le_add (hst n)
          cases n with
          | zero => simp [shift_zero]
          | succ k =>
            rw [shift_succ, shift_succ]
            exact coeff_poly_mono sizes hu hv k (fun i hi => ih i (by omega))
        _ = _ := congrArg _ hvE.symm
  exact hall

/-- One De Bruijn index of each strictly positive size. -/
def indices : Series := PowerSeries.mk (fun n => if n=0 then 0 else 1)
def atoms : Series := z*indices^2

private theorem indices_nonneg : 0 ≼ indices := by
  intro n
  simp only [indices, coeff_mk, map_zero]
  split <;> norm_num

theorem truncated_atoms (m : ℕ) : 0 ≼ atoms*(1-z^m)^2 ∧ atoms*(1-z^m)^2 ≼ atoms := by
  have hi : 0 ≼ indices*(1-z^m) := by
    intro n
    rw [mul_sub, mul_one, map_sub, map_zero, coeff_mul_X_pow']
    simp only [indices, coeff_mk]
    split_ifs <;> norm_num
    omega
  have hlt : indices*(1-z^m) ≼ indices := by
    intro n
    rw [mul_sub, mul_one, map_sub]
    have hnn := nonneg_mul indices_nonneg (pow_nonneg nonneg_z m) n
    simpa using hnn
  have he : atoms*(1-z^m)^2 = z*(indices*(1-z^m))^2 := by unfold atoms; ring
  rw [he]
  exact ⟨nonneg_mul nonneg_z (pow_nonneg hi 2), mul_mono nonneg_z (pow_le hi hlt 2)⟩

theorem atoms_closed_form : atoms = z^3*((1-z)⁻¹)^2 := by
  have hI : indices = z+z*indices := by
    ext n
    cases n with
    | zero => simp [indices, z, coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [map_add, shift_succ]
      cases n with
      | zero => simp [indices, z, coeff_X]
      | succ n => simp [indices, z, coeff_X]
  have hn : constantCoeff (1-z) ≠ 0 := by simp [z]
  have he : indices = z*(1-z)⁻¹ := (eq_mul_inv_iff_mul_eq hn).mpr (by
    calc
      indices*(1-z) = indices-z*indices := by ring
      _ = (z+z*indices)-z*indices := congrArg (· - z*indices) hI
      _ = z := by ring)
  rw [atoms, he]
  ring

def envelope (D : Series) : Series := 2*atoms*(1-(z*D+2*z^2))⁻¹
def propagator (D : Series) : Series := 2*z*(1-z*D)⁻¹

private theorem inverse_identity (a d : Series) (hd : constantCoeff d = 0) :
    a*(1-d)⁻¹ = a+d*(a*(1-d)⁻¹) := by
  have h : (1-d)*(a*(1-d)⁻¹) = a := by
    calc
      _ = a*((1-d)*(1-d)⁻¹) := by ring
      _ = a := by rw [PowerSeries.mul_inv_cancel _ (by simp [hd]), mul_one]
  calc
    _ = (1-d)*(a*(1-d)⁻¹)+d*(a*(1-d)⁻¹) := by ring
    _ = _ := congrArg (· + d*(a*(1-d)⁻¹)) h

theorem envelope_identity (D : Series) : envelope D = 2*atoms+z*(D*envelope D+2*z*envelope D) := by
  calc
    _ = 2*atoms+(z*D+2*z^2)*envelope D := inverse_identity _ _ (by simp [z])
    _ = _ := by ring

theorem propagator_identity (D : Series) : propagator D = 2*z+z*(D*propagator D) := by
  calc
    _ = 2*z+(z*D)*propagator D := inverse_identity _ _ (by simp [z])
    _ = _ := by ring

/-- Concrete atomic series: for nonnegative solutions of the three counting
systems, all inclusions and coefficientwise error bounds follow. -/
theorem formula_series_bounds (sizes : List ℕ) (F : Series) (f U : ℕ → Series) (M : ℕ)
    (hF : 0 ≼ F) (hf : ∀ m, 0 ≼ f m) (hU : ∀ j ≤ M, 0 ≼ U j)
    (h0 : F = atoms+2*z*F+z*poly sizes F)
    (hrec : ∀ m, f m = atoms*(1-z^m)^2 + 2*z*f (m+1)+z*poly sizes (f m))
    (htop : U M = F)
    (htr : ∀ j < M, U j = atoms*(1-z^j)^2 + 2*z*U (j+1)+z*poly sizes (U j))
    :
    (∀ m, 0 ≼ F-f m ∧ F-f m ≼ z^m*envelope (deriv sizes F)) ∧
    (∀ j ≤ M, f j ≼ U j ∧ U j ≼ F ∧ 0 ≼ U j-f j ∧ U j-f j ≼
      (propagator (deriv sizes F))^(M-j)*(z^M*envelope (deriv sizes F))) := by
  have hfc : ∀ j, f j ≼ F := by
    apply hierarchy_compare sizes f (fun _ => F) (fun j => atoms*(1-z^j)^2) (fun _ => atoms)
      hf (fun _ => hF) (fun j => (truncated_atoms j).2)
    · intro j; exact (hrec j).trans (by ring)
    · intro j; exact h0.trans (by ring)
  have h2z := nonneg_mul nonneg_two nonneg_z
  have aux : ∀ k j, j+k=M → f j ≼ U j ∧ U j ≼ F := by
    intro k
    induction k with
    | zero =>
      intro j hj
      simp only [Nat.add_zero] at hj
      subst j
      rw [htop]
      exact ⟨hfc M, refl F⟩
    | succ k ih =>
      intro j hj
      have hj' : j < M := by omega
      have hn := ih (j+1) (by omega)
      exact ⟨root_compare sizes (hf j) (hU j hj'.le) (add_mono (refl _) (mul_mono h2z hn.1))
                (hrec j) (htr j hj'),
             root_compare sizes (hU j hj'.le) hF (add_mono (truncated_atoms j).2 (mul_mono h2z hn.2))
                (htr j hj') h0⟩
  have hcomp (j : ℕ) (hj : j ≤ M) := aux (M-j) j (by omega)
  have bounds := counting_bounds sizes atoms F _ _ f U M
    (nonneg_mul nonneg_z (pow_nonneg indices_nonneg 2)) hF hf hfc
    (fun j hj => (hcomp j hj.le).1) (fun j hj => (hcomp j hj.le).2) h0 hrec htop htr (envelope_identity _) (propagator_identity _)
  exact ⟨fun m => ⟨nonneg_sub (hfc m), bounds.1 m⟩, fun j hj =>
    ⟨(hcomp j hj).1, (hcomp j hj).2, nonneg_sub (hcomp j hj).1, bounds.2 j hj⟩⟩

end Density.Tails
