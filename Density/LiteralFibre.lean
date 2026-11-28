import Density.Rules

/-! Exact-size fibre of the literal rules, including exhaustiveness and
absence of duplicate encodings. The size n is that of the *quantifier body*. -/
namespace Density.LiteralFibre
open Density Formula Rules
open scoped BigOperators

structure Code where
  j : ℕ
  k : ℕ
  odd : Bool
  inc : Bool
deriving DecidableEq

def body (c : Code) := signedLit c.k c.odd (orientation c.inc c.j)

def flip (c : Code) : Code :=
  ⟨c.j, if c.odd then c.k+1 else c.k, !c.odd, c.inc⟩

def parse : Formula → Option Code
  | .mem 0 (j+1) => some ⟨j,0,false,true⟩
  | .mem (j+1) 0 => some ⟨j,0,false,false⟩
  | .neg f => (parse f).map flip
  | _ => none

private theorem neg_signed (k : ℕ) (f : Formula) :
    signedLit k true f = .neg (signedLit k false f) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [signedLit,ih]

private theorem flip_body (c : Code) : body (flip c) = .neg (body c) := by
  rcases c with ⟨j,k,od,inc⟩
  cases od <;> simp [flip,body,signedLit,neg_signed]

private theorem double (c : Code) : flip (flip c) = {c with k := c.k+1} := by
  rcases c with ⟨j,k,od,inc⟩; cases od <;> rfl

@[simp] theorem parse_body (c : Code) : parse (body c) = some c := by
  rcases c with ⟨j,k,od,inc⟩
  induction k with
  | zero => cases od <;> cases inc <;> rfl
  | succ k ih =>
    change ((parse (body ⟨j,k,od,inc⟩)).map flip).map flip = _
    rw [ih]; simp [double]

theorem body_injective : Function.Injective body := by
  intro a b h
  simpa using congrArg parse h

theorem inverse {f : Formula} {c : Code} (h : parse f = some c) : body c = f := by
  induction f generalizing c with
  | mem i j => cases i <;> cases j <;> simp only [parse,Option.some.injEq] at h <;> cases h <;> rfl
  | neg p ih =>
    cases e : parse p with
    | none => simp [parse,e] at h
    | some d =>
      have e' : flip d = c := by simpa [parse,e] using h
      rw [←e',flip_body,ih e]
  | _ => simp [parse] at h

theorem failure {f : Formula} (h : parse f = none) (op : Quant) (s : Bool) :
    literal? f op s = none := by
  induction f generalizing s with
  | mem i j => cases i <;> cases j <;> simp_all [parse,literal?]
  | neg p ih => apply ih; simpa [parse] using h
  | _ => rfl

def keys (m n : ℕ) : Finset ((ℕ × ℕ) × Bool) :=
  (((Finset.range m ×ˢ Finset.range (n+1)) ×ˢ Finset.univ).filter
    (fun x => x.1.1 + 4 + 2*x.1.2 + (if x.2 then 1 else 0) = n))

def code (x : ((ℕ × ℕ) × Bool) × Bool) : Code := ⟨x.1.1.1,x.1.1.2,x.1.2,x.2⟩

def count (f : Formula) (tag : Label) :=
  indicator ((literal? f .univ false).getD .unknown) tag +
  indicator ((literal? f .exist false).getD .unknown) tag

private lemma body_size (c : Code) : (body c).size = c.j+4+2*c.k+(if c.odd then 1 else 0) := by
  have h := seed_size .univ c.inc c.j c.k c.odd
  change (body c).size+1 = c.j+5+2*c.k+(if c.odd then 1 else 0) at h
  omega

private lemma body_scope (c : Code) (m : ℕ) : (body c).Scoped (m+1) ↔ c.j<m :=
  seed_scope .univ c.inc c.j c.k c.odd m

private lemma key_mem {j k m n : ℕ} {b : Bool} : ((j,k),b) ∈ keys m n ↔
    j<m ∧ j+4+2*k+(if b then 1 else 0) = n := by
  simp only [keys,Finset.mem_filter,Finset.mem_product,Finset.mem_range,
    Finset.mem_univ, and_true]
  omega

private def encode (x : ((ℕ × ℕ) × Bool) × Bool) := body (code x)

private theorem encode_inj : Function.Injective encode := by
  rintro ⟨⟨⟨j,k⟩,od⟩,inc⟩ ⟨⟨⟨j',k'⟩,od'⟩,inc'⟩ h
  have eq := body_injective h
  simp only [code,Code.mk.injEq] at eq
  rcases eq with ⟨rfl,rfl,rfl,rfl⟩
  rfl

private theorem literal_pairs' (k : ℕ) (od : Bool) (f : Formula) (op : Quant) (s : Bool) :
    literal? (signedLit k od f) op s = literal? f op (if od then !s else s) := by
  induction k with
  | zero => cases od <;> rfl
  | succ k ih => simpa only [signedLit,literal?,Bool.not_not] using ih

private theorem flags (j k : ℕ) (od : Bool) (tag : Label) (h : tag ≠ .unknown) :
    count (body ⟨j,k,od,true⟩) tag + count (body ⟨j,k,od,false⟩) tag =
      (if od then (if tag = .yes then 2 else 1) else (if tag = .yes then 1 else 2)) := by
  cases tag <;> cases od <;> first | contradiction | (simp only [count,body,literal_pairs']; rfl)

/-- Exact literal source in the slice of all m+1-open bodies of size n.
True weights are (1,2) for even/odd chains, false weights are (2,1). -/
theorem fibre (A : Finset Formula) (m n : ℕ) (tag : Label) (htag : tag ≠ .unknown)
    (hA : ∀ f, f ∈ A ↔ f.Scoped (m+1) ∧ f.size=n) :
    ∑ f ∈ A, count f tag =
      ∑ k ∈ keys m n, (if k.2 then (if tag=.yes then 2 else 1)
                              else (if tag=.yes then 1 else 2)) := by
  classical
  let K := keys m n ×ˢ (Finset.univ : Finset Bool)
  have sub : K.image encode ⊆ A := by
    intro f hf
    obtain ⟨⟨⟨⟨j,k⟩,od⟩,inc⟩,hx,rfl⟩ := Finset.mem_image.mp hf
    have hx' := key_mem.mp (Finset.mem_product.mp hx).1
    apply (hA _).2
    exact ⟨(body_scope _ m).2 hx'.1,(body_size _).trans hx'.2⟩
  have nz : ∀ f ∈ A, f ∉ K.image encode → count f tag = 0 := by
    intro f hf miss
    have s := (hA _).1 hf
    cases h : parse f with
    | none => simp [count,failure h,indicator,Ne.symm htag]
    | some c =>
      exfalso
      have eq := inverse h
      rw [←eq] at s
      apply miss
      refine Finset.mem_image.mpr ⟨(((c.j,c.k),c.odd),c.inc),?_,eq⟩
      exact Finset.mem_product.mpr ⟨key_mem.mpr ⟨(body_scope _ _).1 s.1,
        (body_size _).symm.trans s.2⟩,Finset.mem_univ _⟩
  calc
    _ = ∑ f ∈ K.image encode, count f tag := (Finset.sum_subset sub nz).symm
    _ = ∑ x ∈ K, count (encode x) tag := Finset.sum_image encode_inj.injOn
    _ = _ := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro x _
      rcases x with ⟨⟨j,k⟩,od⟩
      rw [Fintype.sum_bool]
      exact flags j k od tag htag

/-- Pairs for the common even-chain seed, at the size of the *quantified*
literal. Thus the smallest possible size is five. -/
def evenPairs (m n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m ×ˢ Finset.range n).filter (fun x => x.1+5+2*x.2=n)

def eCoeff (m n : ℕ) : ℕ := (evenPairs m n).card

private theorem keys_split (m n : ℕ) :
    keys m n = (evenPairs m (n+1)).image (fun x => (x,false)) ∪
      (evenPairs m n).image (fun x => (x,true)) := by
  ext x
  rcases x with ⟨⟨j,k⟩,od⟩
  cases od <;> simp [keys,evenPairs] <;> omega

private theorem split_disjoint (m n : ℕ) :
    Disjoint ((evenPairs m (n+1)).image (fun x => (x,false)))
      ((evenPairs m n).image (fun x => (x,true))) := by
  rw [Finset.disjoint_left]
  rintro _ ha hb
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
  simp at hb

private theorem keys_sum (m n : ℕ) (w : Bool → ℕ) :
    ∑ k ∈ keys m n, w k.2 = w false * eCoeff m (n+1) + w true * eCoeff m n := by
  rw [keys_split,Finset.sum_union (split_disjoint _ _),Finset.sum_image,Finset.sum_image]
  · simp [eCoeff,Nat.mul_comm]
  · intro _ _ _ _ h
    exact (Prod.mk.inj h).1
  · intro _ _ _ _ h
    exact (Prod.mk.inj h).1

/-- Coefficient of (1+2z)E_m at degree n+1. -/
theorem yes_fibre (A : Finset Formula) (m n : ℕ)
    (hA : ∀ f, f ∈ A ↔ f.Scoped (m+1) ∧ f.size=n) :
    ∑ f ∈ A, count f .yes = eCoeff m (n+1) + 2*eCoeff m n := by
  rw [fibre A m n .yes (by decide) hA]
  simpa using keys_sum m n (fun od => if od then 2 else 1)

/-- Coefficient of (2+z)E_m at degree n+1. -/
theorem no_fibre (A : Finset Formula) (m n : ℕ)
    (hA : ∀ f, f ∈ A ↔ f.Scoped (m+1) ∧ f.size=n) :
    ∑ f ∈ A, count f .no = 2*eCoeff m (n+1) + eCoeff m n := by
  rw [fibre A m n .no (by decide) hA]
  simpa using keys_sum m n (fun od => if od then 1 else 2)

end Density.LiteralFibre
