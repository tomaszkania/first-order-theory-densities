import Std

/-!
A second implementation of the finite numerical lower bound of Appendix B.
Every number in the recurrences is an integer in units of `scale⁻¹`.
The final tests reduce in the kernel; no external code supplies the table.
The analytic link between the recurrences and densities is in Appendix B.
-/
namespace Density.Computation

def scale : Nat := 10^18
def rLo : Nat := 252739909958495451
def rHi : Nat := 252739909958495452

def down (x y : Nat) : Nat := x*y/scale
def ceilDiv (x y : Nat) : Nat := (x+y-1)/y
def up (x y : Nat) : Nat := ceilDiv (x*y) scale

/-- Squaring the defining identity twice on the positive branches. -/
def radicand (x : Nat) : Nat := scale^2 + 3*x^2 - 4*scale*x
theorem radius_checks :
    0 < rLo ∧ rLo < rHi ∧ 2*rHi < scale ∧
    4*scale*rHi < scale^2 + 3*rHi^2 ∧
    8*rLo^4 < (radicand rLo)^2 ∧ (radicand rHi)^2 < 8*rHi^4 := by decide +kernel

def aHi := ceilDiv (scale*(scale-3*rLo)) (4*rLo)
def aLo := scale*(scale-3*rHi)/(4*rHi)

/-- Upper grid bound on rho^M (and thus on rho^M V(rho), since V(rho)<1). -/
def powerUpper : Nat → Nat
  | 0 => scale
  | n+1 => up rHi (powerUpper n)

/-- Input atom data at a given depth: bounds on the atomic series, and
lower bounds on the two analytic seeds in the labelled recurrences. -/
structure Seeds where
  al : Nat
  au : Nat
  t : Nat
  f : Nat
deriving Repr

def seed0 := down (down rLo rLo) rLo
def seed1 := ((down (down seed0 rLo) rLo)*scale)/(scale-down rLo rLo)

/-- Build depths M-1,...,0. The partial atomic geometric sum s has update
s ↦ rho*(1+s); the two literal seeds obey simple geometric recurrences. -/
def seeds : Nat → Nat → Nat → Nat → Nat → List Seeds → List Seeds
  | 0, _, _, _, _, acc => acc
  | n+1, sl, su, dl, el, acc =>
    let row : Seeds := ⟨down rLo (down sl sl), up rHi (up su su),
      down (scale+2*rLo) el, dl + down (2*scale+rLo) el⟩
    seeds n (down rLo (scale+sl)) (up rHi (scale+su))
      (seed0 + down (down rLo rLo) dl) (seed1 + down rLo el) (row :: acc)

def picard (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => picard f k (f x)

structure FormulaBounds where
  row : Seeds
  al : Nat
  au : Nat
deriving Repr

/-- Propagate bounds for the least scalar fixed point by 64 Picard steps,
starting at zero below and at an upper bound for a above. Accumulate the
result in order of increasing depth. -/
def formulaBounds : List Seeds → Nat → Nat → List FormulaBounds → List FormulaBounds
  | [], _, _, acc => acc
  | s::ss, yl, yu, acc =>
    let l := picard (fun x => s.al + down (2*rLo) yl + down rLo x +
      down (2*rLo) (down x x)) 64 0
    let u := picard (fun x => s.au + up (2*rHi) yu + up rHi x +
      up (2*rHi) (up x x)) 64 aHi
    formulaBounds ss l u (⟨s,l,u⟩::acc)

structure Params where
  t : Nat
  f : Nat
  a : Nat
  d : Nat
deriving Repr

/-- Lower bounds on 2*rho*a_m and 2*rho*d_m. The balance factor is
(1-rho)/(2*rho)-2*a_m; use the upper endpoints in its lower bound. -/
def parameters : List FormulaBounds → Nat → List Params → List Params
  | [], _, acc => acc
  | s::ss, d, acc =>
    let fac := scale*(scale-rHi)/(2*rHi) - 2*s.au
    parameters ss (down fac d)
      (⟨s.row.t,s.row.f,down (2*rLo) s.al,down (2*rLo) d⟩ :: acc)

structure Entry where
  t : Nat
  f : Nat
  p : Nat
  q : Nat
deriving Repr, DecidableEq

def zero : Entry := ⟨0,0,0,0⟩

/-- All four recurrences, with m traversed downwards. The previous-budget
row and parameters are in decreasing depth order. -/
def nextRow : List Params → List Entry → Entry → List Entry
  | k::ks, h::hs, n =>
    let w : Entry :=
      ⟨k.t + down (2*rLo) n.t + down rLo h.f + down k.a h.t,
       k.f + down (2*rLo) n.f + down rLo h.t + down k.a h.f,
       down (2*rLo) n.p + down rLo h.q + down k.a h.p + down k.d h.t,
       down (2*rLo) n.q + down rLo h.p + down k.a h.q + down k.d h.f⟩
    w :: nextRow ks hs w
  | _, _, _ => []

def rows (ks : List Params) : Nat → List Entry → List Entry
  | 0, hs => hs
  | h+1, hs => rows ks h (nextRow ks hs zero)

/-- Two downward-rounded amplitudes, as integers with denominator scale. -/
def amplitudes (n h m : Nat) : Nat × Nat :=
  let ss := seeds m 0 0 0 0 []
  let vals := formulaBounds ss (aLo-powerUpper m) aHi []
  let ks := parameters (vals.take n) scale []
  let rs := rows ks (h+1) (List.replicate n zero)
  let root := rs.getLast?.getD zero
  (root.p, root.q)

def thetaLo := (scale*rLo)/(scale-2*rLo)

/-- The cross-multiplied lower-bound comparison for p,q,theta in units of
1/scale and threshold b/c. -/
def exceeds (p q k b c : Nat) : Prop :=
  c*(scale+k)*p > b*(scale*(scale-q)+k*p)

instance (p q k b c : Nat) : Decidable (exceeds p q k b c) :=
  inferInstanceAs (Decidable (_ > _))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem amplitudes_120 : amplitudes 120 120 140 =
    (397325528245311065, 414092355557236674) := by decide +kernel

/-- Finite exact arithmetic, with both amplitudes rounded down independently
of the accompanying Python implementation. -/
theorem lower_bound_120 :
    exceeds (amplitudes 120 120 140).1 (amplitudes 120 120 140).2
      thetaLo 76097779 100000000 := by
  rw [amplitudes_120]
  decide +kernel
end Density.Computation
