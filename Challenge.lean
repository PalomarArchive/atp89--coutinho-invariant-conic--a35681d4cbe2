module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

/-!
# Index equations and invariant curves for a fixed quadratic field

The projective field is given by vx, vy and vz. In the affine chart the
coordinates are t = x and h = y - x². The four nodes lie on the conic H.
Admissibility here means the two displayed index sums and the four local
bounds. Actual degrees require a nonzero squarefree homogeneous form
with a linear cofactor. This statement concerns one explicit field.
-/
noncomputable section
namespace Conic
open Polynomial
abbrev P := ℂ[X]
abbrev Biv := Polynomial P
def A : P := 10 * (X^2 - 1) * (X^2 - 4)
def B : P := 40 * X^3 + 20 * X^2 - 100 * X - 32
def D : P := 40 * X - 20
def L : P := -20 * X
def dt (f : Biv) : Biv := f.sum (fun i a => monomial i (derivative a))
def Wt : Biv := C A + X * C L - X * (X * 10)
def Nh : Biv := C B + X * C D
end Conic
namespace Conic
open MvPolynomial
abbrev Form := MvPolynomial (Fin 3) ℂ
def H : Form := X 1 * X 2 - X 0 ^ 2
def vx {R : Type} [CommRing R] (x y z : R) :=
  -10*x*y+16*x*z-10*y^2+40*z^2
def vy {R : Type} [CommRing R] (x y z : R) :=
  32*x^2-50*x*y+80*x*z-10*y^2-16*y*z
def vz {R : Type} [CommRing R] (x y z : R) :=
  -20*x^2-20*x*y+50*x*z+10*y*z+16*z^2

def V (f : Form) : Form :=
  vx (X 0) (X 1) (X 2)*pderiv 0 f +
  vy (X 0) (X 1) (X 2)*pderiv 1 f +
  vz (X 0) (X 1) (X 2)*pderiv 2 f
def K (u v w : ℂ) : Form := C u * X 0 + C v * X 1 + C w * X 2
end Conic
namespace Conic
open Polynomial
def atPoint (t h : ℂ) : Biv →+* ℂ := eval₂RingHom (evalRingHom t) h
def singular (t h : ℂ) := atPoint t h Wt = 0 ∧ atPoint t h (X*Nh) = 0
def jac (t h : ℂ) :=
  atPoint t h (dt Wt) * atPoint t h (derivative (X*Nh)) -
  atPoint t h (derivative Wt) * atPoint t h (dt (X*Nh))
def cubic : P := 10*X^3-5*X^2-20*X+1
open scoped Classical
def nodes : Finset ℂ := {-2,-1,1,2}
def extra : Finset ℂ := cubic.roots.toFinset
def tangent (x : ℂ) := atPoint x 0 (dt Wt)
def normal (x : ℂ) := atPoint x 0 (derivative (X*Nh))
def ratio (x : ℂ) := normal x / tangent x
def I₁ (x : ℂ) (p : ℕ × ℕ) : ℂ :=
  (ratio x)⁻¹*p.1 + ratio x*p.2 + p.1 + p.2
def I₂ (x : ℂ) (p : ℕ × ℕ) : ℂ :=
  (ratio x)⁻¹*(p.1:ℂ)^2 + ratio x*(p.2:ℂ)^2 + 2*p.1*p.2

def admissible (m : ℕ) : Prop :=
  ∃ a b c d : ℕ × ℕ,
    a.1 + a.2 ≤ m ∧ b.1 + b.2 ≤ m ∧ c.1 + c.2 ≤ m ∧ d.1 + d.2 ≤ m ∧
    I₁ (-2) a + I₁ (-1) b + I₁ 1 c + I₁ 2 d = 4*m ∧
    I₂ (-2) a + I₂ (-1) b + I₂ 1 c + I₂ 2 d = (m:ℂ)^2
def actual (m : ℕ) : Prop := ∃ (F : Form) (u v w : ℂ),
  F.IsHomogeneous m ∧ F ≠ 0 ∧ V F = K u v w * F ∧ Squarefree F
end Conic
namespace Conic
open MvPolynomial

/-- Only degree two occurs, although every positive multiple of ten is admissible. -/
theorem coutinho :
    Irreducible H ∧ H.IsHomogeneous 2 ∧ V H = 0 ∧
    (∀ (F : Form) (m : ℕ) (u v w : ℂ), F.IsHomogeneous m → F ≠ 0 →
      V F = K u v w * F → ∃ (n : ℕ) (c : ℂ), c ≠ 0 ∧ m = 2*n ∧ F = C c * H^n) ∧
    (∀ x y : ℂ, vz x y 0 = 0 → x*vy x y 0 - y*vx x y 0 = 0 → x = 0 ∧ y = 0) ∧
    (∀ x y : ℂ, singular x (y-x^2) ↔
      vx x y 1 = x*vz x y 1 ∧ vy x y 1 = y*vz x y 1) ∧
    (nodes ∪ extra).card = 7 ∧
    (∀ x : ℂ, x ∈ nodes ∪ extra ↔ ∃! h : ℂ, singular x h) ∧
    (∀ x h : ℂ, singular x h → jac x h ≠ 0) ∧
    (∀ x ∈ nodes, singular x 0 ∧ atPoint x 0 (dt (Polynomial.X*Nh)) = 0 ∧
      tangent x ≠ 0 ∧ normal x ≠ 0 ∧ ratio x = (5+x)/5 ∧
      ∃ p : ℕ, 0 < p ∧ ratio x = p/5) ∧
    (∀ m : ℕ, 0 < m → (actual m ↔ m = 2)) ∧
    (∀ l : ℕ, 0 < l → admissible (10*l) ∧ ¬ actual (10*l)) ∧
    (∀ N : ℕ, ∃ m : ℕ, N < m ∧ admissible m ∧ ¬ actual m) :=
  by sorry
end Conic
end
