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
end

/-! ## Coutinho -/
section
/-!
# A quadratic example for Coutinho’s index equations

The main result is Conic.coutinho at the end of this file.
All coefficients are exact. Here t = X/Z and h = Y/Z - t².
The symbols X and C in univariate contexts are the indeterminate
and the inclusion of constants. In the homogeneous ring X 0, X 1
and X 2 stand for the three coordinates X, Y and Z.
-/

/-! ## 1. The conic chart and its polynomial coefficients -/

noncomputable section
namespace Conic
open Polynomial




def E : P := 20 * X^2 - 32


def g (u v w m : ℂ) : P := C u * X + C v * X^2 + C w +
  C m * (20 * X^3 + 10 * X^2 - 50 * X - 16)
def k (v m : ℂ) : P := C v + C m * (20 * X - 10)
theorem db : B = derivative A + E := by
  norm_num [A,B,E,derivative_mul,derivative_pow]
  rw [show (C (2 : ℂ) : P) = 2 by exact map_ofNat C 2]
  ring
theorem A_ne : A ≠ 0 := by
  intro h
  have := congrArg (eval (0 : ℂ)) h
  norm_num [A] at this
end Conic
end

/-! ## 2. Root multiplicities and descent of denominators -/

noncomputable section
namespace Conic
open Polynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

lemma slope {F q : P} (hn : F ≠ 0) (h : A * derivative F = q * F)
    {z : ℂ} (hz : F.IsRoot z) :
    A.IsRoot z ∧ ∃ n : ℕ, eval z q = (n+1 : ℂ) * eval z (derivative A) := by
  obtain ⟨p,hp,hz'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hn z
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hn).mpr hz).ne'
  rw [en] at hp
  have pn : eval z p ≠ 0 := fun he => hz' (dvd_iff_isRoot.mpr he)
  rw [hp, derivative_mul, derivative_pow_succ, derivative_X_sub_C, pow_succ] at h
  have e : A * (C ((n:ℂ)+1) * p + (X-C z)*derivative p) = (X-C z)*(q*p) := by
    apply mul_left_cancel₀ (pow_ne_zero n (X_sub_C_ne_zero z))
    linear_combination h
  have az : A.IsRoot z := by
    have ee := congrArg (eval z) e
    simp [eval_mul, eval_add, eval_sub, pn, show (n:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n] at ee
    exact ee
  refine ⟨az,n,?_⟩
  obtain ⟨a,ha⟩ := dvd_iff_isRoot.mpr az
  rw [ha, mul_assoc] at e
  have ea := congrArg (eval z) (mul_left_cancel₀ (X_sub_C_ne_zero z) e)
  simp [eval_mul, eval_add, eval_sub] at ea
  rw [ha, derivative_mul, derivative_X_sub_C]
  simp [eval_mul, eval_add, eval_sub]
  apply mul_right_cancel₀ pn
  linear_combination -ea

lemma rootsA {z : ℂ} (ha : A.IsRoot z) :
    z = -2 ∨ z = -1 ∨ z = 1 ∨ z = 2 := by
  change eval z A = 0 at ha
  have e : (z+2)*(z+1)*(z-1)*(z-2)=0 := by
    norm_num [A] at ha
    rcases ha with h|h
    · linear_combination (z^2-4)*h
    · linear_combination (z^2-1)*h
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at e
  tauto

lemma nres {z j : ℂ} (hj : j = 1 ∨ j = 2) (ha : A.IsRoot z) (n : ℕ) :
    j * eval z E - ((n:ℂ)+1) * eval z (derivative A) ≠ 0 := by
  intro he
  rw [show derivative A = B-E by rw [db]; ring] at he
  have hn := Nat.cast_nonneg (α := ℝ) n
  rcases rootsA ha with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl <;>
    norm_num [B,E] at he <;> apply_fun Complex.re at he <;>
    norm_num [Complex.mul_re] at he <;> linarith

theorem descent (j : ℂ) (hj : j = 1 ∨ j = 2) (F Y q R : P)
    (hn : F ≠ 0) (h : A * derivative F = q * F)
    (e : A * derivative Y + (C j * E - q) * Y = R * F) : F ∣ Y := by
  by_cases hc : F.natDegree = 0
  · have hf := eq_C_of_natDegree_eq_zero hc
    rw [hf] at hn ⊢
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun he => hn (by rw [he,map_zero])))).dvd
  have hp : 0 < F.degree := by rw [degree_eq_natDegree hn]; exact_mod_cast Nat.pos_of_ne_zero hc
  obtain ⟨z,hz⟩ := Complex.exists_root hp
  obtain ⟨ha,n,hq⟩ := slope hn h hz
  have hy : Y.IsRoot z := by
    have ee := congrArg (eval z) e
    simp only [IsRoot.def] at ha hz
    simp [eval_mul, eval_add, eval_sub, ha, hz, hq] at ee
    exact ee.resolve_left (nres hj ha n)
  obtain ⟨f,hf⟩ := dvd_iff_isRoot.mpr hz
  obtain ⟨y,ey⟩ := dvd_iff_isRoot.mpr hy
  obtain ⟨a,ea⟩ := dvd_iff_isRoot.mpr ha
  have fn : f ≠ 0 := fun he => hn (by rw [hf, he,mul_zero])
  have lt : f.natDegree < F.natDegree := by
    rw [hf,natDegree_mul (X_sub_C_ne_zero z) fn,natDegree_X_sub_C]; omega
  rw [hf,derivative_mul,derivative_X_sub_C,ea] at h
  rw [hf,ey,derivative_mul,derivative_X_sub_C,ea] at e
  rw [hf,ey]
  apply mul_dvd_mul_left
  apply descent j hj f y (q-a) R fn
  · apply mul_left_cancel₀ (X_sub_C_ne_zero z)
    rw [ea]
    linear_combination h
  · apply mul_left_cancel₀ (X_sub_C_ne_zero z)
    rw [ea]
    linear_combination e
termination_by F.natDegree
end Conic
end

/-! ## 3. Degree bounds for the two auxiliary polynomials -/

noncomputable section
namespace Conic
open Polynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

lemma high (f : P) (h : f.natDegree ≠ 0) :
    f.natDegree + 3 ≤ (A * derivative f).natDegree := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h
  have hc : f.coeff (n+1) ≠ 0 := by
    rw [← Nat.succ_eq_add_one,← hn,coeff_natDegree,leadingCoeff_ne_zero]
    intro hf
    exact h (by rw [hf,natDegree_zero])
  have hd : (derivative f).coeff n ≠ 0 := by
    rw [coeff_derivative]
    exact mul_ne_zero hc (by exact_mod_cast Nat.succ_ne_zero n)
  have dn : derivative f ≠ 0 := fun he => hd (by rw [he,coeff_zero])
  have hA : A.natDegree = 4 := by unfold A; compute_degree!
  rw [natDegree_mul A_ne dn,hA]
  have := le_natDegree_of_ne_zero hd
  omega

lemma bound {f p q : P} {d : ℕ} (e : A * derivative f + p * f = q)
    (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ d+3) : f.natDegree ≤ d := by
  by_cases hn : f.natDegree = 0
  · omega
  have ht := high f hn
  rw [show A*derivative f = q - p*f by linear_combination e] at ht
  have := ht.trans (natDegree_sub_le_of_le hq (natDegree_mul_le_of_le hp (le_refl f.natDegree)))
  omega

lemma bounds {r s : P} {u v w m : ℂ}
    (e : A*derivative r+E*r=A*k v m-L*g u v w m)
    (b : A*derivative s+2*E*s=20*A*g u v w m -
      2*L*(A*derivative r-derivative A*r)-2*D*A*r) :
    r.natDegree ≤ 2 ∧ s.natDegree ≤ 4 := by
  have hr : r.natDegree ≤ 2 := by
    apply bound e
    · unfold E; compute_degree!
    · unfold A L k g; compute_degree!
  have hd : (derivative r).natDegree ≤ 1 := (natDegree_derivative_le r).trans (by omega)
  refine ⟨hr,bound b ?_ ?_⟩
  · unfold E; compute_degree!
  · have da : (derivative A).natDegree ≤ 3 := by
      rw [show derivative A = B-E by rw [db];ring]
      unfold B E; compute_degree!
    exact natDegree_sub_le_of_le (natDegree_sub_le_of_le
      (show (20*A*g u v w m).natDegree ≤ 7 by unfold A g; compute_degree!)
      (natDegree_mul_le_of_le (show (2*L).natDegree ≤ 1 by unfold L; compute_degree!)
        (natDegree_sub_le_of_le
          (natDegree_mul_le_of_le (show A.natDegree ≤ 4 by unfold A; compute_degree!) hd)
          (natDegree_mul_le_of_le da hr))))
      (natDegree_mul_le_of_le (show (2*D*A).natDegree ≤ 5 by unfold D A; compute_degree!) hr)
end Conic
end

/-! ## 4. An integer certificate forcing the weight to vanish -/

noncomputable section
namespace Conic
open Polynomial
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- An exact linear certificate on the first two transverse equations. -/
theorem obstruction {r s : P} {u v w m : ℂ}
    (e : A*derivative r+E*r=A*k v m-L*g u v w m)
    (b : A*derivative s+2*E*s=20*A*g u v w m -
      2*L*(A*derivative r-derivative A*r)-2*D*A*r) : m = 0 := by
  obtain ⟨hr,hs⟩ := bounds e b
  have zr := natDegree_le_iff_coeff_eq_zero.mp hr
  have zs := natDegree_le_iff_coeff_eq_zero.mp hs
  have ex : - 20 * (X^2 * C u)
      - 40 * (X^0 * C v)
      + 50 * (X^2 * C v)
      - 20 * (X^3 * C v)
      - 10 * (X^4 * C v)
      - 20 * (X^1 * C w)
      + 400 * (X^0 * C m)
      - 480 * (X^1 * C m)
      + 500 * (X^2 * C m)
      + 800 * (X^3 * C m)
      - 300 * (X^4 * C m)
      - 200 * (X^5 * C m)
      + 40 * (X^0 * derivative r)
      - 50 * (X^2 * derivative r)
      + 10 * (X^4 * derivative r)
      - 32 * (X^0 * r)
      + 20 * (X^2 * r) = 0 := by
    unfold A E L g k at e
    linear_combination e
  have e0 := congrArg (fun f : P => f.coeff 0) ex
  norm_num only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow_mul', coeff_derivative,
    coeff_C, coeff_zero, coeff_neg, neg_mul, mul_neg] at e0
  norm_num [] at e0
  have e1 := congrArg (fun f : P => f.coeff 1) ex
  norm_num only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow_mul', coeff_derivative,
    coeff_C, coeff_zero, coeff_neg, neg_mul, mul_neg] at e1
  norm_num [] at e1
  have e2 := congrArg (fun f : P => f.coeff 2) ex
  norm_num only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow_mul', coeff_derivative,
    coeff_C, coeff_zero, coeff_neg, neg_mul, mul_neg] at e2
  norm_num [zr 3 (by decide)] at e2
  have e3 := congrArg (fun f : P => f.coeff 3) ex
  norm_num only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow_mul', coeff_derivative,
    coeff_C, coeff_zero, coeff_neg, neg_mul, mul_neg] at e3
  norm_num [zr 3 (by decide), zr 4 (by decide)] at e3
  have e4 := congrArg (fun f : P => f.coeff 4) ex
  norm_num only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow_mul', coeff_derivative,
    coeff_C, coeff_zero, coeff_neg, neg_mul, mul_neg] at e4
  norm_num [zr 3 (by decide), zr 4 (by decide), zr 5 (by decide), zs 5 (by decide)] at e4
  have bx : - 800 * (X^1 * C u)
      + 1000 * (X^3 * C u)
      - 200 * (X^5 * C u)
      - 800 * (X^2 * C v)
      + 1000 * (X^4 * C v)
      - 200 * (X^6 * C v)
      - 800 * (X^0 * C w)
      + 1000 * (X^2 * C w)
      - 200 * (X^4 * C w)
      + 12800 * (X^0 * C m)
      + 40000 * (X^1 * C m)
      - 24000 * (X^2 * C m)
      - 66000 * (X^3 * C m)
      + 13200 * (X^4 * C m)
      + 30000 * (X^5 * C m)
      - 2000 * (X^6 * C m)
      - 4000 * (X^7 * C m)
      - 1600 * (X^1 * derivative r)
      + 2000 * (X^3 * derivative r)
      - 400 * (X^5 * derivative r)
      - 1600 * (X^0 * r)
      + 3200 * (X^1 * r)
      - 2000 * (X^2 * r)
      - 4000 * (X^3 * r)
      + 1200 * (X^4 * r)
      + 800 * (X^5 * r)
      + 40 * (X^0 * derivative s)
      - 50 * (X^2 * derivative s)
      + 10 * (X^4 * derivative s)
      - 64 * (X^0 * s)
      + 40 * (X^2 * s) = 0 := by
    rw [show derivative A = B-E by rw [db];ring] at b
    unfold A E L g D B at b
    linear_combination b
  have b0 := congrArg (fun f : P => f.coeff 0) bx
  norm_num only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow_mul', coeff_derivative,
    coeff_C, coeff_zero, coeff_neg, neg_mul, mul_neg] at b0
  norm_num [] at b0
  have b2 := congrArg (fun f : P => f.coeff 2) bx
  norm_num only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow_mul', coeff_derivative,
    coeff_C, coeff_zero, coeff_neg, neg_mul, mul_neg] at b2
  norm_num [zr 3 (by decide)] at b2
  have b3 := congrArg (fun f : P => f.coeff 3) bx
  norm_num only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow_mul', coeff_derivative,
    coeff_C, coeff_zero, coeff_neg, neg_mul, mul_neg] at b3
  norm_num [zr 3 (by decide), zr 4 (by decide)] at b3
  have b4 := congrArg (fun f : P => f.coeff 4) bx
  norm_num only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow_mul', coeff_derivative,
    coeff_C, coeff_zero, coeff_neg, neg_mul, mul_neg] at b4
  norm_num [zr 3 (by decide), zr 4 (by decide), zr 5 (by decide), zs 5 (by decide)] at b4
  have b5 := congrArg (fun f : P => f.coeff 5) bx
  norm_num only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow_mul', coeff_derivative,
    coeff_C, coeff_zero, coeff_neg, neg_mul, mul_neg] at b5
  norm_num [zr 3 (by decide), zr 4 (by decide), zr 5 (by decide), zr 6 (by decide), zs 5 (by decide), zs 6 (by decide)] at b5
  have b6 := congrArg (fun f : P => f.coeff 6) bx
  norm_num only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow_mul', coeff_derivative,
    coeff_C, coeff_zero, coeff_neg, neg_mul, mul_neg] at b6
  norm_num [zr 3 (by decide), zr 4 (by decide), zr 5 (by decide), zr 6 (by decide), zr 7 (by decide), zs 5 (by decide), zs 6 (by decide), zs 7 (by decide)] at b6
  apply mul_left_cancel₀ (show (4118587200 : ℂ) ≠ 0 by norm_num)
  linear_combination 4243050 * e0 - 890400 * e1 - 482160 * e2 - 2562792 * e3 - 14989896 * e4 - 78575 * b0 - 125720 * b2 - 22260 * b3 - 225260 * b4 - 63084 * b5 - 586796 * b6
end Conic
end

/-! ## 5. Derivation of the two polynomial identities -/

noncomputable section
namespace Conic
open Polynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

lemma divideEq {F q R Y : P} (j : ℂ) (hj : j = 1 ∨ j = 2)
    (hn : F ≠ 0) (h : A*derivative F = q*F)
    (e : A*derivative Y+(C j*E-q)*Y=R*F) :
    ∃ r : P, Y = F*r ∧ A*derivative r+C j*E*r=R := by
  obtain ⟨r,er⟩ := descent j hj F Y q R hn h e
  refine ⟨r,er,?_⟩
  rw [er,derivative_mul] at e
  apply mul_left_cancel₀ hn
  linear_combination e - r*h

lemma jets {F G H q t : P} (hn : F ≠ 0) (h : A*derivative F = q*F)
    (e : A*derivative G+(B-q)*G+L*derivative F-t*F=0)
    (b : A*derivative H+(2*B-q)*H+L*derivative G+(D-t)*G-10*derivative F=0) :
    ∃ r s : P, A*derivative r+E*r=A*t-L*q ∧
      A*derivative s+2*E*s=20*A*q-2*L*(A*derivative r-derivative A*r)-2*D*A*r := by
  rw [db] at e b
  have y : A*derivative (A*G)+(C (1:ℂ)*E-q)*(A*G)=(A*t-L*q)*F := by
    rw [derivative_mul,map_one]
    linear_combination A*e - L*h
  obtain ⟨r,er,pr⟩ := divideEq 1 (Or.inl rfl) hn h y
  rw [map_one,one_mul] at pr
  have dg : A^2*derivative G=(A*derivative r-derivative A*r+q*r)*F := by
    have d := congrArg (derivative (R:=ℂ)) er
    rw [derivative_mul,derivative_mul] at d
    linear_combination A*d + r*h - derivative A * er
  have z : A*derivative (A*A*H)+(C (2:ℂ)*E-q)*(A*A*H)=
      (10*A*q+(t-D)*A*r-L*(A*derivative r-derivative A*r+q*r))*F := by
    rw [derivative_mul,derivative_mul, map_ofNat]
    linear_combination A^2*b - L*dg - (D-t)*A*er + 10*A*h
  obtain ⟨s,_,ps⟩ := divideEq 2 (Or.inr rfl) hn h z
  rw [map_ofNat] at ps
  refine ⟨r,2*s-r*r,pr,?_⟩
  rw [map_sub,derivative_mul,derivative_mul,derivative_ofNat]
  linear_combination 2*ps - 2*r*pr
end Conic
end

/-! ## 6. The bivariate equation and induction on the transverse coefficient -/

noncomputable section
namespace Conic
open Polynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


@[simp] lemma dt_coeff (f : Biv) (i : ℕ) :
    (dt f).coeff i = derivative (f.coeff i) := by
  classical
  unfold dt Polynomial.sum
  rw [finset_sum_coeff]
  simp [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  intro h; rw [h,map_zero]



def W (f : Biv) : Biv := Wt * dt f + X * Nh * derivative f
def cf (u v w m : ℂ) : Biv := C (g u v w m) + X * C (k v m)
def Inv (f : Biv) (u v w m : ℂ) : Prop := W f = cf u v w m * f

lemma equations {f : Biv} {u v w m : ℂ} (h : Inv f u v w m) :
    A * derivative (f.coeff 0) = g u v w m * f.coeff 0 ∧
    A * derivative (f.coeff 1)+(B-g u v w m)*f.coeff 1+
      L*derivative (f.coeff 0)-k v m*f.coeff 0=0 ∧
    A * derivative (f.coeff 2)+(2*B-g u v w m)*f.coeff 2+
      L*derivative (f.coeff 1)+(D-k v m)*f.coeff 1-10*derivative (f.coeff 0)=0 := by
  unfold Inv W cf Wt Nh at h
  simp only [add_mul, sub_mul, mul_assoc] at h
  have a := congrArg (fun p : Biv => p.coeff 0) h
  have b := congrArg (fun p : Biv => p.coeff (0+1)) h
  have c := congrArg (fun p : Biv => p.coeff (0+1+1)) h
  simp only [coeff_add,coeff_sub,coeff_X_mul,coeff_X_mul_zero,coeff_C_mul,
    coeff_ofNat_mul,coeff_derivative,dt_coeff,Nat.cast_zero,Nat.cast_add,Nat.cast_one] at a b c
  refine ⟨?_,?_,?_⟩
  · simpa using a
  · linear_combination b
  · linear_combination c

lemma constantTerm {f : Biv} {u v w m : ℂ} (h : Inv f u v w m)
    (hn : f.coeff 0 ≠ 0) :
    m = 0 ∧ f.coeff 0 = C ((f.coeff 0).coeff 0) ∧ cf u v w m = 0 := by
  obtain ⟨a,b,c⟩ := equations h
  obtain ⟨r,s,e,d⟩ := jets hn a b c
  have hm := obstruction e d
  subst m
  have hd : (f.coeff 0).natDegree = 0 := by
    by_contra he
    have hh := high (f.coeff 0) he
    rw [a] at hh
    have hg : (g u v w 0).natDegree ≤ 2 := by
      simp only [g,map_zero,zero_mul,add_zero]
      compute_degree!
    have := hh.trans (natDegree_mul_le_of_le hg (le_refl (f.coeff 0).natDegree))
    omega
  have hc := eq_C_of_natDegree_eq_zero hd
  refine ⟨rfl,hc,?_⟩
  have hz : g u v w 0 = 0 := by
    apply mul_right_cancel₀ hn
    rw [← a,hc,derivative_C,mul_zero,zero_mul]
  have hv := congrArg (fun p : P => p.coeff 2) hz
  norm_num [g,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at hv
  unfold cf; rw [hz]; simp [k,hv]

lemma dt_X (p : Biv) : dt (X*p) = X*dt p := by
  ext i
  cases i <;> simp [coeff_X_mul]

lemma peel {f : Biv} {u v w m : ℂ} (h : Inv (X*f) u v w m) :
    Inv f u v w (m-2) := by
  have shift : cf u v w (m-2) = cf u v w m - Nh := by
    have s1 : g u v w (m-2) = g u v w m - B := by
      unfold g B
      rw [map_sub,map_ofNat]; ring
    have s2 : k v (m-2) = k v m - D := by
      unfold k D
      rw [map_sub,map_ofNat]; ring
    unfold cf Nh
    rw [s1,s2,map_sub,map_sub]; ring
  unfold Inv W at h ⊢
  rw [dt_X,derivative_mul,derivative_X] at h
  rw [shift]
  apply mul_left_cancel₀ (X_ne_zero (R:=P))
  linear_combination h

lemma next {f : Biv} {u v w m : ℂ} (h : Inv f u v w m) :
    Inv f.divX u v w (m-2) := by
  apply peel
  rw [show X*f.divX = f - C (f.coeff 0) by exact eq_sub_of_add_eq (X_mul_divX_add f)]
  by_cases hn : f.coeff 0 = 0
  · simpa [hn]
  obtain ⟨_,hc,hz⟩ := constantTerm h hn
  have hd : dt (f - C (f.coeff 0)) = dt f := by
    apply Polynomial.ext
    intro i
    rw [dt_coeff,dt_coeff,coeff_sub,map_sub,coeff_C]
    split
    · rw [show derivative (f.coeff 0) = 0 by rw [hc,derivative_C],sub_zero]
    · simp
  unfold Inv W at h ⊢
  rw [hd,map_sub,derivative_C,sub_zero,h,hz,zero_mul,zero_mul]

theorem term {f : Biv} {u v w m : ℂ} (h : Inv f u v w m)
    (n : ℕ) (hn : f.coeff n ≠ 0) :
    m = 2*n ∧ f.coeff n = C ((f.coeff n).coeff 0) := by
  induction n generalizing f m with
  | zero =>
    obtain ⟨h0,h1,_⟩ := constantTerm h hn
    exact ⟨by simpa using h0,h1⟩
  | succ n ih =>
    rw [← coeff_divX] at hn ⊢
    obtain ⟨he,hc⟩ := ih (next h) hn
    refine ⟨?_,hc⟩
    rw [Nat.cast_succ]
    linear_combination he

/-- All complex polynomial solutions of the chart equation, with arbitrary complex weight. -/
theorem classify {f : Biv} {u v w m : ℂ} (h : Inv f u v w m) (hf : f ≠ 0) :
    ∃ (n : ℕ) (c : ℂ), c ≠ 0 ∧ m = 2*n ∧ f = C (C c) * X^n := by
  have hn : f.coeff f.natDegree ≠ 0 := by rw [coeff_natDegree,leadingCoeff_ne_zero];exact hf
  obtain ⟨he,hc⟩ := term h _ hn
  refine ⟨f.natDegree,(f.coeff f.natDegree).coeff 0,?_,he,?_⟩
  · intro hz
    exact hn (hc.trans (by rw [hz,map_zero]))
  · apply Polynomial.ext
    intro i
    rw [coeff_C_mul,coeff_X_pow]
    by_cases hi : f.natDegree = i
    · subst i; simpa using hc
    · rw [if_neg (Ne.symm hi),mul_zero]
      by_contra hn'
      have hi' := (term h i hn').1
      exact hi (by exact_mod_cast mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num) (he.symm.trans hi'))
end Conic
end

/-! ## 7. Restriction to the chart is injective at fixed homogeneous degree -/

noncomputable section
namespace Conic
open MvPolynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
local notation "T" => (Polynomial.C Polynomial.X : Biv)
local notation "J" => (Polynomial.X : Biv)
local notation "cc" => (Polynomial.C.comp Polynomial.C : ℂ →+* Biv)


def chart : Form →+* Biv := eval₂Hom cc ![T,T^2+J,1]
@[simp] lemma chC (a : ℂ) : chart (C a) = cc a := eval₂Hom_C ..
@[simp] lemma ch0 : chart (X 0) = T := by rw [chart,eval₂Hom_X'];rfl
@[simp] lemma ch1 : chart (X 1) = T^2+J := by rw [chart,eval₂Hom_X'];rfl
@[simp] lemma ch2 : chart (X 2) = 1 := by rw [chart,eval₂Hom_X'];rfl

lemma scale {f : Form} {n : ℕ} (hf : f.IsHomogeneous n) (v : Fin 3 → ℂ) (z : ℂ) :
    eval (fun i => z*v i) f = z^n * eval v f := by
  rw [← f.support_sum_monomial_coeff,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have he : d.degree = n := by
    by_contra hn
    exact (mem_support_iff.mp hd) (hf.coeff_eq_zero hn)
  rw [eval_monomial,eval_monomial]
  simp only [Finsupp.prod,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  change _ * (z^d.degree * _) = _
  rw [he]; ring

lemma inject {f : Form} {n : ℕ} (hf : f.IsHomogeneous n) (hz : chart f = 0) : f = 0 := by
  suffices X (2 : Fin 3) * f = 0 from (mul_eq_zero.mp this).resolve_left (X_ne_zero _)
  apply MvPolynomial.funext
  intro v
  rw [map_mul,eval_X,map_zero]
  by_cases h : v 2 = 0
  · rw [h,zero_mul]
  let w := fun i => v i / v 2
  let ev : Biv →+* ℂ := Polynomial.eval₂RingHom (Polynomial.evalRingHom (w 0)) (w 1 - w 0^2)
  have he : eval w = ev.comp chart := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ev,Polynomial.eval₂RingHom]
    · intro i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl|rfl|rfl
      · rw [eval_X,RingHom.comp_apply,ch0]; simp [ev,Polynomial.eval₂RingHom]
      · rw [eval_X,RingHom.comp_apply,ch1,map_add,map_pow]; simp [ev,Polynomial.eval₂RingHom]
      · rw [eval_X,RingHom.comp_apply,ch2,map_one]; exact div_self h
  have hv : (fun i => v 2 * w i) = v := by
    funext i; exact mul_div_cancel₀ _ h
  have hs := scale hf w (v 2)
  rw [hv,he,RingHom.comp_apply,hz,map_zero,mul_zero] at hs
  rw [hs,mul_zero]


lemma homH : H.IsHomogeneous 2 :=
  ((isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 2)).sub ((isHomogeneous_X ℂ 0).pow 2)
@[simp] lemma chH : chart H = J := by simp [H]
end Conic
end

/-! ## 8. The chain rule and the original quadratic vector field, multiplied by ten -/

noncomputable section
namespace Conic
open MvPolynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
local notation "T" => (Polynomial.C Polynomial.X : Biv)
local notation "J" => (Polynomial.X : Biv)
local notation "cc" => (Polynomial.C.comp Polynomial.C : ℂ →+* Biv)

open Polynomial in
lemma dadd (a b : Biv) : dt (a+b) = dt a + dt b := by
  apply Polynomial.ext
  intro i; simp

open Polynomial in
lemma dmul (a : Biv) (p : P) : dt (a * Polynomial.C p) =
    dt a * Polynomial.C p + a * Polynomial.C (derivative p) := by
  apply Polynomial.ext
  intro i
  simp [coeff_mul_C,derivative_mul]

lemma chain (f : Form) :
    dt (chart f) = chart (pderiv 0 f) + 2*T*chart (pderiv 1 f) ∧
    Polynomial.derivative (chart f) = chart (pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [RingHom.comp_apply]
    apply Polynomial.ext
    intro i
    rw [dt_coeff,Polynomial.coeff_C]
    split <;> simp
  | add p q hp hq =>
    simp [dadd,hp.1,hp.2,hq.1,hq.2];ring
  | mul_X p i hp =>
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl|rfl|rfl
    · simp [dmul,pderiv_mul,pderiv_X,Pi.single_apply,Polynomial.derivative_mul,hp.1,hp.2]
      constructor <;> ring
    · have d : dt (chart p * (T^2+J)) =
          dt (chart p) * (T^2+J) + 2*T*chart p := by
        rw [mul_add,pow_two,← mul_assoc,mul_comm (chart p) J,dadd,dt_X,dmul,dmul,
          Polynomial.derivative_X,map_one]
        ring
      simp [d,pderiv_mul,pderiv_X,Pi.single_apply,Polynomial.derivative_mul,
        Polynomial.derivative_pow,hp.1,hp.2]
      constructor <;> ring
    · simp [pderiv_mul,pderiv_X,Pi.single_apply,hp.1,hp.2]














lemma vh : V H = 0 := by
  unfold V H vx vy vz
  simp [pow_two,pderiv_mul,pderiv_X,Pi.single_apply]
  ring

lemma tId : Wt = vx T (T^2+J) 1 - T*vz T (T^2+J) 1 := by
  simp only [Wt,vx,vz,A,L,map_mul,map_add,map_neg,map_sub,map_ofNat,map_one,map_pow]
  ring
lemma hId : J*Nh = vy T (T^2+J) 1 - (T^2+J)*vz T (T^2+J) 1 - 2*T*Wt := by
  rw [tId]
  simp only [Nh,B,D,vx,vy,vz,map_mul,map_add,map_neg,map_sub,map_ofNat,map_one,map_pow]
  ring

lemma cfId (u v w : ℂ) (m : ℕ) :
    cf u v w m = chart (K u v w) - m * vz T (T^2+J) 1 := by
  simp only [K,cf,g,k,vz,map_mul,map_add,map_neg,map_sub,map_ofNat,map_one,map_pow,
    chC,ch0,ch1,ch2,map_natCast,RingHom.comp_apply]
  ring
end Conic
end

/-! ## 9. Classification of all homogeneous invariants over the complex numbers -/

noncomputable section
namespace Conic
open MvPolynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
local notation "T" => (Polynomial.C Polynomial.X : Biv)
local notation "J" => (Polynomial.X : Biv)
local notation "cc" => (Polynomial.C.comp Polynomial.C : ℂ →+* Biv)

theorem chartEquation {F : Form} {m : ℕ} {u v w : ℂ}
    (hom : F.IsHomogeneous m) (inv : V F = K u v w * F) :
    Inv (chart F) u v w m := by
  have he := congrArg chart hom.sum_X_mul_pderiv
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    nsmul_eq_mul,map_add,map_mul,map_natCast] at he
  change chart (X 0)*_+(chart (X 1)*_+chart (X 2)*_) = _ at he
  rw [ch0,ch1,ch2] at he
  have hv := congrArg chart inv
  simp only [V,vx,vy,vz,map_add,map_mul,map_neg,map_sub,map_ofNat,map_pow,
    ch0,ch1,ch2] at hv
  unfold Inv W
  rw [(chain F).1,(chain F).2,hId,tId,cfId]
  unfold vx vy vz
  generalize vz' : (-20*T^2-20*T*(T^2+J)+50*T*1+10*(T^2+J)*1+16*1^2) = s at *
  linear_combination (norm := ring!) hv - s*he

/-- Global classification in the polynomial ring over the complex numbers. -/
theorem globalClassification {F : Form} {m : ℕ} {u v w : ℂ}
    (hom : F.IsHomogeneous m) (nz : F ≠ 0) (inv : V F = K u v w * F) :
    ∃ (n : ℕ) (c : ℂ), c ≠ 0 ∧ m = 2*n ∧ F = C c * H^n := by
  obtain ⟨n,c,hc,hm,he⟩ := classify (chartEquation hom inv) (fun h => nz (inject hom h))
  have em : m = 2*n := by exact_mod_cast hm
  subst m
  refine ⟨n,c,hc,rfl,?_⟩
  apply sub_eq_zero.mp
  apply inject (hom.sub (show (C c * H^n).IsHomogeneous (2*n) by
    simpa using (isHomogeneous_C (Fin 3) c).mul (homH.pow n)))
  rw [map_sub,map_mul,map_pow,chH,chC,he];exact sub_self _

lemma nonunit : ¬ IsUnit H := by
  intro hu
  have h := hu.map (eval (fun _ => (0:ℂ)))
  simp [H] at h

theorem reduced {F : Form} {m : ℕ} {u v w : ℂ}
    (hom : F.IsHomogeneous m) (nz : F ≠ 0) (inv : V F = K u v w * F)
    (red : Squarefree F) (pos : 0 < m) :
    m = 2 ∧ ∃ c : ℂ, c ≠ 0 ∧ F = C c * H := by
  obtain ⟨n,c,hc,hm,he⟩ := globalClassification hom nz inv
  have hn : n < 2 := by
    by_contra! h
    apply nonunit
    apply red H
    rw [he,← pow_two]
    exact dvd_mul_of_dvd_right (pow_dvd_pow H h) _
  have : n = 1 := by omega
  subst n
  exact ⟨hm,c,hc,by simpa using he⟩
end Conic
end

/-! ## 10. Jacobian, singular locus and exclusion of points at infinity -/

noncomputable section
namespace Conic
open Polynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


@[simp] lemma atC (t h : ℂ) (p : P) : atPoint t h (C p) = eval t p := by
  simp [atPoint]
@[simp] lemma atX (t h : ℂ) : atPoint t h X = h := by simp [atPoint]






lemma radial (x y : ℂ) : singular x (y-x^2) ↔
    vx x y 1 = x*vz x y 1 ∧ vy x y 1 = y*vz x y 1 := by
  unfold singular
  rw [hId,tId]
  simp only [vx,vy,vz,map_sub,map_mul,map_add,map_neg,map_one,map_ofNat,map_pow,atC,atX,eval_X]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · linear_combination a
    · linear_combination b + 2*x*a
  · rintro ⟨a,b⟩
    constructor
    · linear_combination a
    · linear_combination b - 2*x*a

lemma dtC (p : P) : dt (C p) = C (derivative p) := by
  apply Polynomial.ext
  intro i
  rw [dt_coeff,coeff_C,coeff_C]
  split <;> simp
lemma dsub (a b : Biv) : dt (a-b) = dt a - dt b := by
  apply Polynomial.ext
  intro i; simp

lemma coords (t h : ℂ) : singular t h ↔
    10*(t^2-1)*(t^2-4)-20*t*h-10*h^2=0 ∧
    h*(40*t^3+20*t^2-100*t-32+(40*t-20)*h)=0 := by
  unfold singular Wt Nh A B D L
  simp only [map_add,map_sub,map_mul,map_ofNat,atX,atC]
  norm_num
  ring_nf

lemma matrix (t h : ℂ) :
    atPoint t h (dt Wt) = 40*t^3-100*t-20*h ∧
    atPoint t h (derivative Wt) = -20*t-20*h ∧
    atPoint t h (dt (X*Nh)) = h*(120*t^2+40*t-100+40*h) ∧
    atPoint t h (derivative (X*Nh)) =
      40*t^3+20*t^2-100*t-32+2*h*(40*t-20) := by
  have dt10 : dt 10 = 0 := by rw [← map_ofNat (C : P →+* Biv) 10,dtC,derivative_ofNat,map_zero]
  unfold Wt Nh
  simp only [dadd,dsub,dt_X,dtC,dt10,derivative_mul,map_add,map_sub,derivative_C,
    derivative_X,derivative_ofNat,map_mul,map_ofNat,map_zero,map_one,atC,atX]
  rw [show derivative A = B-E by rw [db];ring]
  norm_num [A,B,E,D,L,derivative_mul,derivative_pow]
  refine ⟨?_,?_,Or.inl ?_,?_⟩ <;> ring

theorem infinity (x y : ℂ) (h : vz x y 0 = 0) (e : x*vy x y 0-y*vx x y 0 = 0) :
    x = 0 ∧ y = 0 := by
  unfold vz at h
  unfold vx vy at e
  have he : x*(x+y) = 0 := by linear_combination -h / 20
  rcases mul_eq_zero.mp he with hx | hy
  · subst x
    have : y^3 = 0 := by linear_combination e / 10
    exact ⟨rfl,by simpa using this⟩
  · rw [show y = -x by linear_combination hy] at e
    have : x^3 = 0 := by linear_combination e / 72
    have hx : x = 0 := by simpa using this
    exact ⟨hx,by simpa [hx] using hy⟩


def other (x : ℂ) := x^2-x-2
lemma off {x h : ℂ} (hn : h ≠ 0) (hs : singular x h) :
    h = other x ∧ eval x cubic = 0 := by
  obtain ⟨a,b⟩ := (coords x h).mp hs
  have c := (mul_eq_zero.mp b).resolve_left hn
  have e : h = other x := by
    unfold other
    linear_combination ((2-4*x)*a+(-h+x^2-x-2)*c)/72
  refine ⟨e,?_⟩
  rw [e,other] at c
  norm_num [cubic]
  linear_combination c / 8

theorem nondegenerate {x h : ℂ} (hs : singular x h) : jac x h ≠ 0 := by
  obtain ⟨a,b,c,d⟩ := matrix x h
  unfold jac; rw [a,b,c,d]
  by_cases hn : h = 0
  · subst h
    have he : A.IsRoot x := by
      simpa [IsRoot.def,Wt] using hs.1
    rcases rootsA he with rfl|rfl|rfl|rfl <;> norm_num
  · obtain ⟨e,p⟩ := off hn hs
    rw [e,other]
    norm_num [cubic] at p
    have hn' : 1600*(x-1)*(3*x+2)*(x^2-2) ≠ 0 := by
      intro hd
      have : (1991808 : ℂ) = 0 := by
        linear_combination (-254*x^2+461*x+283)*hd -
          (-121920*x^3+200960*x^2+243840*x-180608)*p
      norm_num at this
    intro hd
    apply hn'
    apply mul_left_cancel₀ (show other x ≠ 0 by rwa [← e])
    unfold other
    linear_combination hd - (40*x^3-100*x-20*(x^2-x-2))*8*p
end Conic
end

/-! ## 11. Counting the seven singularities without numerical approximations -/

noncomputable section
namespace Conic
open Polynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open scoped Classical



lemma deg3 : cubic.natDegree = 3 := by unfold cubic; compute_degree!
lemma mem_extra {x : ℂ} : x ∈ extra ↔ eval x cubic = 0 := by
  have hn : cubic ≠ 0 := fun h => by have := deg3; simp [h] at this
  rw [extra,Multiset.mem_toFinset,mem_roots hn,IsRoot.def]

lemma count_extra : extra.card = 3 := by
  have sep : cubic.Separable := by
    rw [separable_def']
    refine ⟨C ((6916:ℂ)⁻¹)*(-750*X+256),C ((6916:ℂ)⁻¹)*(250*X^2-127*X-333),?_⟩
    have hh : C ((6916:ℂ)⁻¹) * (6916 : P) = 1 := by
      rw [← map_ofNat C 6916,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
    norm_num [cubic,derivative_mul,derivative_pow]
    simp only [map_ofNat,one_div]
    linear_combination hh
  rw [extra,Multiset.toFinset_card_of_nodup (nodup_roots sep)]
  have he := (IsAlgClosed.splits cubic).natDegree_eq_card_roots
  simpa [deg3] using he.symm

lemma separated : Disjoint nodes extra := by
  rw [Finset.disjoint_left]
  intro x hx ex
  simp [nodes] at hx
  rw [mem_extra] at ex
  rcases hx with rfl|rfl|rfl|rfl <;> norm_num [cubic] at ex

theorem singular_iff (x h : ℂ) :
    singular x h ↔ (x ∈ nodes ∧ h = 0) ∨ (x ∈ extra ∧ h = other x) := by
  constructor
  · intro hs
    by_cases hn : h = 0
    · subst h
      have he : A.IsRoot x := by simpa [IsRoot.def,Wt] using hs.1
      exact Or.inl ⟨by simpa [nodes] using rootsA he,rfl⟩
    · exact Or.inr ⟨mem_extra.mpr (off hn hs).2,(off hn hs).1⟩
  · rintro (⟨hx,rfl⟩|⟨hx,rfl⟩)
    · simp [nodes] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> norm_num [coords]
    · have hp := mem_extra.mp hx
      norm_num [cubic] at hp
      rw [coords,other]
      constructor
      · ring
      · linear_combination 8*(x^2-x-2)*hp

theorem seven : (nodes ∪ extra).card = 7 ∧
    ∀ x : ℂ, x ∈ nodes ∪ extra ↔ ∃! h : ℂ, singular x h := by
  have hn : nodes.card = 4 := by
    norm_num [nodes]
  refine ⟨by rw [Finset.card_union_of_disjoint separated,hn,count_extra],?_⟩
  intro x
  simp only [Finset.mem_union, singular_iff]
  have h : x ∈ nodes → x ∈ extra → False := fun hx => Finset.disjoint_left.mp separated hx
  constructor
  · rintro (hx|hx)
    · refine ⟨0,Or.inl ⟨hx,rfl⟩,?_⟩
      rintro y (⟨_,rfl⟩|⟨hy,_⟩)
      · rfl
      · exact (h hx hy).elim
    · refine ⟨other x,Or.inr ⟨hx,rfl⟩,?_⟩
      rintro y (⟨hy,_⟩|⟨_,rfl⟩)
      · exact (h hy hx).elim
      · rfl
  · rintro ⟨y,hy,_⟩
    exact hy.imp And.left And.left
end Conic
end

/-! ## 12. The two index sums and the corrected nonnegative integer pairs -/

noncomputable section
namespace Conic
open Polynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096





theorem nodeData {x : ℂ} (h : x ∈ nodes) :
    singular x 0 ∧ atPoint x 0 (dt (X*Nh)) = 0 ∧
    tangent x ≠ 0 ∧ normal x ≠ 0 ∧ ratio x = (5+x)/5 ∧
    ∃ p : ℕ, 0 < p ∧ ratio x = p/5 := by
  obtain ⟨a,_,b,d⟩ := matrix x 0
  refine ⟨(singular_iff x 0).mpr (Or.inl ⟨h,rfl⟩),by simp [b],?_⟩
  unfold ratio normal tangent
  rw [a,d]
  simp [nodes] at h
  rcases h with rfl|rfl|rfl|rfl
  · norm_num; exact ⟨3,by decide,by norm_num⟩
  · norm_num; exact ⟨4,by decide,by norm_num⟩
  · norm_num; exact ⟨6,by decide,by norm_num⟩
  · norm_num; exact ⟨7,by decide,by norm_num⟩













theorem multiples (l : ℕ) : admissible (10*l) := by
  refine ⟨(3*l,0),(4*l,0),(0,5*l),(0,5*l),?_⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  have rr {x : ℂ} (hx : x ∈ nodes) : ratio x = (5+x)/5 := (nodeData hx).2.2.2.2.1
  unfold I₁ I₂
  rw [rr (x:=-2) (by simp [nodes]),rr (x:=-1) (by simp [nodes]),
    rr (x:=1) (by simp [nodes]),rr (x:=2) (by simp [nodes])]
  norm_num
  constructor <;> ring




theorem mismatch (l : ℕ) (hl : 0 < l) : admissible (10*l) ∧ ¬ actual (10*l) := by
  refine ⟨multiples l,?_⟩
  rintro ⟨_,_,_,_,hf,hn,hi,hr⟩
  have := (reduced hf hn hi hr (by omega)).1
  omega

theorem unbounded (N : ℕ) : ∃ m : ℕ, N < m ∧ admissible m ∧ ¬ actual m :=
  ⟨10*(N+1),by omega,mismatch (N+1) (by omega)⟩
end Conic
end

/-! ## 13. Irreducibility of the conic and the combined theorem -/

noncomputable section
namespace Conic
open MvPolynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
local notation "T" => (Polynomial.C Polynomial.X : Biv)
local notation "J" => (Polynomial.X : Biv)
local notation "cc" => (Polynomial.C.comp Polynomial.C : ℂ →+* Biv)

abbrev R2 := MvPolynomial (Fin 2) ℂ
lemma nonsquare (a : R2) : a^2 ≠ X 0 * X 1 := by
  intro h
  let e : R2 →+* P := eval₂Hom Polynomial.C ![Polynomial.X,1]
  have he := congrArg e h
  rw [map_pow,map_mul,show e (X 0) = Polynomial.X by
      unfold e;rw [eval₂Hom_X'];rfl,show e (X 1) = 1 by
      unfold e;rw [eval₂Hom_X'];rfl,mul_one] at he
  have hd := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_X] at hd
  omega

lemma irredH : Irreducible H := by
  let e := finSuccEquiv ℂ 2
  let p : Polynomial R2 := Polynomial.X^2 - Polynomial.C (X 0 * X 1)
  have he : e (-H) = p := by
    unfold H p e
    rw [map_neg,map_sub,map_mul,map_pow,finSuccEquiv_X_zero,
      show (1 : Fin 3) = (0 : Fin 2).succ from rfl,finSuccEquiv_X_succ,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl,finSuccEquiv_X_succ,map_mul]
    ring
  have hp : Irreducible p := by
    have hm : p.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
    have hd : p.natDegree = 2 := by unfold p;compute_degree!
    rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    by_contra hn
    obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hn
    have hr := (Polynomial.mem_roots hm.ne_zero).mp ha
    apply nonsquare a
    simpa [Polynomial.IsRoot.def,p,sub_eq_zero] using hr
  rw [← he] at hp
  have hneg : Irreducible (-H) := (MulEquiv.irreducible_iff e).mp hp
  refine ⟨nonunit,?_⟩
  intro a b hab
  have ht := hneg.isUnit_or_isUnit (show -H = (-a)*b by rw [hab,neg_mul])
  simpa using ht

theorem actual_iff {m : ℕ} (hm : 0 < m) : actual m ↔ m = 2 := by
  constructor
  · rintro ⟨_,_,_,_,hf,hn,hi,hr⟩
    exact (reduced hf hn hi hr hm).1
  · rintro rfl
    exact ⟨H,0,0,0,homH,irredH.ne_zero,by simp [vh,K],irredH.squarefree⟩

/-- Fixed rational example, using the coordinates and index sums in this development. -/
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
  ⟨irredH,homH,vh,fun _ _ _ _ _ => globalClassification,infinity,radial,seven.1,seven.2,
    fun _ _ => nondegenerate,fun _ => nodeData,fun _ => actual_iff,mismatch,unbounded⟩
end Conic
end

#print axioms Conic.coutinho
#print axioms Conic.globalClassification
#print axioms Conic.unbounded
end
