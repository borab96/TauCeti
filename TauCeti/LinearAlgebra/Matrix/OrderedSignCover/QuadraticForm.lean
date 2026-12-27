/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basis
public import Mathlib.RingTheory.Binomial
public import TauCeti.LinearAlgebra.Matrix.OrderedSignCover
import TauCeti.RingTheory.Binomial

/-!
# Signs of integral quadratic forms in an ordered basis

For an integer quadratic form `Q` and an ordered basis `b`, take the parity sign of
`Q.toBilin b y x`. The reversal puts the polar entries below the diagonal, in the same
triangle as `Matrix.orderedSignForm`. The resulting `QuadraticForm.signFactorSet` has
diagonal `(-1) ^ Q x`. Exchanging the arguments contributes `(-1) ^ Q.polarBilin x y`.
The cochain `x ↦ (-1) ^ Q x` thus relates this cocycle to its transpose.

In finite rank `QuadraticForm.toBilin_swap_eq_orderedSignForm_add` identifies the difference
of the two exponents over `ℤ`. It is the diagonal pairing with entries `Q (b i)`, half the
diagonal of the polar matrix. The binomial cochain `QuadraticForm.signCochain` corrects
this difference (`QuadraticForm.signFactorSet_mul_signCochain_add`).
-/

public section

open TauCeti Multiplicative

namespace QuadraticForm

variable {ι M : Type*}

section Ordered

variable [AddCommGroup M] [Module ℤ M] [LinearOrder ι]
  (Q : QuadraticForm ℤ M) (b : Module.Basis ι ℤ M)

attribute [local instance] trivialMulDistribMulAction

/-- The normalized sign cocycle of an integral quadratic form. Its exponent is the transpose
of the upper triangular bilinear form supplied by the ordered basis. -/
noncomputable def signFactorSet : FactorSet (Multiplicative M) ℤˣ :=
  -- Keep the given module structure when passing through the two additive and multiplicative tags.
  letI : Module ℤ (Additive (Multiplicative M)) := ‹Module ℤ M›
  FactorSet.ofBimultiplicative
    ((MonoidHom.compHom (zpowersHom ℤˣ (-1))).comp
      (LinearMap.BilinMap.toBimultiplicative (A := Multiplicative M) (Q.toBilin b).flip))
    trivialMulDistribMulAction_smul

/-- Evaluate the cocycle on additive arguments. For the diagonal, `simp` uses
`signFactorSet_self` directly. -/
theorem signFactorSet_apply (x y : M) :
    Q.signFactorSet b (ofAdd x, ofAdd y) = (Q.toBilin b y x).negOnePow := by
  let _ : Module ℤ (Additive (Multiplicative M)) := ‹Module ℤ M›
  simp only [signFactorSet, FactorSet.ofBimultiplicative_apply, MonoidHom.comp_apply,
    MonoidHom.compHom_apply_apply, zpowersHom_apply, Int.negOnePow_def]
  rw [LinearMap.BilinMap.toBimultiplicative_apply (A := Multiplicative M) (Q.toBilin b).flip,
    toAdd_ofAdd]
  exact congrArg Int.negOnePow (LinearMap.flip_apply (Q.toBilin b) y x)

/-- The sign is multiplicative under addition in the first argument. -/
theorem signFactorSet_add_left (x y z : M) :
    Q.signFactorSet b (ofAdd (x + y), ofAdd z) =
      Q.signFactorSet b (ofAdd x, ofAdd z) * Q.signFactorSet b (ofAdd y, ofAdd z) := by
  simp only [signFactorSet_apply, map_add, Int.negOnePow_add]

/-- The sign is multiplicative under addition in the second argument. -/
theorem signFactorSet_add_right (x y z : M) :
    Q.signFactorSet b (ofAdd x, ofAdd (y + z)) =
      Q.signFactorSet b (ofAdd x, ofAdd y) * Q.signFactorSet b (ofAdd x, ofAdd z) := by
  simp only [signFactorSet_apply, map_add, LinearMap.add_apply, Int.negOnePow_add]

/-- The diagonal sign records the parity of the quadratic form. -/
@[simp]
theorem signFactorSet_self (x : M) :
    Q.signFactorSet b (ofAdd x, ofAdd x) = (Q x).negOnePow := by
  rw [signFactorSet_apply, ← LinearMap.BilinMap.toQuadraticMap_apply,
    QuadraticMap.toQuadraticMap_toBilin]

/-- Exchanging two arguments contributes the sign of their polar pairing. -/
theorem signFactorSet_div_swap (x y : M) :
    Q.signFactorSet b (ofAdd x, ofAdd y) / Q.signFactorSet b (ofAdd y, ofAdd x) =
      (Q.polarBilin x y).negOnePow := by
  rw [signFactorSet_apply, signFactorSet_apply, div_eq_mul_inv, Int.units_inv_eq_self,
    ← Int.negOnePow_add, add_comm]
  conv_rhs =>
    rw [← Q.toQuadraticMap_toBilin b, QuadraticMap.polarBilin_apply_apply,
      LinearMap.BilinMap.polar_toQuadraticMap]

/-- The sign of `Q` itself is the cochain relating the factor set to its transpose. -/
theorem signFactorSet_mul_negOnePow_add (x y : M) :
    Q.signFactorSet b (ofAdd x, ofAdd y) * (Q (x + y)).negOnePow =
      (Q x).negOnePow * (Q y).negOnePow * Q.signFactorSet b (ofAdd y, ofAdd x) := by
  rw [← div_eq_div_iff_mul_eq_mul, signFactorSet_div_swap, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar, Int.negOnePow_sub, Int.negOnePow_sub, div_eq_mul_inv, Int.units_inv_eq_self]
  ac_rfl

end Ordered

section Cochain

variable [AddCommMonoid M] [Module ℤ M]
  (Q : QuadraticForm ℤ M) (b : Module.Basis ι ℤ M)

/-- The sign of the sum of the binomial terms weighted by `Q (b i)`. Only the finite support
of `b.repr x` contributes, even for an infinite basis. The binomial coefficient is the
integer-valued polynomial `n (n - 1) / 2` on all of `ℤ`. -/
noncomputable def signCochain (x : M) : ℤˣ :=
  ((b.repr x).sum fun i n ↦ Q (b i) * Ring.choose n 2).negOnePow

/-- Compute the cochain in the given basis, independently of any order on its indices. -/
theorem signCochain_apply (x : M) :
    Q.signCochain b x = ((b.repr x).sum fun i n ↦ Q (b i) * Ring.choose n 2).negOnePow :=
  (rfl)

@[simp]
theorem signCochain_zero : Q.signCochain b 0 = 1 := by
  simp [signCochain]

/-- On a multiple of a basis vector only its own binomial term contributes. -/
@[simp]
theorem signCochain_smul_basis (i : ι) (n : ℤ) :
    Q.signCochain b (n • b i) = (Q (b i) * Ring.choose n 2).negOnePow := by
  rw [signCochain_apply, ← b.repr_symm_single, LinearEquiv.apply_symm_apply,
    Finsupp.sum_single_index]
  simp

end Cochain

variable [AddCommGroup M] [Module ℤ M] [Fintype ι] [LinearOrder ι]
  (Q : QuadraticForm ℤ M) (b : Module.Basis ι ℤ M)

/-- The exponent of the quadratic sign is the strictly lower triangular pairing of the polar
matrix plus the diagonal pairing with coefficients `Q (b i)`. -/
theorem toBilin_swap_eq_orderedSignForm_add (x y : M) :
    Q.toBilin b y x =
      Matrix.orderedSignForm (LinearMap.BilinForm.toMatrix b Q.polarBilin)
        (b.equivFun x) (b.equivFun y) + ∑ i, b.equivFun x i * Q (b i) * b.equivFun y i := by
  let G := LinearMap.BilinForm.toMatrix b Q.polarBilin
  have h : LinearMap.BilinForm.toMatrix b (Q.toBilin b).flip =
      LinearMap.BilinForm.toMatrix' G.orderedSignForm + Matrix.diagonal (fun i ↦ Q (b i)) := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, LinearMap.flip_apply, QuadraticMap.toBilin_apply,
      Matrix.add_apply, LinearMap.BilinForm.toMatrix'_apply, Matrix.orderedSignForm_single_single,
      G, Matrix.diagonal_apply, QuadraticMap.polarBilin_apply_apply]
    by_cases he : j = i
    · subst j
      simp
    · simp [he, Ne.symm he, QuadraticMap.polar_comm Q (b j) (b i)]
  rw [← LinearMap.flip_apply, LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b, h,
    Matrix.add_mulVec, dotProduct_add, ← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']
  simp only [Module.Basis.equivFun_apply, G, dotProduct, Matrix.mulVec_diagonal, mul_assoc]

/-- The quadratic sign and the ordered sign of the polar matrix differ by the coboundary
of the normalized cochain `signCochain`. -/
theorem signFactorSet_mul_signCochain_add (x y : M) :
    Q.signFactorSet b (ofAdd x, ofAdd y) * Q.signCochain b (x + y) =
      Q.signCochain b x * Q.signCochain b y *
        Matrix.signFactorSet (LinearMap.BilinForm.toMatrix b Q.polarBilin)
          (ofAdd (b.equivFun x), ofAdd (b.equivFun y)) := by
  have cochain (z : M) : Q.signCochain b z =
      (∑ i, Q (b i) * Ring.choose (b.equivFun z i) 2).negOnePow := by
    rw [signCochain_apply, Module.Basis.equivFun_apply, Finsupp.sum_fintype _ _ (by simp)]
  -- The binomial addition formula contributes the missing diagonal pairing once more.
  have cross (i : ι) :
      Q (b i) * (b.equivFun x i * b.equivFun y i) =
        b.equivFun x i * Q (b i) * b.equivFun y i := by
    rw [← mul_assoc, mul_comm (Q (b i))]
  simp only [signFactorSet_apply, toBilin_swap_eq_orderedSignForm_add,
    Matrix.signFactorSet_apply, Matrix.orderedSign_apply, toAdd_ofAdd, cochain,
    map_add, Pi.add_apply, TauCeti.Ring.add_choose_two (R := ℤ) (Commute.all _ _),
    mul_add, cross, Finset.sum_add_distrib, Int.negOnePow_add]
  rw [mul_mul_mul_comm, Int.units_mul_self, mul_one, mul_comm]

end QuadraticForm
