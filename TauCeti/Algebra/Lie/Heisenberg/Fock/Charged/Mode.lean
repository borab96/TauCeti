/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Zero
import TauCeti.LinearAlgebra.TensorProduct.EventuallyZero

/-!
# Charged Heisenberg modes and their representation

For lattice charges, the tensor carrier models the direct sum of charged Fock modules
underlying a lattice vertex algebra. Its shifts and charged modes are inputs to the vertex
operators on that space.

The weight of a charge is a linear functional on the oscillator space. Zero modes act on
charge coefficients, while nonzero modes act on the oscillator factor. For a symmetric
bilinear form, the Heisenberg relations hold on the whole tensor carrier, including sums
of charge sectors. The associated level-one representation has identity central action.

Every charge vacuum is annihilated by positive modes and has the prescribed zero-mode
weight. Frenkel, *Vertex algebras and algebraic curves*, arXiv:math/0007054v4, §3.3,
printed page 875-13 gives the highest-weight condition for complex rank-one Fock modules.

For each algebraic state `p`, `exists_forall_chargedMode_eq_zero` gives a single cutoff `N`
such that `chargedMode B q m h p = 0` whenever `m > N`, for all bilinear forms `B`,
zero-mode weights `q` and oscillator vectors `h`. For the lattice analogue see Fedor K. Popov's
[Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA), revision
b38cd3d8adb991088a070cd1621d0fb2a6f0eee3, `VOA/Examples/LatticeGenBosonFields.lean`
(`liftFGen_isField` and `alphaLatGen_isField`).
-/

public section

noncomputable section

open scoped TensorProduct
open LieAlgebra LieAlgebra.LoopAlgebra LieModule.Cohomology
open LieAlgebra.ofTwoCocycle (centralElement)

namespace TauCeti.HeisenbergFockSpace

variable {R H L : Type*} [CommRing R] [AddCommGroup H] [Module R H] [AddCommMonoid L]

/-- Evaluation of a charge weight at an oscillator vector. -/
def chargeWeightAt (q : L →+ (H →ₗ[R] R)) (h : H) : L →+ R :=
  (LinearMap.evalAddMonoidHom h).comp q

/-- Evaluation of the charge weight at `h` gives `q mu h`. -/
@[simp]
theorem chargeWeightAt_apply (q : L →+ (H →ₗ[R] R)) (h : H) (mu : L) :
    chargeWeightAt q h mu = q mu h := (rfl)

/-- The zero-mode family is linear in the oscillator vector. -/
private def chargedZero (q : L →+ (H →ₗ[R] R)) :
    H →ₗ[R] Module.End R (ChargeCarrier R H L) where
  toFun h := chargeZeroMode (chargeWeightAt q h)
  map_add' h k := by
    have hw : chargeWeightAt q (h + k) = chargeWeightAt q h + chargeWeightAt q k := by
      ext mu
      simp
    simp only [hw, chargeZeroMode_add]
  map_smul' r h := by
    have hw : chargeWeightAt q (r • h) = r • chargeWeightAt q h := by
      ext mu
      simp
    simp only [hw, chargeZeroMode_smul, RingHom.id_apply]

/-- Integer modes with zero-mode weight `q mu h` on the sector of charge `mu`. -/
def chargedMode (B : LinearMap.BilinForm R H) (q : L →+ (H →ₗ[R] R)) (n : ℤ) :
    H →ₗ[R] Module.End R (ChargeCarrier R H L) :=
  if n = 0 then chargedZero q else
    (LinearMap.rTensorHom (L →₀ R)).comp (modeOperator B n)

/-- The integer mode at zero is the charge-dependent zero mode. -/
@[simp]
theorem chargedMode_zero (B : LinearMap.BilinForm R H) (q : L →+ (H →ₗ[R] R)) (h : H) :
    chargedMode B q 0 h = chargeZeroMode (chargeWeightAt q h) := by
  simp [chargedMode, chargedZero]

/-- Nonzero modes retain the canonical oscillator tensor action. -/
@[simp]
theorem chargedMode_of_ne_zero (B : LinearMap.BilinForm R H)
    (q : L →+ (H →ₗ[R] R)) {n : ℤ} (hn : n ≠ 0) (h : H) :
    chargedMode B q n h = (modeOperator B n h).rTensor (L →₀ R) := by
  simp [chargedMode, hn]

/-- The Heisenberg relations hold for all integer modes on the whole charged carrier. -/
theorem chargedMode_commutator (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (q : L →+ (H →ₗ[R] R)) (m n : ℤ) (h k : H) :
    chargedMode B q m h * chargedMode B q n k -
        chargedMode B q n k * chargedMode B q m h =
      (if m + n = 0 then (m : R) * B h k else 0) • 1 := by
  by_cases hm : m = 0
  · subst m
    by_cases hn : n = 0
    · subst n
      simpa [chargedMode_zero] using
        sub_eq_zero.mpr (commute_chargeZeroMode (H := H)
          (chargeWeightAt q h) (chargeWeightAt q k)).eq
    · rw [chargedMode_zero, chargedMode_of_ne_zero B q hn]
      simpa only [zero_add, hn, ite_false, zero_smul] using
        sub_eq_zero.mpr (commute_chargeZeroMode_rTensor
          (chargeWeightAt q h) (modeOperator B n k)).eq
  · by_cases hn : n = 0
    · subst n
      rw [chargedMode_zero, chargedMode_of_ne_zero B q hm]
      simpa only [add_zero, hm, ite_false, zero_smul] using
        sub_eq_zero.mpr (commute_chargeZeroMode_rTensor
          (chargeWeightAt q k) (modeOperator B m h)).symm.eq
    · rw [chargedMode_of_ne_zero B q hm, chargedMode_of_ne_zero B q hn]
      have hc := modeOperator_commutator B hB m n h k
      apply TensorProduct.ext'
      intro p c
      have hp := DFunLike.congr_fun hc p
      simpa only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.rTensor_tmul,
        LinearMap.smul_apply, one_apply_eq_self, TensorProduct.sub_tmul,
        TensorProduct.smul_tmul'] using congrArg (fun v ↦ v ⊗ₜ[R] c) hp

/-- Every oscillator state in a fixed sector has the specified zero-mode eigenvalue. -/
theorem chargedMode_zero_tmul_single (B : LinearMap.BilinForm R H)
    (q : L →+ (H →ₗ[R] R)) (mu : L) (h : H) (p : HeisenbergFockSpace R H) (r : R) :
    chargedMode B q 0 h (p ⊗ₜ[R] Finsupp.single mu r) =
      q mu h • (p ⊗ₜ[R] Finsupp.single mu r) := by
  rw [chargedMode_zero, chargeZeroMode_tmul_single, chargeWeightAt_apply]

/-- Positive modes annihilate every charge vacuum; the zero mode acts by its charge weight. -/
theorem chargedMode_vacuum (B : LinearMap.BilinForm R H) (q : L →+ (H →ₗ[R] R))
    (mu : L) {n : ℤ} (hn : 0 ≤ n) (h : H) :
    chargedMode B q n h (1 ⊗ₜ[R] Finsupp.single mu 1) =
      if n = 0 then q mu h • (1 ⊗ₜ[R] Finsupp.single mu 1) else 0 := by
  by_cases hzero : n = 0
  · subst n
    rw [chargedMode_zero_tmul_single]
    simp only [ite_true]
  · rw [chargedMode_of_ne_zero B q hzero, LinearMap.rTensor_tmul,
      modeOperator_one_of_nonneg B hn, TensorProduct.zero_tmul, ite_eq_right hzero]

open Filter in
/-- Each charged state is killed by all sufficiently high modes, with one cutoff for all
bilinear forms, zero-mode weights and oscillator vectors. No basis or grading is required. -/
theorem exists_forall_chargedMode_eq_zero (p : ChargeCarrier R H L) :
    ∃ N : ℕ, ∀ m : ℤ, N < m → ∀ (B : LinearMap.BilinForm R H)
      (q : L →+ (H →ₗ[R] R)) (h : H), chargedMode B q m h p = 0 := by
  let f (m : ℤ) (a : LinearMap.BilinForm R H × (L →+ (H →ₗ[R] R)) × H) :=
    chargedMode a.1 a.2.1 m a.2.2
  suffices ∀ᶠ m in atTop, ∀ a, f m a p = 0 by
    obtain ⟨N, hN⟩ := eventually_atTop.mp this
    exact ⟨N.toNat, fun m hm B q h ↦ hN m ((Int.self_le_toNat N).trans hm.le) (B, q, h)⟩
  refine TensorProduct.eventually_forall_apply_eq_zero_of_tmul f ?_ p
  intro v c
  obtain ⟨N, hN⟩ := exists_forall_modeOperator_eq_zero v
  refine (eventually_gt_atTop (N : ℤ)).mono fun m hm ⟨B, q, h⟩ ↦ ?_
  have hm' : 0 < m := lt_of_le_of_lt (Nat.cast_nonneg N) hm
  dsimp only [f]
  rw [chargedMode_of_ne_zero B q hm'.ne', LinearMap.rTensor_tmul, hN m hm B h,
    TensorProduct.zero_tmul]

end TauCeti.HeisenbergFockSpace

namespace TauCeti.HeisenbergAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R H L : Type*} [CommRing R] [HasUniqueDiv R] [LieRing H] [LieAlgebra R H]
  [IsLieAbelian H] [AddCommMonoid L] (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
  (q : L →+ (H →ₗ[R] R))

-- Instance of `representationOfModes` (Representation.lean).

/-- The level-one charged representation of the Heisenberg Lie algebra. -/
def chargedRepresentation : HeisenbergAlgebra B hB →ₗ⁅R⁆
    Module.End R (HeisenbergFockSpace.ChargeCarrier R H L) :=
  representationOfModes B hB (HeisenbergFockSpace.chargedMode B q)
    (HeisenbergFockSpace.chargedMode_commutator B hB q)

/-- The charged representation sends a mode to the corresponding charged operator. -/
@[simp]
theorem chargedRepresentation_mode (n : ℤ) (h : H) :
    chargedRepresentation B hB q (mode B hB n h) =
      HeisenbergFockSpace.chargedMode B q n h := representationOfModes_mode B hB _ _ n h

/-- The central element acts as the identity under the charged representation. -/
@[simp]
theorem chargedRepresentation_centralElement :
    chargedRepresentation B hB q (centralElement (heisenbergCocycle B hB)) = 1 :=
  representationOfModes_centralElement B hB _ _

end TauCeti.HeisenbergAlgebra
