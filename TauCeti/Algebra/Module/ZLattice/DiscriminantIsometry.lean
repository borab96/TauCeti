/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Determinant

/-!
# Discriminant groups under real linear isometries

If a real linear isometry equivalence takes a subgroup `L` onto `M`, it takes
`L^∨ / (L ∩ L^∨)` onto `M^∨ / (M ∩ M^∨)`. The induced equivalence acts on
representatives by the ambient isometry, even without discreteness or integrality.
-/

public section

namespace LinearIsometryEquiv

open ZLattice

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : Submodule ℤ E} {M : Submodule ℤ F}
  (e : E ≃ₗᵢ[ℝ] F) (h : L.map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ) = M)

/-- The equivalence of discriminant groups induced by a linear isometry carrying `L` onto `M`.
It uses `ZLattice.discriminantGroupComapEquiv` with the pullback identified with `L`. -/
noncomputable def discriminantGroupEquiv : DiscriminantGroup L ≃ₗ[ℤ] DiscriminantGroup M :=
  have he : ZLattice.comap ℝ M e.toLinearEquiv.toLinearMap = L :=
    (Submodule.orderIsoMapComap (e.toLinearEquiv.restrictScalars ℤ)).symm_apply_eq.mpr h.symm
  he ▸ discriminantGroupComapEquiv M e

/-- The induced equivalence sends the class of a dual vector to the class of its image. -/
@[simp]
theorem discriminantGroupEquiv_mk (x : dual L) :
    e.discriminantGroupEquiv h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨e x, by
        have he := (Submodule.orderIsoMapComap
          (e.toLinearEquiv.restrictScalars ℤ)).symm_apply_eq.mpr h.symm
        exact ((dual_comap M e).symm.trans (congrArg dual he)).ge x.property⟩ := by
  obtain rfl : ZLattice.comap ℝ M e.toLinearEquiv.toLinearMap = L :=
    (Submodule.orderIsoMapComap (e.toLinearEquiv.restrictScalars ℤ)).symm_apply_eq.mpr h.symm
  rw [show e.discriminantGroupEquiv h = discriminantGroupComapEquiv M e from rfl,
    discriminantGroupComapEquiv_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (coe_dualComapEquiv_apply M e x))

end LinearIsometryEquiv
