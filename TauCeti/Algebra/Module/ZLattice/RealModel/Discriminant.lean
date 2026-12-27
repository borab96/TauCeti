/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.DiscriminantIsometry
public import TauCeti.Algebra.Module.ZLattice.RealModel

/-!
# Naturality of the real-model comparison on discriminant groups

A lattice isometry and its real extension act compatibly on discriminant classes.
One can therefore transport a class before or after passing to the real model.
-/

public section

namespace TauCeti.IntegralLattice.Isometry

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {L : IntegralLattice V} {M : IntegralLattice W}

/-- The discriminant equivalence induced by the real extension of `e` agrees with the
one induced by `e` through the real-model identifications. -/
@[simp↓]
theorem discriminantGroupEquiv_toRealModel (e : L.Isometry M) (hL : L.IsPosDef)
    (c : L.DiscriminantGroup) :
    (e.toRealModel hL).discriminantGroupEquiv (e.map_realModel_toRealModel hL)
        (L.realModelDiscriminantGroupEquiv hL c) =
      M.realModelDiscriminantGroupEquiv (e.isPosDef_iff.mp hL) (e.discriminantGroupEquiv c) := by
  induction c using Submodule.Quotient.induction_on with
  | _ x =>
    rw [realModelDiscriminantGroupEquiv_mk, LinearIsometryEquiv.discriminantGroupEquiv_mk,
      discriminantGroupEquiv_mk, realModelDiscriminantGroupEquiv_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))

end TauCeti.IntegralLattice.Isometry
