/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.OrthSum
public import TauCeti.Algebra.Module.ZLattice.RealModel
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum

/-!
# Real models of orthogonal sums

For positive definite integral lattices `L` and `M`, forming the real model of
`L.orthogonalSum M` gives the same Euclidean lattice as taking `ZLattice.orthSum` of the
two real models. The ambient spaces differ. The former extends scalars on a rational
product, while the latter uses the `L²` product of the two real spaces.

* `TauCeti.IntegralLattice.realModelOrthogonalSumIsometry` identifies the spaces by
  sending the embedded pair `(x, y)` to the pair of embedded vectors.
* `TauCeti.IntegralLattice.map_realModel_realModelOrthogonalSumIsometry` identifies
  the embedded lattices.

The comparison intertwines isometries of the summands, exchange of the two factors
and reassociation of three factors. Each identity holds on the whole real space
because the embedded rational vectors span it.
-/

public section

open scoped TensorProduct

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {L : IntegralLattice V} {M : IntegralLattice W} (hL : L.IsPosDef) (hM : M.IsPosDef)

/-- Scalar extension identifies the real space of an orthogonal sum with the Euclidean
product of the two real spaces. -/
noncomputable def realModelOrthogonalSumIsometry :
    (L.orthogonalSum M).RealModelSpace ((L.isPosDef_orthogonalSum_iff M).mpr ⟨hL, hM⟩) ≃ₗᵢ[ℝ]
      WithLp 2 (L.RealModelSpace hL × M.RealModelSpace hM) :=
  let e := bilinFormBaseChangeProdIsometry ℝ L.form M.form
  let f : (L.orthogonalSum M).RealModelSpace ((L.isPosDef_orthogonalSum_iff M).mpr ⟨hL, hM⟩) ≃ₗ[ℝ]
      WithLp 2 (L.RealModelSpace hL × M.RealModelSpace hM) :=
    e.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ _).symm
  f.isometryOfInner fun x y ↦ by
    have he := e.map_app y x
    rw [LinearMap.BilinForm.prod_apply] at he
    rw [WithLp.prod_inner_apply, RealModelSpace.inner_def, RealModelSpace.inner_def,
      RealModelSpace.inner_def, orthogonalSum_form]
    exact he

/-- A pure tensor splits into two pure tensors with the same scalar. -/
@[simp↓]
theorem realModelOrthogonalSumIsometry_tmul (r : ℝ) (p : V × W) :
    realModelOrthogonalSumIsometry hL hM (r ⊗ₜ[ℚ] p) =
      WithLp.toLp 2 (r ⊗ₜ[ℚ] p.1, r ⊗ₜ[ℚ] p.2) :=
  congrArg (WithLp.toLp 2) (bilinFormBaseChangeProdIsometry_tmul L.form M.form r p)

/-- The inverse comparison joins pure tensors with a common scalar. -/
@[simp↓]
theorem realModelOrthogonalSumIsometry_symm_tmul (r : ℝ) (x : V) (y : W) :
    (realModelOrthogonalSumIsometry hL hM).symm
        (WithLp.toLp 2 (r ⊗ₜ[ℚ] x, r ⊗ₜ[ℚ] y)) = r ⊗ₜ[ℚ] (x, y) := by
  exact (LinearIsometryEquiv.symm_apply_eq _).mpr
    (realModelOrthogonalSumIsometry_tmul hL hM r (x, y)).symm

/-- An embedded rational pair splits into its two embedded coordinates. -/
@[simp]
theorem realModelOrthogonalSumIsometry_realModelMap (p : V × W) :
    realModelOrthogonalSumIsometry hL hM
        ((L.orthogonalSum M).realModelMap ((L.isPosDef_orthogonalSum_iff M).mpr ⟨hL, hM⟩) p) =
      WithLp.toLp 2 (L.realModelMap hL p.1, M.realModelMap hM p.2) := by
  simp only [realModelMap_apply]
  exact realModelOrthogonalSumIsometry_tmul hL hM 1 p

/-- The inverse comparison joins two embedded rational vectors into one embedded pair. -/
@[simp]
theorem realModelOrthogonalSumIsometry_symm_realModelMap (x : V) (y : W) :
    (realModelOrthogonalSumIsometry hL hM).symm
      (WithLp.toLp 2 (L.realModelMap hL x, M.realModelMap hM y)) =
      (L.orthogonalSum M).realModelMap ((L.isPosDef_orthogonalSum_iff M).mpr ⟨hL, hM⟩) (x, y) := by
  simpa only [realModelMap_apply] using realModelOrthogonalSumIsometry_symm_tmul hL hM 1 x y

/-- The comparison maps the embedded lattice onto the orthogonal sum of the real models. -/
@[simp↓]
theorem map_realModel_realModelOrthogonalSumIsometry :
    ((L.orthogonalSum M).realModel ((L.isPosDef_orthogonalSum_iff M).mpr ⟨hL, hM⟩)).map
      ((realModelOrthogonalSumIsometry hL hM).toLinearEquiv.toLinearMap.restrictScalars ℤ) =
        ZLattice.orthSum (L.realModel hL) (M.realModel hM) := by
  ext z
  rw [Submodule.mem_map, ZLattice.mem_orthSum]
  simp only [mem_realModel_iff, orthogonalSum_carrier, Submodule.mem_prod,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv]
  constructor
  · rintro ⟨_, ⟨p, ⟨hx, hy⟩, rfl⟩, rfl⟩
    rw [realModelOrthogonalSumIsometry_realModelMap]
    exact ⟨⟨p.1, hx, rfl⟩, ⟨p.2, hy, rfl⟩⟩
  · rintro ⟨⟨x, hx, h₁⟩, ⟨y, hy, h₂⟩⟩
    refine ⟨_, ⟨(x, y), ⟨hx, hy⟩, rfl⟩, ?_⟩
    rw [realModelOrthogonalSumIsometry_realModelMap]
    exact congrArg (WithLp.toLp 2) (Prod.ext h₁ h₂)

-- The three compatibility laws reduce to the same test on pairs of rational vectors.
private theorem realModelOrthogonalSum_ext {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {h : (L.orthogonalSum M).IsPosDef}
    {f g : (L.orthogonalSum M).RealModelSpace h ≃ₗᵢ[ℝ] E}
    (he : ∀ p, f ((L.orthogonalSum M).realModelMap h p) =
      g ((L.orthogonalSum M).realModelMap h p)) : f = g :=
  LinearIsometryEquiv.toLinearEquiv_injective (LinearEquiv.toLinearMap_injective
    (((L.orthogonalSum M).isBaseChange_realModelMap h).algHom_ext _ _ he))

variable {V' W' : Type*} [AddCommGroup V'] [Module ℚ V'] [AddCommGroup W'] [Module ℚ W']
  {L' : IntegralLattice V'} {M' : IntegralLattice W'}

/-- Extending a sum of lattice isometries and splitting the result agrees with splitting
first and applying the two real extensions componentwise. -/
theorem realModelOrthogonalSumIsometry_naturality (e : L.Isometry L') (f : M.Isometry M') :
    ((e.orthogonalSum f).toRealModel ((L.isPosDef_orthogonalSum_iff M).mpr ⟨hL, hM⟩)).trans
        (realModelOrthogonalSumIsometry (e.isPosDef_iff.mp hL) (f.isPosDef_iff.mp hM)) =
      (realModelOrthogonalSumIsometry hL hM).trans
        (LinearIsometryEquiv.withLpProdCongr 2 (e.toRealModel hL) (f.toRealModel hM)) :=
  realModelOrthogonalSum_ext fun p ↦ by simp

/-- Swapping the summands corresponds to exchanging the two Euclidean factors. -/
theorem realModelOrthogonalSumIsometry_comm :
    ((Isometry.orthogonalSumComm L M).toRealModel
        ((L.isPosDef_orthogonalSum_iff M).mpr ⟨hL, hM⟩)).trans
      (realModelOrthogonalSumIsometry hM hL) =
      (realModelOrthogonalSumIsometry hL hM).trans
        (LinearIsometryEquiv.withLpProdComm 2 ℝ _ _) :=
  realModelOrthogonalSum_ext fun p ↦ by simp

variable {U : Type*} [AddCommGroup U] [Module ℚ U] {N : IntegralLattice U} (hN : N.IsPosDef)

/-- Splitting a sum of three lattices in either order gives the same isometry after
reassociating the Euclidean product. -/
theorem realModelOrthogonalSumIsometry_assoc :
    let hLM := (L.isPosDef_orthogonalSum_iff M).mpr ⟨hL, hM⟩
    let hMN := (M.isPosDef_orthogonalSum_iff N).mpr ⟨hM, hN⟩
    let h := ((L.orthogonalSum M).isPosDef_orthogonalSum_iff N).mpr ⟨hLM, hN⟩
    (((Isometry.orthogonalSumAssoc L M N).toRealModel h).trans
      (realModelOrthogonalSumIsometry hL hMN)).trans
        (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ _)
          (realModelOrthogonalSumIsometry hM hN)) =
    ((realModelOrthogonalSumIsometry hLM hN).trans
      (LinearIsometryEquiv.withLpProdCongr 2 (realModelOrthogonalSumIsometry hL hM)
        (LinearIsometryEquiv.refl ℝ _))).trans
      (LinearIsometryEquiv.withLpProdAssoc 2 ℝ _ _ _) := by
  intro hLM hMN h
  exact realModelOrthogonalSum_ext fun p ↦ by simp

end TauCeti.IntegralLattice
