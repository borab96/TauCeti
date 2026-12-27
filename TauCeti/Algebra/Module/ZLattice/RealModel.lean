/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Algebra.Module.ZLattice.RationalModel
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic

/-!
# The real model of a positive definite rational lattice

Let `M` be a positive definite integral lattice in a rational vector space `V`. Extending scalars
to `ℝ`, the form of `M` becomes a positive definite symmetric bilinear form on `ℝ ⊗[ℚ] V`, hence
an inner product. The space `ℝ ⊗[ℚ] V` with this inner product is the Euclidean space
`TauCeti.IntegralLattice.RealModelSpace`, and the image `1 ⊗ M` of the carrier is the
*real model* `TauCeti.IntegralLattice.realModel` of `M`: a full integral `ℤ`-lattice in it.

This is the converse of the rational model `ZLattice.ratModel` of an integral lattice in a real
inner product space, and the two constructions are mutually inverse up to isometry:

* the rational model of the real model of `M` is isometric to `M`
  (`TauCeti.IntegralLattice.ratModelRealModelIsometry`);
* the real model of the rational model of an integral full lattice `L ⊆ E` is carried onto `L`
  by a linear isometry equivalence of its real model space with `E`
  (`ZLattice.realModelRatModelIsometry`).

The rational embedding also identifies the dual carrier with the dual real lattice
(`realModelDualEquiv`) and the discriminant groups (`realModelDiscriminantGroupEquiv`). The
latter preserves the discriminant pairing and, for even lattices, the half-norm quadratic map,
read through `ZLattice.ratModelDiscriminantGroupEquiv`. Thus discriminant-form computations on
the rational lattice apply to the real model without introducing another discriminant form.

A rational lattice isometry extends uniquely to a real linear isometry carrying one embedded
lattice onto the other. The extension acts on rational vectors by `1 ⊗ x ↦ 1 ⊗ e x` and
preserves identities, composition and inverses. This identifies lattice isometries with the
ambient real linear isometries that carry the source lattice onto the target.

## Main definitions

* `TauCeti.IntegralLattice.RealModelSpace M hM`: the real inner product space `ℝ ⊗[ℚ] V`.
* `TauCeti.IntegralLattice.realModelMap M hM`: the rational embedding `V → ℝ ⊗[ℚ] V`.
* `TauCeti.IntegralLattice.realModel M hM`: the real model of `M`, a full lattice.
* `TauCeti.IntegralLattice.realModelCarrierEquiv M hM`: the carrier of `M` is identified with
  its real model.
* `TauCeti.IntegralLattice.ratModelRealModelIsometry M hM`: the isometry from `M` to the rational
  model of its real model.
* `ZLattice.realModelRatModelIsometry hL`: the linear isometry from the real model space of the
  rational model of `L` onto `E`.
* `TauCeti.IntegralLattice.Isometry.ofRealModel`: the isometry of rational lattices induced by an
  isometry of real models.
* `TauCeti.IntegralLattice.Isometry.toRealModel`: the real extension of a lattice isometry.
* `TauCeti.IntegralLattice.Isometry.realModelEquiv`: the equivalence between lattice isometries
  and real linear isometries carrying one real model onto the other.

## Main results

* `TauCeti.IntegralLattice.isBaseChange_realModelMap`: the rational embedding exhibits the real
  model space as a scalar extension to `ℝ`.
* `TauCeti.IntegralLattice.inner_realModelMap`: the inner product extends the rational form.
* `TauCeti.IntegralLattice.isIntegral_realModel`: the real model is an integral lattice.
* `TauCeti.IntegralLattice.linearIndependent_realModelMap_iff`: lattice vectors are independent
  over `ℤ` exactly when their images in the real model space are independent over `ℝ`.
* `TauCeti.IntegralLattice.isEven_realModel_iff` and
  `TauCeti.IntegralLattice.isUnimodular_realModel_iff`: the real model is even, resp. unimodular,
  exactly when `M` is.
* `TauCeti.IntegralLattice.RealModelSpace.finrank_eq`: the real model space has the rank of `M`.
* `TauCeti.IntegralLattice.det_realModel`,
  `TauCeti.IntegralLattice.natCard_discriminantGroup_realModel`, and
  `TauCeti.IntegralLattice.IsPosDef.determinant_eq_card_discriminantGroup`: the real model has the
  determinant of `M`, its discriminant group has the order of that of `M`, and
  `M.determinant = |M.DiscriminantGroup|`.
* `ZLattice.map_realModel_realModelRatModelIsometry`: the isometry carries the real model of the
  rational model onto `L`.
* `TauCeti.IntegralLattice.Isometry.discriminantGroupEquiv_toRealModel`: the real extension
  and the lattice isometry act compatibly on discriminant classes.
* `TauCeti.IntegralLattice.Isometry.realModelMap_ofRealModel_apply`: the induced isometry agrees
  with the real isometry on the rational vectors.
* `TauCeti.IntegralLattice.map_realModel_ne_realModel`: if two positive definite rational lattices
  are not isometric, no real linear isometry carries the real model of one onto that of the other.

## References

* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Module TensorProduct
open scoped RealInnerProductSpace

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The real vector space `ℝ ⊗[ℚ] V` of a positive definite integral lattice `M` in `V`. It
carries the inner product extending the form of `M` (`inner_realModelMap`). -/
@[expose]
def RealModelSpace (M : IntegralLattice V) (_hM : M.IsPosDef) : Type _ := ℝ ⊗[ℚ] V

namespace RealModelSpace

variable {M : IntegralLattice V} {hM : M.IsPosDef}

noncomputable instance : AddCommGroup (M.RealModelSpace hM) :=
  inferInstanceAs (AddCommGroup (ℝ ⊗[ℚ] V))

noncomputable instance : Module ℝ (M.RealModelSpace hM) :=
  inferInstanceAs (Module ℝ (ℝ ⊗[ℚ] V))

noncomputable instance : Module ℚ (M.RealModelSpace hM) :=
  inferInstanceAs (Module ℚ (ℝ ⊗[ℚ] V))

instance : IsScalarTower ℚ ℝ (M.RealModelSpace hM) :=
  inferInstanceAs (IsScalarTower ℚ ℝ (ℝ ⊗[ℚ] V))

/-- The scalar extension to `ℝ` of the form of a positive definite lattice is positive
definite. -/
private theorem posDef_baseChange (hM : M.IsPosDef) :
    (M.form.baseChange ℝ).toQuadraticMap.PosDef :=
  have := M.finiteDimensional
  (M.form.posDef_toQuadraticMap_baseChange_iff (K := ℝ)).mpr hM

/-- The inner product structure on `ℝ ⊗[ℚ] V` given by the scalar extension of the form of a
positive definite lattice. -/
@[instance_reducible]
noncomputable def core (M : IntegralLattice V) (hM : M.IsPosDef) :
    InnerProductSpace.Core ℝ (M.RealModelSpace hM) where
  inner x y := M.form.baseChange ℝ x y
  conj_inner_symm x y :=
    (LinearMap.BilinForm.isSymm_baseChange ℝ M.isSymm).eq y x
  re_inner_nonneg x := by
    rw [RCLike.re_to_real]
    exact (posDef_baseChange hM).nonneg x
  add_left x y z := LinearMap.map_add₂ _ x y z
  smul_left x y r := LinearMap.map_smul₂ _ r x y
  definite x hx := by
    by_contra hne
    exact (posDef_baseChange hM x hne).ne' hx

noncomputable instance : NormedAddCommGroup (M.RealModelSpace hM) :=
  (core M hM).toNormedAddCommGroup

noncomputable instance : InnerProductSpace ℝ (M.RealModelSpace hM) :=
  InnerProductSpace.ofCore (core M hM).toCore

/-- The inner product of the real model space is the scalar extension of the form. -/
theorem inner_def (x y : M.RealModelSpace hM) : ⟪x, y⟫ = M.form.baseChange ℝ x y := (rfl)

instance : FiniteDimensional ℝ (M.RealModelSpace hM) :=
  have := M.finiteDimensional
  inferInstanceAs (FiniteDimensional ℝ (ℝ ⊗[ℚ] V))

/-- The real model space has the rank of the lattice. -/
@[simp]
theorem finrank_eq : finrank ℝ (M.RealModelSpace hM) = finrank ℤ M :=
  Module.finrank_baseChange.trans M.finrank_carrier.symm

end RealModelSpace

variable (M : IntegralLattice V) (hM : M.IsPosDef)

/-- The rational embedding `x ↦ 1 ⊗ x` of `V` into the real model space. -/
noncomputable def realModelMap : V →ₗ[ℚ] M.RealModelSpace hM :=
  TensorProduct.mk ℚ ℝ V 1

/-- The rational embedding sends `x` to the pure tensor `1 ⊗ x`. -/
theorem realModelMap_apply (x : V) : M.realModelMap hM x = (1 : ℝ) ⊗ₜ[ℚ] x := (rfl)

/-- The rational embedding exhibits the real model space as the base change of `V` to `ℝ`. -/
theorem isBaseChange_realModelMap : IsBaseChange ℝ (M.realModelMap hM) := by
  rw [realModelMap]
  exact TensorProduct.isBaseChange ℚ V ℝ

variable {M hM} in
/-- Real linear isometric equivalences out of the real model space agree if they agree
on the embedded rational vectors. -/
theorem _root_.LinearIsometryEquiv.ext_realModelMap {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] {f g : M.RealModelSpace hM ≃ₗᵢ[ℝ] E}
    (h : ∀ x, f (M.realModelMap hM x) = g (M.realModelMap hM x)) : f = g := by
  apply LinearIsometryEquiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply (M.isBaseChange_realModelMap hM).algHom_ext
  simpa only [LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv] using h

/-- The inner product of the real model space extends the rational form of `M`. -/
@[simp]
theorem inner_realModelMap (x y : V) :
    ⟪M.realModelMap hM x, M.realModelMap hM y⟫ = (M.form x y : ℝ) := by
  rw [RealModelSpace.inner_def]
  simp [realModelMap_apply, Algebra.smul_def]

/-- The squared norm in the real model is the rational lattice norm, cast to `ℝ`. -/
@[simp]
theorem norm_sq_realModelMap (x : V) :
    ‖M.realModelMap hM x‖ ^ 2 = (M.norm x : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_realModelMap, norm_apply]

/-- The rational embedding into the real model space is injective. -/
theorem realModelMap_injective : Function.Injective (M.realModelMap hM) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff ℚ V x).mp hx

/-- The **real model** of a positive definite integral lattice `M`: the image `1 ⊗ M` of its
carrier in the Euclidean space `ℝ ⊗[ℚ] V`. -/
noncomputable def realModel : Submodule ℤ (M.RealModelSpace hM) :=
  M.carrier.map ((M.realModelMap hM).restrictScalars ℤ)

/-- The real model is the image of the carrier under the rational embedding,
viewed as a map of abelian groups. -/
theorem realModel_eq_map :
    M.realModel hM = M.carrier.map ((M.realModelMap hM).restrictScalars ℤ) := (rfl)

/-- The vectors of the real model are the images `1 ⊗ x` of the carrier vectors `x`. -/
theorem mem_realModel_iff {y : M.RealModelSpace hM} :
    y ∈ M.realModel hM ↔ ∃ x ∈ M.carrier, M.realModelMap hM x = y :=
  Submodule.mem_map

/-- A rational vector lies in the real model exactly when it lies in the carrier. -/
@[simp]
theorem realModelMap_mem_realModel_iff {x : V} :
    M.realModelMap hM x ∈ M.realModel hM ↔ x ∈ M.carrier := by
  rw [← SetLike.mem_coe, realModel, Submodule.map_coe]
  exact (M.realModelMap_injective hM).mem_set_image

/-- Vectors of the carrier are linearly independent over `ℤ` exactly when their images `1 ⊗ x`
in the real model space are linearly independent over `ℝ`. -/
theorem linearIndependent_realModelMap_iff {ι : Type*} {x : ι → M} :
    LinearIndependent ℝ (fun j ↦ M.realModelMap hM (x j)) ↔ LinearIndependent ℤ x := by
  refine ⟨fun hx ↦ .of_comp (((M.realModelMap hM).restrictScalars ℤ).comp M.carrier.subtype)
    (hx.restrict_scalars' ℤ), fun hx ↦ ?_⟩
  have hV : LinearIndependent ℚ fun j ↦ (x j : V) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp (hx.map' M.carrier.subtype M.carrier.ker_subtype)
  exact Module.Flat.linearIndependent_one_tmul hV

/-- The `ℝ`-basis of the real model space obtained from a `ℤ`-basis of the carrier. -/
private noncomputable def realModelBasis :
    Basis (Free.ChooseBasisIndex ℤ M) ℝ (M.RealModelSpace hM) :=
  M.rationalBasis.baseChange ℝ

private theorem realModelBasis_apply (i : Free.ChooseBasisIndex ℤ M) :
    realModelBasis M hM i = M.realModelMap hM (M.rationalBasis i) :=
  Basis.baseChange_apply ℝ M.rationalBasis i

/-- The real model is spanned over `ℤ` by an `ℝ`-basis of the real model space. -/
private theorem realModel_eq_span :
    M.realModel hM = Submodule.span ℤ (Set.range (realModelBasis M hM)) := by
  have hb : M.carrier =
      Submodule.span ℤ (Set.range (M.carrier.subtype ∘ Free.chooseBasis ℤ M)) := by
    rw [Set.range_comp, ← Submodule.map_span, (Free.chooseBasis ℤ M).span_eq, Submodule.map_top,
      Submodule.range_subtype]
  rw [realModel]
  conv_lhs => rw [hb]
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  ext i
  simp [realModelBasis_apply]

instance : DiscreteTopology (M.realModel hM) := by
  rw [realModel_eq_span]
  infer_instance

instance : IsZLattice ℝ (M.realModel hM) :=
  ⟨by rw [realModel_eq_span]; exact ZSpan.span_top _⟩

/-- The real model of a positive definite integral lattice is integral. -/
theorem isIntegral_realModel : ZLattice.IsIntegral (M.realModel hM) := by
  rw [ZLattice.isIntegral_iff]
  intro x' hx' y' hy'
  obtain ⟨x, hx, rfl⟩ := (M.mem_realModel_iff hM).mp hx'
  obtain ⟨y, hy, rfl⟩ := (M.mem_realModel_iff hM).mp hy'
  refine ⟨M.integralForm ⟨x, hx⟩ ⟨y, hy⟩, ?_⟩
  rw [inner_realModelMap, ← M.integralForm_cast ⟨x, hx⟩ ⟨y, hy⟩, Rat.cast_intCast]

/-- The identification of the carrier of `M` with its real model, `x ↦ 1 ⊗ x`. -/
noncomputable def realModelCarrierEquiv : M ≃ₗ[ℤ] M.realModel hM :=
  M.carrier.equivMapOfInjective ((M.realModelMap hM).restrictScalars ℤ)
    (M.realModelMap_injective hM)

/-- The carrier identification sends `x` to `1 ⊗ x`. -/
@[simp]
theorem coe_realModelCarrierEquiv (x : M) :
    (M.realModelCarrierEquiv hM x : M.RealModelSpace hM) = M.realModelMap hM x := (rfl)

/-- The integer-valued inner product of the real model is the integral form of `M`. -/
@[simp]
theorem integralForm_realModelCarrierEquiv (x y : M) :
    (M.isIntegral_realModel hM).integralForm (M.realModelCarrierEquiv hM x)
      (M.realModelCarrierEquiv hM y) = M.integralForm x y := by
  apply Int.cast_injective (α := ℝ)
  rw [← Rat.cast_intCast (M.integralForm x y), M.integralForm_cast]
  simp [ZLattice.IsIntegral.integralForm_cast]

/-- A positive definite integral lattice `M` is isometric to the rational model of its real
model: the isometry sends a lattice vector `x` to `1 ⊗ (1 ⊗ x)`. -/
noncomputable def ratModelRealModelIsometry :
    Isometry M (ZLattice.ratModel (M.isIntegral_realModel hM)) :=
  .ofCarrierEquiv
    ((M.realModelCarrierEquiv hM).trans (ZLattice.ratModelCarrierEquiv _))
    fun x y ↦ by simp

/-- The isometry from `M` to the rational model of its real model sends a lattice vector to the
unit pure tensor of its image in the real model. -/
theorem ratModelRealModelIsometry_apply_coe (x : M) :
    M.ratModelRealModelIsometry hM x = 1 ⊗ₜ[ℤ] M.realModelCarrierEquiv hM x := by
  simp [ratModelRealModelIsometry]

/-- The real model of `M` is even exactly when `M` is even. -/
theorem isEven_realModel_iff : ZLattice.IsEven (M.realModel hM) ↔ M.IsEven :=
  (ZLattice.isEven_ratModel_iff _).symm.trans (M.ratModelRealModelIsometry hM).isEven_iff.symm

/-- The real model of `M` is unimodular exactly when `M` is unimodular. -/
theorem isUnimodular_realModel_iff : ZLattice.IsUnimodular (M.realModel hM) ↔ M.IsUnimodular := by
  rw [← ZLattice.isUnimodular_ratModel_iff (M.isIntegral_realModel hM),
    isUnimodular_iff_natCard_discriminantGroup_eq_one,
    isUnimodular_iff_natCard_discriminantGroup_eq_one,
    Nat.card_congr (M.ratModelRealModelIsometry hM).discriminantGroupEquiv.toEquiv]

/-! ### Duals and discriminant forms -/

/-- The rational-model embedding after the round-trip isometry is the original rational
embedding into the real model space. -/
@[simp]
theorem ratModelMap_ratModelRealModelIsometry (x : V) :
    ZLattice.ratModelMap (M.realModel hM) (M.ratModelRealModelIsometry hM x) =
      M.realModelMap hM x := by
  let f := (ZLattice.ratModelMap (M.realModel hM)).toAddMonoidHom.toRatLinearMap
  have he : f.comp (M.ratModelRealModelIsometry hM).toLinearEquiv.toLinearMap =
      M.realModelMap hM := by
    refine M.rationalBasis.ext fun i ↦ ?_
    rw [rationalBasis_apply]
    simp [f, AddMonoidHom.coe_toRatLinearMap, ratModelRealModelIsometry_apply_coe]
  exact LinearMap.congr_fun he x

/-- The dual carrier of a positive definite rational lattice identifies with the dual of its
real model, by the rational embedding. -/
noncomputable def realModelDualEquiv :
    M.dualCarrier ≃ₗ[ℤ] ZLattice.dual (M.realModel hM) :=
  (M.ratModelRealModelIsometry hM).dualCarrierEquiv.trans
    (ZLattice.ratModelDualEquiv (M.isIntegral_realModel hM)).symm

/-- The dual identification followed by rationalization is the round-trip isometry on duals. -/
@[simp]
theorem ratModelDualEquiv_realModelDualEquiv (x : M.dualCarrier) :
    ZLattice.ratModelDualEquiv (M.isIntegral_realModel hM) (M.realModelDualEquiv hM x) =
      (M.ratModelRealModelIsometry hM).dualCarrierEquiv x := by
  simp [realModelDualEquiv]

/-- On dual vectors, the dual identification is the rational embedding. -/
@[simp]
theorem coe_realModelDualEquiv (x : M.dualCarrier) :
    (M.realModelDualEquiv hM x : M.RealModelSpace hM) = M.realModelMap hM x := by
  simp [realModelDualEquiv]

/-- The inverse dual identification recovers a real dual vector through the rational embedding. -/
@[simp]
theorem realModelMap_realModelDualEquiv_symm (y : ZLattice.dual (M.realModel hM)) :
    M.realModelMap hM ((M.realModelDualEquiv hM).symm y) = y := by
  rw [← coe_realModelDualEquiv, LinearEquiv.apply_symm_apply]

/-- A rational vector belongs to the dual of the real model exactly when it belongs to the
rational dual carrier. -/
theorem realModelMap_mem_dual_realModel_iff (x : V) :
    M.realModelMap hM x ∈ ZLattice.dual (M.realModel hM) ↔ x ∈ M.dualCarrier := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (M.realModelDualEquiv hM).surjective ⟨_, hx⟩
    have hxy := congrArg Subtype.val hy
    rw [coe_realModelDualEquiv] at hxy
    exact (M.realModelMap_injective hM hxy) ▸ y.property
  · intro hx
    exact (coe_realModelDualEquiv M hM ⟨x, hx⟩) ▸ (M.realModelDualEquiv hM ⟨x, hx⟩).property

/-- The discriminant group of a positive definite rational lattice identifies with the
(discrete Euclidean) discriminant group of its real model. -/
noncomputable def realModelDiscriminantGroupEquiv :
    M.DiscriminantGroup ≃ₗ[ℤ] ZLattice.DiscriminantGroup (M.realModel hM) :=
  (M.ratModelRealModelIsometry hM).discriminantGroupEquiv.trans
    (ZLattice.ratModelDiscriminantGroupEquiv (M.isIntegral_realModel hM)).symm

/-- The discriminant identification followed by rationalization is the round-trip isometry. -/
@[simp]
theorem ratModelDiscriminantGroupEquiv_realModelDiscriminantGroupEquiv
    (x : M.DiscriminantGroup) :
    ZLattice.ratModelDiscriminantGroupEquiv (M.isIntegral_realModel hM)
      (M.realModelDiscriminantGroupEquiv hM x) =
        (M.ratModelRealModelIsometry hM).discriminantGroupEquiv x := by
  simp [realModelDiscriminantGroupEquiv]

/-- The discriminant-group identification sends the class of a rational dual vector to the
class of its real image. -/
@[simp]
theorem realModelDiscriminantGroupEquiv_mk (x : M.dualCarrier) :
    M.realModelDiscriminantGroupEquiv hM (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (M.realModelDualEquiv hM x) := by
  apply (ZLattice.ratModelDiscriminantGroupEquiv (M.isIntegral_realModel hM)).injective
  simp [realModelDiscriminantGroupEquiv, realModelDualEquiv]

/-- The inverse discriminant identification sends a real dual class to the class of its
rational preimage. -/
@[simp]
theorem realModelDiscriminantGroupEquiv_symm_mk (y : ZLattice.dual (M.realModel hM)) :
    (M.realModelDiscriminantGroupEquiv hM).symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ((M.realModelDualEquiv hM).symm y) := by
  apply (M.realModelDiscriminantGroupEquiv hM).injective
  simp

/-- The discriminant pairing transported through the real model agrees with the original
rational discriminant pairing. The real-model pairing is read through its rational model,
so no second discriminant form is introduced. -/
@[simp↓]
theorem discriminantPairing_realModelDiscriminantGroupEquiv (x y : M.DiscriminantGroup) :
    (ZLattice.ratModel (M.isIntegral_realModel hM)).discriminantPairing
      (ZLattice.ratModelDiscriminantGroupEquiv (M.isIntegral_realModel hM)
        (M.realModelDiscriminantGroupEquiv hM x))
      (ZLattice.ratModelDiscriminantGroupEquiv (M.isIntegral_realModel hM)
        (M.realModelDiscriminantGroupEquiv hM y)) = M.discriminantPairing x y := by
  have : M.IsNondegenerate := ⟨(M.isPosDef_iff_isPosSemidef_and_nondegenerate.mp hM).2⟩
  simpa [Isometry.discriminantBilinearIsometry_apply] using
    (M.ratModelRealModelIsometry hM).discriminantBilinearIsometry.map_pairing x y

/-- For an even lattice, the half-norm discriminant quadratic map transported through the
real model agrees with the original quadratic map. -/
@[simp↓]
theorem discriminantQuadraticMap_realModelDiscriminantGroupEquiv (hE : M.IsEven)
    (x : M.DiscriminantGroup) :
    (ZLattice.ratModel (M.isIntegral_realModel hM)).discriminantQuadraticMap
      ((ZLattice.isEven_ratModel_iff _).mpr ((M.isEven_realModel_iff hM).mpr hE))
      (ZLattice.ratModelDiscriminantGroupEquiv (M.isIntegral_realModel hM)
        (M.realModelDiscriminantGroupEquiv hM x)) = M.discriminantQuadraticMap hE x := by
  have : M.IsNondegenerate := ⟨(M.isPosDef_iff_isPosSemidef_and_nondegenerate.mp hM).2⟩
  simpa [Isometry.discriminantQuadraticIsometry_apply] using
    ((M.ratModelRealModelIsometry hM).discriminantQuadraticIsometry hE).map_app x

/-- The discriminant group of the real model of `M` has the order of the discriminant group of
`M`. -/
@[simp]
theorem natCard_discriminantGroup_realModel :
    Nat.card (ZLattice.DiscriminantGroup (M.realModel hM)) = Nat.card M.DiscriminantGroup :=
  Nat.card_congr <|
    (ZLattice.ratModelDiscriminantGroupEquiv (M.isIntegral_realModel hM)).toEquiv.trans
      (M.ratModelRealModelIsometry hM).discriminantGroupEquiv.symm.toEquiv

/-- The determinant of the real model of `M`, its squared covolume, is the determinant of `M`. -/
@[simp]
theorem det_realModel [MeasurableSpace (M.RealModelSpace hM)] [BorelSpace (M.RealModelSpace hM)] :
    ZLattice.det (M.realModel hM) = M.determinant := by
  rw [← ZLattice.determinant_ratModel (M.isIntegral_realModel hM),
    (M.ratModelRealModelIsometry hM).determinant_eq]

/-! ### Isometries of real models -/

namespace Isometry

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {M} {hM} {M' : IntegralLattice W}
  {hM' : M'.IsPosDef}

/-- The carrier equivalence induced by a real linear isometry carrying one real model onto
another. -/
private noncomputable def realModelCarrierEquivOfIsometry
    (f : M.RealModelSpace hM ≃ₗᵢ[ℝ] M'.RealModelSpace hM')
    (hf : (M.realModel hM).map (f.toLinearEquiv.restrictScalars ℤ).toLinearMap =
      M'.realModel hM') :
    M ≃ₗ[ℤ] M' :=
  (M.realModelCarrierEquiv hM).trans <|
    ((f.toLinearEquiv.restrictScalars ℤ).ofSubmodules _ _ hf).trans
      (M'.realModelCarrierEquiv hM').symm

private theorem realModelMap_realModelCarrierEquivOfIsometry
    (f : M.RealModelSpace hM ≃ₗᵢ[ℝ] M'.RealModelSpace hM')
    (hf : (M.realModel hM).map (f.toLinearEquiv.restrictScalars ℤ).toLinearMap =
      M'.realModel hM')
    (x : M) :
    M'.realModelMap hM' (realModelCarrierEquivOfIsometry f hf x) = f (M.realModelMap hM x) := by
  simp [← coe_realModelCarrierEquiv, realModelCarrierEquivOfIsometry]

/-- A real linear isometry carrying the real model of `M` onto the real model of `M'` induces an
isometry of the integral lattices `M` and `M'`. -/
noncomputable def ofRealModel (f : M.RealModelSpace hM ≃ₗᵢ[ℝ] M'.RealModelSpace hM')
    (hf : (M.realModel hM).map (f.toLinearEquiv.restrictScalars ℤ).toLinearMap =
      M'.realModel hM') :
    Isometry M M' :=
  .ofCarrierEquiv (realModelCarrierEquivOfIsometry f hf) fun x y ↦ by
    apply Int.cast_injective (α := ℚ)
    apply Rat.cast_injective (α := ℝ)
    simp [← inner_realModelMap (hM := hM'), realModelMap_realModelCarrierEquivOfIsometry]

/-- The isometry induced by a real isometry of real models agrees with it on rational vectors. -/
@[simp]
theorem realModelMap_ofRealModel_apply (f : M.RealModelSpace hM ≃ₗᵢ[ℝ] M'.RealModelSpace hM')
    (hf : (M.realModel hM).map (f.toLinearEquiv.restrictScalars ℤ).toLinearMap =
      M'.realModel hM')
    (x : V) : M'.realModelMap hM' (ofRealModel f hf x) = f (M.realModelMap hM x) := by
  have h : M'.realModelMap hM' ∘ₗ (ofRealModel f hf : V ≃ₗ[ℚ] W).toLinearMap =
      f.toLinearMap.restrictScalars ℚ ∘ₗ M.realModelMap hM := by
    refine M.rationalBasis.ext fun i ↦ ?_
    rw [rationalBasis_apply]
    simpa [ofRealModel] using realModelMap_realModelCarrierEquivOfIsometry f hf _
  exact LinearMap.congr_fun h x

variable (e : Isometry M M') (h : M.IsPosDef)

/-- The real linear isometry extending a lattice isometry `e`. It acts by `1 ⊗ x ↦ 1 ⊗ e x`
and carries the embedded source lattice onto the target. -/
noncomputable def toRealModel :
    M.RealModelSpace h ≃ₗᵢ[ℝ] M'.RealModelSpace (e.isPosDef_iff.mp h) :=
  -- `LinearMap.BilinForm.IsometryEquiv.baseChange` supplies both the map and the form identity.
  let g := e.toIsometryEquiv.baseChange ℝ
  let f : M.RealModelSpace h ≃ₗ[ℝ] M'.RealModelSpace (e.isPosDef_iff.mp h) := g.toLinearEquiv
  f.isometryOfInner fun x y ↦ by
    rw [RealModelSpace.inner_def, RealModelSpace.inner_def]
    exact g.map_app y x

/-- The underlying linear equivalence of the real extension is the scalar extension of the
underlying rational linear equivalence. -/
theorem toLinearEquiv_toRealModel :
    (e.toRealModel h).toLinearEquiv = (e : V ≃ₗ[ℚ] W).baseChange ℚ ℝ V W := by
  unfold toRealModel
  exact (LinearEquiv.isometryOfInner_toLinearEquiv _ _).trans
    e.toIsometryEquiv.toLinearEquiv_baseChange

-- Unfolding RealModelSpace leaves its inherited module instances in the goal. Here, in
-- toRealModel_symm_tmul and in toRealModel_refl, change selects the tensor-product instances
-- used by the base-change lemmas.
/-- On pure tensors the real extension acts on the rational factor. -/
@[simp↓]
theorem toRealModel_tmul (r : ℝ) (x : V) :
    e.toRealModel h (r ⊗ₜ[ℚ] x) = r ⊗ₜ[ℚ] e x := by
  rw [← LinearIsometryEquiv.coe_toLinearEquiv, toLinearEquiv_toRealModel]
  unfold RealModelSpace
  change ((e : V ≃ₗ[ℚ] W).baseChange ℚ ℝ V W) (r ⊗ₜ[ℚ] x) = r ⊗ₜ[ℚ] e x
  simpa only [coe_toLinearEquiv] using
    LinearEquiv.baseChange_tmul ℚ ℝ V W (e := (e : V ≃ₗ[ℚ] W)) r x

/-- On pure tensors the inverse real extension applies the rational inverse to the rational
factor. -/
@[simp↓]
theorem toRealModel_symm_tmul (r : ℝ) (y : W) :
    (e.toRealModel h).symm (r ⊗ₜ[ℚ] y) = r ⊗ₜ[ℚ] e.symm y := by
  rw [← LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.toLinearEquiv_symm,
    toLinearEquiv_toRealModel]
  unfold RealModelSpace
  change ((e : V ≃ₗ[ℚ] W).baseChange ℚ ℝ V W).symm (r ⊗ₜ[ℚ] y) = r ⊗ₜ[ℚ] e.symm y
  simpa only [← toLinearEquiv_symm, coe_toLinearEquiv] using
    LinearEquiv.baseChange_symm_tmul ℚ ℝ V W (e := (e : V ≃ₗ[ℚ] W)) r y

/-- The extension agrees with the given map on every rational vector. -/
@[simp]
theorem toRealModel_realModelMap (x : V) :
    e.toRealModel h (M.realModelMap h x) = M'.realModelMap (e.isPosDef_iff.mp h) (e x) := by
  simpa only [realModelMap_apply] using e.toRealModel_tmul h 1 x

/-- The inverse real isometry takes an embedded rational vector to its rational preimage. -/
@[simp]
theorem toRealModel_symm_realModelMap (y : W) :
    (e.toRealModel h).symm (M'.realModelMap (e.isPosDef_iff.mp h) y) =
      M.realModelMap h (e.symm y) := by
  simpa only [realModelMap_apply] using e.toRealModel_symm_tmul h 1 y

/-- The real extension maps the embedded source lattice onto the embedded target lattice. -/
@[simp↓]
theorem map_realModel_toRealModel :
    (M.realModel h).map ((e.toRealModel h).toLinearEquiv.toLinearMap.restrictScalars ℤ) =
      M'.realModel (e.isPosDef_iff.mp h) := by
  have hmap : ((e.toRealModel h).toLinearEquiv.toLinearMap.restrictScalars ℤ) ∘ₗ
      (M.realModelMap h).restrictScalars ℤ =
      (M'.realModelMap (e.isPosDef_iff.mp h)).restrictScalars ℤ ∘ₗ
        (e : V ≃ₗ[ℚ] W).toLinearMap.restrictScalars ℤ := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
      coe_toLinearEquiv, toRealModel_realModelMap]
  rw [realModel, realModel, ← Submodule.map_comp, hmap, Submodule.map_comp,
    ← LinearEquiv.restrictScalars_toLinearMap, e.map_carrier]

/-- The discriminant equivalence induced by the real extension of `e` agrees with the
one induced by `e` through the real-model identifications. -/
@[simp↓]
theorem discriminantGroupEquiv_toRealModel (c : M.DiscriminantGroup) :
    (e.toRealModel h).discriminantGroupEquiv (e.map_realModel_toRealModel h)
        (M.realModelDiscriminantGroupEquiv h c) =
      M'.realModelDiscriminantGroupEquiv (e.isPosDef_iff.mp h) (e.discriminantGroupEquiv c) := by
  induction c using Submodule.Quotient.induction_on with
  | _ x =>
    rw [realModelDiscriminantGroupEquiv_mk, LinearIsometryEquiv.discriminantGroupEquiv_mk,
      discriminantGroupEquiv_mk, realModelDiscriminantGroupEquiv_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))

/-- A real vector belongs to the embedded lattice exactly when its image belongs to the
embedded target lattice. -/
@[simp↓]
theorem toRealModel_mem_realModel_iff (x : M.RealModelSpace h) :
    e.toRealModel h x ∈ M'.realModel (e.isPosDef_iff.mp h) ↔ x ∈ M.realModel h := by
  rw [← e.map_realModel_toRealModel h, ← LinearEquiv.restrictScalars_toLinearMap,
    Submodule.mem_map_equiv,
    ← LinearIsometryEquiv.coe_toLinearEquiv, ← LinearEquiv.restrictScalars_apply ℤ _ x,
    LinearEquiv.symm_apply_apply]

/-- The inverse real extension preserves and reflects membership in the embedded lattices. -/
@[simp↓]
theorem toRealModel_symm_mem_realModel_iff (y : M'.RealModelSpace (e.isPosDef_iff.mp h)) :
    (e.toRealModel h).symm y ∈ M.realModel h ↔ y ∈ M'.realModel (e.isPosDef_iff.mp h) := by
  rw [← e.toRealModel_mem_realModel_iff h, LinearIsometryEquiv.apply_symm_apply]

/-- Restricting the extension recovers the original rational isometry. -/
@[simp↓]
theorem ofRealModel_toRealModel (hM : M.IsPosDef) :
    ofRealModel (e.toRealModel hM) (by simp) = e := by
  ext x
  apply M'.realModelMap_injective (e.isPosDef_iff.mp hM)
  rw [realModelMap_ofRealModel_apply, toRealModel_realModelMap]

/-- Extending the restriction recovers the original ambient real linear isometry. -/
@[simp]
theorem _root_.LinearIsometryEquiv.toRealModel_ofRealModel
    (f : M.RealModelSpace hM ≃ₗᵢ[ℝ] M'.RealModelSpace hM')
    (hf : (M.realModel hM).map (f.toLinearEquiv.restrictScalars ℤ).toLinearMap =
      M'.realModel hM') :
    (ofRealModel f hf).toRealModel hM = f := by
  apply LinearIsometryEquiv.ext_realModelMap
  intro x
  rw [toRealModel_realModelMap, realModelMap_ofRealModel_apply]

variable (hM hM')

/-- Isometries of positive definite integral lattices correspond to ambient real linear
isometries carrying the embedded source lattice onto the target lattice. -/
noncomputable def realModelEquiv :
    Isometry M M' ≃ {f : M.RealModelSpace hM ≃ₗᵢ[ℝ] M'.RealModelSpace hM' //
      (M.realModel hM).map (f.toLinearEquiv.restrictScalars ℤ).toLinearMap =
        M'.realModel hM'} where
  toFun g := ⟨g.toRealModel hM, by simp⟩
  invFun g := ofRealModel g.val g.property
  left_inv g := g.ofRealModel_toRealModel hM
  right_inv g := Subtype.ext (g.val.toRealModel_ofRealModel g.property)

/-- The forward correspondence extends the rational isometry. -/
@[simp]
theorem coe_realModelEquiv_apply :
    (realModelEquiv hM hM' e : M.RealModelSpace hM ≃ₗᵢ[ℝ] M'.RealModelSpace hM') =
      e.toRealModel hM := (rfl)

/-- The inverse correspondence restricts the real isometry. -/
@[simp]
theorem realModelEquiv_symm_apply
    (f : {f : M.RealModelSpace hM ≃ₗᵢ[ℝ] M'.RealModelSpace hM' //
      (M.realModel hM).map (f.toLinearEquiv.restrictScalars ℤ).toLinearMap = M'.realModel hM'}) :
    (realModelEquiv hM hM').symm f = ofRealModel f.val f.property := (rfl)

/-- The correspondence sends the restriction of a lattice-preserving real linear isometry
back to that isometry, bundled with its lattice-image equality. -/
@[simp]
theorem _root_.LinearIsometryEquiv.realModelEquiv_ofRealModel
    {hM : M.IsPosDef} {hM' : M'.IsPosDef}
    (f : M.RealModelSpace hM ≃ₗᵢ[ℝ] M'.RealModelSpace hM')
    (hf : (M.realModel hM).map (f.toLinearEquiv.restrictScalars ℤ).toLinearMap =
      M'.realModel hM') :
    realModelEquiv hM hM' (ofRealModel f hf) = ⟨f, hf⟩ := by
  simpa only [realModelEquiv_symm_apply] using
    (realModelEquiv hM hM').apply_symm_apply ⟨f, hf⟩

/-- The identity extends to the identity. -/
@[simp]
theorem toRealModel_refl :
    (refl M).toRealModel hM = LinearIsometryEquiv.refl ℝ (M.RealModelSpace hM) := by
  apply LinearIsometryEquiv.toLinearEquiv_injective
  rw [toLinearEquiv_toRealModel, LinearIsometryEquiv.toLinearEquiv_refl, toLinearEquiv_refl]
  unfold RealModelSpace
  change (LinearEquiv.refl ℚ V).baseChange ℚ ℝ V V = LinearEquiv.refl ℝ (ℝ ⊗[ℚ] V)
  simpa only [LinearEquiv.one_eq_refl] using LinearEquiv.baseChange_one ℚ ℝ V

variable {U : Type*} [AddCommGroup U] [Module ℚ U] {N : IntegralLattice U}

/-- Extension preserves composition. -/
@[simp]
theorem toRealModel_trans (hM : M.IsPosDef) (f : Isometry M' N) :
    (e.trans f).toRealModel hM =
      (e.toRealModel hM).trans (f.toRealModel (e.isPosDef_iff.mp hM)) := by
  apply LinearIsometryEquiv.toLinearEquiv_injective
  simp only [LinearIsometryEquiv.toLinearEquiv_trans, toLinearEquiv_toRealModel,
    toLinearEquiv_trans]
  exact LinearEquiv.baseChange_trans ℚ ℝ V W (e : V ≃ₗ[ℚ] W) (f : W ≃ₗ[ℚ] U)

/-- Extension preserves inverses. -/
@[simp]
theorem toRealModel_symm (hM' : M'.IsPosDef) :
    e.symm.toRealModel hM' = (e.toRealModel (e.isPosDef_iff.mpr hM')).symm := by
  apply LinearIsometryEquiv.toLinearEquiv_injective
  simp only [LinearIsometryEquiv.toLinearEquiv_symm, toLinearEquiv_toRealModel, toLinearEquiv_symm]
  exact LinearEquiv.baseChange_symm ℚ ℝ V W (e : V ≃ₗ[ℚ] W)

-- After simplification both ways of restricting scalars have the same underlying linear map.
/-- The composite of the real extensions carries the first embedded lattice onto the last. -/
@[simp]
theorem map_realModel_toRealModel_trans (f : Isometry M' N) :
    (M.realModel hM).map
      (((e.toRealModel hM).toLinearEquiv.trans
        (f.toRealModel hM').toLinearEquiv).toLinearMap.restrictScalars ℤ) =
      N.realModel (f.isPosDef_iff.mp hM') := by
  rw [← LinearIsometryEquiv.toLinearEquiv_trans, ← toRealModel_trans]
  exact (e.trans f).map_realModel_toRealModel hM

/-- The inverse real extension carries the embedded target lattice back to the source. -/
@[simp]
theorem map_realModel_toRealModel_symm :
    (M'.realModel hM').map
      ((e.toRealModel hM).toLinearEquiv.symm.toLinearMap.restrictScalars ℤ) =
      M.realModel hM := by
  rw [← LinearIsometryEquiv.toLinearEquiv_symm, ← toRealModel_symm e hM']
  exact e.symm.map_realModel_toRealModel hM'

end Isometry

section

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {M} {hM} {N : IntegralLattice W}
  {hN : N.IsPosDef}

/-- **Non-isometric lattices have non-isometric real models**: if the positive definite rational
lattices `M` and `N` are not isometric, no real linear isometry of the ambient spaces carries the
real model of `M` onto that of `N`. -/
theorem map_realModel_ne_realModel (hMN : IsEmpty (M.Isometry N))
    (f : M.RealModelSpace hM ≃ₗᵢ[ℝ] N.RealModelSpace hN) :
    (M.realModel hM).map (f.toLinearEquiv.restrictScalars ℤ).toLinearMap ≠ N.realModel hN :=
  fun hf ↦ hMN.false (Isometry.ofRealModel f hf)

end

/-- The determinant of a positive definite rational integral lattice is the order of its
discriminant group. -/
theorem IsPosDef.determinant_eq_card_discriminantGroup {L : IntegralLattice V} (hL : L.IsPosDef) :
    L.determinant = Nat.card L.DiscriminantGroup := by
  borelize (L.RealModelSpace hL)
  refine Int.cast_injective (α := ℝ) ?_
  rw [← L.det_realModel hL, (L.isIntegral_realModel hL).det_eq_card_discriminantGroup,
    L.natCard_discriminantGroup_realModel hL, Int.cast_natCast]

end TauCeti.IntegralLattice

namespace ZLattice

open TauCeti.IntegralLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Submodule ℤ E}

/-- The real-linear map `ℝ ⊗[ℚ] (ℚ ⊗[ℤ] L) → E`, `r ⊗ z ↦ r • ratModelMap L z`. -/
private noncomputable def realModelRatModelLinearMap (L : Submodule ℤ E) :
    ℝ ⊗[ℚ] (ℚ ⊗[ℤ] L) →ₗ[ℝ] E :=
  L.subtype.liftBaseChange ℝ ∘ₗ (AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ L).toLinearMap

private theorem realModelRatModelLinearMap_tmul (r : ℝ) (z : ℚ ⊗[ℤ] L) :
    realModelRatModelLinearMap L (r ⊗ₜ[ℚ] z) = r • ratModelMap L z := by
  induction z using TensorProduct.inductionOn with
  | tmul q x =>
    simp [realModelRatModelLinearMap, ratModelMap_tmul, smul_smul, Algebra.smul_def, mul_comm]
  | add z w hz hw => rw [tmul_add, map_add, hz, hw, map_add, smul_add]

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]

private theorem inner_realModelRatModelLinearMap (hL : IsIntegral L)
    (x y : ℝ ⊗[ℚ] (ℚ ⊗[ℤ] L)) :
    ⟪realModelRatModelLinearMap L x, realModelRatModelLinearMap L y⟫ =
      (ratModel hL).form.baseChange ℝ x y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => rw [map_add, map_add, LinearMap.add_apply, inner_add_left, hx, hx']
  | tmul r z =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, inner_add_right, hy, hy']
    | tmul s w =>
      simp [realModelRatModelLinearMap_tmul, real_inner_smul_left, real_inner_smul_right,
        ← ratModel_form_cast hL, Algebra.smul_def]
      ring

/-- The real model space of the rational model of an integral full lattice `L` is isometric to
`E`, by the real-linear extension `r ⊗ z ↦ r • ratModelMap L z` of `ratModelMap L`. It carries the
real model onto `L` (`map_realModel_realModelRatModelIsometry`). -/
noncomputable def realModelRatModelIsometry (hL : IsIntegral L) :
    (ratModel hL).RealModelSpace (isPosDef_ratModel hL) ≃ₗᵢ[ℝ] E :=
  LinearIsometry.toLinearIsometryEquiv
    (LinearMap.isometryOfInner (realModelRatModelLinearMap L) fun x y ↦
      (inner_realModelRatModelLinearMap hL x y).trans (RealModelSpace.inner_def x y).symm)
    (RealModelSpace.finrank_eq.trans (finrank_ratModel hL))

/-- The isometry `realModelRatModelIsometry hL` sends `r ⊗ z` to `r • ratModelMap L z`. -/
@[simp]
theorem realModelRatModelIsometry_tmul (hL : IsIntegral L) (r : ℝ) (z : ℚ ⊗[ℤ] L) :
    realModelRatModelIsometry hL (r ⊗ₜ[ℚ] z) = r • ratModelMap L z :=
  realModelRatModelLinearMap_tmul r z

/-- The isometry `realModelRatModelIsometry hL` extends `ratModelMap L`. -/
@[simp]
theorem realModelRatModelIsometry_realModelMap (hL : IsIntegral L) (z : ℚ ⊗[ℤ] L) :
    realModelRatModelIsometry hL ((ratModel hL).realModelMap (isPosDef_ratModel hL) z) =
      ratModelMap L z :=
  (realModelRatModelLinearMap_tmul 1 z).trans (one_smul ℝ _)

/-- The isometry `realModelRatModelIsometry hL` carries the real model of the rational model of
`L` onto `L`. -/
theorem map_realModel_realModelRatModelIsometry (hL : IsIntegral L) :
    ((ratModel hL).realModel (isPosDef_ratModel hL)).map
      ((realModelRatModelIsometry hL).toLinearEquiv.restrictScalars ℤ).toLinearMap = L := by
  ext y
  simp only [Submodule.mem_map, mem_realModel_iff]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  · intro hy
    refine ⟨_, ⟨_, (ratModelCarrierEquiv hL ⟨y, hy⟩).property, rfl⟩, ?_⟩
    simp

end ZLattice
