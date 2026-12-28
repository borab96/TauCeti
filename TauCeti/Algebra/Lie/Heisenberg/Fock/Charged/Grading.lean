/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Basis
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Grading
public import TauCeti.LinearAlgebra.DirectSum.Basis
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Total weight on the charged Heisenberg Fock carrier

For any integer energy function `q` on the charges, a state of total weight `n` has
oscillator weight `n - q x` at each charge `x`. A negative oscillator weight forces
that component to vanish. The charge set needs no group structure or finiteness.

`Module.Basis.chargeWeightPiece` defines this grading on the existing algebraic tensor product
`ChargeCarrier`. The pieces are independent of the oscillator basis. They form an
internal direct sum, so `DirectSum.decompose` gives the finite weight expansion of a
state even when the charge energies are unbounded below.

* `Module.Basis.mem_chargeWeightPiece` tests membership one charge component at a time.
* `Module.Basis.chargeWeightPiece_eq_span` identifies each piece with the span of the
  charged monomials of that weight. The basis `Module.Basis.chargeWeightBasis` is indexed
  by charge and occupation. A weight can have infinitely many labels even with finitely
  many oscillator directions.
* The weight-`n` projection of a state `p` keeps exactly the coordinates of weight `n`.
  For a label `i`, the coordinate formula is
  `(b.chargeBasis Λ).repr_decompose_apply (b.chargeBasis_mem_chargeWeightPiece q) p n i`.

For the lattice case see Fedor K. Popov's [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA),
revision faedf8eb9e3fe275d3ac09e645aac694e496e965, `VOA/Examples/LatticeGenGrading.lean`
(`gradingLatGen`) and `VOA/Examples/LatticeQuadRefine.lean` (`gradingLatGenQ_isInternal`).
Here the charge energy is an arbitrary integer function. In each charge sector
`chargeSector` includes the residual `signedWeightPiece`, and `chargeComponent` tests
membership. We use `Finsupp.submodule_eq_iSup` to pass between these descriptions.
The oscillator span formula comes from `Module.Basis.eq_span_image_fiber_of_mem`.
We prove internality by grouping the full tensor basis with
`Module.Basis.isInternal_span_image_fiber` and obtain each piece's basis with
`Module.Basis.spanImageFiber`. The coordinate formula above applies
`Module.Basis.repr_decompose_apply` to the resulting homogeneous basis.

The charged current mode `J m` lowers total weight by `m`. Its zero-mode functional
is independent of `q`. Write `P n` for projection to total weight `n`. For any state `p`,
`Module.Basis.coe_decompose_chargedMode` gives `P n (J m p) = J m (P (n + m) p)`.

Compare Popov's `alphaLatGen_bigrad_mem` and
`alphaLatGen_gradedField` in `VOA/Examples/LatticeGenGradedField.lean`, revision
b38cd3d8adb991088a070cd1621d0fb2a6f0eee3 of Lean_VOA. The coefficient index there is
`j = -m - 1`.
-/

public section

noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {Λ ι : Type*}

/-- Charge energy plus the creation weight of an oscillator monomial. -/
abbrev chargeBasisWeight (q : Λ → ℤ) (p : Λ × ((Σ _ : ℕ, ι) →₀ ℕ)) : ℤ :=
  q p.1 + (Finsupp.weight (fun j => j.1 + 1) p.2 : ℕ)

/-- Charge and occupation labels with total weight `n`. Mode `j` contributes `j + 1`. -/
abbrev ChargeGradeLabel (ι : Type*) (q : Λ → ℤ) (n : ℤ) :=
  {p : Λ × ((Σ _ : ℕ, ι) →₀ ℕ) // chargeBasisWeight q p = n}

/-- For any integer energies and total weight, split a label into a charge of energy
at most `n` and an occupation of the nonnegative difference. -/
def chargeGradeLabelEquivSublevel (ι : Type*) (q : Λ → ℤ) (n : ℤ) :
    ChargeGradeLabel ι q n ≃
      Σ x : {x // q x ≤ n}, {d : (Σ _ : ℕ, ι) →₀ ℕ //
        Finsupp.weight (fun p => p.1 + 1) d = (n - q x.val).toNat} := by
  refine (Finsupp.shiftedWeightEqEquivSigma q (fun _ (p : Σ _ : ℕ, ι) => p.1 + 1) n).trans ?_
  refine (Equiv.sigmaSubtypeEquivOfSubset _ (fun x => q x ≤ n) ?_).symm.trans
    (Equiv.sigmaCongrRight fun x => Equiv.subtypeEquivRight fun d => ?_)
  · rintro x ⟨d, hd⟩
    omega
  · have := x.property
    omega

private theorem chargeGradeLabelEquivSublevel_apply_val (ι : Type*) (q : Λ → ℤ) (n : ℤ)
    (p : ChargeGradeLabel ι q n) :
    ((chargeGradeLabelEquivSublevel ι q n p).1.val,
      (chargeGradeLabelEquivSublevel ι q n p).2.val) = p.val := by
  simp only [chargeGradeLabelEquivSublevel, Equiv.trans_apply]
  rw [Equiv.sigmaCongrRight_apply, Equiv.subtypeEquivRight_apply, Equiv.sigmaSubtypeEquivOfSubset,
    Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.subtypeUnivEquiv_symm_apply,
    Equiv.subtypeSigmaEquiv, Equiv.coe_fn_mk]
  simp only [Finsupp.shiftedWeightEqEquivSigma_apply_fst,
    Finsupp.coe_shiftedWeightEqEquivSigma_apply_snd, Prod.mk.eta]

/-- Splitting over the sublevel preserves the charge. -/
@[simp]
theorem chargeGradeLabelEquivSublevel_apply_fst_coe (ι : Type*) (q : Λ → ℤ) (n : ℤ)
    (p : ChargeGradeLabel ι q n) :
    (chargeGradeLabelEquivSublevel ι q n p).1.val = p.val.1 :=
  congrArg Prod.fst (chargeGradeLabelEquivSublevel_apply_val ι q n p)

/-- Splitting over the sublevel preserves the occupation. -/
@[simp]
theorem chargeGradeLabelEquivSublevel_apply_snd_coe (ι : Type*) (q : Λ → ℤ) (n : ℤ)
    (p : ChargeGradeLabel ι q n) :
    (chargeGradeLabelEquivSublevel ι q n p).2.val = p.val.2 :=
  congrArg Prod.snd (chargeGradeLabelEquivSublevel_apply_val ι q n p)

/-- Reassemble the charge and its complementary occupation. -/
@[simp]
theorem chargeGradeLabelEquivSublevel_symm_apply_coe (ι : Type*) (q : Λ → ℤ) (n : ℤ)
    (p : Σ x : {x // q x ≤ n}, {d : (Σ _ : ℕ, ι) →₀ ℕ //
      Finsupp.weight (fun a => a.1 + 1) d = (n - q x.val).toNat}) :
    ((chargeGradeLabelEquivSublevel ι q n).symm p).val = (p.1.val, p.2.val) := by
  obtain ⟨p, rfl⟩ := (chargeGradeLabelEquivSublevel ι q n).surjective p
  simp

variable {q : Λ → ℤ}

/-- For nonnegative energies, split a label by its charge energy `j`, retaining its charge
and the occupation of weight `n - j`. Neither the frame nor the shells need be finite. -/
def chargeGradeLabelEquiv (ι : Type*) (hq : ∀ x, 0 ≤ q x) (n : ℕ) :
    ChargeGradeLabel ι q n ≃
      Σ j : Fin (n + 1), {x // q x = j.val} ×
        {d : (Σ _ : ℕ, ι) →₀ ℕ // Finsupp.weight (fun p => p.1 + 1) d = n - j.val} := by
  let c (x : {x // q x ≤ n}) : Fin (n + 1) :=
    ⟨(q x.val).toNat, Nat.lt_succ_of_le (Int.toNat_le.mpr x.property)⟩
  refine (chargeGradeLabelEquivSublevel ι q n).trans ?_
  refine (Equiv.subtypeProdEquivSigmaSubtype _).symm.trans ?_
  refine (Equiv.sigmaFiberEquiv (fun p => c p.val.1)).symm.trans
    (Equiv.sigmaCongrRight fun j => ?_)
  refine (Equiv.subtypeSubtypeEquivSubtypeExists _ _).trans ?_
  refine (Equiv.subtypeEquivRight ?_).trans ((Equiv.subtypeProdEquivProd
    (p := fun x : {x // q x ≤ n} => q x.val = j.val)
    (q := fun d : (Σ _ : ℕ, ι) →₀ ℕ => Finsupp.weight (fun a => a.1 + 1) d = n - j.val)).trans ?_)
  · rintro ⟨⟨x, hx⟩, d⟩
    have := hq x
    simp only [exists_prop, Fin.ext_iff, c]
    omega
  · refine Equiv.prodCongr ?_ (Equiv.refl _)
    exact Equiv.subtypeSubtypeEquivSubtype (p := fun x => q x ≤ n)
      (q := fun x => q x = j.val) fun {x} hx => by omega

/-- The shell index of a label is its charge energy. -/
@[simp]
theorem chargeGradeLabelEquiv_apply_fst_val (ι : Type*) (hq : ∀ x, 0 ≤ q x) (n : ℕ)
    (p : ChargeGradeLabel ι q n) :
    (chargeGradeLabelEquiv ι hq n p).1.val = (q p.val.1).toNat := by
  simp only [chargeGradeLabelEquiv, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaFiberEquiv_symm_apply_fst, Equiv.subtypeProdEquivSigmaSubtype,
    Equiv.coe_fn_symm_mk, chargeGradeLabelEquivSublevel_apply_fst_coe]

private theorem chargeGradeLabelEquiv_apply_val (ι : Type*) (hq : ∀ x, 0 ≤ q x) (n : ℕ)
    (p : ChargeGradeLabel ι q n) :
    ((chargeGradeLabelEquiv ι hq n p).2.1.val,
      (chargeGradeLabelEquiv ι hq n p).2.2.val) = p.val := by
  simp only [chargeGradeLabelEquiv, Equiv.trans_apply]
  rw [Equiv.sigmaCongrRight_apply]
  simp only [Equiv.trans_apply]
  rw [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
    Equiv.subtypeSubtypeEquivSubtype_apply_coe]
  dsimp only [Equiv.subtypeProdEquivProd, Equiv.coe_fn_mk]
  rw [Equiv.subtypeEquivRight_apply]
  dsimp only
  rw [Equiv.subtypeSubtypeEquivSubtypeExists_apply_coe, Equiv.sigmaFiberEquiv_symm_apply_snd_coe,
    Equiv.subtypeProdEquivSigmaSubtype, Equiv.coe_fn_symm_mk,
    chargeGradeLabelEquivSublevel_apply_val]

/-- Splitting into shells preserves the charge. -/
@[simp]
theorem chargeGradeLabelEquiv_apply_snd_fst_coe (ι : Type*) (hq : ∀ x, 0 ≤ q x) (n : ℕ)
    (p : ChargeGradeLabel ι q n) :
    (chargeGradeLabelEquiv ι hq n p).2.1.val = p.val.1 :=
  congrArg Prod.fst (chargeGradeLabelEquiv_apply_val ι hq n p)

/-- Splitting into shells preserves the occupation. -/
@[simp]
theorem chargeGradeLabelEquiv_apply_snd_snd_coe (ι : Type*) (hq : ∀ x, 0 ≤ q x) (n : ℕ)
    (p : ChargeGradeLabel ι q n) :
    (chargeGradeLabelEquiv ι hq n p).2.2.val = p.val.2 :=
  congrArg Prod.snd (chargeGradeLabelEquiv_apply_val ι hq n p)

/-- Reassemble a shell charge and the occupation of complementary weight. -/
@[simp]
theorem chargeGradeLabelEquiv_symm_apply_coe (ι : Type*) (hq : ∀ x, 0 ≤ q x) (n : ℕ)
    (p : Σ j : Fin (n + 1), {x // q x = j.val} ×
      {d : (Σ _ : ℕ, ι) →₀ ℕ // Finsupp.weight (fun a => a.1 + 1) d = n - j.val}) :
    ((chargeGradeLabelEquiv ι hq n).symm p).val = (p.2.1.val, p.2.2.val) := by
  obtain ⟨p, rfl⟩ := (chargeGradeLabelEquiv ι hq n).surjective p
  simp

end TauCeti.HeisenbergFockSpace

namespace Module.Basis

open TauCeti TauCeti.HeisenbergFockSpace

variable {Λ ι R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The total weight piece in the tensor carrier, assembled from the signed oscillator
pieces by the canonical sector inclusions. -/
def chargeWeightPiece (b : Module.Basis ι R H) (q : Λ → ℤ) (n : ℤ) :
    Submodule R (ChargeCarrier R H Λ) :=
  ⨆ x : Λ, (signedWeightPiece b (n - q x)).map (chargeSector x)

/-- Membership in the total weight piece can be checked one charge at a time. -/
theorem mem_chargeWeightPiece (b : Module.Basis ι R H) (q : Λ → ℤ) (n : ℤ)
    (p : ChargeCarrier R H Λ) :
    p ∈ b.chargeWeightPiece q n ↔ ∀ x, chargeComponent x p ∈ signedWeightPiece b (n - q x) := by
  classical
  let e := TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) Λ
  have hs (x : Λ) : chargeSector x = e.symm.toLinearMap.comp (Finsupp.lsingle x) := by
    ext v
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_toLinearMap,
      e, TensorProduct.finsuppScalarRight_symm_apply_single, chargeSector_apply]
  have hc (x : Λ) : e p x = chargeComponent x p := by
    induction p using TensorProduct.inductionOn with
    | tmul => simp [e, TensorProduct.finsuppScalarRight_apply_tmul_apply]
    | add _ _ ha hb => simp [ha, hb]
  rw [chargeWeightPiece]
  simp_rw [hs, Submodule.map_comp]
  rw [← Submodule.map_iSup, ← Finsupp.submodule_eq_iSup, Submodule.mem_map_equiv,
    LinearEquiv.symm_symm, Finsupp.mem_submodule_iff]
  simp only [hc]

/-- A state in a single charge sector has total weight `n` exactly when its oscillator
weight is `n - q x`. Simplify before expanding the sector inclusion to a pure tensor. -/
@[simp↓]
theorem chargeSector_mem_chargeWeightPiece (b : Module.Basis ι R H) (q : Λ → ℤ) (n : ℤ)
    (x : Λ) (p : HeisenbergFockSpace R H) :
    chargeSector x p ∈ b.chargeWeightPiece q n ↔ p ∈ signedWeightPiece b (n - q x) := by
  constructor
  · intro hp
    simpa only [chargeComponent_chargeSector_self] using (b.mem_chargeWeightPiece q n _).mp hp x
  · intro hp
    exact Submodule.mem_iSup_of_mem x (Submodule.mem_map_of_mem hp)

/-- Projection to any charge sector preserves total weight. -/
theorem chargeProjector_mem_chargeWeightPiece (b : Module.Basis ι R H) {q : Λ → ℤ} {n : ℤ}
    {p : ChargeCarrier R H Λ} (hp : p ∈ b.chargeWeightPiece q n) (x : Λ) :
    chargeProjector x p ∈ b.chargeWeightPiece q n := by
  rw [chargeProjector_apply, chargeSector_mem_chargeWeightPiece]
  exact (b.mem_chargeWeightPiece q n p).mp hp x

/-- A change of oscillator basis leaves the charged grading unchanged. -/
theorem chargeWeightPiece_eq_chargeWeightPiece {κ : Type*} (b : Module.Basis ι R H)
    (b' : Module.Basis κ R H) (q : Λ → ℤ) (n : ℤ) :
    b.chargeWeightPiece q n = b'.chargeWeightPiece q n := by
  simp only [chargeWeightPiece, signedWeightPiece_eq_signedWeightPiece b b']

/-- The total weight piece is exactly the span of the corresponding tensor basis vectors. -/
theorem chargeWeightPiece_eq_span (b : Module.Basis ι R H) (q : Λ → ℤ) (n : ℤ) :
    b.chargeWeightPiece q n = Submodule.span R (b.chargeBasis Λ ''
      {p | chargeBasisWeight q p = n}) := by
  let a := (Finsupp.basis fun _ : ℕ => b).symmetricAlgebra
  let w : ((Σ _ : ℕ, ι) →₀ ℕ) →+ ℕ := Finsupp.weight (fun j : Σ _ : ℕ, ι => j.1 + 1)
  have ha (d) : a d ∈ weightPiece b (w d) := by
    rw [mem_weightPiece, Module.Basis.equivMvPolynomial_symmetricAlgebra_apply]
    exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _ rfl
  refine le_antisymm (iSup_le fun x => ?_) (Submodule.span_le.mpr ?_)
  · by_cases hx : n - q x < 0
    · rw [signedWeightPiece_eq_bot_of_neg b hx, Submodule.map_bot]
      exact bot_le
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hx)
    rw [hk, signedWeightPiece_natCast, a.eq_span_image_fiber_of_mem ha, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    refine ⟨(x, d), ?_, b.chargeBasis_apply x d⟩
    rw [Set.mem_ofPred_eq] at hd ⊢
    dsimp only [chargeBasisWeight]
    exact eq_sub_iff_add_eq'.mp ((congrArg (Nat.cast : ℕ → ℤ) hd).trans hk.symm)
  · rintro _ ⟨⟨x, d⟩, hd, rfl⟩
    rw [Set.mem_ofPred_eq] at hd
    dsimp only [chargeBasisWeight] at hd
    have h : n - q x = (w d : ℤ) := (eq_sub_iff_add_eq'.mpr hd).symm
    rw [SetLike.mem_coe, chargeBasis_apply, chargeSector_mem_chargeWeightPiece, h,
      signedWeightPiece_natCast]
    exact ha d

/-- Each charged monomial belongs to the piece indexed by its total weight. -/
theorem chargeBasis_mem_chargeWeightPiece (b : Module.Basis ι R H) (q : Λ → ℤ)
    (p : Λ × ((Σ _ : ℕ, ι) →₀ ℕ)) :
    b.chargeBasis Λ p ∈ b.chargeWeightPiece q (chargeBasisWeight q p) := by
  rw [b.chargeWeightPiece_eq_span]
  exact Submodule.subset_span ⟨p, Set.mem_ofPred_eq.mpr rfl, rfl⟩

/-- The total weights give an internal direct sum for every integer charge energy. -/
theorem isInternal_chargeWeightPiece (b : Module.Basis ι R H) (q : Λ → ℤ) :
    DirectSum.IsInternal (b.chargeWeightPiece q) := by
  rw [funext (b.chargeWeightPiece_eq_span q)]
  exact (b.chargeBasis Λ).isInternal_span_image_fiber (chargeBasisWeight q)

/-- Every charged state has a unique finite expansion into total weight pieces. -/
instance (b : Module.Basis ι R H) (q : Λ → ℤ) : DirectSum.Decomposition (b.chargeWeightPiece q) :=
  (b.isInternal_chargeWeightPiece q).chooseDecomposition

/-- The tensor basis restricted to a single total weight. -/
def chargeWeightBasis (b : Module.Basis ι R H) (q : Λ → ℤ) (n : ℤ) :
    Module.Basis (ChargeGradeLabel ι q n) R (b.chargeWeightPiece q n) :=
  ((b.chargeBasis Λ).spanImageFiber (chargeBasisWeight q) n).map
    (LinearEquiv.ofEq _ _ (b.chargeWeightPiece_eq_span q n).symm)

/-- The basis vector of a total weight piece is the corresponding sector monomial. -/
@[simp]
theorem coe_chargeWeightBasis_apply (b : Module.Basis ι R H) (q : Λ → ℤ) (n : ℤ)
    (p : ChargeGradeLabel ι q n) :
    (b.chargeWeightBasis q n p : ChargeCarrier R H Λ) =
      chargeSector p.val.1 ((Finsupp.basis fun _ : ℕ => b).symmetricAlgebra p.val.2) := by
  simp only [chargeWeightBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.spanImageFiber_apply]
  exact b.chargeBasis_apply p.val.1 p.val.2

/-- The coordinates in a single weight piece are the corresponding tensor basis coordinates. -/
@[simp]
theorem chargeWeightBasis_repr_apply (b : Module.Basis ι R H) (q : Λ → ℤ) (n : ℤ)
    (p : b.chargeWeightPiece q n) (i : ChargeGradeLabel ι q n) :
    (b.chargeWeightBasis q n).repr p i = (b.chargeBasis Λ).repr p.val i.val := by
  simp only [chargeWeightBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.ofEq_symm, Module.Basis.spanImageFiber_repr_apply, LinearEquiv.coe_ofEq_apply]

/-- The finrank counts the charge and occupation labels of the given weight.
For infinitely many labels both sides are zero by convention. -/
theorem finrank_chargeWeightPiece [Nontrivial R] (b : Module.Basis ι R H)
    (q : Λ → ℤ) (n : ℤ) :
    Module.finrank R (b.chargeWeightPiece q n) = Nat.card (ChargeGradeLabel ι q n) :=
  Module.finrank_eq_nat_card_basis (b.chargeWeightBasis q n)

variable [AddCommMonoid Λ]

/-- The charged mode of index `m` sends total weight `n` to `n - m`, including at index zero. -/
theorem chargedMode_mem_chargeWeightPiece (b : Module.Basis ι R H)
    (B : LinearMap.BilinForm R H) (χ : Λ →+ (H →ₗ[R] R)) (m : ℤ) (h : H)
    {q : Λ → ℤ} {n : ℤ} {p : ChargeCarrier R H Λ} (hp : p ∈ b.chargeWeightPiece q n) :
    chargedMode B χ m h p ∈ b.chargeWeightPiece q (n - m) := by
  refine (b.mem_chargeWeightPiece q _ _).mpr fun x ↦ ?_
  have hx := (b.mem_chargeWeightPiece q n p).mp hp x
  by_cases hm : m = 0
  · subst m
    rw [chargeComponent_chargedMode_zero, sub_zero]
    exact Submodule.smul_mem _ _ hx
  · rw [chargeComponent_chargedMode_of_ne_zero B χ hm, sub_right_comm]
    exact b.modeOperator_mem_signedWeightPiece B m h hx

/-- Only the input component of weight `n + m` contributes to the weight-`n` component
after applying the charged mode of index `m`. Simplify before expanding `chargedMode`. -/
@[simp↓]
theorem coe_decompose_chargedMode (b : Module.Basis ι R H) (q : Λ → ℤ)
    (B : LinearMap.BilinForm R H) (χ : Λ →+ (H →ₗ[R] R)) (m : ℤ) (h : H)
    (p : ChargeCarrier R H Λ) (n : ℤ) :
    (DirectSum.decompose (b.chargeWeightPiece q) (chargedMode B χ m h p) n :
      ChargeCarrier R H Λ) =
      chargedMode B χ m h (DirectSum.decompose (b.chargeWeightPiece q) p (n + m)) := by
  have hproj := (DirectSum.map_decompose_shift (b.chargeWeightPiece q) (b.chargeWeightPiece q)
    (chargedMode B χ m h).toAddMonoidHom (· - m) sub_left_injective
    (fun _ _ hp ↦ by
      simpa only [LinearMap.toAddMonoidHom_coe] using
        b.chargedMode_mem_chargeWeightPiece B χ m h hp) (n + m) p).symm
  simp only [LinearMap.toAddMonoidHom_coe] at hproj
  rwa [add_sub_cancel_right] at hproj

/-- A charged mode kills a homogeneous state of total weight `n` if `m > n - q x` for
every charge `x` with nonzero component. If `q x ≥ d` on these charges, `m > n - d` suffices. -/
theorem chargedMode_eq_zero_of_mem_chargeWeightPiece (b : Module.Basis ι R H)
    (B : LinearMap.BilinForm R H) (χ : Λ →+ (H →ₗ[R] R)) (h : H)
    {q : Λ → ℤ} {m n : ℤ} {p : ChargeCarrier R H Λ} (hp : p ∈ b.chargeWeightPiece q n)
    (hm : ∀ x, chargeComponent x p ≠ 0 → n - q x < m) :
    chargedMode B χ m h p = 0 := by
  refine chargeCarrier_ext fun x ↦ ?_
  rw [map_zero]
  by_cases hx : chargeComponent x p = 0
  · apply chargeSector_injective x
    rw [← chargeProjector_apply, chargeProjector_chargedMode, chargeProjector_apply, hx,
      map_zero, map_zero]
  · have hw := (b.mem_chargeWeightPiece q _ _).mp
      (b.chargedMode_mem_chargeWeightPiece B χ m h hp) x
    rwa [sub_right_comm, signedWeightPiece_eq_bot_of_neg b (sub_neg.mpr (hm x hx)),
      Submodule.mem_bot] at hw

end Module.Basis
