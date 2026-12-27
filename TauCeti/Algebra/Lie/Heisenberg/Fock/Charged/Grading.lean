/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Sector
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Grading
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.DirectSum.Basis
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Total weight on the charged Heisenberg Fock carrier

For any integer energy function `q` on the charges, a state of total weight `n` has
oscillator weight `n - q x` at each charge `x`. A negative oscillator weight forces
that component to vanish. The charge set needs no group structure or finiteness.

`chargeWeightPiece` defines this grading on the existing algebraic tensor product
`ChargeCarrier`. The pieces are independent of the oscillator basis. They form an
internal direct sum, so `DirectSum.decompose` gives the finite weight expansion of a
state even when the charge energies are unbounded below.

Restricting the tensor product basis to a weight fiber gives `chargeWeightBasis`.
Its indices record a charge and a finitely supported occupation. The labels of
one weight may be infinite even for finitely many oscillator directions.
-/

public section

noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {Λ ι R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- Charge energy plus the creation weight of an oscillator monomial. -/
abbrev chargeBasisWeight (q : Λ → ℤ) (p : Λ × ((Σ _ : ℕ, ι) →₀ ℕ)) : ℤ :=
  q p.1 + (Finsupp.weight (fun j => j.1 + 1) p.2 : ℕ)

/-- Charge and occupation labels with total weight `n`. Mode `j` contributes `j + 1`. -/
abbrev ChargeGradeLabel (ι : Type*) (q : Λ → ℤ) (n : ℤ) :=
  {p : Λ × ((Σ _ : ℕ, ι) →₀ ℕ) // chargeBasisWeight q p = n}

/-- The total weight piece in the tensor carrier, assembled from the signed oscillator
pieces by the canonical sector inclusions. -/
def chargeWeightPiece (b : Module.Basis ι R H) (q : Λ → ℤ) (n : ℤ) :
    Submodule R (ChargeCarrier R H Λ) :=
  ⨆ x : Λ, (signedWeightPiece b (n - q x)).map (chargeSector x)

/-- Membership in the total weight piece can be checked one charge at a time. -/
theorem mem_chargeWeightPiece (b : Module.Basis ι R H) (q : Λ → ℤ) (n : ℤ)
    (p : ChargeCarrier R H Λ) :
    p ∈ chargeWeightPiece b q n ↔ ∀ x, chargeComponent x p ∈ signedWeightPiece b (n - q x) := by
  constructor
  · intro hp x
    have h : chargeWeightPiece b q n ≤
        (signedWeightPiece b (n - q x)).comap (chargeComponent x) := by
      apply iSup_le
      intro y z hz
      obtain ⟨u, hu, rfl⟩ := hz
      rw [Submodule.mem_comap]
      by_cases hxy : x = y
      · subst y
        rwa [chargeComponent_chargeSector_self]
      · rw [chargeComponent_chargeSector_of_ne hxy]
        exact zero_mem _
    exact h hp
  · intro hp
    classical
    let e := TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) Λ
    -- In the finite-support coordinates, reconstruct p as the sum of its sectors.
    have he (v : ChargeCarrier R H Λ) (x : Λ) : e v x = chargeComponent x v := by
      induction v using TensorProduct.inductionOn with
      | tmul => simp [e, TensorProduct.finsuppScalarRight_apply_tmul_apply]
      | add _ _ ha hb => simp [ha, hb]
    rw [← e.symm_apply_apply p, ← Finsupp.sum_single (e p), Finsupp.sum, map_sum]
    apply Submodule.sum_mem
    intro x _
    rw [he, TensorProduct.finsuppScalarRight_symm_apply_single, ← chargeSector_apply]
    apply le_iSup (fun y => (signedWeightPiece b (n - q y)).map (chargeSector y)) x
    exact ⟨_, hp x, rfl⟩

/-- A state in a single charge sector has total weight `n` exactly when its oscillator
weight is `n - q x`. Simplify before expanding the sector inclusion to a pure tensor. -/
@[simp↓]
theorem chargeSector_mem_chargeWeightPiece (b : Module.Basis ι R H) (q : Λ → ℤ) (n : ℤ)
    (x : Λ) (p : HeisenbergFockSpace R H) :
    chargeSector x p ∈ chargeWeightPiece b q n ↔ p ∈ signedWeightPiece b (n - q x) := by
  constructor
  · intro hp
    simpa only [chargeComponent_chargeSector_self] using (mem_chargeWeightPiece b q n _).mp hp x
  · intro hp
    exact le_iSup (fun y => (signedWeightPiece b (n - q y)).map (chargeSector y)) x ⟨p, hp, rfl⟩

/-- Projection to any charge sector preserves total weight. -/
theorem chargeProjector_mem_chargeWeightPiece {b : Module.Basis ι R H} {q : Λ → ℤ} {n : ℤ}
    {p : ChargeCarrier R H Λ} (hp : p ∈ chargeWeightPiece b q n) (x : Λ) :
    chargeProjector x p ∈ chargeWeightPiece b q n := by
  rw [chargeProjector_apply, chargeSector_mem_chargeWeightPiece]
  exact (mem_chargeWeightPiece b q n p).mp hp x

/-- A change of oscillator basis leaves the charged grading unchanged. -/
theorem chargeWeightPiece_eq_chargeWeightPiece {κ : Type*} (b : Module.Basis ι R H)
    (b' : Module.Basis κ R H) (q : Λ → ℤ) (n : ℤ) :
    chargeWeightPiece b q n = chargeWeightPiece b' q n := by
  simp only [chargeWeightPiece, signedWeightPiece_eq_signedWeightPiece b b']

/-- The oscillator monomial tensor the charge delta function, indexed by charge first. -/
def chargeBasis (b : Module.Basis ι R H) (Λ : Type*) :
    Module.Basis (Λ × ((Σ _ : ℕ, ι) →₀ ℕ)) R (ChargeCarrier R H Λ) :=
  ((Finsupp.basis fun _ : ℕ => b).symmetricAlgebra.tensorProduct
    (Finsupp.basisSingleOne : Module.Basis Λ R (Λ →₀ R))).reindex (Equiv.prodComm _ _)

/-- A charged basis vector includes one oscillator monomial in its charge sector. -/
@[simp]
theorem chargeBasis_apply (b : Module.Basis ι R H) (x : Λ) (d : (Σ _ : ℕ, ι) →₀ ℕ) :
    chargeBasis b Λ (x, d) =
      chargeSector x ((Finsupp.basis fun _ : ℕ => b).symmetricAlgebra d) := by
  simp [chargeBasis]

/-- The total weight piece is exactly the span of the corresponding tensor basis vectors. -/
theorem chargeWeightPiece_eq_span (b : Module.Basis ι R H) (q : Λ → ℤ) (n : ℤ) :
    chargeWeightPiece b q n = Submodule.span R (chargeBasis b Λ ''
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
    refine ⟨(x, d), ?_, chargeBasis_apply b x d⟩
    -- The monomial contributes the oscillator weight left after subtracting q x.
    exact (eq_sub_iff_add_eq'.mp (show (w d : ℤ) = n - q x by
      rw [hk, show w d = k from hd]))
  · rintro _ ⟨⟨x, d⟩, hd, rfl⟩
    have h : n - q x = (w d : ℤ) := (eq_sub_iff_add_eq'.mpr hd).symm
    rw [SetLike.mem_coe, chargeBasis_apply, chargeSector_mem_chargeWeightPiece, h,
      signedWeightPiece_natCast]
    exact ha d

/-- The total weights give an internal direct sum for every integer charge energy. -/
theorem isInternal_chargeWeightPiece (b : Module.Basis ι R H) (q : Λ → ℤ) :
    DirectSum.IsInternal (chargeWeightPiece b q) := by
  rw [funext (chargeWeightPiece_eq_span b q)]
  exact (chargeBasis b Λ).isInternal_span_image_fiber (chargeBasisWeight q)

/-- Every charged state has a unique finite expansion into total weight pieces. -/
instance (b : Module.Basis ι R H) (q : Λ → ℤ) : DirectSum.Decomposition (chargeWeightPiece b q) :=
  (isInternal_chargeWeightPiece b q).chooseDecomposition

/-- The tensor basis restricted to a single total weight. -/
def chargeWeightBasis (b : Module.Basis ι R H) (q : Λ → ℤ) (n : ℤ) :
    Module.Basis (ChargeGradeLabel ι q n) R (chargeWeightPiece b q n) :=
  ((chargeBasis b Λ).spanImageFiber (chargeBasisWeight q) n).map
    (LinearEquiv.ofEq _ _ (chargeWeightPiece_eq_span b q n).symm)

/-- The basis vector of a total weight piece is the corresponding sector monomial. -/
@[simp]
theorem coe_chargeWeightBasis (b : Module.Basis ι R H) (q : Λ → ℤ) (n : ℤ)
    (p : ChargeGradeLabel ι q n) :
    (chargeWeightBasis b q n p : ChargeCarrier R H Λ) =
      chargeSector p.val.1 ((Finsupp.basis fun _ : ℕ => b).symmetricAlgebra p.val.2) := by
  simp only [chargeWeightBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.spanImageFiber_apply]
  exact chargeBasis_apply b p.val.1 p.val.2

/-- The coordinates in a single weight piece are the corresponding tensor basis coordinates. -/
@[simp]
theorem chargeWeightBasis_repr_apply (b : Module.Basis ι R H) (q : Λ → ℤ) (n : ℤ)
    (p : chargeWeightPiece b q n) (i : ChargeGradeLabel ι q n) :
    (chargeWeightBasis b q n).repr p i = (chargeBasis b Λ).repr p.val i.val := by
  simp only [chargeWeightBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.ofEq_symm, Module.Basis.spanImageFiber_repr_apply, LinearEquiv.coe_ofEq_apply]

/-- The finrank counts the charge and occupation labels of the given weight.
For infinitely many labels both sides are zero by convention. -/
theorem finrank_chargeWeightPiece [Nontrivial R] (b : Module.Basis ι R H)
    (q : Λ → ℤ) (n : ℤ) :
    Module.finrank R (chargeWeightPiece b q n) = Nat.card (ChargeGradeLabel ι q n) :=
  Module.finrank_eq_nat_card_basis (chargeWeightBasis b q n)

end TauCeti.HeisenbergFockSpace
