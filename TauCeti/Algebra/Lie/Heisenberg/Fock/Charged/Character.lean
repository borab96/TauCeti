/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Finite
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Character
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# The formal character of charged Heisenberg Fock space

For a nonnegative integer energy function `q`, the shell of energy `j` consists of
the charges `x` with `q x = j`. At total weight `n` each such charge contributes
one copy of the oscillator piece of weight `n - j`, for `j ≤ n`.
The equivalence `TauCeti.HeisenbergFockSpace.chargeGradeLabelEquiv` records this
on the labels themselves. Over a nontrivial ring, with finite shells and a finite frame, the
charged finrank series is the product of the shell series and the oscillator
`TauCeti.HeisenbergFockSpace.dimensionSeries`.

For the lattice grading see Fedor K. Popov's [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA),
revision faedf8eb9e3fe275d3ac09e645aac694e496e965, `VOA/Examples/LatticeGenGrading.lean`
(`gradingLatGen`). Here we group the basis from `Fock.Charged.Grading` by charge energy,
without requiring a lattice, and count the occupations using the uncharged Fock grading.
-/

public section

noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {Λ : Type*} {q : Λ → ℤ}

/-- Split a label by the charge energy `j`, retaining its charge and the complementary
occupation of weight `n - j`. Neither the frame nor the shells need be finite. -/
@[expose, simps! apply_fst_val apply_snd_fst_coe apply_snd_snd_coe symm_apply_coe]
def chargeGradeLabelEquiv (ι : Type*) (hq : ∀ x, 0 ≤ q x) (n : ℕ) :
    ChargeGradeLabel ι q n ≃
      Σ j : Fin (n + 1), {x // q x = j.val} ×
        {d : (Σ _ : ℕ, ι) →₀ ℕ // Finsupp.weight (fun p => p.1 + 1) d = n - j.val} := by
  let c (p : ChargeGradeLabel ι q n) : Fin (n + 1) :=
    ⟨(q p.val.1).toNat, by
      have h := p.property
      unfold chargeBasisWeight at h
      omega⟩
  refine (Equiv.sigmaFiberEquiv c).symm.trans (Equiv.sigmaCongrRight fun j => ?_)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨⟨x, d⟩, hd⟩, hc⟩
    have hx : (q x).toNat = j.val := congrArg Fin.val hc
    dsimp only [chargeBasisWeight] at hd
    have := hq x
    exact ⟨⟨x, by omega⟩, ⟨d, by omega⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨d, hd⟩⟩
    refine ⟨⟨(x, d), ?_⟩, Fin.ext ?_⟩
    · dsimp only [chargeBasisWeight]
      omega
    · change (q x).toNat = j.val
      omega
  · intro p
    rfl
  · intro p
    rfl

/-- The number of labels is the convolution of the shell counts and occupation counts.
It suffices that this one grade have finitely many labels. -/
theorem natCard_chargeGradeLabel (ι : Type*) (hq : ∀ x, 0 ≤ q x) (n : ℕ)
    [Finite (ChargeGradeLabel ι q n)] :
    Nat.card (ChargeGradeLabel ι q n) = ∑ j : Fin (n + 1),
      {x | q x = j.val}.ncard *
        Nat.card {d : (Σ _ : ℕ, ι) →₀ ℕ // Finsupp.weight (fun p => p.1 + 1) d = n - j.val} := by
  let e := chargeGradeLabelEquiv ι hq n
  have (j : Fin (n + 1)) :=
    Finite.of_injective _ (e.symm.injective.comp (sigma_mk_injective (i := j)))
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Nat.card_prod]
    rfl

end TauCeti.HeisenbergFockSpace

namespace Module.Basis

open TauCeti TauCeti.HeisenbergFockSpace

variable {Λ ι R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] {q : Λ → ℤ}

/-- The oscillator factor of a charged monomial is the corresponding colored partition
basis vector of its weight piece. -/
theorem coe_chargeWeightBasis_eq_chargeSector_coloredFockBasis [Fintype ι]
    (b : Module.Basis ι R H) (q : Λ → ℤ) (n : ℤ) (p : ChargeGradeLabel ι q n) :
    (b.chargeWeightBasis q n p : ChargeCarrier R H Λ) = chargeSector p.val.1
      (coloredFockBasis R b _ (Partition.coloredFiberEquiv _ ⟨p.val.2, rfl⟩)) := by
  rw [b.coe_chargeWeightBasis_apply]
  congr 1
  apply (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).injective
  rw [Module.Basis.equivMvPolynomial_symmetricAlgebra_apply, equivMvPolynomial_coloredFockBasis,
    Equiv.symm_apply_apply]

variable [Nontrivial R] [Finite ι]

/-- Each charge in shell `j` contributes the rank of the oscillator piece of weight `n - j`. -/
theorem finrank_chargeWeightPiece_eq_sum (b : Module.Basis ι R H)
    (hq : ∀ x, 0 ≤ q x) (n : ℕ) (hf : ∀ j : ℕ, j ≤ n → {x | q x = j}.Finite) :
    Module.finrank R (b.chargeWeightPiece q n) = ∑ j : Fin (n + 1),
      {x | q x = j.val}.ncard * Module.finrank R (weightPiece b (n - j.val)) := by
  have := finite_chargeGradeLabel_of_finite_shells ι hq n hf
  rw [finrank_chargeWeightPiece, natCard_chargeGradeLabel ι hq]
  simp only [finrank_weightPiece]
  rfl

/-- The charged finrank series is the shell series times the oscillator dimension series. -/
theorem chargeWeightPiece_series_eq_mul (b : Module.Basis ι R H)
    (hq : ∀ x, 0 ≤ q x) (hf : ∀ j : ℕ, {x | q x = j}.Finite) :
    (PowerSeries.mk fun n : ℕ => Module.finrank R (b.chargeWeightPiece q n)) =
      (PowerSeries.mk fun j : ℕ => {x | q x = j}.ncard) * dimensionSeries R b := by
  ext n
  rw [PowerSeries.coeff_mk, b.finrank_chargeWeightPiece_eq_sum hq n (fun j _ => hf j),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, coeff_dimensionSeries]
  exact Fin.sum_univ_eq_sum_range
    (fun j => {x | q x = j}.ncard * Module.finrank R (weightPiece b (n - j))) (n + 1)

end Module.Basis
