/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Finite
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Character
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

For lattice precedents see Fedor K. Popov's [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA),
revision faedf8eb9e3fe275d3ac09e645aac694e496e965, `VOA/Examples/LatticeGenGrading.lean`
(`gradingLatGen`), `VOA/Moonshine/LatticeGradedDim.lean`
(`LatGen.finrank_gradingLatGen_eq_sum_theta`) and `VOA/Moonshine/CharacterSeries.lean`
(`Moonshine.coeff_leechTheta_mul_fock`). Here the product uses arbitrary nonnegative
integer charge energies and the actual oscillator ranks. We also identify each charged
monomial with the corresponding colored partition basis vector in its charge sector.
-/

public section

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

/-- The charged finrank series is the shell series times the oscillator dimension series. -/
theorem powerSeriesMk_finrank_chargeWeightPiece_eq_mul (b : Module.Basis ι R H)
    (hq : ∀ x, 0 ≤ q x) (hf : ∀ j : ℕ, {x | q x = j}.Finite) :
    (PowerSeries.mk fun n : ℕ => Module.finrank R (b.chargeWeightPiece q n)) =
      (PowerSeries.mk fun j : ℕ => {x | q x = j}.ncard) * dimensionSeries R b := by
  ext n
  have := finite_chargeGradeLabel_of_finite_shells ι hq n (fun j _ => hf j)
  rw [PowerSeries.coeff_mk, b.finrank_chargeWeightPiece_eq_sum hq n,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, coeff_dimensionSeries]
  exact Fin.sum_univ_eq_sum_range
    (fun j => {x | q x = j}.ncard * Module.finrank R (weightPiece b (n - j))) (n + 1)

end Module.Basis
