/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Sector
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# A basis for the charged Heisenberg Fock carrier

The basis `Module.Basis.chargeBasis` pairs each charge with a finitely supported
occupation of the oscillator modes. It uses the existing sector maps and makes
no choice of weights on the charges.
-/

public section

noncomputable section

namespace Module.Basis

open TauCeti TauCeti.HeisenbergFockSpace

variable {Λ ι R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The oscillator monomial tensor the charge delta function, indexed by charge first. -/
def chargeBasis (b : Module.Basis ι R H) (Λ : Type*) :
    Module.Basis (Λ × ((Σ _ : ℕ, ι) →₀ ℕ)) R (ChargeCarrier R H Λ) :=
  ((Finsupp.basis fun _ : ℕ => b).symmetricAlgebra.tensorProduct
    (Finsupp.basisSingleOne : Module.Basis Λ R (Λ →₀ R))).reindex (Equiv.prodComm _ _)

/-- A charged basis vector includes one oscillator monomial in its charge sector. -/
@[simp]
theorem chargeBasis_apply (b : Module.Basis ι R H) (x : Λ) (d : (Σ _ : ℕ, ι) →₀ ℕ) :
    b.chargeBasis Λ (x, d) =
      chargeSector x ((Finsupp.basis fun _ : ℕ => b).symmetricAlgebra d) := by
  simp [chargeBasis]

/-- The tensor coordinate at a charge and occupation is the oscillator coordinate of
the corresponding charge component. -/
@[simp]
theorem chargeBasis_repr_apply (b : Module.Basis ι R H) (p : ChargeCarrier R H Λ)
    (x : Λ) (d : (Σ _ : ℕ, ι) →₀ ℕ) :
    (b.chargeBasis Λ).repr p (x, d) =
      (Finsupp.basis fun _ : ℕ => b).symmetricAlgebra.repr (chargeComponent x p) d := by
  induction p using TensorProduct.inductionOn with
  | tmul => simp [chargeBasis]
  | add _ _ ha hb => simp [ha, hb]

end Module.Basis
