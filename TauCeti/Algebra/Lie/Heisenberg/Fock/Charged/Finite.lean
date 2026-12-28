/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Grading
import TauCeti.Combinatorics.Enumerative.Partition.Colored

/-!
# Finiteness of charged Fock weight pieces

For a finite nonempty oscillator frame, the labels of total weight `n` are finite
exactly when the charge energies at most `n` occur on a finite set. A single mode
of frequency one realizes every nonnegative difference `n - q x`. With an empty
frame only the shell `q x = n` contributes, so the sublevel condition still suffices
but need not be necessary. The energy function and the total weight can be negative.

For the sufficient condition in the lattice case, see Fedor K. Popov's
[Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA), revision
faedf8eb9e3fe275d3ac09e645aac694e496e965, `VOA/Examples/LatticeGenGrading.lean`
(`fiberPosGen_finite`, `gradingLatGen_finrank`) and `VOA/Examples/LatticeQuadRefine.lean`
(`gradingLatGenQ_finrank`). Here we bound the occupation labels for a single weight
on an arbitrary charge type and prove the converse using the frequency-one mode.
-/

public section

namespace TauCeti.HeisenbergFockSpace

variable (ι : Type*) [Finite ι] {Λ : Type*} {q : Λ → ℤ} {n : ℤ}

/-- A finite charge sublevel suffices for finiteness of the labels, even for an empty frame. -/
theorem finite_chargeGradeLabel_of_finite_sublevel (hf : {x | q x ≤ n}.Finite) :
    Finite (ChargeGradeLabel ι q n) := by
  let := Fintype.ofFinite ι
  let D (x : Λ) := {d : (Σ _ : ℕ, ι) →₀ ℕ //
    Finsupp.weight (fun p => p.1 + 1) d = (n - q x).toNat}
  have (x : Λ) : Finite (D x) := Finite.of_equiv _ (Partition.coloredFiberEquiv _).symm
  have := hf.to_subtype
  let f (p : ChargeGradeLabel ι q n) : Σ x : {x // q x ≤ n}, D x := by
    have h := p.property
    unfold chargeBasisWeight at h
    exact ⟨⟨p.val.1, by omega⟩, ⟨p.val.2, by dsimp only; omega⟩⟩
  exact Finite.of_injective f fun _ _ h =>
    Subtype.ext (congrArg (fun z => (z.1.val, z.2.val)) h)

/-- For a finite nonempty frame, every charge of energy at most `n` occurs at weight `n`.
Thus this charge sublevel is finite exactly when the set of labels is finite. -/
theorem finite_chargeGradeLabel_iff [Nonempty ι] (q : Λ → ℤ) (n : ℤ) :
    Finite (ChargeGradeLabel ι q n) ↔ {x | q x ≤ n}.Finite := by
  refine ⟨fun _ => ?_, finite_chargeGradeLabel_of_finite_sublevel ι⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine (Set.finite_range fun p : ChargeGradeLabel ι q n => p.val.1).subset ?_
  intro x hx
  refine ⟨⟨(x, Finsupp.single ⟨0, i⟩ (n - q x).toNat), ?_⟩, rfl⟩
  simp [chargeBasisWeight, Finsupp.weight_single, Int.toNat_of_nonneg (sub_nonneg.mpr hx)]

/-- For nonnegative energies and a finite frame, finiteness of the shells through `n`
suffices for finiteness of the labels at weight `n`. -/
theorem finite_chargeGradeLabel_of_finite_shells
    (hq : ∀ x, 0 ≤ q x) (n : ℕ) (hf : ∀ j : ℕ, j ≤ n → {x | q x = j}.Finite) :
    Finite (ChargeGradeLabel ι q n) := by
  apply finite_chargeGradeLabel_of_finite_sublevel
  refine ((Set.finite_Iic n).biUnion (fun j hj => hf j hj)).subset ?_
  intro x hx
  have h := hq x
  exact Set.mem_biUnion (show (q x).toNat ∈ Set.Iic n from Int.toNat_le.mpr hx)
    (Int.toNat_of_nonneg h).symm

end TauCeti.HeisenbergFockSpace

namespace Module.Basis

open TauCeti.HeisenbergFockSpace

variable {Λ ι R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- A finite label set gives a finite module in the corresponding weight. -/
instance moduleFinite_chargeWeightPiece (b : Module.Basis ι R H) (q : Λ → ℤ) (n : ℤ)
    [Finite (ChargeGradeLabel ι q n)] :
    Module.Finite R (b.chargeWeightPiece q n) :=
  Module.Finite.of_basis (b.chargeWeightBasis q n)

/-- For a finite nonempty frame over a nontrivial ring, a weight piece is finitely generated
exactly when only finitely many charges have energy at most its weight. -/
theorem moduleFinite_chargeWeightPiece_iff [Nontrivial R] [Finite ι] [Nonempty ι]
    (b : Module.Basis ι R H) (q : Λ → ℤ) (n : ℤ) :
    Module.Finite R (b.chargeWeightPiece q n) ↔ {x | q x ≤ n}.Finite := by
  rw [← finite_chargeGradeLabel_iff ι]
  exact ⟨fun _ => Module.Finite.finite_basis (b.chargeWeightBasis q n), fun _ => inferInstance⟩

end Module.Basis
