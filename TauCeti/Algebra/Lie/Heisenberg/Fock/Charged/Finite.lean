/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Grading
import Mathlib.Data.Int.Interval
import TauCeti.Combinatorics.Enumerative.Partition.Colored

/-!
# Finiteness and dimensions of charged Fock weight pieces

For a finite nonempty oscillator frame, the labels of total weight `n` are finite
exactly when the charge energies at most `n` occur on a finite set. A single mode
of frequency one realizes every nonnegative difference `n - q x`. With an empty
frame only the shell `q x = n` contributes, so the sublevel condition still suffices
but need not be necessary. The energy function and the total weight can be negative.

For nonnegative charge energies, the equivalence
`TauCeti.HeisenbergFockSpace.chargeGradeLabelEquiv` splits each grade by charge shell.
Counting its fibers gives the convolution of the shell counts and occupation counts.
`Module.Basis.finrank_chargeWeightPiece_eq_sum` expresses this formula in terms of the
oscillator weight pieces.

For the sufficient condition in the lattice case, see Fedor K. Popov's
[Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA), revision
faedf8eb9e3fe275d3ac09e645aac694e496e965, `VOA/Examples/LatticeGenGrading.lean`
(`fiberPosGen_finite`, `gradingLatGen_finrank`) and `VOA/Examples/LatticeQuadRefine.lean`
(`gradingLatGenQ_finrank`). See also `VOA/Moonshine/LatticeGradedDim.lean`
(`LatGen.finrank_gradingLatGen_eq_sum_theta`) for the lattice shell convolution.
Here we count labels on an arbitrary charge type. Only the queried grade must be finite
for the convolution, and the sublevel criterion allows signed energies.
-/

public section

namespace TauCeti.HeisenbergFockSpace

variable {Λ : Type*} {q : Λ → ℤ}

/-- For nonnegative energies, the number of labels is the convolution of shell and
occupation counts. Only this grade must be finite. Both `Set.ncard` and `Nat.card`
return zero on infinite inputs. An infinite shell can occur with an empty occupation
fiber, for example below the requested weight in an empty frame. -/
theorem natCard_chargeGradeLabel_eq_sum_mul (ι : Type*) (hq : ∀ x, 0 ≤ q x) (n : ℕ)
    [Finite (ChargeGradeLabel ι q n)] :
    Nat.card (ChargeGradeLabel ι q n) = ∑ j : Fin (n + 1),
      {x | q x = j.val}.ncard *
        Nat.card {d : (Σ _ : ℕ, ι) →₀ ℕ // Finsupp.weight (fun p => p.1 + 1) d = n - j.val} := by
  let e := chargeGradeLabelEquiv ι hq n
  have (j : Fin (n + 1)) :=
    Finite.of_injective _ (e.symm.injective.comp (sigma_mk_injective (i := j)))
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Nat.card_prod, Set.ncard_ofPred]

variable (ι : Type*) [Finite ι] {n : ℤ}

/-- For a finite frame, including an empty frame, a finite charge sublevel suffices
for finiteness of the labels. -/
theorem finite_chargeGradeLabel_of_finite_sublevel (hf : {x | q x ≤ n}.Finite) :
    Finite (ChargeGradeLabel ι q n) := by
  let := Fintype.ofFinite ι
  have (t : ℕ) : Finite {d : (Σ _ : ℕ, ι) →₀ ℕ // Finsupp.weight (fun p => p.1 + 1) d = t} :=
    Finite.of_equiv _ (Partition.coloredFiberEquiv t).symm
  have := hf.to_subtype
  exact Finite.of_equiv _ (chargeGradeLabelEquivSublevel ι q n).symm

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
  refine ((Set.finite_Icc (0 : ℤ) n).preimage' (f := q) ?_).subset fun x hx =>
    Set.mem_preimage.mpr (Set.mem_Icc.mpr ⟨hq x, Set.mem_ofPred_eq.mp hx⟩)
  intro j hj
  obtain ⟨hj, hjn⟩ := Set.mem_Icc.mp hj
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  simpa only [Set.preimage_singleton] using hf k (Int.ofNat_le.mp hjn)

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

/-- For nonnegative energies and a finite grade, each charge in shell `j` contributes
the rank of the oscillator piece of weight `n - j`. An infinite shell can occur only
when its oscillator piece vanishes, in which case `Set.ncard` also returns zero. -/
theorem finrank_chargeWeightPiece_eq_sum [Nontrivial R] (b : Module.Basis ι R H)
    {q : Λ → ℤ} (hq : ∀ x, 0 ≤ q x) (n : ℕ) [Finite (ChargeGradeLabel ι q n)] :
    Module.finrank R (b.chargeWeightPiece q n) = ∑ j : Fin (n + 1),
      {x | q x = j.val}.ncard * Module.finrank R (weightPiece b (n - j.val)) := by
  rw [finrank_chargeWeightPiece, natCard_chargeGradeLabel_eq_sum_mul ι hq]
  simp only [finrank_weightPiece, Set.coe_ofPred]

end Module.Basis
