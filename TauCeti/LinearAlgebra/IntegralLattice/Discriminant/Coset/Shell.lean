/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Group
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber

/-!
# Norm shells in a discriminant class

For a class `c` in the quotient of the dual carrier by the lattice, `CosetRep c` is the type of
all representatives of `c`. The shell `cosetShell c r` consists of those representatives of
squared norm `r`. Keeping the class in the type makes the shells subsets of a common space
as `r` varies.

* `IsPosDef.finite_setOf_norm_le_cosetRep` gives finiteness under a rational upper bound
  on the norm in a positive definite lattice. `IsNegDef.finite_setOf_le_norm_cosetRep`
  gives finiteness under a lower bound in a negative definite lattice.
* `finite_cosetShell` gives finiteness of individual shells for either sign.
* `cosetShellZeroEquiv` identifies the shells in the trivial class with `vectorsOfNorm`.
* `Isometry.cosetShellEquiv` transports individual shells along lattice isometries.

The equivalences also apply to infinite shells, where both natural cardinalities are zero.
-/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

/-- The representatives of `c` of squared norm `r`. -/
def cosetShell (c : L.DiscriminantGroup) (r : ℚ) : Set (CosetRep c) :=
  {x | L.norm x.val = r}

/-- A coset shell is the set of representatives at the prescribed squared norm. -/
theorem cosetShell_def (c : L.DiscriminantGroup) (r : ℚ) :
    cosetShell c r = {x : CosetRep c | L.norm x.val = r} := (rfl)

/-- Membership in a coset shell is the prescribed norm condition. -/
@[simp]
theorem mem_cosetShell {c : L.DiscriminantGroup} {r : ℚ} {x : CosetRep c} :
    x ∈ cosetShell c r ↔ L.norm x.val = r := Iff.rfl

-- Translate a norm condition on representatives to a finite norm condition on the lattice.
private theorem finite_setOf_cosetRep (z : L.dualCarrier) (P Q : ℚ → Prop)
    (hQ : {y : L | Q (L.norm y)}.Finite)
    (hsub : ∀ x : CosetRep (Submodule.Quotient.mk z : L.DiscriminantGroup),
      P (L.norm x.val) → Q (L.norm ((x.val : V) - z))) :
    {x : CosetRep (Submodule.Quotient.mk z : L.DiscriminantGroup) | P (L.norm x.val)}.Finite := by
  let q := L.carrierInDual.mkQ.toAddMonoidHom
  have hq (x : L.dualCarrier) : q x = Submodule.Quotient.mk x := by
    simp only [q, LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply]
  let toFiber : CosetRep (Submodule.Quotient.mk z : L.DiscriminantGroup) ≃ q ⁻¹' {q z} :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff, hq x, hq z]
  let fromFiber : (q ⁻¹' {q 0}) ≃ CosetRep (0 : L.DiscriminantGroup) :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff, map_zero, hq x]
  let e := (toFiber.trans (q.fiberEquiv z 0)).trans fromFiber
  refine Set.Finite.of_injOn (f := e.trans L.cosetRepZeroEquiv) ?_
    (e.trans L.cosetRepZeroEquiv).injective.injOn hQ
  intro x hx
  have he : (e x).val = x.val - z := by
    simp only [e, toFiber, fromFiber, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
      AddMonoidHom.fiberEquiv_apply, zero_add, neg_add_eq_sub]
  rw [Set.mem_ofPred_eq, Equiv.trans_apply, L.coe_cosetRepZeroEquiv_apply, he,
    Submodule.coe_sub]
  exact hsub x (Set.mem_ofPred_eq.mp hx)

-- The same parallelogram identity controls the translates for both signs of the form.
private theorem norm_sub_eq_two_mul_sub_norm_add (L : IntegralLattice V) (x z : V) :
    L.norm (x - z) = 2 * (L.norm x + L.norm z) - L.norm (x + z) := by
  rw [L.norm_sub, L.norm_add]
  ring

/-- In a positive definite lattice only finitely many representatives of a fixed class have
norm at most `C`. -/
theorem IsPosDef.finite_setOf_norm_le_cosetRep (hL : L.IsPosDef) (c : L.DiscriminantGroup)
    (C : ℚ) : {x : CosetRep c | L.norm x.val ≤ C}.Finite := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective L.carrierInDual c
  -- The parallelogram identity bounds the norm of the translate by `2 * (C + L.norm z)`.
  refine finite_setOf_cosetRep z (· ≤ C) (· ≤ 2 * (C + L.norm z))
    (hL.finite_setOf_norm_le _) fun x hx ↦ ?_
  have h : 0 ≤ L.norm ((x.val : V) + z) := by
    rw [L.norm_apply]
    exact L.isPosSemidef_iff.mp hL.isPosSemidef _
  rw [L.norm_sub_eq_two_mul_sub_norm_add]
  linarith only [h, hx]

/-- In a negative definite lattice only finitely many representatives of a fixed class have
norm at least `C`. -/
theorem IsNegDef.finite_setOf_le_norm_cosetRep (hL : L.IsNegDef) (c : L.DiscriminantGroup)
    (C : ℚ) : {x : CosetRep c | C ≤ L.norm x.val}.Finite := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective L.carrierInDual c
  refine finite_setOf_cosetRep z (C ≤ ·) (2 * (C + L.norm z) ≤ ·)
    (hL.finite_setOf_le_norm _) fun x hx ↦ ?_
  have h : L.norm ((x.val : V) + z) ≤ 0 := by
    rw [L.norm_apply]
    exact L.isNegSemidef_iff.mp (L.isNegDef_iff_isNegSemidef_and_nondegenerate.mp hL).1 _
  rw [L.norm_sub_eq_two_mul_sub_norm_add]
  linarith only [h, hx]

/-- Every norm shell in a discriminant class of a definite lattice is finite. -/
theorem finite_cosetShell (hL : L.IsPosDef ∨ L.IsNegDef) (c : L.DiscriminantGroup) (r : ℚ) :
    (cosetShell c r).Finite := by
  rcases hL with hL | hL
  · exact (hL.finite_setOf_norm_le_cosetRep c r).subset fun _ hx ↦ (mem_cosetShell.mp hx).le
  · exact (hL.finite_setOf_le_norm_cosetRep c r).subset fun _ hx ↦ (mem_cosetShell.mp hx).ge

/-! ## The trivial class -/

/-- The norm shell of the zero class identifies with the ordinary lattice shell. -/
def cosetShellZeroEquiv (L : IntegralLattice V) (r : ℚ) :
    cosetShell (0 : L.DiscriminantGroup) r ≃ L.vectorsOfNorm r :=
  L.cosetRepZeroEquiv.subtypeEquiv fun _ ↦ by
    rw [mem_cosetShell, mem_vectorsOfNorm, coe_cosetRepZeroEquiv_apply]

/-- The shell equivalence for the trivial class acts by `cosetRepZeroEquiv`. -/
@[simp]
theorem coe_cosetShellZeroEquiv_apply (L : IntegralLattice V) (r : ℚ)
    (x : cosetShell (0 : L.DiscriminantGroup) r) :
    (L.cosetShellZeroEquiv r x : L) = L.cosetRepZeroEquiv x.val := by
  simp only [cosetShellZeroEquiv, Equiv.coe_subtypeEquiv_eq_map, Subtype.map]

/-- The inverse equivalence sends a lattice vector to the same vector in the trivial class. -/
@[simp]
theorem coe_cosetShellZeroEquiv_symm_apply (L : IntegralLattice V) (r : ℚ)
    (x : L.vectorsOfNorm r) :
    ((L.cosetShellZeroEquiv r).symm x).val = L.cosetRepZeroEquiv.symm x.val := by
  simp only [cosetShellZeroEquiv, Equiv.subtypeEquiv_symm, Equiv.coe_subtypeEquiv_eq_map,
    Subtype.map]

/-- Counting representatives of norm `r` in the zero class recovers the representation number.
Both sides use `Set.ncard`, which is zero on infinite shells. -/
@[simp]
theorem ncard_cosetShell_zero_left (L : IntegralLattice V) (r : ℚ) :
    (cosetShell (0 : L.DiscriminantGroup) r).ncard = L.representationNumber r := by
  rw [representationNumber_def]
  exact Set.ncard_congr' (L.cosetShellZeroEquiv r)

/-! ## Transport along isometries -/

namespace Isometry

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {M : IntegralLattice W}

/-- An isometry matches shells of the same norm in corresponding discriminant classes. -/
def cosetShellEquiv (e : Isometry L M) (c : L.DiscriminantGroup) (r : ℚ) :
    cosetShell c r ≃ cosetShell (e.discriminantGroupEquiv c) r :=
  (e.cosetRepEquiv c).subtypeEquiv fun x ↦ by
    rw [mem_cosetShell, mem_cosetShell, coe_cosetRepEquiv_apply, coe_dualCarrierEquiv_apply,
      e.norm_apply]

/-- On representatives the shell equivalence acts by the class equivalence. -/
@[simp]
theorem coe_cosetShellEquiv_apply (e : Isometry L M) (c : L.DiscriminantGroup) (r : ℚ)
    (x : cosetShell c r) :
    (e.cosetShellEquiv c r x).val = e.cosetRepEquiv c x.val := by
  simp only [cosetShellEquiv, Equiv.coe_subtypeEquiv_eq_map, Subtype.map]

/-- On representatives the inverse shell equivalence acts by the inverse class equivalence. -/
@[simp]
theorem coe_cosetShellEquiv_symm_apply (e : Isometry L M) (c : L.DiscriminantGroup) (r : ℚ)
    (y : cosetShell (e.discriminantGroupEquiv c) r) :
    ((e.cosetShellEquiv c r).symm y).val = (e.cosetRepEquiv c).symm y.val := by
  simp only [cosetShellEquiv, Equiv.subtypeEquiv_symm, Equiv.coe_subtypeEquiv_eq_map, Subtype.map]

/-- Corresponding classes of isometric lattices have the same shell counts.
Both sides use `Set.ncard`, which is zero on infinite shells. -/
@[simp]
theorem ncard_cosetShell_discriminantGroupEquiv (e : Isometry L M)
    (c : L.DiscriminantGroup) (r : ℚ) :
    (cosetShell (e.discriminantGroupEquiv c) r).ncard = (cosetShell c r).ncard :=
  Set.ncard_congr' (e.cosetShellEquiv c r).symm

end Isometry

end TauCeti.IntegralLattice
