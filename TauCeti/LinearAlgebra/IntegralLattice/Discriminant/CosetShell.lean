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
  on the norm, by translating into the original lattice.
* `cosetShellZeroEquiv` identifies the shells in the trivial class with `vectorsOfNorm`.
* `Isometry.cosetShellEquiv` transports individual shells along lattice isometries.

The equivalences also apply to infinite shells, where both natural cardinalities are zero.
-/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

/-- Dual vectors representing the discriminant class `c`. -/
abbrev CosetRep (c : L.DiscriminantGroup) :=
  {x : L.dualCarrier // Submodule.Quotient.mk x = c}

/-- The representatives of `c` of squared norm `r`. -/
def cosetShell (c : L.DiscriminantGroup) (r : ℚ) : Set (CosetRep c) :=
  {x | L.norm x.val = r}

/-- Membership in a coset shell is the prescribed norm condition. -/
@[simp]
theorem mem_cosetShell {c : L.DiscriminantGroup} {r : ℚ} {x : CosetRep c} :
    x ∈ cosetShell c r ↔ L.norm x.val = r := Iff.rfl

/-- In a positive definite lattice only finitely many representatives of a fixed class have
norm at most `C`. Subtracting a fixed representative `z` puts them in the original lattice,
with norm at most `2 * (C + L.norm z)` by the parallelogram identity. -/
theorem IsPosDef.finite_setOf_norm_le_cosetRep (hL : L.IsPosDef) (c : L.DiscriminantGroup)
    (C : ℚ) : {x : CosetRep c | L.norm x.val ≤ C}.Finite := by
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective L.carrierInDual c
  let f (x : CosetRep c) : L :=
    ⟨(x.val : V) - z, (L.discriminantGroup_mk_eq_iff x.val z).mp (x.property.trans hz.symm)⟩
  refine Set.Finite.of_injOn (f := f) ?_ ?_ (hL.finite_setOf_norm_le (2 * (C + L.norm z)))
  · intro x hx
    change L.norm x.val ≤ C at hx
    change L.norm ((x.val : V) - z) ≤ _
    have h : 0 ≤ L.norm ((x.val : V) + z) := by
      rw [L.norm_apply]
      exact L.isPosSemidef_iff.mp hL.isPosSemidef _
    rw [L.norm_add] at h
    rw [L.norm_sub]
    linarith
  · intro x _ y _ h
    have hxy : (x.val : V) - z = (y.val : V) - z := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (sub_left_inj.mp hxy))

/-- Every norm shell in a discriminant class of a positive definite lattice is finite. -/
theorem IsPosDef.finite_cosetShell (hL : L.IsPosDef) (c : L.DiscriminantGroup) (r : ℚ) :
    (cosetShell c r).Finite :=
  (hL.finite_setOf_norm_le_cosetRep c r).subset fun _ hx ↦ (mem_cosetShell.mp hx).le

/-! ## The trivial class -/

/-- Representatives of the zero discriminant class are exactly the original lattice vectors. -/
def cosetRepZeroEquiv (L : IntegralLattice V) : CosetRep (0 : L.DiscriminantGroup) ≃ L :=
  (Equiv.subtypeEquivRight (L.discriminantGroup_mk_eq_zero_iff)).trans
    (Submodule.submoduleOfEquivOfLe L.le_dualCarrier).toEquiv

/-- The identification of the zero class with the lattice preserves the ambient vector. -/
@[simp]
theorem coe_cosetRepZeroEquiv_apply (L : IntegralLattice V)
    (x : CosetRep (0 : L.DiscriminantGroup)) :
    (L.cosetRepZeroEquiv x : V) = x.val := (rfl)

/-- The norm shell of the zero class identifies with the ordinary lattice shell. -/
def cosetShellZeroEquiv (L : IntegralLattice V) (r : ℚ) :
    cosetShell (0 : L.DiscriminantGroup) r ≃ L.vectorsOfNorm r :=
  L.cosetRepZeroEquiv.subtypeEquiv fun _ ↦ by
    rw [mem_cosetShell, mem_vectorsOfNorm, coe_cosetRepZeroEquiv_apply]

/-- The shell equivalence for the trivial class acts by `cosetRepZeroEquiv`. -/
@[simp]
theorem coe_cosetShellZeroEquiv_apply (L : IntegralLattice V) (r : ℚ)
    (x : cosetShell (0 : L.DiscriminantGroup) r) :
    (L.cosetShellZeroEquiv r x : L) = L.cosetRepZeroEquiv x.val := (rfl)

/-- Counting representatives of norm `r` in the zero class recovers the representation number. -/
@[simp]
theorem ncard_cosetShell_zero_left (L : IntegralLattice V) (r : ℚ) :
    (cosetShell (0 : L.DiscriminantGroup) r).ncard = L.representationNumber r := by
  rw [representationNumber_def]
  exact Set.ncard_congr' (L.cosetShellZeroEquiv r)

/-! ## Transport along isometries -/

namespace Isometry

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {M : IntegralLattice W}

/-- Restriction of the dual-carrier equivalence to representatives of one class. -/
def cosetRepEquiv (e : Isometry L M) (c : L.DiscriminantGroup) :
    CosetRep c ≃ CosetRep (e.discriminantGroupEquiv c) :=
  e.dualCarrierEquiv.toEquiv.subtypeEquiv fun x ↦ by
    change Submodule.Quotient.mk x = c ↔
      Submodule.Quotient.mk (e.dualCarrierEquiv x) = e.discriminantGroupEquiv c
    rw [← e.discriminantGroupEquiv_mk, e.discriminantGroupEquiv.injective.eq_iff]

/-- On dual vectors the class equivalence acts by the dual-carrier equivalence. -/
@[simp]
theorem coe_cosetRepEquiv_apply (e : Isometry L M) (c : L.DiscriminantGroup) (x : CosetRep c) :
    (e.cosetRepEquiv c x).val = e.dualCarrierEquiv x.val := (rfl)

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
    (e.cosetShellEquiv c r x).val = e.cosetRepEquiv c x.val := (rfl)

/-- Corresponding classes of isometric lattices have the same shell counts. -/
@[simp]
theorem ncard_cosetShell_discriminantGroupEquiv (e : Isometry L M)
    (c : L.DiscriminantGroup) (r : ℚ) :
    (cosetShell (e.discriminantGroupEquiv c) r).ncard = (cosetShell c r).ncard :=
  Set.ncard_congr' (e.cosetShellEquiv c r).symm

end Isometry

end TauCeti.IntegralLattice
