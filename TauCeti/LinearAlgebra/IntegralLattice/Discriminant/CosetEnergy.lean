/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.CosetNorm
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.CosetShell

/-!
# Energy above the minimum in a discriminant class

The energy of a dual vector is half its squared norm. For a lattice with
`hP : L.IsPosSemidef`, the rational number `hP.minEnergy c` is the least energy in `c`.
In particular the zero class has minimum energy zero, since the zero vector is included.

When the lattice is also even, `hP.relativeEnergy hE x` measures the energy of a
representative `x` above that minimum as a natural number. Its fiber at `n` is the shell
of squared norm `2 * (hP.minEnergy c + n)`. Hence each fiber is finite in the positive
definite case. The minimum and the grading are invariant under lattice isometries.
-/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

namespace IsPosSemidef

/-- The least half-norm of a dual vector representing `c`. -/
noncomputable def minEnergy (hP : L.IsPosSemidef) (c : L.DiscriminantGroup) : ℚ :=
  (hP.exists_isLeast_form_self c).choose / 2

/-- A computation of the least norm in a class gives its minimum energy. -/
theorem minEnergy_eq_of_isLeast_form_self (hP : L.IsPosSemidef) {c : L.DiscriminantGroup}
    {r : ℚ} (hr : IsLeast {q : ℚ | ∃ x : L.dualCarrier,
      Submodule.Quotient.mk x = c ∧ L.form x x = q} r) :
    hP.minEnergy c = r / 2 := by
  rw [minEnergy, (hP.exists_isLeast_form_self c).choose_spec.unique hr]

/-- The minimum energy is attained and bounds the energy of each representative from below. -/
theorem isLeast_minEnergy (hP : L.IsPosSemidef) (c : L.DiscriminantGroup) :
    IsLeast (Set.range fun x : CosetRep c ↦ L.norm x.val / 2) (hP.minEnergy c) := by
  obtain ⟨r, hr⟩ := hP.exists_isLeast_form_self c
  rw [hP.minEnergy_eq_of_isLeast_form_self hr]
  obtain ⟨x, hx, rfl⟩ := hr.1
  refine ⟨⟨⟨x, hx⟩, by simp only [norm_apply]⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  simp only [L.norm_apply]
  exact div_le_div_of_nonneg_right (hr.2 ⟨y.val, y.property, rfl⟩) (by norm_num)

/-- The minimum energy of each class is nonnegative. -/
theorem minEnergy_nonneg (hP : L.IsPosSemidef) (c : L.DiscriminantGroup) :
    0 ≤ hP.minEnergy c := by
  obtain ⟨x, hx⟩ := (hP.isLeast_minEnergy c).1
  simp only [← hx, L.norm_apply]
  exact div_nonneg (L.isPosSemidef_iff.mp hP _) (by norm_num)

/-- The trivial class has minimum energy zero. -/
@[simp]
theorem minEnergy_zero (hP : L.IsPosSemidef) : hP.minEnergy 0 = 0 := by
  rw [hP.minEnergy_eq_of_isLeast_form_self hP.isLeast_form_self_zero, zero_div]

/-- The minimum energy lifts the discriminant quadratic value to the rationals. -/
theorem coe_minEnergy (hP : L.IsPosSemidef) (hE : L.IsEven) (c : L.DiscriminantGroup) :
    (hP.minEnergy c : AddCircle (1 : ℚ)) = L.discriminantQuadraticMap hE c := by
  obtain ⟨x, hx⟩ := (hP.isLeast_minEnergy c).1
  simp only [← hx, L.norm_apply]
  exact (L.discriminantQuadraticMap_mk hE x.val).symm.trans
    (congrArg (L.discriminantQuadraticMap hE) x.property)

/-- A representative attains the minimum energy precisely when it has least norm in its class. -/
theorem norm_div_two_eq_minEnergy_iff (hP : L.IsPosSemidef) {c : L.DiscriminantGroup}
    (x : CosetRep c) :
    L.norm x.val / 2 = hP.minEnergy c ↔ ∀ y : CosetRep c, L.norm x.val ≤ L.norm y.val := by
  have hm := hP.isLeast_minEnergy c
  constructor
  · intro hx y
    rw [← div_le_div_iff_of_pos_right (show (0 : ℚ) < 2 by norm_num), hx]
    exact hm.2 ⟨y, rfl⟩
  · intro hx
    refine IsLeast.unique ?_ hm
    refine ⟨⟨x, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact div_le_div_of_nonneg_right (hx y) (by norm_num)

/-! ## Natural grading of an even lattice -/

private theorem exists_relativeEnergy (hP : L.IsPosSemidef) (hE : L.IsEven)
    {c : L.DiscriminantGroup} (x : CosetRep c) :
    ∃ n : ℕ, L.norm x.val / 2 = hP.minEnergy c + n := by
  obtain ⟨z, hz⟩ := (hP.isLeast_minEnergy c).1
  have hzx := (hP.norm_div_two_eq_minEnergy_iff z).mp hz x
  simp only [← hz, L.norm_apply] at hzx ⊢
  exact (hE.existsUnique_form_self_div_two_eq_add_natCast_of_le
    (z.property.trans x.property.symm) hzx).exists

/-- The natural number of energy units above the minimum in the class of `x`. -/
noncomputable def relativeEnergy (hP : L.IsPosSemidef) (hE : L.IsEven)
    {c : L.DiscriminantGroup} (x : CosetRep c) : ℕ :=
  (hP.exists_relativeEnergy hE x).choose

/-- The energy splits into the class minimum and the relative energy. -/
theorem norm_div_two_eq_minEnergy_add_relativeEnergy (hP : L.IsPosSemidef) (hE : L.IsEven)
    {c : L.DiscriminantGroup} (x : CosetRep c) :
    L.norm x.val / 2 = hP.minEnergy c + hP.relativeEnergy hE x :=
  (hP.exists_relativeEnergy hE x).choose_spec

/-- Each relative energy picks out the shell with the corresponding absolute squared norm. -/
theorem relativeEnergy_eq_iff_mem_cosetShell (hP : L.IsPosSemidef) (hE : L.IsEven)
    {c : L.DiscriminantGroup} (x : CosetRep c) (n : ℕ) :
    hP.relativeEnergy hE x = n ↔ x ∈ cosetShell c (2 * (hP.minEnergy c + n)) := by
  rw [mem_cosetShell, mul_comm, ← div_eq_iff (show (2 : ℚ) ≠ 0 by norm_num),
    hP.norm_div_two_eq_minEnergy_add_relativeEnergy hE, add_right_inj, Nat.cast_inj]

/-- Relative energy zero characterizes all shortest representatives. -/
theorem relativeEnergy_eq_zero_iff (hP : L.IsPosSemidef) (hE : L.IsEven)
    {c : L.DiscriminantGroup} (x : CosetRep c) :
    hP.relativeEnergy hE x = 0 ↔ ∀ y : CosetRep c, L.norm x.val ≤ L.norm y.val := by
  rw [← hP.norm_div_two_eq_minEnergy_iff, hP.norm_div_two_eq_minEnergy_add_relativeEnergy hE,
    add_eq_left, Nat.cast_eq_zero]

end IsPosSemidef

namespace Isometry

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {M : IntegralLattice W}

/-- A lattice isometry preserves the minimum energy of each class. -/
theorem minEnergy_discriminantGroupEquiv (e : Isometry L M) (hP : L.IsPosSemidef)
    (c : L.DiscriminantGroup) :
    (e.isPosSemidef_iff.mp hP).minEnergy (e.discriminantGroupEquiv c) = hP.minEnergy c := by
  obtain ⟨r, hr⟩ := hP.exists_isLeast_form_self c
  rw [hP.minEnergy_eq_of_isLeast_form_self hr]
  exact (e.isPosSemidef_iff.mp hP).minEnergy_eq_of_isLeast_form_self
    ((e.isLeast_form_self_iff_of_discriminantGroupEquiv_eq rfl).mpr hr)

/-- Transport of representatives under a lattice isometry preserves relative energy. -/
theorem relativeEnergy_cosetRepEquiv (e : Isometry L M) (hP : L.IsPosSemidef) (hE : L.IsEven)
    {c : L.DiscriminantGroup} (x : CosetRep c) :
    (e.isPosSemidef_iff.mp hP).relativeEnergy (e.isEven_iff.mp hE) (e.cosetRepEquiv c x) =
      hP.relativeEnergy hE x := by
  rw [(e.isPosSemidef_iff.mp hP).relativeEnergy_eq_iff_mem_cosetShell,
    e.minEnergy_discriminantGroupEquiv hP, mem_cosetShell, e.coe_cosetRepEquiv_apply,
    e.coe_dualCarrierEquiv_apply, e.norm_apply, ← mem_cosetShell,
    ← hP.relativeEnergy_eq_iff_mem_cosetShell hE]

end Isometry

end TauCeti.IntegralLattice
