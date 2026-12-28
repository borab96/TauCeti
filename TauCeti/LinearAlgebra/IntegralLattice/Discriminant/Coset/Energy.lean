/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Coset.Norm
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Coset.Shell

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
  have hs : (Set.range fun x : CosetRep c ↦ L.norm x.val) =
      {q : ℚ | ∃ x : L.dualCarrier, Submodule.Quotient.mk x = c ∧ L.form x x = q} := by
    ext q
    simp [Set.mem_range, CosetRep, Subtype.exists, L.norm_apply]
  have hm : Monotone (fun r : ℚ ↦ r / 2) :=
    fun _ _ h ↦ div_le_div_of_nonneg_right h (by norm_num)
  rw [hP.minEnergy_eq_of_isLeast_form_self hr,
    Set.range_comp' (fun r : ℚ ↦ r / 2) (fun x : CosetRep c ↦ L.norm x.val), hs]
  exact hm.map_isLeast hr

/-- The minimum energy of each class is nonnegative. -/
@[simp]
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
  rw [eq_comm, ← (hP.isLeast_minEnergy c).isLeast_iff_eq]
  simp [IsLeast, mem_lowerBounds, div_le_div_iff_of_pos_right (show (0 : ℚ) < 2 by norm_num)]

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
  rw [mem_cosetShell, ← Nat.cast_inj (R := ℚ)]
  have h := hP.norm_div_two_eq_minEnergy_add_relativeEnergy hE x
  constructor <;> intro heq <;> linarith only [h, heq]

/-- The fiber of relative energy at `n` is the corresponding shifted norm shell. -/
theorem setOf_relativeEnergy_eq_cosetShell (hP : L.IsPosSemidef) (hE : L.IsEven)
    (c : L.DiscriminantGroup) (n : ℕ) :
    {x : CosetRep c | hP.relativeEnergy hE x = n} = cosetShell c (2 * (hP.minEnergy c + n)) :=
  Set.ext fun x ↦ hP.relativeEnergy_eq_iff_mem_cosetShell hE x n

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
@[simp]
theorem minEnergy_discriminantGroupEquiv (e : Isometry L M) (hP : M.IsPosSemidef)
    (c : L.DiscriminantGroup) :
    hP.minEnergy (e.discriminantGroupEquiv c) = (e.isPosSemidef_iff.mpr hP).minEnergy c := by
  obtain ⟨r, hr⟩ := (e.isPosSemidef_iff.mpr hP).exists_isLeast_form_self c
  rw [(e.isPosSemidef_iff.mpr hP).minEnergy_eq_of_isLeast_form_self hr]
  exact hP.minEnergy_eq_of_isLeast_form_self
    ((e.isLeast_form_self_iff_of_discriminantGroupEquiv_eq rfl).mpr hr)

/-- Transport of representatives under a lattice isometry preserves relative energy. -/
@[simp]
theorem relativeEnergy_cosetRepEquiv (e : Isometry L M) (hP : M.IsPosSemidef) (hE : M.IsEven)
    {c : L.DiscriminantGroup} (x : CosetRep c) :
    hP.relativeEnergy hE (e.cosetRepEquiv c x) =
      (e.isPosSemidef_iff.mpr hP).relativeEnergy (e.isEven_iff.mpr hE) x := by
  rw [hP.relativeEnergy_eq_iff_mem_cosetShell, e.minEnergy_discriminantGroupEquiv]
  have hx := ((e.isPosSemidef_iff.mpr hP).relativeEnergy_eq_iff_mem_cosetShell
    (e.isEven_iff.mpr hE) x _).mp rfl
  simpa only [e.coe_cosetShellEquiv_apply] using (e.cosetShellEquiv c _ ⟨x, hx⟩).property

end Isometry

end TauCeti.IntegralLattice
