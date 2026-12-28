/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.Order.Filter.Basic

/-!
# Eventual vanishing on tensor products

For a family of additive maps, eventual vanishing on pure tensors implies eventual
vanishing on every tensor, uniformly in any auxiliary parameter. This applies to the
truncation of charged modes and to fields acting on either factor of a tensor product.

This generalizes the tensor induction in Leonardo Rastelli and jcguu95's
`VertexOperator.tensorModes_bddBelow` in `TauCeti.Algebra.Vertex.TensorProduct.Basic`.
See also Leonardo Rastelli's `isField_firstField` and `isField_secondField` in
`VOA/Core/TensorFieldLift.lean` in [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA),
revision b38cd3d8adb991088a070cd1621d0fb2a6f0eee3.
-/

public section

open Filter
open scoped TensorProduct

/-- If each pure tensor is eventually killed by all the maps indexed by `i` at once,
the same holds for each tensor. The filter event can depend on the tensor. -/
theorem TensorProduct.eventually_forall_apply_eq_zero_of_tmul
    {R M N P F α ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddZero P] [FunLike F (M ⊗[R] N) P]
    [AddHomClass F (M ⊗[R] N) P] {l : Filter α} (f : α → ι → F)
    (hpure : ∀ x y, ∀ᶠ a in l, ∀ i, f a i (x ⊗ₜ[R] y) = 0) (z : M ⊗[R] N) :
    ∀ᶠ a in l, ∀ i, f a i z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact hpure x y
  | add _ _ hx hy =>
    -- The pure zero tensor supplies preservation of zero on the same event.
    refine ((hx.and hy).and (hpure 0 0)).mono fun a ⟨⟨ha, hb⟩, hz⟩ i ↦ ?_
    have hzero := hz i
    rw [TensorProduct.zero_tmul] at hzero
    rw [map_add, ha i, hb i, ← hzero, ← map_add, zero_add]
