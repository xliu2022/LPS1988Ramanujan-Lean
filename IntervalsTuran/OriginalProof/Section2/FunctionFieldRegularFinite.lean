/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldFunctionSpace
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldRegularComparison

/-! # Finite dimensionality of the actual regular differential space

The canonical function-space comparison transports the proved finite
dimensionality to the original native regular differential submodule. This
concludes finite dimensionality without assuming Riemann--Roch, a genus
formula, or a finite model for the regular differential space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldRegularFinite

open AlgebraicCurve LevelNFunctionField FunctionFieldDifferentials KaehlerDifferential
open FunctionFieldRegularComparison
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve
open scoped FunctionFieldDifferentialCoordinates FunctionFieldCanonicalDivisors
open scoped FunctionFieldFunctionSpace

variable (N : ℕ) [NeZero N]

theorem finite_regularDifferentials :
    Module.Finite ℂ (regularDifferentials ℂ (FunctionField N)) :=
  Module.Finite.equiv (lSpaceCanonicalEquivRegular N (D_j_ne_zero N))

scoped instance regularFinite : Module.Finite ℂ (regularDifferentials ℂ (FunctionField N)) :=
  finite_regularDifferentials N

theorem finrank_regular_eq_ell {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0) :
    Module.finrank ℂ (regularDifferentials ℂ (FunctionField N)) =
      ell (canonicalDivisorOf hω) :=
  (finrank_lSpaceCanonical_eq N hω).symm

theorem finrank_regular_le_canonical_degree_add_one {ω : Ω[FunctionField N⁄ℂ]}
    (hω : ω ≠ 0) (hD : 0 ≤ Divisor.degree (canonicalDivisorOf hω)) :
    (Module.finrank ℂ (regularDifferentials ℂ (FunctionField N)) : ℤ) ≤
      Divisor.degree (canonicalDivisorOf hω) + 1 := by
  rw [finrank_regular_eq_ell N hω]
  exact FunctionFieldFunctionSpace.ell_le_degree_add_one N hD

end IntervalsTuran.OriginalProof.Section2.FunctionFieldRegularFinite
