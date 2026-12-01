/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ActualCuspHeckePolynomial
public import IntervalsTuran.OriginalProof.Section2.LPSActualPeriodBridge

/-!
# The actual Hecke period action in the LPS arithmetic bridge

The dimension bound, original period basis and actual integral Hecke action
are now supplied by proved theorems. The remaining comparison is to this
specific action on the original lattice. The original Tate realization,
reduction, quadratic and purity inputs remain explicit: this module does
not assert they have been constructed on a genuine Jacobian.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.LPS

open QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups ModularForm UpperHalfPlane TensorProduct

/-- The actual Hecke period lattice removes the rank and stability data
from the remaining Tate-comparison and arithmetic hypotheses. -/
theorem cuspHeckeEigenvalueBound_of_actual_hecke_periods_and_reduction
    (N p r : ℕ) [NeZero N] [Fact p.Prime] [Fact r.Prime]
    (hN : 2 ≤ N) (hNp : p.Coprime N) (hpr : p ≠ r)
    {M A : Type} [AddCommGroup M] [AddCommGroup A]
    (ρ : M →+ A) (f t d : AddMonoid.End M) (g : AddMonoid.End A)
    (hred : ∀ x : M, ρ (f x) = g (ρ x))
    (hker : ∀ (m : ℕ), ¬ p ∣ m → ∀ x : M,
      (m : ℤ) • x = 0 → ρ x = 0 → x = 0)
    (P : Polynomial ℤ) (hP : P.Monic)
    (hkill : ∀ (n : ℕ) (y : A), ((r ^ n : ℕ) : ℤ) • y = 0 →
      (Polynomial.aeval g.toIntLinearMap P) y = 0)
    (hd : ∀ x : M, d x = x)
    (hquad : ∀ x : TateModule r M,
      TateModule.rep r M (AddMonoid.End M) d
          (TateModule.rep r M (AddMonoid.End M) f
            (TateModule.rep r M (AddMonoid.End M) f x)) -
        TateModule.rep r M (AddMonoid.End M) t
          (TateModule.rep r M (AddMonoid.End M) f x) + p • x = 0)
    (hpure : ∀ z : ℂ, (P.map (algebraMap ℤ ℂ)).IsRoot z →
      ‖z‖ = Real.sqrt (p : ℝ))
    (e : TateModule r M ≃ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] (ModularCurve.periodLatticeOf (CohCarrier.GammaH N ⊤)))
    (he : ∀ x : TateModule r M,
      e (TateModule.rep r M (AddMonoid.End M) t x) =
        (ActualHeckePeriodLattice.heckeEnd N p hNp).baseChange ℤ_[r] (e x)) :
    CuspHeckeEigenvalueBound N p hNp := by
  exact cuspHeckeEigenvalueBound_of_actual_period_lattice_and_reduction
    N p r hNp hpr ρ f t d g hred hker P hP hkill hd hquad hpure
    (PrincipalDimensionTheorem.parabolic_rank_bound_GammaH N hN ⊤)
    (ActualHeckePeriodLattice.heckeEnd N p hNp)
    (ActualHeckePeriodLattice.coe_heckeEnd_apply N p hNp) e he

local instance closedHeckePeriodDegreePrime : Fact (Nat.Prime 137) := ⟨by decide⟩

local instance closedHeckePeriodLevelNeZero (q : ℕ) [Fact q.Prime] :
    NeZero ((4 * q)^2) := ⟨localCuspLevel_ne_zero q⟩

/-- The actual fixed-137 graph now requires only the displayed same-action
Tate comparison and reduction/purity data, with no supplied period operator. -/
theorem cayley_spectral_and_generation_of_actual_hecke_periods_and_reduction
    (q r : ℕ) [Fact q.Prime] [Fact r.Prime]
    (hq : 137 < q) (hq4 : q % 4 = 1) (D : RootData q) (hpr : 137 ≠ r)
    {M A : Type} [AddCommGroup M] [AddCommGroup A]
    (ρ : M →+ A) (f t d : AddMonoid.End M) (g : AddMonoid.End A)
    (hred : ∀ x : M, ρ (f x) = g (ρ x))
    (hker : ∀ (m : ℕ), ¬ 137 ∣ m → ∀ x : M,
      (m : ℤ) • x = 0 → ρ x = 0 → x = 0)
    (P : Polynomial ℤ) (hP : P.Monic)
    (hkill : ∀ (n : ℕ) (y : A), ((r ^ n : ℕ) : ℤ) • y = 0 →
      (Polynomial.aeval g.toIntLinearMap P) y = 0)
    (hd : ∀ x : M, d x = x)
    (hquad : ∀ x : TateModule r M,
      TateModule.rep r M (AddMonoid.End M) d
          (TateModule.rep r M (AddMonoid.End M) f
            (TateModule.rep r M (AddMonoid.End M) f x)) -
        TateModule.rep r M (AddMonoid.End M) t
          (TateModule.rep r M (AddMonoid.End M) f x) + 137 • x = 0)
    (hpure : ∀ z : ℂ, (P.map (algebraMap ℤ ℂ)).IsRoot z →
      ‖z‖ = Real.sqrt 137)
    (e : TateModule r M ≃ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] (ModularCurve.periodLatticeOf (CohCarrier.GammaH ((4*q)^2) ⊤)))
    (he : ∀ x : TateModule r M,
      e (TateModule.rep r M (AddMonoid.End M) t x) =
        (ActualHeckePeriodLattice.heckeEnd ((4*q)^2) 137
          (localCuspLevel_coprime q hq)).baseChange ℤ_[r] (e x)) :
    (cayley q hq D).HasZeroSumBound (2 * Real.sqrt 137) ∧
      Subgroup.closure (generators q hq D : Set (PSL2 q)) = ⊤ := by
  have hlevel : 2 ≤ (4 * q) ^ 2 := by
    have hqpos := (Fact.out : q.Prime).pos
    nlinarith [sq_nonneg (4 * q)]
  exact cayley_spectral_and_generation_of_actual_period_lattice_and_reduction
    q r hq hq4 D hpr ρ f t d g hred hker P hP hkill hd hquad hpure
    (PrincipalDimensionTheorem.parabolic_rank_bound_GammaH ((4*q)^2) hlevel ⊤)
    (ActualHeckePeriodLattice.heckeEnd ((4*q)^2) 137 (localCuspLevel_coprime q hq))
    (ActualHeckePeriodLattice.coe_heckeEnd_apply ((4*q)^2) 137
      (localCuspLevel_coprime q hq)) e he

end IntervalsTuran.OriginalProof.Section2.LPS
