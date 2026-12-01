/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSHeckePeriodClosure
public import IntervalsTuran.OriginalProof.Section2.ActualPeriodTateComparison

/-!
# The remaining uniformization input in the LPS arithmetic bridge

An explicit injective map into the original period quotient, covering all
finite-order points and commuting with the actual Hecke action, supplies the
Tate comparison and its pointwise intertwining. The period lattice, its rank,
its Hecke action and its Tate comparison are all constructed internally.

Constructing this injection for the genuine Jacobian, and supplying the same
object's reduction, quadratic and purity data, remain explicit open inputs.
The abstract source group below is not declared to be a Jacobian.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.LPS

open QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups ModularForm UpperHalfPlane TensorProduct

/-- The actual period quotient turns torsion-covering Hecke-compatible
uniformization data into the remaining Tate input for the cusp bound. -/
theorem cuspHeckeEigenvalueBound_of_period_uniformization_and_reduction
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
    (u : M →+ ActualPeriodTateComparison.PeriodQuotient N)
    (hu : Function.Injective u)
    (htors : ∀ y, IsOfFinAddOrder y → y ∈ u.range)
    (hcomm : ∀ x, u (t x) = ActualPeriodTateComparison.quotientHeckeEnd N p hNp (u x)) :
    CuspHeckeEigenvalueBound N p hNp := by
  exact cuspHeckeEigenvalueBound_of_actual_hecke_periods_and_reduction
    N p r hN hNp hpr ρ f t d g hred hker P hP hkill hd hquad hpure
    (ActualPeriodTateComparison.comparisonOfInjective N r u hu htors)
    (ActualPeriodTateComparison.comparisonOfInjective_hecke N p hNp r u hu htors t hcomm)

local instance periodUniformizationDegreePrime : Fact (Nat.Prime 137) := ⟨by decide⟩

local instance periodUniformizationLevelNeZero (q : ℕ) [Fact q.Prime] :
    NeZero ((4 * q)^2) := ⟨localCuspLevel_ne_zero q⟩

/-- The same uniformization and arithmetic data reach the actual fixed-137 graph. -/
theorem cayley_spectral_and_generation_of_period_uniformization_and_reduction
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
    (u : M →+ ActualPeriodTateComparison.PeriodQuotient ((4*q)^2))
    (hu : Function.Injective u)
    (htors : ∀ y, IsOfFinAddOrder y → y ∈ u.range)
    (hcomm : ∀ x, u (t x) =
      ActualPeriodTateComparison.quotientHeckeEnd ((4*q)^2) 137
        (localCuspLevel_coprime q hq) (u x)) :
    (cayley q hq D).HasZeroSumBound (2 * Real.sqrt 137) ∧
      Subgroup.closure (generators q hq D : Set (PSL2 q)) = ⊤ := by
  exact cayley_spectral_and_generation_of_actual_hecke_periods_and_reduction
    q r hq hq4 D hpr ρ f t d g hred hker P hP hkill hd hquad hpure
    (ActualPeriodTateComparison.comparisonOfInjective ((4*q)^2) r u hu htors)
    (ActualPeriodTateComparison.comparisonOfInjective_hecke ((4*q)^2) 137
      (localCuspLevel_coprime q hq) r u hu htors t hcomm)

end IntervalsTuran.OriginalProof.Section2.LPS
