/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.CuspHeckeTateBridge
public import IntervalsTuran.OriginalProof.Section2.LPSHeckeCharacteristic
public import IntervalsTuran.OriginalProof.Section2.HeckePeriodLattice
public import IntervalsTuran.OriginalProof.Vendor.TianyiPeriodPolynomial.CharacteristicPolynomial

/-!
# An integral period lattice supplies the common Hecke polynomial

The cusp space and its Hecke operator below are the genuine LPS objects.
A full real lattice in the complex dual, stable under the dual Hecke
action, constructs the common monic integer polynomial. An equivariant
identification of the actual Tate module with its scalar extension
supplies both finite freeness and the squared characteristic polynomial.

Thus the final inputs are period-lattice and reduction/purity data on the
same operators. Neither the common polynomial nor finite freeness of Tate
is assumed. Constructing the modular-curve period lattice and the actual
geometric comparison remains a separate task.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.LPS

open QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups ModularForm UpperHalfPlane TensorProduct

local instance periodBridgeCuspFiniteDimensional (N : ℕ) [NeZero N] :
    FiniteDimensional ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2) :=
  lpsGamma0CuspFiniteDimensional N 2

/-- Real period-lattice data construct the common integer polynomial and
finite-free Tate realization inside the proof of the actual cusp bound. -/
theorem cuspHeckeEigenvalueBound_of_period_lattice_and_reduction
    (N p r : ℕ) [NeZero N] [Fact p.Prime] [Fact r.Prime]
    (hNp : p.Coprime N) (hpr : p ≠ r)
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
    (Λ : Submodule ℤ (Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)))
    {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
    (hli : LinearIndependent ℝ (fun i =>
      ((b i : Λ) : Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2))))
    (hsp : Submodule.span ℝ (Set.range fun i =>
      ((b i : Λ) : Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2))) = ⊤)
    (τ : Module.End ℤ Λ)
    (hτ : ∀ x : Λ,
      ((τ x : Λ) : Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) =
        (x : Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) ∘ₗ
          lpsCuspHeckeLinearMap N p hNp)
    (e : TateModule r M ≃ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] Λ)
    (he : ∀ x : TateModule r M,
      e (TateModule.rep r M (AddMonoid.End M) t x) =
        τ.baseChange ℤ_[r] (e x)) :
    CuspHeckeEigenvalueBound N p hNp := by
  let : Module.Finite ℤ Λ := Module.Finite.of_basis b
  let : Module.Free ℤ Λ := Module.Free.of_basis b
  obtain ⟨hfinite, hfree⟩ :=
    HeckePeriodLattice.tate_finite_and_free_of_period_lattice r b e
  let : Module.Finite ℤ_[r] (TateModule r M) := hfinite
  let : Module.Free ℤ_[r] (TateModule r M) := hfree
  obtain ⟨Q, hQ, hQC, hτQ⟩ :=
    Module.End.exists_monic_map_eq_charpoly_and_charpoly_eq_sq_of_span_real_dual_eq_top
      (lpsCuspHeckeLinearMap N p hNp) (cuspHecke_charpoly_map_conj N p hNp)
      Λ b hli hsp τ hτ
  have hTchar := HeckePeriodLattice.charpoly_tate_eq_map_of_period_lattice r b e
    (TateModule.rep r M (AddMonoid.End M) t) τ he
  rw [hτQ] at hTchar
  exact cuspHeckeEigenvalueBound_of_tate_reduction N p r hNp hpr
    ρ f t d g hred hker P Q hP hQ hkill hd hquad hTchar hQC.symm hpure

local instance periodBridgeDegreePrime : Fact (Nat.Prime 137) := ⟨by decide⟩

local instance periodBridgeThetaLevelNeZero (q : ℕ) [Fact q.Prime] : NeZero ((4 * q)^2) :=
  ⟨localCuspLevel_ne_zero q⟩

/-- The period-lattice formulation reaches the actual fixed-137 graph;
the common polynomial and finite-free Tate assumptions have been removed
from the public hypotheses. -/
theorem cayley_spectral_and_generation_of_period_lattice_and_reduction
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
    (Λ : Submodule ℤ
      (Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 ((4*q)^2)) 2)))
    {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
    (hli : LinearIndependent ℝ (fun i =>
      ((b i : Λ) : Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 ((4*q)^2)) 2))))
    (hsp : Submodule.span ℝ (Set.range fun i =>
      ((b i : Λ) : Module.Dual ℂ
        (CuspForm (CongruenceSubgroup.Gamma0 ((4*q)^2)) 2))) = ⊤)
    (τ : Module.End ℤ Λ)
    (hτ : ∀ x : Λ,
      ((τ x : Λ) : Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 ((4*q)^2)) 2)) =
        (x : Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 ((4*q)^2)) 2)) ∘ₗ
          lpsCuspHeckeLinearMap ((4*q)^2) 137 (localCuspLevel_coprime q hq))
    (e : TateModule r M ≃ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] Λ)
    (he : ∀ x : TateModule r M,
      e (TateModule.rep r M (AddMonoid.End M) t x) =
        τ.baseChange ℤ_[r] (e x)) :
    (cayley q hq D).HasZeroSumBound (2 * Real.sqrt 137) ∧
      Subgroup.closure (generators q hq D : Set (PSL2 q)) = ⊤ := by
  have hbound := cuspHeckeEigenvalueBound_of_period_lattice_and_reduction
    ((4*q)^2) 137 r (localCuspLevel_coprime q hq) hpr ρ f t d g hred hker
    P hP hkill hd hquad (by simpa only [Nat.cast_ofNat] using hpure)
    Λ b hli hsp τ hτ e he
  exact ⟨cayley_zeroSumBound_of_heckeEigenvalues q hq hq4 D hbound,
    cayley_generates_of_heckeEigenvalues q hq hq4 D hbound⟩

end IntervalsTuran.OriginalProof.Section2.LPS
