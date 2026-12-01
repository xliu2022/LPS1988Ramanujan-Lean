module

public import IntervalsTuran.OriginalProof.Section2.GeneralLPSCayleyGraph
public import IntervalsTuran.OriginalProof.Section2.LPSHeckeReducedTrace
public import IntervalsTuran.OriginalProof.Section2.HeckeSpectralBridge
public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSQuaternionFactorization
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! Formula (4.14) on the actual real adjacency operator of the residue branch. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped MatrixGroups BigOperators
namespace IntervalsTuran.OriginalProof.Section2.GeneralLPS
open QEC.Coding.TannerLiftedProduct
open LPS.Nonbacktracking (rightAction)
variable {p : ℕ}

private def realGeneratorSum (a : LPSResiduePrime p) : MonoidAlgebra ℝ PSL(2,ZMod a.q) :=
  ∑ t : LPSGeneratorIndex p, MonoidAlgebra.single (lpsQuaternionLabel a t) 1

private theorem realGeneratorSum_action (a : LPSResiduePrime p) :
    rightAction (realGeneratorSum a) = (cayley a).adjacencyLinear := by
  classical
  ext f u
  change rightAction (realGeneratorSum a) f u = ∑ s ∈ lpsQuaternionGeneratorsPSL a, f (u * s)
  calc
    _ = ∑ t : LPSGeneratorIndex p, f (u * lpsQuaternionLabel a t) := by
      simp [realGeneratorSum]
    _ = _ := by
      let S := Finset.univ.image (lpsQuaternionLabel a)
      have himage : S = lpsQuaternionGeneratorsPSL a := by
        ext s
        rw [← image_lpsQuaternionLabel]
        simp only [S, Finset.mem_image]
      rw [← himage]
      exact (Finset.sum_image (f := fun s => f (u*s))
        (fun x _ y _ h => lpsQuaternionLabel_injective a h)).symm

private def realHeckeElement (a : LPSResiduePrime p) (n : ℕ) :
    MonoidAlgebra ℝ PSL(2,ZMod a.q) :=
  Polynomial.aeval (realGeneratorSum a) (Hecke.polynomial p n)

private theorem map_realHeckeElement (a : LPSResiduePrime p) (n : ℕ) :
    MonoidAlgebra.mapRingHom _ Complex.ofRealHom (realHeckeElement a n) =
      lpsFiniteHeckeElement a n := by
  classical
  let φ := MonoidAlgebra.mapRingHom PSL(2,ZMod a.q) Complex.ofRealHom
  have hgen : φ (realGeneratorSum a) = cayleyGeneratorSum (lpsQuaternionLabel a) := by
    simp [φ, realGeneratorSum, cayleyGeneratorSum]
  have hnat : φ (algebraMap ℝ (MonoidAlgebra ℝ PSL(2,ZMod a.q)) (p : ℝ)) =
      algebraMap ℂ (MonoidAlgebra ℂ PSL(2,ZMod a.q)) (p : ℂ) := by simp
  change φ _ = _
  induction n using Nat.twoStepInduction with
  | zero => simp [realHeckeElement, Hecke.polynomial]
  | one => simpa [realHeckeElement, Hecke.polynomial] using hgen
  | more n h₀ h₁ =>
    have hR : realHeckeElement a (n+2) =
        realGeneratorSum a * realHeckeElement a (n+1) -
        algebraMap ℝ _ (p : ℝ) * realHeckeElement a n := by
      simp [realHeckeElement, Hecke.polynomial, lpsHeckePolynomial_add_two]
    have hC : lpsFiniteHeckeElement a (n+2) =
        cayleyGeneratorSum (lpsQuaternionLabel a) * lpsFiniteHeckeElement a (n+1) -
        algebraMap ℂ _ (p : ℂ) * lpsFiniteHeckeElement a n := by
      unfold lpsFiniteHeckeElement cayleyHeckeElement
      let S := cayleyGeneratorSum (lpsQuaternionLabel a)
      change Polynomial.aeval S (lpsHeckePolynomial ℂ (p : ℂ) (n+2)) =
        S * (Polynomial.aeval S (lpsHeckePolynomial ℂ (p : ℂ) (n+1))) -
        _ * (Polynomial.aeval S (lpsHeckePolynomial ℂ (p : ℂ) n))
      rw [lpsHeckePolynomial_add_two, map_sub, map_mul, map_mul,
        Polynomial.aeval_X, Polynomial.aeval_C]
    rw [hR, hC, map_sub, map_mul, map_mul, h₀, h₁, hnat, hgen]

/-- The uncentered trace is one half the group order times the number
of representations by x₀²+4q²(x₁²+x₂²+x₃²). -/
theorem trace_hecke_eq_theta (a : LPSResiduePrime p) (n : ℕ) :
    LinearMap.trace ℝ _ (Polynomial.aeval (cayley a).adjacencyLinear (Hecke.polynomial p n)) =
      ((cayley a).order : ℝ) / 2 * (PowerSeries.coeff (p^n) (lpsTraceThetaSeries a.q) : ℕ) := by
  have hact : rightAction (realHeckeElement a n) =
      Polynomial.aeval (cayley a).adjacencyLinear (Hecke.polynomial p n) := by
    rw [realHeckeElement, ← Polynomial.aeval_algHom_apply, realGeneratorSum_action]
    rfl
  rw [← hact]
  change (LinearMap.trace ℝ (EuclideanSpace ℝ PSL(2,ZMod a.q))) (rightAction (realHeckeElement a n)) = _
  rw [LPS.Nonbacktracking.trace_rightAction]
  have h := coeff_lpsTraceThetaSeries_prime_pow_eq_two_mul_heckeCoeff a n
  rw [← map_realHeckeElement, MonoidAlgebra.coeff_mapRingHom] at h
  change (((PowerSeries.coeff (p^n) (lpsTraceThetaSeries a.q) : ℕ) : ℂ)) =
    2 * (((realHeckeElement a n).coeff 1 : ℝ) : ℂ) at h
  have hreal := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, zero_mul, sub_zero] at hreal
  change (Fintype.card PSL(2,ZMod a.q) : ℝ) * _ =
    (Fintype.card PSL(2,ZMod a.q) : ℝ) / 2 * _
  rw [hreal]
  ring

/-- Subtraction of the constant eigenfunction, before using any connectivity assumption. -/
theorem zeroSumHeckeTrace_eq_theta (a : LPSResiduePrime p) (n : ℕ) :
    (cayley a).zeroSumHeckeTrace p n =
      ((cayley a).order : ℝ) / 2 * (PowerSeries.coeff (p^n) (lpsTraceThetaSeries a.q) : ℕ)
        - ∑ i ∈ Finset.range (n + 1), (p : ℝ)^i := by
  rw [Spectral.FiniteCayley.zeroSumHeckeTrace_eq_full_sub, trace_hecke_eq_theta, cayley_valency]
  simp only [Nat.cast_add, Nat.cast_one, Hecke.polynomial,
    lpsHeckePolynomial_eval_add_one_eq_geomSum]

end IntervalsTuran.OriginalProof.Section2.GeneralLPS

#print axioms IntervalsTuran.OriginalProof.Section2.GeneralLPS.zeroSumHeckeTrace_eq_theta
