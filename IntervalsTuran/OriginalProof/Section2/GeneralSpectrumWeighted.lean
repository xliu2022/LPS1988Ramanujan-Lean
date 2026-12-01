module

public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumQuotientCount
public import IntervalsTuran.OriginalProof.Section2.LPSHeckeReducedTrace
public import IntervalsTuran.OriginalProof.Section2.HeckeSpectralBridge
public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSQuaternionFactorization
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! Formula (4.14) for the actual labelled adjacency operator on either projective group. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped MatrixGroups BigOperators
namespace IntervalsTuran.OriginalProof.Section2.LabelledHecke
open QEC.Coding.TannerLiftedProduct
open LPS.Nonbacktracking (rightAction)
variable {p : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]

def realGeneratorSum (a : ProjectiveQuotient p G) : MonoidAlgebra ℝ G :=
  ∑ t : LPSGeneratorIndex p, MonoidAlgebra.single (a.label t) 1

/-- Right Cayley adjacency, counting all p+1 directions even if some have the same image. -/
def adjacency (a : ProjectiveQuotient p G) : Module.End ℝ (EuclideanSpace ℝ G) :=
  rightAction (realGeneratorSum a)

@[simp] theorem adjacency_apply (a : ProjectiveQuotient p G) (f : EuclideanSpace ℝ G) (x : G) :
    adjacency a f x = ∑ t : LPSGeneratorIndex p, f (x * a.label t) := by
  classical
  simp [adjacency,realGeneratorSum]

theorem adjacency_symmetric (a : ProjectiveQuotient p G) : (adjacency a).IsSymmetric := by
  intro f g
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, adjacency_apply]
  have hshift (s : G) : ∑ u, g u * f (u*s) = ∑ u, g (u*s⁻¹) * f u := by
    simpa only [Equiv.coe_mulRight, mul_assoc, mul_inv_cancel, mul_one] using
      Equiv.sum_comp (Equiv.mulRight s) (fun u => g (u*s⁻¹) * f u)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun u t => g (u * a.label t) * f u)]
  simp_rw [hshift]
  simpa only [a.conjugate] using Equiv.sum_comp (lpsGeneratorConjEquiv a.degreePrime.pos)
    (fun t => ∑ u, g (u*a.label t) * f u)

@[simp] theorem generator_card (a : ProjectiveQuotient p G) : Fintype.card (LPSGeneratorIndex p) = p+1 := by
  rw [Fintype.card_coe]
  exact card_lpsQuaternionShell_eq_prime_add_one a.degreePrime a.degreeModFour

/-- An explicit sign or constant eigenfunction, kept also when labels collide. -/
theorem sign_eigenvalue (a : ProjectiveQuotient p G) (χ : G →* ℝ) (ε : ℝ)
    (hχ : ∀ t, χ (a.label t) = ε) :
    Module.End.HasEigenvalue (adjacency a) (((p+1 : ℕ) : ℝ)*ε) := by
  classical
  let v := WithLp.toLp 2 (fun u => χ u)
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  constructor
  · apply Module.End.mem_eigenspace_iff.mpr
    ext u
    rw [adjacency_apply]
    change (∑ t : LPSGeneratorIndex p, χ (u * a.label t)) = _ * χ u
    simp only [map_mul,hχ,Finset.sum_const,Finset.card_univ,generator_card a,nsmul_eq_mul]
    ring
  · intro h
    have h₁ := congrArg (fun z : EuclideanSpace ℝ G => z 1) h
    simpa [v] using h₁

private def realHeckeElement (a : ProjectiveQuotient p G) (n : ℕ) :
    MonoidAlgebra ℝ G :=
  Polynomial.aeval (realGeneratorSum a) (Hecke.polynomial p n)

private theorem map_realHeckeElement (a : ProjectiveQuotient p G) (n : ℕ) :
    MonoidAlgebra.mapRingHom _ Complex.ofRealHom (realHeckeElement a n) =
      cayleyHeckeElement a.label (p:ℂ) n := by
  classical
  let φ := MonoidAlgebra.mapRingHom G Complex.ofRealHom
  have hgen : φ (realGeneratorSum a) = cayleyGeneratorSum (a.label) := by
    simp [φ, realGeneratorSum, cayleyGeneratorSum]
  have hnat : φ (algebraMap ℝ (MonoidAlgebra ℝ G) (p : ℝ)) =
      algebraMap ℂ (MonoidAlgebra ℂ G) (p : ℂ) := by simp
  change φ _ = _
  induction n using Nat.twoStepInduction with
  | zero => simp [realHeckeElement, Hecke.polynomial]
  | one => simpa [realHeckeElement, Hecke.polynomial] using hgen
  | more n h₀ h₁ =>
    have hR : realHeckeElement a (n+2) =
        realGeneratorSum a * realHeckeElement a (n+1) -
        algebraMap ℝ _ (p : ℝ) * realHeckeElement a n := by
      simp [realHeckeElement, Hecke.polynomial, lpsHeckePolynomial_add_two]
    have hC : cayleyHeckeElement a.label (p:ℂ) (n+2) =
        cayleyGeneratorSum (a.label) * cayleyHeckeElement a.label (p:ℂ) (n+1) -
        algebraMap ℂ _ (p : ℂ) * cayleyHeckeElement a.label (p:ℂ) n := by
      unfold cayleyHeckeElement
      let S := cayleyGeneratorSum (a.label)
      change Polynomial.aeval S (lpsHeckePolynomial ℂ (p : ℂ) (n+2)) =
        S * (Polynomial.aeval S (lpsHeckePolynomial ℂ (p : ℂ) (n+1))) -
        _ * (Polynomial.aeval S (lpsHeckePolynomial ℂ (p : ℂ) n))
      rw [lpsHeckePolynomial_add_two, map_sub, map_mul, map_mul,
        Polynomial.aeval_X, Polynomial.aeval_C]
    rw [hR, hC, map_sub, map_mul, map_mul, h₀, h₁, hnat, hgen]

/-- The uncentered trace is one half the group order times the number
of representations by x₀²+4q²(x₁²+x₂²+x₃²). -/
theorem trace_hecke_eq_theta (a : ProjectiveQuotient p G) (n : ℕ) :
    LinearMap.trace ℝ _ (Polynomial.aeval (adjacency a) (Hecke.polynomial p n)) =
      (Fintype.card G : ℝ) / 2 * (PowerSeries.coeff (p^n) (lpsTraceThetaSeries a.q) : ℕ) := by
  have hact : rightAction (realHeckeElement a n) =
      Polynomial.aeval (adjacency a) (Hecke.polynomial p n) := by
    rw [realHeckeElement, ← Polynomial.aeval_algHom_apply]
    rfl
  rw [← hact]
  rw [LPS.Nonbacktracking.trace_rightAction]
  have h := theta_eq_twice_heckeCoeff a n
  rw [← map_realHeckeElement, MonoidAlgebra.coeff_mapRingHom] at h
  change (((PowerSeries.coeff (p^n) (lpsTraceThetaSeries a.q) : ℕ) : ℂ)) =
    2 * (((realHeckeElement a n).coeff 1 : ℝ) : ℂ) at h
  have hreal := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, zero_mul, sub_zero] at hreal
  change (Fintype.card G : ℝ) * _ =
    (Fintype.card G : ℝ) / 2 * _
  rw [hreal]
  ring

end IntervalsTuran.OriginalProof.Section2.LabelledHecke
#print axioms IntervalsTuran.OriginalProof.Section2.LabelledHecke.trace_hecke_eq_theta
