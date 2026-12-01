module
public import IntervalsTuran.OriginalProof.Section2.LPSPadicSplitting
public import IntervalsTuran.OriginalProof.Section2.QuaternionLambdaGroup

/-! The faithful p-adic projective representation of the arithmetic group Λ(2)
from the local splitting on pp. 263–264 of Lubotzky–Phillips–Sarnak. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups Quaternion
namespace IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ} [Fact p.Prime]

/-- Matrix (2.1), now over the actual local field at the degree prime. -/
def padicMatrix (i : ℚ_[p]) (hi : i^2 = -1) :
    LPSQuaternion →+* Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  (LPS.integerMatrixHom i hi).comp LPSQuaternion.ringEquivQuaternion.toRingHom

theorem det_padicMatrix (i : ℚ_[p]) (hi : i^2 = -1) (t : LPSQuaternion) :
    (padicMatrix i hi t).det = (t.norm : ℚ_[p]) := by
  exact (LPS.det_integerMatrixHom i hi _).trans (congrArg (fun k : ℤ => (k:ℚ_[p])) t.norm_eq_normSq.symm)

def padicGL (i : ℚ_[p]) (hi : i^2 = -1) :
    integralMonoid p →* GL (Fin 2) ℚ_[p] where
  toFun x := Matrix.GeneralLinearGroup.mk'' (padicMatrix i hi x.val) (by
    rw [det_padicMatrix, isUnit_iff_ne_zero]
    obtain ⟨k,hk⟩ := x.property.2
    rw [hk,Int.cast_pow,Int.cast_natCast]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  map_one' := Units.ext (map_one (padicMatrix i hi))
  map_mul' x y := Units.ext (map_mul (padicMatrix i hi) x.val y.val)

def padicPGL (i : ℚ_[p]) (hi : i^2 = -1) : integralMonoid p →* PGL(2,ℚ_[p]) :=
  Matrix.ProjGenLinGroup.mk.comp (padicGL i hi)

/-- A matrix of an integral representative is projectively trivial exactly
when its three imaginary coordinates vanish over the integers. -/
theorem padicPGL_eq_one (i : ℚ_[p]) (hi : i^2 = -1) (x : integralMonoid p) :
    padicPGL i hi x = 1 ↔ x.val.b=0 ∧ x.val.c=0 ∧ x.val.d=0 := by
  change Matrix.ProjGenLinGroup.mk (padicGL i hi x) = 1 ↔ _
  rw [Matrix.ProjGenLinGroup.mk_eq_one,Matrix.GeneralLinearGroup.center_eq_range_scalar]
  constructor
  · rintro ⟨s,hs⟩
    have hm := congrArg Units.val hs
    change Matrix.scalar (Fin 2) (s:ℚ_[p]) = padicMatrix i hi x.val at hm
    have he : (⟨(x.val.a:ℚ_[p]),(x.val.b:ℚ_[p]),(x.val.c:ℚ_[p]),(x.val.d:ℚ_[p])⟩ :
          Quaternion ℚ_[p]) = ((s:ℚ_[p]) : Quaternion ℚ_[p]) := by
      apply LPS.matrixRep_injective i hi (by norm_num)
      rw [LPS.matrixRep_coe]
      change Matrix.scalar (Fin 2) (s:ℚ_[p]) =
        LPS.matrixRep i ⟨(x.val.a:ℚ_[p]),(x.val.b:ℚ_[p]),(x.val.c:ℚ_[p]),(x.val.d:ℚ_[p])⟩ at hm
      simpa only [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply] using hm.symm
    have hb := congrArg QuaternionAlgebra.imI he
    have hc := congrArg QuaternionAlgebra.imJ he
    have hd := congrArg QuaternionAlgebra.imK he
    change (x.val.b:ℚ_[p])=0 at hb
    change (x.val.c:ℚ_[p])=0 at hc
    change (x.val.d:ℚ_[p])=0 at hd
    exact ⟨Int.cast_eq_zero.mp hb,Int.cast_eq_zero.mp hc,Int.cast_eq_zero.mp hd⟩
  · rintro ⟨hb,hc,hd⟩
    obtain ⟨k,hk⟩ := x.property.2
    have ha : x.val.a ≠ 0 := by
      intro hz
      have hn : x.val.norm=0 := by simp [LPSQuaternion.norm,hz,hb,hc,hd]
      have hp : (0:ℤ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
      exact (pow_pos hp k).ne' (hk.symm.trans hn)
    refine ⟨Units.mk0 (x.val.a:ℚ_[p]) (Int.cast_ne_zero.mpr ha),?_⟩
    apply Matrix.GeneralLinearGroup.ext
    intro u v
    change Matrix.scalar (Fin 2) (x.val.a:ℚ_[p]) u v =
      LPS.matrixRep i ⟨(x.val.a:ℚ_[p]),(x.val.b:ℚ_[p]),(x.val.c:ℚ_[p]),(x.val.d:ℚ_[p])⟩ u v
    fin_cases u <;> fin_cases v <;> simp [LPS.matrixRep,hb,hc,hd] <;> rfl

private theorem padicPGL_conjugate (i : ℚ_[p]) (hi : i^2 = -1) (x : integralMonoid p) :
    padicPGL i hi (conjugate x) = (padicPGL i hi x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul,padicPGL_eq_one]
  change (x.val.conj*x.val).b=0 ∧ (x.val.conj*x.val).c=0 ∧ (x.val.conj*x.val).d=0
  rw [LPSQuaternion.conj_mul_self]
  simp [lpsScaleQuaternion]

theorem scalarCongruence_le_padicKer (i : ℚ_[p]) (hi : i^2 = -1) :
    scalarCongruence p ≤ Con.ker (padicPGL i hi) := by
  rintro x y ⟨s,t,h⟩
  change padicPGL i hi x = padicPGL i hi y
  apply mul_inv_eq_one.mp
  rw [← padicPGL_conjugate i hi,← map_mul,padicPGL_eq_one]
  have hs := signedPower_ne_zero (Fact.out : p.Prime).pos s
  have he := congrArg (fun z : LPSQuaternion => z*y.val.conj) h
  simp only [← lpsScaleQuaternion_mul_left,LPSQuaternion.mul_conj_self] at he
  change (x.val*y.val.conj).b=0 ∧ (x.val*y.val.conj).c=0 ∧ (x.val*y.val.conj).d=0
  exact ⟨(mul_eq_zero.mp (by simpa [lpsScaleQuaternion] using congrArg LPSQuaternion.b he)).resolve_left hs,
    (mul_eq_zero.mp (by simpa [lpsScaleQuaternion] using congrArg LPSQuaternion.c he)).resolve_left hs,
    (mul_eq_zero.mp (by simpa [lpsScaleQuaternion] using congrArg LPSQuaternion.d he)).resolve_left hs⟩

/-- Faithful projective action, for any choice of local splitting root. -/
def lambdaPadicAt (i : ℚ_[p]) (hi : i^2 = -1) : Lambda p →* PGL(2,ℚ_[p]) :=
  (scalarCongruence p).lift (padicPGL i hi) (scalarCongruence_le_padicKer i hi)

@[simp] theorem lambdaPadicAt_classOf (i : ℚ_[p]) (hi : i^2 = -1) (x : integralMonoid p) :
    lambdaPadicAt i hi (classOf p x) = Matrix.ProjGenLinGroup.mk (padicGL i hi x) := rfl

theorem lambdaPadicAt_injective (i : ℚ_[p]) (hi : i^2 = -1) (h4 : p%4=1) :
    Function.Injective (lambdaPadicAt i hi) := by
  let hp := (Fact.out : p.Prime)
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  obtain ⟨w,hw,rfl⟩ := exists_reduced_representative hp h4 g
  obtain ⟨hb,hc,hd⟩ := (padicPGL_eq_one i hi _).mp hg
  change (wordRepresentative hp h4 w).val.b=0 at hb
  change (wordRepresentative hp h4 w).val.c=0 at hc
  change (wordRepresentative hp h4 w).val.d=0 at hd
  rw [wordRepresentative_val] at hb hc hd
  by_cases hn : w = []
  · subst w
    rfl
  · exfalso
    let aux := lpsResiduePrimeSequence hp h4 0
    let v : LPSReducedWord hp.pos w.length := ⟨⟨w,rfl⟩,hw⟩
    have hlen := List.length_pos_iff.mpr hn
    have hnon := GeneralLPS.primitive_norm_power_has_nonzero_imaginary hp hlen _
      (norm_lpsQuaternionWordProduct aux w) (GeneralLPS.reducedWord_primitive aux hlen v)
    exact hnon.elim (fun z => z hb) (fun z => z.elim (fun h => h hc) (fun h => h hd))

/-- Choice of the integral Hensel root used in the actual p-adic representation. -/
def padicRoot (p : ℕ) [Fact p.Prime] (h4 : p%4=1) : ℤ_[p] :=
  (LPS.padicInt_sqrt_neg_one p h4).choose

theorem padicRoot_sq (h4 : p%4=1) : ((padicRoot p h4 : ℤ_[p]) : ℚ_[p])^2 = -1 := by
  have h := (LPS.padicInt_sqrt_neg_one p h4).choose_spec
  simpa only [padicRoot,PadicInt.coe_pow,PadicInt.coe_neg,PadicInt.coe_one] using
    congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) h

/-- The arithmetic free group Λ(2) inside PGL₂(ℚ_p). -/
def lambdaPadic (p : ℕ) [Fact p.Prime] (h4 : p%4=1) : Lambda p →* PGL(2,ℚ_[p]) :=
  lambdaPadicAt (padicRoot p h4 : ℚ_[p]) (padicRoot_sq h4)

theorem lambdaPadic_injective (h4 : p%4=1) : Function.Injective (lambdaPadic p h4) :=
  lambdaPadicAt_injective _ _ h4

#print axioms lambdaPadic_injective
end IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
