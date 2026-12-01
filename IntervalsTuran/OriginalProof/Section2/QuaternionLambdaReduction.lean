/- The projective congruence homomorphism on the actual group Λ(2). -/
module
public import IntervalsTuran.OriginalProof.Section2.QuaternionLambdaGroup

@[expose] public section
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
open QEC.Coding.TannerLiftedProduct
variable {p q : ℕ} [Fact q.Prime]

private theorem reduction_conjugate (hn : (p : ZMod q) ≠ 0) (hq : 2<q) (x : integralMonoid p) :
    reduction hn (conjugate x) = (reduction hn x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul,reduction_eq_one_iff hn hq]
  change (q:ℤ) ∣ (x.val.conj*x.val).b ∧ (q:ℤ) ∣ (x.val.conj*x.val).c ∧ (q:ℤ) ∣ (x.val.conj*x.val).d
  rw [LPSQuaternion.conj_mul_self]
  simp [lpsScaleQuaternion]

theorem scalarCongruence_le_ker (hn : (p : ZMod q) ≠ 0) (hq : 2<q) :
    scalarCongruence p ≤ Con.ker (reduction hn) := by
  rintro x y ⟨s,t,h⟩
  change reduction hn x = reduction hn y
  apply mul_inv_eq_one.mp
  rw [← reduction_conjugate hn hq,← map_mul,reduction_eq_one_iff hn hq]
  have hs : (s:ℤ) ≠ 0 := signedPower_ne_zero (by
    exact Nat.pos_of_ne_zero (fun hp => hn (by simp [hp]))) s
  have hqtn := congrArg (fun z : LPSQuaternion => z*y.val.conj) h
  simp only [← lpsScaleQuaternion_mul_left,LPSQuaternion.mul_conj_self] at hqtn
  have hb : (x.val*y.val.conj).b = 0 := (mul_eq_zero.mp (by
    simpa [lpsScaleQuaternion] using congrArg LPSQuaternion.b hqtn)).resolve_left hs
  have hc : (x.val*y.val.conj).c = 0 := (mul_eq_zero.mp (by
    simpa [lpsScaleQuaternion] using congrArg LPSQuaternion.c hqtn)).resolve_left hs
  have hd : (x.val*y.val.conj).d = 0 := (mul_eq_zero.mp (by
    simpa [lpsScaleQuaternion] using congrArg LPSQuaternion.d hqtn)).resolve_left hs
  change (q:ℤ) ∣ (x.val*y.val.conj).b ∧ (q:ℤ) ∣ (x.val*y.val.conj).c ∧ (q:ℤ) ∣ (x.val*y.val.conj).d
  simp [hb,hc,hd]

/-- The homomorphism φ of §3 is projective reduction of any integral representative. -/
def lambdaReduction (hn : (p : ZMod q) ≠ 0) (hq : 2<q) : Lambda p →* PGL(2,ZMod q) :=
  (scalarCongruence p).lift (reduction hn) (scalarCongruence_le_ker hn hq)

@[simp] theorem lambdaReduction_classOf (hn : (p : ZMod q) ≠ 0) (hq : 2<q) (x : integralMonoid p) :
    lambdaReduction hn hq (classOf p x) = reduction hn x := rfl

/-- The principal congruence subgroup Λ(2q) as an actual normal subgroup of Λ(2). -/
def lambdaCongruenceSubgroup (hn : (p : ZMod q) ≠ 0) (hq : 2<q) : Subgroup (Lambda p) :=
  (lambdaReduction hn hq).ker

instance (hn : (p : ZMod q) ≠ 0) (hq : 2<q) : (lambdaCongruenceSubgroup hn hq).Normal :=
  inferInstanceAs (lambdaReduction hn hq).ker.Normal

theorem class_mem_congruence_iff (hn : (p : ZMod q) ≠ 0) (hq : 2<q) (x : integralMonoid p) :
    classOf p x ∈ lambdaCongruenceSubgroup hn hq ↔
      (2*q:ℤ) ∣ x.val.b ∧ (2*q:ℤ) ∣ x.val.c ∧ (2*q:ℤ) ∣ x.val.d :=
  reduction_eq_one_iff_congruence hn hq x

theorem lambdaReduction_range (hn : (p : ZMod q) ≠ 0) (hq : 2<q) :
    Set.range (lambdaReduction hn hq) = Set.range (reduction hn) := by
  ext g
  constructor
  · rintro ⟨x,rfl⟩
    induction x using Con.induction_on with
    | H t => exact ⟨t,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨classOf p x,rfl⟩

end IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
