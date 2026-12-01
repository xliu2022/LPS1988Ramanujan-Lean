module
public import IntervalsTuran.OriginalProof.Section2.QuaternionLambdaGroup
public import Mathlib.GroupTheory.Index

/-! The congruence subgroups in §3 at every positive modulus m coprime to p. -/
@[expose] public section
noncomputable section
open scoped Quaternion
namespace IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
open QEC.Coding.TannerLiftedProduct

/-- Reduce all four coefficients in the quaternion ring over ℤ/nℤ. -/
def reduceQuaternion (n : ℕ) : LPSQuaternion →* Quaternion (ZMod n) where
  toFun x := ⟨x.a,x.b,x.c,x.d⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext <;> simp [sub_eq_add_neg]

/-- Quaternion multiplication modulo scalar units. -/
def quaternionScalarMod (n : ℕ) : Con (Quaternion (ZMod n)) where
  r x y := ∃ u : (ZMod n)ˣ, x = (u:ZMod n) • y
  iseqv := {
    refl := fun x => ⟨1,by simp⟩
    symm := by
      rintro x y ⟨u,rfl⟩
      exact ⟨u⁻¹,by simp [smul_smul]⟩
    trans := by
      rintro x y z ⟨u,rfl⟩ ⟨v,rfl⟩
      exact ⟨u*v,by simp [smul_smul]⟩ }
  mul' := by
    rintro x y z w ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u*v,by simp [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,mul_comm (u:ZMod n) (v:ZMod n)]⟩

variable {p n : ℕ}

theorem signedPower_isUnit_mod (hc : p.Coprime n) (s : signedPowers p) :
    IsUnit ((s:ℤ):ZMod n) := by
  obtain ⟨k,hk⟩ := s.2
  have hs : |(s:ℤ)| = (p:ℤ)^k := by
    rw [← Int.natCast_natAbs,hk]; norm_cast
  have hpow := ((ZMod.isUnit_iff_coprime p n).mpr hc).pow k
  rcases eq_or_eq_neg_of_abs_eq (hs.trans (abs_of_nonneg (by positivity)).symm) with h|h
  · simpa [h] using hpow
  · simpa [h] using hpow

theorem reduceQuaternion_scale (n : ℕ) (c : ℤ) (t : LPSQuaternion) :
    reduceQuaternion n (lpsScaleQuaternion c t) = (c:ZMod n) • reduceQuaternion n t := by
  ext <;> simp [reduceQuaternion,lpsScaleQuaternion]

def integralReductionMod (p n : ℕ) :
    integralMonoid p →* (quaternionScalarMod n).Quotient :=
  (quaternionScalarMod n).mk'.comp ((reduceQuaternion n).comp (integralMonoid p).subtype)

theorem scalarCongruence_le_ker_mod (hc : p.Coprime n) :
    scalarCongruence p ≤ Con.ker (integralReductionMod p n) := by
  rintro x y ⟨s,t,h⟩
  change (quaternionScalarMod n).mk' (reduceQuaternion n x.val) =
    (quaternionScalarMod n).mk' (reduceQuaternion n y.val)
  apply (quaternionScalarMod n).eq.mpr
  have he := congrArg (reduceQuaternion n) h
  simp only [reduceQuaternion_scale] at he
  obtain ⟨a,ha⟩ := signedPower_isUnit_mod hc s
  obtain ⟨b,hb⟩ := signedPower_isUnit_mod hc t
  rw [← ha,← hb] at he
  refine ⟨a⁻¹*b,?_⟩
  have he' := congrArg (fun u : Quaternion (ZMod n) => ((a⁻¹:(ZMod n)ˣ):ZMod n) • u) he
  simpa [smul_smul] using he'

/-- Reduction by any modulus prime to p, after quotienting out signed p-scaling. -/
def lambdaReductionMod (hc : p.Coprime n) : Lambda p →* (quaternionScalarMod n).Quotient :=
  (scalarCongruence p).lift (integralReductionMod p n) (scalarCongruence_le_ker_mod hc)

def lambdaModSubgroup (hc : p.Coprime n) : Subgroup (Lambda p) :=
  (lambdaReductionMod hc).toHomUnits.ker

instance (hc : p.Coprime n) : (lambdaModSubgroup hc).Normal :=
  inferInstanceAs (lambdaReductionMod hc).toHomUnits.ker.Normal

instance (hc : p.Coprime n) [NeZero n] : (lambdaModSubgroup hc).FiniteIndex := by
  letI : Finite (Quaternion (ZMod n)) := Finite.of_equiv _ (Quaternion.equivProd (ZMod n)).symm
  letI : Finite (quaternionScalarMod n).Quotient := Finite.of_surjective _
    (Con.mk'_surjective (c:=quaternionScalarMod n))
  exact Subgroup.finiteIndex_ker (lambdaReductionMod hc).toHomUnits

/-- The kernel contains exactly the quaternions with scalar reduction.
Taking n=2m gives the three divisibility conditions defining Λ(2m). -/
theorem class_mem_lambdaModSubgroup (hc : p.Coprime n) (t : integralMonoid p) :
    classOf p t ∈ lambdaModSubgroup hc ↔
      (n:ℤ) ∣ t.val.b ∧ (n:ℤ) ∣ t.val.c ∧ (n:ℤ) ∣ t.val.d := by
  change (lambdaReductionMod hc).toHomUnits (classOf p t) = 1 ↔ _
  rw [Units.ext_iff]
  change (quaternionScalarMod n).mk' (reduceQuaternion n t.val) =
    (quaternionScalarMod n).mk' 1 ↔ _
  refine (quaternionScalarMod n).eq.trans ?_
  change (∃ u : (ZMod n)ˣ, reduceQuaternion n t.val = (u:ZMod n) • 1) ↔ _
  have hz (x : ℤ) : (x:ZMod n)=0 ↔ (n:ℤ) ∣ x := ZMod.intCast_zmod_eq_zero_iff_dvd x n
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨(hz _).mp (by simpa [reduceQuaternion] using congrArg QuaternionAlgebra.imI hu),
      (hz _).mp (by simpa [reduceQuaternion] using congrArg QuaternionAlgebra.imJ hu),
      (hz _).mp (by simpa [reduceQuaternion] using congrArg QuaternionAlgebra.imK hu)⟩
  · rintro ⟨hb,hc',hd⟩
    have hb' := (hz _).mpr hb
    have hc'' := (hz _).mpr hc'
    have hd' := (hz _).mpr hd
    obtain ⟨k,hk⟩ := t.2.2
    have hn := ((ZMod.isUnit_iff_coprime p n).mpr hc).pow k
    have he := congrArg (Int.castRingHom (ZMod n)) hk
    simp [LPSQuaternion.norm,hb',hc'',hd',sq] at he
    have hu : IsUnit ((t.val.a:ZMod n)*(t.val.a:ZMod n)) := he ▸ hn
    obtain ⟨u,hu'⟩ := isUnit_of_mul_isUnit_left hu
    exact ⟨u,by ext <;> simp [reduceQuaternion,hu',hb',hc'',hd']⟩

/-- Every positive modulus m coprime to the odd prime p gives a normal,
finite-index subgroup Λ(2m) with the stated integral coordinate test. -/
theorem congruence_subgroup_at_modulus {m : ℕ} (hm : 0<m) (hp : Odd p) (hc : p.Coprime m) :
    ∃ H : Subgroup (Lambda p), H.Normal ∧ H.FiniteIndex ∧
      ∀ t : integralMonoid p, classOf p t ∈ H ↔
        (2*m:ℤ)∣t.val.b ∧ (2*m:ℤ)∣t.val.c ∧ (2*m:ℤ)∣t.val.d := by
  have hcp : p.Coprime (2*m) := hp.coprime_two_right.mul_right hc
  letI : NeZero (2*m) := ⟨by omega⟩
  exact ⟨lambdaModSubgroup hcp,inferInstance,inferInstance,fun t => by
    simpa using class_mem_lambdaModSubgroup hcp t⟩

end IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
#print axioms IntervalsTuran.OriginalProof.Section2.QuaternionCongruence.congruence_subgroup_at_modulus
