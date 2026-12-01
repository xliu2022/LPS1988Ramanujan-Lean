module
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPGLReduction
public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSFamilyArithmetic
public import Mathlib.GroupTheory.Congruence.Basic

/-! The integral quaternion monoid and its projective congruence reduction. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups Classical
namespace IntervalsTuran.OriginalProof.Section2
open QEC.Coding.TannerLiftedProduct QEC.Coding.BalancedProduct.LPSArithmetic

namespace QuaternionCongruence

/-- The monoid Λ′(2) before quotienting by central signs and powers of p. -/
def integralMonoid (p : ℕ) : Submonoid LPSQuaternion where
  carrier := {t | t.HasLPSParity ∧ ∃ k : ℕ, t.norm = (p:ℤ)^k}
  one_mem' := ⟨LPSQuaternion.hasLPSParity_one,0,by simp⟩
  mul_mem' := by
    rintro t u ⟨ht,k,hk⟩ ⟨hu,l,hl⟩
    exact ⟨ht.mul hu,k+l,by rw [LPSQuaternion.norm_mul,hk,hl,pow_add]⟩

variable {p q : ℕ}
def generator (hp : p.Prime) (hp4 : p%4=1) (t : LPSGeneratorIndex p) : integralMonoid p :=
  ⟨t.1,hasLPSParity_of_mem_lpsQuaternionShell (lpsResiduePrimeSequence hp hp4 0) t.2,
    1,by simpa using norm_eq_of_mem_lpsQuaternionShell hp.pos t.2⟩

def toAway [Fact q.Prime] (hn : (p:ZMod q) ≠ 0) :
    integralMonoid p →* lpsQuaternionAwaySubmonoid q where
  toFun t := ⟨t.1,by
    obtain ⟨k,hk⟩ := t.2.2
    apply isUnit_iff_ne_zero.mpr
    rw [hk]
    exact_mod_cast pow_ne_zero k hn⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def reduction [Fact q.Prime] (hn : (p:ZMod q) ≠ 0) :
    integralMonoid p →* PGL(2,ZMod q) :=
  (lpsQuaternionAwayPGL q).comp (toAway hn)

theorem reduction_eq_one_iff [Fact q.Prime] (hn : (p:ZMod q)≠0) (hq : 2<q)
    (t : integralMonoid p) :
    reduction hn t = 1 ↔ (q:ℤ) ∣ t.val.b ∧ (q:ℤ) ∣ t.val.c ∧ (q:ℤ) ∣ t.val.d :=
  GeneralPGL.projective_eq_one_iff q hq (toAway hn t)

/-- The kernel is exactly the paper's Λ′(2q) described by the three
imaginary coordinates modulo 2q. -/
theorem reduction_eq_one_iff_congruence [Fact q.Prime] (hn : (p:ZMod q)≠0)
    (hq : 2<q) (t : integralMonoid p) :
    reduction hn t = 1 ↔ (2*q:ℤ) ∣ t.val.b ∧ (2*q:ℤ) ∣ t.val.c ∧ (2*q:ℤ) ∣ t.val.d := by
  rw [reduction_eq_one_iff hn hq]
  have hqOdd := (Fact.out : q.Prime).odd_of_ne_two (ne_of_gt hq)
  have hc : IsCoprime (2:ℤ) (q:ℤ) := (Nat.coprime_two_left.mpr hqOdd).isCoprime
  have he (x : ℤ) (hx : Even x) : ((q:ℤ) ∣ x) ↔ 2*(q:ℤ) ∣ x :=
    ⟨fun h => hc.mul_dvd (even_iff_two_dvd.mp hx) h,
      fun h => (dvd_mul_left (q:ℤ) 2).trans h⟩
  rw [he _ t.2.1.2.1,he _ t.2.1.2.2.1,he _ t.2.1.2.2.2]

end QuaternionCongruence
end IntervalsTuran.OriginalProof.Section2
