/- The arithmetic group Λ(2) used in §3 of Lubotzky–Phillips–Sarnak. -/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumQuaternionMonoid
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthQuaternionFactorization

@[expose] public section
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ}

/-- The scalars ±p^n allowed in a common integral representative. -/
def signedPowers (p : ℕ) : Submonoid ℤ where
  carrier := {s | ∃ n : ℕ, s.natAbs = p^n}
  one_mem' := ⟨0,by simp⟩
  mul_mem' := by
    rintro s t ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨m+n,by rw [Int.natAbs_mul,hm,hn,pow_add]⟩

theorem signedPower_ne_zero (hp : 0<p) (s : signedPowers p) : (s:ℤ) ≠ 0 := by
  obtain ⟨n, hn⟩ := s.2
  intro h
  rw [h] at hn
  exact (pow_pos hp n).ne' hn.symm

def powerScalar (p n : ℕ) : signedPowers p := ⟨(p:ℤ)^n,n,by simp⟩

private theorem scale_one (x : LPSQuaternion) : lpsScaleQuaternion 1 x = x := by
  apply LPSQuaternion.ext <;> simp [lpsScaleQuaternion]

private theorem scale_comp (s t : ℤ) (x : LPSQuaternion) :
    lpsScaleQuaternion (s*t) x = lpsScaleQuaternion s (lpsScaleQuaternion t x) := by
  apply LPSQuaternion.ext <;> simp [lpsScaleQuaternion,mul_assoc]

private theorem scale_mul (s t : ℤ) (x y : LPSQuaternion) :
    lpsScaleQuaternion (s*t) (x*y) = lpsScaleQuaternion s x * lpsScaleQuaternion t y := by
  rw [scale_comp,lpsScaleQuaternion_mul_right,lpsScaleQuaternion_mul_left]

/-- Two parity-normalized quaternions are equivalent if signed powers of p
make their four integer coordinates equal. -/
def scalarCongruence (p : ℕ) : Con (integralMonoid p) where
  r x y := ∃ s t : signedPowers p, lpsScaleQuaternion s x.val = lpsScaleQuaternion t y.val
  iseqv := {
    refl := fun _ => ⟨1,1,rfl⟩
    symm := by rintro x y ⟨s,t,h⟩; exact ⟨t,s,h.symm⟩
    trans := by
      rintro x y z ⟨s,t,h⟩ ⟨u,v,h'⟩
      refine ⟨u*s,t*v,?_⟩
      change lpsScaleQuaternion ((u:ℤ)*s) x.val = lpsScaleQuaternion ((t:ℤ)*v) z.val
      rw [scale_comp, h, ← scale_comp,mul_comm (u:ℤ),scale_comp,h',← scale_comp] }
  mul' := by
    rintro x y w z ⟨s,t,h⟩ ⟨u,v,h'⟩
    refine ⟨s*u,t*v,?_⟩
    change lpsScaleQuaternion ((s:ℤ)*u) (x.val*w.val) = lpsScaleQuaternion ((t:ℤ)*v) (y.val*z.val)
    rw [scale_mul,scale_mul,h,h']

/-- Λ(2), the integral quaternions of p-power norm modulo signed p-scaling. -/
abbrev Lambda (p : ℕ) := (scalarCongruence p).Quotient

def classOf (p : ℕ) : integralMonoid p →* Lambda p := (scalarCongruence p).mk'

def conjugate (x : integralMonoid p) : integralMonoid p :=
  ⟨x.val.conj,x.2.1.conj,by obtain ⟨n,hn⟩ := x.2.2; exact ⟨n,by simpa using hn⟩⟩

private theorem conj_scale (c : ℤ) (x : LPSQuaternion) :
    (lpsScaleQuaternion c x).conj = lpsScaleQuaternion c x.conj := by
  apply LPSQuaternion.ext <;> simp [lpsScaleQuaternion]

def conjugateClass (x : Lambda p) : Lambda p :=
  Con.liftOn x (fun x => classOf p (conjugate x)) (by
    rintro x y ⟨s,t,h⟩
    apply (scalarCongruence p).eq.mpr
    exact ⟨s,t,by simpa only [conjugate,conj_scale] using congrArg LPSQuaternion.conj h⟩)

instance : Group (Lambda p) where
  __ := (inferInstance : Monoid (Lambda p))
  inv := conjugateClass
  inv_mul_cancel x := by
    induction x using Con.induction_on with
    | H x =>
      change classOf p ((conjugate x)*x) = classOf p 1
      apply (scalarCongruence p).eq.mpr
      obtain ⟨n,hn⟩ := x.2.2
      refine ⟨1,powerScalar p n,?_⟩
      change lpsScaleQuaternion 1 (x.val.conj*x.val) = lpsScaleQuaternion ((p:ℤ)^n) 1
      rw [scale_one,LPSQuaternion.conj_mul_self,hn]

theorem class_conjugate (x : integralMonoid p) : classOf p (conjugate x) = (classOf p x)⁻¹ := rfl

/-- Evaluation of a word of the chosen (p+1) integral directions. -/
def wordRepresentative (hp : p.Prime) (h4 : p%4=1) (w : List (LPSGeneratorIndex p)) :
    integralMonoid p := (w.map (generator hp h4)).prod

theorem wordRepresentative_val (hp : p.Prime) (h4 : p%4=1) (w : List (LPSGeneratorIndex p)) :
    (wordRepresentative hp h4 w).val = lpsQuaternionWordProduct w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    change x.val*(wordRepresentative hp h4 xs).val = _
    rw [ih,lpsQuaternionWordProduct_cons]

/-- Every element of Λ(2) has a reduced-word representative. -/
theorem exists_reduced_representative (hp : p.Prime) (h4 : p%4=1) (x : Lambda p) :
    ∃ w : List (LPSGeneratorIndex p), LPSWordIsReduced hp.pos w ∧ classOf p (wordRepresentative hp h4 w) = x := by
  induction x using Con.induction_on with
  | H t =>
    obtain ⟨n,hn⟩ := t.2.2
    let a := lpsResiduePrimeSequence hp h4 0
    obtain ⟨f,hf⟩ := exists_lpsAlternatingReducedWord_product_eq_or_eq_neg a n t.val hn t.2.1
    obtain ⟨r,m,w,_,hw⟩ := QuaternionFactorization.alternating_as_scaled_word a n f
    refine ⟨w.1.1,w.2,?_⟩
    apply (scalarCongruence p).eq.mpr
    rcases hf with h|h
    · exact ⟨powerScalar p r,1,by simpa [powerScalar,scale_one,wordRepresentative_val,← h] using hw.symm⟩
    · let negOne : signedPowers p := ⟨-1,0,by simp⟩
      refine ⟨powerScalar p r,negOne,?_⟩
      change lpsScaleQuaternion ((p:ℤ)^r) (wordRepresentative hp h4 w.1.1).val = lpsScaleQuaternion (-1) t.val
      rw [wordRepresentative_val,← hw,h]
      apply LPSQuaternion.ext <;> simp [lpsScaleQuaternion]

/-- A nonempty reduced integral word survives in the projective group. -/
theorem reduced_word_ne_one (hp : p.Prime) (h4 : p%4=1)
    (w : List (LPSGeneratorIndex p)) (hr : LPSWordIsReduced hp.pos w) (hne : w ≠ []) :
    classOf p (wordRepresentative hp h4 w) ≠ 1 := by
  intro he
  obtain ⟨s,t,h⟩ := (scalarCongruence p).eq.mp (show classOf p (wordRepresentative hp h4 w) = classOf p 1 from he)
  let a := lpsResiduePrimeSequence hp h4 0
  let u : LPSReducedWord hp.pos w.length := ⟨⟨w,rfl⟩,hr⟩
  have hpos : 0<w.length := List.length_pos_iff.mpr hne
  have him := GeneralLPS.primitive_norm_power_has_nonzero_imaginary hp hpos _
    (norm_lpsQuaternionWordProduct a w) (GeneralLPS.reducedWord_primitive a hpos u)
  have hs := signedPower_ne_zero hp.pos s
  rw [wordRepresentative_val] at h
  rcases him with hb|hc|hd
  · exact hb ((mul_eq_zero.mp (by simpa [lpsScaleQuaternion] using congrArg LPSQuaternion.b h)).resolve_left hs)
  · exact hc ((mul_eq_zero.mp (by simpa [lpsScaleQuaternion] using congrArg LPSQuaternion.c h)).resolve_left hs)
  · exact hd ((mul_eq_zero.mp (by simpa [lpsScaleQuaternion] using congrArg LPSQuaternion.d h)).resolve_left hs)

end IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
