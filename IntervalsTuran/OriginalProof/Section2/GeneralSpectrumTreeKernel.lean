module
public import IntervalsTuran.OriginalProof.Section2.HighGirthMoments
public import Mathlib.Analysis.Complex.MeanValue

/-! A holomorphic radial kernel for the Kesten–McKay measure. Its boundary
recurrence is the adjacency recurrence on the regular tree. -/
@[expose] public section
noncomputable section
open Real Complex Metric
open scoped ComplexConjugate
namespace IntervalsTuran.LPS1988

/-- The treatment of b=1 cancels the removable singularities at z=±1. -/
def kestenKernel (b j : ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt (b:ℝ) : ℂ)⁻¹)^j * z^j *
    (if b=1 then 1 else (1-z^2)/(1-z^2/(b:ℂ)))

def treeSpectralCoordinate (b : ℕ) (z : ℂ) : ℝ := 2*Real.sqrt b*z.re

private theorem kesten_denom {b : ℕ} (hb : 1<b) (z : ℂ) (hz : ‖z‖≤1) :
    1-z^2/(b:ℂ) ≠ 0 := by
  have hR : (1:ℝ)<b := by exact_mod_cast hb
  have hne : (b:ℂ)≠0 := by exact_mod_cast (by omega : b≠0)
  intro h
  have e : z^2 = (b:ℂ) := by
    apply (div_eq_one_iff_eq hne).mp
    exact (sub_eq_zero.mp h).symm
  have he := congrArg norm e
  rw [norm_pow,Complex.norm_natCast] at he
  nlinarith [sq_nonneg ‖z‖,mul_le_mul_of_nonneg_right hz (norm_nonneg z)]

/-- The real part of the boundary kernel as an elementary rational weight. -/
theorem kestenKernel_zero_re (b : ℕ) (hb : 0<b) (z : ℂ) (hz : ‖z‖=1) :
    (kestenKernel b 0 z).re = if b=1 then 1 else
      2*(b:ℝ)*((b:ℝ)+1)*(1-z.re^2)/(((b:ℝ)+1)^2-4*(b:ℝ)*z.re^2) := by
  by_cases h : b=1
  · simp [kestenKernel,h]
  simp only [kestenKernel,pow_zero,one_mul,h,ite_false]
  have hbn : (b:ℂ)≠0 := by exact_mod_cast hb.ne'
  have hz2 : (z^2).re = 2*z.re^2-1 := by
    have hn := Complex.sq_norm_sub_sq_re z
    rw [hz] at hn
    simp only [pow_two,Complex.mul_re]
    nlinarith
  have hzi : (z^2).im^2 = 1-(z^2).re^2 := by
    rw [← Complex.sq_norm_sub_sq_re, norm_pow, hz]
    norm_num
  have hd := kesten_denom (b:=b) (by omega) z hz.le
  have hd' : (b:ℂ)-z^2 ≠ 0 := by
    intro he
    apply hd
    rw [← sub_eq_zero.mp he,div_self hbn,sub_self]
  have hfrac : (1-z^2)/(1-z^2/(b:ℂ)) = ((b:ℂ)*(1-z^2))/((b:ℂ)-z^2) := by
    apply (div_eq_div_iff hd hd').mpr
    field_simp
  have hnorm : Complex.normSq ((b:ℂ)-z^2) = ((b:ℝ)+1)^2-4*b*z.re^2 := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.natCast_re,Complex.natCast_im]
    nlinarith [hzi,hz2,congrArg (fun u : ℝ => (b:ℝ)*u) hz2]
  rw [hfrac,Complex.div_re,← add_div,hnorm]
  congr 1
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.natCast_re,
    Complex.natCast_im,Complex.one_re,Complex.one_im,zero_mul,zero_sub,sub_zero,add_zero]
  linear_combination (b:ℝ)*hzi-((b:ℝ)^2+b)*hz2

private theorem kernel_diff {b : ℕ} (hb : 0<b) (j : ℕ) :
    DifferentiableOn ℂ (kestenKernel b j) (closedBall 0 1) := by
  intro z hz
  have hnorm : ‖z‖≤1 := by simpa using hz
  unfold kestenKernel
  by_cases h : b=1
  · simp only [h,ite_true]; fun_prop
  · simp only [h,ite_false]
    have hd := kesten_denom (b:=b) (by omega) z hnorm
    fun_prop (disch := assumption)

private theorem kernel_recur (b j : ℕ) (z : ℂ) :
    kestenKernel b (j+1) z = ((Real.sqrt (b:ℝ) : ℂ)⁻¹*z) * kestenKernel b j z := by
  unfold kestenKernel
  rw [pow_succ,pow_succ]
  ring

private theorem coordinate_eq (b : ℕ) (z : ℂ) (hz : ‖z‖=1) :
    (treeSpectralCoordinate b z : ℂ) = (Real.sqrt (b:ℝ) : ℂ)*(z+z⁻¹) := by
  rw [Complex.inv_eq_conj hz,Complex.add_conj]
  simp [treeSpectralCoordinate]
  ring

private theorem kernel_step (b : ℕ) (hb : 0<b) (j : ℕ) (z : ℂ) (hz : ‖z‖=1) :
    treeSpectralCoordinate b z*(kestenKernel b (j+1) z).re =
      (kestenKernel b j z).re + (b:ℝ)*(kestenKernel b (j+2) z).re := by
  let s : ℝ := Real.sqrt b
  have hs : (s:ℂ)^2 = b := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg b)
  have hsn : (s:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb)).ne'
  have hzn : z≠0 := by intro e; simp [e] at hz
  have he : (treeSpectralCoordinate b z : ℂ)*kestenKernel b (j+1) z =
      kestenKernel b j z + (b:ℂ)*kestenKernel b (j+2) z := by
    rw [coordinate_eq b z hz,kernel_recur b (j+1),kernel_recur b j]
    change (s:ℂ)*(z+z⁻¹)*(((s:ℂ)⁻¹*z)*_) = _+(b:ℂ)*(((s:ℂ)⁻¹*z)*(((s:ℂ)⁻¹*z)*_))
    rw [← hs]
    field_simp
    ring
  simpa [Complex.add_re,Complex.mul_re] using congrArg Complex.re he

private theorem kernel_root (b : ℕ) (hb : 0<b) (z : ℂ) (hz : ‖z‖=1) :
    treeSpectralCoordinate b z*(kestenKernel b 0 z).re =
      ((b+1:ℕ):ℝ)*(kestenKernel b 1 z).re := by
  by_cases h : b=1
  · subst b
    simp [treeSpectralCoordinate,kestenKernel]
  let s : ℝ := Real.sqrt b
  have hs : (s:ℂ)^2=b := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg b)
  have hsn : (s:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb)).ne'
  have hbn : (b:ℂ)≠0 := by exact_mod_cast hb.ne'
  have hzn : z≠0 := by intro e; simp [e] at hz
  have hd := kesten_denom (b:=b) (by omega) z hz.le
  have he : (treeSpectralCoordinate b z : ℂ)*kestenKernel b 0 z -
      ((b+1:ℕ):ℂ)*kestenKernel b 1 z = (s:ℂ)*(z⁻¹-z) := by
    rw [coordinate_eq b z hz]
    simp only [kestenKernel,h,ite_false,pow_zero,pow_one,one_mul,Nat.cast_add,Nat.cast_one]
    change (s:ℂ)*(z+z⁻¹)*_ - ((b:ℂ)+1)*((s:ℂ)⁻¹*z*_) = _
    rw [← hs] at hd ⊢
    have hn : -z^2+(s:ℂ)^2 ≠ 0 := by
      intro hn
      apply hd
      rw [show z^2 = (s:ℂ)^2 by linear_combination -hn,div_self (pow_ne_zero 2 hsn),sub_self]
    field_simp
    ring_nf
    field_simp [hn]
    ring
  have hre := congrArg Complex.re he
  rw [Complex.inv_eq_conj hz] at hre
  simpa [Complex.sub_re,Complex.mul_re] using (sub_eq_zero.mp (show
    treeSpectralCoordinate b z*(kestenKernel b 0 z).re -
      ((b+1:ℕ):ℝ)*(kestenKernel b 1 z).re = 0 by simpa [Complex.sub_re,Complex.mul_re] using hre))

private theorem kernel_integrable {b : ℕ} (hb : 0<b) (n j : ℕ) :
    CircleIntegrable (fun z => (treeSpectralCoordinate b z)^n*(kestenKernel b j z).re) 0 1 := by
  apply ContinuousOn.circleIntegrable' 
  have hc := (kernel_diff hb j).continuousOn.mono (show sphere (0:ℂ) |(1:ℝ)| ⊆ closedBall 0 1 by
    simpa using (sphere_subset_closedBall (x := (0:ℂ)) (ε := (1:ℝ))))
  exact ((show Continuous (treeSpectralCoordinate b) by unfold treeSpectralCoordinate; fun_prop).pow n).continuousOn.mul
    (Complex.continuous_re.comp_continuousOn hc)

/-- Every regular-tree transition moment is the circle average of an explicit
kernel. At height zero this is the angular form of the Kesten–McKay density. -/
theorem kestenKernel_moment (b : ℕ) (hb : 0<b) (n j : ℕ) :
    Real.circleAverage (fun z => (treeSpectralCoordinate b z)^n*(kestenKernel b j z).re) 0 1 =
      treeEntry b n j := by
  induction n generalizing j with
  | zero =>
    have hcl : closure (ball (0:ℂ) |(1:ℝ)|) = closedBall 0 1 := by
      rw [abs_one,closure_ball (0:ℂ) (by norm_num : (1:ℝ)≠0)]
    have hmean : Real.circleAverage (kestenKernel b j) 0 1 = kestenKernel b j 0 :=
      (DifferentiableOn.diffContOnCl (hcl.symm ▸ kernel_diff hb j)).circleAverage
    have hi : CircleIntegrable (kestenKernel b j) 0 1 := by
      apply ContinuousOn.circleIntegrable'
      apply (kernel_diff hb j).continuousOn.mono
      simpa using (sphere_subset_closedBall (x := (0:ℂ)) (ε := (1:ℝ)))
    simp only [pow_zero,one_mul]
    change Real.circleAverage (Complex.reCLM ∘ kestenKernel b j) 0 1 = _
    rw [Complex.reCLM.circleAverage_comp_comm hi,hmean]
    cases j with
    | zero => by_cases h : b=1 <;> simp [treeEntry,kestenKernel,h]
    | succ j => simp [treeEntry,kestenKernel]
  | succ n ih =>
    cases j with
    | zero =>
      rw [treeEntry,← ih 1,← smul_eq_mul,← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hnorm : ‖z‖=1 := by simpa using hz
      dsimp
      rw [pow_succ,mul_assoc,kernel_root b hb z hnorm]
      ring
    | succ j =>
      rw [treeEntry,← ih j,← ih (j+2),← smul_eq_mul (a:=(b:ℝ)),← Real.circleAverage_fun_smul]
      have h₂ : CircleIntegrable (fun z =>
          (b:ℝ) • ((treeSpectralCoordinate b z)^n*(kestenKernel b (j+2) z).re)) 0 1 :=
        (kernel_integrable hb n (j+2)).const_smul (a:=(b:ℝ))
      rw [← Real.circleAverage_fun_add (kernel_integrable hb n j) h₂]
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hnorm : ‖z‖=1 := by simpa using hz
      dsimp
      rw [pow_succ,mul_assoc,kernel_step b hb j z hnorm]
      ring

end IntervalsTuran.LPS1988
#print axioms IntervalsTuran.LPS1988.kestenKernel_moment
