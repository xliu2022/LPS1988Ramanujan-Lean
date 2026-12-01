module
public import IntervalsTuran.OriginalProof.Section2.LPSPadicEmbedding
public import IntervalsTuran.OriginalProof.Section2.PadicBruhatTits

/-! Trivial stabilizer of the standard lattice class under the LPS group.
If a nonempty reduced word represented a projectively integral matrix, its
determinant of norm strictly less than one would force every matrix entry
to have norm strictly less than one. Recovering the quaternion coordinates
would then contradict primitivity of the reduced word. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups Quaternion
namespace IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
open QEC.Coding.TannerLiftedProduct
open IntervalsTuran.LPS1988
variable {p : ℕ} [Fact p.Prime]

private theorem coordinates_dvd_of_entries_small (h4 : p%4=1) (i : ℚ_[p]) (hi : i^2 = -1)
    (t : LPSQuaternion) (h : ∀ u v, ‖padicMatrix i hi t u v‖ < 1) :
    t.CoordinatesDvd (p:ℤ) := by
  have htwo : ‖(2:ℚ_[p])‖=1 := by
    change ‖((2:ℕ):ℚ_[p])‖=1
    exact Padic.norm_natCast_eq_one_iff.mpr (Nat.coprime_two_right.mpr
      ((Fact.out : p.Prime).odd_of_ne_two (by omega)))
  have hiu : ‖i‖=1 := by
    have hn := congrArg norm hi
    rw [norm_pow,norm_neg,norm_one] at hn
    nlinarith only [hn,norm_nonneg i]
  have hp {x y : ℚ_[p]} (hx : ‖x‖<1) (hy : ‖y‖<1) : ‖x+y‖<1 :=
    (Padic.nonarchimedean x y).trans_lt (max_lt hx hy)
  have hm {x y : ℚ_[p]} (hx : ‖x‖<1) (hy : ‖y‖<1) : ‖x-y‖<1 := by
    simpa [sub_eq_add_neg] using hp hx (show ‖-y‖<1 by simpa using hy)
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  change ‖(t.a:ℚ_[p])+i*(t.b:ℚ_[p])‖<1 at h00
  change ‖(t.c:ℚ_[p])+i*(t.d:ℚ_[p])‖<1 at h01
  change ‖-(t.c:ℚ_[p])+i*(t.d:ℚ_[p])‖<1 at h10
  change ‖(t.a:ℚ_[p])-i*(t.b:ℚ_[p])‖<1 at h11
  have d (x : ℤ) (hx : ‖(2:ℚ_[p])*(x:ℚ_[p])‖<1) : (p:ℤ) ∣ x :=
    Padic.norm_intCast_lt_one_iff.mp (by simpa [norm_mul,htwo] using hx)
  have d' (x : ℤ) (hx : ‖(2*i)*(x:ℚ_[p])‖<1) : (p:ℤ) ∣ x :=
    Padic.norm_intCast_lt_one_iff.mp (by simpa [norm_mul,htwo,hiu] using hx)
  refine ⟨d _ ?_,d' _ ?_,d _ ?_,d' _ ?_⟩
  · convert hp h00 h11 using 2 <;> ring
  · convert hm h00 h11 using 2 <;> ring
  · convert hm h01 h10 using 2 <;> ring
  · convert hp h01 h10 using 2 <;> ring

private theorem integral_small_det (A : GL (Fin 2) ℤ_[p]) (s : ℚ_[p])
    (M : Matrix (Fin 2) (Fin 2) ℚ_[p])
    (he : M = s • A.val.map (PadicInt.subring p).subtype) (hd : ‖M.det‖<1) :
    ∀ u v, ‖M u v‖<1 := by
  have unitdet : ‖((A.val.det:ℤ_[p]) : ℚ_[p])‖ = 1 :=
    PadicInt.norm_units (Matrix.GeneralLinearGroup.det A)
  have hdet : (A.val.map (PadicInt.subring p).subtype).det =
      ((A.val.det:ℤ_[p]):ℚ_[p]) := by
    exact ((PadicInt.subring p).subtype.map_det A.val).symm
  rw [he,Matrix.det_smul,Fintype.card_fin,hdet,norm_mul,norm_pow,unitdet,mul_one] at hd
  have hs : ‖s‖ < 1 := by nlinarith only [hd,norm_nonneg s]
  intro u v
  rw [he,Matrix.smul_apply,smul_eq_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (A.val u v).property).trans_lt hs

private theorem padic_word_not_integral (h4 : p%4=1) (w : List (LPSGeneratorIndex p))
    (hw : LPSWordIsReduced (Fact.out : p.Prime).pos w) (hne : w ≠ []) :
    lambdaPadic p h4 (classOf p (wordRepresentative (Fact.out : p.Prime) h4 w)) ∉
      PadicTree.integralProjective p := by
  let hp := (Fact.out : p.Prime)
  let rep := wordRepresentative hp h4 w
  let i := (padicRoot p h4 : ℚ_[p])
  let hi : i^2 = -1 := padicRoot_sq h4
  rintro ⟨g,hg⟩
  obtain ⟨A,rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (PadicInt.subring p).subtype A) =
    Matrix.ProjGenLinGroup.mk (padicGL i hi rep) at hg
  obtain ⟨s,hs⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hg
  have he : padicMatrix i hi rep.val = (s:ℚ_[p]) • A.val.map (PadicInt.subring p).subtype := by
    change _ = _ at hs
    have h := congrArg Units.val hs
    change A.val.map (PadicInt.subring p).subtype * Matrix.scalar (Fin 2) (s:ℚ_[p]) =
      padicMatrix i hi rep.val at h
    simpa [Matrix.smul_eq_mul_diagonal,Matrix.scalar_apply] using h.symm
  let aux := lpsResiduePrimeSequence hp h4 0
  have hlen := List.length_pos_iff.mpr hne
  have hnorm : rep.val.norm=(p:ℤ)^w.length := by
    dsimp only [rep]
    rw [wordRepresentative_val]
    exact norm_lpsQuaternionWordProduct aux w
  have hd : ‖(padicMatrix i hi rep.val).det‖<1 := by
    rw [det_padicMatrix,hnorm,Int.cast_pow,Int.cast_natCast,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one hlen.ne'
  have div := coordinates_dvd_of_entries_small h4 i hi rep.val (integral_small_det A s _ he hd)
  let v : LPSReducedWord hp.pos w.length := ⟨⟨w,rfl⟩,hw⟩
  apply GeneralLPS.reducedWord_primitive aux hlen v
  simpa only [rep,wordRepresentative_val] using div

/-- The image of Λ(2) meets PGL₂(ℤ_p) only in the identity. -/
theorem lambdaPadic_mem_integral_iff (h4 : p%4=1) (g : Lambda p) :
    lambdaPadic p h4 g ∈ PadicTree.integralProjective p ↔ g=1 := by
  constructor
  · intro hg
    obtain ⟨w,hw,rfl⟩ := exists_reduced_representative (Fact.out : p.Prime) h4 g
    by_cases hn : w=[]
    · subst w
      rfl
    · exact (padic_word_not_integral h4 w hw hn hg).elim
  · rintro rfl
    simp

/-- Different group elements move the standard homothety class to different vertices. -/
theorem lambdaPadic_orbit_injective (h4 : p%4=1) :
    Function.Injective (fun g : Lambda p => lambdaPadic p h4 g • PadicTree.standard p) := by
  intro x y h
  apply inv_mul_eq_one.mp
  apply (lambdaPadic_mem_integral_iff h4 _).mp
  rw [← PadicTree.stabilizer_standard,MulAction.mem_stabilizer_iff,map_mul,map_inv,mul_smul]
  change lambdaPadic p h4 x • PadicTree.standard p = lambdaPadic p h4 y • PadicTree.standard p at h
  rw [← h,inv_smul_smul]

#print axioms lambdaPadic_mem_integral_iff
#print axioms lambdaPadic_orbit_injective
end IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
