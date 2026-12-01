module
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumProjective
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumQuaternionMonoid
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPSLGraph

/-! The congruence homomorphism in Proposition 3.3, on the paper's actual
integral quaternions of prime-power norm, and its finite quotient. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups Classical
namespace IntervalsTuran.OriginalProof.Section2
open QEC.Coding.TannerLiftedProduct QEC.Coding.BalancedProduct.LPSArithmetic

namespace QuaternionCongruence

theorem surjective_of_generators {D G I : Type} [Monoid D] [Group G] [Finite G]
    (f : D →* G) (g : I → G) (hg : ∀ i, g i ∈ Set.range f)
    (hgen : Subgroup.closure (Set.range g) = ⊤) : Function.Surjective f := by
  intro x
  have hx : x ∈ Subgroup.closure (Set.range g) := hgen ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem z h => obtain ⟨i,rfl⟩ := h; exact hg i
  | one => exact ⟨1,map_one f⟩
  | mul x y _ _ hx hy =>
    obtain ⟨d,rfl⟩ := hx
    obtain ⟨d',rfl⟩ := hy
    exact ⟨d*d',map_mul f _ _⟩
  | inv x _ hx =>
    obtain ⟨d,rfl⟩ := hx
    refine ⟨d^(orderOf (f d)-1),?_⟩
    rw [map_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (orderOf_pos (f d)).ne'),
      pow_orderOf_eq_one]

end QuaternionCongruence
open QuaternionCongruence
namespace GeneralPGL
variable {p : ℕ}

/-- The nonsquare case of Proposition 3.3. -/
theorem quaternion_reduction_surjective_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    Function.Surjective (reduction a.degree_nonzero) :=
  surjective_of_generators _ (label a)
    (fun t => ⟨generator a.degreePrime a.degreeModFour t,rfl⟩)
    (weighted_generates_of_representation a hb)

end GeneralPGL
namespace GeneralPSLAll
variable {p : ℕ}

theorem reduction_mem_psl (a : Parameters p) (t : integralMonoid p) :
    reduction a.degree_nonzero t ∈ Matrix.ProjectiveSpecialLinearGroup.toPGL.range := by
  obtain ⟨k,hk⟩ := t.2.2
  have hpk : ((p^k:ℕ):ZMod a.q) ≠ 0 := by
    rw [Nat.cast_pow]; exact pow_ne_zero _ a.degree_nonzero
  apply (projectiveDetIsSquare_iff_mem_range_toPGL _).mp
  apply projectiveDetIsSquare_mk_of_det _ _ hpk
  · apply (legendreSym.eq_one_iff' (p:=a.q) (a:=p^k) hpk).mpr
    have hs := (legendreSym.eq_one_iff' (p:=a.q) (a:=p) a.degree_nonzero).mp a.residue
    push_cast
    exact hs.pow _
  · change (lpsQuaternionMatrix a.q t.val).det = ↑(p^k)
    rw [det_lpsQuaternionMatrix,hk]; push_cast; rfl

/-- The projective reduction written with its actual PSL codomain. -/
def quaternionReduction (a : Parameters p) : integralMonoid p →* PSL(2,ZMod a.q) where
  toFun t := Classical.choose (reduction_mem_psl a t)
  map_one' := Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
    (by rw [Classical.choose_spec (reduction_mem_psl a 1),map_one,map_one])
  map_mul' t u := Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
    (by rw [Classical.choose_spec (reduction_mem_psl a (t*u)),map_mul,map_mul,
      Classical.choose_spec (reduction_mem_psl a t),Classical.choose_spec (reduction_mem_psl a u)])

@[simp] theorem quaternionReduction_toPGL (a : Parameters p) (t : integralMonoid p) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL (quaternionReduction a t) =
      reduction a.degree_nonzero t := Classical.choose_spec (reduction_mem_psl a t)

theorem quaternionReduction_generator (a : Parameters p) (t : LPSGeneratorIndex p) :
    quaternionReduction a (generator a.degreePrime a.degreeModFour t) = label a t := by
  apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  rw [quaternionReduction_toPGL,toPGL_label]
  rfl

theorem quaternionReduction_surjective_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    Function.Surjective (quaternionReduction a) :=
  surjective_of_generators _ (label a)
    (fun t => ⟨generator a.degreePrime a.degreeModFour t,quaternionReduction_generator a t⟩)
    (weighted_generates_of_representation a hb)

/-- In PGL the image is precisely the ordinary embedded PSL subgroup. -/
theorem quaternion_image_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    Set.range (reduction a.degree_nonzero) = ↑((Matrix.ProjectiveSpecialLinearGroup.toPGL (n:=Fin 2) (R:=ZMod a.q)).range) := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact reduction_mem_psl a t
  · rintro ⟨g,rfl⟩
    obtain ⟨t,rfl⟩ := quaternionReduction_surjective_of_representation a hb g
    exact ⟨t,(quaternionReduction_toPGL a t).symm⟩

/-- Even if labels coincide, the square-determinant Cayley multigraph
has no two-coloring compatible with its labelled edges. -/
theorem no_label_bicoloring_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    ¬ ∃ c : PSL(2,ZMod a.q) → Fin 2, ∀ x t, c x ≠ c (x*label a t) := by
  rintro ⟨c,hc⟩
  let f : PSL(2,ZMod a.q) → ℝ := fun x => if c x=0 then 1 else -1
  have hn : f ≠ 0 := by
    intro he
    have h := congrFun he 1
    by_cases hh : c 1=0 <;> simp [f,hh] at h
  have hflip (x) (t : LPSGeneratorIndex p) : f (x*label a t) = -f x := by
    have h := hc x t
    by_cases h₀ : c x=0
    · have h₁ : c (x*label a t) ≠ 0 := fun he => h (h₀.trans he.symm)
      simp [f,h₀,h₁]
    · have h₁ : c (x*label a t)=0 := by omega
      simp [f,h₀,h₁]
  have he := weighted_eigenvalue a (μ:=-((p:ℝ)+1)) f hn (by
    intro x
    simp only [hflip,Finset.sum_const,Finset.card_univ,LabelledHecke.generator_card (quotient a),
      nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring)
  have hp : (1:ℝ)<p := by exact_mod_cast a.degreePrime.one_lt
  have h₀ := Real.sq_sqrt (show (0:ℝ)≤p by positivity)
  have hr : 1<Real.sqrt (p:ℝ) := by nlinarith [Real.sqrt_nonneg (p:ℝ)]
  have hbound := (weighted_spectrum_of_representation a hb).1 _ he (by linarith)
  rw [abs_neg,abs_of_nonneg (by positivity)] at hbound
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr)]

theorem not_bipartite_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) (hsize : p < 4*a.q^2) :
    ¬ (simpleGraph a).IsBipartite := by
  rintro ⟨c⟩
  apply no_label_bicoloring_of_representation a hb
  refine ⟨c,fun x t => c.valid ?_⟩
  rw [simpleGraph_adj_iff_exists_generator]
  simpa using And.intro (label_ne_one a hsize t) (show ∃ u, label a u = label a t from ⟨t,rfl⟩)

end GeneralPSLAll
end IntervalsTuran.OriginalProof.Section2
