module
public import IntervalsTuran.OriginalProof.Section2.PadicBruhatTits
public import IntervalsTuran.OriginalProof.Section2.LPSPadicEmbedding
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
/-! A norm-p LPS generator takes the standard lattice to an actual
neighbour in the p-adic Bruhat–Tits tree. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups Pointwise
open Matrix BruhatTits
namespace IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
open QEC.Coding.TannerLiftedProduct
open IntervalsTuran.LPS1988
variable {p : ℕ} [Fact p.Prime]

private theorem proper_range_of_prime_det (A : Matrix (Fin 2) (Fin 2) ↥(PadicInt.subring p))
    (h : A.det = p) : LinearMap.range A.mulVecLin < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro ht
  have hs : Function.Surjective A.mulVec := LinearMap.range_eq_top.mp ht
  have hu := (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_surjective_iff_isUnit.mp hs)
  rw [h] at hu
  exact PadicInt.irreducible_p.not_isUnit hu

private theorem between_lattices (A : Matrix (Fin 2) (Fin 2) ↥(PadicInt.subring p)) (h : A.det = p) :
    (p:↥(PadicInt.subring p)) • (⊤ : Submodule ↥(PadicInt.subring p) (Fin 2 → ↥(PadicInt.subring p))) < LinearMap.range A.mulVecLin := by
  have hprod (y : Fin 2 → ↥(PadicInt.subring p)) : A *ᵥ (A.adjugate *ᵥ y) = (p:↥(PadicInt.subring p)) • y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate,h, Matrix.smul_mulVec,Matrix.one_mulVec]
  refine lt_of_le_of_ne ?_ ?_
  · intro v hv
    obtain ⟨y,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    exact ⟨_,hprod y⟩
  · intro he
    have hi := Matrix.mulVec_injective_of_det_ne_zero (M:=A) (h.trans_ne (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    have hs : Function.Surjective A.adjugate.mulVec := by
      intro v
      have hm : A *ᵥ v ∈ (p:↥(PadicInt.subring p)) • (⊤ : Submodule ↥(PadicInt.subring p) (Fin 2 → ↥(PadicInt.subring p))) := he ▸ ⟨v,rfl⟩
      obtain ⟨y,_,hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm
      exact ⟨y,hi ((hprod y).trans hy)⟩
    have hn := (proper_range_of_prime_det A.adjugate (by simp [Matrix.det_adjugate,h])).ne
    exact hn (LinearMap.range_eq_top.mpr hs)

theorem padic_prime_det_adj {A : Matrix (Fin 2) (Fin 2) ↥(PadicInt.subring p)} {B : GL (Fin 2) ℚ_[p]}
    (h : A.det = p) (hm : B.val = A.map (PadicInt.subring p).subtype) :
    (BTgraph (R:=PadicInt.subring p)).Adj (PadicTree.standard p) (B • PadicTree.standard p) := by
  let L := Lattice.standard (PadicInt.subring p)
  let f := (Algebra.linearMap (PadicInt.subring p) ℚ_[p]).compLeft (Fin 2)
  have hf : Function.Injective f := fun a b hab => funext fun j => Subtype.ext (congrFun hab j)
  have htop : (⊤ : Submodule ↥(PadicInt.subring p) (Fin 2 → ↥(PadicInt.subring p))).map f = L.M := by
    rw [Submodule.map_top]; exact Lattice.standard_M.symm
  have hlin (x : Fin 2 → ↥(PadicInt.subring p)) : B.val *ᵥ (f x) = f (A *ᵥ x) := by
    rw [hm]; exact funext fun j => ((PadicInt.subring p).subtype.map_mulVec A x j).symm
  have hLA : (LinearMap.range A.mulVecLin).map f = (B • L).M := by
    rw [Lattice.smul_M]
    ext x
    rw [Matrix.GeneralLinearGroup.mem_smul]
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      refine ⟨f y,?_,hlin y⟩
      rw [show L.M = LinearMap.range f from Lattice.standard_M]
      exact ⟨y,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      rw [show L.M = LinearMap.range f from Lattice.standard_M] at hv
      obtain ⟨y,rfl⟩ := hv
      exact ⟨_,⟨y,rfl⟩,(hlin y).symm⟩
  have hpL : ((p:↥(PadicInt.subring p)) • (⊤ : Submodule ↥(PadicInt.subring p) (Fin 2 → ↥(PadicInt.subring p)))).map f = (p:↥(PadicInt.subring p)) • L.M := by
    rw [←htop]
    ext x
    simp only [Submodule.mem_map,Submodule.mem_smul_pointwise_iff_exists,Submodule.mem_top,true_and]
    constructor
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨f v,⟨v,rfl⟩,(f.map_smul _ _).symm⟩
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨_,⟨v,rfl⟩,f.map_smul _ _⟩
  apply (BruhatTits.isNeighbour_iff _ _).mpr
  refine ⟨(p:↥(PadicInt.subring p)),PadicInt.irreducible_p,L,B • L,rfl,rfl,?_,?_⟩
  · rw [←hpL,←hLA]; exact Submodule.map_strictMono_of_injective hf (between_lattices A h)
  · rw [←hLA,←htop]; exact Submodule.map_strictMono_of_injective hf (proper_range_of_prime_det A h)

theorem padic_generator_adj (h4:p%4=1) (a:LPSGeneratorIndex p) :
    (BTgraph (R:=PadicInt.subring p)).Adj (PadicTree.standard p)
      ((lambdaPadic p h4 (classOf p (generator (Fact.out : p.Prime) h4 a))) • PadicTree.standard p) := by
  let i := padicRoot p h4
  have hi : i^2 = -1 := (LPS.padicInt_sqrt_neg_one p h4).choose_spec
  let A := LPS.integerMatrixHom i hi (LPSQuaternion.ringEquivQuaternion a.val)
  let t := generator (Fact.out : p.Prime) h4 a
  rw [lambdaPadic,lambdaPadicAt_classOf,PadicTree.projective_action_mk]
  change (BTgraph (R:=PadicInt.subring p)).Adj (PadicTree.standard p) (padicGL (i:ℚ_[p]) (padicRoot_sq h4) t • PadicTree.standard p)
  apply padic_prime_det_adj (A:=A)
  · change (A : Matrix (Fin 2) (Fin 2) ℤ_[p]).det = (p:ℤ_[p])
    rw [show A.det = ((a.1.norm : ℤ) : ℤ_[p]) by
          exact (LPS.det_integerMatrixHom i hi _).trans (congrArg (fun k : ℤ => (k:ℤ_[p])) a.1.norm_eq_normSq.symm),
        norm_eq_of_mem_lpsQuaternionShell (Fact.out : p.Prime).pos a.2,Int.cast_natCast]
  · change LPS.integerMatrixHom (i:ℚ_[p]) (padicRoot_sq h4) (LPSQuaternion.ringEquivQuaternion a.val) = A.map (PadicInt.Coe.ringHom (p:=p))
    ext u v
    fin_cases u <;> fin_cases v <;>
      rw [Matrix.map_apply] <;>
      simp [A,LPS.integerMatrixHom_apply] <;> exact Or.inl rfl

end IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
