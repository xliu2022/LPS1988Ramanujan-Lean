module
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumConnected
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
public import Mathlib.GroupTheory.Abelianization.Defs

/-! A connected Cayley graph on a nontrivial perfect group cannot have a proper
two-coloring, even after repeated labels or loops are erased. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups Classical
namespace IntervalsTuran.OriginalProof.Section2
variable {p : ℕ}

theorem not_bipartite_of_perfect {G I : Type*} [Group G] [Nontrivial G]
    (Y : SimpleGraph G) (s : I → G) (hgen : Subgroup.closure (Set.range s)=⊤)
    (hadj : ∀ i, s i ≠ 1 → ∀ x, Y.Adj x (x*s i))
    (hp : commutator G = ⊤) : ¬Y.IsBipartite := by
  rintro ⟨c⟩
  let f : G → ℤˣ := fun x => if c x = c 1 then 1 else -1
  have h1 : f 1 = 1 := by simp [f]
  have flip (t : I) (ht : s t ≠ 1) (x : G) : f (x*s t) = -f x := by
    have hn := c.valid (hadj t ht x)
    by_cases h : c x = c 1
    · have h' : c (x*s t) ≠ c 1 := fun hh => hn (h.trans hh.symm)
      simp [f,h,h']
    · have h' : c (x*s t) = c 1 := by omega
      simp [f,h,h']
  have mult (z : G) (hz : z ∈ Subgroup.closure (Set.range s)) : ∀ x, f (x*z)=f x*f z := by
    induction hz using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨t,rfl⟩ := hz
      by_cases ht : s t=1
      · simp [ht,h1]
      have hs : f (s t) = -1 := by simpa [h1] using flip t ht 1
      intro x
      rw [hs,flip t ht,mul_neg_one]
    | one => simp [h1]
    | mul z w _ _ hz hw =>
      intro x
      rw [← mul_assoc,hw,hz,hw,mul_assoc]
    | inv z _ hz =>
      intro x
      have hin : f (z⁻¹)=(f z)⁻¹ := eq_inv_of_mul_eq_one_left (by
        simpa [h1] using (hz (z⁻¹)).symm)
      rw [hin,eq_mul_inv_iff_mul_eq]
      simpa [mul_assoc] using (hz (x*z⁻¹)).symm
  let φ : G →* ℤˣ := ⟨⟨f,h1⟩,fun x y => mult y (hgen ▸ Subgroup.mem_top y) x⟩
  have hφ : ∀ x, f x = 1 := fun x =>
    Abelianization.commutator_subset_ker φ (hp ▸ Subgroup.mem_top x)
  obtain ⟨t,ht⟩ : ∃ t, s t ≠ 1 := by
    by_contra! h
    have hle : Subgroup.closure (Set.range s) ≤ ⊥ := by
      rw [Subgroup.closure_le]
      rintro x ⟨i,rfl⟩
      exact h i
    rw [hgen] at hle
    exact top_ne_bot (le_antisymm hle bot_le)
  have hh := flip t ht 1
  rw [hφ,h1] at hh
  exact (by norm_num : (1:ℤ) ≠ -1) (congrArg Units.val hh)

theorem GeneralPSLAll.not_bipartite_all_of_representation (a : GeneralPSLAll.Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) : ¬(GeneralPSLAll.simpleGraph a).IsBipartite := by
  apply not_bipartite_of_perfect _ _ (GeneralPSLAll.weighted_generates_of_representation a hb)
  · intro i hi x
    apply (GeneralPSLAll.simpleGraph_adj_iff_exists_generator a _ _).mpr
    simpa using And.intro hi (show ∃ t, GeneralPSLAll.label a t = GeneralPSLAll.label a i from ⟨i,rfl⟩)
  apply SL2Simple.PSL_commutator_eq_top
  have hq := a.modFour
  have h2 := a.two_lt
  have hq5 : 5 ≤ a.q := by omega
  have hn (m : ℕ) (hm : 0<m) (h : m<a.q) : (m : ZMod a.q) ≠ 0 :=
    fun hz => (Nat.not_dvd_of_pos_of_lt hm h) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  refine ⟨2,by simpa using hn 2 (by decide) (by omega),?_⟩
  intro h
  have h3 := hn 3 (by decide) (by omega)
  apply h3
  push_cast
  linear_combination h

end IntervalsTuran.OriginalProof.Section2
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPSLAll.not_bipartite_all_of_representation
