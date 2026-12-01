module
public import IntervalsTuran.OriginalProof.Section2.ProjectiveLineRamanujan

/-! Graph consequences of the spectral bounds for a labelled action. Fixed points
are loops, and each label is one edge, even in case of repeated neighbours. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace IntervalsTuran.LPS1988

variable {X I : Type*} [Fintype I]
/-- Endpoints can be joined by a finite walk using labelled steps in either direction. -/
def stepsConnected (s : I → X → X) : Prop :=
  ∀ x y, Relation.EqvGen (fun u v => ∃ i, s i u = v) x y

/-- Every labelled edge changes the colour. In particular a loop prevents two-colouring. -/
def stepsTwoColourable (s : I → X → X) : Prop :=
  ∃ c : X → Bool, ∀ i x, c (s i x) ≠ c x

theorem labelled_geometry_of_spectrum [Nonempty X] (s : I → X → X) {r : ℝ}
    (hgap : r < (Fintype.card I : ℝ)) (hn : 0 < Fintype.card I)
    (hs : ∀ (μ : ℝ) (f : X → ℝ), (∃ x y, f x ≠ f y) →
      (∀ x, ∑ i, f (s i x) = μ*f x) → |μ| ≤ r) :
    stepsConnected s ∧ ¬ stepsTwoColourable s := by
  classical
  let d := (Fintype.card I : ℝ)
  have hd : (0:ℝ) < d := by dsimp [d]; exact_mod_cast hn
  constructor
  · intro x y
    by_contra hxy
    let R := Relation.EqvGen (fun u v => ∃ i, s i u = v)
    let f (z : X) : ℝ := if R x z then 1 else 0
    have hx : f x = 1 := if_pos (.refl _)
    have hy : f y = 0 := if_neg hxy
    have hh := hs d f ⟨x,y,by rw [hx,hy]; norm_num⟩ (by
      intro z
      have hval (i : I) : f (s i z) = f z := by
        have he : R z (s i z) := .rel _ _ ⟨i,rfl⟩
        have iff : R x (s i z) ↔ R x z :=
          ⟨fun h => .trans _ _ _ h (.symm _ _ he),fun h => .trans _ _ _ h he⟩
        simp only [f,iff]
      simp only [hval, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,d])
    rw [abs_of_pos hd] at hh
    exact (not_lt_of_ge hh) hgap
  · rintro ⟨c,hc⟩
    let f (z : X) : ℝ := if c z then 1 else -1
    have hflip (i : I) (z : X) : f (s i z) = -f z := by
      have h := hc i z
      cases ha : c z <;> cases hb : c (s i z) <;> simp_all [f]
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have hne : f (s i x) ≠ f x := by
      rw [hflip]
      cases h : c x <;> norm_num [f,h]
    have hh := hs (-d) f ⟨_,_,hne⟩ (by
      intro z
      simp only [hflip, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,d, neg_mul,mul_neg])
    rw [abs_neg,abs_of_pos hd] at hh
    exact (not_lt_of_ge hh) hgap

open OriginalProof.Section2 QEC.Coding.TannerLiftedProduct

theorem labelled_degree_gap {p : ℕ} (hp : p.Prime) : 2*Real.sqrt p < (p:ℝ)+1 := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have he := Real.sq_sqrt (show 0 ≤ (p:ℝ) by positivity)
  have hs : 1 < Real.sqrt (p:ℝ) := by nlinarith [Real.sqrt_nonneg (p:ℝ)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hs)]

/-- The graph data used in the projective line theorem. -/
structure LabelledRamanujan (p : ℕ) (I X : Type*) [Fintype I] (s : I → X → X) : Prop where
  labelCount : Fintype.card I = p+1
  connected : stepsConnected s
  nonbipartite : ¬ stepsTwoColourable s
  spectrum : ∀ (μ : ℝ) (f : X → ℝ), (∃ x y, f x ≠ f y) →
    (∀ x, ∑ i, f (s i x) = μ*f x) → |μ| ≤ 2*Real.sqrt p

theorem labelledRamanujan_of_spectrum [Nonempty X] (s : I → X → X) {p : ℕ}
    (hp : p.Prime) (hc : Fintype.card I = p+1)
    (hs : ∀ (μ : ℝ) (f : X → ℝ), (∃ x y, f x ≠ f y) →
      (∀ x, ∑ i, f (s i x) = μ*f x) → |μ| ≤ 2*Real.sqrt p) :
    LabelledRamanujan p I X s := by
  have hgap : 2*Real.sqrt p < (Fintype.card I : ℝ) := by simpa [hc] using labelled_degree_gap hp
  obtain ⟨hcon,hb⟩ := labelled_geometry_of_spectrum s hgap (by omega) hs
  exact ⟨hc,hcon,hb,hs⟩

end IntervalsTuran.LPS1988
