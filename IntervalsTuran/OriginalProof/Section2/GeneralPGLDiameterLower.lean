/- The unnumbered bipartite lower bound on diameter after Theorem 5.1. -/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPGL
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPSLGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam

@[expose] public section
noncomputable section
open scoped MatrixGroups BigOperators
namespace IntervalsTuran.OriginalProof.Section2.GeneralPGL
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ}

private def shortWordCount (hp : 0<p) (D : ℕ) : ℕ :=
  ∑ i : Fin D, Fintype.card (LPSReducedWord hp i.val)

private theorem shortWordCount_succ (hp : 0<p) (D : ℕ) :
    shortWordCount hp (D+1) = shortWordCount hp D + (lpsReducedWords hp D).card := by
  unfold shortWordCount
  rw [Fin.sum_univ_castSucc,card_lpsReducedWords_eq_fintype_card]
  rfl

private theorem twice_shortWordCount_le (hp : p.Prime) (h4 : p%4=1) (D : ℕ) :
    2 * shortWordCount hp.pos D ≤ p^D := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  induction D with
  | zero => simp [shortWordCount]
  | succ D ih =>
    rw [shortWordCount_succ]
    cases D with
    | zero => simpa [shortWordCount] using (show 2 ≤ p from hp.two_le)
    | succ n =>
      rw [card_lpsReducedWords_add_one hp h4]
      have hpoly : p+2*(p+1) ≤ p*p := by nlinarith [Nat.mul_le_mul_left p hp5]
      have hbound := Nat.mul_le_mul_right (p^n) hpoly
      rw [pow_succ] at ih
      simp only [pow_succ]
      nlinarith

private theorem moore_ball_identity (hp : p.Prime) (h4 : p%4=1) (D : ℕ) :
    (p-1)*shortWordCount hp.pos (D+1) + 2 = (p+1)*p^D := by
  have hsub := Nat.sub_add_cancel hp.one_le
  induction D with
  | zero => rw [shortWordCount_succ]; simp [shortWordCount]; omega
  | succ D ih =>
    rw [shortWordCount_succ,card_lpsReducedWords_add_one hp h4,pow_succ]
    have h := congrArg (fun z : ℕ => z*((p+1)*p^D)) hsub
    nlinarith

/-- Two adjacent centers suffice: the shortest paths from the centers to any
vertex cannot both have length D, since their union with the center edge
would be an odd closed walk. Thus two radius-(D−1) balls cover all vertices. -/
theorem order_le_pow_diameter_of_connected (a : Parameters p)
    (hc : (simpleGraph a).Connected) : (cayley a).order ≤ p^(simpleGraph a).diam := by
  classical
  let D := (simpleGraph a).diam
  obtain ⟨t,_⟩ := exists_label_ne_inverse a
  let s := label a t
  let W := Σ k : Fin D, LPSReducedWord a.degreePrime.pos k.val
  let cover : Bool × W → PGL(2,ZMod a.q) :=
    fun x => (if x.1 then s else 1) * wordProduct a x.2.2.1.1
  have hs : (simpleGraph a).Adj 1 s := by
    apply (simpleGraph_adj_iff_exists_generator a _ _).mpr
    exact ⟨t,by simp [s]⟩
  have hedge := SimpleGraph.connected_iff_ediam_ne_top.mp hc
  have hsur : Function.Surjective cover := by
    intro x
    obtain ⟨u,hu,hu'⟩ := hc.exists_path_of_dist 1 x
    obtain ⟨v,hv,hv'⟩ := hc.exists_path_of_dist s x
    have huD : u.length ≤ D := hu' ▸ SimpleGraph.dist_le_diam hedge
    have hvD : v.length ≤ D := hv' ▸ SimpleGraph.dist_le_diam hedge
    have hne : u.length ≠ v.length := by
      intro e
      obtain ⟨k,hk⟩ := closed_walk_even a ((v.append u.reverse).cons hs)
      simp only [SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.length_reverse] at hk
      omega
    by_cases h : u.length < D
    · refine ⟨(false,⟨⟨u.length,h⟩,trailReducedWord a u hu.isTrail⟩),?_⟩
      change 1 * wordProduct a (walkGeneratorWord a u) = x
      simp [wordPGL_walkGeneratorWord]
    · refine ⟨(true,⟨⟨v.length,by omega⟩,trailReducedWord a v hv.isTrail⟩),?_⟩
      change s * wordProduct a (walkGeneratorWord a v) = x
      simp [wordPGL_walkGeneratorWord]
  have hn := Fintype.card_le_of_surjective cover hsur
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma] at hn
  exact hn.trans (twice_shortWordCount_le a.degreePrime a.degreeModFour D)

/-- The lower diameter estimate log_p |X| ≤ diam X in the bipartite case,
including possible repeated directions. -/
theorem log_order_le_diameter_of_connected (a : Parameters p)
    (hc : (simpleGraph a).Connected) :
    Real.log ((cayley a).order : ℝ)/Real.log (p:ℝ) ≤ ((simpleGraph a).diam:ℝ) := by
  have hz : 0 < (cayley a).order := Fintype.card_pos
  have hp1 : (1:ℝ) < p := by exact_mod_cast a.degreePrime.one_lt
  have hr : ((cayley a).order : ℝ) ≤ (p:ℝ)^(simpleGraph a).diam := by
    exact_mod_cast order_le_pow_diameter_of_connected a hc
  apply (div_le_iff₀ (Real.log_pos hp1)).mpr
  simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast hz) hr

end IntervalsTuran.OriginalProof.Section2.GeneralPGL

namespace IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ}

/-- The one-center Moore bound, in exact integer form, for the square
branch. It applies to the simple graph even when some labels coincide. -/
theorem moore_diameter_bound_of_connected (a : Parameters p) (hc : (simpleGraph a).Connected) :
    (p-1)*(cayley a).order+2 ≤ (p+1)*p^(simpleGraph a).diam := by
  classical
  let D := (simpleGraph a).diam
  let W := Σ k : Fin (D+1), LPSReducedWord a.degreePrime.pos k.val
  let cover : W → PSL(2,ZMod a.q) := fun w => wordProduct a w.2.1.1
  have hsur : Function.Surjective cover := by
    intro x
    obtain ⟨w,hw,he⟩ := hc.exists_path_of_dist 1 x
    have hd : w.length ≤ D := he ▸ SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hc)
    refine ⟨⟨⟨w.length,by omega⟩,trailReducedWord a w hw.isTrail⟩,?_⟩
    change wordProduct a (walkGeneratorWord a w) = x
    simpa using wordPSL_walkGeneratorWord a w
  have hn := Fintype.card_le_of_surjective cover hsur
  rw [Fintype.card_sigma] at hn
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left (p-1) hn) 2).trans_eq
    (GeneralPGL.moore_ball_identity a.degreePrime a.degreeModFour D)

end IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
