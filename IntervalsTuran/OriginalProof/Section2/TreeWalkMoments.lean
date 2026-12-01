/-
The closed-walk lower bound used in LPS Proposition 4.2.
The proof singles out the first edge of an auxiliary walk, so no
acyclicity assumption is needed on the finite regular graph.
-/
module
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
namespace IntervalsTuran.LPS1988

private def ballot (j t : ℕ) : ℝ :=
  ((j+2*t).choose (j+t) : ℝ) - ((j+2*t).choose (j+t+1) : ℝ)

private theorem ballot_nonneg (j t : ℕ) : 0 ≤ ballot j t := by
  apply sub_nonneg.mpr
  exact_mod_cast (show (j+2*t).choose (j+t+1) ≤ (j+2*t).choose (j+t) from by
    refine Nat.le_of_mul_le_mul_right (c := j+t+1) ?_ (by omega)
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega))

private theorem ballot_first (t : ℕ) : ballot 0 (t+1) = ballot 1 t := by
  have hs := Nat.choose_symm_of_eq_add (n := 2*t+1) (a := t) (b := t+1) (by omega)
  unfold ballot
  simp only [zero_add, show 2*(t+1) = (2*t+1)+1 by omega,
    show 1+2*t = 2*t+1 by omega, show 1+t = t+1 by omega]
  rw [Nat.choose_succ_succ (2*t+1) t, Nat.choose_succ_succ (2*t+1) (t+1), Nat.cast_add, Nat.cast_add, hs]
  ring

private theorem ballot_step (j t : ℕ) :
    ballot (j+1) (t+1) = ballot j (t+1) + ballot (j+2) t := by
  let n := j+2*t+2
  let a := j+t+1
  change ((j+1+2*(t+1)).choose (j+1+(t+1)) : ℝ) - _ = _
  unfold ballot
  rw [show j+1+2*(t+1) = n+1 by dsimp [n]; omega,
    show j+1+(t+1) = a+1 by dsimp [a]; omega,
    show j+2*(t+1) = n by dsimp [n]; omega, show j+(t+1) = a by dsimp [a]; omega,
    show j+2+2*t = n by dsimp [n]; omega, show j+2+t = a+1 by dsimp [a]; omega]
  rw [Nat.choose_succ_succ n a, Nat.choose_succ_succ n (a+1), Nat.cast_add, Nat.cast_add]
  ring

private theorem ballot_at_zero (t : ℕ) : ballot 0 t = (catalan t : ℝ) := by
  have hh := Nat.choose_succ_right_eq (2*t) t
  have hc := succ_mul_catalan_eq_centralBinom t
  rw [Nat.centralBinom] at hc
  have ht : 2*t-t=t := by omega
  rw [ht] at hh
  have hhr : (((2*t).choose (t+1) : ℕ) : ℝ) * (t+1) = ((2*t).choose t : ℝ) * t := by exact_mod_cast hh
  have hcr : ((t : ℝ)+1) * catalan t = ((2*t).choose t : ℝ) := by exact_mod_cast hc
  unfold ballot
  simp only [zero_add]
  apply (mul_right_inj' (show (t : ℝ)+1 ≠ 0 by positivity)).mp
  nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
private theorem tree_lower_aux {b : ℕ} (hreg : G.IsRegularOfDegree (b+1)) (t : ℕ)
    {x y : V} (w : G.Walk x y) :
    (b : ℝ)^t * ballot w.length t ≤ (G.adjMatrix ℝ ^ (w.length+2*t)) x y := by
  induction t generalizing x y with
  | zero =>
    simp only [mul_zero, add_zero, pow_zero, one_mul, ballot, Nat.choose_self,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _), Nat.cast_zero, Nat.cast_one, sub_zero]
    rw [G.adjMatrix_pow_apply_eq_card_walk]
    exact_mod_cast (show 0 < Fintype.card {u : G.Walk x y | u.length=w.length} from
      Fintype.card_pos_iff.mpr ⟨w, rfl⟩)
  | succ t ih =>
    induction w with
    | nil =>
      rename_i x
      simp only [SimpleGraph.Walk.length_nil, zero_add, ballot_first]
      rw [show 2*(t+1) = (1+2*t)+1 by omega, pow_succ' (G.adjMatrix ℝ), G.adjMatrix_mul_apply]
      have h (z : V) (hz : z ∈ G.neighborFinset x) :=
        ih (SimpleGraph.Walk.cons (((G.mem_neighborFinset x z).mp hz).symm) (SimpleGraph.Walk.nil : G.Walk x x))
      calc
        _ ≤ (b+1 : ℕ) * ((b : ℝ)^t * ballot 1 t) := by
          push_cast
          rw [pow_succ]
          nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg b) t) (ballot_nonneg 1 t)]
        _ = ∑ _z ∈ G.neighborFinset x, (b : ℝ)^t * ballot 1 t := by
          simp only [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, hreg x]
        _ ≤ _ := Finset.sum_le_sum fun z hz => by simpa using h z hz
    | @cons x z y hx w iw =>
      let N := G.neighborFinset x
      have hz : z ∈ N := (G.mem_neighborFinset x z).mpr hx
      have hc : (N.erase z).card = b := by
        rw [Finset.card_erase_of_mem hz]
        change G.degree x - 1 = b
        rw [hreg x]; omega
      let L := w.length
      have hu (v : V) (hv : v ∈ N.erase z) :
          (b : ℝ)^t * ballot (L+2) t ≤ (G.adjMatrix ℝ ^ (L+2+2*t)) v y := by
        have h := ih (SimpleGraph.Walk.cons
          (((G.mem_neighborFinset x v).mp (Finset.mem_of_mem_erase hv)).symm) (.cons hx w))
        simpa [L, Nat.add_assoc] using h
      simp only [SimpleGraph.Walk.length_cons]
      change (b : ℝ)^(t+1)*ballot (L+1) (t+1) ≤ (G.adjMatrix ℝ ^ (L+1+2*(t+1))) x y
      rw [show L+1+2*(t+1) = (L+2+2*t)+1 by omega, pow_succ' (G.adjMatrix ℝ),
        G.adjMatrix_mul_apply]
      change _ ≤ ∑ v ∈ N, _
      rw [← Finset.add_sum_erase N _ hz, ballot_step]
      have hn := Finset.sum_le_sum hu
      simp only [Finset.sum_const, hc, nsmul_eq_mul] at hn
      have hparent : (b : ℝ)^(t+1) * ballot L (t+1) ≤ (G.adjMatrix ℝ ^ (L+2+2*t)) z y := by
        simpa only [show L+2+2*t = w.length+2*(t+1) by dsimp [L]; omega] using iw
      rw [pow_succ] at hparent ⊢
      nlinarith

/-- Every vertex in every finite (b+1)-regular graph supports at least the
Catalan lower bound on closed walks of length 2t. -/
theorem catalan_le_closed_walks {b : ℕ} (hreg : G.IsRegularOfDegree (b+1))
    (x : V) (t : ℕ) :
    (b : ℝ)^t * catalan t ≤ (G.adjMatrix ℝ ^ (2*t)) x x := by
  simpa only [SimpleGraph.Walk.length_nil, zero_add, ballot_at_zero] using
    tree_lower_aux G hreg t (SimpleGraph.Walk.nil : G.Walk x x)

theorem catalan_le_normalized_trace {b : ℕ} (hreg : G.IsRegularOfDegree (b+1)) (t : ℕ) :
    (Fintype.card V : ℝ) * ((b : ℝ)^t * catalan t) ≤ (G.adjMatrix ℝ ^ (2*t)).trace := by
  simpa [Matrix.trace, Matrix.diag, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun x _ => catalan_le_closed_walks G hreg x t))

end IntervalsTuran.LPS1988
