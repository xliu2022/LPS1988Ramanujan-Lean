/- The (p+1)-regular infinite quaternion Cayley tree of §3. -/
module
public import IntervalsTuran.OriginalProof.Section2.QuaternionLambdaFree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ} (hp : p.Prime) (h4 : p%4=1)

def direction (t : LPSGeneratorIndex p) : Lambda p := classOf p (generator hp h4 t)

@[simp] theorem direction_conj (t : LPSGeneratorIndex p) :
    direction hp h4 (lpsGeneratorConjEquiv hp.pos t) = (direction hp h4 t)⁻¹ := rfl

def wordClass (w : List (LPSGeneratorIndex p)) : Lambda p := classOf p (wordRepresentative hp h4 w)

@[simp] theorem wordClass_nil : wordClass hp h4 [] = 1 := rfl
@[simp] theorem wordClass_cons (t : LPSGeneratorIndex p) (w : List (LPSGeneratorIndex p)) :
    wordClass hp h4 (t::w) = direction hp h4 t * wordClass hp h4 w := rfl

theorem direction_ne_one (t : LPSGeneratorIndex p) : direction hp h4 t ≠ 1 := by
  have h := reduced_word_ne_one hp h4 [t] (List.IsChain.singleton _) (by simp)
  change wordClass hp h4 [t] ≠ 1 at h
  simpa using h

theorem direction_injective : Function.Injective (direction hp h4) := by
  intro x y h
  by_contra hne
  let inv := lpsGeneratorConjEquiv hp.pos
  have hr : LPSWordIsReduced hp.pos [x,inv y] :=
    List.IsChain.cons_cons (fun e => hne (inv.injective e).symm) (List.IsChain.singleton _)
  apply reduced_word_ne_one hp h4 _ hr (by simp)
  change wordClass hp h4 [x,inv y] = 1
  simp [inv,h]

/-- The quaternion Cayley graph of the arithmetic group, with all its original directions. -/
def lambdaGraph : SimpleGraph (Lambda p) where
  Adj x y := ∃ t, direction hp h4 t = x⁻¹*y
  symm := by
    constructor
    rintro x y ⟨t,h⟩
    exact ⟨lpsGeneratorConjEquiv hp.pos t,by simp [h]⟩
  loopless := by
    constructor
    rintro x ⟨t,h⟩
    exact direction_ne_one hp h4 t (by simpa using h)

def neighborEquiv (x : Lambda p) : LPSGeneratorIndex p ≃ (lambdaGraph hp h4).neighborSet x :=
  Equiv.ofBijective (fun t => ⟨x*direction hp h4 t,t,by simp⟩) ⟨by
    intro t u h
    exact direction_injective hp h4 (mul_left_cancel (congrArg Subtype.val h)), by
    rintro ⟨y,t,h⟩
    exact ⟨t,Subtype.ext (by simp [h])⟩⟩

instance : (lambdaGraph hp h4).LocallyFinite := fun x => Fintype.ofEquiv _ (neighborEquiv hp h4 x)

theorem lambdaGraph_regular : (lambdaGraph hp h4).IsRegularOfDegree (p+1) := by
  intro x
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr (neighborEquiv hp h4 x),
    card_lpsGeneratorIndex,card_lpsQuaternionShell_eq_prime_add_one hp h4]

theorem lambdaGraph_connected : (lambdaGraph hp h4).Connected := by
  have hw (x : Lambda p) (w : List (LPSGeneratorIndex p)) :
      (lambdaGraph hp h4).Reachable x (x*wordClass hp h4 w) := by
    induction w generalizing x with
    | nil => simp
    | cons t w ih =>
      have ha : (lambdaGraph hp h4).Adj x (x*direction hp h4 t) := ⟨t,by simp⟩
      simpa [mul_assoc] using ha.reachable.trans (ih _)
  constructor
  intro x y
  obtain ⟨w,_,hw'⟩ := exists_reduced_representative hp h4 (x⁻¹*y)
  change wordClass hp h4 w = _ at hw'
  simpa [hw'] using hw x w

private def edgeDirection {x y : Lambda p} (h : (lambdaGraph hp h4).Adj x y) :
    LPSGeneratorIndex p := h.choose

private theorem edge_spec {x y : Lambda p} (h : (lambdaGraph hp h4).Adj x y) :
    direction hp h4 (edgeDirection hp h4 h) = x⁻¹*y := h.choose_spec

private def walkWord {x y : Lambda p} : (lambdaGraph hp h4).Walk x y → List (LPSGeneratorIndex p)
  | .nil => []
  | .cons h w => edgeDirection hp h4 h :: walkWord w

private theorem walkWord_length {x y : Lambda p} (w : (lambdaGraph hp h4).Walk x y) :
    (walkWord hp h4 w).length = w.length := by
  induction w with
  | nil => rfl
  | cons h w ih => simpa [walkWord] using ih

private theorem walkWord_class {x y : Lambda p} (w : (lambdaGraph hp h4).Walk x y) :
    wordClass hp h4 (walkWord hp h4 w) = x⁻¹*y := by
  induction w with
  | nil => simp [walkWord]
  | cons h w ih => simp [walkWord,edge_spec,ih,mul_assoc]

private theorem trail_word_reduced {x y : Lambda p}
    (w : (lambdaGraph hp h4).Walk x y) (hw : w.IsTrail) : LPSWordIsReduced hp.pos (walkWord hp h4 w) := by
  induction w with
  | nil => exact List.IsChain.nil
  | @cons u v z h w ih =>
    have htail := hw.of_cons
    cases w with
    | nil => exact List.IsChain.singleton _
    | @cons v x z h' w =>
      apply List.IsChain.cons_cons
      · intro he
        have hm := congrArg (direction hp h4) he
        rw [edge_spec,direction_conj,edge_spec] at hm
        have hz := congrArg (fun g : Lambda p => v*g) hm
        have hxu : x=u := by simpa only [mul_inv_rev,inv_inv,mul_inv_cancel_left] using hz
        subst x
        apply ((SimpleGraph.Walk.isTrail_cons h (.cons h' w)).mp hw).2
        exact List.mem_cons.mpr (Or.inl Sym2.eq_swap)
      · exact ih htail

include hp h4 in
/-- Powers of any basis direction give infinitely many distinct vertices. -/
theorem lambda_infinite : Infinite (Lambda p) := by
  have hcard : 0 < Fintype.card (BasisLetter hp) := by
    rw [card_basis hp h4]
    have := hp.two_le
    omega
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp hcard
  apply Infinite.of_injective (fun n : ℕ => freeGroupEquiv hp h4 ((FreeGroup.of t)^n))
  intro m n h
  have he := congrArg (fun x : FreeGroup (BasisLetter hp) => x.toWord.length)
    ((freeGroupEquiv hp h4).injective h)
  simpa [FreeGroup.toWord_of_pow] using he

/-- The group acts on its actual (p+1)-regular Cayley tree. -/
theorem lambdaGraph_isTree : (lambdaGraph hp h4).IsTree := by
  refine ⟨lambdaGraph_connected hp h4,?_⟩
  intro x w hw
  have hn : walkWord hp h4 w ≠ [] := by
    intro he
    have hz := walkWord_length hp h4 w
    have hlen := hw.three_le_length
    rw [he] at hz
    simp at hz
    omega
  exact reduced_word_ne_one hp h4 _ (trail_word_reduced hp h4 w hw.isTrail) hn
    (by simpa only [wordClass,inv_mul_cancel] using walkWord_class hp h4 w)

end IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
