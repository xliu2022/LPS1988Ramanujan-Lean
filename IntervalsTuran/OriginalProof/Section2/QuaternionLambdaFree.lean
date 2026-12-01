/- Freeness of the arithmetic group in §3. -/
module
public import IntervalsTuran.OriginalProof.Section2.QuaternionLambdaGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public section
noncomputable section
open scoped Classical
namespace IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ}

/-- Pick one representative of each pair {t,t̄} by any enumeration of the
finite integer shell. The resulting group basis is independent of its ordering. -/
def BasisLetter (hp : p.Prime) :=
  {t : LPSGeneratorIndex p // Fintype.equivFin _ t < Fintype.equivFin _ (lpsGeneratorConjEquiv hp.pos t)}

instance (hp : p.Prime) : Fintype (BasisLetter hp) := by unfold BasisLetter; infer_instance
instance (hp : p.Prime) : DecidableEq (BasisLetter hp) := Classical.decEq _

def signedLetter (hp : p.Prime) (a : BasisLetter hp × Bool) : LPSGeneratorIndex p :=
  if a.2 then a.1.val else lpsGeneratorConjEquiv hp.pos a.1.val

private theorem basis_ne_conj (hp : p.Prime) (x y : BasisLetter hp) :
    x.val ≠ lpsGeneratorConjEquiv hp.pos y.val := by
  intro h
  have hx := x.2
  rw [h,lpsGeneratorConjEquiv_apply_apply] at hx
  exact (lt_asymm hx y.2)

def signedLetterEquiv (hp : p.Prime) : BasisLetter hp × Bool ≃ LPSGeneratorIndex p :=
  Equiv.ofBijective (signedLetter hp) ⟨by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    cases a <;> cases b
    · exact Prod.ext (Subtype.ext ((lpsGeneratorConjEquiv hp.pos).injective h)) rfl
    · exact ((basis_ne_conj hp y x) h.symm).elim
    · exact ((basis_ne_conj hp x y) h).elim
    · exact Prod.ext (Subtype.ext h) rfl, by
    intro t
    let e := Fintype.equivFin (LPSGeneratorIndex p)
    let inv := lpsGeneratorConjEquiv hp.pos
    have hne : e t ≠ e (inv t) := fun h => lpsGeneratorConjEquiv_ne hp t (e.injective h).symm
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨(⟨t,h⟩,true),rfl⟩
    · have hrep : e (inv t) < e (inv (inv t)) := by simpa [inv] using h
      exact ⟨(⟨inv t,hrep⟩,false),lpsGeneratorConjEquiv_apply_apply hp.pos t⟩⟩

theorem card_basis (hp : p.Prime) (h4 : p%4=1) : Fintype.card (BasisLetter hp) = (p+1)/2 := by
  have h := Fintype.card_congr (signedLetterEquiv hp)
  rw [Fintype.card_prod,Fintype.card_bool,card_lpsGeneratorIndex,
    card_lpsQuaternionShell_eq_prime_add_one hp h4] at h
  omega

private theorem signedLetter_flip (hp : p.Prime) (x : BasisLetter hp × Bool) :
    signedLetter hp (x.1,!x.2) = lpsGeneratorConjEquiv hp.pos (signedLetter hp x) := by
  rcases x with ⟨x,b⟩
  cases b <;> simp [signedLetter]

private theorem reduced_to_quaternion (hp : p.Prime) (w : List (BasisLetter hp × Bool))
    (hw : FreeGroup.IsReduced w) : LPSWordIsReduced hp.pos (w.map (signedLetter hp)) := by
  apply List.isChain_map_of_isChain _ _ hw
  intro x y h he
  rw [← signedLetter_flip] at he
  have he' := (signedLetterEquiv hp).injective (show signedLetterEquiv hp y = signedLetterEquiv hp (x.1,!x.2) from he)
  subst y
  have hfalse := h rfl
  change x.2 = !x.2 at hfalse
  cases hx : x.2 <;> rw [hx] at hfalse <;> contradiction

/-- Evaluate free generators in the integral quaternion group. -/
def freeEvaluation (hp : p.Prime) (h4 : p%4=1) : FreeGroup (BasisLetter hp) →* Lambda p :=
  FreeGroup.lift (fun a => classOf p (generator hp h4 a.val))

private theorem signed_eval (hp : p.Prime) (h4 : p%4=1) (a : BasisLetter hp × Bool) :
    (cond a.2 (classOf p (generator hp h4 a.1.val)) (classOf p (generator hp h4 a.1.val))⁻¹)
      = classOf p (generator hp h4 (signedLetter hp a)) := by
  rcases a with ⟨a,b⟩
  cases b <;> rfl

theorem freeEvaluation_mk (hp : p.Prime) (h4 : p%4=1) (w : List (BasisLetter hp × Bool)) :
    freeEvaluation hp h4 (FreeGroup.mk w) = classOf p (wordRepresentative hp h4 (w.map (signedLetter hp))) := by
  rw [freeEvaluation, FreeGroup.lift_mk, wordRepresentative, map_list_prod]
  simp only [List.map_map]
  congr 1
  exact List.map_congr_left (fun x _ => signed_eval hp h4 x)

/-- The free evaluation on one letter from each conjugate pair is bijective. -/
theorem freeEvaluation_bijective (hp : p.Prime) (h4 : p%4=1) :
    Function.Bijective (freeEvaluation hp h4) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro x hx
    by_contra hne
    have hu : x.toWord ≠ [] := fun h => hne (FreeGroup.toWord_eq_nil_iff.mp h)
    have hn : x.toWord.map (signedLetter hp) ≠ [] := by simpa using hu
    have hred := reduced_to_quaternion hp x.toWord FreeGroup.isReduced_toWord
    apply reduced_word_ne_one hp h4 _ hred hn
    rw [← freeEvaluation_mk, FreeGroup.mk_toWord, hx]
  · intro x
    obtain ⟨w,_,hw⟩ := exists_reduced_representative hp h4 x
    refine ⟨FreeGroup.mk (w.map (signedLetterEquiv hp).symm),?_⟩
    rw [freeEvaluation_mk, ← hw]
    congr 2
    change (w.map (signedLetterEquiv hp).symm).map (signedLetterEquiv hp) = w
    simp

/-- The quaternion group Λ(2) is free of rank (p+1)/2. -/
def freeGroupEquiv (hp : p.Prime) (h4 : p%4=1) : FreeGroup (BasisLetter hp) ≃* Lambda p :=
  MulEquiv.ofBijective (freeEvaluation hp h4) (freeEvaluation_bijective hp h4)

end IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
