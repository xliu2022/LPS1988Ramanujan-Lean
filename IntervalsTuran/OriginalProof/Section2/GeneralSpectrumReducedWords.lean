/-
Copyright (c) 2026 QudeLeap and Xizhi Liu. Released under Apache 2.0.
The reduced-sphere argument is adapted from QudeLeap/Lean-QECert,
commit c0ff74952c65b48e2ba5430fc4dfa4459d120440, as recorded in the
project's QECertTheta provenance. Here labels live in an arbitrary finite
group and may have multiplicity.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSQuaternionFactorization
@[expose] public section
noncomputable section
open scoped MatrixGroups BigOperators
namespace IntervalsTuran.OriginalProof.Section2.LabelledHecke
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]

structure Labels (p : ℕ) (G : Type) [Group G] where
  degreePrime : p.Prime
  degreeModFour : p % 4 = 1
  label : LPSGeneratorIndex p → G
  conjugate : ∀ t, label (lpsGeneratorConjEquiv degreePrime.pos t) = (label t)⁻¹

attribute [local simp] Labels.conjugate

/-- Group-algebra sum of the finite reduced-word sphere. -/
noncomputable def generalLpsReducedWordElement
    (a : Labels p G) (n : ℕ) :
    MonoidAlgebra ℂ G :=
  ∑ word ∈ lpsReducedWords a.degreePrime.pos n,
    MonoidAlgebra.single
      (cayleyVectorWordProduct (a.label) word) 1

/-- Subtype-sum presentation of the reduced-word sphere. -/
theorem generalLpsReducedWordElement_eq_sum
    (a : Labels p G) (n : ℕ) :
    generalLpsReducedWordElement a n =
      ∑ word : LPSReducedWord a.degreePrime.pos n,
        MonoidAlgebra.single
          (cayleyVectorWordProduct (a.label) word.1) 1 := by
  classical
  rw [generalLpsReducedWordElement]
  exact Finset.sum_subtype
    (lpsReducedWords a.degreePrime.pos n)
    (fun word => mem_lpsReducedWords_iff _ word)
    (fun word => MonoidAlgebra.single
      (cayleyVectorWordProduct (a.label) word) 1)

@[simp] theorem generalCayleyVectorWordProduct_lpsReducedWordPrefixEquiv
    (a : Labels p G) (n : ℕ)
    (pair : {pair : LPSGeneratorIndex p ×
        LPSReducedWord a.degreePrime.pos (n + 1) //
      pair.1 ∈ lpsReducedSuccessors
        a.degreePrime.pos pair.2.1.head}) :
    cayleyVectorWordProduct (a.label)
        (lpsReducedWordPrefixEquiv a.degreePrime n pair).1 =
      a.label pair.1.1 *
        cayleyVectorWordProduct (a.label) pair.1.2.1 := by
  exact cayleyVectorWordProduct_cons _ _ _

/-- Prefixing a letter and then its conjugate cancels in the finite LPS
vertex group.  This is the algebraic half of the non-backtracking Hecke
recurrence. -/
@[simp] theorem generalCayleyVectorWordProduct_lps_backtrack
    (a : Labels p G) (t : LPSGeneratorIndex p) {n : ℕ}
    (tail : List.Vector (LPSGeneratorIndex p) n) :
    cayleyVectorWordProduct (a.label)
        (t ::ᵥ (lpsGeneratorConjEquiv a.degreePrime.pos t ::ᵥ tail)) =
      cayleyVectorWordProduct (a.label) tail := by
  simp [cayleyVectorWordProduct_cons]

/-- Product carried by the canonical forbidden prefix reduces to the tail of
the reduced word. -/
@[simp] theorem generalLpsBacktrackingPrefixEquiv_symm_product
    (a : Labels p G) (n : ℕ)
    (word : LPSReducedWord a.degreePrime.pos (n + 1)) :
    a.label
        ((lpsBacktrackingPrefixEquiv a.degreePrime n).symm word).1.1 *
      cayleyVectorWordProduct (a.label)
        ((lpsBacktrackingPrefixEquiv a.degreePrime n).symm word).1.2.1 =
      cayleyVectorWordProduct (a.label) word.1.tail := by
  change a.label
        (lpsGeneratorConjEquiv a.degreePrime.pos word.1.head) *
      cayleyVectorWordProduct (a.label) word.1 = _
  rw [← cayleyVectorWordProduct_cons,
    ← List.Vector.cons_head_tail word.1]
  simpa using generalCayleyVectorWordProduct_lps_backtrack a
    (lpsGeneratorConjEquiv a.degreePrime.pos word.1.head) word.1.tail

/-- Summing the products left after one immediate backtrack gives exactly
`p` copies of the preceding reduced sphere. -/
theorem generalSum_lpsReducedWord_tail_add_two
    (a : Labels p G) (n : ℕ) :
    (∑ word : LPSReducedWord a.degreePrime.pos (n + 2),
      MonoidAlgebra.single
        (cayleyVectorWordProduct (a.label) word.1.tail) (1 : ℂ)) =
      p • generalLpsReducedWordElement a (n + 1) := by
  classical
  rw [generalLpsReducedWordElement_eq_sum]
  let e := lpsReducedWordConsEquiv a.degreePrime n
  let sigmaEquiv := Equiv.subtypeProdEquivSigmaSubtype fun
    (tail : LPSReducedWord a.degreePrime.pos (n + 1))
    (t : LPSGeneratorIndex p) =>
      t ∈ lpsReducedSuccessors a.degreePrime.pos tail.1.head
  calc
    (∑ word : LPSReducedWord a.degreePrime.pos (n + 2),
        MonoidAlgebra.single
          (cayleyVectorWordProduct (a.label) word.1.tail) (1 : ℂ)) =
        ∑ pair,
          MonoidAlgebra.single
            (cayleyVectorWordProduct (a.label)
              ((e.symm pair).1.tail)) (1 : ℂ) := by
                exact (Equiv.sum_comp e.symm _).symm
    _ = ∑ pair : {pair :
          LPSReducedWord a.degreePrime.pos (n + 1) × LPSGeneratorIndex p //
          pair.2 ∈ lpsReducedSuccessors
            a.degreePrime.pos pair.1.1.head},
          MonoidAlgebra.single
            (cayleyVectorWordProduct (a.label) pair.1.1.1) (1 : ℂ) := by
              apply Finset.sum_congr rfl
              intro pair _hpair
              rw [show e = lpsReducedWordConsEquiv a.degreePrime n by rfl,
                lpsReducedWordConsEquiv_symm_tail]
    _ = ∑ pair : Σ tail : LPSReducedWord a.degreePrime.pos (n + 1),
          {t // t ∈ lpsReducedSuccessors
            a.degreePrime.pos tail.1.head},
          MonoidAlgebra.single
            (cayleyVectorWordProduct (a.label) pair.1.1) (1 : ℂ) := by
              change (∑ x, MonoidAlgebra.single
                  (cayleyVectorWordProduct (a.label)
                    (sigmaEquiv x).1.1) (1 : ℂ)) = _
              exact Equiv.sum_comp sigmaEquiv
                (fun pair : Σ tail : LPSReducedWord
                    a.degreePrime.pos (n + 1),
                    {t // t ∈ lpsReducedSuccessors
                      a.degreePrime.pos tail.1.head} =>
                  MonoidAlgebra.single
                    (cayleyVectorWordProduct
                      (a.label) pair.1.1) (1 : ℂ))
    _ = ∑ tail : LPSReducedWord a.degreePrime.pos (n + 1),
          ∑ _t : {t // t ∈ lpsReducedSuccessors
            a.degreePrime.pos tail.1.head},
            MonoidAlgebra.single
              (cayleyVectorWordProduct (a.label) tail.1) (1 : ℂ) := by
                rw [Fintype.sum_sigma]
    _ = p • ∑ tail : LPSReducedWord a.degreePrime.pos (n + 1),
          MonoidAlgebra.single
            (cayleyVectorWordProduct (a.label) tail.1) (1 : ℂ) := by
              have hcard (tail : LPSReducedWord
                  a.degreePrime.pos (n + 1)) :
                  Fintype.card {t // t ∈ lpsReducedSuccessors
                    a.degreePrime.pos tail.1.head} = p := by
                simpa only [Fintype.card_coe] using
                  card_lpsReducedSuccessors
                    a.degreePrime a.degreeModFour tail.1.head
              rw [Finset.smul_sum]
              apply Finset.sum_congr rfl
              intro tail _htail
              rw [Finset.sum_const, Finset.card_univ, hcard tail]

/-- Whether a generator can prefix a reduced word without backtracking. -/
def generalLPSPrefixIsReduced (a : Labels p G) (n : ℕ)
    (pair : LPSGeneratorIndex p ×
      LPSReducedWord a.degreePrime.pos (n + 1)) : Prop :=
  pair.1 ∈ lpsReducedSuccessors a.degreePrime.pos pair.2.1.head

noncomputable instance (a : Labels p G) (n : ℕ)
    (pair : LPSGeneratorIndex p ×
      LPSReducedWord a.degreePrime.pos (n + 1)) :
    Decidable (generalLPSPrefixIsReduced a n pair) :=
  Classical.propDecidable _

/-- Prefix equivalence with the named prefix predicate as its exact domain. -/
noncomputable def generalLpsPrefixIsReducedEquiv
    (a : Labels p G) (n : ℕ) :
    {pair : LPSGeneratorIndex p ×
        LPSReducedWord a.degreePrime.pos (n + 1) //
      generalLPSPrefixIsReduced a n pair} ≃
      LPSReducedWord a.degreePrime.pos (n + 2) :=
  lpsReducedWordPrefixEquiv a.degreePrime n

/-- Forbidden-prefix equivalence with the named prefix predicate as its exact
domain. -/
noncomputable def generalLpsPrefixIsBacktrackingEquiv
    (a : Labels p G) (n : ℕ) :
    {pair : LPSGeneratorIndex p ×
        LPSReducedWord a.degreePrime.pos (n + 1) //
      ¬generalLPSPrefixIsReduced a n pair} ≃
      LPSReducedWord a.degreePrime.pos (n + 1) :=
  lpsBacktrackingPrefixEquiv a.degreePrime n

/-- Group-algebra contribution of a generator prefixed to a reduced word. -/
noncomputable def generalLpsPrefixTerm (a : Labels p G) {n : ℕ}
    (pair : LPSGeneratorIndex p ×
      LPSReducedWord a.degreePrime.pos n) :
    MonoidAlgebra ℂ G :=
  MonoidAlgebra.single
    (a.label pair.1 *
      cayleyVectorWordProduct (a.label) pair.2.1) 1

@[simp] theorem generalLpsPrefixTerm_reducedPrefixEquiv
    (a : Labels p G) (n : ℕ)
    (pair : {pair : LPSGeneratorIndex p ×
        LPSReducedWord a.degreePrime.pos (n + 1) //
      generalLPSPrefixIsReduced a n pair}) :
    generalLpsPrefixTerm a pair.1 =
      MonoidAlgebra.single
        (cayleyVectorWordProduct (a.label)
          (lpsReducedWordPrefixEquiv a.degreePrime n pair).1) 1 := by
  apply congrArg (fun g => MonoidAlgebra.single g (1 : ℂ))
  exact (generalCayleyVectorWordProduct_lpsReducedWordPrefixEquiv
    a n pair).symm

@[simp] theorem generalLpsPrefixTerm_backtrackingPrefixEquiv_symm
    (a : Labels p G) (n : ℕ)
    (word : LPSReducedWord a.degreePrime.pos (n + 1)) :
    generalLpsPrefixTerm a
        ((lpsBacktrackingPrefixEquiv a.degreePrime n).symm word).1 =
      MonoidAlgebra.single
        (cayleyVectorWordProduct (a.label) word.1.tail) 1 := by
  apply congrArg (fun g => MonoidAlgebra.single g (1 : ℂ))
  exact generalLpsBacktrackingPrefixEquiv_symm_product a n word

/-- The non-backtracking part of a prefixed sphere is the next sphere. -/
theorem generalSum_lpsPrefixTerm_filter_reduced
    (a : Labels p G) (n : ℕ) :
    (∑ pair ∈ Finset.univ with generalLPSPrefixIsReduced a n pair,
      generalLpsPrefixTerm a pair) =
      generalLpsReducedWordElement a (n + 2) := by
  classical
  calc
    (∑ pair ∈ Finset.univ with generalLPSPrefixIsReduced a n pair,
        generalLpsPrefixTerm a pair) =
        ∑ pair : {pair // generalLPSPrefixIsReduced a n pair},
          generalLpsPrefixTerm a pair.1 := by
            exact Finset.sum_subtype
              (Finset.univ.filter (generalLPSPrefixIsReduced a n))
              (fun pair => by simp) (generalLpsPrefixTerm a)
    _ = ∑ word : LPSReducedWord a.degreePrime.pos (n + 2),
        MonoidAlgebra.single
          (cayleyVectorWordProduct (a.label) word.1) 1 := by
            let prefixEquiv := generalLpsPrefixIsReducedEquiv a n
            calc
              (∑ pair : {pair // generalLPSPrefixIsReduced a n pair},
                  generalLpsPrefixTerm a pair.1) =
                  ∑ pair, MonoidAlgebra.single
                    (cayleyVectorWordProduct (a.label)
                      (prefixEquiv pair).1) (1 : ℂ) := by
                        apply Finset.sum_congr rfl
                        intro pair _hpair
                        exact generalLpsPrefixTerm_reducedPrefixEquiv a n pair
              _ = _ := Equiv.sum_comp prefixEquiv
                (fun word : LPSReducedWord a.degreePrime.pos (n + 2) =>
                  MonoidAlgebra.single
                    (cayleyVectorWordProduct
                      (a.label) word.1) (1 : ℂ))
    _ = generalLpsReducedWordElement a (n + 2) :=
      (generalLpsReducedWordElement_eq_sum a (n + 2)).symm

/-- The backtracking part of a prefixed sphere is `p` copies of the sphere
two radii below. -/
theorem generalSum_lpsPrefixTerm_filter_backtracking_add_two
    (a : Labels p G) (n : ℕ) :
    (∑ pair ∈ Finset.univ with ¬generalLPSPrefixIsReduced a (n + 1) pair,
      generalLpsPrefixTerm a pair) =
      p • generalLpsReducedWordElement a (n + 1) := by
  classical
  let backtrackEquiv := generalLpsPrefixIsBacktrackingEquiv a (n + 1)
  calc
    (∑ pair ∈ Finset.univ with ¬generalLPSPrefixIsReduced a (n + 1) pair,
        generalLpsPrefixTerm a pair) =
        ∑ pair : {pair : LPSGeneratorIndex p ×
        LPSReducedWord a.degreePrime.pos (n + 2) //
        ¬generalLPSPrefixIsReduced a (n + 1) pair},
          generalLpsPrefixTerm a pair.1 := by
            exact Finset.sum_subtype
              (Finset.univ.filter fun pair =>
                ¬generalLPSPrefixIsReduced a (n + 1) pair)
              (fun pair => by simp) (generalLpsPrefixTerm a)
    _ = ∑ word : LPSReducedWord a.degreePrime.pos (n + 2),
          MonoidAlgebra.single
            (cayleyVectorWordProduct
              (a.label) word.1.tail) 1 := by
            calc
              (∑ pair : {pair : LPSGeneratorIndex p ×
                  LPSReducedWord a.degreePrime.pos (n + 2) //
                  ¬generalLPSPrefixIsReduced a (n + 1) pair},
                  generalLpsPrefixTerm a pair.1) =
                  ∑ word, generalLpsPrefixTerm a
                    (backtrackEquiv.symm word).1 := by
                      exact (Equiv.sum_comp backtrackEquiv.symm
                        (fun pair => generalLpsPrefixTerm a pair.1)).symm
              _ = _ := by
                apply Finset.sum_congr rfl
                intro word _hword
                exact generalLpsPrefixTerm_backtrackingPrefixEquiv_symm
                  a (n + 1) word
    _ = p • generalLpsReducedWordElement a (n + 1) :=
      generalSum_lpsReducedWord_tail_add_two a n

/-- Exact non-backtracking recurrence in the finite LPS group algebra.  The
coefficient `p` is proved by the reduced-prefix fibre count above. -/
theorem generalCayleyGeneratorSum_mul_lpsReducedWordElement_add_two
    (a : Labels p G) (n : ℕ) :
    cayleyGeneratorSum (a.label) *
        generalLpsReducedWordElement a (n + 2) =
      generalLpsReducedWordElement a (n + 3) +
        p • generalLpsReducedWordElement a (n + 1) := by
  classical
  rw [cayleyGeneratorSum, generalLpsReducedWordElement_eq_sum,
    Finset.sum_mul]
  simp only [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  rw [← Fintype.sum_prod_type
    (fun pair : LPSGeneratorIndex p ×
        LPSReducedWord a.degreePrime.pos (n + 2) =>
      MonoidAlgebra.single
        (a.label pair.1 *
          cayleyVectorWordProduct (a.label) pair.2.1)
        (1 : ℂ))]
  change (∑ pair, generalLpsPrefixTerm a pair) = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (generalLPSPrefixIsReduced a (n + 1)) (generalLpsPrefixTerm a),
    generalSum_lpsPrefixTerm_filter_reduced a (n + 1),
    generalSum_lpsPrefixTerm_filter_backtracking_add_two a n]

/-- A coefficient of the reduced-word element counts reduced words with the
chosen finite group product. -/
theorem generalCoeff_lpsReducedWordElement
    (a : Labels p G) (n : ℕ)
    (g : G) :
    (generalLpsReducedWordElement a n).coeff g =
      (((lpsReducedWords a.degreePrime.pos n).filter fun word =>
        cayleyVectorWordProduct (a.label) word = g).card : ℂ) := by
  classical
  rw [generalLpsReducedWordElement, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_boole]

/-- Reduced words of length `n` that close at the identity in the finite LPS
Cayley graph. -/
noncomputable def generalLpsClosedReducedWords
    (a : Labels p G) (n : ℕ) :
    Finset (List.Vector (LPSGeneratorIndex p) n) :=
  (lpsReducedWords a.degreePrime.pos n).filter fun word =>
    cayleyVectorWordProduct (a.label) word = 1

theorem generalMem_lpsClosedReducedWords_iff
    (a : Labels p G) {n : ℕ}
    (word : List.Vector (LPSGeneratorIndex p) n) :
    word ∈ generalLpsClosedReducedWords a n ↔
      LPSWordIsReduced a.degreePrime.pos word.1 ∧
        cayleyVectorWordProduct (a.label) word = 1 := by
  simp [generalLpsClosedReducedWords, mem_lpsReducedWords_iff]

/-- The identity coefficient of a reduced-word sphere is its number of closed
reduced words. -/
theorem generalCoeff_lpsReducedWordElement_one
    (a : Labels p G) (n : ℕ) :
    (generalLpsReducedWordElement a n).coeff 1 =
      ((generalLpsClosedReducedWords a n).card : ℂ) := by
  simpa [generalLpsClosedReducedWords] using
    generalCoeff_lpsReducedWordElement a n (1 : G)

/-- The alternating reduced spheres occurring in the LPS Hecke operator
`L_n = S_n + S_{n-2} + ⋯`. -/
noncomputable def generalLpsAlternatingReducedWordElement
    (a : Labels p G) : ℕ →
    MonoidAlgebra ℂ G
  | 0 => generalLpsReducedWordElement a 0
  | 1 => generalLpsReducedWordElement a 1
  | n + 2 => generalLpsReducedWordElement a (n + 2) +
      generalLpsAlternatingReducedWordElement a n

/-- Number of closed reduced words in the alternating LPS spheres of parity
`n`.  This is the finite Cayley-graph quantity denoted `L_n(e,e)` in LPS. -/
noncomputable def generalLpsAlternatingClosedReducedWordCount
    (a : Labels p G) : ℕ → ℕ
  | 0 => (generalLpsClosedReducedWords a 0).card
  | 1 => (generalLpsClosedReducedWords a 1).card
  | n + 2 => (generalLpsClosedReducedWords a (n + 2)).card +
      generalLpsAlternatingClosedReducedWordCount a n

/-- The identity coefficient of the alternating reduced-sphere element is the
LPS closed-walk count `L_n(e,e)`. -/
theorem generalCoeff_lpsAlternatingReducedWordElement_one
    (a : Labels p G) (n : ℕ) :
    (generalLpsAlternatingReducedWordElement a n).coeff 1 =
      (generalLpsAlternatingClosedReducedWordCount a n : ℂ) := by
  classical
  induction n using Nat.twoStepInduction with
  | zero => simp [generalLpsAlternatingReducedWordElement,
      generalLpsAlternatingClosedReducedWordCount,
      generalCoeff_lpsReducedWordElement_one]
  | one => simp [generalLpsAlternatingReducedWordElement,
      generalLpsAlternatingClosedReducedWordCount,
      generalCoeff_lpsReducedWordElement_one]
  | more m hm _hmOne =>
    rw [generalLpsAlternatingReducedWordElement,
      generalLpsAlternatingClosedReducedWordCount, MonoidAlgebra.coeff_add]
    change (generalLpsReducedWordElement a (m + 2)).coeff 1 +
      (generalLpsAlternatingReducedWordElement a m).coeff 1 = _
    rw [generalCoeff_lpsReducedWordElement_one, hm]
    exact_mod_cast rfl

@[simp] theorem generalLpsReducedWordElement_zero
    (a : Labels p G) :
    generalLpsReducedWordElement a 0 = 1 := by
  classical
  rw [generalLpsReducedWordElement, lpsReducedWords]
  simp only [Finset.sum_filter]
  have hall : ∀ word : List.Vector (LPSGeneratorIndex p) 0,
      LPSWordIsReduced a.degreePrime.pos word.1 := by
    intro word
    have hnil : word.1 = [] := List.eq_nil_of_length_eq_zero word.2
    rw [hnil]
    exact lpsWordIsReduced_nil (p := p) a.degreePrime.pos
  simp_rw [hall]
  simp only [if_true]
  change cayleyWordElement (a.label) 0 = 1
  exact cayleyWordElement_zero _

@[simp] theorem generalLpsReducedWordElement_one
    (a : Labels p G) :
    generalLpsReducedWordElement a 1 =
      cayleyGeneratorSum (a.label) := by
  classical
  rw [generalLpsReducedWordElement, lpsReducedWords]
  simp only [Finset.sum_filter]
  have hall : ∀ word : List.Vector (LPSGeneratorIndex p) 1,
      LPSWordIsReduced a.degreePrime.pos word.1 := by
    intro word
    have hlength := word.2
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hlength
    rw [ht]
    exact lpsWordIsReduced_singleton _ _
  simp_rw [hall]
  simp only [if_true]
  change cayleyWordElement (a.label) 1 =
    cayleyGeneratorSum (a.label)
  rw [cayleyWordElement_eq_pow, pow_one]

/-- At radius one, the backtracking fibre has `p+1` choices because there is
no preceding letter to exclude. -/
theorem generalSum_lpsPrefixTerm_filter_backtracking_zero
    (a : Labels p G) :
    (∑ pair ∈ Finset.univ with ¬generalLPSPrefixIsReduced a 0 pair,
      generalLpsPrefixTerm a pair) =
      (p + 1) • generalLpsReducedWordElement a 0 := by
  classical
  let backtrackEquiv := generalLpsPrefixIsBacktrackingEquiv a 0
  have hcard : Fintype.card
      (LPSReducedWord a.degreePrime.pos 1) = p + 1 := by
    rw [← card_lpsReducedWords_eq_fintype_card,
      card_lpsReducedWords_one a.degreePrime a.degreeModFour]
  calc
    (∑ pair ∈ Finset.univ with ¬generalLPSPrefixIsReduced a 0 pair,
        generalLpsPrefixTerm a pair) =
        ∑ pair : {pair : LPSGeneratorIndex p ×
            LPSReducedWord a.degreePrime.pos 1 //
          ¬generalLPSPrefixIsReduced a 0 pair},
          generalLpsPrefixTerm a pair.1 := by
            exact Finset.sum_subtype
              (Finset.univ.filter fun pair =>
                ¬generalLPSPrefixIsReduced a 0 pair)
              (fun pair => by simp) (generalLpsPrefixTerm a)
    _ = ∑ word : LPSReducedWord a.degreePrime.pos 1,
          MonoidAlgebra.single
            (cayleyVectorWordProduct
              (a.label) word.1.tail) 1 := by
            calc
              (∑ pair : {pair : LPSGeneratorIndex p ×
                  LPSReducedWord a.degreePrime.pos 1 //
                  ¬generalLPSPrefixIsReduced a 0 pair},
                  generalLpsPrefixTerm a pair.1) =
                  ∑ word, generalLpsPrefixTerm a
                    (backtrackEquiv.symm word).1 := by
                      exact (Equiv.sum_comp backtrackEquiv.symm
                        (fun pair => generalLpsPrefixTerm a pair.1)).symm
              _ = _ := by
                apply Finset.sum_congr rfl
                intro word _hword
                exact generalLpsPrefixTerm_backtrackingPrefixEquiv_symm a 0 word
    _ = ∑ _word : LPSReducedWord a.degreePrime.pos 1,
          (1 : MonoidAlgebra ℂ G) := by
            apply Finset.sum_congr rfl
            intro word _hword
            rw [List.Vector.singleton_tail word.1]
            rfl
    _ = (p + 1) • (1 : MonoidAlgebra ℂ G) := by
      rw [Finset.sum_const, Finset.card_univ, hcard]
    _ = (p + 1) • generalLpsReducedWordElement a 0 := by simp

/-- Exceptional first non-backtracking recurrence at the root of the
`(p+1)`-regular tree. -/
theorem generalCayleyGeneratorSum_mul_lpsReducedWordElement_one
    (a : Labels p G) :
    cayleyGeneratorSum (a.label) *
        generalLpsReducedWordElement a 1 =
      generalLpsReducedWordElement a 2 +
        (p + 1) • generalLpsReducedWordElement a 0 := by
  classical
  rw [cayleyGeneratorSum, generalLpsReducedWordElement_eq_sum,
    Finset.sum_mul]
  simp only [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  rw [← Fintype.sum_prod_type
    (fun pair : LPSGeneratorIndex p ×
        LPSReducedWord a.degreePrime.pos 1 =>
      MonoidAlgebra.single
        (a.label pair.1 *
          cayleyVectorWordProduct (a.label) pair.2.1)
        (1 : ℂ))]
  change (∑ pair, generalLpsPrefixTerm a pair) = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (generalLPSPrefixIsReduced a 0) (generalLpsPrefixTerm a),
    generalSum_lpsPrefixTerm_filter_reduced a 0,
    generalSum_lpsPrefixTerm_filter_backtracking_zero a]

@[simp] theorem generalLpsAlternatingReducedWordElement_zero
    (a : Labels p G) :
    generalLpsAlternatingReducedWordElement a 0 = 1 := by
  simp [generalLpsAlternatingReducedWordElement]

@[simp] theorem generalLpsAlternatingReducedWordElement_one
    (a : Labels p G) :
    generalLpsAlternatingReducedWordElement a 1 =
      cayleyGeneratorSum (a.label) := by
  simp [generalLpsAlternatingReducedWordElement]

/-- The alternating reduced spheres satisfy the exact LPS Hecke recurrence. -/
theorem generalCayleyGeneratorSum_mul_lpsAlternatingReducedWordElement_add_one
    (a : Labels p G) (n : ℕ) :
    cayleyGeneratorSum (a.label) *
        generalLpsAlternatingReducedWordElement a (n + 1) =
      generalLpsAlternatingReducedWordElement a (n + 2) +
        p • generalLpsAlternatingReducedWordElement a n := by
  induction n using Nat.twoStepInduction with
  | zero =>
      simp only [generalLpsAlternatingReducedWordElement]
      rw [generalCayleyGeneratorSum_mul_lpsReducedWordElement_one]
      simp [add_assoc, add_comm]
  | one =>
      simp only [generalLpsAlternatingReducedWordElement]
      rw [mul_add,
        generalCayleyGeneratorSum_mul_lpsReducedWordElement_add_two a 0]
      simp [add_comm, add_left_comm]
  | more n hn _hnOne =>
      simp only [generalLpsAlternatingReducedWordElement]
      rw [mul_add,
        generalCayleyGeneratorSum_mul_lpsReducedWordElement_add_two a (n + 1),
        hn, nsmul_add]
      rw [show generalLpsAlternatingReducedWordElement a (n + 2) =
        generalLpsReducedWordElement a (n + 2) +
          generalLpsAlternatingReducedWordElement a n by rfl]
      simp only [Nat.add_assoc, Nat.reduceAdd]
      abel_nf

/-- Every finite LPS Hecke element commutes with the generator sum at which
its defining polynomial is evaluated. -/
theorem generalLpsFiniteHeckeElement_commute_generatorSum
    (a : Labels p G) (n : ℕ) :
    Commute (cayleyHeckeElement a.label (p:ℂ) n)
      (cayleyGeneratorSum (a.label)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n hn hnOne =>
      rw [show n + 2 = n + 2 by rfl,
        cayleyHeckeElement_add_two]
      apply Commute.sub_left
      · exact hnOne.mul_left (Commute.refl _)
      · exact (Algebra.commute_algebraMap_left _ _).mul_left hn

/-- Left-handed form of the finite Hecke recurrence. -/
theorem generalLpsFiniteHeckeElement_add_two_left
    (a : Labels p G) (n : ℕ) :
    cayleyHeckeElement a.label (p:ℂ) (n + 2) =
      cayleyGeneratorSum (a.label) *
          cayleyHeckeElement a.label (p:ℂ) (n + 1) -
        algebraMap ℂ (MonoidAlgebra ℂ G) (p : ℂ) *
          cayleyHeckeElement a.label (p:ℂ) n := by
  rw [cayleyHeckeElement_add_two]
  rw [(generalLpsFiniteHeckeElement_commute_generatorSum a (n + 1)).eq]

/-- Subtractive form of the alternating-sphere Hecke recurrence. -/
theorem generalLpsAlternatingReducedWordElement_add_two
    (a : Labels p G) (n : ℕ) :
    generalLpsAlternatingReducedWordElement a (n + 2) =
      cayleyGeneratorSum (a.label) *
          generalLpsAlternatingReducedWordElement a (n + 1) -
        algebraMap ℂ (MonoidAlgebra ℂ G) (p : ℂ) *
          generalLpsAlternatingReducedWordElement a n := by
  have hrec :=
    generalCayleyGeneratorSum_mul_lpsAlternatingReducedWordElement_add_one a n
  have hscalar :
      algebraMap ℂ (MonoidAlgebra ℂ G) (p : ℂ) *
          generalLpsAlternatingReducedWordElement a n =
        p • generalLpsAlternatingReducedWordElement a n := by
    rw [← Algebra.smul_def,
      Nat.cast_smul_eq_nsmul ℂ p]
  rw [hscalar]
  exact (eq_sub_iff_add_eq).2 hrec.symm

/-- The finite Hecke element is exactly the alternating sum of reduced-word
spheres `S_n + S_{n-2} + ⋯`. -/
theorem generalLpsFiniteHeckeElement_eq_lpsAlternatingReducedWordElement
    (a : Labels p G) (n : ℕ) :
    cayleyHeckeElement a.label (p:ℂ) n =
      generalLpsAlternatingReducedWordElement a n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n hn hnOne =>
      rw [generalLpsFiniteHeckeElement_add_two_left,
        generalLpsAlternatingReducedWordElement_add_two, hn, hnOne]

/-- Exact finite LPS trace count: the identity coefficient of the Hecke
element is `L_n(e,e)`, the number of closed words in the alternating reduced
spheres. -/
theorem generalCoeff_lpsFiniteHeckeElement_one_eq_alternatingClosedReducedWordCount
    (a : Labels p G) (n : ℕ) :
    (cayleyHeckeElement a.label (p:ℂ) n).coeff 1 =
      (generalLpsAlternatingClosedReducedWordCount a n : ℂ) := by
  rw [generalLpsFiniteHeckeElement_eq_lpsAlternatingReducedWordElement,
    generalCoeff_lpsAlternatingReducedWordElement_one]


end IntervalsTuran.OriginalProof.Section2.LabelledHecke
