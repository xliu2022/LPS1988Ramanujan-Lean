/-
Copyright (c) 2026 QudeLeap and Xizhi Liu. Released under Apache 2.0.
The signed normal-form count adapts the project's pinned Lean-QECert
LPSTraceNormalForm (commit c0ff74952c65b48e2ba5430fc4dfa4459d120440)
to either projective quotient. Quaternion factorization is shared.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumReducedWords

@[expose] public section
noncomputable section
open scoped MatrixGroups BigOperators
namespace IntervalsTuran.OriginalProof.Section2.LabelledHecke
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- The arithmetic data needed by the quaternion count. The closure condition
says exactly that a product reduces to a scalar projectively; it imposes no
generation or spectral hypothesis. -/
structure ProjectiveQuotient (p : ℕ) (G : Type) [Group G] extends Labels p G where
  q : ℕ
  prime : q.Prime
  modFour : q%4=1
  distinct : p ≠ q
  scalar_criterion : ∀ w : List (LPSGeneratorIndex p), (w.map label).prod = 1 ↔
    (q : ℤ) ∣ (lpsQuaternionWordProduct w).b ∧ (q : ℤ) ∣ (lpsQuaternionWordProduct w).c ∧
    (q : ℤ) ∣ (lpsQuaternionWordProduct w).d

abbrev auxiliaryPrime (a : ProjectiveQuotient p G) :=
  lpsResiduePrimeSequence a.degreePrime a.degreeModFour 0

def projectiveProduct (a : ProjectiveQuotient p G) (w : List (LPSGeneratorIndex p)) : G :=
  (w.map a.label).prod

private theorem quotientLps_degree_coprime_two_mul_residue
    (a : ProjectiveQuotient p G) : Nat.Coprime p (2 * a.q) := by
  have hpNeTwo : p ≠ 2 := by
    have hp4 := a.degreeModFour
    omega
  have hpTwo : Nat.Coprime p 2 :=
    Nat.coprime_two_right.mpr (a.degreePrime.odd_of_ne_two hpNeTwo)
  have hpq := (Nat.coprime_primes a.degreePrime a.prime).mpr a.distinct
  exact hpTwo.mul_right hpq

private theorem quotientTwo_mul_residue_dvd_degree_mul_iff
    (a : ProjectiveQuotient p G) (x : ℤ) :
    ((2 * a.q : ℕ) : ℤ) ∣ (p : ℤ) * x ↔
      ((2 * a.q : ℕ) : ℤ) ∣ x := by
  have hcoprimeNat := (quotientLps_degree_coprime_two_mul_residue a).symm
  have hcoprime : IsCoprime (((2 * a.q : ℕ) : ℤ)) (p : ℤ) :=
    hcoprimeNat.isCoprime
  constructor
  · intro h
    exact hcoprime.dvd_of_dvd_mul_right (by simpa [mul_comm] using h)
  · rintro ⟨y, rfl⟩
    refine ⟨(p : ℤ) * y, ?_⟩
    ring

private theorem quotientTwo_mul_residue_dvd_scale_iff
    (a : ProjectiveQuotient p G) (t : LPSQuaternion) :
    (((2 * a.q : ℕ) : ℤ) ∣ (lpsScaleQuaternion (p : ℤ) t).b ↔
        ((2 * a.q : ℕ) : ℤ) ∣ t.b) ∧
      (((2 * a.q : ℕ) : ℤ) ∣ (lpsScaleQuaternion (p : ℤ) t).c ↔
        ((2 * a.q : ℕ) : ℤ) ∣ t.c) ∧
      (((2 * a.q : ℕ) : ℤ) ∣ (lpsScaleQuaternion (p : ℤ) t).d ↔
        ((2 * a.q : ℕ) : ℤ) ∣ t.d) := by
  exact ⟨quotientTwo_mul_residue_dvd_degree_mul_iff a t.b,
    quotientTwo_mul_residue_dvd_degree_mul_iff a t.c,
    quotientTwo_mul_residue_dvd_degree_mul_iff a t.d⟩

private theorem quotientDvd_normalizeFirstSign_iff
    (m : ℤ) (t : LPSQuaternion) :
    (m ∣ (lpsNormalizeFirstSign t).b ↔ m ∣ t.b) ∧
      (m ∣ (lpsNormalizeFirstSign t).c ↔ m ∣ t.c) ∧
      (m ∣ (lpsNormalizeFirstSign t).d ↔ m ∣ t.d) := by
  by_cases h : 0 < t.a
  · simp [lpsNormalizeFirstSign, h]
  · simp [lpsNormalizeFirstSign, h]

/-- The finite `PSL` product attached to an alternating reduced-word normal
form; central powers of `p` do not contribute to this projective product. -/
noncomputable def quotientLpsAlternatingPSLWordProduct
    (a : ProjectiveQuotient p G) :
    (n : ℕ) → LPSAlternatingReducedWord a.degreePrime.pos n →
      G
  | 0, word => projectiveProduct a word.1.1
  | 1, word => projectiveProduct a word.1.1
  | _n + 2, Sum.inl word => projectiveProduct a word.1.1
  | n + 2, Sum.inr word => quotientLpsAlternatingPSLWordProduct a n word

private theorem quotientLpsPSLWordProduct_eq_one_iff_imaginary_dvd
    (a : ProjectiveQuotient p G) {n : ℕ}
    (word : LPSReducedWord a.degreePrime.pos n) :
    projectiveProduct a word.1.1 = 1 ↔
      ((2 * a.q : ℕ) : ℤ) ∣ (lpsQuaternionWordProduct word.1.1).b ∧
        ((2 * a.q : ℕ) : ℤ) ∣ (lpsQuaternionWordProduct word.1.1).c ∧
          ((2 * a.q : ℕ) : ℤ) ∣ (lpsQuaternionWordProduct word.1.1).d := by
  rw [projectiveProduct, ProjectiveQuotient.scalar_criterion]
  have hpar := hasLPSParity_lpsQuaternionWordProduct (auxiliaryPrime a) word.1.1
  have hqOdd : Odd a.q := a.prime.odd_of_ne_two (by have := a.modFour; omega)
  have hc : IsCoprime (2:ℤ) (a.q:ℤ) := (Nat.coprime_two_left.mpr hqOdd).isCoprime
  have eqv (x:ℤ) (he : Even x) : (a.q:ℤ) ∣ x ↔ ((2*a.q:ℕ):ℤ) ∣ x := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨fun h => hc.mul_dvd he.two_dvd h, fun h => (dvd_mul_left _ _).trans h⟩
  exact and_congr (eqv _ hpar.2.1) (and_congr (eqv _ hpar.2.2.1) (eqv _ hpar.2.2.2))

/-- An alternating normal form closes projectively exactly when the three
imaginary coordinates of its normalized quaternion are divisible by `2q`. -/
theorem quotientLpsAlternatingPSLWordProduct_eq_one_iff_imaginary_dvd
    (a : ProjectiveQuotient p G) (n : ℕ)
    (word : LPSAlternatingReducedWord a.degreePrime.pos n) :
    quotientLpsAlternatingPSLWordProduct a n word = 1 ↔
      ((2 * a.q : ℕ) : ℤ) ∣
          (lpsAlternatingReducedWordToQuaternionShell (auxiliaryPrime a) n word).1.b ∧
        ((2 * a.q : ℕ) : ℤ) ∣
          (lpsAlternatingReducedWordToQuaternionShell (auxiliaryPrime a) n word).1.c ∧
        ((2 * a.q : ℕ) : ℤ) ∣
          (lpsAlternatingReducedWordToQuaternionShell (auxiliaryPrime a) n word).1.d := by
  induction n using Nat.twoStepInduction with
  | zero =>
      change LPSReducedWord a.degreePrime.pos 0 at word
      change projectiveProduct a word.1.1 = 1 ↔
        ((2 * a.q : ℕ) : ℤ) ∣
            (lpsNormalizeFirstSign
              (lpsQuaternionWordProduct word.1.1)).b ∧
          ((2 * a.q : ℕ) : ℤ) ∣
            (lpsNormalizeFirstSign
              (lpsQuaternionWordProduct word.1.1)).c ∧
          ((2 * a.q : ℕ) : ℤ) ∣
            (lpsNormalizeFirstSign
              (lpsQuaternionWordProduct word.1.1)).d
      rw [quotientLpsPSLWordProduct_eq_one_iff_imaginary_dvd]
      have hnormalize := quotientDvd_normalizeFirstSign_iff
        (((2 * a.q : ℕ) : ℤ))
        (lpsQuaternionWordProduct word.1.1)
      rw [hnormalize.1, hnormalize.2.1, hnormalize.2.2]
  | one =>
      change LPSReducedWord a.degreePrime.pos 1 at word
      change projectiveProduct a word.1.1 = 1 ↔
        ((2 * a.q : ℕ) : ℤ) ∣
            (lpsNormalizeFirstSign
              (lpsQuaternionWordProduct word.1.1)).b ∧
          ((2 * a.q : ℕ) : ℤ) ∣
            (lpsNormalizeFirstSign
              (lpsQuaternionWordProduct word.1.1)).c ∧
          ((2 * a.q : ℕ) : ℤ) ∣
            (lpsNormalizeFirstSign
              (lpsQuaternionWordProduct word.1.1)).d
      rw [quotientLpsPSLWordProduct_eq_one_iff_imaginary_dvd]
      have hnormalize := quotientDvd_normalizeFirstSign_iff
        (((2 * a.q : ℕ) : ℤ))
        (lpsQuaternionWordProduct word.1.1)
      rw [hnormalize.1, hnormalize.2.1, hnormalize.2.2]
  | more n hn _hnOne =>
      change LPSReducedWord a.degreePrime.pos (n + 2) ⊕
        LPSAlternatingReducedWord a.degreePrime.pos n at word
      cases word with
      | inl word =>
          change projectiveProduct a word.1.1 = 1 ↔
            ((2 * a.q : ℕ) : ℤ) ∣
                (lpsNormalizeFirstSign
                  (lpsQuaternionWordProduct word.1.1)).b ∧
              ((2 * a.q : ℕ) : ℤ) ∣
                (lpsNormalizeFirstSign
                  (lpsQuaternionWordProduct word.1.1)).c ∧
              ((2 * a.q : ℕ) : ℤ) ∣
                (lpsNormalizeFirstSign
                  (lpsQuaternionWordProduct word.1.1)).d
          rw [quotientLpsPSLWordProduct_eq_one_iff_imaginary_dvd]
          have hnormalize := quotientDvd_normalizeFirstSign_iff
            (((2 * a.q : ℕ) : ℤ))
            (lpsQuaternionWordProduct word.1.1)
          rw [hnormalize.1, hnormalize.2.1, hnormalize.2.2]
      | inr word =>
          change quotientLpsAlternatingPSLWordProduct a n word = 1 ↔
            ((2 * a.q : ℕ) : ℤ) ∣
                (lpsNormalizeFirstSign
                  (lpsScaleQuaternion (p : ℤ)
                    (lpsAlternatingQuaternionProduct (auxiliaryPrime a) n word))).b ∧
              ((2 * a.q : ℕ) : ℤ) ∣
                (lpsNormalizeFirstSign
                  (lpsScaleQuaternion (p : ℤ)
                    (lpsAlternatingQuaternionProduct (auxiliaryPrime a) n word))).c ∧
              ((2 * a.q : ℕ) : ℤ) ∣
                (lpsNormalizeFirstSign
                  (lpsScaleQuaternion (p : ℤ)
                    (lpsAlternatingQuaternionProduct (auxiliaryPrime a) n word))).d
          rw [hn word]
          have hnormalize := quotientDvd_normalizeFirstSign_iff
            (((2 * a.q : ℕ) : ℤ))
            (lpsScaleQuaternion (p : ℤ)
              (lpsAlternatingQuaternionProduct (auxiliaryPrime a) n word))
          rw [hnormalize.1, hnormalize.2.1, hnormalize.2.2]
          have hscale := quotientTwo_mul_residue_dvd_scale_iff a
            (lpsAlternatingQuaternionProduct (auxiliaryPrime a) n word)
          rw [hscale.1, hscale.2.1, hscale.2.2]
          change
            (((2 * a.q : ℕ) : ℤ) ∣
                (lpsNormalizeFirstSign
                  (lpsAlternatingQuaternionProduct (auxiliaryPrime a) n word)).b ∧
              ((2 * a.q : ℕ) : ℤ) ∣
                (lpsNormalizeFirstSign
                  (lpsAlternatingQuaternionProduct (auxiliaryPrime a) n word)).c ∧
              ((2 * a.q : ℕ) : ℤ) ∣
                (lpsNormalizeFirstSign
                  (lpsAlternatingQuaternionProduct (auxiliaryPrime a) n word)).d) ↔ _
          have hbase := quotientDvd_normalizeFirstSign_iff
            (((2 * a.q : ℕ) : ℤ))
            (lpsAlternatingQuaternionProduct (auxiliaryPrime a) n word)
          rw [hbase.1, hbase.2.1, hbase.2.2]

/-- Closed alternating reduced-word normal forms. -/
abbrev quotientLPSClosedAlternatingReducedWord
    (a : ProjectiveQuotient p G) (n : ℕ) :=
  {word : LPSAlternatingReducedWord a.degreePrime.pos n //
    quotientLpsAlternatingPSLWordProduct a n word = 1}

/-- Normalized quaternions in the trace congruence class. -/
abbrev quotientLPSNormalizedTraceQuaternion
    (a : ProjectiveQuotient p G) (n : ℕ) :=
  {t : {t // t ∈ lpsQuaternionShell (p ^ n)} //
    ((2 * a.q : ℕ) : ℤ) ∣ t.1.b ∧
      ((2 * a.q : ℕ) : ℤ) ∣ t.1.c ∧
        ((2 * a.q : ℕ) : ℤ) ∣ t.1.d}

/-- Surjectivity of the explicit quaternion factorization map identifies
closed alternating normal forms with normalized trace-shell points. -/
noncomputable def quotientLpsClosedAlternatingReducedWordEquivNormalizedTrace
    (a : ProjectiveQuotient p G) (n : ℕ)
    (hsurj : Function.Surjective
      (lpsAlternatingReducedWordToQuaternionShell (auxiliaryPrime a) n)) :
    quotientLPSClosedAlternatingReducedWord a n ≃
      quotientLPSNormalizedTraceQuaternion a n :=
  (Equiv.ofBijective (lpsAlternatingReducedWordToQuaternionShell (auxiliaryPrime a) n)
    (lpsAlternatingReducedWordToQuaternionShell_bijective_of_surjective (auxiliaryPrime a) n hsurj)).subtypeEquiv fun word =>
        quotientLpsAlternatingPSLWordProduct_eq_one_iff_imaginary_dvd a n word

/-- Multiply an integral quaternion by the central unit selected by a sign
bit. -/
def quotientLpsSignedQuaternion (negative : Bool)
    (t : LPSQuaternion) : LPSQuaternion :=
  if negative then ⟨-t.a, -t.b, -t.c, -t.d⟩ else t

@[simp] theorem quotientNorm_lpsSignedQuaternion
    (negative : Bool) (t : LPSQuaternion) :
    (quotientLpsSignedQuaternion negative t).norm = t.norm := by
  cases negative <;> simp [quotientLpsSignedQuaternion, LPSQuaternion.norm]

private theorem quotientDvd_lpsSignedQuaternion_iff
    (m : ℤ) (negative : Bool) (t : LPSQuaternion) :
    (m ∣ (quotientLpsSignedQuaternion negative t).b ↔ m ∣ t.b) ∧
      (m ∣ (quotientLpsSignedQuaternion negative t).c ↔ m ∣ t.c) ∧
      (m ∣ (quotientLpsSignedQuaternion negative t).d ↔ m ∣ t.d) := by
  cases negative <;> simp [quotientLpsSignedQuaternion]

private theorem quotientEven_of_two_mul_dvd
    {q : ℕ} {x : ℤ} (h : (((2 * q : ℕ) : ℤ)) ∣ x) : Even x := by
  rcases h with ⟨y, rfl⟩
  refine ⟨(q : ℤ) * y, ?_⟩
  push_cast
  ring

/-- Add the two global signs to a normalized trace quaternion. -/
noncomputable def quotientLpsSignedNormalizedTraceQuaternion
    (a : ProjectiveQuotient p G) (n : ℕ) :
    Bool × quotientLPSNormalizedTraceQuaternion a n →
      {t // t ∈ lpsTraceCongruenceShell a.q (p ^ n)} := fun x =>
  ⟨quotientLpsSignedQuaternion x.1 x.2.1.1,
    (mem_lpsTraceCongruenceShell_iff (pow_pos a.degreePrime.pos n) _).mpr <| by
      have hnorm := (mem_lpsQuaternionShell_iff
        (pow_pos a.degreePrime.pos n) x.2.1.1).mp x.2.1.2
      have hdvd := quotientDvd_lpsSignedQuaternion_iff
        (((2 * a.q : ℕ) : ℤ)) x.1 x.2.1.1
      exact ⟨by rw [quotientNorm_lpsSignedQuaternion, hnorm.1],
        hdvd.1.mpr x.2.2.1,
        hdvd.2.1.mpr x.2.2.2.1,
        hdvd.2.2.mpr x.2.2.2.2⟩⟩

theorem quotientLpsSignedNormalizedTraceQuaternion_injective
    (a : ProjectiveQuotient p G) (n : ℕ) :
    Function.Injective (quotientLpsSignedNormalizedTraceQuaternion a n) := by
  rintro ⟨negative, t⟩ ⟨negative', u⟩ h
  have hval := congrArg Subtype.val h
  have htPos := ((mem_lpsQuaternionShell_iff
    (pow_pos a.degreePrime.pos n) t.1.1).mp t.1.2).2.1
  have huPos := ((mem_lpsQuaternionShell_iff
    (pow_pos a.degreePrime.pos n) u.1.1).mp u.1.2).2.1
  cases negative <;> cases negative'
  · apply Prod.ext
    · rfl
    · apply Subtype.ext
      apply Subtype.ext
      simpa [quotientLpsSignedNormalizedTraceQuaternion,
        quotientLpsSignedQuaternion] using hval
  · have ha := congrArg LPSQuaternion.a hval
    simp [quotientLpsSignedNormalizedTraceQuaternion,
      quotientLpsSignedQuaternion] at ha
    omega
  · have ha := congrArg LPSQuaternion.a hval
    simp [quotientLpsSignedNormalizedTraceQuaternion,
      quotientLpsSignedQuaternion] at ha
    omega
  · apply Prod.ext
    · rfl
    · apply Subtype.ext
      apply Subtype.ext
      have ha := congrArg LPSQuaternion.a hval
      have hb := congrArg LPSQuaternion.b hval
      have hc := congrArg LPSQuaternion.c hval
      have hd := congrArg LPSQuaternion.d hval
      apply LPSQuaternion.ext <;>
        simp [quotientLpsSignedNormalizedTraceQuaternion,
          quotientLpsSignedQuaternion] at ha hb hc hd ⊢ <;>
        omega

theorem quotientLpsSignedNormalizedTraceQuaternion_surjective
    (a : ProjectiveQuotient p G) (n : ℕ) :
    Function.Surjective (quotientLpsSignedNormalizedTraceQuaternion a n) := by
  intro u
  have hu := (mem_lpsTraceCongruenceShell_iff
    (pow_pos a.degreePrime.pos n) u.1).mp u.2
  have hbEven : Even u.1.b := quotientEven_of_two_mul_dvd hu.2.1
  have hcEven : Even u.1.c := quotientEven_of_two_mul_dvd hu.2.2.1
  have hdEven : Even u.1.d := quotientEven_of_two_mul_dvd hu.2.2.2
  have hpPow4 : p ^ n % 4 = 1 :=
    lps_prime_pow_mod_four a.degreeModFour n
  have haOdd : Odd u.1.a := by
    rcases exactly_one_odd_coordinate hpPow4 u.1 hu.1 with
      ha | hb | hc | hd
    · exact ha.1
    · exact ((Int.not_odd_iff_even.mpr hbEven) hb.2.1).elim
    · exact ((Int.not_odd_iff_even.mpr hcEven) hc.2.2.1).elim
    · exact ((Int.not_odd_iff_even.mpr hdEven) hd.2.2.2).elim
  have haNe : u.1.a ≠ 0 := by
    intro hzero
    have hoddZero : Odd (0 : ℤ) := hzero ▸ haOdd
    simp at hoddZero
  by_cases haPos : 0 < u.1.a
  · let t : quotientLPSNormalizedTraceQuaternion a n :=
      ⟨⟨u.1, (mem_lpsQuaternionShell_iff
        (pow_pos a.degreePrime.pos n) u.1).mpr
          ⟨by exact_mod_cast hu.1, haPos, haOdd⟩⟩,
        hu.2⟩
    refine ⟨⟨false, t⟩, ?_⟩
    apply Subtype.ext
    rfl
  · have hnegPos : 0 < -u.1.a := by omega
    let negU : LPSQuaternion := ⟨-u.1.a, -u.1.b, -u.1.c, -u.1.d⟩
    have hnegNorm : negU.norm = (p ^ n : ℕ) := by
      change (-u.1.a) ^ 2 + (-u.1.b) ^ 2 +
        (-u.1.c) ^ 2 + (-u.1.d) ^ 2 = _
      simpa [LPSQuaternion.norm] using hu.1
    let t : quotientLPSNormalizedTraceQuaternion a n :=
      ⟨⟨negU, (mem_lpsQuaternionShell_iff
        (pow_pos a.degreePrime.pos n) negU).mpr
          ⟨hnegNorm, hnegPos, haOdd.neg⟩⟩,
        by simpa [negU] using hu.2⟩
    refine ⟨⟨true, t⟩, ?_⟩
    apply Subtype.ext
    apply LPSQuaternion.ext <;>
      simp [quotientLpsSignedNormalizedTraceQuaternion,
        quotientLpsSignedQuaternion, t, negU]

/-- The trace congruence shell is exactly two signed copies of its normalized
positive-real-coordinate part. -/
noncomputable def quotientLpsSignedNormalizedTraceQuaternionEquiv
    (a : ProjectiveQuotient p G) (n : ℕ) :
    Bool × quotientLPSNormalizedTraceQuaternion a n ≃
      {t // t ∈ lpsTraceCongruenceShell a.q (p ^ n)} :=
  Equiv.ofBijective (quotientLpsSignedNormalizedTraceQuaternion a n)
    ⟨quotientLpsSignedNormalizedTraceQuaternion_injective a n,
      quotientLpsSignedNormalizedTraceQuaternion_surjective a n⟩

/-- Exact factor-two cardinality between the full trace shell and its
normalized positive-real-coordinate part. -/
theorem quotientCard_traceCongruenceShell_eq_two_mul_normalizedTrace
    (a : ProjectiveQuotient p G) (n : ℕ) :
    (lpsTraceCongruenceShell a.q (p ^ n)).card =
      2 * Fintype.card (quotientLPSNormalizedTraceQuaternion a n) := by
  have hcard := Fintype.card_congr
    (quotientLpsSignedNormalizedTraceQuaternionEquiv a n)
  simpa [Fintype.card_prod] using hcard.symm

@[simp] theorem quotientLpsPSLWordProduct_eq_cayleyVectorWordProduct
    (a : ProjectiveQuotient p G) {n : ℕ}
    (word : List.Vector (LPSGeneratorIndex p) n) :
    projectiveProduct a word.1 =
      cayleyVectorWordProduct (a.label) word := by
  rfl

/-- The subtype of closed reduced words and the existing filtered-finset
presentation are canonically equivalent. -/
noncomputable def quotientLpsClosedReducedWordSubtypeEquiv
    (a : ProjectiveQuotient p G) (n : ℕ) :
    {word : LPSReducedWord a.degreePrime.pos n //
      projectiveProduct a word.1.1 = 1} ≃
      {word // word ∈ LabelledHecke.generalLpsClosedReducedWords a.toLabels n} where
  toFun word := ⟨word.1.1,
    (LabelledHecke.generalMem_lpsClosedReducedWords_iff a.toLabels word.1.1).mpr
      ⟨word.1.2, by simpa using word.2⟩⟩
  invFun word :=
    ⟨⟨word.1, (LabelledHecke.generalMem_lpsClosedReducedWords_iff a.toLabels word.1).mp word.2 |>.1⟩,
      by
        have hclosed :=
          (LabelledHecke.generalMem_lpsClosedReducedWords_iff a.toLabels word.1).mp word.2 |>.2
        simpa using hclosed⟩
  left_inv word := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv word := by
    apply Subtype.ext
    rfl

/-- Unfold one two-step layer of the alternating normal-form type. -/
def quotientLpsAlternatingReducedWordAddTwoEquiv
    (hp : 0 < p) (n : ℕ) :
    LPSAlternatingReducedWord hp (n + 2) ≃
      LPSReducedWord hp (n + 2) ⊕ LPSAlternatingReducedWord hp n :=
  Equiv.refl _

/-- A closed alternating normal form at `n+2` is either a closed reduced
word of length `n+2` or a closed alternating normal form at `n`. -/
noncomputable def quotientLpsClosedAlternatingReducedWordAddTwoEquiv
    (a : ProjectiveQuotient p G) (n : ℕ) :
    quotientLPSClosedAlternatingReducedWord a (n + 2) ≃
      {word : LPSReducedWord a.degreePrime.pos (n + 2) //
        projectiveProduct a word.1.1 = 1} ⊕
        quotientLPSClosedAlternatingReducedWord a n :=
  ((quotientLpsAlternatingReducedWordAddTwoEquiv a.degreePrime.pos n).subtypeEquiv
    fun _word => Iff.rfl).trans Equiv.subtypeSum

/-- The recursive closed normal-form subtype is counted by the existing
alternating closed reduced-word count `L_n(e,e)`. -/
theorem quotientFintype_card_lpsClosedAlternatingReducedWord
    (a : ProjectiveQuotient p G) (n : ℕ) :
    Fintype.card (quotientLPSClosedAlternatingReducedWord a n) =
      LabelledHecke.generalLpsAlternatingClosedReducedWordCount a.toLabels n := by
  classical
  induction n using Nat.twoStepInduction with
  | zero =>
      change Fintype.card
          {word : LPSReducedWord a.degreePrime.pos 0 //
            projectiveProduct a word.1.1 = 1} =
        (LabelledHecke.generalLpsClosedReducedWords a.toLabels 0).card
      rw [Fintype.card_congr (quotientLpsClosedReducedWordSubtypeEquiv a 0),
        Fintype.card_coe]
  | one =>
      change Fintype.card
          {word : LPSReducedWord a.degreePrime.pos 1 //
            projectiveProduct a word.1.1 = 1} =
        (LabelledHecke.generalLpsClosedReducedWords a.toLabels 1).card
      rw [Fintype.card_congr (quotientLpsClosedReducedWordSubtypeEquiv a 1),
        Fintype.card_coe]
  | more n hn _hnOne =>
      rw [LabelledHecke.generalLpsAlternatingClosedReducedWordCount]
      calc
        Fintype.card (quotientLPSClosedAlternatingReducedWord a (n + 2)) =
            Fintype.card
              ({word : LPSReducedWord a.degreePrime.pos (n + 2) //
                  projectiveProduct a word.1.1 = 1} ⊕
                quotientLPSClosedAlternatingReducedWord a n) := by
                  exact Fintype.card_congr
                    (quotientLpsClosedAlternatingReducedWordAddTwoEquiv a n)
        _ = Fintype.card
              {word : LPSReducedWord a.degreePrime.pos (n + 2) //
                projectiveProduct a word.1.1 = 1} +
              Fintype.card (quotientLPSClosedAlternatingReducedWord a n) :=
                Fintype.card_sum
        _ = (LabelledHecke.generalLpsClosedReducedWords a.toLabels (n + 2)).card +
              LabelledHecke.generalLpsAlternatingClosedReducedWordCount a.toLabels n := by
                rw [Fintype.card_congr
                  (quotientLpsClosedReducedWordSubtypeEquiv a (n + 2)),
                  Fintype.card_coe, hn]

/-- Conditional form of the exact LPS trace identity (4.14).  Its sole
remaining hypothesis is existence of the explicit integral quaternion
normal form; uniqueness has already been discharged by cardinality. -/
theorem quotientCard_traceCongruenceShell_eq_two_mul_alternatingClosedCount_of_surjective
    (a : ProjectiveQuotient p G) (n : ℕ)
    (hsurj : Function.Surjective
      (lpsAlternatingReducedWordToQuaternionShell (auxiliaryPrime a) n)) :
    (lpsTraceCongruenceShell a.q (p ^ n)).card =
      2 * LabelledHecke.generalLpsAlternatingClosedReducedWordCount a.toLabels n := by
  rw [quotientCard_traceCongruenceShell_eq_two_mul_normalizedTrace]
  congr 1
  rw [← quotientFintype_card_lpsClosedAlternatingReducedWord a n]
  exact Fintype.card_congr
    (quotientLpsClosedAlternatingReducedWordEquivNormalizedTrace a n hsurj).symm

/-- Theta-coefficient form of the same exact conditional identity. -/
theorem quotientCoeff_lpsTraceThetaSeries_prime_pow_eq_two_mul_alternatingClosedCount_of_surjective
    (a : ProjectiveQuotient p G) (n : ℕ)
    (hsurj : Function.Surjective
      (lpsAlternatingReducedWordToQuaternionShell (auxiliaryPrime a) n)) :
    PowerSeries.coeff (p ^ n) (lpsTraceThetaSeries a.q) =
      2 * LabelledHecke.generalLpsAlternatingClosedReducedWordCount a.toLabels n := by
  rw [coeff_lpsTraceThetaSeries_eq_congruenceShell
    a.prime.pos (pow_pos a.degreePrime.pos n)]
  exact quotientCard_traceCongruenceShell_eq_two_mul_alternatingClosedCount_of_surjective
    a n hsurj

/-- Complex-coefficient Hecke form of the exact conditional LPS identity:
the theta coefficient at `p^n` is twice the identity coefficient of the
finite Hecke element. -/
theorem quotientCoeff_lpsTraceThetaSeries_prime_pow_eq_two_mul_heckeCoeff_of_surjective
    (a : ProjectiveQuotient p G) (n : ℕ)
    (hsurj : Function.Surjective
      (lpsAlternatingReducedWordToQuaternionShell (auxiliaryPrime a) n)) :
    ((PowerSeries.coeff (p ^ n) (lpsTraceThetaSeries a.q) : ℕ) : ℂ) =
      2 * (cayleyHeckeElement (a.label) (p:ℂ) n).coeff 1 := by
  rw [quotientCoeff_lpsTraceThetaSeries_prime_pow_eq_two_mul_alternatingClosedCount_of_surjective
      a n hsurj,
    LabelledHecke.generalCoeff_lpsFiniteHeckeElement_one_eq_alternatingClosedReducedWordCount]
  norm_cast

/-- Unconditional formula (4.14) on the projective quotient, with label multiplicities. -/
theorem theta_eq_twice_heckeCoeff (a : ProjectiveQuotient p G) (n : ℕ) :
    ((PowerSeries.coeff (p^n) (lpsTraceThetaSeries a.q) : ℕ) : ℂ) =
    2 * (cayleyHeckeElement (a.label) (p:ℂ) n).coeff 1 :=
  quotientCoeff_lpsTraceThetaSeries_prime_pow_eq_two_mul_heckeCoeff_of_surjective a n
    (lpsAlternatingReducedWordToQuaternionShell_surjective (auxiliaryPrime a) n)

end IntervalsTuran.OriginalProof.Section2.LabelledHecke
#print axioms IntervalsTuran.OriginalProof.Section2.LabelledHecke.theta_eq_twice_heckeCoeff
