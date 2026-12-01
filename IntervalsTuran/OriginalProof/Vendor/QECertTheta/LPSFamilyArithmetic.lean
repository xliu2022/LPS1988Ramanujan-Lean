/-
Copyright (c) 2026 QudeLeap.
Released under Apache 2.0 license as described in LICENSE in this directory.

Adapted from QudeLeap/Lean-QECert, commit c0ff74952c65b48e2ba5430fc4dfa4459d120440:
QEC/Coding/ExpanderCodes/LPSFamily.lean
https://github.com/QudeLeap/Lean-QECert/blob/c0ff74952c65b48e2ba5430fc4dfa4459d120440/QEC/Coding/ExpanderCodes/LPSFamily.lean

Imported for this LPS project on 2026-11-30. The exact upstream bytes and
Git blob hashes are archived in verification/resume-work/arithmetic/upstream/factorization.
The import manifest records extraction and compatibility changes.
-/
module

public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSQuaternionShell

set_option autoImplicit false

@[expose] public section

/-!
# The variable-prime LPS labelled group family

This file assembles the arithmetic residue-prime sequence and the normalized
quaternion labels into the concrete cofinal family of finite `PSL(2,q)`
groups used by the PK22 Tanner construction.  Jacobi's exact shell count is
available from `JacobiFourSquareCount`; the remaining graph-theoretic input
for the terminal construction is the LPS Ramanujan spectral estimate.
-/

open scoped MatrixGroups

namespace QEC.Coding.TannerLiftedProduct

variable {p : ℕ}

/-- The fixed finite direction type at degree prime `p`. -/
abbrev LPSGeneratorIndex (p : ℕ) :=
  {t // t ∈ lpsQuaternionShell p}

noncomputable instance : Fintype (LPSGeneratorIndex p) :=
  Fintype.ofFinset (lpsQuaternionShell p) fun _ => Iff.rfl

noncomputable instance : DecidableEq (LPSGeneratorIndex p) :=
  Classical.decEq _

/-- The source-compatible quotient prime at sequence index `n`. -/
def lpsResiduePrimeSequence
    (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) :
    LPSResiduePrime p :=
  lpsResiduePrimeAt hp hp4 n

theorem lt_lpsResiduePrimeSequence_q
    (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) :
    n < (lpsResiduePrimeSequence hp hp4 n).q :=
  lt_lpsResiduePrimeAt hp hp4 n

/-- The finite vertex group at one index of the LPS family. -/
abbrev LPSVertexGroup
    (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) :=
  PSL(2, ZMod (lpsResiduePrimeSequence hp hp4 n).q)

/-- The normalized quaternion label in the actual `PSL(2,q)` vertex group. -/
noncomputable def lpsQuaternionLabel
    (a : LPSResiduePrime p) :
    LPSGeneratorIndex p → PSL(2, ZMod a.q) :=
  fun t => lpsQuaternionPSL a t.1
    (norm_eq_of_mem_lpsQuaternionShell a.degreePrime.pos t.2)

theorem lpsQuaternionLabel_injective (a : LPSResiduePrime p) :
    Function.Injective (lpsQuaternionLabel a) :=
  lpsQuaternionPSL_injective a

theorem card_lpsGeneratorIndex :
    Fintype.card (LPSGeneratorIndex p) =
      (lpsQuaternionShell p).card := by
  classical
  simp [LPSGeneratorIndex]

/-- Quaternion conjugation is an involutive permutation of the fixed
direction type. -/
def lpsGeneratorConjEquiv (hp : 0 < p) :
    LPSGeneratorIndex p ≃ LPSGeneratorIndex p where
  toFun t := ⟨t.1.conj,
    (conj_mem_lpsQuaternionShell_iff hp t.1).mpr t.2⟩
  invFun t := ⟨t.1.conj,
    (conj_mem_lpsQuaternionShell_iff hp t.1).mpr t.2⟩
  left_inv t := by
    apply Subtype.ext
    exact t.1.conj_conj
  right_inv t := by
    apply Subtype.ext
    exact t.1.conj_conj

/-- The image of the fixed direction type is exactly the previously defined
finite generator set. -/
theorem image_lpsQuaternionLabel (a : LPSResiduePrime p) :
    Finset.univ.image (lpsQuaternionLabel a) =
      lpsQuaternionGeneratorsPSL a := by
  classical
  rfl

/-- Quaternion conjugation supplies the inverse-labelled direction. -/
theorem exists_lpsQuaternionLabel_eq_inv
    (a : LPSResiduePrime p) (t : LPSGeneratorIndex p) :
    ∃ u : LPSGeneratorIndex p,
      lpsQuaternionLabel a u = (lpsQuaternionLabel a t)⁻¹ := by
  let u : LPSGeneratorIndex p :=
    ⟨t.1.conj, (conj_mem_lpsQuaternionShell_iff
      a.degreePrime.pos t.1).mpr t.2⟩
  refine ⟨u, ?_⟩
  simpa [lpsQuaternionLabel, u] using
    lpsQuaternionPSL_conj_eq_inv a t.1
      (norm_eq_of_mem_lpsQuaternionShell a.degreePrime.pos t.2)

@[simp] theorem lpsQuaternionLabel_conj
    (a : LPSResiduePrime p) (t : LPSGeneratorIndex p) :
    lpsQuaternionLabel a (lpsGeneratorConjEquiv a.degreePrime.pos t) =
      (lpsQuaternionLabel a t)⁻¹ := by
  simpa [lpsQuaternionLabel, lpsGeneratorConjEquiv] using
    lpsQuaternionPSL_conj_eq_inv a t.1
      (norm_eq_of_mem_lpsQuaternionShell a.degreePrime.pos t.2)

/-- Exact order of the `n`th vertex group. -/
theorem card_lpsVertexGroup
    (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) :
    Fintype.card (LPSVertexGroup hp hp4 n) =
      let q := (lpsResiduePrimeSequence hp hp4 n).q
      q * (q ^ 2 - 1) / 2 :=
  (lpsResiduePrimeSequence hp hp4 n).card_psl

private theorem residuePrime_q_le_card_psl (a : LPSResiduePrime p) :
    a.q ≤ Fintype.card PSL(2, ZMod a.q) := by
  have hq : 3 ≤ a.q := by
    have hmod := a.modFour
    have hprime := a.prime.two_le
    omega
  have hsq : 2 ≤ a.q ^ 2 - 1 := by
    have hsq3 : 3 ≤ a.q ^ 2 := by
      calc
        3 ≤ 3 ^ 2 := by norm_num
        _ ≤ a.q ^ 2 := pow_le_pow_left' hq 2
    omega
  have hmul : 2 * a.q ≤ a.q * (a.q ^ 2 - 1) := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left a.q hsq
  have hcard := a.two_mul_card_psl
  omega

/-- The `PSL(2,q)` vertex groups are cofinal in cardinality. -/
theorem lpsVertexGroup_card_cofinal
    (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∀ N : ℕ, ∃ n : ℕ,
      N ≤ Fintype.card (LPSVertexGroup hp hp4 n) := by
  intro N
  refine ⟨N, ?_⟩
  exact (Nat.le_of_lt (lt_lpsResiduePrimeSequence_q hp hp4 N)).trans
    (residuePrime_q_le_card_psl (lpsResiduePrimeSequence hp hp4 N))

/-- The concrete label at the `n`th member of the cofinal family. -/
noncomputable def lpsQuaternionFamilyLabel
    (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) :
    LPSGeneratorIndex p → LPSVertexGroup hp hp4 n :=
  lpsQuaternionLabel (lpsResiduePrimeSequence hp hp4 n)

theorem lpsQuaternionFamilyLabel_injective
    (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) :
    Function.Injective (lpsQuaternionFamilyLabel hp hp4 n) :=
  lpsQuaternionLabel_injective (lpsResiduePrimeSequence hp hp4 n)

/-- Once Jacobi's count identifies the normalized shell cardinality with
`p + 1`, this equivalence presents the LPS directions in the same `Fin`
coordinates used by the local-code matrices. -/
noncomputable def lpsFinGeneratorEquiv
    (hCount : (lpsQuaternionShell p).card = p + 1) :
    Fin (p + 1) ≃ LPSGeneratorIndex p :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, card_lpsGeneratorIndex]
    exact hCount.symm)

/-- The concrete LPS family label reindexed by `Fin (p + 1)`. -/
noncomputable def lpsFinQuaternionFamilyLabel
    (hp : p.Prime) (hp4 : p % 4 = 1)
    (hCount : (lpsQuaternionShell p).card = p + 1) (n : ℕ) :
    Fin (p + 1) → LPSVertexGroup hp hp4 n :=
  fun i => lpsQuaternionFamilyLabel hp hp4 n
    (lpsFinGeneratorEquiv hCount i)

theorem lpsFinQuaternionFamilyLabel_injective
    (hp : p.Prime) (hp4 : p % 4 = 1)
    (hCount : (lpsQuaternionShell p).card = p + 1) (n : ℕ) :
    Function.Injective (lpsFinQuaternionFamilyLabel hp hp4 hCount n) :=
  (lpsQuaternionFamilyLabel_injective hp hp4 n).comp
    (lpsFinGeneratorEquiv hCount).injective


end QEC.Coding.TannerLiftedProduct

