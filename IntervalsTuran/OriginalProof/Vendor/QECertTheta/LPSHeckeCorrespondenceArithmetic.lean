/-
Copyright (c) 2026 QudeLeap.
Released under Apache 2.0 license as described in LICENSE in this directory.

Adapted from QudeLeap/Lean-QECert, commit c0ff74952c65b48e2ba5430fc4dfa4459d120440:
QEC/Coding/ExpanderCodes/LPSHeckeCorrespondence.lean
https://github.com/QudeLeap/Lean-QECert/blob/c0ff74952c65b48e2ba5430fc4dfa4459d120440/QEC/Coding/ExpanderCodes/LPSHeckeCorrespondence.lean

Imported for this LPS project on 2026-11-30. The exact upstream bytes and
Git blob hashes are archived in verification/resume-work/arithmetic/upstream/factorization.
The import manifest records extraction and compatibility changes.
-/
module

public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.CayleyGroupAlgebra
public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSFamilyArithmetic
public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSQuaternionReduction

set_option autoImplicit false

@[expose] public section

/-!
# The LPS adjacency operator as a quaternion-shell correspondence

This file identifies the labelled LPS Cayley adjacency with translation by
the norm-`p` quaternion shell after multiplicative projective reduction.  It
is the finite algebraic side of the Hecke correspondence.  The remaining
Ramanujan input is the analytic/arithmetic bound on this correspondence,
not an ambiguity in how it acts on the concrete finite quotient.
-/

open scoped MatrixGroups

namespace QEC.Coding.TannerLiftedProduct

variable {p : ℕ}

/-- The normalized norm-`p` shell, regarded inside the multiplicative
submonoid on which reduction modulo the LPS residue prime is invertible. -/
noncomputable def lpsQuaternionShellAwayLabel
    (a : LPSResiduePrime p) :
    LPSGeneratorIndex p → lpsQuaternionAwaySubmonoid a.q :=
  fun t => lpsQuaternionAwayElement a t.1
    (norm_eq_of_mem_lpsQuaternionShell a.degreePrime.pos t.2)

/-- The projective norm-`p` Hecke label obtained by multiplicative
quaternion reduction. -/
noncomputable def lpsPGLHeckeLabel
    (a : LPSResiduePrime p) :
    LPSGeneratorIndex p → PGL(2, ZMod a.q) :=
  fun t => lpsQuaternionAwayPGL a.q (lpsQuaternionShellAwayLabel a t)

/-- The Hecke label agrees exactly with the projectivization of the concrete
`PSL(2,q)` graph label. -/
@[simp] theorem lpsPGLHeckeLabel_eq_toPGL
    (a : LPSResiduePrime p) (t : LPSGeneratorIndex p) :
    lpsPGLHeckeLabel a t =
      Matrix.ProjectiveSpecialLinearGroup.toPGL
        (lpsQuaternionLabel a t) := by
  rw [lpsPGLHeckeLabel, lpsQuaternionShellAwayLabel,
    lpsQuaternionLabel, toPGL_lpsQuaternionPSL,
    lpsQuaternionPGL_eq_away]

/-- Pullback along `PSL(2,q) → PGL(2,q)` intertwines the concrete LPS
adjacency sum with the norm-`p` quaternion-shell correspondence. -/
theorem cayleyRightTranslationSum_lps_eq_pglHecke
    (a : LPSResiduePrime p)
    (f : PGL(2, ZMod a.q) → ℂ)
    (g : PSL(2, ZMod a.q)) :
    cayleyRightTranslationSum (lpsQuaternionLabel a)
        (fun h => f (Matrix.ProjectiveSpecialLinearGroup.toPGL h)) g =
      cayleyRightTranslationSum (lpsPGLHeckeLabel a) f
        (Matrix.ProjectiveSpecialLinearGroup.toPGL g) := by
  classical
  unfold cayleyRightTranslationSum
  apply Finset.sum_congr rfl
  intro t _ht
  change f (Matrix.ProjectiveSpecialLinearGroup.toPGL
      (g * lpsQuaternionLabel a t)) =
    f (Matrix.ProjectiveSpecialLinearGroup.toPGL g *
      lpsPGLHeckeLabel a t)
  rw [map_mul, ← lpsPGLHeckeLabel_eq_toPGL]


end QEC.Coding.TannerLiftedProduct

