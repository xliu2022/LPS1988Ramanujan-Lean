/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSCayleyGraph
public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSReducedWords

/-! # Actual LPS Cayley graphs for every degree prime congruent to one modulo four

Jacobi's proved identity supplies the exact degree. The arithmetic index records
only primality, congruences, size and quadratic residuosity; it contains no graph
connectivity or spectral assumption.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped MatrixGroups

namespace IntervalsTuran.OriginalProof.Section2.GeneralLPS

open QEC.Coding.TannerLiftedProduct

variable {p : ℕ}

/-- A genuine normalized quaternion label cannot be the identity. -/
theorem quaternionLabel_ne_one (a : LPSResiduePrime p) (t : LPSGeneratorIndex p) :
    lpsQuaternionLabel a t ≠ 1 := by
  intro ht
  apply lpsGeneratorConjEquiv_ne a.degreePrime t
  apply lpsQuaternionLabel_injective a
  rw [lpsQuaternionLabel_conj, ht, inv_one]

theorem one_not_mem_generators (a : LPSResiduePrime p) :
    1 ∉ lpsQuaternionGeneratorsPSL a := by
  classical
  rw [← image_lpsQuaternionLabel]
  intro h
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at h
  obtain ⟨t, ht⟩ := h
  exact quaternionLabel_ne_one a t ht

/-- The actual residue-branch LPS Cayley data at arbitrary degree prime. -/
def cayley (a : LPSResiduePrime p) : IntervalsTuran.Spectral.FiniteCayley where
  Vertex := PSL(2, ZMod a.q)
  decidableEq := Classical.decEq _
  generators := lpsQuaternionGeneratorsPSL a
  one_not_mem := one_not_mem_generators a
  inverse_closed := fun _ h => inv_mem_lpsQuaternionGeneratorsPSL_of_mem a h

/-- The exact Jacobi count gives degree `p + 1`, with no counting premise. -/
theorem cayley_valency (a : LPSResiduePrime p) :
    (cayley a).valency = p + 1 := by
  change (lpsQuaternionGeneratorsPSL a).card = p + 1
  rw [card_lpsQuaternionGeneratorsPSL]
  exact card_lpsQuaternionShell_eq_prime_add_one a.degreePrime a.degreeModFour

theorem cayley_order (a : LPSResiduePrime p) :
    (cayley a).order = a.q * (a.q ^ 2 - 1) / 2 := by
  simpa only [IntervalsTuran.Spectral.FiniteCayley.order, cayley,
    ← Nat.card_eq_fintype_card] using a.card_psl

/-- The underlying standard simple graph of the actual general-prime family. -/
def simpleGraph (a : LPSResiduePrime p) : SimpleGraph PSL(2, ZMod a.q) :=
  (cayley a).simpleGraph

instance (a : LPSResiduePrime p) : DecidableRel (simpleGraph a).Adj :=
  inferInstanceAs (DecidableRel (cayley a).simpleGraph.Adj)

@[simp] theorem simpleGraph_adj (a : LPSResiduePrime p)
    (u v : PSL(2, ZMod a.q)) :
    (simpleGraph a).Adj u v ↔ u⁻¹ * v ∈ lpsQuaternionGeneratorsPSL a := Iff.rfl

theorem simpleGraph_isRegular (a : LPSResiduePrime p) :
    (simpleGraph a).IsRegularOfDegree (p + 1) := by
  intro u
  exact ((cayley a).simpleGraph_degree u).trans (cayley_valency a)

/-- An unbounded family of actual finite graphs for each degree prime. -/
def family (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) :
    IntervalsTuran.Spectral.FiniteCayley :=
  cayley (lpsResiduePrimeSequence hp hp4 n)

theorem family_valency (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) :
    (family hp hp4 n).valency = p + 1 := cayley_valency _

theorem family_order_cofinal (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ (family hp hp4 n).order :=
  by
    intro N
    obtain ⟨n, hn⟩ := lpsVertexGroup_card_cofinal hp hp4 N
    refine ⟨n, ?_⟩
    simpa only [family, IntervalsTuran.Spectral.FiniteCayley.order, cayley,
      LPSVertexGroup, ← Nat.card_eq_fintype_card] using hn

end IntervalsTuran.OriginalProof.Section2.GeneralLPS
