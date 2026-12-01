/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsCounterexample

/-! Sixty normalized norm-65537 quaternion representatives witnessing all
projective nonsquare generators modulo 5. Norm, normalization and projective
distinctness are checked with kernel computations on the integer coordinates. -/
@[expose] public section
namespace IntervalsTuran.LPS1988
open OriginalProof.Section2.GeneralPGL QEC.Coding.TannerLiftedProduct
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

def modFiveWitness : Fin 60 → LPSQuaternion := ![
  ⟨255, 0, -16, -16⟩,
  ⟨255, 0, -16, 16⟩,
  ⟨255, -16, 0, -16⟩,
  ⟨255, -16, 0, 16⟩,
  ⟨255, -16, -16, 0⟩,
  ⟨255, -16, 16, 0⟩,
  ⟨45, -252, -2, -2⟩,
  ⟨45, -252, -2, 2⟩,
  ⟨45, -252, 2, -2⟩,
  ⟨45, -252, 2, 2⟩,
  ⟨1, 0, 0, 256⟩,
  ⟨1, 0, 0, -256⟩,
  ⟨1, 0, 256, 0⟩,
  ⟨1, 0, -256, 0⟩,
  ⟨1, 256, 0, 0⟩,
  ⟨21, -254, -24, 2⟩,
  ⟨21, -254, -24, -2⟩,
  ⟨21, -254, 2, -24⟩,
  ⟨21, -254, 2, 24⟩,
  ⟨21, -254, -2, -24⟩,
  ⟨21, -254, -2, 24⟩,
  ⟨21, -254, 24, 2⟩,
  ⟨21, -254, 24, -2⟩,
  ⟨21, 2, -254, -24⟩,
  ⟨21, 2, -254, 24⟩,
  ⟨21, 2, 24, -254⟩,
  ⟨21, 2, 24, 254⟩,
  ⟨21, -2, -254, -24⟩,
  ⟨21, -2, -254, 24⟩,
  ⟨21, -2, 24, -254⟩,
  ⟨21, -2, 24, 254⟩,
  ⟨1, -256, 0, 0⟩,
  ⟨21, 24, -254, 2⟩,
  ⟨21, 24, -254, -2⟩,
  ⟨21, 24, 2, -254⟩,
  ⟨21, 24, 2, 254⟩,
  ⟨21, 24, -2, -254⟩,
  ⟨21, 24, -2, 254⟩,
  ⟨21, 24, 254, 2⟩,
  ⟨21, 24, 254, -2⟩,
  ⟨13, -10, -252, -42⟩,
  ⟨13, -10, -252, 42⟩,
  ⟨13, -10, 42, -252⟩,
  ⟨13, -10, 42, 252⟩,
  ⟨27, -254, 6, 16⟩,
  ⟨27, -254, 6, -16⟩,
  ⟨27, -254, -16, 6⟩,
  ⟨27, -254, -16, -6⟩,
  ⟨13, -252, -10, -42⟩,
  ⟨13, -252, -10, 42⟩,
  ⟨13, -252, -42, -10⟩,
  ⟨13, -252, 42, -10⟩,
  ⟨13, 42, -10, -252⟩,
  ⟨13, 42, -10, 252⟩,
  ⟨13, 42, -252, -10⟩,
  ⟨13, 42, 252, -10⟩,
  ⟨27, -16, -254, 6⟩,
  ⟨27, -16, -254, -6⟩,
  ⟨27, -16, -6, -254⟩,
  ⟨27, -16, -6, 254⟩]

theorem norm_and_parity : ∀ i : Fin 60,
    (modFiveWitness i).norm = 65537 ∧ 0 < (modFiveWitness i).a ∧
      (modFiveWitness i).a % 2 = 1 := by decide +kernel

def indexOfCoordinates (p : ℕ) (hp : 0 < p) (t : LPSQuaternion)
    (hn : t.norm = (p : ℤ)) (ha : 0 < t.a) (ho : t.a % 2 = 1) : LPSGeneratorIndex p := by
  refine ⟨t, (mem_lpsQuaternionShell_iff hp t).mpr ?_⟩
  exact ⟨hn, ha, Int.odd_iff.mpr ho⟩

def modFiveIndex (i : Fin 60) : LPSGeneratorIndex 65537 :=
  indexOfCoordinates 65537 (by norm_num) (modFiveWitness i) (norm_and_parity i).1
    (norm_and_parity i).2.1 (norm_and_parity i).2.2

/-- Equality of two explicit residue classes would force the three imaginary
coordinates of their quaternion difference product to vanish modulo five. -/
private theorem distinct_residues : ∀ i j : Fin 60,
    let t := (modFiveWitness i).conj * modFiveWitness j
    t.b % 5 = 0 → t.c % 5 = 0 → t.d % 5 = 0 → i = j := by decide +kernel

theorem modFiveLabel_injective : Function.Injective (fun i : Fin 60 => label smallModulus65537 (modFiveIndex i)) := by
  intro i j h
  let c := lpsGeneratorConjEquiv smallModulus65537.degreePrime.pos (modFiveIndex i)
  have hprod : wordProduct smallModulus65537 [c, modFiveIndex j] = 1 := by
    simp only [wordProduct_cons, wordProduct_nil, mul_one, c, label_conj, h, inv_mul_cancel]
  obtain ⟨hb,hc,hd⟩ := (wordProduct_eq_one_iff _ _).mp hprod
  have he : (lpsQuaternionWordProduct [c, modFiveIndex j]) =
      (modFiveWitness i).conj * modFiveWitness j := by simp [lpsQuaternionWordProduct, c, modFiveIndex]; rfl
  rw [he] at hb hc hd
  exact distinct_residues i j (Int.emod_eq_zero_of_dvd hb) (Int.emod_eq_zero_of_dvd hc)
    (Int.emod_eq_zero_of_dvd hd)

private theorem valency_ge_of_injective_labels {p n : ℕ} (a : Parameters p)
    (f : Fin n → LPSGeneratorIndex p) (hf : Function.Injective (fun i => label a (f i))) :
    n ≤ (cayley a).valency := by
  classical
  let g := fun i : Fin n => label a (f i)
  have hsub : Finset.univ.image g ⊆ generators a := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    unfold generators
    exact Finset.mem_image.mpr ⟨f i, Finset.mem_univ _, rfl⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- The graph has at least sixty distinct projective generators. -/
theorem smallModulus_valency_ge_sixty : 60 ≤ (cayley smallModulus65537).valency :=
  valency_ge_of_injective_labels smallModulus65537 modFiveIndex modFiveLabel_injective
end IntervalsTuran.LPS1988
