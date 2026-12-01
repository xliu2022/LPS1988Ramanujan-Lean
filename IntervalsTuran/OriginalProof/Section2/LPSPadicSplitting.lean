module
public import IntervalsTuran.OriginalProof.Section2.LPSMatrix
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! The local splitting at p in the p-adic interpretation on pp. 263–264. -/
@[expose] public section
noncomputable section
open Polynomial
namespace IntervalsTuran.OriginalProof.Section2.LPS

/-- The square root required by (2.1) also exists integrally at the degree prime. -/
theorem padicInt_sqrt_neg_one (p : ℕ) [Fact p.Prime] (hp : p%4=1) :
    ∃ z : ℤ_[p], z^2 = -1 := by
  obtain ⟨u,hu⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr (by omega)
  have hus : u^2 + 1 = 0 := by rw [pow_two,← hu]; ring
  have hp2 : p ≠ 2 := by omega
  have hnu : u ≠ 0 := by intro he; simp [he] at hus
  have hcop := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2
    (show ¬p∣2*u.val by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa using mul_ne_zero (show (2 : ZMod p) ≠ 0 by
        change ((2:ℕ):ZMod p) ≠ 0
        rw [Ne,ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := (Fact.out : p.Prime).two_le; omega)) hnu)
  have hd : p ∣ u.val^2+1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using hus
  let f : ℤ[X] := X^2+1
  have hev (x : ℤ_[p]) : f.aeval x = x^2+1 := by simp [f]
  have hder (x : ℤ_[p]) : f.derivative.aeval x = 2*x := by
    have h2 : aeval x (2 : ℤ[X]) = (2 : ℤ_[p]) := map_ofNat (aeval x) 2
    simpa [f,Polynomial.derivative_pow] using Or.inl (b:=x=0) h2
  have hnorm : ‖f.aeval (u.val:ℤ_[p])‖ < ‖f.derivative.aeval (u.val:ℤ_[p])‖^2 := by
    rw [hev,hder,← Nat.cast_ofNat (R:=ℤ_[p]) (n:=2),← Nat.cast_mul,
      (PadicInt.norm_natCast_eq_one_iff.mpr hcop),one_pow]
    simpa using PadicInt.norm_natCast_lt_one_iff.mpr hd
  obtain ⟨z,hz,_⟩ := hensels_lemma hnorm
  exact ⟨z,by rw [hev] at hz; linear_combination hz⟩

/-- Hamilton quaternions split as all 2 by 2 matrices over ℚ_p at every degree
prime in the paper, by the same formula that defines the finite quotient labels. -/
theorem exists_padic_matrix_splitting (p : ℕ) [Fact p.Prime] (hp : p%4=1) :
    ∃ i : ℚ_[p], ∃ hi : i^2 = -1, Function.Bijective (matrixHom i hi) := by
  obtain ⟨z,hz⟩ := padicInt_sqrt_neg_one p hp
  let i := (z : ℚ_[p])
  have hi : i^2 = -1 := by
    simpa only [PadicInt.coe_pow,PadicInt.coe_neg,PadicInt.coe_one] using congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hz
  refine ⟨i, hi, matrixRep_injective i hi (by norm_num), ?_⟩
  intro M
  refine ⟨⟨(M 0 0 + M 1 1)/2, (M 0 0-M 1 1)/(2*i),
    (M 0 1 - M 1 0)/2, (M 0 1+M 1 0)/(2*i)⟩, ?_⟩
  change matrixRep i _ = M
  have hi0 := root_neg_one_ne_zero hi
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp only [matrixRep,Matrix.of_apply] <;>
    field_simp <;> ring_nf <;> rfl

end IntervalsTuran.OriginalProof.Section2.LPS
