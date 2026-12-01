/- The eight units of the integer quaternion ring in §3. -/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthQuaternionFactorization

@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.QuaternionFactorization
open QEC.Coding.TannerLiftedProduct

theorem isUnit_iff_norm_one (t : LPSQuaternion) : IsUnit t ↔ t.norm = 1 := by
  constructor
  · rintro ⟨u,rfl⟩
    have e : u.val.norm*(↑(u⁻¹) : LPSQuaternion).norm = 1 := by
      rw [← LPSQuaternion.norm_mul,Units.mul_inv, LPSQuaternion.norm_one]
    have hdiv : u.val.norm ∣ 1 := ⟨_,e.symm⟩
    have hle := Int.le_of_dvd (by decide : (0:ℤ)<1) hdiv
    have hn : 0 ≤ u.val.norm := by unfold LPSQuaternion.norm; positivity
    have hne : u.val.norm ≠ 0 := by intro h; simp [h] at e
    omega
  · intro h
    have hs : lpsScaleQuaternion 1 1 = 1 := by apply LPSQuaternion.ext <;> simp [lpsScaleQuaternion]
    exact ⟨⟨t,t.conj,by rw [LPSQuaternion.mul_conj_self,h,hs],
      by rw [LPSQuaternion.conj_mul_self,h,hs]⟩,rfl⟩

/-- The units of the Lipschitz integer quaternion ring are exactly ±1, ±i,
±j, and ±k, with the axis and sign made explicit. -/
theorem isUnit_iff_signed_axis (t : LPSQuaternion) :
    IsUnit t ↔ ∃ i : Fin 4, ∃ b : Bool, t = signedUnit i b := by
  rw [isUnit_iff_norm_one]
  constructor
  · intro ht
    let hp : Nat.Prime 5 := by decide
    let h4 : 5%4=1 := by decide
    obtain ⟨⟨i,b,w⟩,h,_⟩ := existsUnique_factorization hp h4 0 t (by simpa using ht)
    have hw : w.1.1 = [] := List.length_eq_zero_iff.mp w.1.2
    exact ⟨i,b,by simpa [fullValue,lpsAlternatingQuaternionProduct,hw] using h.symm⟩
  · rintro ⟨i,b,rfl⟩
    exact signedUnit_norm i b

end IntervalsTuran.OriginalProof.Section2.QuaternionFactorization
