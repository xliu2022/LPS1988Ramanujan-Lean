/- Quantitative counts in dyadic intervals from the AP prime number theorem. -/
module
public import IntervalsTuran.OriginalProof.Section2.PrimeSequence
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
open Filter Finset Real
open scoped Topology BigOperators
namespace IntervalsTuran.LPS1988

/-- Primes congruent to 1 mod 4 in (X,2X]. -/
def dyadicPrimes (X : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2*X)).filter fun n => n.Prime ∧ n%4=1

@[simp] theorem mem_dyadicPrimes {n X : ℕ} :
    n ∈ dyadicPrimes X ↔ (X<n ∧ n≤2*X) ∧ n.Prime ∧ n%4=1 := by simp [dyadicPrimes]

private theorem dyadic_logSum_eq (X : ℕ) :
    Spectral.primeProgressionLogSum 4 1 ((2*X:ℕ):ℝ) - Spectral.primeProgressionLogSum 4 1 X =
      ∑ n ∈ dyadicPrimes X, Real.log n := by
  classical
  let P := fun n : ℕ => n.Prime ∧ n%4=1
  have h (Y : ℕ) : Spectral.primeProgressionLogSum 4 1 (Y:ℝ) =
      ∑ n ∈ (Finset.Ioc 0 Y).filter P, Real.log n := by
    unfold Spectral.primeProgressionLogSum Spectral.weightedCounting
    simp only [Nat.floor_natCast]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext n
    simp [Spectral.primeInProgression,P,Nat.ModEq]
  rw [h,h,← Finset.Ioc_union_Ioc_eq_Ioc (a:=0) (b:=X) (c:=2*X) (by omega) (by omega),
    Finset.filter_union,Finset.sum_union]
  · change _ - _ = ∑ n ∈ (Finset.Ioc X (2*X)).filter P, Real.log n
    ring
  · exact (Finset.Ioc_disjoint_Ioc_of_le (le_refl X)).mono (filter_subset _ _) (filter_subset _ _)

private theorem dyadic_logSum_lower :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)/4 ≤ ∑ n ∈ dyadicPrimes X, Real.log n := by
  let S := Spectral.primeProgressionLogSum 4 1
  have hlim : Tendsto (fun x : ℝ => S x / x) atTop (𝓝 (1/2)) := by
    simpa [S,show Nat.totient 4 = 2 by decide,one_div] using
      OriginalProof.Section2.primeProgressionLogSum_limit (modulus:=4) (residue:=1) (by decide) (by decide)
  have hh := hlim.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have hd : Tendsto (fun x : ℝ => (S (2*x)-S x)/x) atTop (𝓝 (1/2)) := by
    have h' : Tendsto (fun x : ℝ => S (2*x)/x) atTop (𝓝 ((1/2)*2)) := by
      apply (hh.mul_const 2).congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      dsimp only [Function.comp_apply,id_eq]
      field_simp
    simpa only [sub_div,show (1/2:ℝ)*2-1/2 = 1/2 by norm_num] using h'.sub hlim
  have d := (hd.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_nhds (by norm_num : (1/4:ℝ)<1/2))
  filter_upwards [d,eventually_gt_atTop (0:ℕ)] with X hX hpos
  change (1/4:ℝ) < (S (2*(X:ℝ))-S X)/(X:ℝ) at hX
  have hpos' : (0:ℝ)<X := by exact_mod_cast hpos
  have hmul := (lt_div_iff₀ hpos').mp hX
  rw [← dyadic_logSum_eq]
  push_cast
  change (X:ℝ)/4 ≤ S (2*(X:ℝ)) - S X
  linarith

private theorem dyadic_logSum_upper {X : ℕ} (hx : 2≤X) :
    (∑ n ∈ dyadicPrimes X, Real.log n) ≤ (dyadicPrimes X).card * (2*Real.log X) := by
  have hX : (2:ℝ)≤X := by exact_mod_cast hx
  calc
    _ ≤ ∑ _n ∈ dyadicPrimes X, 2*Real.log X := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨⟨hnx,hn2⟩,_,_⟩ := mem_dyadicPrimes.mp hn
      have hpos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
      have hle : (n:ℝ) ≤ 2*X := by exact_mod_cast hn2
      have h := Real.log_le_log hpos hle
      rw [Real.log_mul (by norm_num) (by linarith)] at h
      linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hX]
    _ = _ := by simp

/-- The AP prime-number theorem gives at least X/(8 log X) such primes for
all sufficiently large natural X. -/
theorem dyadicPrimes_card_lower_log :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)/(8*Real.log X) ≤ (dyadicPrimes X).card := by
  filter_upwards [dyadic_logSum_lower,eventually_ge_atTop 2] with X h hX
  have hpos := Real.log_pos (show (1:ℝ)<X by exact_mod_cast (by omega : 1<X))
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [h.trans (dyadic_logSum_upper hX)]

theorem dyadicPrimes_card_lower_rpow (ε : ℝ) (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^(1-ε) ≤ (dyadicPrimes X).card := by
  have hsmall := (isLittleO_log_rpow_atTop he).bound (by norm_num : (0:ℝ)<1/8)
  have hN := tendsto_natCast_atTop_atTop.eventually hsmall
  filter_upwards [hN,dyadicPrimes_card_lower_log,eventually_ge_atTop 2] with X h hl hx
  have hX : (1:ℝ)<X := by exact_mod_cast (by omega : 1<X)
  have hpos : (0:ℝ)<X := by linarith
  have hlog := Real.log_pos hX
  have hpow := Real.rpow_pos_of_pos hpos ε
  have hs : Real.log X ≤ (1/8)*(X:ℝ)^ε := by
    simpa only [Real.norm_eq_abs,abs_of_pos hlog,abs_of_pos hpow] using h
  have ha := (div_le_iff₀ (by positivity)).mp hl
  rw [Real.rpow_sub hpos,Real.rpow_one]
  apply (div_le_iff₀ hpow).mpr
  nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ (dyadicPrimes X).card)]

/-- In the interval (t^k,2t^k] there are at least t^(k−1) primes ≡1 mod 4,
uniformly for all sufficiently large t at each fixed k≥2. -/
theorem dyadicPrimes_card_pow (k : ℕ) (hk : 2≤k) :
    ∀ᶠ t : ℕ in atTop, t^(k-1) ≤ (dyadicPrimes (t^k)).card := by
  have hkR : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
  have ht : Tendsto (fun t : ℕ => t^k) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun t : ℕ => t) _ tendsto_id
    intro t
    exact Nat.le_pow (by omega)
  filter_upwards [ht.eventually (dyadicPrimes_card_lower_rpow ((k:ℝ)⁻¹) (inv_pos.mpr hkR))] with t h
  push_cast at h
  rw [← Real.rpow_natCast_mul (by positivity)] at h
  have he : (k:ℝ)*(1-(k:ℝ)⁻¹) = ((k-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega)]
    field_simp
    norm_num
  rw [he,Real.rpow_natCast] at h
  exact_mod_cast h

end IntervalsTuran.LPS1988
