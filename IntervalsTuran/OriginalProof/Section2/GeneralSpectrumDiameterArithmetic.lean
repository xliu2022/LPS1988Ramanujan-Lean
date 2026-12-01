module
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthArithmetic
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPSLWords

/-! Two projective directions obstruct short paths simultaneously. The first
is the imaginary unit i, the second is the Hurwitz unit (1+i+j+k)/2.
The integral dot products of their lifts have opposite parities after
the second direction is normalized to the same squared norm. -/
@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
open QEC.Coding.TannerLiftedProduct

private theorem opposite_roots {q x y M : ℤ} (hp : Prime q)
    (hu : ¬ q ∣ 2*x) (hd : q^2 ∣ x^2-y^2)
    (hpar : x % 2 ≠ y % 2) (hx : x^2 ≤ M) (hy : y^2 ≤ M) :
    q^4 ≤ 4*M := by
  rcases GeneralPGL.prime_square_dvd_factor hp hu hd with h | h
  · have hne : x-y ≠ 0 := by omega
    have hh := GeneralLPS.sq_le_sq_of_dvd_of_ne_zero h hne
    nlinarith only [hh, hx, hy, sq_nonneg (x+y)]
  · have hne : x+y ≠ 0 := by omega
    have hh := GeneralLPS.sq_le_sq_of_dvd_of_ne_zero h hne
    nlinarith only [hh, hx, hy, sq_nonneg (x-y)]

private theorem int_unit {q : ℕ} [Fact q.Prime] (hq : 2 < q) {x : ℤ}
    (hx : (x : ZMod q) ≠ 0) : ¬ (q:ℤ) ∣ 2*x := by
  have htwo : (2 : ZMod q) ≠ 0 := by
    change ((2 : ℕ) : ZMod q) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hq
  intro hd
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hd
  exact mul_ne_zero htwo hx (by simpa using h)

private theorem shift_odd {q k m c x : ℤ} (s : ℤ)
    (hd : q^2 ∣ c*k-x^2) (hx : x^2 ≤ c*k)
    (he : k*s^2=m) :
    q^2 ∣ c*m-(x*s)^2 ∧ (x*s)^2 ≤ c*m := by
  obtain ⟨u,hu⟩ := hd
  refine ⟨⟨u*s^2,?_⟩,?_⟩
  · rw [← he]
    linear_combination s^2*hu
  · rw [← he]
    nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg s)]

/-- Uniform integer bound for an i-lift and a Hurwitz-unit lift of lengths
at most D. The constant 16 comes from comparing the two square roots at
common norm in the odd-odd case. -/
theorem two_directions_bound {p : ℕ} (a : Parameters p) {i j D : ℕ}
    (hiD : i ≤ D) (hjD : j ≤ D) (b s : ℤ)
    (hb : Even b) (hs : Odd s)
    (hbi : (a.q:ℤ)^2 ∣ (p:ℤ)^i-b^2) (hsj : (a.q:ℤ)^2 ∣ 4*(p:ℤ)^j-s^2)
    (hbi' : b^2 ≤ (p:ℤ)^i) (hsj' : s^2 ≤ 4*(p:ℤ)^j) :
    a.q^4 ≤ 16*p^D := by
  have hprime : Prime (a.q:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using a.prime)
  have hp1 : (1:ℤ) ≤ p := by exact_mod_cast a.degreePrime.one_le
  have hmono {l m : ℕ} (hh : l ≤ m) := pow_le_pow_right₀ hp1 hh
  have hpodd : Odd (p:ℤ) :=
    (a.degreePrime.odd_of_ne_two (by have h := a.degreeModFour; omega)).natCast
  have htwo : (2 : ZMod a.q) ≠ 0 := by
    change ((2 : ℕ) : ZMod a.q) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) a.two_lt
  have closed : (a.q:ℤ)^4 ≤ 16*(p:ℤ)^D := by
    rcases Nat.even_or_odd i with ⟨r,hr⟩ | ⟨r,hr⟩
    · have he : (p:ℤ)^i = ((p:ℤ)^r)^2 := by rw [hr,pow_add]; ring
      rw [he] at hbi hbi'
      have hh := opposite_roots hprime
        (int_unit a.two_lt (x := (p:ℤ)^r) (by simpa using pow_ne_zero r a.degree_nonzero))
        hbi (by obtain ⟨k,hk⟩ := hpodd.pow (n:=r); obtain ⟨l,hl⟩ := hb; omega) le_rfl hbi'
      rw [← he] at hh
      linarith only [hh,hmono hiD,show 0 ≤ (p:ℤ)^D by positivity]
    rcases Nat.even_or_odd j with ⟨t,ht⟩ | ⟨t,ht⟩
    · have he : 4*(p:ℤ)^j = (2*(p:ℤ)^t)^2 := by rw [ht,pow_add]; ring
      rw [he] at hsj hsj'
      have hh := opposite_roots hprime
        (int_unit a.two_lt (x := 2*(p:ℤ)^t) (by simpa using mul_ne_zero htwo (pow_ne_zero t a.degree_nonzero)))
        hsj (by obtain ⟨l,hl⟩ := hs; omega) le_rfl hsj'
      rw [← he] at hh
      linarith only [hh,hmono hjD]
    let m := max r t
    let L := 2*m+1
    let u : ℤ := (p:ℤ)^(m-r)
    let v : ℤ := (p:ℤ)^(m-t)
    have hrm : r ≤ m := le_max_left _ _
    have htm : t ≤ m := le_max_right _ _
    have hLD : L ≤ D := by dsimp [L,m]; rcases le_total r t with h | h <;> simp [max_def, h] <;> omega
    have hshift (n k : ℕ) (hn : n ≤ m) (hk : k=2*n+1) :
        (p:ℤ)^k * ((p:ℤ)^(m-n))^2 = (p:ℤ)^L := by
      rw [← pow_mul, ← pow_add]
      congr 1
      dsimp [L]
      omega
    obtain ⟨hbmod,hbsize⟩ := shift_odd (c:=1) u (by simpa using hbi) (by simpa using hbi') (hshift r i hrm hr)
    obtain ⟨hsmod,hssize⟩ := shift_odd (c:=4) v hsj hsj' (hshift t j htm ht)
    simp only [one_mul] at hbmod hbsize
    let x : ℤ := 2*(b*u)
    let y : ℤ := s*v
    have hxmod : (a.q:ℤ)^2 ∣ 4*(p:ℤ)^L-x^2 := by
      obtain ⟨w,hw⟩ := hbmod
      refine ⟨4*w,?_⟩
      dsimp [x]
      linear_combination 4*hw
    have hdiv : (a.q:ℤ)^2 ∣ x^2-y^2 := by
      convert dvd_sub hsmod hxmod using 1 <;> dsimp [y] <;> ring
    have hxunit : (x:ZMod a.q) ≠ 0 := by
      intro hz
      have hdivq : (a.q:ℤ) ∣ 4*(p:ℤ)^L-x^2 := (dvd_pow_self _ (by decide : 2≠0)).trans hxmod
      have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ a.q).mpr hdivq
      push_cast at hc
      rw [hz,zero_pow (by decide),sub_zero] at hc
      have hfour : (4: ZMod a.q) ≠ 0 := by convert mul_ne_zero htwo htwo using 1; norm_num
      exact mul_ne_zero hfour (pow_ne_zero _ a.degree_nonzero) hc
    have hxy : x%2 ≠ y%2 := by
      obtain ⟨k,hk⟩ := hs.mul (hpodd.pow (n:=m-t))
      change (2*(b*u))%2 ≠ (s*(p:ℤ)^(m-t))%2
      omega
    have hxsize : x^2 ≤ 4*(p:ℤ)^L := by dsimp [x]; nlinarith only [hbsize]
    have hh := opposite_roots hprime (int_unit a.two_lt hxunit) hdiv hxy hxsize hssize
    linarith only [hh,hmono hLD]
  exact_mod_cast closed

/-- Congruence conditions for the two vertices expressed directly on the
integer products of their shortest words. -/
theorem fourth_power_of_two_words {p : ℕ} (a : Parameters p) {D : ℕ}
    (wi wh : List (LPSGeneratorIndex p)) (hi : wi.length ≤ D) (hh : wh.length ≤ D)
    (hia : (a.q:ℤ) ∣ (lpsQuaternionWordProduct wi).a)
    (hic : (a.q:ℤ) ∣ (lpsQuaternionWordProduct wi).c)
    (hid : (a.q:ℤ) ∣ (lpsQuaternionWordProduct wi).d)
    (hhb : (a.q:ℤ) ∣ (lpsQuaternionWordProduct wh).b-(lpsQuaternionWordProduct wh).a)
    (hhc : (a.q:ℤ) ∣ (lpsQuaternionWordProduct wh).c-(lpsQuaternionWordProduct wh).a)
    (hhd : (a.q:ℤ) ∣ (lpsQuaternionWordProduct wh).d-(lpsQuaternionWordProduct wh).a) :
    a.q^4 ≤ 16*p^D := by
  let u := lpsQuaternionWordProduct wi
  let v := lpsQuaternionWordProduct wh
  let aux := lpsResiduePrimeSequence a.degreePrime a.degreeModFour 0
  have ui := norm_lpsQuaternionWordProduct aux wi
  have vh := norm_lpsQuaternionWordProduct aux wh
  have up : u.HasLPSParity := hasLPSParity_lpsQuaternionWordProduct aux wi
  have vp : v.HasLPSParity := hasLPSParity_lpsQuaternionWordProduct aux wh
  change u.norm = _ at ui
  change v.norm = _ at vh
  let s := v.a+v.b+v.c+v.d
  apply two_directions_bound a hi hh u.b s up.2.1
    (((vp.1.add_even vp.2.1).add_even vp.2.2.1).add_even vp.2.2.2)
  · obtain ⟨a',ha⟩ := hia
    obtain ⟨c',hc⟩ := hic
    obtain ⟨d',hd⟩ := hid
    change u.a = _ at ha
    change u.c = _ at hc
    change u.d = _ at hd
    refine ⟨a'^2+c'^2+d'^2,?_⟩
    rw [← ui]
    simp [LPSQuaternion.norm,ha,hc,hd]
    ring
  · obtain ⟨b',hb⟩ := hhb
    obtain ⟨c',hc⟩ := hhc
    obtain ⟨d',hd⟩ := hhd
    change v.b-v.a = _ at hb
    change v.c-v.a = _ at hc
    change v.d-v.a = _ at hd
    have eb : v.b=v.a+(a.q:ℤ)*b' := by omega
    have ec : v.c=v.a+(a.q:ℤ)*c' := by omega
    have ed : v.d=v.a+(a.q:ℤ)*d' := by omega
    refine ⟨3*(b'^2+c'^2+d'^2)-2*(b'*c'+c'*d'+d'*b'),?_⟩
    rw [← vh]
    simp only [LPSQuaternion.norm,s,eb,ec,ed]
    ring
  · rw [← ui]
    dsimp [LPSQuaternion.norm]
    nlinarith only [sq_nonneg u.a,sq_nonneg u.c,sq_nonneg u.d]
  · rw [← vh]
    dsimp [LPSQuaternion.norm,s]
    nlinarith only [sq_nonneg (v.a-v.b),sq_nonneg (v.a-v.c),sq_nonneg (v.a-v.d),
      sq_nonneg (v.b-v.c),sq_nonneg (v.b-v.d),sq_nonneg (v.c-v.d)]

#print axioms fourth_power_of_two_words
end IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
