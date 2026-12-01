/- Distance in a group quotient of the quaternion Cayley tree, including
the supremum–infimum formula (5.1) of LPS. -/
module
public import IntervalsTuran.OriginalProof.Section2.QuaternionQuotientGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam

@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ} (hp : p.Prime) (h4 : p%4=1) (N : Subgroup (Lambda p)) [N.Normal]

/-- Projection may contract an edge to a single vertex. -/
theorem project_walk {u v : Lambda p} (w : (lambdaGraph hp h4).Walk u v) :
    ∃ w' : (quotientGraph hp h4 N).Walk (QuotientGroup.mk u) (QuotientGroup.mk v), w'.length ≤ w.length := by
  induction w with
  | nil => exact ⟨.nil,le_rfl⟩
  | @cons u v z h w ih =>
    obtain ⟨w',hw⟩ := ih
    by_cases he : (QuotientGroup.mk u : Lambda p ⧸ N) = QuotientGroup.mk v
    · rw [he]
      exact ⟨w',by simp; omega⟩
    · obtain ⟨t,ht⟩ := h
      have ha : (quotientGraph hp h4 N).Adj (QuotientGroup.mk u) (QuotientGroup.mk v) :=
        ⟨he,t,by rw [ht,QuotientGroup.mk_mul,QuotientGroup.mk_inv]⟩
      exact ⟨w'.cons ha,Nat.succ_le_succ hw⟩

/-- Starting at a specified representative of the initial coset, every
quotient walk lifts to a tree walk of exactly the same length. -/
theorem lift_walk {x y : Lambda p ⧸ N} (w : (quotientGraph hp h4 N).Walk x y) (u : Lambda p)
    (hu : QuotientGroup.mk u = x) :
    ∃ v : Lambda p, QuotientGroup.mk v = y ∧
      ∃ w' : (lambdaGraph hp h4).Walk u v, w'.length = w.length := by
  induction w generalizing u with
  | nil => exact ⟨u,hu,.nil,rfl⟩
  | @cons x y z h w ih =>
    obtain ⟨_,t,ht⟩ := h
    have hstart : QuotientGroup.mk (u*direction hp h4 t) = y := by
      rw [QuotientGroup.mk_mul,hu,ht,mul_inv_cancel_left]
    obtain ⟨v,hv,w',hw'⟩ := ih _ hstart
    have he : (lambdaGraph hp h4).Adj u (u*direction hp h4 t) := ⟨t,by simp⟩
    exact ⟨v,hv,w'.cons he,congrArg Nat.succ hw'⟩

theorem quotientGraph_connected : (quotientGraph hp h4 N).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨QuotientGroup.mk (1 : Lambda p),?_⟩
  intro y
  obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨w,_,_⟩ := (lambdaGraph_connected hp h4).exists_path_of_dist 1 v
  obtain ⟨w',_⟩ := project_walk hp h4 N w
  exact ⟨w'⟩

theorem quotient_distance_le (u v : Lambda p) :
    (quotientGraph hp h4 N).dist (QuotientGroup.mk u) (QuotientGroup.mk v) ≤
      (lambdaGraph hp h4).dist u v := by
  obtain ⟨w,_,hw⟩ := (lambdaGraph_connected hp h4).exists_path_of_dist u v
  obtain ⟨w',hw'⟩ := project_walk hp h4 N w
  exact ((quotientGraph hp h4 N).dist_le w').trans (hw'.trans_eq hw)

/-- The quotient distance equals the minimum distance to the normal subgroup
orbit of the endpoint, with the same left action as in formula (5.1). -/
theorem quotient_dist_eq_orbit_inf (u v : Lambda p) :
    (quotientGraph hp h4 N).dist (QuotientGroup.mk u) (QuotientGroup.mk v) =
      sInf (Set.range (fun γ : N => (lambdaGraph hp h4).dist u (γ.val*v))) := by
  apply le_antisymm
  · apply le_csInf (Set.range_nonempty _)
    rintro n ⟨γ,rfl⟩
    have hγ : (QuotientGroup.mk γ.val : Lambda p ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).mpr γ.property
    simpa [QuotientGroup.mk_mul,hγ] using quotient_distance_le hp h4 N u (γ.val*v)
  · obtain ⟨w,_,hw⟩ := (quotientGraph_connected hp h4 N).exists_path_of_dist (QuotientGroup.mk u) (QuotientGroup.mk v)
    obtain ⟨v',hv,w',hw'⟩ := lift_walk hp h4 N w u rfl
    let γ : N := ⟨v'*v⁻¹, (QuotientGroup.eq_one_iff _).mp (by simp [QuotientGroup.mk_mul,QuotientGroup.mk_inv,hv])⟩
    have he : γ.val*v = v' := by simp [γ]
    have hmin := Nat.sInf_le (s := Set.range (fun δ : N => (lambdaGraph hp h4).dist u (δ.val*v)))
      (Set.mem_range_self γ)
    rw [he] at hmin
    exact hmin.trans (((lambdaGraph hp h4).dist_le w').trans_eq (hw'.trans hw))

/-- LPS equation (5.1), for every finite quotient of the arithmetic tree. -/
theorem quotient_diameter_eq_orbit_sup_inf [Finite (Lambda p ⧸ N)] :
    (quotientGraph hp h4 N).diam = sSup (Set.range (fun uv : Lambda p × Lambda p =>
      sInf (Set.range (fun γ : N => (lambdaGraph hp h4).dist uv.1 (γ.val*uv.2))))) := by
  symm
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨x,y,hxy⟩ := (quotientGraph hp h4 N).exists_dist_eq_diam
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨(u,v),(quotient_dist_eq_orbit_inf hp h4 N u v).symm.trans hxy⟩
  · rintro n ⟨⟨u,v⟩,rfl⟩
    change sInf (Set.range (fun γ : N => (lambdaGraph hp h4).dist u (γ.val*v))) ≤ _
    rw [← quotient_dist_eq_orbit_inf]
    exact SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp (quotientGraph_connected hp h4 N))

private theorem diameter_le_of_surjective {V W : Type*} [Finite V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (hs : Function.Surjective f)
    (hc : G.Connected) : H.diam ≤ G.diam := by
  let := hc.nonempty
  obtain ⟨v,w,hw⟩ := H.exists_dist_eq_diam
  obtain ⟨x,rfl⟩ := hs v
  obtain ⟨y,rfl⟩ := hs w
  obtain ⟨c,_,h⟩ := hc.exists_path_of_dist x y
  rw [← hw]
  exact (H.dist_le (c.map f)).trans ((c.length_map f).le.trans (h.le.trans
    (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hc))))

theorem concrete_diameter_eq_orbit_sup_inf {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (e : quotientGraph hp h4 N ≃g G) :
    G.diam = sSup (Set.range (fun uv : Lambda p × Lambda p =>
      sInf (Set.range (fun γ : N => (lambdaGraph hp h4).dist uv.1 (γ.val*uv.2))))) := by
  let : Finite (Lambda p ⧸ N) := Finite.of_injective e e.injective
  rw [← quotient_diameter_eq_orbit_sup_inf hp h4 N]
  have hc := quotientGraph_connected hp h4 N
  exact le_antisymm (diameter_le_of_surjective e.toHom e.surjective hc)
    (diameter_le_of_surjective e.symm.toHom e.symm.surjective (e.connected_iff.mp hc))

end IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
