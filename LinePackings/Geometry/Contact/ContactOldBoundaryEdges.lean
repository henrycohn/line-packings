module

public import LinePackings.Geometry.Contact.ContactMarkedOrder

/-! # Old contact edges join consecutive original boundary positions

Whole-edge lookup and exact original vertex parameters determine either
boundary orientation. If both endpoints are positive there is no closing
wrap, so no original position lies strictly between their indices.
-/

public section

namespace LinePackings

theorem contact_marked_vertex_eq {N n L : ℕ} (P : LinePacking 3 N)
    (d : Fin n → ContactDart P) (f : Fin L → ContactDart P)
    (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (F : AddCircle (L : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (hFmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (f i) t)
    (i : Fin n) (q : Fin L) (h : Φ (cyclicIntervalPoint i 0) = F (cyclicIntervalPoint q 0)) :
    (d i).fst = (f q).fst := by
  have heq := ((hmark i 0).trans (contactArcParam_zero P (d i))).symm.trans
    (h.trans ((hFmark q 0).trans (contactArcParam_zero P (f q))))
  exact liftedPoint_injective P.property (congrArg Subtype.val heq)

theorem contact_old_edge_endpoint_indices {N n : ℕ} (P : LinePacking 3 N) (hn : 0 < n)
    (d : Fin n → ContactDart P) (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hΦ : Topology.IsClosedEmbedding Φ)
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (e : ContactDart P) (he : sphereContactArc P e ⊆ Set.range Φ) (j k : Fin n)
    (hs : (d j).fst = e.fst) (ht : (d k).fst = e.snd) :
    finRotate n j = k ∨ finRotate n k = j := by
  obtain ⟨hd,hinj,_,_⟩ := contact_marked_curve_incidence P hn d Φ hΦ hmark
  obtain ⟨q,hq | hq⟩ := (sphereContactArc_subset_marked_curve_iff P hn d Φ hmark e).mp he
  · have hj := hinj (hs.trans (congrArg (fun e : ContactDart P => e.fst) hq))
    have hk := hinj (ht.trans ((congrArg (fun e : ContactDart P => e.snd) hq).trans (hd q)))
    exact Or.inl ((congrArg (finRotate n) hj).trans hk.symm)
  · have hsource : (d j).fst = (d q).snd := hs.trans (congrArg (fun e : ContactDart P => e.fst) hq)
    have htarget : (d k).fst = (d q).fst := ht.trans (congrArg (fun e : ContactDart P => e.snd) hq)
    have hj := hinj (hsource.trans (hd q))
    have hk := hinj htarget
    exact Or.inr ((congrArg (finRotate n) hk).trans hj.symm)

theorem finRotate_positive_endpoints_no_between {n : ℕ} (j k : Fin n)
    (hj : 0 < j.val) (hk : 0 < k.val) (hstep : finRotate n j = k ∨ finRotate n k = j) :
    ∀ i : Fin n, min j.val k.val < i.val → i.val < max j.val k.val → False := by
  have hforward (u v : Fin n) (hv : 0 < v.val) (h : finRotate n u = v) : u.val+1 = v.val := by
    have hr := finRotate_pow_val u 1
    rw [pow_one,h] at hr
    have hun := u.isLt
    have hlt : u.val+1 < n := by
      by_contra hnot
      have heq : u.val+1 = n := by omega
      rw [heq,Nat.mod_self] at hr
      omega
    rw [Nat.mod_eq_of_lt hlt] at hr
    exact hr.symm
  rcases hstep with hstep | hstep
  · have hs := hforward j k hk hstep
    intro i hlo hhi
    rw [min_eq_left (by omega : j.val ≤ k.val)] at hlo
    rw [max_eq_right (by omega : j.val ≤ k.val)] at hhi
    omega
  · have hs := hforward k j hj hstep
    intro i hlo hhi
    rw [min_eq_right (by omega : k.val ≤ j.val)] at hlo
    rw [max_eq_left (by omega : k.val ≤ j.val)] at hhi
    omega

theorem contact_old_edge_no_between {N n : ℕ} (P : LinePacking 3 N) (hn : 0 < n)
    (d : Fin n → ContactDart P) (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hΦ : Topology.IsClosedEmbedding Φ)
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (e : ContactDart P) (he : sphereContactArc P e ⊆ Set.range Φ) (j k : Fin n)
    (hs : (d j).fst = e.fst) (ht : (d k).fst = e.snd)
    (hj : 0 < j.val) (hk : 0 < k.val) :
    ∀ i : Fin n, min j.val k.val < i.val → i.val < max j.val k.val → False :=
  finRotate_positive_endpoints_no_between j k hj hk
    (contact_old_edge_endpoint_indices P hn d Φ hΦ hmark e he j k hs ht)

end LinePackings
