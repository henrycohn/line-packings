module

public import LinePackings.Certificates.Geometry.StressBranchCheck
public import LinePackings.Certificates.Geometry.StressBranches
public import LinePackings.Certificates.Geometry.StressForest
public import LinePackings.Certificates.Geometry.SphericalStressRestrictionDarts
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-! # Realizing a checked stress branch by actual supported contact neighbors -/

public section
namespace LinePackings.Certificates.StressBranchCheck
open LinePackings.Certificates.Map Census StressRestriction

private def first {α : Type*} (l : List α) (hn : l.Nodup) {k : ℕ} (hk : k ≤ l.length) : Fin k ↪ α :=
  ⟨fun i => l.get (i.castLE hk),fun _ _ h => Fin.ext (congrArg (@Fin.val l.length) (hn.injective_get h))⟩

private theorem pref_mem {α : Type*} (l : List α) (hn : l.Nodup) {k : ℕ} (hk : k ≤ l.length) (i : Fin k) :
    first l hn hk i ∈ l := List.get_mem ..

private theorem in_first {α : Type*} {l : List α} (hn : l.Nodup) {k : ℕ} (hk : l.length = k) {a : α} (ha : a ∈ l) :
    ∃ i : Fin k, first l hn hk.ge i = a := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
  exact ⟨⟨i.val,hk ▸ i.isLt⟩,hi⟩

private theorem positive_pair {N mask : ℕ} {X : Configuration 3 N} {w : (contactsAt X (coherence X)) → ℝ}
    (hn : N ≤ 12) (hmask : ∀ d, stressDarts X w d ↔ d < 288 ∧ mask.testBit d = true)
    (i j : Fin N) : adjacent mask i.val j.val = true ↔ PositiveEdge X w i j := by
  have bit (b : Bool) :
      mask.testBit (24*i.val+2*j.val+b.toNat) = true ↔
      PositiveEdge X w i j ∧ decide (inner ℝ (X i) (X j) < 0) = b := by
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    have bound : 24*i.val+2*j.val+b.toNat < 288 := by have := i.isLt; have := j.isLt; omega
    rw [← dart_bit_iff X w hn i j b,hmask,and_iff_right bound]
  have h₀ := bit false
  have h₁ := bit true
  simp only [Bool.toNat_false,Nat.add_zero] at h₀
  simp only [Bool.toNat_true] at h₁
  rw [adjacent,Bool.or_eq_true,h₀,h₁]
  cases decide (inner ℝ (X i) (X j) < 0) <;> simp

private theorem incident_of_edge {N : ℕ} {X : Configuration 3 N} {w : (contactsAt X (coherence X)) → ℝ}
    {i j : Fin N} (h : PositiveEdge X w i j) :
    ∃ a : IncidentContact X i, a.other = j ∧ 0 < w a.val := by
  obtain ⟨a,ha,hb|hb⟩ := h
  · refine ⟨⟨a,Or.inl (congrArg Prod.fst hb)⟩,?_,ha⟩
    simp only [IncidentContact.other,hb,ite_true]
  · have hji : j < i := by simpa only [hb] using a.val.property
    refine ⟨⟨a,Or.inr (congrArg Prod.snd hb)⟩,?_,ha⟩
    simp only [IncidentContact.other,hb,ite_eq_right hji.ne]

private theorem vertex_of_edge {N : ℕ} {X : Configuration 3 N} {w : (contactsAt X (coherence X)) → ℝ}
    {i j : Fin N} (h : PositiveEdge X w i j) : PositiveVertex X w j := by
  obtain ⟨a,ha,hb|hb⟩ := h
  · exact ⟨a,ha,Or.inr (congrArg Prod.snd hb).symm⟩
  · exact ⟨a,ha,Or.inl (congrArg Prod.fst hb).symm⟩

/-- Both finite alternatives force a common angular velocity on the
entire positive support of the original packing. -/
theorem sound {N cap t mask : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {ρ : RotationWitness N} {e : CatalogueRotation N}
    (hm : ρ.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
    (hn : N ≤ 12) (hc : 0 < coherence (s.inRotation ρ))
    (w : (contactsAt (s.inRotation ρ) (coherence (s.inRotation ρ))) → ℝ)
    (hw : ∀ a, 0 ≤ w a)
    (heq : ∀ i, ∑ a, w a • contactPairGradient (s.inRotation ρ) a.val i = 0)
    (hmask : ∀ d, stressDarts (s.inRotation ρ) w d ↔ d < 288 ∧ mask.testBit d = true)
    (V : Configuration 3 N) (hT : ∀ i, inner ℝ (s.inRotation ρ i) (V i) = 0)
    (hF : ∀ i j, (projectiveContactGraph (s.inRotation ρ)).Adj i j →
      inner ℝ (s.inRotation ρ i) (V j) + inner ℝ (s.inRotation ρ j) (V i) = 0)
    (B : Space 3 →ₗ[ℝ] Space 3)
    (hB : ∀ i, PositiveVertex (s.inRotation ρ) w i → V i = B (s.inRotation ρ i))
    (hcheck : check t mask = true) :
    ∃ axis : Space 3, ∀ i, PositiveVertex (s.inRotation ρ) w i →
      V i = spaceCross axis (s.inRotation ρ i) := by
  let X := s.inRotation ρ
  let P : LinePacking 3 N := ⟨X,(s.rotation_facts hm).1⟩
  let S := PositiveVertex X w
  let f (i : Fin (nv t)) : Fin N := i.castLE (ht.order ▸ ht.fits)
  have finj : Function.Injective f := fun _ _ h => Fin.ext (congrArg (@Fin.val N) h)
  let all := List.finRange (nv t)
  let live := all.filter (fun i => Schur.occupied mask i.val)
  have live_nd : live.Nodup := (List.nodup_finRange _).filter _
  have alive {v : Fin (nv t)} (hv : v ∈ live) : S (f v) := by
    obtain ⟨d,hd,hbit⟩ := (Schur.occupied_iff ..).mp (List.mem_filter.mp hv).2
    have hv12 := v.isLt.trans_le ((ht.order ▸ ht.fits).trans hn)
    have hd' : stressDarts X w d := (hmask d).mpr ⟨by omega,hbit⟩
    exact (positiveVertex_iff X w _).mpr ((exists_stressDart_at_iff hn X w _).mp ⟨d,hd',hd⟩)
  let full (v : Fin (nv t)) := neighbors (dmask t) v live
  let branch := live.filter fun v => decide (3 ≤ (full v).length)
  change live.any (fun v => (neighbors mask v all).length == 3) || decide (2 ≤ branch.length) = true at hcheck
  rcases Bool.or_eq_true_iff.mp hcheck with h | h
  · obtain ⟨v,hv,hlen⟩ := List.any_eq_true.mp h
    let L := neighbors mask v all
    have h3 : L.length = 3 := beq_iff_eq.mp hlen
    have hnd : L.Nodup := (List.nodup_finRange _).filter _
    let indices := first L hnd h3.ge
    have he (j : Fin 3) : PositiveEdge X w (f v) (f (indices j)) := by
      have hm' := (List.mem_filter.mp (pref_mem L hnd h3.ge j)).2
      exact (positive_pair hn hmask ..).mp hm'
    choose E hother hweight using fun j => incident_of_edge (he j)
    have inj : Function.Injective E := fun i j h => indices.injective
      (finj ((hother i).symm.trans ((congrArg IncidentContact.other h).trans (hother j))))
    have hsub (j) : S (E j).other := (hother j) ▸ vertex_of_edge (he j)
    apply axis_on_support_of_three_weighted_neighbors P hc V S B hB hT hF w (alive hv) (heq _) E inj hweight hsub
    intro a h₀ h₁ h₂
    apply le_antisymm _ (hw _)
    apply le_of_not_gt
    intro hp
    have ha : a.other.val < nv t := ht.order ▸ (s.rotation_active_iff hm a.other).mp ⟨_,a.contact_adj.symm⟩
    let u : Fin (nv t) := ⟨a.other.val,ha⟩
    have hedge : PositiveEdge X w (f v) (f u) := ⟨a.val,hp,a.endpoints⟩
    have hmem : u ∈ L := List.mem_filter.mpr ⟨List.mem_finRange _,(positive_pair hn hmask ..).mpr hedge⟩
    obtain ⟨j,hj⟩ := in_first hnd h3 hmem
    have hh : E j = a := IncidentContact.other_injective ((hother j).trans (congrArg f hj))
    fin_cases j
    · exact h₀ hh.symm
    · exact h₁ hh.symm
    · exact h₂ hh.symm
  · have hcount : 2 ≤ branch.length := of_decide_eq_true h
    let centers := first branch (live_nd.filter _) hcount
    have in_branch (j : Fin 2) : centers j ∈ branch := pref_mem branch (live_nd.filter _) hcount j
    have sites (j : Fin 2) : centers j ∈ live := (List.mem_filter.mp (in_branch j)).1
    have enough (j : Fin 2) : 3 ≤ (full (centers j)).length :=
      of_decide_eq_true (List.mem_filter.mp (in_branch j)).2
    let atStar (j : Fin 2) := first (full (centers j)) (live_nd.filter _) (enough j)
    have edges (j : Fin 2) (k : Fin 3) : (projectiveContactGraph X).Adj (f (centers j)) (f (atStar j k)) := by
      have hx := (List.mem_filter.mp (pref_mem (full (centers j)) (live_nd.filter _) (enough j) k)).2
      rcases Bool.or_eq_true_iff.mp hx with hb | hb
      · exact rotation_neighbor_adj s hm ht hc _ _ (Or.inl ((dmask_testBit ..).mp hb))
      · exact rotation_neighbor_adj s hm ht hc _ _ (Or.inr ((dmask_testBit ..).mp hb))
    have in_support (j : Fin 2) (k : Fin 3) : S (f (atStar j k)) :=
      alive (List.mem_filter.mp (pref_mem (full (centers j)) (live_nd.filter _) (enough j) k)).1
    exact axis_on_support_of_two_contact_stars P hc V S B hB hT hF (finj.ne (centers.injective.ne (by decide)))
      (alive (sites 0)) (alive (sites 1)) (f ∘ atStar 0) (f ∘ atStar 1)
      (finj.comp (atStar 0).injective) (finj.comp (atStar 1).injective)
      (edges 0) (edges 1) (in_support 0) (in_support 1)

end LinePackings.Certificates.StressBranchCheck
