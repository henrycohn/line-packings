module

public import LinePackings.Geometry.Contact.ContactArcParameterFibers
public import LinePackings.Geometry.Topology.CyclicIntervalParameters
import Mathlib.Tactic.NormNum

/-! # Exact contact-edge and vertex membership in a supplied marked boundary

Every original closed edge parameter is retained. An interior point of a
contact edge lies on this boundary exactly when that entire undirected
edge is one of its edges. Contact vertices occur only at original marks.
-/

public section

namespace LinePackings

theorem range_contact_marked_curve {N n : ℕ} (P : LinePacking 3 N) (hn : 0 < n)
    (d : Fin n → ContactDart P) (F : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (d i) t) :
    Set.range F = ⋃ i, sphereContactArc P (d i) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨⟨i,t⟩,rfl⟩ := cyclicIntervalPoint_surjective hn x
    rw [hmark]
    exact Set.mem_iUnion.mpr ⟨i,contactArcParam_mem P (d i) t⟩
  · intro hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    obtain ⟨t,ht⟩ := (range_contactArcParam P (d i)).symm ▸ hi
    exact ⟨cyclicIntervalPoint i t,(hmark i t).trans ht⟩

theorem range_contact_marked_curve_subset_trace {N n : ℕ} (P : LinePacking 3 N) (hn : 0 < n)
    (d : Fin n → ContactDart P) (F : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (d i) t) :
    Set.range F ⊆ sphereContactTrace P := by
  rw [range_contact_marked_curve P hn d F hmark]
  intro z hz
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  exact sphereContactArc_subset_trace P (d i) hi

theorem contactArcParam_mem_marked_curve_iff {N n : ℕ} (P : LinePacking 3 N) (hn : 0 < n)
    (d : Fin n → ContactDart P) (F : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (e : ContactDart P) (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    contactArcParam P e t ∈ Set.range F ↔ ∃ i, e = d i ∨ e = (d i).symm := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨⟨i,s⟩,rfl⟩ := cyclicIntervalPoint_surjective hn x
    have heq : contactArcParam P e t = contactArcParam P (d i) s := hx.symm.trans (hmark i s)
    rcases (contactArcParam_eq_iff P e (d i) t s).mp heq with
      ⟨hedge,_⟩ | ⟨hedge,_⟩ | ⟨h0,_⟩ | ⟨h0,_⟩ | ⟨h1,_⟩ | ⟨h1,_⟩
    · exact ⟨i,Or.inl hedge⟩
    · exact ⟨i,Or.inr hedge⟩
    · exact False.elim (ht0 h0)
    · exact False.elim (ht0 h0)
    · exact False.elim (ht1 h1)
    · exact False.elim (ht1 h1)
  · rintro ⟨i,hedge | hedge⟩
    · rw [range_contact_marked_curve P hn d F hmark]
      exact Set.mem_iUnion.mpr ⟨i,hedge ▸ contactArcParam_mem P e t⟩
    · rw [range_contact_marked_curve P hn d F hmark]
      apply Set.mem_iUnion.mpr
      refine ⟨i,?_⟩
      rw [← sphereContactArc_symm P (d i),← hedge]
      exact contactArcParam_mem P e t

theorem sphereContactArc_subset_marked_curve_iff {N n : ℕ} (P : LinePacking 3 N) (hn : 0 < n)
    (d : Fin n → ContactDart P) (F : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (e : ContactDart P) :
    sphereContactArc P e ⊆ Set.range F ↔ ∃ i, e = d i ∨ e = (d i).symm := by
  constructor
  · intro hsub
    let t : unitInterval := ⟨1/2,by norm_num⟩
    have ht0 : t ≠ 0 := by
      intro h
      have hv := congrArg Subtype.val h
      norm_num [t] at hv
    have ht1 : t ≠ 1 := by
      intro h
      have hv := congrArg Subtype.val h
      norm_num [t] at hv
    exact (contactArcParam_mem_marked_curve_iff P hn d F hmark e t ht0 ht1).mp
      (hsub (contactArcParam_mem P e t))
  · rintro ⟨i,hedge | hedge⟩
    · rw [hedge,range_contact_marked_curve P hn d F hmark]
      exact Set.subset_iUnion (fun j : Fin n => sphereContactArc P (d j)) i
    · rw [hedge,sphereContactArc_symm,range_contact_marked_curve P hn d F hmark]
      exact Set.subset_iUnion (fun j : Fin n => sphereContactArc P (d j)) i

theorem open_contactArc_avoids_marked_curve {N n : ℕ} (P : LinePacking 3 N) (hn : 0 < n)
    (d : Fin n → ContactDart P) (F : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (e : ContactDart P) (hnot : ¬ sphereContactArc P e ⊆ Set.range F)
    (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    contactArcParam P e t ∉ Set.range F := by
  intro ht
  exact hnot ((sphereContactArc_subset_marked_curve_iff P hn d F hmark e).mpr
    ((contactArcParam_mem_marked_curve_iff P hn d F hmark e t ht0 ht1).mp ht))

theorem liftedSpherePoint_mem_marked_curve_iff {N n : ℕ} (P : LinePacking 3 N) (hn : 0 < n)
    (d : Fin n → ContactDart P) (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (F : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (u : LiftedVertex N) :
    liftedSpherePoint P u ∈ Set.range F ↔ ∃ i, (d i).fst = u := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨⟨i,t⟩,rfl⟩ := cyclicIntervalPoint_surjective hn x
    have heq := (hmark i t).symm.trans hx
    rcases (contactArcParam_eq_liftedSpherePoint_iff P (d i) t u).mp heq with ⟨_,hi⟩ | ⟨_,hi⟩
    · exact ⟨i,hi⟩
    · exact ⟨finRotate n i,(hhead i).symm.trans hi⟩
  · rintro ⟨i,rfl⟩
    exact ⟨cyclicIntervalPoint i 0,(hmark i 0).trans (contactArcParam_zero P (d i))⟩

end LinePackings
