module

public import LinePackings.Geometry.Contact.ContactMarkedOrder
import Mathlib.Tactic.NormNum

/-! # The forward gap and the child retaining the original contact root

The ordered endpoint distances put the old root dart on the second child
with its ORIGINAL orientation and every original closed parameter. A
nonendpoint point excludes the face from the first child. The removed old
boundary interval has no point in the whole face closure except its ends.
-/

public section

namespace LinePackings

theorem exists_contact_child_root_dart {N n m1 m2 l : ℕ} (P : LinePacking 3 N)
    (d : Fin n → ContactDart P) (root j k : Fin n)
    (hj : 0 < cyclicIndexDistance root j)
    (hk : cyclicIndexDistance root k = 0 ∨
      cyclicIndexDistance root j < cyclicIndexDistance root k)
    (hdist : m1 = cyclicIndexDistance j k) (hsum : m1+m2 = n)
    (g : Fin (m2+l) → ContactDart P)
    (hold : ∀ i, i.val < m2 → g i = d (((finRotate n)^i.val) k))
    (Ψ : AddCircle ((m2+l : ℕ) : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Ψ (cyclicIntervalPoint i t) = contactArcParam P (g i) t) :
    ∃ i : Fin (m2+l),
      (i.val = cyclicIndexDistance k root ∧ i.val < m2 ∧ g i = d root) ∧
      (∀ t, Ψ (cyclicIntervalPoint i t) = contactArcParam P (d root) t) ∧
      sphereContactArc P (d root) ⊆ Set.range Ψ := by
  have hlt := cyclicIndexDistance_root_complement_lt root j k hj hk
  have hm : n-cyclicIndexDistance j k = m2 := by omega
  rw [hm] at hlt
  let i : Fin (m2+l) := ⟨cyclicIndexDistance k root,by omega⟩
  have hclock : ((finRotate n)^(cyclicIndexDistance k root)) k = root := by
    rw [← finCycle_eq_finRotate_pow k ⟨cyclicIndexDistance k root,cyclicIndexDistance_lt k root⟩]
    exact cyclicIndexDistance_spec k root
  have hroot : g i = d root := (hold i hlt).trans (congrArg d hclock)
  have hparameter (t : unitInterval) : Ψ (cyclicIntervalPoint i t) = contactArcParam P (d root) t :=
    (hmark i t).trans (congrArg (fun e => contactArcParam P e t) hroot)
  refine ⟨i,⟨rfl,hlt,hroot⟩,hparameter,?_⟩
  intro z hz
  obtain ⟨t,ht⟩ := (range_contactArcParam P (d root)).symm ▸ hz
  exact ⟨cyclicIntervalPoint i t,(hparameter t).trans ht⟩

theorem contact_cut_root_excludes_first_child {N n : ℕ} (P : LinePacking 3 N)
    (d : Fin n → ContactDart P) (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (root j k : Fin n) (a : unitInterval → UnitSphere (Space 3))
    (ha0 : a 0 = Φ (cyclicIntervalPoint j 0)) (ha1 : a 1 = Φ (cyclicIntervalPoint k 0))
    (hproper : ∀ t, t ≠ 0 → t ≠ 1 → a t ∉ Set.range Φ)
    (C D1 D2 : Set (UnitSphere (Space 3)))
    (hrootC : sphereContactArc P (d root) ⊆ closure C)
    (hrootD2 : sphereContactArc P (d root) ⊆ frontier D2)
    (hinter : closure D1 ∩ closure D2 = Set.range a) :
    ¬ closure C ⊆ closure D1 := by
  intro hsub
  let t : unitInterval := ⟨1/2,by norm_num⟩
  have ht0 : t ≠ 0 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [t] at hv
  have ht1 : t ≠ 1 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [t] at hv
  have hz := contactArcParam_mem P (d root) t
  have hA : contactArcParam P (d root) t ∈ Set.range a :=
    hinter ▸ ⟨hsub (hrootC hz),frontier_subset_closure (hrootD2 hz)⟩
  exact proper_arc_avoids_open_contact_boundary_edge P d Φ hmark a j k ha0 ha1 hproper root t ht0 ht1 hA

theorem cut_gap_old_interval_avoids_face_closure {N n m1 l : ℕ} (P : LinePacking 3 N)
    (d : Fin n → ContactDart P) (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hΦ : Topology.IsClosedEmbedding Φ)
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (j k : Fin n) (hdist : m1 = cyclicIndexDistance j k)
    (g : Fin (m1+l) → ContactDart P)
    (hold : ∀ i, i.val < m1 → g i = d (((finRotate n)^i.val) j))
    (Ψ : AddCircle ((m1+l : ℕ) : ℝ) → UnitSphere (Space 3))
    (hmarkG : ∀ i t, Ψ (cyclicIntervalPoint i t) = contactArcParam P (g i) t)
    (C G : Set (UnitSphere (Space 3))) (hfront : frontier G = Set.range Ψ)
    (a : unitInterval → UnitSphere (Space 3))
    (ha0 : a 0 = Φ (cyclicIntervalPoint j 0)) (ha1 : a 1 = Φ (cyclicIntervalPoint k 0))
    (hproper : ∀ t, t ≠ 0 → t ≠ 1 → a t ∉ Set.range Φ)
    (hinter : closure G ∩ closure C = Set.range a) :
    ∀ i : Fin n, 0 < cyclicIndexDistance j i → cyclicIndexDistance j i < m1 →
      liftedSpherePoint P (d i).fst ∉ closure C := by
  intro i hi0 him hC
  let q : Fin (m1+l) := ⟨cyclicIndexDistance j i,by omega⟩
  have hclock : ((finRotate n)^(cyclicIndexDistance j i)) j = i := by
    rw [← finCycle_eq_finRotate_pow j ⟨cyclicIndexDistance j i,cyclicIndexDistance_lt j i⟩]
    exact cyclicIndexDistance_spec j i
  have hqi : g q = d i := (hold q him).trans (congrArg d hclock)
  have hpoint : Ψ (cyclicIntervalPoint q 0) = liftedSpherePoint P (d i).fst :=
    (hmarkG q 0).trans ((congrArg (fun e => contactArcParam P e 0) hqi).trans (contactArcParam_zero P (d i)))
  have hG : liftedSpherePoint P (d i).fst ∈ frontier G := by
    rw [hfront]
    exact ⟨cyclicIntervalPoint q 0,hpoint⟩
  have hA : liftedSpherePoint P (d i).fst ∈ Set.range a :=
    hinter ▸ ⟨frontier_subset_closure hG,hC⟩
  have hΦpoint := (hmark i 0).trans (contactArcParam_zero P (d i))
  rw [← hΦpoint] at hA
  rcases (proper_arc_old_mark_mem_iff Φ hΦ.injective a j k ha0 ha1 hproper i).mp hA with hij | hik
  · subst i
    rw [cyclicIndexDistance_self] at hi0
    exact Nat.lt_irrefl 0 hi0
  · subst i
    rw [hdist] at him
    exact Nat.lt_irrefl _ him

end LinePackings
