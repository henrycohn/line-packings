module

public import LinePackings.Geometry.Contact.ContactBoundaryTrace
public import LinePackings.Geometry.Contact.ContactFaceBoundaryGraph

/-! # A waiting boundary consists of already exposed boundary pieces

Full remaining-region coverage includes unprocessed graph edges. Its open
partition excludes every waiting frontier point from that remaining open
region. Such a point is on the original frontier or a processed frontier.
-/

public section

namespace LinePackings

theorem frontier_first_waiting_subset {X : Type*} [TopologicalSpace X]
    (S D : Set X) (processed rest : List (Set X))
    (hDopen : IsOpen D) (hProcessedOpen : ∀ C ∈ processed, IsOpen C)
    (hRestOpen : ∀ Q ∈ rest, IsOpen Q)
    (hRestDisjoint : ∀ Q ∈ rest, Disjoint D Q)
    (hSeparate : ∀ C ∈ processed, Disjoint C D)
    (hSub : closure D ⊆ closure S)
    (hCover : ∀ z, (z ∈ D ∨ ∃ Q ∈ rest, z ∈ Q) ↔
      z ∈ S ∧ ∀ C ∈ processed, z ∉ closure C) :
    frontier D ⊆ frontier S ∪ ⋃ C ∈ processed, frontier C := by
  intro z hz
  by_cases hOriginal : z ∈ frontier S
  · exact Or.inl hOriginal
  · have hzS : z ∈ S := by
      have hUnion : z ∈ S ∪ frontier S := closure_eq_self_union_frontier S ▸ hSub hz.1
      exact hUnion.resolve_right hOriginal
    by_cases hOld : ∃ C ∈ processed, z ∈ frontier C
    · obtain ⟨C,hC,hzC⟩ := hOld
      exact Or.inr (Set.mem_iUnion.mpr ⟨C,Set.mem_iUnion.mpr ⟨hC,hzC⟩⟩)
    · have hAvoid (C : Set X) (hC : C ∈ processed) : z ∉ closure C := by
        intro hzC
        have hNotC : z ∉ C := fun h =>
          Set.disjoint_left.mp ((hSeparate C hC).closure_right (hProcessedOpen C hC)) h hz.1
        have hFront : z ∈ frontier C := by
          rw [(hProcessedOpen C hC).frontier_eq]
          exact ⟨hzC,hNotC⟩
        exact hOld ⟨C,hC,hFront⟩
      rcases (hCover z).mpr ⟨hzS,hAvoid⟩ with hzD | ⟨Q,hQ,hzQ⟩
      · exact False.elim (hz.2 (hDopen.interior_eq.symm ▸ hzD))
      · exact False.elim (Set.disjoint_left.mp ((hRestDisjoint Q hQ).closure_left (hRestOpen Q hQ)) hz.1 hzQ)

theorem frontier_waiting_subset {X : Type*} [TopologicalSpace X]
    (S : Set X) (processed waiting : List (Set X))
    (hProcessedOpen : ∀ C ∈ processed, IsOpen C) (hWaitingOpen : ∀ Q ∈ waiting, IsOpen Q)
    (hPair : waiting.Pairwise Disjoint)
    (hSeparate : ∀ C ∈ processed, ∀ Q ∈ waiting, Disjoint C Q)
    (hSub : ∀ Q ∈ waiting, closure Q ⊆ closure S)
    (hCover : ∀ z, (∃ Q ∈ waiting, z ∈ Q) ↔ z ∈ S ∧ ∀ C ∈ processed, z ∉ closure C)
    (D : Set X) (hD : D ∈ waiting) :
    frontier D ⊆ frontier S ∪ ⋃ C ∈ processed, frontier C := by
  classical
  have hPerm := List.perm_cons_erase hD
  have hPair' : (D::waiting.erase D).Pairwise Disjoint := hPair.perm hPerm (fun h => h.symm)
  have hRestOpen : ∀ Q ∈ waiting.erase D, IsOpen Q :=
    fun Q hQ => hWaitingOpen Q (hPerm.symm.subset (List.mem_cons_of_mem _ hQ))
  have hRestDisjoint : ∀ Q ∈ waiting.erase D, Disjoint D Q := (List.pairwise_cons.mp hPair').1
  have hCover' (z : X) : (z ∈ D ∨ ∃ Q ∈ waiting.erase D, z ∈ Q) ↔
      z ∈ S ∧ ∀ C ∈ processed, z ∉ closure C := by
    constructor
    · rintro (hzD | ⟨Q,hQ,hzQ⟩)
      · exact (hCover z).mp ⟨D,hD,hzD⟩
      · exact (hCover z).mp ⟨Q,hPerm.symm.subset (List.mem_cons_of_mem _ hQ),hzQ⟩
    · intro hz
      obtain ⟨Q,hQ,hzQ⟩ := (hCover z).mpr hz
      rcases List.mem_cons.mp (hPerm.subset hQ) with hQD | hQ
      · exact Or.inl (hQD ▸ hzQ)
      · exact Or.inr ⟨Q,hQ,hzQ⟩
  exact frontier_first_waiting_subset S D processed (waiting.erase D) (hWaitingOpen D hD)
    hProcessedOpen hRestOpen hRestDisjoint (fun C hC => hSeparate C hC D hD) (hSub D hD) hCover'

theorem exposed_vertices_of_marked_frontier_subset {N n m : ℕ} (P : LinePacking 3 N)
    (hn : 0 < n) (hm : 0 < m)
    (d : Fin n → ContactDart P) (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (S : Set (UnitSphere (Space 3))) (hfS : frontier S = Set.range Φ)
    (g : Fin m → ContactDart P) (hghead : ∀ i, (g i).snd = (g (finRotate m i)).fst)
    (Ψ : AddCircle (m : ℝ) → UnitSphere (Space 3))
    (hgmark : ∀ i t, Ψ (cyclicIntervalPoint i t) = contactArcParam P (g i) t)
    (D : Set (UnitSphere (Space 3))) (hfD : frontier D = Set.range Ψ)
    (processed : List (ContactFaceBase P))
    (hFront : frontier D ⊆ frontier S ∪ ⋃ x ∈ processed, frontier (contactFace P x)) :
    ∀ w ∈ Set.range (fun i => (g i).fst),
      w ∈ Set.range (fun i => (d i).fst) ∨ ∃ x ∈ processed, w ∈ contactFaceVertices P x := by
  intro w hw
  have hPoint : liftedSpherePoint P w ∈ frontier D := by
    rw [hfD]
    exact (liftedSpherePoint_mem_marked_curve_iff P hm g hghead Ψ hgmark w).mpr hw
  rcases hFront hPoint with hOriginal | hOld
  · rw [hfS] at hOriginal
    exact Or.inl ((liftedSpherePoint_mem_marked_curve_iff P hn d hhead Φ hmark w).mp hOriginal)
  · obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hOld
    obtain ⟨hx,hw⟩ := Set.mem_iUnion.mp hx
    exact Or.inr ⟨x,hx,(mem_contactFaceVertices P x w).mpr hw⟩

end LinePackings
