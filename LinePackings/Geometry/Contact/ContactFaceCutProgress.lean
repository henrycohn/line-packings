module

public import LinePackings.Geometry.Contact.ContactFaceDepartureArcs
public import Mathlib.Data.Set.Card

/-! # The exposed face stays in one child and gains a whole boundary edge

The other child is an actual gap: its closure meets the whole face closure
in exactly the original cutting arc. All old shared boundary edges remain
on the face-containing child, and an originally departing edge is added.
The finite shared-edge count therefore increases strictly.
-/

public section

namespace LinePackings

theorem preconnected_subset_one_arc_component {X : Type*} [TopologicalSpace X]
    (S A C D₁ D₂ : Set X) (hC : IsPreconnected C) (hne : C.Nonempty)
    (hCS : C ⊆ S) (hCA : Disjoint C A) (hcover : D₁ ∪ D₂ = S \ A)
    (hcomp₁ : ∀ x ∈ D₁, connectedComponentIn (S \ A) x = D₁)
    (hcomp₂ : ∀ x ∈ D₂, connectedComponentIn (S \ A) x = D₂) :
    (C ⊆ D₁ ∧ closure C ⊆ closure D₁) ∨ (C ⊆ D₂ ∧ closure C ⊆ closure D₂) := by
  have hsub : C ⊆ S \ A := fun x hx => ⟨hCS hx,fun ha => Set.disjoint_left.mp hCA hx ha⟩
  obtain ⟨x,hx⟩ := hne
  have hxD : x ∈ D₁ ∪ D₂ := hcover.symm ▸ hsub hx
  have hcomponent := hC.subset_connectedComponentIn hx hsub
  rcases hxD with hx₁ | hx₂
  · rw [hcomp₁ x hx₁] at hcomponent
    exact Or.inl ⟨hcomponent,closure_mono hcomponent⟩
  · rw [hcomp₂ x hx₂] at hcomponent
    exact Or.inr ⟨hcomponent,closure_mono hcomponent⟩

theorem arc_gap_closure_properties {X : Type*} [TopologicalSpace X]
    (S A C G H : Set X) (hoS : IsOpen S) (hoG : IsOpen G) (hoH : IsOpen H)
    (hd : Disjoint G H) (hHS : H ⊆ S) (hCH : C ⊆ H) (hAC : A ⊆ closure C)
    (hinter : closure G ∩ closure H = A) :
    Disjoint (closure G) C ∧ Disjoint G (closure C) ∧ closure G ∩ closure C = A ∧
      A ⊆ frontier G ∧ A ⊆ frontier H ∧ frontier C ∩ frontier S ⊆ frontier H := by
  have hclGH : closure G ⊆ Hᶜ := closure_minimal
    (fun _ hx hy => Set.disjoint_left.mp hd hx hy) hoH.isClosed_compl
  have hclHG : closure H ⊆ Gᶜ := closure_minimal
    (fun _ hx hy => Set.disjoint_left.mp hd hy hx) hoG.isClosed_compl
  have hclCH := closure_mono hCH
  refine ⟨Set.disjoint_left.mpr (fun _ hx hy => hclGH hx (hCH hy)),
    Set.disjoint_left.mpr (fun _ hx hy => hclHG (hclCH hy) hx),?_,?_,?_,?_⟩
  · apply Set.Subset.antisymm
    · rintro x ⟨hxG,hxC⟩
      exact hinter ▸ ⟨hxG,hclCH hxC⟩
    · intro x hx
      have hboth : x ∈ closure G ∩ closure H := hinter.symm ▸ hx
      exact ⟨hboth.1,hAC hx⟩
  · intro x hx
    have hboth : x ∈ closure G ∩ closure H := hinter.symm ▸ hx
    rw [hoG.frontier_eq]
    exact ⟨hboth.1,hclHG hboth.2⟩
  · intro x hx
    have hboth : x ∈ closure G ∩ closure H := hinter.symm ▸ hx
    rw [hoH.frontier_eq]
    exact ⟨hboth.2,hclGH hboth.1⟩
  · rintro x ⟨hxC,hxS⟩
    have hxcl := hclCH (frontier_subset_closure hxC)
    rw [hoS.frontier_eq] at hxS
    rw [hoH.frontier_eq]
    exact ⟨hxcl,fun hxH => hxS.2 (hHS hxH)⟩

theorem first_contact_edge_subset_prefix_image {N L m : ℕ} (P : LinePacking 3 N)
    (hm : 0 < m) (hmL : m < L) (f : Fin L → ContactDart P) (r : Fin L)
    (a : unitInterval → UnitSphere (Space 3))
    (hpiece : ∀ i : Fin m, ∀ t, a (arcIntervalPoint hm i t) =
      contactArcParam P (f (finCycle r ⟨i.val,i.isLt.trans hmL⟩)) t) :
    sphereContactArc P (f r) ⊆ Set.range a := by
  let : NeZero L := r.neZero
  have hzero : finCycle r (⟨0,hm.trans hmL⟩ : Fin L) = r := by
    rw [finCycle_apply]
    change (0 : Fin L)+r = r
    exact zero_add r
  intro z hz
  obtain ⟨t,rfl⟩ := (range_contactArcParam P (f r)).symm ▸ hz
  refine ⟨arcIntervalPoint hm ⟨0,hm⟩ t,?_⟩
  have h := hpiece ⟨0,hm⟩ t
  rw [hzero] at h
  exact h

theorem contactFace_arc_cut_progress {N : ℕ} (P : LinePacking 3 N) (x : ContactFaceBase P)
    (S : Set (UnitSphere (Space 3))) (hoS : IsOpen S) (hCS : contactFace P x ⊆ S)
    (a : unitInterval → UnitSphere (Space 3)) (hA : Set.range a ⊆ frontier (contactFace P x))
    (e : ContactDart P) (heA : sphereContactArc P e ⊆ Set.range a)
    (heOld : ¬ sphereContactArc P e ⊆ frontier S)
    (D₁ D₂ : Set (UnitSphere (Space 3))) (ho₁ : IsOpen D₁) (ho₂ : IsOpen D₂)
    (hD₁S : D₁ ⊆ S) (hD₂S : D₂ ⊆ S) (hd : Disjoint D₁ D₂)
    (hinter : closure D₁ ∩ closure D₂ = Set.range a) (hcover : D₁ ∪ D₂ = S \ Set.range a)
    (hcomp₁ : ∀ z ∈ D₁, connectedComponentIn (S \ Set.range a) z = D₁)
    (hcomp₂ : ∀ z ∈ D₂, connectedComponentIn (S \ Set.range a) z = D₂) :
    (contactFace P x ⊆ D₁ ∧ closure (contactFace P x) ⊆ closure D₁ ∧
      Disjoint (closure D₂) (contactFace P x) ∧ Disjoint D₂ (closure (contactFace P x)) ∧
      closure D₂ ∩ closure (contactFace P x) = Set.range a ∧
      (∀ f : ContactDart P, sphereContactArc P f ⊆ frontier (contactFace P x) →
        sphereContactArc P f ⊆ frontier S → sphereContactArc P f ⊆ frontier D₁) ∧
      {f : ContactDart P | sphereContactArc P f ⊆ frontier (contactFace P x) ∧ sphereContactArc P f ⊆ frontier S}.ncard <
        {f : ContactDart P | sphereContactArc P f ⊆ frontier (contactFace P x) ∧ sphereContactArc P f ⊆ frontier D₁}.ncard) ∨
    (contactFace P x ⊆ D₂ ∧ closure (contactFace P x) ⊆ closure D₂ ∧
      Disjoint (closure D₁) (contactFace P x) ∧ Disjoint D₁ (closure (contactFace P x)) ∧
      closure D₁ ∩ closure (contactFace P x) = Set.range a ∧
      (∀ f : ContactDart P, sphereContactArc P f ⊆ frontier (contactFace P x) →
        sphereContactArc P f ⊆ frontier S → sphereContactArc P f ⊆ frontier D₂) ∧
      {f : ContactDart P | sphereContactArc P f ⊆ frontier (contactFace P x) ∧ sphereContactArc P f ⊆ frontier S}.ncard <
        {f : ContactDart P | sphereContactArc P f ⊆ frontier (contactFace P x) ∧ sphereContactArc P f ⊆ frontier D₂}.ncard) := by
  have hCA : Disjoint (contactFace P x) (Set.range a) := Set.disjoint_left.mpr (by
    intro z hzC hzA
    have hf := hA hzA
    rw [(isOpen_contactFace P x).frontier_eq] at hf
    exact hf.2 hzC)
  have hside (G H : Set (UnitSphere (Space 3))) (hoG : IsOpen G) (hoH : IsOpen H)
      (hdis : Disjoint G H) (hHS : H ⊆ S) (hCH : contactFace P x ⊆ H)
      (hinterGH : closure G ∩ closure H = Set.range a) :
      Disjoint (closure G) (contactFace P x) ∧ Disjoint G (closure (contactFace P x)) ∧
        closure G ∩ closure (contactFace P x) = Set.range a ∧
        (∀ f : ContactDart P, sphereContactArc P f ⊆ frontier (contactFace P x) →
          sphereContactArc P f ⊆ frontier S → sphereContactArc P f ⊆ frontier H) ∧
        {f : ContactDart P | sphereContactArc P f ⊆ frontier (contactFace P x) ∧ sphereContactArc P f ⊆ frontier S}.ncard <
          {f : ContactDart P | sphereContactArc P f ⊆ frontier (contactFace P x) ∧ sphereContactArc P f ⊆ frontier H}.ncard := by
    classical
    obtain ⟨hgap,hclosed,hgapInter,hAG,hAH,hkeep⟩ := arc_gap_closure_properties S (Set.range a)
      (contactFace P x) G H hoS hoG hoH hdis hHS hCH (hA.trans frontier_subset_closure) hinterGH
    have hkeepEdge (f : ContactDart P) (hfC : sphereContactArc P f ⊆ frontier (contactFace P x))
        (hfS : sphereContactArc P f ⊆ frontier S) : sphereContactArc P f ⊆ frontier H :=
      fun z hz => hkeep ⟨hfC hz,hfS hz⟩
    have hstrict : {f : ContactDart P | sphereContactArc P f ⊆ frontier (contactFace P x) ∧ sphereContactArc P f ⊆ frontier S} ⊂
        {f : ContactDart P | sphereContactArc P f ⊆ frontier (contactFace P x) ∧ sphereContactArc P f ⊆ frontier H} := by
      apply Set.ssubset_iff_exists.mpr
      refine ⟨fun f hf => ⟨hf.1,hkeepEdge f hf.1 hf.2⟩,e,⟨heA.trans hA,heA.trans hAH⟩,?_⟩
      exact fun he => heOld he.2
    exact ⟨hgap,hclosed,hgapInter,hkeepEdge,Set.ncard_lt_ncard hstrict⟩
  rcases preconnected_subset_one_arc_component S (Set.range a) (contactFace P x) D₁ D₂
    (isConnected_contactFace P x).isPreconnected ⟨x.val,contactFace_self_mem P x⟩ hCS hCA hcover
    hcomp₁ hcomp₂ with ⟨hC₁,hclC₁⟩ | ⟨hC₂,hclC₂⟩
  · have hrev : closure D₂ ∩ closure D₁ = Set.range a := (Set.inter_comm _ _).trans hinter
    exact Or.inl ⟨hC₁,hclC₁,hside D₂ D₁ ho₂ ho₁ hd.symm hD₁S hC₁ hrev⟩
  · exact Or.inr ⟨hC₂,hclC₂,hside D₁ D₂ ho₁ ho₂ hd hD₂S hC₂ hinter⟩

end LinePackings
