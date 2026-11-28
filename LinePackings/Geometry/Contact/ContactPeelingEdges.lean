module

public import LinePackings.Geometry.Contact.ContactBoundaryTrace
public import LinePackings.Geometry.Contact.ContactFaceBoundaryArcs
public import LinePackings.Geometry.Contact.ContactEdgeLabels
public import LinePackings.Geometry.Spherical.AntipodalBoundaryLabels
import Mathlib.Tactic.NormNum

/-! # Old edges and projective edge aliases in the actual cut disk

An exposed edge in a waiting closure is a literal current boundary edge.
Opposite lifted edges can both lie in the original closed cut only on its
original boundary. The canonical names are injective on every packing
point in that closed cut, including any unused isolated labels.
-/

public section

namespace LinePackings

theorem exposed_contactArc_waiting_boundary_iff {N m : ℕ} (P : LinePacking 3 N)
    (hm : 0 < m)
    (S : Set (UnitSphere (Space 3))) (hoS : IsOpen S)
    (g : Fin m → ContactDart P) (Ψ : AddCircle (m : ℝ) → UnitSphere (Space 3))
    (hgmark : ∀ i t, Ψ (cyclicIntervalPoint i t) = contactArcParam P (g i) t)
    (D : Set (UnitSphere (Space 3))) (hoD : IsOpen D) (hDsub : D ⊆ S)
    (hfD : frontier D = Set.range Ψ)
    (processed : List (ContactFaceBase P))
    (hSeparate : ∀ x ∈ processed, Disjoint (contactFace P x) D)
    (e : ContactDart P)
    (hOld : sphereContactArc P e ⊆ frontier S ∨
      ∃ x ∈ processed, sphereContactArc P e ⊆ frontier (contactFace P x)) :
    sphereContactArc P e ⊆ closure D ↔ ∃ j, e = g j ∨ e = (g j).symm := by
  constructor
  · intro hcl
    have hFront : sphereContactArc P e ⊆ frontier D := by
      intro z hz
      refine ⟨hcl hz,?_⟩
      intro hzInt
      have hzD : z ∈ D := interior_subset hzInt
      rcases hOld with hInitial | ⟨x,hx,hFace⟩
      · have hzFront : z ∈ frontier S := hInitial hz
        exact hzFront.2 (hoS.interior_eq.symm ▸ hDsub hzD)
      · exact Set.disjoint_left.mp ((hSeparate x hx).closure_left hoD)
          (frontier_subset_closure (hFace hz)) hzD
    exact (sphereContactArc_subset_marked_curve_iff P hm g Ψ hgmark e).mp (hfD ▸ hFront)
  · intro hBoundary
    have hRange := (sphereContactArc_subset_marked_curve_iff P hm g Ψ hgmark e).mpr hBoundary
    exact (hfD.symm ▸ hRange).trans frontier_subset_closure

theorem antipodal_contactArcs_in_closure_subset_frontier {N : ℕ} (P : LinePacking 3 N)
    (S : Set (UnitSphere (Space 3))) (hAnti : unitSphereAntipode '' S = (closure S)ᶜ)
    (e : ContactDart P) (he : sphereContactArc P e ⊆ closure S)
    (hOpposite : sphereContactArc P (contactDartAntipode P e) ⊆ closure S) :
    sphereContactArc P e ⊆ frontier S := by
  intro z hz
  refine ⟨he hz,?_⟩
  intro hzInt
  have hOutside : unitSphereAntipode z ∈ (closure S)ᶜ :=
    hAnti ▸ Set.mem_image_of_mem unitSphereAntipode (interior_subset hzInt)
  have hOppositePoint : unitSphereAntipode z ∈ sphereContactArc P (contactDartAntipode P e) :=
    antipode_image_sphereContactArc P e ▸ Set.mem_image_of_mem unitSphereAntipode hz
  exact hOutside (hOpposite hOppositePoint)

theorem projective_contactEdge_alias_in_closed_cut {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val)
    (S : Set (UnitSphere (Space 3))) (hAnti : unitSphereAntipode '' S = (closure S)ᶜ)
    (e f : ContactDart P) (he : sphereContactArc P e ⊆ closure S)
    (hf : sphereContactArc P f ⊆ closure S)
    (hpair : (e.fst.1 = f.fst.1 ∧ e.snd.1 = f.snd.1) ∨
      (e.fst.1 = f.snd.1 ∧ e.snd.1 = f.fst.1)) :
    (f = e ∨ f = e.symm) ∨
      (sphereContactArc P e ⊆ frontier S ∧ sphereContactArc P f ⊆ frontier S) := by
  rcases contactDart_eq_or_symm_or_antipode_of_projective_pair P hc e f hpair with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · subst f
    refine Or.inr ⟨antipodal_contactArcs_in_closure_subset_frontier P S hAnti e he hf,?_⟩
    apply antipodal_contactArcs_in_closure_subset_frontier P S hAnti _ hf
    simpa only [contactDartAntipode_involutive P e] using he
  · subst f
    have hOpposite : sphereContactArc P (contactDartAntipode P e) ⊆ closure S := by
      simpa only [sphereContactArc_symm] using hf
    have hOppositeFront := antipodal_contactArcs_in_closure_subset_frontier P S hAnti
      (contactDartAntipode P e) hOpposite
      (by simpa only [contactDartAntipode_involutive P e] using he)
    exact Or.inr ⟨antipodal_contactArcs_in_closure_subset_frontier P S hAnti e he hOpposite,
      by simpa only [sphereContactArc_symm] using hOppositeFront⟩

theorem name_injective_on_closed_cut {N n cycle : ℕ} (P : LinePacking 3 N) (hn : 0 < n)
    (d : Fin n → ContactDart P) (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (S : Set (UnitSphere (Space 3))) (hfS : frontier S = Set.range Φ)
    (hAnti : unitSphereAntipode '' S = (closure S)ᶜ)
    (ν : Equiv.Perm (Fin N)) (name : LiftedVertex N → ℕ)
    (hQuotient : ∀ v, Census.quotient cycle (name v) = (ν v.1).val)
    (hBoundary : ∀ j, name (d j).fst = j.val) :
    Set.InjOn name {v | liftedSpherePoint P v ∈ closure S} := by
  intro u hu v hv hName
  have hIndex : (ν u.1).val = (ν v.1).val :=
    (hQuotient u).symm.trans ((congrArg (Census.quotient cycle) hName).trans (hQuotient v))
  have hLabel : u.1 = v.1 := ν.injective (Fin.ext hIndex)
  by_cases huS : liftedSpherePoint P u ∈ S
  · exact interior_projective_lift_unique P S hAnti u v huS hv hLabel
  by_cases hvS : liftedSpherePoint P v ∈ S
  · exact (interior_projective_lift_unique P S hAnti v u hvS hu hLabel.symm).symm
  have huFront : liftedSpherePoint P u ∈ frontier S :=
    ⟨hu,fun h => huS (interior_subset h)⟩
  have hvFront : liftedSpherePoint P v ∈ frontier S :=
    ⟨hv,fun h => hvS (interior_subset h)⟩
  obtain ⟨i,hi⟩ := (liftedSpherePoint_mem_marked_curve_iff P hn d hhead Φ hmark u).mp (hfS ▸ huFront)
  obtain ⟨j,hj⟩ := (liftedSpherePoint_mem_marked_curve_iff P hn d hhead Φ hmark v).mp (hfS ▸ hvFront)
  have hValues : i.val = j.val := (hBoundary i).symm.trans
    ((congrArg name hi).trans (hName.trans ((congrArg name hj).symm.trans (hBoundary j))))
  have hij : i = j := Fin.ext hValues
  exact hi.symm.trans ((congrArg (fun a => (d a).fst) hij).trans hj)

theorem boundary_contactArc_exposed {N n : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (hn : 0 < n)
    (d : Fin n → ContactDart P) (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (S : Set (UnitSphere (Space 3))) (hfS : frontier S = Set.range Φ)
    (D : Set (UnitSphere (Space 3))) (processed : List (ContactFaceBase P))
    (hFront : frontier D ⊆ frontier S ∪ ⋃ x ∈ processed, frontier (contactFace P x))
    (e : ContactDart P) (hArc : sphereContactArc P e ⊆ frontier D) :
    sphereContactArc P e ⊆ Set.range Φ ∨
      ∃ x ∈ processed, sphereContactArc P e ⊆ frontier (contactFace P x) := by
  let t : unitInterval := ⟨1/2,by norm_num⟩
  have ht0 : t ≠ 0 := by
    intro h
    have hval := congrArg Subtype.val h
    norm_num [t] at hval
  have ht1 : t ≠ 1 := by
    intro h
    have hval := congrArg Subtype.val h
    norm_num [t] at hval
  have hNotVertex (u : LiftedVertex N) : (contactArcParam P e t).val ≠ liftedPoint P.val u := by
    intro h
    have hEq : contactArcParam P e t = liftedSpherePoint P u := Subtype.ext h
    rcases (contactArcParam_eq_liftedSpherePoint_iff P e t u).mp hEq with ⟨h0,_⟩ | ⟨h1,_⟩
    · exact ht0 h0
    · exact ht1 h1
  rcases hFront (hArc (contactArcParam_mem P e t)) with hOriginal | hProcessed
  · have hPoint : contactArcParam P e t ∈ Set.range Φ := hfS ▸ hOriginal
    exact Or.inl ((sphereContactArc_subset_marked_curve_iff P hn d Φ hmark e).mpr
      ((contactArcParam_mem_marked_curve_iff P hn d Φ hmark e t ht0 ht1).mp hPoint))
  · obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hProcessed
    obtain ⟨hx,hPoint⟩ := Set.mem_iUnion.mp hx
    exact Or.inr ⟨x,hx,sphereContactArc_subset_frontier_of_nonendpoint_mem_closure
      P hc hstar x e (contactArcParam_mem P e t) (hNotVertex e.fst) (hNotVertex e.snd)
      (frontier_subset_closure hPoint)⟩

end LinePackings
