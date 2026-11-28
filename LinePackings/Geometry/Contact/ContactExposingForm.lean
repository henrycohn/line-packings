module

public import LinePackings.Geometry.Contact.ContactCoreFacets
public import LinePackings.Geometry.Contact.ContactExposedEdges
public import LinePackings.Geometry.UnitHeightIndependence
import Mathlib.Tactic.Linarith

/-! # The complete height-one support of an actual contact chord -/

@[expose] public section

namespace LinePackings

variable {N : ℕ}

theorem one_add_coherence_pos (P : LinePacking 3 N) : 0 < 1+coherence P.val := by
  linarith only [coherence_nonneg P.val]

noncomputable def contactExposingForm (P : LinePacking 3 N) (e : ContactDart P) : Space 3 →L[ℝ] ℝ :=
  (1+coherence P.val)⁻¹ • innerSL ℝ (contactEdgeNormal P e)

theorem contactExposingForm_apply (P : LinePacking 3 N) (e : ContactDart P) (x : Space 3) :
    contactExposingForm P e x = (1+coherence P.val)⁻¹*inner ℝ (contactEdgeNormal P e) x := rfl

theorem contactExposingForm_fst (P : LinePacking 3 N) (e : ContactDart P) :
    contactExposingForm P e (liftedPoint P.val e.fst) = 1 := by
  rw [contactExposingForm_apply,inner_contactEdgeNormal_fst,
    inv_mul_cancel₀ (ne_of_gt (one_add_coherence_pos P))]

theorem contactExposingForm_snd (P : LinePacking 3 N) (e : ContactDart P) :
    contactExposingForm P e (liftedPoint P.val e.snd) = 1 := by
  rw [contactExposingForm_apply,inner_contactEdgeNormal_snd,
    inv_mul_cancel₀ (ne_of_gt (one_add_coherence_pos P))]

theorem contactExposingForm_le_on_hull (P : LinePacking 3 N) (e : ContactDart P)
    {x : Space 3} (hx : x ∈ contactCoreHull P) : contactExposingForm P e x ≤ 1 := by
  rw [contactExposingForm_apply]
  calc
    (1+coherence P.val)⁻¹*inner ℝ (contactEdgeNormal P e) x ≤
        (1+coherence P.val)⁻¹*(1+coherence P.val) :=
      mul_le_mul_of_nonneg_left (inner_contactEdgeNormal_le_on_coreHull P e hx)
        (inv_pos.mpr (one_add_coherence_pos P)).le
    _ = 1 := inv_mul_cancel₀ (ne_of_gt (one_add_coherence_pos P))

theorem contactExposingForm_lt_at_other_vertex (P : LinePacking 3 N) (e : ContactDart P)
    (u : LiftedVertex N) (hfst : u ≠ e.fst) (hsnd : u ≠ e.snd) :
    contactExposingForm P e (liftedPoint P.val u) < 1 := by
  rw [contactExposingForm_apply]
  calc
    (1+coherence P.val)⁻¹*inner ℝ (contactEdgeNormal P e) (liftedPoint P.val u) <
        (1+coherence P.val)⁻¹*(1+coherence P.val) :=
      mul_lt_mul_of_pos_left (inner_contactEdgeNormal_lt P e u hfst hsnd)
        (inv_pos.mpr (one_add_coherence_pos P))
    _ = 1 := inv_mul_cancel₀ (ne_of_gt (one_add_coherence_pos P))

theorem contactExposingForm_active_set (P : LinePacking 3 N) (e : ContactDart P) :
    {x ∈ contactCorePoints P | contactExposingForm P e x = 1} =
      {liftedPoint P.val e.fst,liftedPoint P.val e.snd} := by
  ext x
  constructor
  · rintro ⟨⟨u,_,rfl⟩,hu⟩
    by_cases hf : u = e.fst
    · exact Or.inl (congrArg (liftedPoint P.val) hf)
    by_cases hs : u = e.snd
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (congrArg (liftedPoint P.val) hs))
    exact False.elim ((ne_of_lt (contactExposingForm_lt_at_other_vertex P e u hf hs)) hu)
  · intro hx
    rcases hx with rfl | rfl
    · exact ⟨contactDart_fst_mem_core P e,contactExposingForm_fst P e⟩
    · exact ⟨contactDart_snd_mem_core P e,contactExposingForm_snd P e⟩

theorem contactExposingForm_section (P : LinePacking 3 N) (e : ContactDart P) :
    {x ∈ contactCoreHull P | contactExposingForm P e x = 1} =
      segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) := by
  rw [contactCoreHull,supporting_section_eq_convexHull (contactExposingForm P e)
    (fun x hx => contactExposingForm_le_on_hull P e (subset_convexHull ℝ _ hx)),
    contactExposingForm_active_set,convexHull_pair]

theorem contact_endpoints_ne (P : LinePacking 3 N) (e : ContactDart P) :
    liftedPoint P.val e.fst ≠ liftedPoint P.val e.snd :=
  fun h => e.adj.1 (liftedPoint_injective P.property h)

theorem contact_endpoint_span_finrank (P : LinePacking 3 N) (e : ContactDart P) :
    Module.finrank ℝ (Submodule.span ℝ
      ({liftedPoint P.val e.fst,liftedPoint P.val e.snd} : Set (Space 3))) = 2 :=
  finrank_span_pair_of_common_height (contact_endpoints_ne P e) (contactExposingForm P e).toLinearMap
    (contactExposingForm_fst P e) (contactExposingForm_snd P e)

theorem mem_contactCoreFacets_of_span (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) {F : Set (Space 3)}
    (hF : IsExposed ℝ (contactCoreHull P) F) (hne : F.Nonempty) (hproper : F ≠ contactCoreHull P)
    (hspan : Submodule.span ℝ F = ⊤) : F ∈ contactCoreFacets P := by
  have hzero := zero_mem_interior_contactCoreHull P hc hstar
  obtain ⟨f,_,_,hfaceF⟩ := exists_unit_height_exposer hzero hF hne hproper
  refine ⟨hF,hne,hproper,?_⟩
  intro G hG hGproper hFG
  obtain ⟨g,_,_,hfaceG⟩ := exists_unit_height_exposer hzero hG (hne.mono hFG) hGproper
  have hker : Submodule.span ℝ F ≤ LinearMap.ker (f-g).toLinearMap := by
    apply Submodule.span_le.mpr
    intro x hx
    have hxG := hFG hx
    rw [hfaceF] at hx
    rw [hfaceG] at hxG
    change f x-g x = 0
    rw [hx.2,hxG.2,sub_self]
  rw [hspan] at hker
  have heq : f = g := by
    ext x
    have h := hker (show x ∈ (⊤ : Submodule ℝ (Space 3)) from trivial)
    change f x-g x = 0 at h
    exact sub_eq_zero.mp h
  rw [hfaceF,hfaceG,heq]

end LinePackings
