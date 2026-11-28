module

public import LinePackings.Geometry.Contact.ContactExposingForm
public import LinePackings.Geometry.HeightPencilParameters
public import LinePackings.Geometry.Convex.SupportingPencil
public import LinePackings.Geometry.Contact.ContactFacetIntersections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exactly two actual initial facets contain each contact chord

Every normalized support through the endpoints has one real parameter.
The exact feasible interval has two attained endpoints. Its endpoint
sections are full facets, while interior parameters expose only the
original chord and therefore cannot define a facet.
-/

public section

namespace LinePackings

variable {N : ℕ}

private theorem section_mem_facets_of_unit_triple (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (k : Space 3 →L[ℝ] ℝ) (hbound : ∀ x ∈ contactCorePoints P, k x ≤ 1)
    {p q r : Space 3} (hp : p ∈ contactCorePoints P) (hq : q ∈ contactCorePoints P)
    (hr : r ∈ contactCorePoints P) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hkp : k p = 1) (hkq : k q = 1) (hkr : k r = 1) :
    {x ∈ contactCoreHull P | k x = 1} ∈ contactCoreFacets P := by
  have hpF : p ∈ {x ∈ contactCoreHull P | k x = 1} := ⟨subset_convexHull ℝ _ hp,hkp⟩
  have hqF : q ∈ {x ∈ contactCoreHull P | k x = 1} := ⟨subset_convexHull ℝ _ hq,hkq⟩
  have hrF : r ∈ {x ∈ contactCoreHull P | k x = 1} := ⟨subset_convexHull ℝ _ hr,hkr⟩
  have hproper : {x ∈ contactCoreHull P | k x = 1} ≠ contactCoreHull P := by
    intro h
    have hz : (0 : Space 3) ∈ {x ∈ contactCoreHull P | k x = 1} := by
      rw [h]
      exact zero_mem_contactCoreHull P hc
    have heq := hz.2
    simp only [map_zero,zero_ne_one] at heq
  have htriple := span_unit_triple_of_common_height
    (norm_eq_one_of_mem_contactCorePoints P hp) (norm_eq_one_of_mem_contactCorePoints P hq)
    (norm_eq_one_of_mem_contactCorePoints P hr) hpq hpr hqr k hkp hkq hkr
  have hspan : Submodule.span ℝ {x ∈ contactCoreHull P | k x = 1} = ⊤ := by
    apply top_unique
    rw [← htriple]
    apply Submodule.span_mono
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨hpF,hqF,hrF⟩
  exact mem_contactCoreFacets_of_span P hc hstar
    (isExposed_supporting_section k (linear_le_on_convexHull k hbound)) ⟨p,hpF⟩ hproper hspan

theorem exists_two_contactCoreFacets_of_active_pair (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) {p q : Space 3} (hpq : p ≠ q)
    (f : Space 3 →L[ℝ] ℝ) (hbound : ∀ x ∈ contactCorePoints P, f x ≤ 1)
    (hactive : {x ∈ contactCorePoints P | f x = 1} = {p,q}) :
    ∃ F G : Set (Space 3), F ∈ contactCoreFacets P ∧ G ∈ contactCoreFacets P ∧ F ≠ G ∧
      ∀ K ∈ contactCoreFacets P, (segment ℝ p q ⊆ K ↔ K = F ∨ K = G) := by
  have hpA : p ∈ {x ∈ contactCorePoints P | f x = 1} := by rw [hactive]; exact Set.mem_insert p _
  have hqA : q ∈ {x ∈ contactCorePoints P | f x = 1} := by
    rw [hactive]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton q)
  obtain ⟨hp,hfp⟩ := hpA
  obtain ⟨hq,hfq⟩ := hqA
  obtain ⟨g,hg,hgp,hgq,hparam⟩ := exists_unit_height_pencil hpq f hfp hfq
  have hsym : ∀ x ∈ contactCorePoints P, -x ∈ contactCorePoints P := by
    intro x hx
    rw [← contactCorePoints_neg P]
    simpa only [Set.mem_neg,neg_neg] using hx
  have hzero : ∀ x ∈ contactCorePoints P, f x = 1 → g x = 0 := by
    intro x hx hfx
    have hxpair : x ∈ ({p,q} : Set (Space 3)) := by
      rw [← hactive]
      exact ⟨hx,hfx⟩
    rcases hxpair with hx | hx
    · rw [hx]
      exact hgp
    · have hxq : x = q := hx
      rw [hxq]
      exact hgq
  obtain ⟨a,b,ha,hb,hfeasible,⟨xPos,hxPos,hgPos,_,hxPosOne⟩,
      ⟨xNeg,hxNeg,hgNeg,_,hxNegOne⟩,hstrict⟩ :=
    exists_supporting_pencil_interval (contactCorePoints_finite P) hsym
      (span_contactCorePoints P hc hstar) f g hbound hg hzero
  let k : ℝ → Space 3 →L[ℝ] ℝ := fun t => f+t • g
  have hkp (t : ℝ) : k t p = 1 := supporting_pencil_preserves_active f g hzero t hp hfp
  have hkq (t : ℝ) : k t q = 1 := supporting_pencil_preserves_active f g hzero t hq hfq
  have hleft : ∀ x ∈ contactCorePoints P, k (-b) x ≤ 1 :=
    (hfeasible (-b)).mpr ⟨le_rfl,by linarith only [ha,hb]⟩
  have hright : ∀ x ∈ contactCorePoints P, k a x ≤ 1 :=
    (hfeasible a).mpr ⟨by linarith only [ha,hb],le_rfl⟩
  have hpPos : p ≠ xPos := by intro h; rw [← h,hgp] at hgPos; exact lt_irrefl _ hgPos
  have hqPos : q ≠ xPos := by intro h; rw [← h,hgq] at hgPos; exact lt_irrefl _ hgPos
  have hpNeg : p ≠ xNeg := by intro h; rw [← h,hgp] at hgNeg; exact lt_irrefl _ hgNeg
  have hqNeg : q ≠ xNeg := by intro h; rw [← h,hgq] at hgNeg; exact lt_irrefl _ hgNeg
  let F := {x ∈ contactCoreHull P | k (-b) x = 1}
  let G := {x ∈ contactCoreHull P | k a x = 1}
  have hF : F ∈ contactCoreFacets P := section_mem_facets_of_unit_triple P hc hstar (k (-b))
    hleft hp hq hxNeg hpq hpNeg hqNeg (hkp (-b)) (hkq (-b)) hxNegOne
  have hG : G ∈ contactCoreFacets P := section_mem_facets_of_unit_triple P hc hstar (k a)
    hright hp hq hxPos hpq hpPos hqPos (hkp a) (hkq a) hxPosOne
  have hchordF : segment ℝ p q ⊆ F := (contactCoreFacet_convex P hF).segment_subset
    ⟨subset_convexHull ℝ _ hp,hkp (-b)⟩ ⟨subset_convexHull ℝ _ hq,hkq (-b)⟩
  have hchordG : segment ℝ p q ⊆ G := (contactCoreFacet_convex P hG).segment_subset
    ⟨subset_convexHull ℝ _ hp,hkp a⟩ ⟨subset_convexHull ℝ _ hq,hkq a⟩
  have hne : F ≠ G := by
    intro h
    have hxF : xPos ∈ F := by rw [h]; exact ⟨subset_convexHull ℝ _ hxPos,hxPosOne⟩
    have hval := hxF.2
    change f xPos+(-b)*g xPos = 1 at hval
    change f xPos+a*g xPos = 1 at hxPosOne
    have hprod := mul_pos (add_pos ha hb) hgPos
    nlinarith only [hval,hxPosOne,hprod]
  refine ⟨F,G,hF,hG,hne,?_⟩
  intro K hK
  constructor
  · intro hchord
    have hpK : p ∈ K := hchord (left_mem_segment ℝ p q)
    have hqK : q ∈ K := hchord (right_mem_segment ℝ p q)
    obtain ⟨fK,_,hfK,hfaceK⟩ := contactCoreFacet_support P hc hstar hK
    have hfKp : fK p = 1 := by rw [hfaceK] at hpK; exact hpK.2
    have hfKq : fK q = 1 := by rw [hfaceK] at hqK; exact hqK.2
    obtain ⟨t,ht,_⟩ := (hparam fK).mp ⟨hfKp,hfKq⟩
    have htbound : -b ≤ t ∧ t ≤ a := (hfeasible t).mp (by
      intro x hx
      rw [← ht]
      exact hfK x (subset_convexHull ℝ _ hx))
    have hends : t = -b ∨ t = a := by
      by_contra! hnot
      have hlo : -b < t := lt_of_le_of_ne htbound.1 (Ne.symm hnot.1)
      have hhi : t < a := lt_of_le_of_ne htbound.2 hnot.2
      have hactiveK : contactCorePoints P ∩ K = ({p,q} : Set (Space 3)) := by
        ext x
        constructor
        · rintro ⟨hx,hxK⟩
          have hval : (f+t • g) x = 1 := by
            rw [← ht]
            rw [hfaceK] at hxK
            exact hxK.2
          by_cases hfx : f x = 1
          · rw [← hactive]
            exact ⟨hx,hfx⟩
          · exact False.elim ((ne_of_lt (hstrict t hlo hhi x hx
              (lt_of_le_of_ne (hbound x hx) hfx))) hval)
        · intro hx
          rcases hx with hx | hx
          · rw [hx]
            exact ⟨hp,hchord (left_mem_segment ℝ p q)⟩
          · have hxq : x = q := hx
            rw [hxq]
            exact ⟨hq,hchord (right_mem_segment ℝ p q)⟩
      have hspan := span_active_contactCoreFacet P hc hstar hK
      rw [hactiveK] at hspan
      have hdim := congrArg (fun W : Submodule ℝ (Space 3) => Module.finrank ℝ W) hspan
      rw [finrank_span_pair_of_common_height hpq f.toLinearMap hfp hfq,finrank_top] at hdim
      norm_num only [Space,finrank_euclideanSpace,Fintype.card_fin] at hdim
    rcases hends with h | h
    · left
      rw [hfaceK,ht,h]
    · right
      rw [hfaceK,ht,h]
  · rintro (h | h)
    · rw [h]
      exact hchordF
    · rw [h]
      exact hchordG

theorem exists_two_contactCoreFacets (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) (e : ContactDart P) :
    ∃ F G : Set (Space 3), F ∈ contactCoreFacets P ∧ G ∈ contactCoreFacets P ∧ F ≠ G ∧
      ∀ K ∈ contactCoreFacets P,
        (segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) ⊆ K ↔ K = F ∨ K = G) :=
  exists_two_contactCoreFacets_of_active_pair P hc hstar (contact_endpoints_ne P e)
    (contactExposingForm P e)
    (fun _ hx => contactExposingForm_le_on_hull P e (subset_convexHull ℝ _ hx))
    (contactExposingForm_active_set P e)

theorem contactCoreFacet_shared_pair_incidence (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P)
    (hne : F ≠ G) {p q : Space 3} (hp : p ∈ contactCorePoints P) (hq : q ∈ contactCorePoints P)
    (hpq : p ≠ q) (hpF : p ∈ F) (hqF : q ∈ F) (hpG : p ∈ G) (hqG : q ∈ G) :
    ∀ K ∈ contactCoreFacets P, (p ∈ K ∧ q ∈ K) ↔ K = F ∨ K = G := by
  obtain ⟨fF,_,hboundF,hfaceF⟩ := contactCoreFacet_support P hc hstar hF
  obtain ⟨fG,_,hboundG,hfaceG⟩ := contactCoreFacet_support P hc hstar hG
  let f : Space 3 →L[ℝ] ℝ := (1/2:ℝ) • (fF+fG)
  have hbound (x : Space 3) (hx : x ∈ contactCorePoints P) : f x ≤ 1 := by
    have hxH := subset_convexHull ℝ _ hx
    have h1 := hboundF x hxH
    have h2 := hboundG x hxH
    change (1/2:ℝ)*(fF x+fG x) ≤ 1
    linarith only [h1,h2]
  have hactive : {x ∈ contactCorePoints P | f x = 1} = {p,q} := by
    rw [← contactCoreFacet_common_generators_eq_pair P hc hstar hF hG hne hp hq hpq hpF hqF hpG hqG]
    ext x
    constructor
    · rintro ⟨hx,hfx⟩
      have hxH := subset_convexHull ℝ _ hx
      have h1 := hboundF x hxH
      have h2 := hboundG x hxH
      change (1/2:ℝ)*(fF x+fG x) = 1 at hfx
      have hfFx : fF x = 1 := by linarith only [h1,h2,hfx]
      have hfGx : fG x = 1 := by linarith only [h1,h2,hfx]
      refine ⟨hx,?_,?_⟩
      · rw [hfaceF]
        exact ⟨hxH,hfFx⟩
      · rw [hfaceG]
        exact ⟨hxH,hfGx⟩
    · rintro ⟨hx,hxF,hxG⟩
      refine ⟨hx,?_⟩
      rw [hfaceF] at hxF
      rw [hfaceG] at hxG
      change (1/2:ℝ)*(fF x+fG x) = 1
      rw [hxF.2,hxG.2]
      norm_num
  obtain ⟨A,B,hA,hB,_,hclass⟩ := exists_two_contactCoreFacets_of_active_pair P hc hstar hpq f hbound hactive
  have hFclass := (hclass F hF).mp ((contactCoreFacet_convex P hF).segment_subset hpF hqF)
  have hGclass := (hclass G hG).mp ((contactCoreFacet_convex P hG).segment_subset hpG hqG)
  intro K hK
  have hends : (p ∈ K ∧ q ∈ K) ↔ segment ℝ p q ⊆ K :=
    ⟨fun h => (contactCoreFacet_convex P hK).segment_subset h.1 h.2,
      fun h => ⟨h (left_mem_segment ℝ p q),h (right_mem_segment ℝ p q)⟩⟩
  apply hends.trans ((hclass K hK).trans ?_)
  rcases hFclass with hFA | hFB <;> rcases hGclass with hGA | hGB
  · exact False.elim (hne (hFA.trans hGA.symm))
  · rw [hFA,hGB]
  · rw [hFB,hGA]
    exact or_comm
  · exact False.elim (hne (hFB.trans hGB.symm))

end LinePackings
