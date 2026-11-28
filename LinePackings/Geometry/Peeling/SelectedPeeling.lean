module

public import LinePackings.Geometry.BoundedPeelingLeaves
public import LinePackings.Geometry.ContainedStraightCyclicSelection
import LinePackings.Geometry.Contact.ContactGirth

/-! # Competitive nonmembers and the bounded terminal state of their own shortest cut -/

public section

namespace LinePackings

open scoped OnePoint Classical

structure SelectedPeeling (N cap : ℕ) (r : ℝ) (K : Set (Configuration 3 N)) where
  packing : LinePacking 3 N
  competitive : coherence packing.val ≤ r
  not_candidate : packing.val ∉ K
  local_minimum : IsLocalMinOn coherence {Y : Configuration 3 N | ∀ i, ‖Y i‖ = 1} packing.val
  stars : StrictContactStars packing.val
  lifted_connected :
    ((liftedContactGraph packing.val).induce (liftedContactGraph packing.val).support).Connected
  projective_connected :
    ((projectiveContactGraph packing.val).induce (projectiveContactGraph packing.val).support).Connected
  contact_minimal : ∀ Y : Configuration 3 N, (∀ i, ‖Y i‖ = 1) → Y ∉ K →
    coherence Y ≤ coherence packing.val →
      ¬ (contactsAt Y (coherence packing.val) ⊂ contactsAt packing.val (coherence packing.val))
  start : LiftedVertex N
  walk : (liftedContactGraph packing.val).Walk start (liftedAntipode start)
  shortest : ∀ v : LiftedVertex N, ∀ q : (liftedContactGraph packing.val).Walk v (liftedAntipode v),
    walk.length ≤ q.length
  length_ge_four : 4 ≤ walk.length
  length_le_order : walk.length ≤ N
  projected_cycle : (projectedAntipodalWalk packing.property.1 walk).IsCycle
  doubled_cycle : (antipodalDoubleWalk walk).IsCycle
  leaf : BoundedPeelingLeaf packing walk.length cap

theorem exists_selected_peeling {N cap : ℕ} (hN : 7 ≤ N) (hcap : 3 ≤ cap)
    {r : ℝ} (hr : r < 1) (K : Set (Configuration 3 N)) (hcompact : IsCompact K)
    (hopen : IsOpen ((Subtype.val : {X : Configuration 3 N | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ r} →
      Configuration 3 N) ⁻¹' K))
    (limitFaces : ∀ P : LinePacking 3 N, coherence P.val ≤ r → 0 < coherence P.val →
      StrictContactStars P.val → ∀ x : ContactFaceBase P, (contactFaceVertices P x).ncard ≤ cap)
    (hne : ({X : Configuration 3 N | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ r} \ K).Nonempty) :
    Nonempty (SelectedPeeling N cap r K) := by
  obtain ⟨X,hX,hbound,hout,hlocal,hstar,hlift,hproj,hminimal,u,p0,hmin,hlo,hhi,hp,hq,hinj,F,hF,hFmark,hFrange,hFhalf,hFvertex,hFlabels,hselection0⟩ := exists_contained_straight_cyclic_contact_configuration (by omega : 3 < N)
    hr K hcompact hopen hne
  obtain ⟨G,hG,hreal,hGmark,hGrange,hGvertex,hGlabels,F₀,hcapedge,f,v,hf,hfbound,hface,hv,a,ha,hKcore,hanti,haf,hu,hheight,hstrict,M,hselection1⟩ := hselection0
  obtain ⟨hMb,hMa,hMlt,hvformula,hother,φ,r,K,hr,hK,hcard,hnorm,hrange,hgen,himage,J,hJproj,hJfix,Q,hQ,hQmark,hQnorm,cPlane,hcemb,hselection2⟩ := hselection1
  obtain ⟨hcformula,hcmem,hcmark,hcsegments,H,hH,R,hR,hRrange,hRint,hRfix,E,hEB,hED,T,hTinverse,hTpatchInverse,hcurve,hTimage,hnp,d_α,d_hα,d_hgeneric,d_U,hselection3⟩ := hselection2
  obtain ⟨d_V,d_hUform,d_hVform,d_ho,d_he,d_hU,d_hV,d_hd,d_hu,d_hfU,d_hfV,d_hcompact,d_hcompU,d_hcompV,d_hinter,d_hunion,d_hintU,d_hintV,d_hconstant,d_hCU,d_hCV,d_hPU,d_hPV,d_hne,hselection4⟩ := hselection3
  obtain ⟨d_hVunbounded,d_hgerms,d_hcomponentU,d_hcomponentV,d_hcharacterization,d_hcomponentRange,d_B,d_hBopen,d_hBsphere,d_hBclock,d_S₁,d_S₂,d_hS₁def,d_hS₂def,d_hT₁,d_hT₂,d_hfinite,d_hS₁open,d_hS₂open,d_hS₁ne,d_hS₂ne,d_hSdis,d_hScover,d_hfS₁,hselection5⟩ := hselection4
  obtain ⟨d_hfS₂,d_hScompact₁,d_hScompact₂,d_hSinter,d_hSunion,d_hSint₁,d_hSint₂,d_hpoleIn,d_hpoleOut,d_hSC₁,d_hSC₂,d_hSneq,d_hScomponent₁,d_hScomponent₂,d_hScomponentRange,d_hA₁,d_hA₂,d_hAcl₁,d_hAcl₂,d_H₁,d_hH₁value,d_hH₁open,d_hH₁sphere,d_hH₁clock,hselection6⟩ := hselection5
  obtain ⟨d_K,d_hK,d_hKnorm,d_hKopen,d_hKsphere,d_H₂,d_hH₂value,d_hH₂open,d_hH₂sphere,d_hH₂clock,d_hplace,hfaces,hfaceNoAnt,hclU,hUin,hclSCap,hSCap,hcₑ,hsₑ,hboundary,hedges⟩ := hselection6
  have hparent := contact_marked_curve_incidence ⟨X,hX⟩ hnp
    (antipodalCycleDart ⟨X,hX⟩ p0) F hF hFmark
  have hUoff : d_U ⊆ (Set.range cPlane)ᶜ := by
    intro z hz
    exact d_hu ▸ (Or.inl hz : z ∈ d_U ∪ d_V)
  obtain ⟨leaf⟩ := exists_bounded_peeling_leaf_with_supplied_charts ⟨X,hX⟩ hcₑ hsₑ hcap (limitFaces (⟨X,hX⟩ : LinePacking 3 N) hbound hcₑ hsₑ) (by omega : 3 ≤ 2*p0.length)
    (antipodalCycleDart ⟨X,hX⟩ p0) hparent.1 F hFmark cPlane hcemb hcsegments T hcurve
    d_U hUoff (d_hcompact.isBounded.subset subset_closure) d_hcomponentU
    d_S₁ d_hS₁def d_hS₁open d_hSC₁ d_hfS₁
    F₀ (convexHull ℝ K) (hK.isCompact_convexHull ℝ).isClosed φ J f v hv hfbound hJproj hTpatchInverse
    d_B d_hBopen d_hBsphere d_hBclock d_H₁ d_hH₁value d_hH₁open d_hH₁sphere d_hH₁clock d_hpoleOut
    hFhalf hmin
  have hfour : 4 ≤ p0.length :=
    four_le_lifted_antipodal_walk_length_of_seven_le hN hX.1 p0
  exact ⟨⟨⟨X,hX⟩,hbound,hout,hlocal,hstar,hlift,hproj,hminimal,
    u,p0,hmin,hfour,hhi,hp,hq,leaf⟩⟩

end LinePackings
