module

public import LinePackings.Geometry.Contact.ContactFaceWordCorners
public import LinePackings.Geometry.Contact.ContactFaceBoundaryAntipode
public import Mathlib.Data.List.Forall2

/-! # Complete face words recover every geometric neighbor link

Processed representatives cover all antipodal face pairs. Their literal
corners, together with antipodal corners, give exactly the unordered edges
of each actual outgoing rotation cycle.
-/

public section

namespace LinePackings

private theorem exists_relation_of_mem_left {α β : Type*} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) (x : α) (hx : x ∈ xs) :
    ∃ y ∈ ys, R x y := by
  induction h with
  | nil => exact False.elim (List.not_mem_nil hx)
  | @cons a b xs ys hab _h ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b,List.mem_cons_self ..,hab⟩
    · obtain ⟨y,hy,hxy⟩ := ih hx
      exact ⟨y,List.mem_cons_of_mem _ hy,hxy⟩

private theorem exists_relation_of_mem_right {α β : Type*} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) (y : β) (hy : y ∈ ys) :
    ∃ x ∈ xs, R x y := by
  induction h with
  | nil => exact False.elim (List.not_mem_nil hy)
  | @cons a b xs ys hab _h ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a,List.mem_cons_self ..,hab⟩
    · obtain ⟨x,hx,hxy⟩ := ih hy
      exact ⟨x,List.mem_cons_of_mem _ hx,hxy⟩

theorem cyclicCorners_flatMap_iff_face_incidence {N : ℕ} (P : LinePacking 3 N)
    (words : List (List (LiftedVertex N))) (faces : List (ContactFaceBase P))
    (hMatch : List.Forall₂ (fun word x => ∀ u a b : LiftedVertex N,
      ((u,a,b) ∈ Census.cyclicCorners word ∨ (u,b,a) ∈ Census.cyclicCorners word) ↔
        u ∈ contactFaceVertices P x ∧ a ∈ contactFaceVertices P x ∧ b ∈ contactFaceVertices P x ∧
          (liftedContactGraph P.val).Adj u a ∧ (liftedContactGraph P.val).Adj u b ∧ a ≠ b) words faces)
    (u a b : LiftedVertex N) :
    ((u,a,b) ∈ words.flatMap Census.cyclicCorners ∨ (u,b,a) ∈ words.flatMap Census.cyclicCorners) ↔
      ∃ x ∈ faces, u ∈ contactFaceVertices P x ∧ a ∈ contactFaceVertices P x ∧
        b ∈ contactFaceVertices P x ∧ (liftedContactGraph P.val).Adj u a ∧
          (liftedContactGraph P.val).Adj u b ∧ a ≠ b := by
  constructor
  · rintro (h | h)
    · obtain ⟨word,hw,hCorner⟩ := List.mem_flatMap.mp h
      obtain ⟨x,hx,hR⟩ := exists_relation_of_mem_left hMatch word hw
      exact ⟨x,hx,(hR u a b).mp (Or.inl hCorner)⟩
    · obtain ⟨word,hw,hCorner⟩ := List.mem_flatMap.mp h
      obtain ⟨x,hx,hR⟩ := exists_relation_of_mem_left hMatch word hw
      exact ⟨x,hx,(hR u a b).mp (Or.inr hCorner)⟩
  · rintro ⟨x,hx,hInc⟩
    obtain ⟨word,hw,hR⟩ := exists_relation_of_mem_right hMatch x hx
    rcases (hR u a b).mpr hInc with h | h
    · exact Or.inl (List.mem_flatMap.mpr ⟨word,hw,h⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨word,hw,h⟩)

theorem contact_rotation_antipode_pair_iff {N : ℕ} (P : LinePacking 3 N)
    (ρ : Equiv.Perm (ContactDart P))
    (hAnti : ∀ e, contactDartAntipode P (ρ e) = ρ.symm (contactDartAntipode P e))
    (e f : ContactDart P) :
    ρ (contactDartAntipode P e) = contactDartAntipode P f ↔ ρ f = e := by
  constructor
  · intro h
    have h' := hAnti f
    rw [← h,Equiv.symm_apply_apply] at h'
    exact (contactDartAntipode_involutive P).injective h'
  · intro h
    have h' := congrArg ρ (hAnti f)
    rw [Equiv.apply_symm_apply,h] at h'
    exact h'

theorem terminal_cyclicCorners_iff_rotation {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (ρ : Equiv.Perm (ContactDart P))
    (hρ : ∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f))
    (hAnti : ∀ e, contactDartAntipode P (ρ e) = ρ.symm (contactDartAntipode P e))
    (L : ContactDart P → Set (UnitSphere (Space 3)))
    (hL : ∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), L e = C ↔
      C ∈ Set.range (contactFace P) ∧ sphereContactArc P e ⊆ frontier C ∧
      ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val)
    (words : List (List (LiftedVertex N))) (faces : List (ContactFaceBase P))
    (hMatch : List.Forall₂ (fun word x => ∀ u a b : LiftedVertex N,
      ((u,a,b) ∈ Census.cyclicCorners word ∨ (u,b,a) ∈ Census.cyclicCorners word) ↔
        u ∈ contactFaceVertices P x ∧ a ∈ contactFaceVertices P x ∧ b ∈ contactFaceVertices P x ∧
          (liftedContactGraph P.val).Adj u a ∧ (liftedContactGraph P.val).Adj u b ∧ a ≠ b) words faces)
    (hPairs : ∀ x : ContactFaceBase P, ∃ y ∈ faces, contactFace P y = contactFace P x ∨
      contactFace P y = contactFace P (contactFaceBaseAntipode P x))
    (u : LiftedVertex N) (e f : OutgoingContactDart P u) :
    (ρ e.val = f.val ∨ ρ f.val = e.val) ↔
      (((u,e.val.snd,f.val.snd) ∈ words.flatMap Census.cyclicCorners ∨
        (u,f.val.snd,e.val.snd) ∈ words.flatMap Census.cyclicCorners) ∨
       ((liftedAntipode u,liftedAntipode e.val.snd,liftedAntipode f.val.snd) ∈ words.flatMap Census.cyclicCorners ∨
        (liftedAntipode u,liftedAntipode f.val.snd,liftedAntipode e.val.snd) ∈ words.flatMap Census.cyclicCorners)) := by
  let C (u a b : LiftedVertex N) : Prop :=
    (((u,a,b) ∈ words.flatMap Census.cyclicCorners ∨ (u,b,a) ∈ words.flatMap Census.cyclicCorners) ∨
     ((liftedAntipode u,liftedAntipode a,liftedAntipode b) ∈ words.flatMap Census.cyclicCorners ∨
      (liftedAntipode u,liftedAntipode b,liftedAntipode a) ∈ words.flatMap Census.cyclicCorners))
  have hCorners := cyclicCorners_flatMap_iff_face_incidence P words faces hMatch
  have hOne (g h : OutgoingContactDart P u) (hRel : ρ g.val = h.val) : C u g.val.snd h.val.snd := by
    obtain ⟨x,hU,hG,hH,hFix⟩ := exists_contactFace_at_rotation_corner P hc hstar ρ hρ L hL g.val
    have hu : u ∈ contactFaceVertices P x := g.property ▸ hU
    have hh : h.val.snd ∈ contactFaceVertices P x := (congrArg (fun d : ContactDart P => d.snd) hRel) ▸ hH
    have hne : g.val.snd ≠ h.val.snd := by
      intro heq
      have hEq : g.val = h.val := SimpleGraph.Dart.ext _ _ (Prod.ext (g.property.trans h.property.symm) heq)
      exact hFix (hRel.trans hEq.symm)
    have hAdjG : (liftedContactGraph P.val).Adj u g.val.snd := by simpa only [g.property] using g.val.adj
    have hAdjH : (liftedContactGraph P.val).Adj u h.val.snd := by simpa only [h.property] using h.val.adj
    obtain ⟨y,hy,hPair⟩ := hPairs x
    rcases hPair with hEq | hEq
    · have hVerts : contactFaceVertices P y = contactFaceVertices P x := by
        unfold contactFaceVertices
        rw [hEq]
      exact Or.inl ((hCorners u g.val.snd h.val.snd).mpr
        ⟨y,hy,hVerts.symm ▸ hu,hVerts.symm ▸ hG,hVerts.symm ▸ hh,hAdjG,hAdjH,hne⟩)
    · have hVerts : contactFaceVertices P y = contactFaceVertices P (contactFaceBaseAntipode P x) := by
        unfold contactFaceVertices
        rw [hEq]
      have hAntiMem (v : LiftedVertex N) (hv : v ∈ contactFaceVertices P x) :
          liftedAntipode v ∈ contactFaceVertices P y :=
        hVerts.symm ▸ (liftedAntipode_mem_contactFaceVertices_iff P x v).mpr hv
      exact Or.inr ((hCorners _ _ _).mpr ⟨y,hy,hAntiMem _ hu,hAntiMem _ hG,hAntiMem _ hh,
        (liftedContactGraph_antipodal_iff P.val _ _).mpr hAdjG,
        (liftedContactGraph_antipodal_iff P.val _ _).mpr hAdjH,
        fun h => hne (liftedAntipode_involutive.injective h)⟩)
  have hAt (u : LiftedVertex N) (e f : OutgoingContactDart P u)
      (hInc : ∃ x ∈ faces, u ∈ contactFaceVertices P x ∧ e.val.snd ∈ contactFaceVertices P x ∧
        f.val.snd ∈ contactFaceVertices P x ∧ (liftedContactGraph P.val).Adj u e.val.snd ∧
          (liftedContactGraph P.val).Adj u f.val.snd ∧ e.val.snd ≠ f.val.snd) :
      ρ e.val = f.val ∨ ρ f.val = e.val := by
    obtain ⟨x,_hx,hu,he,hf,_hAdjE,_hAdjF,hne⟩ := hInc
    have hef : e ≠ f := fun h => hne (congrArg (fun g : OutgoingContactDart P u => g.val.snd) h)
    exact contactFace_corner_rotation_of_distinct_boundary_darts P hc hstar ρ hρ L hL x u hu e f hef he hf
  constructor
  · rintro (h | h)
    · exact hOne e f h
    · exact (hOne f e h).imp (fun h => h.elim Or.inr Or.inl) (fun h => h.elim Or.inr Or.inl)
  · rintro (h | h)
    · exact hAt u e f ((hCorners _ _ _).mp h)
    · let ae : OutgoingContactDart P (liftedAntipode u) :=
        ⟨contactDartAntipode P e.val,congrArg liftedAntipode e.property⟩
      let af : OutgoingContactDart P (liftedAntipode u) :=
        ⟨contactDartAntipode P f.val,congrArg liftedAntipode f.property⟩
      rcases hAt _ ae af ((hCorners _ _ _).mp h) with h | h
      · exact Or.inr ((contact_rotation_antipode_pair_iff P ρ hAnti e.val f.val).mp h)
      · exact Or.inl ((contact_rotation_antipode_pair_iff P ρ hAnti f.val e.val).mp h)

end LinePackings
