module

public import LinePackings.Geometry.PositiveFaceDarts
public import LinePackings.Census.CyclicCorners
public import LinePackings.Geometry.Topology.CyclicOrderTools

/-! # Exact corners of the original actual face word

The two neighbors of a word entry are precisely the two actual incident
boundary neighbors. Their unordered pair is a geometric rotation edge.
-/

public section

namespace LinePackings

theorem contactFace_corner_rotation_of_distinct_boundary_darts {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (ρ : Equiv.Perm (ContactDart P))
    (hρ : ∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f))
    (L : ContactDart P → Set (UnitSphere (Space 3)))
    (hL : ∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), L e = C ↔
      C ∈ Set.range (contactFace P) ∧ sphereContactArc P e ⊆ frontier C ∧
      ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val)
    (x : ContactFaceBase P) (u : LiftedVertex N) (hu : u ∈ contactFaceVertices P x)
    (e f : OutgoingContactDart P u) (hef : e ≠ f)
    (he : e.val.snd ∈ contactFaceVertices P x) (hf : f.val.snd ∈ contactFaceVertices P x) :
    ρ e.val = f.val ∨ ρ f.val = e.val := by
  obtain ⟨a,b,_hab,hab,_hlin,_hlo,_hhi,_hArcA,_hArcB,_hLa,_hLb,
    _hpos,_hweak,_hneg,_hweakNeg,hall⟩ := exists_contactFace_rotation_corner P hc hstar ρ hρ L hL x u hu
  rcases (hall e).1.mp he with hea | heb
  · rcases (hall f).1.mp hf with hfa | hfb
    · exact False.elim (hef (hea.trans hfa.symm))
    · exact Or.inl (by rw [hea,hfb]; exact hab)
  · rcases (hall f).1.mp hf with hfa | hfb
    · exact Or.inr (by rw [hfa,heb]; exact hab)
    · exact False.elim (hef (heb.trans hfb.symm))

theorem exists_contactFace_at_rotation_corner {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (ρ : Equiv.Perm (ContactDart P))
    (hρ : ∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f))
    (L : ContactDart P → Set (UnitSphere (Space 3)))
    (hL : ∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), L e = C ↔
      C ∈ Set.range (contactFace P) ∧ sphereContactArc P e ⊆ frontier C ∧
      ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val)
    (e : ContactDart P) :
    ∃ x : ContactFaceBase P, e.fst ∈ contactFaceVertices P x ∧
      e.snd ∈ contactFaceVertices P x ∧ (ρ e).snd ∈ contactFaceVertices P x ∧ ρ e ≠ e := by
  obtain ⟨x,hx⟩ := ((hL e (L e)).mp rfl).1
  have heL : L e = contactFace P x := hx.symm
  have hArc := ((hL e _).mp heL).2.1
  have hu : e.fst ∈ contactFaceVertices P x := hArc (fst_mem_sphereContactArc P e)
  obtain ⟨a,b,hab,hstep,_hlin,_hlo,_hhi,_hArcA,hArcB,hLa,_hLb,
    _hpos,_hweak,_hneg,_hweakNeg,_hall⟩ := exists_contactFace_rotation_corner P hc hstar ρ hρ L hL x e.fst hu
  obtain ⟨g,_hg,hunique⟩ := existsUnique_positive_face_dart_at_vertex P hc hstar L hL x e.fst hu
  have hae : a.val = e := (hunique a.val ⟨a.property,hLa⟩).trans (hunique e ⟨rfl,heL⟩).symm
  have hb : ρ e = b.val := (congrArg ρ hae.symm).trans hstep
  refine ⟨x,hu,hArc (snd_mem_sphereContactArc P e),?_,?_⟩
  · rw [hb]
    exact hArcB (snd_mem_sphereContactArc P b.val)
  · intro heq
    exact hab (Subtype.ext (hae.trans (heq.symm.trans hb)))

theorem contactFace_word_corner_iff {N n : ℕ} (P : LinePacking 3 N)
    (x : ContactFaceBase P) (hn : 3 ≤ n) (v : Fin n → LiftedVertex N)
    (hinj : Function.Injective v) (hrange : Set.range v = contactFaceVertices P x)
    (hstep : ∀ i, (liftedContactGraph P.val).Adj (v i) (v (finRotate n i)))
    (hlookup : ∀ a ∈ contactFaceVertices P x, ∀ b ∈ contactFaceVertices P x,
      (liftedContactGraph P.val).Adj a b ↔ ∃ i,
        (v i = a ∧ v (finRotate n i) = b) ∨ (v i = b ∧ v (finRotate n i) = a))
    (u a b : LiftedVertex N) :
    ((u,a,b) ∈ Census.cyclicCorners (List.ofFn v) ∨
      (u,b,a) ∈ Census.cyclicCorners (List.ofFn v)) ↔
      u ∈ contactFaceVertices P x ∧ a ∈ contactFaceVertices P x ∧ b ∈ contactFaceVertices P x ∧
        (liftedContactGraph P.val).Adj u a ∧ (liftedContactGraph P.val).Adj u b ∧ a ≠ b := by
  have hmem (i : Fin n) : v i ∈ contactFaceVertices P x := hrange ▸ Set.mem_range_self i
  have hprev (i : Fin n) : (liftedContactGraph P.val).Adj (v i) (v ((finRotate n).symm i)) := by
    have h := hstep ((finRotate n).symm i)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hne (i : Fin n) : v ((finRotate n).symm i) ≠ v (finRotate n i) := by
    intro h
    have hindex := congrArg (finRotate n) (hinj h)
    rw [Equiv.apply_symm_apply] at hindex
    exact finRotate_twice_ne_self_of_three_le hn i hindex.symm
  have hclass (i : Fin n) (a : LiftedVertex N) (ha : a ∈ contactFaceVertices P x)
      (hadj : (liftedContactGraph P.val).Adj (v i) a) :
      a = v ((finRotate n).symm i) ∨ a = v (finRotate n i) := by
    obtain ⟨j,hj⟩ := (hlookup (v i) (hmem i) a ha).mp hadj
    rcases hj with ⟨hji,hja⟩ | ⟨hja,hji⟩
    · rw [hinj hji] at hja
      exact Or.inr hja.symm
    · have hj := congrArg (finRotate n).symm (hinj hji)
      rw [Equiv.symm_apply_apply] at hj
      exact Or.inl (hja.symm.trans (congrArg v hj))
  constructor
  · rintro (h | h)
    · obtain ⟨i,rfl,rfl,rfl⟩ := (Census.mem_cyclicCorners_ofFn v u a b).mp h
      exact ⟨hmem i,hmem _,hmem _,hprev i,hstep i,hne i⟩
    · obtain ⟨i,rfl,rfl,rfl⟩ := (Census.mem_cyclicCorners_ofFn v u b a).mp h
      exact ⟨hmem i,hmem _,hmem _,hstep i,hprev i,(hne i).symm⟩
  · rintro ⟨hu,ha,hb,hua,hub,hab⟩
    obtain ⟨i,rfl⟩ := (show u ∈ Set.range v from hrange.symm ▸ hu)
    rcases hclass i a ha hua with hpa | hna
    · rcases hclass i b hb hub with hpb | hnb
      · exact False.elim (hab (hpa.trans hpb.symm))
      · exact Or.inl ((Census.mem_cyclicCorners_ofFn v _ _ _).mpr ⟨i,rfl,hpa.symm,hnb.symm⟩)
    · rcases hclass i b hb hub with hpb | hnb
      · exact Or.inr ((Census.mem_cyclicCorners_ofFn v _ _ _).mpr ⟨i,rfl,hpb.symm,hna.symm⟩)
      · exact False.elim (hab (hna.trans hnb.symm))

end LinePackings
