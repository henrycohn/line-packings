module

public import LinePackings.Geometry.Contact.ContactFaceWordCorners
import LinePackings.Geometry.Contact.ContactFaceSideUniqueness
import Mathlib.Data.Set.Finite.Basic

/-! # Each original actual face word has one geometric direction

The first actual dart determines the direction of the entire original
word. No replacement cycle or new ordering is chosen.
-/

public section

namespace LinePackings

private theorem perm_invariant_of_forward {α : Type*} [Finite α] (σ : Equiv.Perm α)
    (Q : α → Prop) (hStep : ∀ i, Q i → Q (σ i)) (i : α) : Q i ↔ Q (σ i) := by
  let S : Set α := {j | Q j}
  have hMaps : Set.MapsTo σ S S := fun j hj => hStep j hj
  have hBij : Set.BijOn σ S S :=
    ((Set.toFinite S).injOn_iff_bijOn_of_mapsTo hMaps).mp σ.injective.injOn
  refine ⟨hStep i,?_⟩
  intro hi
  obtain ⟨j,hj,hji⟩ := hBij.surjOn hi
  exact σ.injective hji ▸ hj

theorem contactFace_word_positive_step {N n : ℕ} (P : LinePacking 3 N)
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
    (x : ContactFaceBase P) (hn : 3 ≤ n) (d : Fin n → ContactDart P)
    (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (hinj : Function.Injective (fun i => (d i).fst))
    (hArc : ∀ i, sphereContactArc P (d i) ⊆ frontier (contactFace P x))
    (i : Fin n) (hPositive : L (d i) = contactFace P x) :
    ρ.symm (d i).symm = d (finRotate n i) ∧ L (d (finRotate n i)) = contactFace P x := by
  have h := contact_face_successor_properties P hc hstar ρ hρ L hL (d i)
  have hNextArc : sphereContactArc P (d (finRotate n i)) ⊆ frontier (L (d i)) :=
    hPositive.symm ▸ hArc (finRotate n i)
  rcases (h.2.2.2.2 _ (hhead i).symm).mp hNextArc with hBack | hNext
  · have hTwice : (d (finRotate n (finRotate n i))).fst = (d i).fst :=
      (hhead (finRotate n i)).symm.trans (congrArg (fun e : ContactDart P => e.snd) hBack)
    exact False.elim (finRotate_twice_ne_self_of_three_le hn i (hinj hTwice))
  · exact ⟨hNext.symm,(congrArg L hNext).trans (h.2.1.trans hPositive)⟩

theorem contactFace_word_negative_step {N n : ℕ} (P : LinePacking 3 N)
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
    (x : ContactFaceBase P) (hn : 3 ≤ n) (d : Fin n → ContactDart P)
    (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (hinj : Function.Injective (fun i => (d i).fst))
    (hArc : ∀ i, sphereContactArc P (d i) ⊆ frontier (contactFace P x))
    (i : Fin n) (hNegative : L (d i).symm = contactFace P x) :
    ρ.symm (d i) = (d ((finRotate n).symm i)).symm ∧
      L (d ((finRotate n).symm i)).symm = contactFace P x := by
  let j := (finRotate n).symm i
  have hPrevHead : ((d j).symm).fst = ((d i).symm).snd := by
    change (d j).snd = (d i).fst
    simpa only [j,Equiv.apply_symm_apply] using hhead j
  have hPrevArc : sphereContactArc P (d j).symm ⊆ frontier (L (d i).symm) := by
    rw [sphereContactArc_symm,hNegative]
    exact hArc j
  have h := contact_face_successor_properties P hc hstar ρ hρ L hL (d i).symm
  rcases (h.2.2.2.2 _ hPrevHead).mp hPrevArc with hBack | hNext
  · have hIndices : j = finRotate n i := hinj
      ((congrArg (fun e : ContactDart P => e.snd) hBack).trans (hhead i))
    have hTwice := congrArg (finRotate n) hIndices
    change finRotate n ((finRotate n).symm i) = finRotate n (finRotate n i) at hTwice
    rw [Equiv.apply_symm_apply] at hTwice
    exact False.elim (finRotate_twice_ne_self_of_three_le hn i hTwice.symm)
  · have hStep : ρ.symm (d i) = (d j).symm := by
      simpa only [SimpleGraph.Dart.symm_symm] using hNext.symm
    exact ⟨hStep,(congrArg L hNext).trans (h.2.1.trans hNegative)⟩

theorem contactFace_word_positive_direction {N n : ℕ} (P : LinePacking 3 N)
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
    (x : ContactFaceBase P) (hn : 3 ≤ n) (d : Fin n → ContactDart P)
    (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (hinj : Function.Injective (fun i => (d i).fst))
    (hArc : ∀ i, sphereContactArc P (d i) ⊆ frontier (contactFace P x))
    (hPositive : L (d ⟨0,by omega⟩) = contactFace P x) :
    (∀ i, L (d i) = contactFace P x) ∧
      ∀ i, ρ.symm (d i).symm = d (finRotate n i) := by
  let Q := fun i : Fin n => L (d i) = contactFace P x
  have hForward (i : Fin n) (hi : Q i) : Q (finRotate n i) :=
    (contactFace_word_positive_step P hc hstar ρ hρ L hL x hn d hhead hinj hArc i hi).2
  have hIff := perm_invariant_of_forward (finRotate n) Q hForward
  have hAll (i : Fin n) : Q i :=
    (iff_zero_of_finRotate_invariant (by omega : 0 < n) Q hIff i).mpr hPositive
  exact ⟨hAll,fun i => (contactFace_word_positive_step P hc hstar ρ hρ L hL x hn d hhead hinj hArc i (hAll i)).1⟩

theorem contactFace_word_negative_direction {N n : ℕ} (P : LinePacking 3 N)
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
    (x : ContactFaceBase P) (hn : 3 ≤ n) (d : Fin n → ContactDart P)
    (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (hinj : Function.Injective (fun i => (d i).fst))
    (hArc : ∀ i, sphereContactArc P (d i) ⊆ frontier (contactFace P x))
    (hNegative : L (d ⟨0,by omega⟩).symm = contactFace P x) :
    (∀ i, L (d i).symm = contactFace P x) ∧
      ∀ i, ρ (d i).symm = d (finRotate n i) := by
  let Q := fun i : Fin n => L (d i).symm = contactFace P x
  have hBackward (i : Fin n) (hi : Q i) : Q ((finRotate n).symm i) :=
    (contactFace_word_negative_step P hc hstar ρ hρ L hL x hn d hhead hinj hArc i hi).2
  have hInv := perm_invariant_of_forward (finRotate n).symm Q hBackward
  have hIff (i : Fin n) : Q i ↔ Q (finRotate n i) := by
    simpa only [Equiv.symm_apply_apply] using (hInv (finRotate n i)).symm
  have hAll (i : Fin n) : Q i :=
    (iff_zero_of_finRotate_invariant (by omega : 0 < n) Q hIff i).mpr hNegative
  refine ⟨hAll,?_⟩
  intro i
  have h := congrArg ρ (contactFace_word_negative_step P hc hstar ρ hρ L hL x hn d hhead hinj hArc (finRotate n i) (hAll _)).1
  simpa only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] using h.symm

theorem contactFace_word_direction_dichotomy {N n : ℕ} (P : LinePacking 3 N)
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
    (x : ContactFaceBase P) (hn : 3 ≤ n) (d : Fin n → ContactDart P)
    (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (hinj : Function.Injective (fun i => (d i).fst))
    (hArc : ∀ i, sphereContactArc P (d i) ⊆ frontier (contactFace P x))
    : ((∀ i, L (d i) = contactFace P x) ∧ ∀ i, ρ.symm (d i).symm = d (finRotate n i)) ∨
      ((∀ i, L (d i).symm = contactFace P x) ∧ ∀ i, ρ (d i).symm = d (finRotate n i)) := by
  let i0 : Fin n := ⟨0,by omega⟩
  rcases contactFace_side_sign_dichotomy P hc hstar x (d i0) (hArc i0) with hPositive | hNegative
  · have hRoot : L (d i0) = contactFace P x :=
      (hL _ _).mpr ⟨⟨x,rfl⟩,hArc i0,hPositive.1⟩
    exact Or.inl (contactFace_word_positive_direction P hc hstar ρ hρ L hL x hn d hhead hinj hArc hRoot)
  · have hArcRev : sphereContactArc P (d i0).symm ⊆ frontier (contactFace P x) := by
      rw [sphereContactArc_symm]
      exact hArc i0
    have hPositiveRev : ∀ z ∈ contactFace P x,
        0 < tripleDet (liftedPoint P.val ((d i0).symm).fst) (liftedPoint P.val ((d i0).symm).snd) z.val := by
      intro z hz
      change 0 < tripleDet (liftedPoint P.val (d i0).snd) (liftedPoint P.val (d i0).fst) z.val
      rw [tripleDet_swap_left]
      exact neg_pos.mpr (hNegative.1 z hz)
    have hRoot : L (d i0).symm = contactFace P x :=
      (hL _ _).mpr ⟨⟨x,rfl⟩,hArcRev,hPositiveRev⟩
    exact Or.inr (contactFace_word_negative_direction P hc hstar ρ hρ L hL x hn d hhead hinj hArc hRoot)

private theorem middle_smul (a : ℝ) (p u v : Space 3) :
    tripleDet p (a • u) v = a * tripleDet p u v := by
  rw [tripleDet_cyclic, tripleDet_smul_left, ← tripleDet_cyclic p u v]

private theorem zero_tangent_turn {N : ℕ} (P : LinePacking 3 N) (e f : ContactDart P)
    (hef : f.fst = e.fst) (hz : tripleDet (liftedPoint P.val e.fst)
      (liftedPoint P.val e.snd) (liftedPoint P.val f.snd) = 0) :
    tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) = 0 := by
  simp only [contactTangent, NormedSpace.normalize, middle_smul, tripleDet_smul_right,
    contactTangentVector, hef, tripleDet_sub_middle, tripleDet_sub_right, tripleDet_self_left,
    tripleDet_same_first, hz, mul_zero, sub_zero]

/-- Consecutive edges of an actual face have a nonzero turn. Each pair is consecutive in
the strict contact rotation, in the forward or reverse order. -/
theorem contactFace_word_turn_ne_zero {N n : ℕ} (P : LinePacking 3 N)
    (d : Fin n → ContactDart P) (head_tail : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (ρ : Equiv.Perm (ContactDart P))
    (positive : ∀ e f : ContactDart P, ρ e = f →
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f))
    (adjacent : ∀ i, ρ.symm (d i).symm = d (finRotate n i) ∨ ρ (d i).symm = d (finRotate n i))
    (i : Fin n) :
    tripleDet (liftedPoint P.val (d i).fst) (liftedPoint P.val (d i).snd)
      (liftedPoint P.val (d (finRotate n i)).snd) ≠ 0 := by
  let j := finRotate n i
  intro hzero
  rcases adjacent i with h | h
  · have hrot : ρ (d j) = (d i).symm := (ρ.eq_symm_apply).mp h.symm
    apply (positive _ _ hrot).ne'
    apply zero_tangent_turn P (d j) (d i).symm (head_tail i)
    change tripleDet (liftedPoint P.val (d j).fst) (liftedPoint P.val (d j).snd)
      (liftedPoint P.val (d i).fst) = 0
    rw [← head_tail i, ← tripleDet_cyclic (liftedPoint P.val (d i).fst)]
    exact hzero
  · apply (positive _ _ h).ne'
    apply zero_tangent_turn P (d i).symm (d j) (head_tail i).symm
    change tripleDet (liftedPoint P.val (d i).snd) (liftedPoint P.val (d i).fst)
      (liftedPoint P.val (d j).snd) = 0
    rw [tripleDet_swap_left, hzero, neg_zero]

end LinePackings
