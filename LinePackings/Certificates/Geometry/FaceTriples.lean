module

public import LinePackings.Certificates.Geometry.RotationFaceOrbitsPacking
public import LinePackings.Geometry.SpatialDeterminant
import LinePackings.Certificates.Geometry.StressOrientation
import LinePackings.Geometry.Contact.ContactFaceWordDirections
import LinePackings.Geometry.Contact.ContactFaceSideMap
import LinePackings.Geometry.Circles.TwoCircleReconstruction
import LinePackings.Optimality.LinePackingBounds

/-!
# Strict determinant signs on a convex contact face

If a third packing vertex lay in the plane of an edge, the supporting planes
at its endpoints would put it in their positive cone, hence on the contact
arc. This makes every edge support strict away from its endpoints. Fixing a
vertex, the three-term Plücker identity then propagates strictness from
consecutive pairs to every pair in cyclic order.
-/

public section

namespace LinePackings

private theorem strict_support_of_turns {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (hc₁ : c < 1)
    (x : Fin n → Space 3) (hu : ∀ i, ‖x i‖ = 1)
    (contact : ∀ i, inner ℝ (x i) (x (finRotate n i)) = c)
    (separated : ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ c)
    (side : ∀ i j, 0 ≤ tripleDet (x i) (x (finRotate n i)) (x j))
    (turn : ∀ i, tripleDet (x i) (x (finRotate n i)) (x (finRotate n (finRotate n i))) ≠ 0)
    (i j : Fin n) (hi : j ≠ i) (hn : j ≠ finRotate n i) :
    0 < tripleDet (x i) (x (finRotate n i)) (x j) := by
  let σ := finRotate n
  let prev := σ.symm i
  have hprev : σ prev = i := σ.apply_symm_apply i
  have corner (v : Fin n) : 0 < tripleDet (x v) (x (σ v)) (x (σ (σ v))) :=
    lt_of_le_of_ne (side _ _) (turn _).symm
  have first : 0 < tripleDet (x prev) (x i) (x (σ i)) := by
    simpa only [hprev] using corner prev
  have last : 0 < tripleDet (x (σ i)) (x (σ (σ i))) (x i) := by
    rw [← tripleDet_cyclic (x i)]
    exact corner i
  refine lt_of_le_of_ne (side i j) fun hz => ?_
  have den : 1 - c^2 ≠ 0 := by
    have h := mul_pos (sub_pos.mpr hc₁) (by linarith only [hc] : 0 < 1+c)
    nlinarith only [h]
  have hz' : tripleDet (x j) (x i) (x (σ i)) = 0 :=
    (tripleDet_cyclic (x j) (x i) (x (σ i))).trans hz.symm
  have plane := eq_plane_add_cross (x := x j) (hu i) (hu (σ i))
    (by rw [contact]; exact den)
  simp only [hz', zero_div, zero_smul, add_zero] at plane
  obtain ⟨a,b,hab⟩ : ∃ a b : ℝ, x j = a • x i + b • x (σ i) := ⟨_, _, plane⟩
  have hs₁ := side prev j
  change 0 ≤ tripleDet (x prev) (x (σ prev)) (x j) at hs₁
  rw [hprev,hab,tripleDet_add_right,tripleDet_smul_right,tripleDet_smul_right,
    tripleDet_self_right,mul_zero,zero_add] at hs₁
  have hs₂ := side (σ i) j
  rw [hab,tripleDet_add_right,tripleDet_smul_right,tripleDet_smul_right,
    tripleDet_self_left,mul_zero,add_zero] at hs₂
  apply not_mem_sphericalSegment_of_inner_le hc hc₁ (hu i) (hu (σ i)) (hu j)
    (contact i).ge (separated _ _ hi.symm) (separated _ _ hn.symm)
  exact ⟨hu j,a,b,(mul_nonneg_iff_of_pos_right last).mp hs₂,(mul_nonneg_iff_of_pos_right first).mp hs₁,hab⟩

private theorem rotate_of_successor {n : ℕ} (a b : Fin n) (h : b.val = a.val + 1) :
    finRotate n a = b := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    rcases a with ⟨i,hi⟩
    change b.val = i+1 at h
    have hi' : i < n := by have := b.isLt; omega
    exact (finRotate_of_lt hi').trans (Fin.ext h.symm)

/-- Strict supporting signs at every oriented edge imply the same sign for
any three vertices in cyclic order, including triples containing no edge. -/
theorem tripleDet_pos_of_strict_edges {n : ℕ} (x : Fin n → Space 3)
    (side : ∀ i j, j ≠ i → j ≠ finRotate n i → 0 < tripleDet (x i) (x (finRotate n i)) (x j))
    (i j k : Fin n) (hij : i < j) (hjk : j < k) : 0 < tripleDet (x i) (x j) (x k) := by
  have hij' : i.val < j.val := hij
  let a : Fin n := ⟨i.val+1, by have := j.isLt; omega⟩
  have ha : finRotate n i = a := rotate_of_successor _ _ rfl
  have atriple (z : Fin n) (hz : a.val < z.val) : 0 < tripleDet (x i) (x a) (x z) := by
    rw [← ha]
    exact side i z (fun h => by subst z; dsimp [a] at hz; omega)
      (fun h => by rw [h, ha] at hz; exact hz.false)
  by_cases hj : j = a
  · rw [hj]
    exact atriple k (hj ▸ hjk)
  have haj : a.val < j.val := by
    have hne : j.val ≠ i.val+1 := fun h => hj (Fin.ext h)
    change i.val+1 < j.val
    omega
  have ordered (m : ℕ) (hm : j.val < m) (hmn : m < n) :
      0 < tripleDet (x i) (x j) (x ⟨m,hmn⟩) := by
    induction m with
    | zero => omega
    | succ m ih =>
      let b : Fin n := ⟨m, by omega⟩
      let z : Fin n := ⟨m+1, hmn⟩
      have hstep : finRotate n b = z := rotate_of_successor _ _ rfl
      have hbz : 0 < tripleDet (x i) (x b) (x z) := by
        rw [tripleDet_cyclic,← hstep]
        exact side b i (fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega)
          (fun h => by rw [hstep] at h; have := congrArg Fin.val h; dsimp [z] at this; omega)
      by_cases hb : b = j
      · exact hb ▸ hbz
      have hjb : j.val < m := by
        have hne : m ≠ j.val := fun e => hb (Fin.ext e)
        omega
      have hrel := LinePackings.Certificates.Map.plucker (x i).ofLp (x a).ofLp (x j).ofLp (x b).ofLp (x z).ofLp
      simp only [Certificates.det3_eq_tripleDet] at hrel
      have hp := add_pos (mul_pos (atriple j haj) hbz)
        (mul_pos (atriple z (by change a.val < m+1; omega)) (ih hjb b.isLt))
      have hprod : 0 < tripleDet (x i) (x a) (x b) * tripleDet (x i) (x j) (x z) := by
        linarith only [hp,hrel]
      exact (mul_pos_iff_of_pos_left (atriple b (haj.trans hjb))).mp hprod
  exact ordered k.val hjk k.isLt

namespace PackedFaceBoundary

variable {N : ℕ} {P : LinePacking 3 N} {label : LiftedVertex N → ℕ} {word : List ℕ}

/-- The actual unit lift at a boundary position. -/
@[expose] noncomputable def point (F : PackedFaceBoundary P label word) (i : Fin F.length) :=
  liftedPoint P.val (F.darts i).fst

/-- An actual face has one supporting orientation and no flat boundary turns. -/
theorem weak_sides_and_turns (F : PackedFaceBoundary P label word)
    (hc : 0 < coherence P.val) (hs : StrictContactStars P.val) :
    ((∀ i j, 0 ≤ tripleDet (F.point i) (F.point (finRotate F.length i)) (F.point j)) ∨
     (∀ i j, tripleDet (F.point i) (F.point (finRotate F.length i)) (F.point j) ≤ 0)) ∧
    (∀ i, tripleDet (F.point i) (F.point (finRotate F.length i))
      (F.point (finRotate F.length (finRotate F.length i))) ≠ 0) := by
  obtain ⟨ρ,_,hρ,_,_⟩ := exists_positive_contact_rotation P hc hs
  obtain ⟨L,hL,hpos,_,hneg,_,_,_,_⟩ := exists_contactFace_side_map P hc hs
  have dir := contactFace_word_direction_dichotomy P hc hs ρ hρ L hL F.base F.length_ge_three F.darts
    F.head_tail (fun _ _ h => F.injective (congrArg Prod.fst h)) F.arcs
  have mem (j : Fin F.length) : liftedSpherePoint P (F.darts j).fst ∈ closure (contactFace P F.base) :=
    frontier_subset_closure (F.arcs j (fst_mem_sphereContactArc P _))
  constructor
  · rcases dir with ⟨h,_⟩ | ⟨h,_⟩
    · refine Or.inl fun i j => ?_
      have hp := hpos (F.darts i) (liftedSpherePoint P (F.darts j).fst) ((h i).symm ▸ mem j)
      simpa only [point, ← F.head_tail, liftedSpherePoint_val] using hp
    · refine Or.inr fun i j => ?_
      have hp := hneg (F.darts i) (liftedSpherePoint P (F.darts j).fst) ((h i).symm ▸ mem j)
      simpa only [point, ← F.head_tail, liftedSpherePoint_val] using hp
  · intro i
    have ht := contactFace_word_turn_ne_zero P F.darts F.head_tail ρ (fun e f h => ((hρ e f).mp h).2.1)
      (fun j => dir.elim (fun h => Or.inl (h.2 j)) (fun h => Or.inr (h.2 j))) i
    simpa only [point, F.head_tail] using ht

/-- Apply one ambient orientation choice to every vertex of the word. -/
@[expose] noncomputable def orientedPoint (F : PackedFaceBoundary P label word)
    (reverse : Bool) (i : Fin F.length) : Space 3 :=
  if reverse then -F.point i else F.point i

theorem det_orientedPoint (F : PackedFaceBoundary P label word) (reverse : Bool)
    (i j k : Fin F.length) :
    tripleDet (F.orientedPoint reverse i) (F.orientedPoint reverse j) (F.orientedPoint reverse k) =
      if reverse then -tripleDet (F.point i) (F.point j) (F.point k)
      else tripleDet (F.point i) (F.point j) (F.point k) := by
  cases reverse <;> simp only [orientedPoint, Bool.false_eq_true, ite_false, ite_true, tripleDet_neg]

/-- The chosen side of every directed edge is strict at all third vertices. -/
theorem strict_oriented_sides (F : PackedFaceBoundary P label word)
    (hc : 0 < coherence P.val) (hs : StrictContactStars P.val) (reverse : Bool)
    (side : ∀ i j, 0 ≤ tripleDet (F.orientedPoint reverse i)
      (F.orientedPoint reverse (finRotate F.length i)) (F.orientedPoint reverse j))
    (i j : Fin F.length) (hi : j ≠ i) (hn : j ≠ finRotate F.length i) :
    0 < tripleDet (F.orientedPoint reverse i) (F.orientedPoint reverse (finRotate F.length i))
      (F.orientedPoint reverse j) := by
  have hinner (u v : Fin F.length) : inner ℝ (F.orientedPoint reverse u) (F.orientedPoint reverse v) =
      inner ℝ (F.point u) (F.point v) := by
    cases reverse <;> simp only [orientedPoint,Bool.false_eq_true,ite_false,ite_true,inner_neg_neg]
  apply strict_support_of_turns hc.le P.property.coherence_lt_one (F.orientedPoint reverse)
    ?_ ?_ ?_ side ?_ i j hi hn
  · intro v
    cases reverse <;> simp only [orientedPoint,point,Bool.false_eq_true,ite_false,ite_true,norm_neg,
      norm_liftedPoint P.property.1]
  · intro v
    rw [hinner]
    simpa only [point,F.head_tail] using (F.darts v).adj.2
  · intro u v hne
    rw [hinner]
    exact liftedPoint_inner_le_coherence P.property.1 (fun h => hne (F.injective (congrArg Prod.fst h)))
  · intro v
    rw [det_orientedPoint]
    have h := (F.weak_sides_and_turns hc hs).2 v
    cases reverse <;> simpa only [Bool.false_eq_true,ite_false,ite_true,neg_ne_zero] using h

/-- Strict supporting determinant signs for a positively oriented word. -/
theorem strict_sides (F : PackedFaceBoundary P label word)
    (hc : 0 < coherence P.val) (hs : StrictContactStars P.val)
    (side : ∀ i j, 0 ≤ tripleDet (F.point i) (F.point (finRotate F.length i)) (F.point j))
    (i j : Fin F.length) (hi : j ≠ i) (hn : j ≠ finRotate F.length i) :
    0 < tripleDet (F.point i) (F.point (finRotate F.length i)) (F.point j) :=
  F.strict_oriented_sides hc hs false side i j hi hn

/-- Every increasing triple has positive determinant in a positively oriented face. -/
theorem ordered_triples (F : PackedFaceBoundary P label word)
    (hc : 0 < coherence P.val) (hs : StrictContactStars P.val)
    (side : ∀ i j, 0 ≤ tripleDet (F.point i) (F.point (finRotate F.length i)) (F.point j))
    (i j k : Fin F.length) (hij : i < j) (hjk : j < k) :
    0 < tripleDet (F.point i) (F.point j) (F.point k) :=
  tripleDet_pos_of_strict_edges F.point (F.strict_sides hc hs side) i j k hij hjk

/-- The same choice of sign works for every ordered triple on this face. -/
theorem exists_oriented_triples (F : PackedFaceBoundary P label word)
    (hc : 0 < coherence P.val) (hs : StrictContactStars P.val) :
    ∃ reverse : Bool, ∀ i j k : Fin F.length, i < j → j < k →
      0 < tripleDet (F.orientedPoint reverse i) (F.orientedPoint reverse j) (F.orientedPoint reverse k) := by
  rcases (F.weak_sides_and_turns hc hs).1 with h | h
  · exact ⟨false, F.ordered_triples hc hs h⟩
  · refine ⟨true, tripleDet_pos_of_strict_edges _ (F.strict_oriented_sides hc hs true ?_)⟩
    intro i j
    rw [det_orientedPoint, ite_eq_left rfl]
    exact neg_nonneg.mpr (h i j)

end PackedFaceBoundary
end LinePackings
