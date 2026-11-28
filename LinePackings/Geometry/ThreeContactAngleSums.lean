module

public import LinePackings.Geometry.Contact.ContactTangentAngleSums
import Mathlib.Tactic.FinCases

/-! # All three pairwise angles of an original three-contact star

Completeness of the three named neighbors fixes the entire tangent carrier.
The full-star producer then has exactly three entries. Every possible
ordering gives the same three unordered tangent pairs.
-/

public section

namespace LinePackings

open InnerProductGeometry

private theorem angle_sum_fin_three {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : Fin 3 → E) (i j k : Fin 3)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    angle (v i) (v j) + angle (v j) (v k) + angle (v k) (v i) =
      angle (v 0) (v 1) + angle (v 1) (v 2) + angle (v 2) (v 0) := by
  have h0 (h : 0 < 3) : (⟨0,h⟩ : Fin 3) = 0 := rfl
  have h1 (h : 1 < 3) : (⟨1,h⟩ : Fin 3) = 1 := rfl
  have h2 (h : 2 < 3) : (⟨2,h⟩ : Fin 3) = 2 := rfl
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact (hij rfl).elim
    | exact (hjk rfl).elim
    | exact (hki rfl).elim
    | simp only [h0,h1,h2,angle_comm,add_comm,add_left_comm,add_assoc]

theorem three_lifted_neighbors_angle_sum {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (u a b t : LiftedVertex N)
    (ha : (liftedContactGraph P.val).Adj u a) (hb : (liftedContactGraph P.val).Adj u b)
    (ht : (liftedContactGraph P.val).Adj u t)
    (honly : ∀ v, (liftedContactGraph P.val).Adj u v → v = a ∨ v = b ∨ v = t) :
    angle (liftedPoint P.val a-coherence P.val • liftedPoint P.val u)
      (liftedPoint P.val b-coherence P.val • liftedPoint P.val u) +
    angle (liftedPoint P.val b-coherence P.val • liftedPoint P.val u)
      (liftedPoint P.val t-coherence P.val • liftedPoint P.val u) +
    angle (liftedPoint P.val t-coherence P.val • liftedPoint P.val u)
      (liftedPoint P.val a-coherence P.val • liftedPoint P.val u) = 2*Real.pi := by
  classical
  let ea : OutgoingContactDart P u := ⟨⟨(u,a),ha⟩,rfl⟩
  let eb : OutgoingContactDart P u := ⟨⟨(u,b),hb⟩,rfl⟩
  let et : OutgoingContactDart P u := ⟨⟨(u,t),ht⟩,rfl⟩
  let V : Fin 3 → sphereTangentPlane (liftedSpherePoint P u) :=
    ![outgoingContactTangent P u ea, outgoingContactTangent P u eb, outgoingContactTangent P u et]
  have hu : u ∈ (liftedContactGraph P.val).support := (SimpleGraph.mem_support _).mpr ⟨a,ha⟩
  obtain ⟨n,hn,v,hinj,hrange,hgeom,_,_,_,hsum⟩ :=
    exists_contactTangent_sector_partition_with_angle_sum P hc hstar u hu
  have hnamed (i : Fin n) : ∃ j : Fin 3, v i = V j := by
    have hi : v i ∈ contactTangentDirections P u := hrange ▸ Set.mem_range_self i
    obtain ⟨e,he⟩ := hi
    have hadj : (liftedContactGraph P.val).Adj u e.val.snd := by
      simpa only [e.property] using e.val.adj
    rcases honly e.val.snd hadj with h | h | h
    · have heq : e = ea := Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext e.property h))
      refine ⟨0,?_⟩
      change v i = outgoingContactTangent P u ea
      simpa only [heq] using he.symm
    · have heq : e = eb := Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext e.property h))
      refine ⟨1,?_⟩
      change v i = outgoingContactTangent P u eb
      simpa only [heq] using he.symm
    · have heq : e = et := Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext e.property h))
      refine ⟨2,?_⟩
      change v i = outgoingContactTangent P u et
      simpa only [heq] using he.symm
  choose f hf using hnamed
  have hfinj : Function.Injective f := by
    intro i j hij
    apply hinj
    rw [hf i,hf j,hij]
  have hn3 : n = 3 := by
    have h := Nat.card_le_card_of_injective f hfinj
    simp only [Nat.card_fin] at h
    omega
  subst n
  have hangle (i : Fin 3) : angle (v i) (v (finRotate 3 i)) =
      Real.arccos (inner ℝ (v i) (v (finRotate 3 i))) :=
    angle_eq_arccos_inner_of_norm_eq_one (hgeom i).1 (hgeom (finRotate 3 i)).1
  have hs : cyclicAngularLength v = 2*Real.pi := by
    unfold cyclicAngularLength
    simp_rw [hangle]
    exact hsum
  have hrotation0 : finRotate 3 0 = 1 := by decide
  have hrotation1 : finRotate 3 1 = 2 := by decide
  have hrotation2 : finRotate 3 2 = 0 := by decide
  simp only [cyclicAngularLength, Fin.sum_univ_three, hrotation0, hrotation1, hrotation2] at hs
  rw [hf 0,hf 1,hf 2] at hs
  rw [angle_sum_fin_three V (f 0) (f 1) (f 2)
    (hfinj.ne (by decide)) (hfinj.ne (by decide)) (hfinj.ne (by decide))] at hs
  rw [← Submodule.angle_coe (V 0) (V 1), ← Submodule.angle_coe (V 1) (V 2),
    ← Submodule.angle_coe (V 2) (V 0)] at hs
  change angle (NormedSpace.normalize (liftedPoint P.val a-coherence P.val • liftedPoint P.val u))
      (NormedSpace.normalize (liftedPoint P.val b-coherence P.val • liftedPoint P.val u)) +
    angle (NormedSpace.normalize (liftedPoint P.val b-coherence P.val • liftedPoint P.val u))
      (NormedSpace.normalize (liftedPoint P.val t-coherence P.val • liftedPoint P.val u)) +
    angle (NormedSpace.normalize (liftedPoint P.val t-coherence P.val • liftedPoint P.val u))
      (NormedSpace.normalize (liftedPoint P.val a-coherence P.val • liftedPoint P.val u)) = _ at hs
  simpa only [angle_normalize_left, angle_normalize_right] using hs

end LinePackings
