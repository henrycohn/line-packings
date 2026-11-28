module

public import LinePackings.Geometry.Peeling.BoundedCatalogueFaces
public import LinePackings.Census.EightFaceJoins
public import LinePackings.Geometry.SpatialDeterminant
import LinePackings.Geometry.Contact.ContactFaceWordDirections
import LinePackings.Geometry.Contact.ContactFaceSideMap
import Mathlib.Tactic.FinCases

/-! # A common orientation for all faces of a matched rotation system -/

public section

namespace LinePackings

open Census

private theorem mem_directedBoundaryEdges_of_rotate {α : Type*} {word : List α} (k : ℕ) {a b : α}
    (h : (a,b) ∈ directedBoundaryEdges (word.rotate k)) : (a,b) ∈ directedBoundaryEdges word := by
  obtain ⟨i,hi,ha,hb⟩ := (mem_directedBoundaryEdges_iff_getElem _ _ _).mp h
  have hn : 0 < word.length := by have := List.length_rotate word k; omega
  have hmod (n : ℕ) : n % word.length < word.length := Nat.mod_lt _ hn
  refine (mem_directedBoundaryEdges_iff_getElem _ _ _).mpr ⟨(i+k)%word.length,hmod _,?_,?_⟩
  · simpa only [List.getElem_rotate] using ha
  · simp only [List.getElem_rotate] at hb
    have hidx : (((i+k)%word.length)+1)%word.length =
        (((i+1)%(word.rotate k).length)+k)%word.length := by
      rw [List.length_rotate,Nat.mod_add_mod,Nat.mod_add_mod]
      congr 1
      omega
    have he : (⟨(((i+k)%word.length)+1)%word.length,hmod _⟩ : Fin word.length) =
        ⟨(((i+1)%(word.rotate k).length)+k)%word.length,hmod _⟩ := Fin.ext hidx
    exact (congrArg (fun j : Fin word.length => word[j.val]) he).trans hb

private theorem mem_directedBoundaryEdges_of_isRotated {α : Type*} {word rotated : List α}
    (h : word.IsRotated rotated) {a b : α} (he : (a,b) ∈ directedBoundaryEdges word) :
    (a,b) ∈ directedBoundaryEdges rotated := by
  obtain ⟨k,hk⟩ := h.symm
  exact mem_directedBoundaryEdges_of_rotate k (hk.symm ▸ he)

private theorem decodeRotationVertex_injective {N : ℕ} :
    Function.Injective (@decodeRotationVertex N) := by
  intro a b h
  have hi := congrArg (fun v : LiftedVertex N => v.1.val) h
  have hs := congrArg Prod.snd h
  change a.val / 2 = b.val / 2 at hi
  change decide (a.val % 2 = 1) = decide (b.val % 2 = 1) at hs
  apply Fin.ext
  by_cases ha : a.val % 2 = 1 <;> by_cases hb : b.val % 2 = 1 <;> simp_all <;> omega

variable {N cap : ℕ}

private def FaceInDirection (P : LinePacking 3 N) (L : ContactDart P → Set (UnitSphere (Space 3)))
    (v : Fin (2*N) → LiftedVertex N) (word : List (Fin (2*N))) (negative : Bool) : Prop :=
  ∃ x : ContactFaceBase P,
    (∀ a, v a ∈ contactFaceVertices P x ↔ a ∈ word) ∧
    ∀ a b, (a,b) ∈ directedBoundaryEdges word →
      ∃ d : ContactDart P, d.fst = v a ∧ d.snd = v b ∧ L (if negative then d.symm else d) = contactFace P x

private theorem exists_catalogue_face_direction {P : LinePacking 3 N} {cycle : ℕ}
    (leaf : BoundedPeelingLeaf P cycle cap) (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (ρ : Equiv.Perm (ContactDart P))
    (hρ : ∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f))
    (L : ContactDart P → Set (UnitSphere (Space 3)))
    (hL : ∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), L e = C ↔
      C ∈ Set.range (contactFace P) ∧ sphereContactArc P e ⊆ frontier C ∧
      ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val)
    {w : RotationWitness N} {entry : CatalogueRotation N}
    (hmatch : w.Matches entry cycle leaf.state) {word : List (Fin (2*N))} (hword : word ∈ entry.faces) :
    ∃ negative : Bool, FaceInDirection P L (leaf.rotationLift w ∘ decodeRotationVertex) word negative := by
  let v := leaf.rotationLift w ∘ decodeRotationVertex
  have hv : Function.Injective v := (leaf.rotationLift_injective w).comp decodeRotationVertex_injective
  obtain ⟨x,n,d,hn,_,hhead,hinj,hrange,hArc,hrot⟩ := leaf.exists_rotation_ordered_face hmatch hword
  let boundary := List.ofFn (fun i => (d i).fst)
  let oriented := if w.reverse then (word.map v).reverse else word.map v
  have hrot' : oriented.IsRotated boundary := hrot
  have hvert (a : Fin (2*N)) : v a ∈ contactFaceVertices P x ↔ a ∈ word := by
    have hmem : v a ∈ oriented ↔ v a ∈ word.map v := by
      cases h : w.reverse <;> simp only [oriented,h,Bool.false_eq_true,ite_false,ite_true,List.mem_reverse]
    rw [← hrange]
    change (∃ i, (d i).fst = v a) ↔ _
    rw [← List.mem_ofFn,show List.ofFn (fun i => (d i).fst) = boundary from rfl,hrot'.mem_iff.symm,hmem]
    constructor
    · intro ha
      obtain ⟨b,hb,hba⟩ := List.mem_map.mp ha
      exact (hv hba) ▸ hb
    · intro ha
      exact List.mem_map.mpr ⟨a,ha,rfl⟩
  let turn (b : Bool) (e : ContactDart P) := if b then e.symm else e
  have hedge (a b : Fin (2*N)) (hab : (a,b) ∈ directedBoundaryEdges word) :
      ∃ i : Fin n, (turn w.reverse (d i)).fst = v a ∧ (turn w.reverse (d i)).snd = v b := by
    have hm : (v a,v b) ∈ directedBoundaryEdges (word.map v) := by
      rw [directedBoundaryEdges_map]
      exact List.mem_map.mpr ⟨(a,b),hab,rfl⟩
    have hmr : (v b,v a) ∈ directedBoundaryEdges (word.map v).reverse := by
      apply (directedBoundaryEdges_reverse_perm (word.map v)).mem_iff.mpr
      exact List.mem_map.mpr ⟨(v a,v b),hm,rfl⟩
    have hpair (u t : LiftedVertex N) (h : (u,t) ∈ directedBoundaryEdges oriented) :
        ∃ i, (d i).fst = u ∧ (d i).snd = t := by
      have h' := mem_directedBoundaryEdges_of_isRotated hrot' h
      dsimp only [boundary] at h'
      rw [directedBoundaryEdges_ofFn,List.mem_ofFn] at h'
      obtain ⟨i,hi⟩ := h'
      exact ⟨i,(congrArg Prod.fst hi),(hhead i).trans (congrArg Prod.snd hi)⟩
    cases hw : w.reverse
    · obtain ⟨i,hi,ht⟩ := hpair (v a) (v b) (by simpa only [oriented,hw,Bool.false_eq_true,ite_false] using hm)
      exact ⟨i,by simpa only [turn,hw,Bool.false_eq_true,ite_false] using hi,
        by simpa only [turn,hw,Bool.false_eq_true,ite_false] using ht⟩
    · obtain ⟨i,hi,ht⟩ := hpair (v b) (v a) (by simpa only [oriented,hw,ite_true] using hmr)
      refine ⟨i,?_,?_⟩
      · dsimp only [turn]
        rw [ite_eq_left (rfl : (true : Bool) = true)]
        exact ht
      · dsimp only [turn]
        rw [ite_eq_left (rfl : (true : Bool) = true)]
        exact hi
  have hstart : ∃ sign : Bool, ∀ i, L (turn sign (d i)) = contactFace P x := by
    rcases contactFace_word_direction_dichotomy P hc hstar ρ hρ L hL x hn d hhead
      (fun i j hij => hinj (congrArg Prod.fst hij)) hArc with h | h
    · exact ⟨false,h.1⟩
    · exact ⟨true,h.1⟩
  obtain ⟨sign,hsign⟩ := hstart
  have hturn (e : ContactDart P) : turn (w.reverse.xor sign) (turn w.reverse e) = turn sign e := by
    cases w.reverse <;> cases sign <;> simp [turn]
  refine ⟨w.reverse.xor sign,x,hvert,fun a b hab => ?_⟩
  obtain ⟨i,ha,hb⟩ := hedge a b hab
  refine ⟨turn w.reverse (d i),ha,hb,?_⟩
  change L (turn (w.reverse.xor sign) (turn w.reverse (d i))) = contactFace P x
  rw [hturn,hsign]

private theorem face_direction_of_join {P : LinePacking 3 N} {L : ContactDart P → Set (UnitSphere (Space 3))}
    {v : Fin (2*N) → LiftedVertex N} {a b : List (Fin (2*N))} {j : RotationFaceJoin N} (hj : j.Valid a b)
    {negative other : Bool} (ha : FaceInDirection P L v a negative) (hb : FaceInDirection P L v b other) :
    other = negative := by
  by_contra hne
  obtain ⟨x,hx,he⟩ := ha
  obtain ⟨y,hy,hf⟩ := hb
  obtain ⟨e,hs,ht,hLe⟩ := he _ _ hj.1
  obtain ⟨f,hs',ht',hLf⟩ := hf _ _ hj.2.1
  have hef : f = e.symm := SimpleGraph.Dart.ext _ _ (Prod.ext (hs'.trans ht.symm) (ht'.trans hs.symm))
  rw [hef] at hLf
  have hsame : (if other then e.symm.symm else e.symm) = (if negative then e.symm else e) := by
    cases negative <;> cases other <;> simp_all
  rw [hsame] at hLf
  have hxy : contactFaceVertices P x = contactFaceVertices P y := by
    simp only [contactFaceVertices,hLe.symm.trans hLf]
  have hm : j.separator ∈ a ↔ j.separator ∈ b := (hx _).symm.trans (by rw [hxy,hy])
  exact hj.2.2.elim (fun h => h.2 (hm.mp h.1)) (fun h => h.2 (hm.mpr h.1))

/-- All directed contact edges in a consistently oriented catalogue have
the same weak side inequality on the other vertices of their own faces. -/
@[expose] def OrientedRotationSides (X : Configuration 3 N) (entry : CatalogueRotation N) (negative : Bool) : Prop :=
  let pt := liftedPoint X ∘ decodeRotationVertex
  ∀ word ∈ entry.faces, ∀ a b, (a,b) ∈ directedBoundaryEdges word → ∀ z ∈ word,
    let d := tripleDet (pt a) (pt b) (pt z)
    if negative then d ≤ 0 else 0 ≤ d

theorem BoundedPeelingLeaf.exists_rotation_face_sides {P : LinePacking 3 N} {cycle : ℕ}
    (leaf : BoundedPeelingLeaf P cycle cap) (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {w : RotationWitness N} {entry : CatalogueRotation N} {joins : List (RotationFaceJoin N)}
    (hmatch : w.Matches entry cycle leaf.state) (hjoins : entry.checkFaceConnectivity joins = true) :
    ∃ negative, OrientedRotationSides
      (fun i => signValue (w.switches i) • leaf.indexed.val (w.permutation i)) entry negative := by
  obtain ⟨ρ,_,hρ,_,_⟩ := exists_positive_contact_rotation P hc hstar
  obtain ⟨L,hL,hpos,_,hneg,_,_,_,_⟩ := exists_contactFace_side_map P hc hstar
  let v := leaf.rotationLift w ∘ decodeRotationVertex
  have hchoose (word : List (Fin (2*N))) (hw : word ∈ entry.faces) :
      ∃ neg, FaceInDirection P L v word neg := exists_catalogue_face_direction leaf hc hstar ρ hρ L hL hmatch hw
  obtain ⟨root,hroot,hprop⟩ := CatalogueRotation.forall_face_of_checkFaceConnectivity hjoins
  obtain ⟨neg,hnegRoot⟩ := hchoose root hroot
  have hall : ∀ f ∈ entry.faces, FaceInDirection P L v f neg := hprop (Q := fun f => FaceInDirection P L v f neg)
    hnegRoot (fun j a b _ hb hj ha => by
      obtain ⟨other,hother⟩ := hchoose b hb
      exact face_direction_of_join hj ha hother ▸ hother)
  refine ⟨neg,fun word hw a b hab z hz => ?_⟩
  obtain ⟨x,hx,hd⟩ := hall word hw
  obtain ⟨e,ha,hb,hLe⟩ := hd a b hab
  have hz' : liftedSpherePoint P (v z) ∈ closure (contactFace P x) := frontier_subset_closure ((hx _).mpr hz)
  have hf (i : Fin (2*N)) : liftedPoint P.val (v i) = liftedPoint
      (fun j => signValue (w.switches j) • leaf.indexed.val (w.permutation j)) (decodeRotationVertex i) :=
    leaf.liftedPoint_rotationLift w (decodeRotationVertex i)
  cases neg
  · have h := hpos e (liftedSpherePoint P (v z)) (hLe.symm ▸ hz')
    change 0 ≤ tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) (liftedPoint P.val (v z)) at h
    simpa only [ha,hb,hf,Function.comp_apply,Bool.false_eq_true,ite_false] using h
  · have h := hneg e (liftedSpherePoint P (v z)) (hLe.symm ▸ hz')
    change tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) (liftedPoint P.val (v z)) ≤ 0 at h
    simpa only [ha,hb,hf,Function.comp_apply,ite_true] using h

theorem exists_orientedRotationSides_map {X : Configuration 3 N} {entry : CatalogueRotation N}
    (U : Space 3 →ₗ[ℝ] Space 3) (h : ∃ neg, OrientedRotationSides X entry neg) :
    ∃ neg, OrientedRotationSides (U ∘ X) entry neg := by
  obtain ⟨neg,hneg⟩ := h
  have hpoint (v : LiftedVertex N) : liftedPoint (U ∘ X) v = U (liftedPoint X v) := by
    rcases v with ⟨i,b⟩
    cases b <;> simp [liftedPoint,Function.comp_apply]
  have hdet (x y z : Space 3) : tripleDet (U x) (U y) (U z) = LinearMap.det U * tripleDet x y z := by
    have hvec : ![U x,U y,U z] = U ∘ ![x,y,z] := by
      funext i
      fin_cases i <;> rfl
    rw [tripleDet,hvec,Module.Basis.det_comp]
    rfl
  by_cases hU : 0 ≤ LinearMap.det U
  · refine ⟨neg,fun f hf a b hab z hz => ?_⟩
    have hp := hneg f hf a b hab z hz
    simp only [Function.comp_apply,hpoint,hdet]
    cases neg
    · exact mul_nonneg hU hp
    · exact mul_nonpos_of_nonneg_of_nonpos hU hp
  · refine ⟨!neg,fun f hf a b hab z hz => ?_⟩
    have hp := hneg f hf a b hab z hz
    simp only [Function.comp_apply,hpoint,hdet]
    cases neg
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hU) hp
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hU) hp

end LinePackings
