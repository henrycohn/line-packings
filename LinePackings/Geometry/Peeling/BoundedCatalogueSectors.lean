module

public import LinePackings.Geometry.Peeling.BoundedCatalogueFaceDirections
public import LinePackings.Geometry.Contact.ContactSectorBounds
import LinePackings.Geometry.Contact.ContactFaceSideMap
import LinePackings.Geometry.Contact.ContactFaceWordCorners
import LinePackings.Geometry.Contact.PositiveContactAngleSums
import Mathlib.Tactic.Abel

/-! # Complete matched neighbor orders and their metric consequences -/

@[expose] public section

namespace LinePackings.Census

variable {N : ℕ}

def CatalogueRotation.LiftedContact (entry : CatalogueRotation N) (a b : Fin (2*N)) : Prop :=
  let u := decodeRotationVertex a
  let v := decodeRotationVertex b
  entry.pattern u.1 v.1 = some (u.2.xor v.2)

instance CatalogueRotation.decidableLiftedContact (entry : CatalogueRotation N) (a b : Fin (2*N)) : Decidable (entry.LiftedContact a b) := by
  unfold CatalogueRotation.LiftedContact
  infer_instance

/-- A complete cyclic row of lifted neighbors, starting at the first
endpoint of the requested sector bound. -/
structure RotationSector (N : ℕ) where
  center : Fin (2*N)
  neighbors : List (Fin (2*N))
  target : ℕ

def RotationSector.Valid (row : RotationSector N) (entry : CatalogueRotation N) : Prop :=
  3 ≤ row.neighbors.length ∧ row.neighbors.length ≤ 5 ∧
  0 < row.target ∧ row.target < row.neighbors.length ∧ row.neighbors.Nodup ∧
  (∀ a : Fin (2*N), a ∈ row.neighbors ↔ entry.LiftedContact row.center a) ∧
  (List.finRange row.neighbors.length).all (fun i => entry.faces.any (fun face =>
    face.contains row.center && face.contains (row.neighbors.get i) &&
      face.contains (row.neighbors.get (finRotate row.neighbors.length i)))) = true

instance RotationSector.decidableValid (row : RotationSector N) (entry : CatalogueRotation N) : Decidable (row.Valid entry) := by
  unfold RotationSector.Valid
  infer_instance

/-- The spherical angle at a decoded vertex between two contact edges. -/
noncomputable def rotationCornerAngle (X : Configuration 3 N) (c : ℝ) (v a b : Fin (2*N)) : ℝ :=
  let p := liftedPoint X ∘ decodeRotationVertex
  InnerProductGeometry.angle (p a - c • p v) (p b - c • p v)

end LinePackings.Census

namespace LinePackings

open Census

variable {N cap : ℕ}

theorem decodeRotationVertex_injective (N : ℕ) : Function.Injective (@decodeRotationVertex N) := by
  intro a b h
  have h₁ := congrArg (fun v : LiftedVertex N => v.1.val) h
  have h₂ := congrArg Prod.snd h
  change a.val / 2 = b.val / 2 at h₁
  change decide (a.val%2=1) = decide (b.val%2=1) at h₂
  have hh : a.val%2=1 ↔ b.val%2=1 := by simpa only [decide_eq_decide] using h₂
  apply Fin.ext
  omega

theorem decodeRotationVertex_surjective (N : ℕ) : Function.Surjective (@decodeRotationVertex N) := by
  rintro ⟨v,bit⟩
  cases bit
  · refine ⟨⟨2*v.val,by have := v.isLt; omega⟩,?_⟩
    apply Prod.ext
    · apply Fin.ext; change 2*v.val/2 = v.val; omega
    · change decide (2*v.val%2=1) = false; simp
  · refine ⟨⟨2*v.val+1,by have := v.isLt; omega⟩,?_⟩
    apply Prod.ext
    · apply Fin.ext; change (2*v.val+1)/2 = v.val; omega
    · change decide ((2*v.val+1)%2=1) = true; exact decide_eq_true (by omega)

private theorem rotation_forward_or_backward {β : Type*} {n : ℕ} (hn : 3 ≤ n)
    (ρ : Equiv.Perm β) (f : Fin n → β) (hinj : Function.Injective f)
    (hlink : ∀ i, ρ (f i) = f (finRotate n i) ∨ ρ (f (finRotate n i)) = f i) :
    (∀ i, ρ (f i) = f (finRotate n i)) ∨ (∀ i, ρ (f (finRotate n i)) = f i) := by
  let σ := finRotate n
  let Q (i : Fin n) := ρ (f i) = f (σ i)
  have hQ (i : Fin n) : Q i ↔ Q (σ i) := by
    have hne : f (σ (σ i)) ≠ f i := hinj.ne (finRotate_twice_ne_self_of_three_le hn i)
    constructor
    · intro hi
      exact (hlink (σ i)).resolve_right (fun h => hne (ρ.injective (h.trans hi.symm)))
    · intro hi
      exact (hlink i).resolve_right (fun h => hne (hi.symm.trans h))
  have h (i : Fin n) : Q i ↔ Q ⟨0,by omega⟩ := iff_zero_of_finRotate_invariant (by omega) Q hQ i
  by_cases h0 : Q ⟨0,by omega⟩
  · exact Or.inl (fun i => (h i).mpr h0)
  · exact Or.inr (fun i => (hlink i).resolve_left (fun hi => h0 ((h i).mp hi)))

/-- The finite row check recovers the full actual outgoing star and its
neighbor order, up to reversal, at the decoded lift. -/
theorem exists_catalogue_sector_cycle {P : LinePacking 3 N} {cycle : ℕ}
    (leaf : BoundedPeelingLeaf P cycle cap) (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (ρ : Equiv.Perm (ContactDart P))
    (hρ : ∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f))
    {w : RotationWitness N} {entry : CatalogueRotation N} (hmatch : w.Matches entry cycle leaf.state)
    (row : RotationSector N) (hrow : row.Valid entry) :
    let v := leaf.rotationLift w ∘ decodeRotationVertex
    let u := v row.center
    let n := row.neighbors.length
    ∃ e : Fin n ≃ OutgoingContactDart P u,
      (∀ i, (e i).val.snd = v (row.neighbors.get i)) ∧
      ((∀ i, ρ (e i).val = (e (finRotate n i)).val) ∨
        (∀ i, ρ (e (finRotate n i)).val = (e i).val)) := by
  let v := leaf.rotationLift w ∘ decodeRotationVertex
  let u := v row.center
  let n := row.neighbors.length
  have hv : Function.Injective v := (leaf.rotationLift_injective w).comp (decodeRotationVertex_injective N)
  have hsurj : Function.Surjective v := (Finite.surjective_of_injective (leaf.rotationLift_injective w)).comp
    (decodeRotationVertex_surjective N)
  obtain ⟨hn,_,_,_,hnodup,hcomplete,hlink⟩ := hrow
  have hadj (a : Fin (2*N)) : (liftedContactGraph P.val).Adj u (v a) ↔ a ∈ row.neighbors :=
    (leaf.rotationLift_adj_iff hc hmatch _ _).trans (hcomplete a).symm
  let out (i : Fin n) : OutgoingContactDart P u :=
    ⟨⟨(u,v (row.neighbors.get i)),(hadj _).mpr (List.get_mem row.neighbors i)⟩,rfl⟩
  have hinj : Function.Injective (fun i => (out i).val) := by
    intro i j h
    have h' : row.neighbors.get i = row.neighbors.get j := hv (congrArg (fun e : ContactDart P => e.snd) h)
    exact (List.nodup_iff_injective_get.mp hnodup) h'
  have hb : Function.Bijective out := by
    constructor
    · exact fun i j h => hinj (congrArg Subtype.val h)
    · intro g
      obtain ⟨a,ha⟩ := hsurj g.val.snd
      have hmem := (hadj a).mp (by simpa only [ha,g.property] using g.val.adj)
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
      exact ⟨i,Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext g.property.symm ((congrArg v hi).trans ha)))⟩
  let e : Fin n ≃ OutgoingContactDart P u := Equiv.ofBijective out hb
  have he (i : Fin n) : (e i).val.snd = v (row.neighbors.get i) := rfl
  refine ⟨e,he,rotation_forward_or_backward hn ρ (fun i => (e i).val) hinj ?_⟩
  obtain ⟨L,hL,_,_,_,_,_,_,_⟩ := exists_contactFace_side_map P hc hstar
  intro i
  have h := List.all_eq_true.mp hlink i (by simp)
  obtain ⟨word,hw,hword⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true_iff,List.contains_iff_mem] at hword
  obtain ⟨x,hx⟩ := leaf.exists_rotation_face_vertices hmatch hw
  have hne : e i ≠ e (finRotate n i) := e.injective.ne (finRotate_ne_self_of_two_le (by omega) i).symm
  exact contactFace_corner_rotation_of_distinct_boundary_darts P hc hstar ρ hρ L hL x u
    (hx _ hword.1.1) _ _ hne ((he i).symm ▸ hx _ hword.1.2) ((he (finRotate n i)).symm ▸ hx _ hword.2)

/-- The checked neighbor row lists the entire star in cyclic order, so its
actual spherical corner angles sum to a full turn, in either orientation. -/
theorem BoundedPeelingLeaf.rotation_sector_angle_sum {P : LinePacking 3 N} {cycle : ℕ}
    (leaf : BoundedPeelingLeaf P cycle cap) (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {w : RotationWitness N} {entry : CatalogueRotation N} (hmatch : w.Matches entry cycle leaf.state)
    (row : RotationSector N) (hrow : row.Valid entry) :
    let Y : Configuration 3 N := fun i => signValue (w.switches i) • leaf.indexed.val (w.permutation i)
    let n := row.neighbors.length
    ∑ i : Fin n, rotationCornerAngle Y (coherence P.val) row.center
      (row.neighbors.get i) (row.neighbors.get (finRotate n i)) = 2 * Real.pi := by
  let u := (leaf.rotationLift w ∘ decodeRotationVertex) row.center
  let n := row.neighbors.length
  let Y : Configuration 3 N := fun i => signValue (w.switches i) • leaf.indexed.val (w.permutation i)
  let A (a b : ContactDart P) := InnerProductGeometry.angle (contactTangent P a) (contactTangent P b)
  let : Fintype (OutgoingContactDart P u) := Fintype.ofFinite _
  obtain ⟨ρ,_,hρ,_,_⟩ := exists_positive_contact_rotation P hc hstar
  obtain ⟨e,he,horder⟩ := exists_catalogue_sector_cycle leaf hc hstar ρ hρ hmatch row hrow
  have hu : u ∈ (liftedContactGraph P.val).support := by
    let a := e ⟨0,lt_of_lt_of_le (by decide) hrow.1⟩
    simpa only [a.property] using a.val.adj.mem_support_left
  have hsum : ∑ i : Fin n, A (e i).val (ρ (e i).val) = 2 * Real.pi := by
    let e' : Fin n ≃ OutgoingContactDart P u := e
    apply (Equiv.sum_comp e' (fun f => A f.val (ρ f.val))).trans
    simpa only [A,angle_eq_arccos_inner_of_norm_eq_one
      (norm_contactTangent P _) (norm_contactTangent P _)] using
      positive_contact_rotation_angle_sum P hc hstar ρ hρ u hu
  have hcorner (i j : Fin n) : rotationCornerAngle Y (coherence P.val) row.center
      (row.neighbors.get i) (row.neighbors.get j) = A (e i).val (e j).val := by
    simp only [A,contactTangent,InnerProductGeometry.angle_normalize_left,
      InnerProductGeometry.angle_normalize_right,contactTangentVector,
      he,(e i).property,(e j).property,Function.comp_apply,leaf.liftedPoint_rotationLift,
      rotationCornerAngle,Y]
  change ∑ i : Fin n, rotationCornerAngle Y _ _ _ _ = _
  simp_rw [hcorner]
  rcases horder with hf | hb
  · simpa only [hf] using hsum
  · calc
      _ = ∑ i, A (e (finRotate n i)).val (ρ (e (finRotate n i)).val) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hb i]
        exact InnerProductGeometry.angle_comm _ _
      _ = _ := (Equiv.sum_comp (finRotate n) _).trans hsum

/-- The shorter sector count, and the longer count when it is at least
three, constrain the same lifted products used in the catalogue frame. -/
theorem BoundedPeelingLeaf.rotation_sector_bounds {P : LinePacking 3 N} {cycle : ℕ}
    (leaf : BoundedPeelingLeaf P cycle cap) (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {w : RotationWitness N} {entry : CatalogueRotation N} (hmatch : w.Matches entry cycle leaf.state)
    (row : RotationSector N) (hrow : row.Valid entry) :
    let c := coherence P.val
    let F (k : ℕ) := c^2+(1-c^2)*Real.cos ((k : ℝ)*Real.arccos (c/(1+c)))
    let n := row.neighbors.length
    let j : Fin n := ⟨row.target,hrow.2.2.2.1⟩
    let Y : Configuration 3 N := fun i => signValue (w.switches i) • leaf.indexed.val (w.permutation i)
    let g := inner ℝ (liftedPoint Y (decodeRotationVertex (row.neighbors.get ⟨0,by have := hrow.1; omega⟩)))
      (liftedPoint Y (decodeRotationVertex (row.neighbors.get j)))
    g ≤ F (min j.val (n-j.val)) ∧ 2*c^2-1 ≤ g ∧
      (3 ≤ max j.val (n-j.val) → F (max j.val (n-j.val)) ≤ g) := by
  let v := leaf.rotationLift w ∘ decodeRotationVertex
  let u := v row.center
  let n := row.neighbors.length
  let j : Fin n := ⟨row.target,hrow.2.2.2.1⟩
  have hn : 3 ≤ n := hrow.1
  let : NeZero n := ⟨by omega⟩
  let : Fintype (OutgoingContactDart P u) := Fintype.ofFinite _
  obtain ⟨ρ,_,hρ,_,_⟩ := exists_positive_contact_rotation P hc hstar
  obtain ⟨e,he,horder⟩ := exists_catalogue_sector_cycle leaf hc hstar ρ hρ hmatch row hrow
  have hpoint (i : Fin n) := leaf.liftedPoint_rotationLift w (decodeRotationVertex (row.neighbors.get i))
  rcases horder with hf | hb
  · simpa only [he,Function.comp_apply,hpoint] using contact_neighbor_sector_bounds P hc hstar ρ hρ u hn e hf j
  · let rev : Equiv.Perm (Fin n) :=
      ⟨fun i => j-i,fun i => j-i,sub_sub_cancel j,sub_sub_cancel j⟩
    let er := rev.trans e
    have hr (i : Fin n) : rev i = finRotate n (rev (finRotate n i)) := by
      change j-i = finRotate n (j-finRotate n i)
      rw [finRotate_apply,finRotate_apply]
      abel
    have hstep (i : Fin n) : ρ (er i).val = (er (finRotate n i)).val := by
      change ρ (e (rev i)).val = (e (rev (finRotate n i))).val
      rw [hr i]
      exact hb _
    have hzero : er ⟨0,by omega⟩ = e j := by
      change e (j-0) = e j
      rw [sub_zero]
    have hend : er j = e ⟨0,by omega⟩ := by
      change e (j-j) = e 0
      rw [sub_self]
    have h := contact_neighbor_sector_bounds P hc hstar ρ hρ u hn er hstep j
    simpa only [hzero,hend,he,Function.comp_apply,hpoint,real_inner_comm] using h

end LinePackings
