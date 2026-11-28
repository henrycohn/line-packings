module

public import LinePackings.Geometry.Peeling.BoundedCatalogueFaceDirections

/-! # Weak determinant signs of labelled vertices from directed face edges -/

@[expose] public section

namespace LinePackings.RotationSigns

open Census
variable {N : ℕ}

def DetSign (negative : Bool) (d : ℝ) : Prop := if negative then d ≤ 0 else 0 ≤ d

private theorem detSign_of_signed {negative flip : Bool} {d : ℝ}
    (h : DetSign negative (signValue flip*d)) : DetSign (negative.xor flip) d := by
  cases negative <;> cases flip <;> simp_all [DetSign,signValue]

theorem detSign_mul_nonneg {negative : Bool} {c d : ℝ} (hc : 0 ≤ c)
    (hd : DetSign negative d) : DetSign negative (c*d) := by
  cases negative
  · exact mul_nonneg hc hd
  · exact mul_nonpos_of_nonneg_of_nonpos hc hd

private theorem tripleDet_smul_mid (c : ℝ) (x y z : Space 3) :
    tripleDet x (c • y) z = c*tripleDet x y z := by
  rw [tripleDet_cyclic, tripleDet_smul_left, ← tripleDet_cyclic x y z]

private theorem tripleDet_lifted_eq {X : Configuration 3 N} (a b d : LiftedVertex N) :
    tripleDet (liftedPoint X a) (liftedPoint X b) (liftedPoint X d) =
      signValue ((a.2.xor b.2).xor d.2)*tripleDet (X a.1) (X b.1) (X d.1) := by
  have hp (v : LiftedVertex N) : liftedPoint X v = signValue v.2 • X v.1 := by
    rcases v with ⟨i,s⟩
    cases s <;> simp [liftedPoint,signValue]
  rw [hp,hp,hp,tripleDet_smul_left,tripleDet_smul_mid,tripleDet_smul_right]
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  rcases d with ⟨k,u⟩
  cases s <;> cases t <;> cases u <;> simp [signValue]

def permutationParity (a b : Fin N × Fin N × Fin N) : Option Bool :=
  if a = b ∨ a = (b.2.1,b.2.2,b.1) ∨ a = (b.2.2,b.1,b.2.1) then some false
  else if a = (b.2.1,b.1,b.2.2) ∨ a = (b.1,b.2.2,b.2.1) ∨ a = (b.2.2,b.2.1,b.1) then some true
  else none

private theorem tripleDet_eq_of_permutationParity {X : Configuration 3 N}
    {a b : Fin N × Fin N × Fin N} {flip : Bool} (h : permutationParity a b = some flip) :
    tripleDet (X a.1) (X a.2.1) (X a.2.2) =
      signValue flip * tripleDet (X b.1) (X b.2.1) (X b.2.2) := by
  unfold permutationParity at h
  split at h
  · rename_i he
    obtain rfl : false = flip := Option.some.inj h
    rcases he with rfl | rfl | rfl
    · simp [signValue]
    · simpa only [signValue,Bool.false_eq_true,ite_false,one_mul] using (tripleDet_cyclic _ _ _).symm
    · simp only [signValue,Bool.false_eq_true,ite_false,one_mul]
      rw [tripleDet_cyclic]
  · split at h
    · rename_i ho
      obtain rfl : true = flip := Option.some.inj h
      rcases ho with rfl | rfl | rfl
      · simp only [signValue,ite_true,neg_one_mul]
        exact tripleDet_swap_left _ _ _
      · simp only [signValue,ite_true,neg_one_mul]
        exact tripleDet_swap_right _ _ _
      · simp only [signValue,ite_true,neg_one_mul]
        rw [tripleDet_cyclic,tripleDet_swap_left]
    · contradiction

def liftedTripleParity (a b c : Fin (2*N)) (t : Fin N × Fin N × Fin N) : Option Bool :=
  let u := decodeRotationVertex a
  let v := decodeRotationVertex b
  let z := decodeRotationVertex c
  (permutationParity (u.1,v.1,z.1) t).map (fun p => ((u.2.xor v.2).xor z.2).xor p)

theorem detSign_of_liftedTripleParity {X : Configuration 3 N} {a b c : Fin (2*N)}
    {t : Fin N × Fin N × Fin N} {flip faceNegative : Bool} (h : liftedTripleParity a b c t = some flip)
    (hdet : DetSign faceNegative (tripleDet (liftedPoint X (decodeRotationVertex a))
      (liftedPoint X (decodeRotationVertex b)) (liftedPoint X (decodeRotationVertex c)))) :
    DetSign (faceNegative.xor flip) (tripleDet (X t.1) (X t.2.1) (X t.2.2)) := by
  let u := decodeRotationVertex a
  let v := decodeRotationVertex b
  let z := decodeRotationVertex c
  let bit := (u.2.xor v.2).xor z.2
  have he : DetSign faceNegative (signValue bit*tripleDet (X u.1) (X v.1) (X z.1)) := by
    have ht := tripleDet_lifted_eq (X := X) u v z
    change DetSign faceNegative (tripleDet (liftedPoint X u) (liftedPoint X v) (liftedPoint X z)) at hdet
    rwa [ht] at hdet
  change (permutationParity (u.1,v.1,z.1) t).map (fun p => bit.xor p) = some flip at h
  cases hp : permutationParity (u.1,v.1,z.1) t
  · simp only [hp,Option.map_none,reduceCtorEq] at h
  · rename_i order
    have hf : bit.xor order = flip := by simpa only [hp,Option.map_some,Option.some.injEq] using h
    have ht := detSign_of_signed he
    rw [tripleDet_eq_of_permutationParity hp] at ht
    simpa only [Bool.xor_assoc,hf] using detSign_of_signed ht

structure Side (N : ℕ) where
  face : ℕ
  start : Fin (2*N)
  stop : Fin (2*N)
  vertex : Fin (2*N)

def Side.Valid (f : Side N) (e : CatalogueRotation N) : Prop :=
  match e.faces[f.face]? with
  | none => False
  | some w => (f.start,f.stop) ∈ directedBoundaryEdges w ∧ f.vertex ∈ w

instance (f : Side N) (e : CatalogueRotation N) : Decidable (f.Valid e) := by
  unfold Side.Valid
  split <;> infer_instance

theorem Side.detSign {X : Configuration 3 N} {entry : CatalogueRotation N}
    (f : Side N) (hv : f.Valid entry) {negative : Bool} (hs : OrientedRotationSides X entry negative) :
    DetSign negative (tripleDet (liftedPoint X (decodeRotationVertex f.start))
      (liftedPoint X (decodeRotationVertex f.stop)) (liftedPoint X (decodeRotationVertex f.vertex))) := by
  unfold Side.Valid at hv
  split at hv
  · contradiction
  · rename_i word hw
    exact hs word (List.mem_of_getElem? hw) _ _ hv.1 _ hv.2

def Side.Certifies (f : Side N) (e : CatalogueRotation N) (t : Fin N × Fin N × Fin N) (flip : Bool) : Prop :=
  f.Valid e ∧ liftedTripleParity f.start f.stop f.vertex t = some flip

instance (f : Side N) (e : CatalogueRotation N) (t : Fin N × Fin N × Fin N) (flip : Bool) :
    Decidable (f.Certifies e t flip) := by unfold Side.Certifies; infer_instance

theorem Side.sign {entry : CatalogueRotation N} {X : Configuration 3 N}
    {negative flip : Bool} (hs : OrientedRotationSides X entry negative)
    (f : Side N) {t : Fin N × Fin N × Fin N} (hc : f.Certifies entry t flip) :
    DetSign (negative.xor flip) (tripleDet (X t.1) (X t.2.1) (X t.2.2)) :=
  detSign_of_liftedTripleParity hc.2 (f.detSign hc.1 hs)

end LinePackings.RotationSigns
