module

public import LinePackings.Certificates.Terminal.IncidenceMatrix
public import LinePackings.Geometry.Peeling.BoundedCatalogueSectors
public import LinePackings.DimensionThree.Twelve.RhombusMaximum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reindexing the angles of the twelve-line terminal map

Each of the four turns at a vertex is a corner of a listed triangle or
quadrilateral. Reversal and simultaneous antipodal changes preserve the
angle. Checking these identifications against the two lists of lifted
vertices gives the vertex equations in the incidence matrix ordering.
-/

@[expose] public section

namespace LinePackings.Certificates.Terminal.Twelve

open Census InnerProductGeometry
open SphericalRhombus (IsRhombus squareAngle vertexAngle)

def positiveLift (v : Fin 12) : Fin 24 := ⟨2*v.val,by omega⟩

def starRow (v : Fin 12) : RotationSector 12 := ⟨positiveLift v,List.ofFn (star v),1⟩

theorem valid_star : ∀ v, (starRow v).Valid rotation := by decide +kernel

noncomputable def point (X : Configuration 3 12) (v : Fin 24) : Space 3 :=
  liftedPoint X (decodeRotationVertex v)

noncomputable def quadPoints (X : Configuration 3 12) (j : Fin 9) : Configuration 3 4 :=
  point X ∘ quadWord j

private abbrev Triple := Fin 24 × Fin 24 × Fin 24
private abbrev FaceCorner := (Fin 4 × Fin 3) ⊕ (Fin 9 × Fin 4)
private abbrev AngleKind := Option (Fin 9 × Bool)

private def triple {n : ℕ} [NeZero n] (word : Fin n → Fin 24) (k : Fin n) : Triple :=
  (word k, word (k-1), word (k+1))

private def faceTriple : FaceCorner → Triple
  | .inl (j,k) => triple (triWord j) k
  | .inr (j,k) => triple (quadWord j) k

private def kind : FaceCorner → AngleKind
  | .inl _ => none
  | .inr (j,k) => some (j,decide (k.val % 2 = 1))

private def atStar (v : Fin 12) (k : Fin 4) : Triple :=
  (positiveLift v,star v k,star v (k+1))

private def antipode (v : Fin 24) : Fin 24 := ⟨2*(v.val/2) + (1 - v.val%2),by omega⟩

private def reverse (t : Triple) : Triple := (t.1,t.2.2,t.2.1)
private def opposite (t : Triple) : Triple := (antipode t.1,antipode t.2.1,antipode t.2.2)

private def same (s t : Triple) : Prop :=
  s = t ∨ s = reverse t ∨ s = opposite t ∨ s = reverse (opposite t)

private instance (s t : Triple) : Decidable (same s t) := by unfold same; infer_instance

/-- For each edge of a four-neighbor star, the intervening face and corner.
`faceAt_correct` checks the three lifted vertices in each of the 48 entries. -/
private def faceAt : Fin 12 → Fin 4 → FaceCorner :=
  ![![.inr (2,0), .inl (0,0), .inr (1,0), .inr (0,0)],
    ![.inr (0,1), .inr (1,1), .inl (1,0), .inr (3,0)],
    ![.inr (4,0), .inr (5,0), .inl (0,1), .inr (2,1)],
    ![.inr (3,1), .inl (1,1), .inr (6,0), .inr (4,2)],
    ![.inr (3,2), .inl (2,0), .inr (5,1), .inr (4,1)],
    ![.inr (4,3), .inr (6,1), .inl (3,0), .inr (2,2)],
    ![.inr (0,2), .inr (7,0), .inl (2,1), .inr (3,3)],
    ![.inr (2,3), .inl (3,1), .inr (7,1), .inr (0,3)],
    ![.inl (0,2), .inr (5,3), .inr (8,0), .inr (1,3)],
    ![.inl (1,2), .inr (1,2), .inr (8,1), .inr (6,3)],
    ![.inl (2,2), .inr (7,3), .inr (8,3), .inr (5,2)],
    ![.inl (3,2), .inr (6,2), .inr (8,2), .inr (7,2)]]

private theorem faceAt_correct : ∀ v k, same (atStar v k) (faceTriple (faceAt v k)) := by decide +kernel

private def multiplicity (v : Fin 12) : AngleKind → ℤ
  | none => 1
  | some (j,false) => max (B v j) 0
  | some (j,true) => max (-(B v j)) 0

private theorem multiplicities : ∀ v k,
    (∑ i, if kind (faceAt v i) = k then (1 : ℤ) else 0) = multiplicity v k := by decide +kernel

private def value (α : ℝ) (p q : Fin 9 → ℝ) : AngleKind → ℝ
  | none => α
  | some (j,false) => p j
  | some (j,true) => q j

private theorem sum_by_kind (v : Fin 12) (α : ℝ) (p q : Fin 9 → ℝ) :
    ∑ i, value α p q (kind (faceAt v i)) = α + vertexAngle (B v) p q := by
  let f := value α p q
  calc
    _ = ∑ i, ∑ k : AngleKind, (if kind (faceAt v i) = k then (1:ℝ) else 0) * f k := by
      simp [ite_mul,f]
    _ = ∑ k, ((multiplicity v k : ℤ) : ℝ) * f k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast multiplicities v k
    _ = _ := by
      rw [Fintype.sum_option,Fintype.sum_prod_type]
      simp only [Fintype.sum_bool,f,value,multiplicity,Int.cast_one,one_mul,vertexAngle]
      apply congrArg (α + ·)
      exact Finset.sum_congr rfl fun _ _ => add_comm _ _

private noncomputable def atAngle (X : Configuration 3 12) (c : ℝ) (t : Triple) :=
  rotationCornerAngle X c t.1 t.2.1 t.2.2

private theorem angle_of_same (X : Configuration 3 12) (c : ℝ) {s t : Triple} (hs : same s t) :
    atAngle X c s = atAngle X c t := by
  have hreverse (u : Triple) : atAngle X c (reverse u) = atAngle X c u := angle_comm _ _
  have hflip : ∀ i : Fin 24, decodeRotationVertex (N := 12) (antipode i) =
      liftedAntipode (decodeRotationVertex (N := 12) i) := by decide
  have hneg (a b : Space 3) : -a - c • (-b) = -(a - c • b) := by rw [smul_neg,neg_sub_neg,neg_sub]
  have hopposite : atAngle X c (opposite t) = atAngle X c t := by
    simp only [atAngle,opposite,rotationCornerAngle,Function.comp_apply,hflip,liftedPoint_antipode,
      hneg,angle_neg_neg]
  rcases hs with rfl | rfl | rfl | rfl
  · rfl
  · exact hreverse _
  · exact hopposite
  · exact (hreverse _).trans hopposite

private theorem tri_angle (X : Configuration 3 12) {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hunit : ∀ v, ‖point X v‖ = 1)
    (hedge : ∀ a b, rotation.LiftedContact a b → inner ℝ (point X a) (point X b) = c)
    (j : Fin 4) (k : Fin 3) : atAngle X c (faceTriple (.inl (j,k))) = Real.arccos (c/(1+c)) := by
  let f := triWord j
  have ok : ∀ (j : Fin 4) (a b : Fin 3), a ≠ b → rotation.LiftedContact (triWord j a) (triWord j b) := by
    decide +kernel
  have htri (a b : Fin 3) (hab : a ≠ b) := hedge (f a) (f b) (ok j a b hab)
  have hne : ∀ a : Fin 3, a ≠ a-1 ∧ a ≠ a+1 ∧ a-1 ≠ a+1 := by decide
  have hcos := cos_equal_contact_corner (hunit (f k)) (hunit (f (k-1))) (hunit (f (k+1)))
    (htri _ _ (hne k).1) (htri _ _ (hne k).2.1)
  rw [htri _ _ (hne k).2.2] at hcos
  have hp := mul_pos (sub_pos.mpr hc') (add_pos zero_lt_one hc)
  have hd : 1-c^2 ≠ 0 := by linarith only [hp]
  have hf : (c-c^2)/(1-c^2) = c/(1+c) := by field_simp; ring
  rw [hf] at hcos
  exact (Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)).symm.trans (congrArg Real.arccos hcos)

/-- Regroup the four actual turns of a checked star as one regular triangle
and the three appropriate corners of its incident spherical rhombi. -/
theorem sum_star_angles (X : Configuration 3 12) {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hunit : ∀ v, ‖point X v‖ = 1)
    (hedge : ∀ a b, rotation.LiftedContact a b → inner ℝ (point X a) (point X b) = c)
    (hx : ∀ j, IsRhombus (quadPoints X j) c) (v : Fin 12) :
    ∑ i : Fin 4, rotationCornerAngle X c (positiveLift v) (star v i) (star v (i+1)) =
       Real.arccos (c/(1+c)) + vertexAngle (B v) (fun j => SphericalRhombus.corner (quadPoints X j) c 0)
         (fun j => SphericalRhombus.corner (quadPoints X j) c 1) := by
  let p j := SphericalRhombus.corner (quadPoints X j) c 0
  let q j := SphericalRhombus.corner (quadPoints X j) c 1
  let α := Real.arccos (c/(1+c))
  have matchAngle (slot : FaceCorner) : atAngle X c (faceTriple slot) = value α p q (kind slot) := by
    rcases slot with ⟨j,k⟩ | ⟨j,k⟩
    · exact tri_angle X hc hc' hunit hedge j k
    · fin_cases k
      · rfl
      · rfl
      · exact (hx j).opposite_corners 0
      · exact (hx j).opposite_corners 1
  exact (Finset.sum_congr rfl fun i _ =>
    (angle_of_same X c (faceAt_correct v i)).trans (matchAngle (faceAt v i))).trans (sum_by_kind v α p q)

end LinePackings.Certificates.Terminal.Twelve
