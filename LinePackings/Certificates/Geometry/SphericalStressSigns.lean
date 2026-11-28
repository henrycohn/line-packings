module

public import LinePackings.Certificates.Geometry.SphericalStress
public import LinePackings.Geometry.Contact.ContactLinearFlexes
public import LinePackings.Geometry.Contact.SignedContacts
public import LinePackings.Geometry.SpatialDeterminant
import LinePackings.Geometry.Circles.TwoCircleReconstruction

/-! # A signed, finite certificate for a stress principal block

A component of the complement of the anchors uses the same oriented plane
through two packing vectors. The signed heights are determinants with those
two vectors. Only determinant signs, edge signs, and the support of the
stress enter the certificate.
-/

@[expose] public section

namespace LinePackings.Certificates

open Matrix

/-- The sign bit of each strictly weighted edge. Off-diagonal pairs carrying
zero weight are absent, even when they are contacts of the packing. -/
def HasStressSigns {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → Fin n → Option Bool) : Prop :=
  ∀ i j, i ≠ j → match p i j with
    | none => M i j = 0
    | some b => signValue b * M i j < 0

structure DirichletCut (n k : ℕ) where
  live : Fin k → Fin n
  switched : Fin k → Bool
  poles : Fin k → Fin n × Fin n

/-- The inequalities needed on the boundary of the component. A pole has
zero height regardless of the signs of the incident contact edges. -/
def DirichletCut.Boundary {n k : ℕ} (D : DirichletCut n k)
    (signs : Fin n → Fin n → Fin n → Bool → Bool) (i : Fin k) (b : Fin n) (s : Bool) : Prop :=
  b = (D.poles i).1 ∨ b = (D.poles i).2 ∨
    signs (D.poles i).1 (D.poles i).2 b ((D.switched i).xor s)

/-- Check the cut in a signed graph with known determinant signs. The last
field orders the vertices from their strictly grounded boundary inwards. -/
def DirichletCut.Valid {n k : ℕ} (D : DirichletCut n k)
    (p : Fin n → Fin n → Option Bool) (signs : Fin n → Fin n → Fin n → Bool → Bool) : Prop :=
  (∀ i j, D.live i = D.live j → i = j) ∧ n ≤ 3 + k ∧
  (∀ i, signs (D.poles i).1 (D.poles i).2 (D.live i) (D.switched i)) ∧
  (∀ i j, i ≠ j → ∀ b, p (D.live i) (D.live j) = some b →
    b = (D.switched i).xor (D.switched j) ∧ D.poles i = D.poles j) ∧
  (∀ i a, (∀ j, D.live j ≠ a) → ∀ b, p (D.live i) a = some b → D.Boundary signs i a b) ∧
  ∀ i, (∃ a, (∀ j, D.live j ≠ a) ∧ ∃ b, p (D.live i) a = some b ∧
      signs (D.poles i).1 (D.poles i).2 a ((D.switched i).xor b)) ∨
    ∃ j < i, (p (D.live j) (D.live i)).isSome

instance {n k : ℕ} (D : DirichletCut n k)
    (p : Fin n → Fin n → Option Bool) (signs : Fin n → Fin n → Fin n → Bool → Bool)
    : Decidable (D.Valid p signs) := by
  let boolAll (P : Bool → Prop) [DecidablePred P] : Decidable (∀ b, P b) :=
    Fintype.decidableForallFintype
  let boolAny (P : Bool → Prop) [DecidablePred P] : Decidable (∃ b, P b) :=
    Fintype.decidableExistsFintype
  letI := boolAll
  letI := boolAny
  unfold DirichletCut.Valid DirichletCut.Boundary
  repeat' apply instDecidableAnd

private theorem switch_off {a b : Bool} {u : ℝ} (h : signValue (a.xor b) * u < 0) :
    signValue a * u * signValue b < 0 := by
  cases a <;> cases b <;> simpa [signValue] using h

private theorem boundary_nonpos {a b : Bool} {u y : ℝ} (hu : signValue b * u < 0)
    (hy : 0 ≤ signValue (a.xor b) * y) : signValue a * u * y ≤ 0 := by
  have h := mul_nonpos_of_nonpos_of_nonneg hu.le hy
  cases a <;> cases b <;> simpa [signValue] using h

private theorem boundary_neg {a b : Bool} {u y : ℝ} (hu : signValue b * u < 0)
    (hy : 0 < signValue (a.xor b) * y) : signValue a * u * y < 0 := by
  have h := mul_neg_of_neg_of_pos hu hy
  cases a <;> cases b <;> simpa [signValue] using h

/-- Finite signs and the three actual position null vectors certify
positive semidefiniteness and the full kernel of the stress form. -/
theorem DirichletCut.stress_form {n k : ℕ} (D : DirichletCut n k)
    {p : Fin n → Fin n → Option Bool} {signs : Fin n → Fin n → Fin n → Bool → Bool}
    (ok : D.Valid p signs) (X : Configuration 3 n) (M : Matrix (Fin n) (Fin n) ℝ)
    (symm : M.IsSymm) (weights : HasStressSigns M p)
    (harm : LinearMap.range (positionColumnMap X) ≤ LinearMap.ker M.mulVecLin)
    (spans : Function.Injective (positionColumnMap X)) {orientation : Bool}
    (known : ∀ a b v s, signs a b v s →
      0 < signValue s * (signValue orientation * tripleDet (X a) (X b) (X v))) :
    M.PosSemidef ∧ LinearMap.ker M.mulVecLin = LinearMap.range (positionColumnMap X) := by
  obtain ⟨hindex, hdim, hheight, hedge, hboundary, hparent⟩ := ok
  have hinj : Function.Injective D.live := fun _ _ => hindex _ _
  let e : Fin k ↪ Fin n := ⟨D.live,hinj⟩
  let h (i : Fin k) (a : Fin n) := signValue orientation *
    tripleDet (X (D.poles i).1) (X (D.poles i).2) (X a)
  have hkernel (i : Fin k) : h i ∈ LinearMap.range (positionColumnMap X) := by
    refine ⟨signValue orientation • spaceCross (X (D.poles i).1) (X (D.poles i).2), ?_⟩
    funext a
    rw [positionColumnMap_apply, real_inner_smul_right, inner_spaceCross_eq_tripleDet, tripleDet_cyclic]
  have hs (i : Fin k) : signValue (D.switched i) * signValue (D.switched i) = 1 := by
    cases hb : D.switched i <;> norm_num [signValue]
  apply stress_posSemidef_of_dirichlet M symm _ harm e (fun i => signValue (D.switched i)) hs h hkernel
  · exact fun i => (known _ _ _ _ (hheight i)).le
  · intro i j hij
    have hu := weights (e i) (e j) (e.injective.ne hij)
    cases hh : p (D.live i) (D.live j) with
    | none =>
      change p (e i) (e j) = none at hh
      rw [hh] at hu
      simp only [signedPrincipal, hu, mul_zero, zero_mul, le_refl]
    | some b =>
      have hb := (hedge i j hij b hh).1
      change p (e i) (e j) = some b at hh
      rw [hh, hb] at hu
      exact (switch_off hu).le
  · intro i j hm
    by_cases hij : i = j
    · rw [hij]
    cases hh : p (D.live i) (D.live j) with
    | none =>
      have hu := weights (e i) (e j) (e.injective.ne hij)
      change p (e i) (e j) = none at hh
      rw [hh] at hu
      exact (hm hu).elim
    | some b => simp only [h, (hedge i j hij b hh).2]
  · intro i a ha
    have hout j : D.live j ≠ a := fun hh => ha ⟨j,hh⟩
    have hu := weights (D.live i) a (hout i)
    cases hh : p (D.live i) a with
    | none =>
      rw [hh] at hu
      change signValue _ * M (D.live i) a * h i a ≤ 0
      rw [hu, mul_zero, zero_mul]
    | some b =>
      rw [hh] at hu
      apply boundary_nonpos (b := b) hu
      rcases hboundary i a hout b hh with rfl | rfl | H
      · simp only [h, tripleDet_self_left, mul_zero, le_refl]
      · simp only [h, tripleDet_self_right, mul_zero, le_refl]
      · exact (known _ _ _ _ H).le
  · intro i
    rcases hparent i with ⟨a,ha,b,he,ht⟩ | ⟨j,hj,he⟩
    · left
      have hu := weights (D.live i) a (ha i)
      rw [he] at hu
      exact ⟨a, fun ⟨j,hj⟩ => ha j hj, boundary_neg hu (known _ _ _ _ ht)⟩
    · right
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp he
      have hu := weights (D.live j) (D.live i) (hinj.ne hj.ne)
      rw [hb, (hedge j i hj.ne b hb).1] at hu
      exact ⟨j,hj,switch_off hu⟩
  · simpa only [Fintype.card_fin, LinearMap.finrank_range_of_inj spans, Space, finrank_euclideanSpace]
      using hdim

end LinePackings.Certificates
