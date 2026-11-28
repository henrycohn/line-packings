module

public import LinePackings.Geometry.Gram.RankThreeChecker
public import LinePackings.Geometry.RotationSideSigns
public import LinePackings.Geometry.Peeling.SelectedRotationPacking

/-! # Checking the determinant signs of a rank-three program on the selected rotation -/

@[expose] public section
namespace LinePackings.RankThreeGram
open Census RotationSigns

/-- One word per unordered triple. Its proposed directed face side is
checked at every ordered triple for which a sign is used. -/
def slot {N : ℕ} (table : ℕ) (a b c : Fin N) : ℕ :=
  if a = b ∨ b = c ∨ a = c then 0 else
    let lo := min a.val (min b.val c.val)
    let hi := max a.val (max b.val c.val)
    let mid := a.val+b.val+c.val-lo-hi
    let k := hi*(hi-1)*(hi-2)/6 + mid*(mid-1)/2 + lo
    (table >>> (22*k)) % 4194304

def encodedSigns {N : ℕ} (table : ℕ) : Signs N := fun a b c =>
  let code := slot table a b c
  if code = 0 then none else some (((code-1).testBit 20).xor
    (((decide (b < a)).xor (decide (c < a))).xor (decide (c < b))))

def readSide (N w : ℕ) : Option (Side N) := do
  let a ← PackedGram.label? (2*N) ((w >>> 5) % 32)
  let b ← PackedGram.label? (2*N) ((w >>> 10) % 32)
  let c ← PackedGram.label? (2*N) ((w >>> 15) % 32)
  return ⟨w % 32,a,b,c⟩

def validSideAt {N : ℕ} (entry : CatalogueRotation N) (table : ℕ) (a b c : Fin N) : Bool :=
  match encodedSigns table a b c with
  | none => true
  | some bit => (readSide N (slot table a b c - 1)).any
      (fun f => decide (f.Certifies entry (a,b,c) bit))

def SidesValid {N : ℕ} (entry : CatalogueRotation N) (table : ℕ) : Prop :=
  ∀ a b c : Fin N, validSideAt entry table a b c = true

instance decidableSidesValid {N : ℕ} (e : CatalogueRotation N) (t : ℕ) : Decidable (SidesValid e t) := by
  unfold SidesValid
  infer_instance

theorem encoded_signs_correct {N : ℕ} {entry : CatalogueRotation N} {X : Configuration 3 N}
    {overall : Bool} {table : ℕ} (hsides : OrientedRotationSides X entry overall) (ht : SidesValid entry table) :
    CorrectSigns (encodedSigns table) X := by
  have one (a b c : Fin N) (s : Bool) (h : encodedSigns table a b c = some s) :
      DetSign (overall.xor s) (tripleDet (X a) (X b) (X c)) := by
    have hv := ht a b c
    unfold validSideAt at hv
    rw [h] at hv
    cases he : readSide N (slot table a b c - 1) with
    | none => simp only [he,Option.any_none,Bool.false_eq_true] at hv
    | some f =>
      have hf : f.Certifies entry (a,b,c) s :=
        of_decide_eq_true (by simpa only [he,Option.any_some] using hv)
      exact f.sign (t := (a,b,c)) hsides hf
  intro p q i j
  cases h : encodedSigns table p q i with
  | none => simp [productSign,h,SignAllows]
  | some a =>
    cases k : encodedSigns table p q j with
    | none => simp [productSign,h,k,SignAllows]
    | some b =>
      have ha := one p q i a h
      have hb := one p q j b k
      cases overall <;> cases a <;> cases b <;>
        simp only [productSign,h,k,
          Bool.xor_false,Bool.xor_true,Bool.not_false,Bool.not_true,SignAllows,DetSign] at ha hb ⊢ <;>
        first | exact mul_nonneg ha hb | exact mul_nonneg_of_nonpos_of_nonpos ha hb |
          exact mul_nonpos_of_nonneg_of_nonpos ha hb | exact mul_nonpos_of_nonpos_of_nonneg ha hb

structure RotationProof (N : ℕ) where
  edges : ℕ
  sides : ℕ
  joins : List (RotationFaceJoin N)
  tree : CoherenceTree N

def RotationProof.Valid {N : ℕ} (proof : RotationProof N) (e : CatalogueRotation N)
    (b : ScaledIntervals.Bounds) : Prop :=
  (∀ i j : Fin N, e.pattern i j = PackedGram.pattern proof.edges i j) ∧
  e.checkFaceConnectivity proof.joins = true ∧ SidesValid e proof.sides ∧
  proof.tree.check (PackedGram.pattern proof.edges) (encodedSigns proof.sides) b = true

instance RotationProof.decidableValid {N : ℕ} (proof : RotationProof N) (e : CatalogueRotation N) (b : ScaledIntervals.Bounds) :
    Decidable (proof.Valid e b) := by unfold RotationProof.Valid; infer_instance

theorem RotationProof.impossible {N cap : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (proof : RotationProof N) {b : ScaledIntervals.Bounds}
    (hc : Contains b (coherence s.packing.val)) (hpos : 0 < coherence s.packing.val)
    (hv : proof.Valid e b) : False := by
  obtain ⟨hedges,hjoins,ht,hcheck⟩ := hv
  obtain ⟨neg,hs⟩ := s.leaf.exists_rotation_face_sides hpos s.stars hm hjoins
  obtain ⟨hu,hco,hr,_⟩ := s.rotation_facts hm
  have hreal : RealizesSignedGraph (s.inRotation w) (coherence (s.inRotation w))
      (PackedGram.pattern proof.edges) := (funext (fun i => funext (hedges i))) ▸ hr
  exact proof.tree.impossible hu.1 hreal (encoded_signs_correct hs ht) (hco ▸ hc) hcheck

structure CheckedRotation {N M : ℕ} (entry : Fin M → CatalogueRotation N) (bounds : ScaledIntervals.Bounds) where
  index : Fin M
  proof : RotationProof N
  valid : proof.Valid (entry index) bounds

theorem impossible_of_mem {N M cap : ℕ} {entry : Fin M → CatalogueRotation N}
    {b : ScaledIntervals.Bounds} (rows : List (CheckedRotation entry b)) {i : Fin M}
    (hi : i.val ∈ rows.map (fun row => row.index.val))
    {r : ℝ} {K : Set (Configuration 3 N)} (s : SelectedPeeling N cap r K)
    {w : RotationWitness N} (hm : w.Matches (entry i) s.walk.length s.leaf.state)
    (hc : Contains b (coherence s.packing.val)) (hp : 0 < coherence s.packing.val) : False := by
  obtain ⟨row,_,he⟩ := List.mem_map.mp hi
  obtain rfl : row.index = i := Fin.ext he
  exact row.proof.impossible s hm hc hp row.valid

end LinePackings.RankThreeGram
