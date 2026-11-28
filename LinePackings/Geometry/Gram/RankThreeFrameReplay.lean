module

public import LinePackings.Geometry.Gram.RankThreeAngleReplay
public import LinePackings.Geometry.Frames.EnclosedFrame

/-! # Closing scalar branches by an enclosed candidate frame -/

@[expose] public section
namespace LinePackings.RankThreeGram
open Census ScaledIntervals
variable {N M cap : ℕ}

def asBox (b : ScaledIntervals.Bounds) (g : Grid N) : GramCertificates.Box N :=
  ⟨interval b,fun i j => interval g[i.val][j.val]⟩

structure FrameProof (N : ℕ) extends RotationProof N where
  cuts : List (AngleCut N)
  placements : List (Bool × FrameRelabel N)

def FrameProof.finish (check : Bool → FrameRelabel N → GramCertificates.Box N → Bool) (p : FrameProof N)
    (b : ScaledIntervals.Bounds) (g : Grid N) : Bool :=
  p.placements.any fun t => check t.1 t.2 (asBox b g)

def FrameProof.Valid (check : Bool → FrameRelabel N → GramCertificates.Box N → Bool)
    (p : FrameProof N) (e : CatalogueRotation N) (b : ScaledIntervals.Bounds) : Prop :=
  (∀ i j : Fin N, e.pattern i j = PackedGram.pattern p.edges i j) ∧
  e.checkFaceConnectivity p.joins = true ∧ SidesValid e p.sides ∧
  (∀ a ∈ p.cuts, a.Valid e) ∧
  p.tree.withAngles (PackedGram.pattern p.edges) (encodedSigns p.sides) p.cuts (p.finish check) b = true

instance FrameProof.decidableValid (check : Bool → FrameRelabel N → GramCertificates.Box N → Bool)
    (p : FrameProof N) (e : CatalogueRotation N) (b : ScaledIntervals.Bounds) : Decidable (p.Valid check e b) := by
  unfold FrameProof.Valid
  infer_instance

theorem FrameProof.impossible {r : ℝ} {K : Set (Configuration 3 N)} (s : SelectedPeeling N cap r K)
    {w : RotationWitness N} {e : CatalogueRotation N} (hm : w.Matches e s.walk.length s.leaf.state)
    {b : ScaledIntervals.Bounds} (hb : Contains b (coherence s.packing.val)) (hp : 0 < coherence s.packing.val)
    {check : Bool → FrameRelabel N → GramCertificates.Box N → Bool} {p : FrameProof N} (hv : p.Valid check e b)
    (hfinish : ∀ f l G, Congruent s.packing.val (s.inRotation w) →
      G.Mem (s.inRotation w) (coherence (s.inRotation w)) → check f l G = true → False) : False := by
  obtain ⟨he,hjoin,hv,hcuts,hcheck⟩ := hv
  obtain ⟨neg,hs⟩ := s.leaf.exists_rotation_face_sides hp s.stars hm hjoin
  apply p.tree.false_of_withAngles s hm (funext (fun i => funext (he i)))
    (encoded_signs_correct hs hv) hcuts _ hb hcheck
  intro I g hI hg hleaf
  obtain ⟨t,_,ht⟩ := List.any_eq_true.mp hleaf
  have hcong : Congruent s.packing.val (s.inRotation w) := s.leaf.congruent.trans
    ((congruent_reindex _ _).trans (congruent_signs _ _ (fun i => signValue_unit (w.switches i))))
  exact hfinish t.1 t.2 (asBox I g) hcong ⟨hcong.coherence_eq ▸ hI,hg⟩ ht

structure CheckedFrameProof {N M : ℕ} (entry : Fin M → CatalogueRotation N)
    (check : Bool → FrameRelabel N → GramCertificates.Box N → Bool) (b : ScaledIntervals.Bounds) where
  index : Fin M
  proof : FrameProof N
  valid : proof.Valid check (entry index) b

theorem impossible_of_mem_frames {entry : Fin M → CatalogueRotation N}
    {check : Bool → FrameRelabel N → GramCertificates.Box N → Bool} {b : ScaledIntervals.Bounds}
    (rows : List (CheckedFrameProof entry check b)) {i : Fin M} (hi : i.val ∈ rows.map (fun row => row.index.val))
    {r : ℝ} {K : Set (Configuration 3 N)} (s : SelectedPeeling N cap r K) {w : RotationWitness N}
    (hm : w.Matches (entry i) s.walk.length s.leaf.state) (hb : Contains b (coherence s.packing.val))
    (hp : 0 < coherence s.packing.val)
    (hfinish : ∀ f l G, Congruent s.packing.val (s.inRotation w) →
      G.Mem (s.inRotation w) (coherence (s.inRotation w)) → check f l G = true → False) : False := by
  obtain ⟨row,_,he⟩ := List.mem_map.mp hi
  obtain rfl : row.index = i := Fin.ext he
  exact row.proof.impossible s hm hb hp row.valid hfinish

end LinePackings.RankThreeGram
