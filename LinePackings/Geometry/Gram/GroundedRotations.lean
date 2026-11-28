module

public import LinePackings.Geometry.RotationSideSigns
public import LinePackings.Geometry.Peeling.SelectedRotationPacking
public import LinePackings.Geometry.Contact.ContactCoreRestriction
public import LinePackings.Geometry.Spherical.HemisphereStresses

/-! # Sparse stress obstructions on the full active core of a rotation

Only the occupied prefix of labels enters the stress and the flex count.
The remaining lines retain their strict slacks during the improving motion.
-/

@[expose] public section

namespace LinePackings.Census

open PatternStress RotationSigns

variable {N : ℕ}

def corePattern (e : CatalogueRotation N) {n : ℕ} (hn : n ≤ N) : Pattern n :=
  fun i j => e.pattern (Fin.castLE hn i) (Fin.castLE hn j)

structure GroundedRotation (e : CatalogueRotation N) where
  k : ℕ
  fits : k+3 ≤ N
  lastEdge : ℕ
  spine : Fin (lastEdge+1) → Edge (corePattern e fits)
  ground : Grounding (k+3) k
  center : Fin (k+3)
  seed : Fin 3 → Fin (k+3)
  joins : List (RotationFaceJoin N)
  flip : Bool
  guide : Fin (k+1) → Side N

def GroundedRotation.Valid {e : CatalogueRotation N} (g : GroundedRotation e) : Prop :=
  e.order = g.k+3 ∧
  (∀ i j : Fin N, i ≠ j → (g.k+3 ≤ i.val ∨ g.k+3 ≤ j.val) → e.pattern i j = none) ∧
  SpansStress g.spine ∧ g.ground.Valid g.spine ∧ SparseCore (corePattern e g.fits) g.center g.seed ∧
  e.checkFaceConnectivity g.joins = true ∧
  ∀ i, g.ground.direct i = true → (g.guide i).Certifies e
    (Fin.castLE g.fits g.ground.pole₁, Fin.castLE g.fits g.ground.pole₂, Fin.castLE g.fits (g.ground.vertex i))
    ((g.ground.switch i).xor g.flip)

instance GroundedRotation.decidableValid {e : CatalogueRotation N} (g : GroundedRotation e) : Decidable g.Valid := by
  unfold GroundedRotation.Valid
  infer_instance

theorem GroundedRotation.impossible {cap : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) (hlo : 1/2 < coherence s.packing.val) (hhi : r ≤ 3/4)
    {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (g : GroundedRotation e) (hg : g.Valid) : False := by
  obtain ⟨_,hout,hsp,hg,hcore,hj,hguide⟩ := hg
  let X := s.inRotation w
  let f := Fin.castLE g.fits
  let Y := X ∘ f
  obtain ⟨hX, hco, hr, hs, hl⟩ := s.rotation_facts hm
  have hx0 : 0 < coherence X := (by norm_num : (0:ℝ) < 1/2).trans (hco.symm ▸ hlo)
  have slack i j (hij : i ≠ j) (ho : g.k+3 ≤ i.val ∨ g.k+3 ≤ j.val) :
      |inner ℝ (X i) (X j)| < coherence X := by
    have h := hr i j hij
    rw [hout i j hij ho] at h
    exact h
  obtain ⟨hY, hyco, hys, hyl⟩ := restrict_contact_core g.fits ⟨X,hX⟩ hx0 slack hs hl
  have hyr : RealizesSignedGraph Y (coherence Y) (corePattern e g.fits) := by
    intro i j hij
    rw [show coherence Y = coherence X from hyco]
    exact hr (f i) (f j) (fun h => hij (Fin.ext (congrArg (@Fin.val N) h)))
  obtain ⟨neg, hside⟩ := s.leaf.exists_rotation_face_sides (hco ▸ hx0) s.stars hm hj
  apply g.ground.not_local_min g.spine hsp hg (by omega) g.center g.seed hcore ⟨Y,hY⟩
    (show 1/2 < coherence Y from hyco.symm ▸ hco.symm ▸ hlo)
    (show coherence Y ≤ 3/4 from hyco.le.trans (hco.le.trans (s.competitive.trans hhi)))
    hys hyr (neg.xor g.flip) _ hyl
  intro i hi
  have hd := (g.guide i).sign hside (hguide i hi)
  change DetSign (neg.xor ((g.ground.switch i).xor g.flip))
    (tripleDet (X (f g.ground.pole₁)) (X (f g.ground.pole₂)) (X (f (g.ground.vertex i)))) at hd
  change 0 ≤ signValue (g.ground.switch i) * (signValue (neg.xor g.flip) *
    tripleDet (X (f g.ground.pole₁)) (X (f g.ground.pole₂)) (X (f (g.ground.vertex i))))
  cases neg <;> cases hf : g.flip <;> cases hv : g.ground.switch i <;>
    simpa [DetSign, signValue, hf, hv] using hd

/-- A catalogue row carries its checked geometric and finite data. -/
structure CertifiedRotation {M : ℕ} (entry : Fin M → CatalogueRotation N) where
  index : Fin M
  certificate : GroundedRotation (entry index)
  valid : certificate.Valid

theorem impossible_of_certified_rotation {M cap : ℕ} {entry : Fin M → CatalogueRotation N}
    (rows : List (CertifiedRotation entry)) {i : Fin M} (hi : i.val ∈ rows.map (fun r => r.index.val))
    {r : ℝ} {K : Set (Configuration 3 N)} (s : SelectedPeeling N cap r K)
    (hlo : 1/2 < coherence s.packing.val) (hhi : r ≤ 3/4) {w : RotationWitness N}
    (hm : w.Matches (entry i) s.walk.length s.leaf.state) : False := by
  obtain ⟨row,_,he⟩ := List.mem_map.mp hi
  obtain rfl : row.index = i := Fin.ext he
  exact row.certificate.impossible s hlo hhi hm row.valid

end LinePackings.Census
