module

public import LinePackings.Certificates.Geometry.PackedSectors
public import LinePackings.Geometry.Peeling.SelectedRotationPacking
public import LinePackings.Certificates.Map.AngleStatement
import LinePackings.Certificates.Map.Sound

/-! # The angle belonging to a packed dart

At the positive lift of its tail, the dart and its successor identify two
neighbors. A vertex row compares these triples with the entire cyclic star.
Its soundness uses the angle sum of the original spherical packing.
-/

@[expose] public section
namespace LinePackings.Certificates.PackedCorners
open LinePackings.Certificates.Map Census InnerProductGeometry

structure Corner (N : ℕ) where
  center : Fin (2*N)
  left : Fin (2*N)
  right : Fin (2*N)
  deriving DecidableEq

noncomputable def corner {N : ℕ} (hN : 0 < N) (t d : ℕ) : Corner N :=
  ⟨packedLabel hN (2*(d/24)), packedLabel hN (d%24), packedLabel hN (nxt t d % 24)⟩

noncomputable def Corner.angle {N : ℕ} (X : Configuration 3 N) (c : ℝ) (a : Corner N) : ℝ :=
  rotationCornerAngle X c a.center a.left a.right / Real.pi

def sectorCorners {N : ℕ} (r : RotationSector N) : List (Corner N) :=
  List.ofFn fun i => ⟨r.center, r.neighbors.get i, r.neighbors.get (finRotate r.neighbors.length i)⟩

noncomputable def vertexOk {N : ℕ} (hN : 0 < N) (t : ℕ) (e : CatalogueRotation N) (v : ℕ) : Bool :=
  let ds := dartsAtList t v
  match ds.head? with
  | none => true
  | some a =>
    let row := packedSector hN t a 1
    decide (row.Valid e) && decide ((ds.map (corner hN t)).Perm (sectorCorners row))

noncomputable def verticesOk {N : ℕ} (hN : 0 < N) (t : ℕ) (e : CatalogueRotation N) : Bool :=
  (List.range 12).all (vertexOk hN t e)

private theorem vertexRow {N t v : ℕ} {hN : 0 < N} {entry : CatalogueRotation N}
    (h : verticesOk hN t entry = true) (hd : ∃ a, Dart t a ∧ a/24 = v) :
    ∃ row : RotationSector N, row.Valid entry ∧
      ((dartsAtList t v).map (corner hN t)).Perm (sectorCorners row) := by
  obtain ⟨a,ha,hv⟩ := hd
  have hv' : v < 12 := by have hsmall := (dart_iff.mp ha).1; omega
  have hcheck := List.all_eq_true.mp h v (List.mem_range.mpr hv')
  cases hh : (dartsAtList t v).head? with
  | none =>
    have hmem := ((dartsAtList_correct t v).2 a).mpr ⟨ha,hv⟩
    rw [List.head?_eq_none_iff.mp hh] at hmem
    exact False.elim (List.not_mem_nil hmem)
  | some first =>
    exact ⟨packedSector hN t first 1, by
      simpa only [vertexOk, hh, Bool.and_eq_true, decide_eq_true_eq] using hcheck⟩

/-- The `AngleSat.vertex` row for every complete ordering of the darts at a
vertex, evaluated on the packing and its checked signed relabelling. -/
theorem vertex {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {entry : CatalogueRotation N}
    (hm : w.Matches entry s.walk.length s.leaf.state) (hc : 0 < coherence s.packing.val)
    {hN : 0 < N} (h : verticesOk hN t entry = true) (v : ℕ) (l : List ℕ) (hne : l ≠ [])
    (hsimple : l.Nodup) (hdarts : ∀ d, d ∈ l ↔ Dart t d ∧ d / 24 = v) :
    angSum ((Corner.angle (s.inRotation w) (coherence s.packing.val)) ∘ corner hN t) l = 2 := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hne
  obtain ⟨row,good,rows⟩ := vertexRow h ⟨a,(hdarts a).mp ha⟩
  have perm : l.Perm (dartsAtList t v) :=
    (List.perm_ext_iff_of_nodup hsimple (dartsAtList_correct t v).1).mpr
      (fun d => (hdarts d).trans ((dartsAtList_correct t v).2 d).symm)
  have hp := ((perm.map (corner hN t)).trans rows).map
    (Corner.angle (s.inRotation w) (coherence s.packing.val))
  have hs := s.leaf.rotation_sector_angle_sum hc s.stars hm row good
  calc
    _ = ((sectorCorners row).map (Corner.angle (s.inRotation w) (coherence s.packing.val))).sum := by
          simpa only [angSum, List.map_map] using hp.sum_eq
    _ = (∑ i : Fin row.neighbors.length, rotationCornerAngle (s.inRotation w) (coherence s.packing.val)
          row.center (row.neighbors.get i) (row.neighbors.get (finRotate row.neighbors.length i))) / Real.pi := by
          simp only [sectorCorners, List.map_ofFn, List.sum_ofFn, Function.comp_apply, Corner.angle,
            Finset.sum_div]
    _ = 2 := (congrArg (· / Real.pi) hs).trans (mul_div_cancel_right₀ _ Real.pi_ne_zero)

private theorem tangent_angle_bounds {p a b : Space 3} (h : tripleDet p a b ≠ 0) :
    0 < InnerProductGeometry.angle a b ∧ InnerProductGeometry.angle a b < Real.pi := by
  constructor
  · refine (angle_nonneg _ _).lt_of_ne fun he => ?_
    obtain ⟨_,r,_,rfl⟩ := angle_eq_zero_iff.mp he.symm
    exact h (by rw [tripleDet_smul_right,tripleDet_self_right,mul_zero])
  · refine (angle_le_pi _ _).lt_of_ne fun he => ?_
    obtain ⟨_,r,_,rfl⟩ := angle_eq_pi_iff.mp he
    exact h (by rw [tripleDet_smul_right,tripleDet_self_right,mul_zero])

/-- Every corner of a complete cyclic star is strictly between zero and π. -/
theorem strict {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {entry : CatalogueRotation N}
    (hm : w.Matches entry s.walk.length s.leaf.state) (hc : 0 < coherence s.packing.val)
    {hN : 0 < N} (h : verticesOk hN t entry = true) {d : ℕ} (hd : Dart t d) :
    let x := (corner hN t d).angle (s.inRotation w) (coherence s.packing.val)
    0 < x ∧ x < 1 := by
  obtain ⟨row,good,rows⟩ := vertexRow h ⟨d,hd,rfl⟩
  have hmem := List.mem_map_of_mem (f := corner hN t) (((dartsAtList_correct t (d/24)).2 d).mpr ⟨hd,rfl⟩)
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp (rows.mem_iff.mp hmem)
  let n := row.neighbors.length
  obtain ⟨ρ,_,hρ,_,_⟩ := exists_positive_contact_rotation s.packing hc s.stars
  obtain ⟨e,he,horder⟩ := exists_catalogue_sector_cycle s.leaf hc s.stars ρ hρ hm row good
  let A (i j : Fin n) := InnerProductGeometry.angle (contactTangent s.packing (e i).val)
    (contactTangent s.packing (e j).val)
  have hf {i j : Fin n} (hρij : ρ (e i).val = (e j).val) : 0 < A i j ∧ A i j < Real.pi :=
    tangent_angle_bounds ((hρ _ _).mp hρij).2.1.ne'
  have hb : 0 < A i (finRotate n i) ∧ A i (finRotate n i) < Real.pi := by
    rcases horder with h' | h'
    · exact hf (h' i)
    · have hs : A (finRotate n i) i = A i (finRotate n i) := InnerProductGeometry.angle_comm _ _
      rw [← hs]
      exact hf (h' i)
  have turn : rotationCornerAngle (s.inRotation w) (coherence s.packing.val) row.center
      (row.neighbors.get i) (row.neighbors.get (finRotate n i)) = A i (finRotate n i) := by
    simp only [A,contactTangent,InnerProductGeometry.angle_normalize_left,
      InnerProductGeometry.angle_normalize_right,contactTangentVector,
      he,(e i).property,(e (finRotate n i)).property,Function.comp_apply,s.leaf.liftedPoint_rotationLift,
      rotationCornerAngle]
    rfl
  change 0 < (corner hN t d).angle _ _ ∧ (corner hN t d).angle _ _ < 1
  rw [← hi]
  exact ⟨div_pos (turn ▸ hb.1) Real.pi_pos, (div_lt_one Real.pi_pos).mpr (turn ▸ hb.2)⟩

end LinePackings.Certificates.PackedCorners
