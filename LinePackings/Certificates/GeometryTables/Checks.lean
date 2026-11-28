module

public import LinePackings.Certificates.GeometryTables.Oriented
public import LinePackings.Certificates.Angles.CheckSound
public import LinePackings.Certificates.Angles.VertexCheckSound

/-! # Finite geometry checks on a decoded signed rotation

The geometry of each numerical rule determines which checks it consumes.
The face and dart comparison is shared. Only an oriented rule requests a
tree of adjacent faces, and only an angle rule checks its local corners.
-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables

open Census Census.PackedDisk

noncomputable def extra {N : ℕ} (hN : 0 < N) (t : ℕ) (e : CatalogueRotation N) : Need → Bool
  | .rotation => true
  | .sectors => packedSectorsCheck hN t e
  | .oriented => packedSectorsCheck hN t e && e.checkFaceConnectivity e.directedJoinTree
  | .angles => PackedCorners.verticesOk hN t e && PackedCorners.checkFaceStarts hN t e e.dartFaces

theorem fastEntry_sound {N t : ℕ} (hN : 0 < N) {e : CatalogueRotation N} {need : Need}
    (hp : fastEntry t e need = true) :
    checkRotation N t e = true ∧ extra hN t e need = true := by
  obtain ⟨hb,hx⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨rot,hw⟩ := rotation_of_fast_base hb
  refine ⟨rot,?_⟩
  cases need with
  | rotation => rfl
  | sectors => exact sectors_of_fast_extra hN rot hw hx
  | oriented => exact oriented_of_fast_extra hN rot hw hx
  | angles =>
    obtain ⟨hdarts,ho⟩ := checkRotation_sound rot
    obtain ⟨hcy,hs⟩ := Bool.and_eq_true_iff.mp hx
    exact Bool.and_eq_true_iff.mpr ⟨PackedCorners.verticesOk_of_cycles hN hw hdarts ho hcy,
      PackedCorners.checkFaceStarts_of_kernel hdarts ho hs⟩

/-- These checks concern the same original word and the same decoded rotation. -/
theorem decode_checked {N t : ℕ} {hN : 0 < N} {need : Need}
    (h : checkCode hN t need.code = true) :
    ∃ e, decodeRotation? N t = some e ∧ checkRotation N t e = true ∧ extra hN t e need = true := by
  have hc : rowCheck N t need = true := by cases need <;> exact h
  cases he : decodeRotation? N t with
  | none => simp only [rowCheck, he, Option.any_none, Bool.false_eq_true] at hc
  | some e =>
    have hp : fastEntry t e need = true := by simpa only [rowCheck, he, Option.any_some] using hc
    exact ⟨e, rfl, fastEntry_sound hN hp⟩

/-- Convert a short arithmetic audit of a rule's actual index list into the
geometric facts for every one of its rows. -/
theorem decoded_of_indices {N : ℕ} {hN : 0 < N} {tab : List ℕ} {mode : ℕ → ℕ} {size : ℕ}
    (whole : Between (fun i => checkCode hN (entry tab i) (mode i)) 0 size)
    {ids : List ℕ} {need : Need}
    (routing : ids.all (fun i => decide (i < size) && mode i == need.code) = true)
    {i : ℕ} (hi : i ∈ ids) :
    ∃ e, decodeRotation? N (entry tab i) = some e ∧ checkRotation N (entry tab i) e = true ∧
      extra hN (entry tab i) e need = true := by
  obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp routing i hi)
  exact decode_checked ((beq_iff_eq.mp hc) ▸ whole i (Nat.zero_le _) (of_decide_eq_true hs))

end LinePackings.Certificates.GeometryTables
