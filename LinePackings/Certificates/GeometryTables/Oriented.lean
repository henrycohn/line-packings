module

public import LinePackings.Certificates.GeometryTables.Kernel
public import LinePackings.Certificates.GeometryTables.DartMask
public import LinePackings.Certificates.Geometry.RotationFaceCounts
public import LinePackings.Certificates.Geometry.PackedSectorsFast

/-! # Decoding the face cycles and sector checks needed by orientation rules -/

public section
namespace LinePackings.Certificates.GeometryTables
open Census Census.PackedDisk LinePackings.Certificates.Map

theorem rotation_of_fast_base {N t : ℕ} {e : CatalogueRotation N}
    (h : DartMask.check N t e && checkFaceOrbitsFast t e.dartFaces = true) :
    checkRotation N t e = true ∧ N ≤ 12 := by
  obtain ⟨hd,hf⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨checkRotation_of_orbits (DartMask.agrees hd) (checkFaceOrbits_of_fastCheck hf),DartMask.width hd⟩

theorem sectors_of_fast_extra {N t : ℕ} (hn : 0 < N) {e : CatalogueRotation N}
    (rot : checkRotation N t e = true) (hw : N ≤ 12) (h : sectorCyclesCheck t = true) :
    packedSectorsCheck hn t e = true :=
  packedSectorsCheck_of_cycles hn hw (checkRotation_sound rot).1 (checkRotation_sound rot).2 h

theorem oriented_of_fast_extra {N t : ℕ} (hn : 0 < N) {e : CatalogueRotation N}
    (rot : checkRotation N t e = true) (hw : N ≤ 12) (h : fastExtra t e e.dartFaces .oriented = true) :
    packedSectorsCheck hn t e && e.checkFaceConnectivity e.directedJoinTree = true := by
  obtain ⟨hcy,hj⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨sectors_of_fast_extra hn rot hw hcy,hj⟩

theorem decode_oriented {N t : ℕ} {hn : 0 < N} (h : checkCode hn t Need.oriented.code = true) :
    ∃ e, decodeRotation? N t = some e ∧ checkRotation N t e = true ∧
      (packedSectorsCheck hn t e && e.checkFaceConnectivity e.directedJoinTree) = true := by
  change (decodeRotation? N t).any (fun e => fastEntry t e .oriented) = true at h
  cases he : decodeRotation? N t with
  | none => simp only [he,Option.any_none,Bool.false_eq_true] at h
  | some e =>
    have hf : fastEntry t e .oriented = true := by simpa only [he,Option.any_some] using h
    obtain ⟨hb,hx⟩ := Bool.and_eq_true_iff.mp hf
    obtain ⟨rot,hw⟩ := rotation_of_fast_base hb
    exact ⟨e,rfl,rot,oriented_of_fast_extra hn rot hw hx⟩

end LinePackings.Certificates.GeometryTables
