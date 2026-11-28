module

public import LinePackings.Certificates.Map.GramStatement
public import LinePackings.Certificates.Geometry.PackedSectorsKernel
import LinePackings.Certificates.Map.Sound
public import LinePackings.Geometry.Peeling.BoundedCatalogueSectors

/-! # Cyclic stars of packed rotation tables

For each signed dart, the finite check starts at that dart, lists the
neighbors in successor order, and checks the row against the ordered faces
of the matched catalogue rotation. The same row works for every sector
starting at that dart.
-/

@[expose] public section
namespace LinePackings.Certificates.Map

theorem dartsAtList_correct (t v : ℕ) : DartsAt t v (dartsAtList t v) := by
  constructor
  · exact List.Nodup.filter _ (List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h))
  · intro d
    simp only [dartsAtList, List.mem_filter, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, ha⟩
      exact ⟨ha, by omega⟩
    · rintro ⟨ha, hv⟩
      exact ⟨⟨d % 24, Nat.mod_lt _ (by decide), by omega⟩, ha⟩

theorem DartsAt.length_eq {t v : ℕ} {l : List ℕ} (h : DartsAt t v l) :
    l.length = (dartsAtList t v).length := by
  have r := dartsAtList_correct t v
  exact ((List.perm_ext_iff_of_nodup h.1 r.1).mpr (fun d => (h.2 d).trans (r.2 d).symm)).length_eq

end LinePackings.Certificates.Map

namespace LinePackings.Certificates
open LinePackings.Certificates.Map Census

noncomputable def packedSector {N : ℕ} (hN : 0 < N) (t a m : ℕ) : RotationSector N :=
  ⟨packedLabel hN (2*(a/24)), (List.range (dartsAtList t (a/24)).length).map
    (fun i => packedLabel hN (nxtK t i a % 24)), m⟩

noncomputable def packedSectorsCheck {N : ℕ} (hN : 0 < N) (t : ℕ) (e : CatalogueRotation N) :
    Bool :=
  (List.range 288).all fun a => !dartB t a ||
    ((List.range (dartsAtList t (a/24)).length).all (fun i => decide (hd (nxtK t i a) < N)) &&
      decide ((packedSector hN t a 1).Valid e))

theorem packedSector_length {N} (hN : 0 < N) (t a m : ℕ) :
    (packedSector hN t a m).neighbors.length = (dartsAtList t (a/24)).length := by
  simp only [packedSector, List.length_map, List.length_range]

theorem packed_sector_valid {N t a m : ℕ} {hN : 0 < N} {e : CatalogueRotation N}
    (rows : packedSectorsCheck hN t e = true) (ha : Dart t a)
    (hm : 0 < m) (hlt : m < (dartsAtList t (a/24)).length) :
    (packedSector hN t a m).Valid e ∧
      ∀ i < (dartsAtList t (a/24)).length, hd (nxtK t i a) < N := by
  have ok := List.all_eq_true.mp rows a (List.mem_range.mpr (dart_iff.mp ha).1)
  change dartB t a = true at ha
  simp only [ha, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨ranges, good⟩ := ok
  obtain ⟨small, large, _, _, simple, allDarts, links⟩ := good
  exact ⟨⟨small, large, hm, (packedSector_length hN t a m).symm ▸ hlt, simple, allDarts, links⟩,
    fun i hi => of_decide_eq_true (List.all_eq_true.mp ranges _ (List.mem_range.mpr hi))⟩

theorem packedSector_vertex {N} (hN : 0 < N) (t a m i : ℕ)
    (hi : i < (packedSector hN t a m).neighbors.length) (h : hd (nxtK t i a) < N) :
    decodeRotationVertex ((packedSector hN t a m).neighbors.get ⟨i, hi⟩) =
      (⟨hd (nxtK t i a),h⟩, decide (nxtK t i a % 2 = 1)) := by
  have hb : nxtK t i a % 24 < 2*N := by change nxtK t i a % 24 / 2 < N at h; omega
  have herr : nxtK t i a % 24 % 2 = nxtK t i a % 2 := by omega
  simp only [packedSector, List.get_eq_getElem, List.getElem_map, List.getElem_range,
    decodeRotationVertex, packedLabel, Fin.val_mk, Nat.mod_eq_of_lt hb, herr]
  rfl

end LinePackings.Certificates
