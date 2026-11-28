module

public import LinePackings.Certificates.Angles.PackedCorners
public import LinePackings.Certificates.Geometry.PackedSectorsFast

/-! # One checked successor cycle supplies every angular vertex row -/

public section
namespace LinePackings.Certificates.PackedCorners
open Census LinePackings.Certificates.Map

theorem verticesOk_of_cycles {N t : ℕ} {e : CatalogueRotation N}
    (hN : 0 < N) (hwidth : N ≤ 12) (ht : PackedDartsAgree N t e)
    (ho : FaceOrbits t e.dartFaces) (hcycles : sectorCyclesCheck t = true) :
    verticesOk hN t e = true := by
  have sectors := packedSectorsCheck_of_cycles hN hwidth ht ho hcycles
  apply List.all_eq_true.mpr
  intro v _
  cases hh : (dartsAtList t v).head? with
  | none => simp only [vertexOk,hh]
  | some a =>
    obtain ⟨ha,rfl⟩ := ((dartsAtList_correct t v).2 a).mp (List.mem_of_head? hh)
    let n := (dartsAtList t (a/24)).length
    let row := packedSector hN t a 1
    obtain ⟨hlo,_,perm,close⟩ := sectorCycle_at_dart hcycles ha
    have hlen : row.neighbors.length = n := packedSector_length hN t a 1
    have valid := (packed_sector_valid sectors ha (by decide : 0 < 1)
      (lt_of_lt_of_le (by decide : 1 < 3) hlo)).1
    have keys : sectorCorners row = (List.ofFn (fun i : Fin n => nxtK t i.val a)).map (corner hN t) := by
      rw [List.map_ofFn]
      apply List.ext_getElem
      · simp only [sectorCorners,List.length_ofFn,hlen]
      · intro i hleft hright
        have hi : i < row.neighbors.length := by simpa only [sectorCorners,List.length_ofFn] using hleft
        let j : Fin row.neighbors.length := ⟨i,hi⟩
        have hi' : i < n := hi.trans_eq hlen
        have hm := perm.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨i,hi'⟩,rfl⟩)
        have hbase := (((dartsAtList_correct t (a/24)).2 _).mp hm).2
        have hnext : nxtK t (finRotate row.neighbors.length j).val a = nxt t (nxtK t i a) := by
          change _ = nxtK t (i+1) a
          rw [finRotate_val_eq_mod]
          change nxtK t ((i+1) % row.neighbors.length) a = _
          rw [hlen]
          exact nxtK_mod_of_period close (by omega)
        simp only [sectorCorners, List.getElem_ofFn, Function.comp_apply]
        change (⟨row.center, row.neighbors.get j, row.neighbors.get (finRotate _ j)⟩ : Corner N) =
          corner hN t (nxtK t i a)
        rw [packedSector_get hN j, packedSector_get hN (finRotate _ j), hnext]
        simp only [corner, hbase]
        rfl
    simp only [vertexOk, hh, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨valid, keys ▸ perm.symm.map (corner hN t)⟩

end LinePackings.Certificates.PackedCorners
