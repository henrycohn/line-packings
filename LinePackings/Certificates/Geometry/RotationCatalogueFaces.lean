module

public import LinePackings.Certificates.Geometry.RotationDiskFaces
public import LinePackings.Certificates.Geometry.RotationDartCheck

/-! # The lifted dart cycles of a signed catalogue rotation -/

@[expose] public section
namespace LinePackings.Census
open PackedDisk

/-- Directed edges of both sheets of the stored spherical face words. -/
def CatalogueRotation.dartFaces {N : ℕ} (e : CatalogueRotation N) : List (List ℕ) :=
  e.faces.map fun f => faceDarts (fun i : Fin f.length => (f.get i).val)

theorem CatalogueRotation.dartFaces_words {N : ℕ} (hn : N ≤ 12) (e : CatalogueRotation N) :
    e.dartFaces.all (fun f => e.faces.any (fun w =>
      decide ((f.map LinePackings.Certificates.Map.tailLabel).IsRotated (w.map Fin.val)))) = true := by
  apply List.all_eq_true.mpr
  intro f hf
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hf
  apply List.any_eq_true.mpr
  refine ⟨w,hw,decide_eq_true ?_⟩
  rw [faceDarts_tailLabels (fun i => (w.get i).isLt.trans_le (by omega))]
  have he : List.ofFn (fun i : Fin w.length => (w.get i).val) = w.map Fin.val :=
    List.ofFn_getElem_eq_map w Fin.val
  rw [he]

theorem PackedDartsAgree.rev_closed {N t : ℕ} {e : CatalogueRotation N}
    (h : PackedDartsAgree N t e) {d : ℕ} (hd : LinePackings.Certificates.Map.Dart t d) :
    LinePackings.Certificates.Map.Dart t (LinePackings.Certificates.Map.rev d) := by
  let i : Fin N := ⟨d / 24,(h.ends _ hd).1.trans_le (h.order ▸ h.fits)⟩
  let j : Fin N := ⟨LinePackings.Certificates.Map.hd d,(h.ends _ hd).2.trans_le (h.order ▸ h.fits)⟩
  let b := decide (d % 2 = 1)
  have hb : b.toNat = d % 2 := by
    by_cases hz : d%2=1
    · simp [b,hz]
    · simp [b,hz]; omega
  have symm : e.pattern j i = e.pattern i j := by
    unfold CatalogueRotation.pattern
    rw [show orderedPair j.val i.val = orderedPair i.val j.val from
      Prod.ext (min_comm ..) (max_comm ..)]
  have hh := (h.dart_iff j i b).mpr (symm.trans (h.pattern hd))
  change LinePackings.Certificates.Map.Dart t (24*j.val+2*i.val+d%2)
  rwa [← hb]

end LinePackings.Census
