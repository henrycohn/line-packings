module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block63
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch21

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes63
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨10757, .support (SupportBatch21.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok6 (by rfl) (by rfl))⟩,
  ⟨10758, .support (SupportBatch21.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok6 (by rfl) (by rfl))⟩,
  ⟨10759, .support (SupportBatch21.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok7 (by rfl) (by rfl))⟩,
  ⟨10761, .support (SupportBatch21.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok7 (by rfl) (by rfl))⟩,
  ⟨10764, .support (SupportBatch21.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok7 (by rfl) (by rfl))⟩,
  ⟨10766, .support (SupportBatch21.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok7 (by rfl) (by rfl))⟩,
  ⟨10767, .support (SupportBatch21.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok8 (by rfl) (by rfl))⟩,
  ⟨10768, .support (SupportBatch21.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok8 (by rfl) (by rfl))⟩,
  ⟨10769, .support (SupportBatch21.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok8 (by rfl) (by rfl))⟩,
  ⟨10774, .support (SupportBatch21.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok8 (by rfl) (by rfl))⟩,
  ⟨10776, .support (SupportBatch21.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok9 (by rfl) (by rfl))⟩,
  ⟨10777, .support (SupportBatch21.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok9 (by rfl) (by rfl))⟩,
  ⟨10779, .support (SupportBatch21.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok9 (by rfl) (by rfl))⟩,
  ⟨10782, .support (SupportBatch21.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok9 (by rfl) (by rfl))⟩,
  ⟨10783, .support (SupportBatch21.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok10 (by rfl) (by rfl))⟩,
  ⟨10784, .support (SupportBatch21.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok10 (by rfl) (by rfl))⟩,
  ⟨10785, .support (SupportBatch21.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok10 (by rfl) (by rfl))⟩,
  ⟨10786, .support (SupportBatch21.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok10 (by rfl) (by rfl))⟩,
  ⟨10787, .support (SupportBatch21.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok11 (by rfl) (by rfl))⟩,
  ⟨10788, .support (SupportBatch21.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok11 (by rfl) (by rfl))⟩,
  ⟨10791, .support (SupportBatch21.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok11 (by rfl) (by rfl))⟩,
  ⟨10796, .support (SupportBatch21.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok11 (by rfl) (by rfl))⟩,
  ⟨10797, .support (SupportBatch21.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok12 (by rfl) (by rfl))⟩,
  ⟨10801, .support (SupportBatch21.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok12 (by rfl) (by rfl))⟩,
  ⟨10803, .support (SupportBatch21.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok12 (by rfl) (by rfl))⟩,
  ⟨10805, .support (SupportBatch21.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok12 (by rfl) (by rfl))⟩,
  ⟨10809, .positive (stress1Chunk_sound StressBatch1.ok9 10809 (by decide))⟩,
  ⟨10810, .support (SupportBatch21.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok13 (by rfl) (by rfl))⟩,
  ⟨10811, .support (SupportBatch21.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok13 (by rfl) (by rfl))⟩,
  ⟨10812, .support (SupportBatch21.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok13 (by rfl) (by rfl))⟩,
  ⟨10813, .support (SupportBatch21.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok13 (by rfl) (by rfl))⟩,
  ⟨10814, .support (SupportBatch21.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok14 (by rfl) (by rfl))⟩,
  ⟨10815, .support (SupportBatch21.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok14 (by rfl) (by rfl))⟩,
  ⟨10816, .support (SupportBatch21.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok14 (by rfl) (by rfl))⟩,
  ⟨10817, .support (SupportBatch21.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok14 (by rfl) (by rfl))⟩,
  ⟨10818, .support (SupportBatch21.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok15 (by rfl) (by rfl))⟩,
  ⟨10819, .support (SupportBatch21.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok15 (by rfl) (by rfl))⟩,
  ⟨10820, .support (SupportBatch21.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok15 (by rfl) (by rfl))⟩,
  ⟨10821, .support (SupportBatch21.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok15 (by rfl) (by rfl))⟩,
  ⟨10822, .support (SupportBatch21.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok16 (by rfl) (by rfl))⟩,
  ⟨10823, .support (SupportBatch21.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok16 (by rfl) (by rfl))⟩,
  ⟨10824, .support (SupportBatch21.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok16 (by rfl) (by rfl))⟩,
  ⟨10825, .support (SupportBatch21.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok16 (by rfl) (by rfl))⟩,
  ⟨10826, .support (SupportBatch21.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok17 (by rfl) (by rfl))⟩,
  ⟨10827, .support (SupportBatch21.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok17 (by rfl) (by rfl))⟩,
  ⟨10828, .support (SupportBatch21.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok17 (by rfl) (by rfl))⟩,
  ⟨10829, .support (SupportBatch21.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok17 (by rfl) (by rfl))⟩,
  ⟨10830, .support (SupportBatch21.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch21.ok18 (by rfl) (by rfl))⟩,
  ⟨10831, .support (SupportBatch21.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch21.ok18 (by rfl) (by rfl))⟩,
  ⟨10832, .support (SupportBatch21.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch21.ok18 (by rfl) (by rfl))⟩,
  ⟨10833, .support (SupportBatch21.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch21.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block63.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block63.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes63
