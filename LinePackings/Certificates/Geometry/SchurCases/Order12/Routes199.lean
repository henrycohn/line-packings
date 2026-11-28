module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block199
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch43

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes199
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11775, .support (SupportBatch43.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok9 (by rfl) (by rfl))⟩,
  ⟨11776, .support (SupportBatch43.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok9 (by rfl) (by rfl))⟩,
  ⟨11777, .positive (stress1Chunk_sound StressBatch2.ok9 11777 (by decide))⟩,
  ⟨11778, .support (SupportBatch43.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok10 (by rfl) (by rfl))⟩,
  ⟨11779, .support (SupportBatch43.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok10 (by rfl) (by rfl))⟩,
  ⟨11780, .support (SupportBatch43.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok10 (by rfl) (by rfl))⟩,
  ⟨11781, .support (SupportBatch43.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok10 (by rfl) (by rfl))⟩,
  ⟨11782, .support (SupportBatch43.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok11 (by rfl) (by rfl))⟩,
  ⟨11783, .support (SupportBatch43.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok11 (by rfl) (by rfl))⟩,
  ⟨11784, .support (SupportBatch43.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok11 (by rfl) (by rfl))⟩,
  ⟨11785, .support (SupportBatch43.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok11 (by rfl) (by rfl))⟩,
  ⟨11786, .support (SupportBatch43.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok12 (by rfl) (by rfl))⟩,
  ⟨11787, .positive (stress1Chunk_sound StressBatch2.ok9 11787 (by decide))⟩,
  ⟨11788, .support (SupportBatch43.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok12 (by rfl) (by rfl))⟩,
  ⟨11789, .support (SupportBatch43.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok12 (by rfl) (by rfl))⟩,
  ⟨11792, .support (SupportBatch43.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok12 (by rfl) (by rfl))⟩,
  ⟨11793, .support (SupportBatch43.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok13 (by rfl) (by rfl))⟩,
  ⟨11794, .support (SupportBatch43.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok13 (by rfl) (by rfl))⟩,
  ⟨11795, .support (SupportBatch43.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok13 (by rfl) (by rfl))⟩,
  ⟨11796, .support (SupportBatch43.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok13 (by rfl) (by rfl))⟩,
  ⟨11797, .support (SupportBatch43.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok14 (by rfl) (by rfl))⟩,
  ⟨11798, .positive (stress1Chunk_sound StressBatch2.ok10 11798 (by decide))⟩,
  ⟨11799, .support (SupportBatch43.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok14 (by rfl) (by rfl))⟩,
  ⟨11800, .support (SupportBatch43.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok14 (by rfl) (by rfl))⟩,
  ⟨11801, .support (SupportBatch43.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok14 (by rfl) (by rfl))⟩,
  ⟨11802, .support (SupportBatch43.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok15 (by rfl) (by rfl))⟩,
  ⟨11803, .support (SupportBatch43.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok15 (by rfl) (by rfl))⟩,
  ⟨11804, .support (SupportBatch43.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok15 (by rfl) (by rfl))⟩,
  ⟨11805, .support (SupportBatch43.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok15 (by rfl) (by rfl))⟩,
  ⟨11806, .support (SupportBatch43.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok16 (by rfl) (by rfl))⟩,
  ⟨11807, .positive (stress1Chunk_sound StressBatch2.ok10 11807 (by decide))⟩,
  ⟨11808, .support (SupportBatch43.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok16 (by rfl) (by rfl))⟩,
  ⟨11809, .support (SupportBatch43.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok16 (by rfl) (by rfl))⟩,
  ⟨11810, .support (SupportBatch43.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok16 (by rfl) (by rfl))⟩,
  ⟨11811, .support (SupportBatch43.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok17 (by rfl) (by rfl))⟩,
  ⟨11812, .support (SupportBatch43.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok17 (by rfl) (by rfl))⟩,
  ⟨11813, .support (SupportBatch43.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok17 (by rfl) (by rfl))⟩,
  ⟨11814, .support (SupportBatch43.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok17 (by rfl) (by rfl))⟩,
  ⟨11815, .support (SupportBatch43.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok18 (by rfl) (by rfl))⟩,
  ⟨11816, .positive (stress1Chunk_sound StressBatch2.ok10 11816 (by decide))⟩,
  ⟨11817, .support (SupportBatch43.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok18 (by rfl) (by rfl))⟩,
  ⟨11818, .support (SupportBatch43.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok18 (by rfl) (by rfl))⟩,
  ⟨11819, .support (SupportBatch43.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok18 (by rfl) (by rfl))⟩,
  ⟨11820, .support (SupportBatch43.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok19 (by rfl) (by rfl))⟩,
  ⟨11821, .support (SupportBatch43.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok19 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block199.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block199.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes199
