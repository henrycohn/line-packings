module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block243
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch51

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes243
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨13841, .support (SupportBatch51.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok8 (by rfl) (by rfl))⟩,
  ⟨13844, .support (SupportBatch51.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok8 (by rfl) (by rfl))⟩,
  ⟨13845, .support (SupportBatch51.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok8 (by rfl) (by rfl))⟩,
  ⟨13846, .support (SupportBatch51.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok8 (by rfl) (by rfl))⟩,
  ⟨13848, .support (SupportBatch51.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok9 (by rfl) (by rfl))⟩,
  ⟨13850, .support (SupportBatch51.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok9 (by rfl) (by rfl))⟩,
  ⟨13851, .support (SupportBatch51.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok9 (by rfl) (by rfl))⟩,
  ⟨13852, .support (SupportBatch51.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok9 (by rfl) (by rfl))⟩,
  ⟨13853, .support (SupportBatch51.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok10 (by rfl) (by rfl))⟩,
  ⟨13854, .support (SupportBatch51.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok10 (by rfl) (by rfl))⟩,
  ⟨13855, .support (SupportBatch51.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok10 (by rfl) (by rfl))⟩,
  ⟨13856, .support (SupportBatch51.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok10 (by rfl) (by rfl))⟩,
  ⟨13857, .support (SupportBatch51.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok11 (by rfl) (by rfl))⟩,
  ⟨13862, .support (SupportBatch51.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok11 (by rfl) (by rfl))⟩,
  ⟨13863, .support (SupportBatch51.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok11 (by rfl) (by rfl))⟩,
  ⟨13864, .support (SupportBatch51.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok11 (by rfl) (by rfl))⟩,
  ⟨13867, .support (SupportBatch51.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok12 (by rfl) (by rfl))⟩,
  ⟨13869, .support (SupportBatch51.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok12 (by rfl) (by rfl))⟩,
  ⟨13871, .support (SupportBatch51.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok12 (by rfl) (by rfl))⟩,
  ⟨13873, .support (SupportBatch51.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok12 (by rfl) (by rfl))⟩,
  ⟨13874, .support (SupportBatch51.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok13 (by rfl) (by rfl))⟩,
  ⟨13876, .support (SupportBatch51.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok13 (by rfl) (by rfl))⟩,
  ⟨13877, .support (SupportBatch51.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok13 (by rfl) (by rfl))⟩,
  ⟨13879, .support (SupportBatch51.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok13 (by rfl) (by rfl))⟩,
  ⟨13880, .support (SupportBatch51.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok14 (by rfl) (by rfl))⟩,
  ⟨13886, .support (SupportBatch51.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok14 (by rfl) (by rfl))⟩,
  ⟨13897, .support (SupportBatch51.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok14 (by rfl) (by rfl))⟩,
  ⟨13908, .support (SupportBatch51.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok15 (by rfl) (by rfl))⟩,
  ⟨13909, .support (SupportBatch51.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok15 (by rfl) (by rfl))⟩,
  ⟨13911, .support (SupportBatch51.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok15 (by rfl) (by rfl))⟩,
  ⟨13913, .support (SupportBatch51.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok15 (by rfl) (by rfl))⟩,
  ⟨13914, .positive (stress1Chunk_sound StressBatch2.ok12 13914 (by decide))⟩,
  ⟨13915, .support (SupportBatch51.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok16 (by rfl) (by rfl))⟩,
  ⟨13916, .support (SupportBatch51.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok16 (by rfl) (by rfl))⟩,
  ⟨13919, .support (SupportBatch51.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok16 (by rfl) (by rfl))⟩,
  ⟨13925, .support (SupportBatch51.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok17 (by rfl) (by rfl))⟩,
  ⟨13928, .support (SupportBatch51.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok17 (by rfl) (by rfl))⟩,
  ⟨13930, .support (SupportBatch51.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok17 (by rfl) (by rfl))⟩,
  ⟨13931, .support (SupportBatch51.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok17 (by rfl) (by rfl))⟩,
  ⟨13932, .support (SupportBatch51.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok18 (by rfl) (by rfl))⟩,
  ⟨13938, .support (SupportBatch51.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block243.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block243.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes243
