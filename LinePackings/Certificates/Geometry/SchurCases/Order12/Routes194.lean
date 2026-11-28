module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block194
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch42

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes194
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11500, .support (SupportBatch42.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok2 (by rfl) (by rfl))⟩,
  ⟨11501, .support (SupportBatch42.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok3 (by rfl) (by rfl))⟩,
  ⟨11502, .support (SupportBatch42.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok3 (by rfl) (by rfl))⟩,
  ⟨11503, .support (SupportBatch42.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok3 (by rfl) (by rfl))⟩,
  ⟨11504, .support (SupportBatch42.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok3 (by rfl) (by rfl))⟩,
  ⟨11505, .support (SupportBatch42.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok4 (by rfl) (by rfl))⟩,
  ⟨11506, .support (SupportBatch42.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok4 (by rfl) (by rfl))⟩,
  ⟨11507, .support (SupportBatch42.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok4 (by rfl) (by rfl))⟩,
  ⟨11508, .support (SupportBatch42.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok4 (by rfl) (by rfl))⟩,
  ⟨11509, .support (SupportBatch42.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok5 (by rfl) (by rfl))⟩,
  ⟨11510, .support (SupportBatch42.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok5 (by rfl) (by rfl))⟩,
  ⟨11511, .positive (stress1Chunk_sound StressBatch2.ok8 11511 (by decide))⟩,
  ⟨11512, .support (SupportBatch42.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok5 (by rfl) (by rfl))⟩,
  ⟨11513, .support (SupportBatch42.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok5 (by rfl) (by rfl))⟩,
  ⟨11514, .positive (stress1Chunk_sound StressBatch2.ok8 11514 (by decide))⟩,
  ⟨11515, .support (SupportBatch42.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok6 (by rfl) (by rfl))⟩,
  ⟨11516, .support (SupportBatch42.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok6 (by rfl) (by rfl))⟩,
  ⟨11517, .support (SupportBatch42.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok6 (by rfl) (by rfl))⟩,
  ⟨11518, .support (SupportBatch42.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok6 (by rfl) (by rfl))⟩,
  ⟨11519, .support (SupportBatch42.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok7 (by rfl) (by rfl))⟩,
  ⟨11520, .support (SupportBatch42.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok7 (by rfl) (by rfl))⟩,
  ⟨11521, .support (SupportBatch42.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok7 (by rfl) (by rfl))⟩,
  ⟨11522, .support (SupportBatch42.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok7 (by rfl) (by rfl))⟩,
  ⟨11523, .support (SupportBatch42.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok8 (by rfl) (by rfl))⟩,
  ⟨11524, .support (SupportBatch42.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok8 (by rfl) (by rfl))⟩,
  ⟨11525, .support (SupportBatch42.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok8 (by rfl) (by rfl))⟩,
  ⟨11526, .support (SupportBatch42.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok8 (by rfl) (by rfl))⟩,
  ⟨11527, .support (SupportBatch42.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok9 (by rfl) (by rfl))⟩,
  ⟨11528, .support (SupportBatch42.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok9 (by rfl) (by rfl))⟩,
  ⟨11530, .support (SupportBatch42.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok9 (by rfl) (by rfl))⟩,
  ⟨11531, .support (SupportBatch42.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok9 (by rfl) (by rfl))⟩,
  ⟨11532, .support (SupportBatch42.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok10 (by rfl) (by rfl))⟩,
  ⟨11533, .positive (stress1Chunk_sound StressBatch2.ok8 11533 (by decide))⟩,
  ⟨11534, .support (SupportBatch42.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok10 (by rfl) (by rfl))⟩,
  ⟨11535, .support (SupportBatch42.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok10 (by rfl) (by rfl))⟩,
  ⟨11536, .support (SupportBatch42.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok10 (by rfl) (by rfl))⟩,
  ⟨11537, .support (SupportBatch42.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok11 (by rfl) (by rfl))⟩,
  ⟨11538, .support (SupportBatch42.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok11 (by rfl) (by rfl))⟩,
  ⟨11539, .support (SupportBatch42.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok11 (by rfl) (by rfl))⟩,
  ⟨11540, .support (SupportBatch42.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok11 (by rfl) (by rfl))⟩,
  ⟨11544, .support (SupportBatch42.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok12 (by rfl) (by rfl))⟩,
  ⟨11545, .support (SupportBatch42.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok12 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block194.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block194.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes194
