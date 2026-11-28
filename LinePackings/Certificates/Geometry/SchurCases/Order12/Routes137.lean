module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block137
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch32

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes137
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9014, .positive (stress1Chunk_sound StressBatch2.ok5 9014 (by decide))⟩,
  ⟨9015, .support (SupportBatch32.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok8 (by rfl) (by rfl))⟩,
  ⟨9016, .support (SupportBatch32.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok8 (by rfl) (by rfl))⟩,
  ⟨9017, .support (SupportBatch32.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok8 (by rfl) (by rfl))⟩,
  ⟨9018, .support (SupportBatch32.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok8 (by rfl) (by rfl))⟩,
  ⟨9019, .support (SupportBatch32.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok9 (by rfl) (by rfl))⟩,
  ⟨9020, .positive (stress1Chunk_sound StressBatch2.ok5 9020 (by decide))⟩,
  ⟨9021, .support (SupportBatch32.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok9 (by rfl) (by rfl))⟩,
  ⟨9022, .support (SupportBatch32.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok9 (by rfl) (by rfl))⟩,
  ⟨9023, .support (SupportBatch32.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok9 (by rfl) (by rfl))⟩,
  ⟨9024, .support (SupportBatch32.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok10 (by rfl) (by rfl))⟩,
  ⟨9025, .support (SupportBatch32.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok10 (by rfl) (by rfl))⟩,
  ⟨9026, .support (SupportBatch32.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok10 (by rfl) (by rfl))⟩,
  ⟨9027, .support (SupportBatch32.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok10 (by rfl) (by rfl))⟩,
  ⟨9028, .support (SupportBatch32.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok11 (by rfl) (by rfl))⟩,
  ⟨9030, .support (SupportBatch32.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok11 (by rfl) (by rfl))⟩,
  ⟨9031, .support (SupportBatch32.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok11 (by rfl) (by rfl))⟩,
  ⟨9032, .support (SupportBatch32.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok11 (by rfl) (by rfl))⟩,
  ⟨9033, .support (SupportBatch32.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok12 (by rfl) (by rfl))⟩,
  ⟨9034, .support (SupportBatch32.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok12 (by rfl) (by rfl))⟩,
  ⟨9035, .support (SupportBatch32.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok12 (by rfl) (by rfl))⟩,
  ⟨9036, .support (SupportBatch32.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok12 (by rfl) (by rfl))⟩,
  ⟨9037, .support (SupportBatch32.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok13 (by rfl) (by rfl))⟩,
  ⟨9038, .support (SupportBatch32.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok13 (by rfl) (by rfl))⟩,
  ⟨9039, .support (SupportBatch32.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok13 (by rfl) (by rfl))⟩,
  ⟨9040, .support (SupportBatch32.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok13 (by rfl) (by rfl))⟩,
  ⟨9041, .support (SupportBatch32.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok14 (by rfl) (by rfl))⟩,
  ⟨9042, .support (SupportBatch32.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok14 (by rfl) (by rfl))⟩,
  ⟨9043, .support (SupportBatch32.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok14 (by rfl) (by rfl))⟩,
  ⟨9044, .support (SupportBatch32.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok14 (by rfl) (by rfl))⟩,
  ⟨9045, .support (SupportBatch32.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok15 (by rfl) (by rfl))⟩,
  ⟨9046, .support (SupportBatch32.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok15 (by rfl) (by rfl))⟩,
  ⟨9047, .support (SupportBatch32.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok15 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block137.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block137.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes137
