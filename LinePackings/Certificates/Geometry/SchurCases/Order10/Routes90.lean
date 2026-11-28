module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block90
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch1
public import LinePackings.Certificates.Cases.Order10.SupportBatch10

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes90
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨12544, .support (SupportBatch10.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok4 (by rfl) (by rfl))⟩,
  ⟨12546, .support (SupportBatch10.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok5 (by rfl) (by rfl))⟩,
  ⟨12547, .support (SupportBatch10.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok5 (by rfl) (by rfl))⟩,
  ⟨12548, .support (SupportBatch10.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok5 (by rfl) (by rfl))⟩,
  ⟨12549, .support (SupportBatch10.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok5 (by rfl) (by rfl))⟩,
  ⟨12550, .support (SupportBatch10.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok6 (by rfl) (by rfl))⟩,
  ⟨12552, .support (SupportBatch10.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok6 (by rfl) (by rfl))⟩,
  ⟨12555, .positive (stress1Chunk_sound StressBatch1.ok0 12555 (by decide))⟩,
  ⟨12556, .support (SupportBatch10.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok6 (by rfl) (by rfl))⟩,
  ⟨12560, .positive (stress1Chunk_sound StressBatch1.ok0 12560 (by decide))⟩,
  ⟨12561, .positive (stress1Chunk_sound StressBatch1.ok0 12561 (by decide))⟩,
  ⟨12562, .support (SupportBatch10.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok7 (by rfl) (by rfl))⟩,
  ⟨12563, .positive (stress1Chunk_sound StressBatch1.ok0 12563 (by decide))⟩,
  ⟨12564, .support (SupportBatch10.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok7 (by rfl) (by rfl))⟩,
  ⟨12566, .support (SupportBatch10.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok8 (by rfl) (by rfl))⟩,
  ⟨12567, .positive (stress1Chunk_sound StressBatch1.ok0 12567 (by decide))⟩,
  ⟨12575, .support (SupportBatch10.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok8 (by rfl) (by rfl))⟩,
  ⟨12592, .support (SupportBatch10.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok8 (by rfl) (by rfl))⟩,
  ⟨12596, .support (SupportBatch10.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok9 (by rfl) (by rfl))⟩,
  ⟨12601, .support (SupportBatch10.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok9 (by rfl) (by rfl))⟩,
  ⟨12608, .support (SupportBatch10.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok9 (by rfl) (by rfl))⟩,
  ⟨12609, .support (SupportBatch10.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok9 (by rfl) (by rfl))⟩,
  ⟨12612, .positive (stress1Chunk_sound StressBatch1.ok0 12612 (by decide))⟩,
  ⟨12614, .positive (stress1Chunk_sound StressBatch1.ok0 12614 (by decide))⟩,
  ⟨12615, .support (SupportBatch10.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok10 (by rfl) (by rfl))⟩,
  ⟨12616, .support (SupportBatch10.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok10 (by rfl) (by rfl))⟩,
  ⟨12618, .support (SupportBatch10.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok10 (by rfl) (by rfl))⟩,
  ⟨12619, .support (SupportBatch10.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok10 (by rfl) (by rfl))⟩,
  ⟨12620, .support (SupportBatch10.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok11 (by rfl) (by rfl))⟩,
  ⟨12621, .positive (stress1Chunk_sound StressBatch1.ok0 12621 (by decide))⟩,
  ⟨12622, .support (SupportBatch10.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok11 (by rfl) (by rfl))⟩,
  ⟨12624, .support (SupportBatch10.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok11 (by rfl) (by rfl))⟩,
  ⟨12628, .support (SupportBatch10.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok11 (by rfl) (by rfl))⟩,
  ⟨12630, .support (SupportBatch10.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok12 (by rfl) (by rfl))⟩,
  ⟨12631, .positive (stress1Chunk_sound StressBatch1.ok0 12631 (by decide))⟩,
  ⟨12633, .positive (stress1Chunk_sound StressBatch1.ok0 12633 (by decide))⟩,
  ⟨12635, .support (SupportBatch10.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok12 (by rfl) (by rfl))⟩,
  ⟨12647, .support (SupportBatch10.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok12 (by rfl) (by rfl))⟩,
  ⟨12650, .support (SupportBatch10.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok12 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block90.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block90.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes90
