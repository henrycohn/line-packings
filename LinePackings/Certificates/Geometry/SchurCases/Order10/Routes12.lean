module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block12
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch1

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes12
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨783, .positive (stress1Chunk_sound StressBatch0.ok4 783 (by decide))⟩,
  ⟨802, .positive (stress1Chunk_sound StressBatch0.ok4 802 (by decide))⟩,
  ⟨812, .positive (stress1Chunk_sound StressBatch0.ok4 812 (by decide))⟩,
  ⟨818, .support (SupportBatch1.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok19 (by rfl) (by rfl))⟩,
  ⟨820, .support (SupportBatch1.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok19 (by rfl) (by rfl))⟩,
  ⟨824, .support (SupportBatch1.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok19 (by rfl) (by rfl))⟩,
  ⟨836, .support (SupportBatch1.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok20 (by rfl) (by rfl))⟩,
  ⟨849, .support (SupportBatch1.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok20 (by rfl) (by rfl))⟩,
  ⟨851, .support (SupportBatch1.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok21 (by rfl) (by rfl))⟩,
  ⟨864, .support (SupportBatch1.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok21 (by rfl) (by rfl))⟩,
  ⟨866, .support (SupportBatch1.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok21 (by rfl) (by rfl))⟩,
  ⟨871, .support (SupportBatch1.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok21 (by rfl) (by rfl))⟩,
  ⟨873, .support (SupportBatch1.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok22 (by rfl) (by rfl))⟩,
  ⟨895, .positive (stress1Chunk_sound StressBatch0.ok4 895 (by decide))⟩,
  ⟨896, .support (SupportBatch1.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok22 (by rfl) (by rfl))⟩,
  ⟨902, .positive (stress1Chunk_sound StressBatch0.ok5 902 (by decide))⟩,
  ⟨909, .support (SupportBatch1.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok22 (by rfl) (by rfl))⟩,
  ⟨913, .support (SupportBatch1.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok22 (by rfl) (by rfl))⟩,
  ⟨994, .support (SupportBatch1.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok23 (by rfl) (by rfl))⟩,
  ⟨995, .support (SupportBatch1.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok23 (by rfl) (by rfl))⟩,
  ⟨997, .support (SupportBatch1.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok23 (by rfl) (by rfl))⟩,
  ⟨998, .support (SupportBatch1.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok23 (by rfl) (by rfl))⟩,
  ⟨1003, .support (SupportBatch1.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok24 (by rfl) (by rfl))⟩,
  ⟨1007, .support (SupportBatch1.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok24 (by rfl) (by rfl))⟩,
  ⟨1032, .support (SupportBatch1.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok24 (by rfl) (by rfl))⟩,
  ⟨1040, .support (SupportBatch1.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok25 (by rfl) (by rfl))⟩,
  ⟨1041, .support (SupportBatch1.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch1.ok25 (by rfl) (by rfl))⟩,
  ⟨1043, .support (SupportBatch1.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch1.ok25 (by rfl) (by rfl))⟩,
  ⟨1061, .support (SupportBatch1.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch1.ok25 (by rfl) (by rfl))⟩,
  ⟨1063, .support (SupportBatch1.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch1.ok26 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block12.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block12.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes12
