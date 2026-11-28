module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block94
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch22

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes94
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨6168, .support (SupportBatch22.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok14 (by rfl) (by rfl))⟩,
  ⟨6170, .support (SupportBatch22.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok15 (by rfl) (by rfl))⟩,
  ⟨6171, .support (SupportBatch22.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok15 (by rfl) (by rfl))⟩,
  ⟨6172, .support (SupportBatch22.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok15 (by rfl) (by rfl))⟩,
  ⟨6173, .positive (stress1Chunk_sound StressBatch1.ok10 6173 (by decide))⟩,
  ⟨6174, .support (SupportBatch22.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok15 (by rfl) (by rfl))⟩,
  ⟨6175, .support (SupportBatch22.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok16 (by rfl) (by rfl))⟩,
  ⟨6176, .support (SupportBatch22.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok16 (by rfl) (by rfl))⟩,
  ⟨6177, .support (SupportBatch22.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok16 (by rfl) (by rfl))⟩,
  ⟨6179, .support (SupportBatch22.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok16 (by rfl) (by rfl))⟩,
  ⟨6180, .support (SupportBatch22.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok17 (by rfl) (by rfl))⟩,
  ⟨6181, .support (SupportBatch22.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok17 (by rfl) (by rfl))⟩,
  ⟨6182, .support (SupportBatch22.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok17 (by rfl) (by rfl))⟩,
  ⟨6183, .support (SupportBatch22.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok17 (by rfl) (by rfl))⟩,
  ⟨6184, .support (SupportBatch22.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok18 (by rfl) (by rfl))⟩,
  ⟨6185, .support (SupportBatch22.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok18 (by rfl) (by rfl))⟩,
  ⟨6186, .support (SupportBatch22.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok18 (by rfl) (by rfl))⟩,
  ⟨6189, .support (SupportBatch22.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok18 (by rfl) (by rfl))⟩,
  ⟨6190, .support (SupportBatch22.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok19 (by rfl) (by rfl))⟩,
  ⟨6192, .support (SupportBatch22.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok19 (by rfl) (by rfl))⟩,
  ⟨6193, .support (SupportBatch22.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok19 (by rfl) (by rfl))⟩,
  ⟨6194, .support (SupportBatch22.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok19 (by rfl) (by rfl))⟩,
  ⟨6195, .support (SupportBatch22.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok20 (by rfl) (by rfl))⟩,
  ⟨6196, .support (SupportBatch22.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok20 (by rfl) (by rfl))⟩,
  ⟨6199, .support (SupportBatch22.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok20 (by rfl) (by rfl))⟩,
  ⟨6200, .support (SupportBatch22.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok20 (by rfl) (by rfl))⟩,
  ⟨6201, .positive (stress1Chunk_sound StressBatch1.ok10 6201 (by decide))⟩,
  ⟨6202, .support (SupportBatch22.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok21 (by rfl) (by rfl))⟩,
  ⟨6203, .positive (stress1Chunk_sound StressBatch1.ok10 6203 (by decide))⟩,
  ⟨6204, .support (SupportBatch22.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok21 (by rfl) (by rfl))⟩,
  ⟨6205, .support (SupportBatch22.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok21 (by rfl) (by rfl))⟩,
  ⟨6206, .support (SupportBatch22.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok21 (by rfl) (by rfl))⟩,
  ⟨6207, .support (SupportBatch22.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok22 (by rfl) (by rfl))⟩,
  ⟨6208, .support (SupportBatch22.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok22 (by rfl) (by rfl))⟩,
  ⟨6209, .support (SupportBatch22.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok22 (by rfl) (by rfl))⟩,
  ⟨6210, .support (SupportBatch22.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok22 (by rfl) (by rfl))⟩,
  ⟨6211, .support (SupportBatch22.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok23 (by rfl) (by rfl))⟩,
  ⟨6212, .support (SupportBatch22.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok23 (by rfl) (by rfl))⟩,
  ⟨6213, .support (SupportBatch22.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok23 (by rfl) (by rfl))⟩,
  ⟨6215, .support (SupportBatch22.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok23 (by rfl) (by rfl))⟩,
  ⟨6216, .support (SupportBatch22.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok24 (by rfl) (by rfl))⟩,
  ⟨6218, .support (SupportBatch22.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok24 (by rfl) (by rfl))⟩,
  ⟨6219, .support (SupportBatch22.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok24 (by rfl) (by rfl))⟩,
  ⟨6220, .support (SupportBatch22.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch22.ok24 (by rfl) (by rfl))⟩,
  ⟨6221, .support (SupportBatch22.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch22.ok25 (by rfl) (by rfl))⟩,
  ⟨6223, .support (SupportBatch22.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch22.ok25 (by rfl) (by rfl))⟩,
  ⟨6224, .support (SupportBatch22.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch22.ok25 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block94.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block94.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes94
