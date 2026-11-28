module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block145
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch33

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes145
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9294, .support (SupportBatch33.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok13 (by rfl) (by rfl))⟩,
  ⟨9295, .positive (stress1Chunk_sound StressBatch2.ok5 9295 (by decide))⟩,
  ⟨9296, .support (SupportBatch33.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok14 (by rfl) (by rfl))⟩,
  ⟨9297, .support (SupportBatch33.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok14 (by rfl) (by rfl))⟩,
  ⟨9298, .support (SupportBatch33.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok14 (by rfl) (by rfl))⟩,
  ⟨9299, .support (SupportBatch33.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok14 (by rfl) (by rfl))⟩,
  ⟨9300, .support (SupportBatch33.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok15 (by rfl) (by rfl))⟩,
  ⟨9301, .support (SupportBatch33.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok15 (by rfl) (by rfl))⟩,
  ⟨9302, .support (SupportBatch33.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok15 (by rfl) (by rfl))⟩,
  ⟨9303, .support (SupportBatch33.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok15 (by rfl) (by rfl))⟩,
  ⟨9304, .support (SupportBatch33.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok16 (by rfl) (by rfl))⟩,
  ⟨9305, .support (SupportBatch33.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok16 (by rfl) (by rfl))⟩,
  ⟨9306, .support (SupportBatch33.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok16 (by rfl) (by rfl))⟩,
  ⟨9307, .support (SupportBatch33.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok16 (by rfl) (by rfl))⟩,
  ⟨9308, .support (SupportBatch33.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok17 (by rfl) (by rfl))⟩,
  ⟨9310, .support (SupportBatch33.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok17 (by rfl) (by rfl))⟩,
  ⟨9311, .support (SupportBatch33.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok17 (by rfl) (by rfl))⟩,
  ⟨9313, .support (SupportBatch33.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok17 (by rfl) (by rfl))⟩,
  ⟨9314, .support (SupportBatch33.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok18 (by rfl) (by rfl))⟩,
  ⟨9315, .support (SupportBatch33.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok18 (by rfl) (by rfl))⟩,
  ⟨9316, .support (SupportBatch33.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok18 (by rfl) (by rfl))⟩,
  ⟨9317, .support (SupportBatch33.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok18 (by rfl) (by rfl))⟩,
  ⟨9318, .support (SupportBatch33.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok19 (by rfl) (by rfl))⟩,
  ⟨9319, .support (SupportBatch33.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok19 (by rfl) (by rfl))⟩,
  ⟨9320, .support (SupportBatch33.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok19 (by rfl) (by rfl))⟩,
  ⟨9323, .support (SupportBatch33.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok19 (by rfl) (by rfl))⟩,
  ⟨9324, .support (SupportBatch33.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok20 (by rfl) (by rfl))⟩,
  ⟨9325, .support (SupportBatch33.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok20 (by rfl) (by rfl))⟩,
  ⟨9326, .support (SupportBatch33.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok20 (by rfl) (by rfl))⟩,
  ⟨9327, .support (SupportBatch33.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok20 (by rfl) (by rfl))⟩,
  ⟨9328, .support (SupportBatch33.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok21 (by rfl) (by rfl))⟩,
  ⟨9329, .support (SupportBatch33.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok21 (by rfl) (by rfl))⟩,
  ⟨9331, .support (SupportBatch33.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok21 (by rfl) (by rfl))⟩,
  ⟨9333, .support (SupportBatch33.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok21 (by rfl) (by rfl))⟩,
  ⟨9334, .support (SupportBatch33.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok22 (by rfl) (by rfl))⟩,
  ⟨9335, .support (SupportBatch33.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok22 (by rfl) (by rfl))⟩,
  ⟨9337, .support (SupportBatch33.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok22 (by rfl) (by rfl))⟩,
  ⟨9347, .support (SupportBatch33.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok22 (by rfl) (by rfl))⟩,
  ⟨9348, .positive (stress1Chunk_sound StressBatch2.ok5 9348 (by decide))⟩,
  ⟨9349, .support (SupportBatch33.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok23 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block145.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block145.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes145
