module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block170
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch37

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes170
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10352, .support (SupportBatch37.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok27 (by rfl) (by rfl))⟩,
  ⟨10353, .support (SupportBatch37.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok27 (by rfl) (by rfl))⟩,
  ⟨10354, .support (SupportBatch37.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok28 (by rfl) (by rfl))⟩,
  ⟨10355, .support (SupportBatch37.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok28 (by rfl) (by rfl))⟩,
  ⟨10356, .support (SupportBatch37.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok28 (by rfl) (by rfl))⟩,
  ⟨10357, .support (SupportBatch37.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok28 (by rfl) (by rfl))⟩,
  ⟨10358, .support (SupportBatch37.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok29 (by rfl) (by rfl))⟩,
  ⟨10359, .support (SupportBatch37.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok29 (by rfl) (by rfl))⟩,
  ⟨10360, .support (SupportBatch37.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok29 (by rfl) (by rfl))⟩,
  ⟨10361, .support (SupportBatch37.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok29 (by rfl) (by rfl))⟩,
  ⟨10363, .positive (stress1Chunk_sound StressBatch2.ok7 10363 (by decide))⟩,
  ⟨10364, .support (SupportBatch37.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok30 (by rfl) (by rfl))⟩,
  ⟨10365, .support (SupportBatch37.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok30 (by rfl) (by rfl))⟩,
  ⟨10368, .support (SupportBatch37.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok30 (by rfl) (by rfl))⟩,
  ⟨10369, .support (SupportBatch37.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok30 (by rfl) (by rfl))⟩,
  ⟨10370, .support (SupportBatch37.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok31 (by rfl) (by rfl))⟩,
  ⟨10371, .positive (stress1Chunk_sound StressBatch2.ok7 10371 (by decide))⟩,
  ⟨10372, .support (SupportBatch37.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok31 (by rfl) (by rfl))⟩,
  ⟨10373, .support (SupportBatch37.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok31 (by rfl) (by rfl))⟩,
  ⟨10374, .support (SupportBatch37.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok31 (by rfl) (by rfl))⟩,
  ⟨10375, .support (SupportBatch37.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok32 (by rfl) (by rfl))⟩,
  ⟨10376, .support (SupportBatch37.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok32 (by rfl) (by rfl))⟩,
  ⟨10377, .support (SupportBatch37.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok32 (by rfl) (by rfl))⟩,
  ⟨10378, .support (SupportBatch37.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok32 (by rfl) (by rfl))⟩,
  ⟨10379, .support (SupportBatch37.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok33 (by rfl) (by rfl))⟩,
  ⟨10380, .support (SupportBatch37.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok33 (by rfl) (by rfl))⟩,
  ⟨10381, .support (SupportBatch37.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok33 (by rfl) (by rfl))⟩,
  ⟨10382, .support (SupportBatch37.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok33 (by rfl) (by rfl))⟩,
  ⟨10383, .support (SupportBatch37.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok34 (by rfl) (by rfl))⟩,
  ⟨10385, .support (SupportBatch37.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok34 (by rfl) (by rfl))⟩,
  ⟨10386, .support (SupportBatch37.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block170.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block170.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes170
