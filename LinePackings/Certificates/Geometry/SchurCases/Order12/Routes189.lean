module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block189
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch40
public import LinePackings.Certificates.Cases.Order12.SupportBatch41

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes189
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨11235, .support (SupportBatch40.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok49 (by rfl) (by rfl))⟩,
  ⟨11237, .support (SupportBatch41.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok0 (by rfl) (by rfl))⟩,
  ⟨11238, .support (SupportBatch41.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok0 (by rfl) (by rfl))⟩,
  ⟨11239, .support (SupportBatch41.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok0 (by rfl) (by rfl))⟩,
  ⟨11240, .support (SupportBatch41.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok0 (by rfl) (by rfl))⟩,
  ⟨11242, .support (SupportBatch41.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok1 (by rfl) (by rfl))⟩,
  ⟨11243, .support (SupportBatch41.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok1 (by rfl) (by rfl))⟩,
  ⟨11244, .support (SupportBatch41.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok1 (by rfl) (by rfl))⟩,
  ⟨11252, .support (SupportBatch41.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok1 (by rfl) (by rfl))⟩,
  ⟨11253, .support (SupportBatch41.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok2 (by rfl) (by rfl))⟩,
  ⟨11254, .support (SupportBatch41.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok2 (by rfl) (by rfl))⟩,
  ⟨11256, .support (SupportBatch41.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok2 (by rfl) (by rfl))⟩,
  ⟨11257, .support (SupportBatch41.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok2 (by rfl) (by rfl))⟩,
  ⟨11259, .positive (stress1Chunk_sound StressBatch2.ok7 11259 (by decide))⟩,
  ⟨11260, .support (SupportBatch41.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok3 (by rfl) (by rfl))⟩,
  ⟨11261, .support (SupportBatch41.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok3 (by rfl) (by rfl))⟩,
  ⟨11262, .support (SupportBatch41.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok3 (by rfl) (by rfl))⟩,
  ⟨11263, .support (SupportBatch41.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok4 (by rfl) (by rfl))⟩,
  ⟨11264, .support (SupportBatch41.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok4 (by rfl) (by rfl))⟩,
  ⟨11265, .support (SupportBatch41.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok4 (by rfl) (by rfl))⟩,
  ⟨11266, .support (SupportBatch41.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok4 (by rfl) (by rfl))⟩,
  ⟨11267, .support (SupportBatch41.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok5 (by rfl) (by rfl))⟩,
  ⟨11268, .support (SupportBatch41.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok5 (by rfl) (by rfl))⟩,
  ⟨11270, .support (SupportBatch41.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok5 (by rfl) (by rfl))⟩,
  ⟨11271, .support (SupportBatch41.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok5 (by rfl) (by rfl))⟩,
  ⟨11272, .support (SupportBatch41.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok6 (by rfl) (by rfl))⟩,
  ⟨11273, .support (SupportBatch41.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok6 (by rfl) (by rfl))⟩,
  ⟨11274, .support (SupportBatch41.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok6 (by rfl) (by rfl))⟩,
  ⟨11275, .support (SupportBatch41.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch41.ok6 (by rfl) (by rfl))⟩,
  ⟨11276, .positive (stress1Chunk_sound StressBatch2.ok7 11276 (by decide))⟩,
  ⟨11277, .support (SupportBatch41.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch41.ok7 (by rfl) (by rfl))⟩,
  ⟨11278, .support (SupportBatch41.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch41.ok7 (by rfl) (by rfl))⟩,
  ⟨11279, .support (SupportBatch41.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch41.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block189.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block189.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes189
