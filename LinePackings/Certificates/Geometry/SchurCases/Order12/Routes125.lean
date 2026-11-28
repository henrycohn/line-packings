module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block125
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch30

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes125
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8496, .support (SupportBatch30.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok3 (by rfl) (by rfl))⟩,
  ⟨8497, .support (SupportBatch30.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok3 (by rfl) (by rfl))⟩,
  ⟨8499, .support (SupportBatch30.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok3 (by rfl) (by rfl))⟩,
  ⟨8500, .support (SupportBatch30.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok3 (by rfl) (by rfl))⟩,
  ⟨8501, .support (SupportBatch30.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok4 (by rfl) (by rfl))⟩,
  ⟨8502, .support (SupportBatch30.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok4 (by rfl) (by rfl))⟩,
  ⟨8503, .support (SupportBatch30.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok4 (by rfl) (by rfl))⟩,
  ⟨8504, .support (SupportBatch30.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok4 (by rfl) (by rfl))⟩,
  ⟨8505, .support (SupportBatch30.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok5 (by rfl) (by rfl))⟩,
  ⟨8506, .support (SupportBatch30.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok5 (by rfl) (by rfl))⟩,
  ⟨8507, .support (SupportBatch30.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok5 (by rfl) (by rfl))⟩,
  ⟨8514, .support (SupportBatch30.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok5 (by rfl) (by rfl))⟩,
  ⟨8515, .support (SupportBatch30.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok6 (by rfl) (by rfl))⟩,
  ⟨8516, .support (SupportBatch30.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok6 (by rfl) (by rfl))⟩,
  ⟨8518, .support (SupportBatch30.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok6 (by rfl) (by rfl))⟩,
  ⟨8520, .support (SupportBatch30.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok6 (by rfl) (by rfl))⟩,
  ⟨8521, .support (SupportBatch30.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok7 (by rfl) (by rfl))⟩,
  ⟨8522, .support (SupportBatch30.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok7 (by rfl) (by rfl))⟩,
  ⟨8524, .support (SupportBatch30.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok7 (by rfl) (by rfl))⟩,
  ⟨8525, .support (SupportBatch30.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok7 (by rfl) (by rfl))⟩,
  ⟨8527, .support (SupportBatch30.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok8 (by rfl) (by rfl))⟩,
  ⟨8528, .support (SupportBatch30.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok8 (by rfl) (by rfl))⟩,
  ⟨8529, .support (SupportBatch30.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok8 (by rfl) (by rfl))⟩,
  ⟨8531, .support (SupportBatch30.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok8 (by rfl) (by rfl))⟩,
  ⟨8532, .support (SupportBatch30.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok9 (by rfl) (by rfl))⟩,
  ⟨8534, .support (SupportBatch30.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok9 (by rfl) (by rfl))⟩,
  ⟨8536, .support (SupportBatch30.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok9 (by rfl) (by rfl))⟩,
  ⟨8537, .support (SupportBatch30.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok9 (by rfl) (by rfl))⟩,
  ⟨8544, .support (SupportBatch30.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch30.ok10 (by rfl) (by rfl))⟩,
  ⟨8545, .support (SupportBatch30.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch30.ok10 (by rfl) (by rfl))⟩,
  ⟨8546, .support (SupportBatch30.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch30.ok10 (by rfl) (by rfl))⟩,
  ⟨8547, .support (SupportBatch30.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch30.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block125.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block125.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes125
