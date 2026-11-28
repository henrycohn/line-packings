module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block360
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch71
public import LinePackings.Certificates.Cases.Order12.SupportBatch72

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes360
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨19919, .support (SupportBatch71.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok37 (by rfl) (by rfl))⟩,
  ⟨19927, .support (SupportBatch71.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok39 (by rfl) (by rfl))⟩,
  ⟨19930, .support (SupportBatch71.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch71.ok40 (by rfl) (by rfl))⟩,
  ⟨19931, .support (SupportBatch71.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch71.ok40 (by rfl) (by rfl))⟩,
  ⟨19935, .support (SupportBatch72.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok0 (by rfl) (by rfl))⟩,
  ⟨19936, .support (SupportBatch72.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok0 (by rfl) (by rfl))⟩,
  ⟨19937, .support (SupportBatch72.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok0 (by rfl) (by rfl))⟩,
  ⟨19938, .support (SupportBatch72.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok1 (by rfl) (by rfl))⟩,
  ⟨19939, .support (SupportBatch72.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok1 (by rfl) (by rfl))⟩,
  ⟨19940, .support (SupportBatch72.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok1 (by rfl) (by rfl))⟩,
  ⟨19943, .support (SupportBatch72.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok2 (by rfl) (by rfl))⟩,
  ⟨19944, .support (SupportBatch72.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok2 (by rfl) (by rfl))⟩,
  ⟨19945, .support (SupportBatch72.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok2 (by rfl) (by rfl))⟩,
  ⟨19946, .support (SupportBatch72.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok3 (by rfl) (by rfl))⟩,
  ⟨19948, .support (SupportBatch72.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok3 (by rfl) (by rfl))⟩,
  ⟨19949, .support (SupportBatch72.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok3 (by rfl) (by rfl))⟩,
  ⟨19950, .support (SupportBatch72.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok3 (by rfl) (by rfl))⟩,
  ⟨19951, .support (SupportBatch72.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok4 (by rfl) (by rfl))⟩,
  ⟨19952, .support (SupportBatch72.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok4 (by rfl) (by rfl))⟩,
  ⟨19953, .support (SupportBatch72.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok4 (by rfl) (by rfl))⟩,
  ⟨19955, .support (SupportBatch72.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok4 (by rfl) (by rfl))⟩,
  ⟨19956, .support (SupportBatch72.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok5 (by rfl) (by rfl))⟩,
  ⟨19957, .support (SupportBatch72.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok5 (by rfl) (by rfl))⟩,
  ⟨19958, .support (SupportBatch72.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok5 (by rfl) (by rfl))⟩,
  ⟨19959, .support (SupportBatch72.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok5 (by rfl) (by rfl))⟩,
  ⟨19960, .support (SupportBatch72.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok6 (by rfl) (by rfl))⟩,
  ⟨19961, .support (SupportBatch72.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok6 (by rfl) (by rfl))⟩,
  ⟨19962, .support (SupportBatch72.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok6 (by rfl) (by rfl))⟩,
  ⟨19963, .support (SupportBatch72.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok6 (by rfl) (by rfl))⟩,
  ⟨19964, .support (SupportBatch72.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok7 (by rfl) (by rfl))⟩,
  ⟨19965, .support (SupportBatch72.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch72.ok7 (by rfl) (by rfl))⟩,
  ⟨19966, .support (SupportBatch72.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch72.ok7 (by rfl) (by rfl))⟩,
  ⟨19967, .support (SupportBatch72.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch72.ok7 (by rfl) (by rfl))⟩,
  ⟨19968, .support (SupportBatch72.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch72.ok8 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block360.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block360.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes360
