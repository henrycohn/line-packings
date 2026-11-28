module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block136
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch32

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes136
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8983, .support (SupportBatch32.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok1 (by rfl) (by rfl))⟩,
  ⟨8984, .support (SupportBatch32.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok1 (by rfl) (by rfl))⟩,
  ⟨8985, .support (SupportBatch32.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok1 (by rfl) (by rfl))⟩,
  ⟨8986, .support (SupportBatch32.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok2 (by rfl) (by rfl))⟩,
  ⟨8987, .support (SupportBatch32.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok2 (by rfl) (by rfl))⟩,
  ⟨8988, .support (SupportBatch32.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok2 (by rfl) (by rfl))⟩,
  ⟨8989, .support (SupportBatch32.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok2 (by rfl) (by rfl))⟩,
  ⟨8990, .support (SupportBatch32.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok3 (by rfl) (by rfl))⟩,
  ⟨8991, .support (SupportBatch32.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok3 (by rfl) (by rfl))⟩,
  ⟨8992, .support (SupportBatch32.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok3 (by rfl) (by rfl))⟩,
  ⟨8993, .support (SupportBatch32.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok3 (by rfl) (by rfl))⟩,
  ⟨8994, .support (SupportBatch32.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok4 (by rfl) (by rfl))⟩,
  ⟨8995, .support (SupportBatch32.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok4 (by rfl) (by rfl))⟩,
  ⟨8996, .support (SupportBatch32.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok4 (by rfl) (by rfl))⟩,
  ⟨8997, .support (SupportBatch32.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok4 (by rfl) (by rfl))⟩,
  ⟨8998, .support (SupportBatch32.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok5 (by rfl) (by rfl))⟩,
  ⟨8999, .support (SupportBatch32.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok5 (by rfl) (by rfl))⟩,
  ⟨9000, .support (SupportBatch32.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok5 (by rfl) (by rfl))⟩,
  ⟨9001, .support (SupportBatch32.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok5 (by rfl) (by rfl))⟩,
  ⟨9002, .support (SupportBatch32.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok6 (by rfl) (by rfl))⟩,
  ⟨9003, .support (SupportBatch32.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok6 (by rfl) (by rfl))⟩,
  ⟨9004, .support (SupportBatch32.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok6 (by rfl) (by rfl))⟩,
  ⟨9005, .support (SupportBatch32.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok6 (by rfl) (by rfl))⟩,
  ⟨9006, .support (SupportBatch32.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch32.ok7 (by rfl) (by rfl))⟩,
  ⟨9007, .support (SupportBatch32.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch32.ok7 (by rfl) (by rfl))⟩,
  ⟨9008, .support (SupportBatch32.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch32.ok7 (by rfl) (by rfl))⟩,
  ⟨9010, .support (SupportBatch32.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch32.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block136.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block136.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes136
