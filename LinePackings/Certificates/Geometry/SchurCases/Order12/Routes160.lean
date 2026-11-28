module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block160
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch35
public import LinePackings.Certificates.Cases.Order12.SupportBatch36

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes160
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9986, .support (SupportBatch35.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok49 (by rfl) (by rfl))⟩,
  ⟨9987, .support (SupportBatch36.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok0 (by rfl) (by rfl))⟩,
  ⟨9988, .support (SupportBatch36.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok0 (by rfl) (by rfl))⟩,
  ⟨9989, .support (SupportBatch36.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok0 (by rfl) (by rfl))⟩,
  ⟨9990, .support (SupportBatch36.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok0 (by rfl) (by rfl))⟩,
  ⟨9991, .support (SupportBatch36.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok1 (by rfl) (by rfl))⟩,
  ⟨9992, .support (SupportBatch36.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok1 (by rfl) (by rfl))⟩,
  ⟨9993, .support (SupportBatch36.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok1 (by rfl) (by rfl))⟩,
  ⟨9994, .support (SupportBatch36.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok1 (by rfl) (by rfl))⟩,
  ⟨9995, .support (SupportBatch36.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok2 (by rfl) (by rfl))⟩,
  ⟨9996, .support (SupportBatch36.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok2 (by rfl) (by rfl))⟩,
  ⟨9997, .support (SupportBatch36.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok2 (by rfl) (by rfl))⟩,
  ⟨9998, .support (SupportBatch36.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok2 (by rfl) (by rfl))⟩,
  ⟨9999, .support (SupportBatch36.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok3 (by rfl) (by rfl))⟩,
  ⟨10000, .support (SupportBatch36.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok3 (by rfl) (by rfl))⟩,
  ⟨10001, .support (SupportBatch36.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok3 (by rfl) (by rfl))⟩,
  ⟨10002, .support (SupportBatch36.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok3 (by rfl) (by rfl))⟩,
  ⟨10003, .support (SupportBatch36.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok4 (by rfl) (by rfl))⟩,
  ⟨10004, .support (SupportBatch36.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok4 (by rfl) (by rfl))⟩,
  ⟨10005, .support (SupportBatch36.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok4 (by rfl) (by rfl))⟩,
  ⟨10006, .support (SupportBatch36.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok4 (by rfl) (by rfl))⟩,
  ⟨10007, .support (SupportBatch36.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok5 (by rfl) (by rfl))⟩,
  ⟨10008, .support (SupportBatch36.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok5 (by rfl) (by rfl))⟩,
  ⟨10009, .support (SupportBatch36.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok5 (by rfl) (by rfl))⟩,
  ⟨10011, .support (SupportBatch36.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok5 (by rfl) (by rfl))⟩,
  ⟨10012, .support (SupportBatch36.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok6 (by rfl) (by rfl))⟩,
  ⟨10013, .support (SupportBatch36.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok6 (by rfl) (by rfl))⟩,
  ⟨10014, .support (SupportBatch36.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok6 (by rfl) (by rfl))⟩,
  ⟨10015, .support (SupportBatch36.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok6 (by rfl) (by rfl))⟩,
  ⟨10016, .support (SupportBatch36.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok7 (by rfl) (by rfl))⟩,
  ⟨10018, .support (SupportBatch36.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block160.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block160.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes160
