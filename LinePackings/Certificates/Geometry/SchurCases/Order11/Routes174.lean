module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block174
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch50

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes174
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨25054, .support (SupportBatch50.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok6 (by rfl) (by rfl))⟩,
  ⟨25055, .support (SupportBatch50.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok6 (by rfl) (by rfl))⟩,
  ⟨25061, .support (SupportBatch50.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok7 (by rfl) (by rfl))⟩,
  ⟨25062, .support (SupportBatch50.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok7 (by rfl) (by rfl))⟩,
  ⟨25084, .support (SupportBatch50.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok7 (by rfl) (by rfl))⟩,
  ⟨25085, .support (SupportBatch50.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok7 (by rfl) (by rfl))⟩,
  ⟨25087, .support (SupportBatch50.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok8 (by rfl) (by rfl))⟩,
  ⟨25091, .support (SupportBatch50.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok8 (by rfl) (by rfl))⟩,
  ⟨25108, .support (SupportBatch50.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok8 (by rfl) (by rfl))⟩,
  ⟨25109, .support (SupportBatch50.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok9 (by rfl) (by rfl))⟩,
  ⟨25110, .support (SupportBatch50.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok9 (by rfl) (by rfl))⟩,
  ⟨25112, .support (SupportBatch50.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok9 (by rfl) (by rfl))⟩,
  ⟨25113, .support (SupportBatch50.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok9 (by rfl) (by rfl))⟩,
  ⟨25114, .support (SupportBatch50.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok10 (by rfl) (by rfl))⟩,
  ⟨25116, .support (SupportBatch50.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok10 (by rfl) (by rfl))⟩,
  ⟨25117, .support (SupportBatch50.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok10 (by rfl) (by rfl))⟩,
  ⟨25119, .support (SupportBatch50.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok11 (by rfl) (by rfl))⟩,
  ⟨25120, .support (SupportBatch50.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok11 (by rfl) (by rfl))⟩,
  ⟨25121, .support (SupportBatch50.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok11 (by rfl) (by rfl))⟩,
  ⟨25123, .support (SupportBatch50.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok11 (by rfl) (by rfl))⟩,
  ⟨25129, .support (SupportBatch50.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok12 (by rfl) (by rfl))⟩,
  ⟨25137, .support (SupportBatch50.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok12 (by rfl) (by rfl))⟩,
  ⟨25138, .support (SupportBatch50.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok12 (by rfl) (by rfl))⟩,
  ⟨25142, .support (SupportBatch50.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok13 (by rfl) (by rfl))⟩,
  ⟨25149, .support (SupportBatch50.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok13 (by rfl) (by rfl))⟩,
  ⟨25165, .support (SupportBatch50.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok13 (by rfl) (by rfl))⟩,
  ⟨25168, .support (SupportBatch50.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok13 (by rfl) (by rfl))⟩,
  ⟨25169, .support (SupportBatch50.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok14 (by rfl) (by rfl))⟩,
  ⟨25170, .support (SupportBatch50.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok14 (by rfl) (by rfl))⟩,
  ⟨25171, .support (SupportBatch50.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok14 (by rfl) (by rfl))⟩,
  ⟨25172, .support (SupportBatch50.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok14 (by rfl) (by rfl))⟩,
  ⟨25179, .support (SupportBatch50.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok15 (by rfl) (by rfl))⟩,
  ⟨25196, .support (SupportBatch50.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok15 (by rfl) (by rfl))⟩,
  ⟨25197, .support (SupportBatch50.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok15 (by rfl) (by rfl))⟩,
  ⟨25198, .support (SupportBatch50.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok15 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block174.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block174.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes174
