module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block231
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch48

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes231
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨13112, .support (SupportBatch48.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok40 (by rfl) (by rfl))⟩,
  ⟨13114, .support (SupportBatch48.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok41 (by rfl) (by rfl))⟩,
  ⟨13115, .support (SupportBatch48.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok41 (by rfl) (by rfl))⟩,
  ⟨13116, .support (SupportBatch48.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok41 (by rfl) (by rfl))⟩,
  ⟨13117, .support (SupportBatch48.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok41 (by rfl) (by rfl))⟩,
  ⟨13119, .support (SupportBatch48.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok42 (by rfl) (by rfl))⟩,
  ⟨13120, .support (SupportBatch48.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok42 (by rfl) (by rfl))⟩,
  ⟨13121, .support (SupportBatch48.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok42 (by rfl) (by rfl))⟩,
  ⟨13123, .support (SupportBatch48.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok42 (by rfl) (by rfl))⟩,
  ⟨13127, .support (SupportBatch48.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok43 (by rfl) (by rfl))⟩,
  ⟨13128, .support (SupportBatch48.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok43 (by rfl) (by rfl))⟩,
  ⟨13129, .support (SupportBatch48.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok43 (by rfl) (by rfl))⟩,
  ⟨13130, .support (SupportBatch48.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok43 (by rfl) (by rfl))⟩,
  ⟨13131, .support (SupportBatch48.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok44 (by rfl) (by rfl))⟩,
  ⟨13132, .support (SupportBatch48.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok44 (by rfl) (by rfl))⟩,
  ⟨13133, .support (SupportBatch48.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok44 (by rfl) (by rfl))⟩,
  ⟨13134, .support (SupportBatch48.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok44 (by rfl) (by rfl))⟩,
  ⟨13135, .support (SupportBatch48.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok45 (by rfl) (by rfl))⟩,
  ⟨13136, .support (SupportBatch48.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok45 (by rfl) (by rfl))⟩,
  ⟨13138, .support (SupportBatch48.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok45 (by rfl) (by rfl))⟩,
  ⟨13140, .support (SupportBatch48.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok45 (by rfl) (by rfl))⟩,
  ⟨13141, .support (SupportBatch48.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok46 (by rfl) (by rfl))⟩,
  ⟨13142, .support (SupportBatch48.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok46 (by rfl) (by rfl))⟩,
  ⟨13143, .support (SupportBatch48.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok46 (by rfl) (by rfl))⟩,
  ⟨13144, .support (SupportBatch48.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok46 (by rfl) (by rfl))⟩,
  ⟨13145, .support (SupportBatch48.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok47 (by rfl) (by rfl))⟩,
  ⟨13146, .support (SupportBatch48.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok47 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block231.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block231.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes231
