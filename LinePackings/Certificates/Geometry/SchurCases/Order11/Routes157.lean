module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block157
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch46

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes157
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨23112, .support (SupportBatch46.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok39 (by rfl) (by rfl))⟩,
  ⟨23114, .support (SupportBatch46.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok39 (by rfl) (by rfl))⟩,
  ⟨23116, .support (SupportBatch46.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok39 (by rfl) (by rfl))⟩,
  ⟨23119, .support (SupportBatch46.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok39 (by rfl) (by rfl))⟩,
  ⟨23121, .support (SupportBatch46.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok40 (by rfl) (by rfl))⟩,
  ⟨23122, .support (SupportBatch46.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok40 (by rfl) (by rfl))⟩,
  ⟨23127, .support (SupportBatch46.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok40 (by rfl) (by rfl))⟩,
  ⟨23145, .support (SupportBatch46.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok41 (by rfl) (by rfl))⟩,
  ⟨23146, .support (SupportBatch46.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok41 (by rfl) (by rfl))⟩,
  ⟨23147, .support (SupportBatch46.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok41 (by rfl) (by rfl))⟩,
  ⟨23148, .support (SupportBatch46.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok41 (by rfl) (by rfl))⟩,
  ⟨23149, .support (SupportBatch46.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok42 (by rfl) (by rfl))⟩,
  ⟨23151, .support (SupportBatch46.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok42 (by rfl) (by rfl))⟩,
  ⟨23152, .support (SupportBatch46.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok42 (by rfl) (by rfl))⟩,
  ⟨23153, .support (SupportBatch46.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok42 (by rfl) (by rfl))⟩,
  ⟨23154, .support (SupportBatch46.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok43 (by rfl) (by rfl))⟩,
  ⟨23158, .support (SupportBatch46.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok43 (by rfl) (by rfl))⟩,
  ⟨23159, .support (SupportBatch46.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok43 (by rfl) (by rfl))⟩,
  ⟨23161, .support (SupportBatch46.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok43 (by rfl) (by rfl))⟩,
  ⟨23171, .support (SupportBatch46.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok44 (by rfl) (by rfl))⟩,
  ⟨23174, .support (SupportBatch46.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok44 (by rfl) (by rfl))⟩,
  ⟨23177, .support (SupportBatch46.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok45 (by rfl) (by rfl))⟩,
  ⟨23179, .support (SupportBatch46.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok45 (by rfl) (by rfl))⟩,
  ⟨23180, .support (SupportBatch46.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok45 (by rfl) (by rfl))⟩,
  ⟨23183, .support (SupportBatch46.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok45 (by rfl) (by rfl))⟩,
  ⟨23185, .support (SupportBatch46.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok46 (by rfl) (by rfl))⟩,
  ⟨23187, .support (SupportBatch46.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok46 (by rfl) (by rfl))⟩,
  ⟨23189, .support (SupportBatch46.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok46 (by rfl) (by rfl))⟩,
  ⟨23190, .support (SupportBatch46.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok46 (by rfl) (by rfl))⟩,
  ⟨23191, .support (SupportBatch46.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok47 (by rfl) (by rfl))⟩,
  ⟨23194, .support (SupportBatch46.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok47 (by rfl) (by rfl))⟩,
  ⟨23210, .support (SupportBatch46.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok47 (by rfl) (by rfl))⟩,
  ⟨23214, .support (SupportBatch46.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok47 (by rfl) (by rfl))⟩,
  ⟨23231, .support (SupportBatch46.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok48 (by rfl) (by rfl))⟩,
  ⟨23244, .support (SupportBatch46.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok48 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block157.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block157.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes157
