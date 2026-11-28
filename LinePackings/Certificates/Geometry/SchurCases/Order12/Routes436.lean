module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block436
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch85
public import LinePackings.Certificates.Cases.Order12.SupportBatch86

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes436
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨26141, .support (SupportBatch85.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok49 (by rfl) (by rfl))⟩,
  ⟨26142, .support (SupportBatch86.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok0 (by rfl) (by rfl))⟩,
  ⟨26143, .support (SupportBatch86.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok0 (by rfl) (by rfl))⟩,
  ⟨26144, .support (SupportBatch86.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok0 (by rfl) (by rfl))⟩,
  ⟨26145, .support (SupportBatch86.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok0 (by rfl) (by rfl))⟩,
  ⟨26146, .support (SupportBatch86.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok1 (by rfl) (by rfl))⟩,
  ⟨26147, .support (SupportBatch86.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok1 (by rfl) (by rfl))⟩,
  ⟨26148, .support (SupportBatch86.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok1 (by rfl) (by rfl))⟩,
  ⟨26150, .support (SupportBatch86.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok1 (by rfl) (by rfl))⟩,
  ⟨26161, .support (SupportBatch86.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok2 (by rfl) (by rfl))⟩,
  ⟨26192, .support (SupportBatch86.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok3 (by rfl) (by rfl))⟩,
  ⟨26197, .support (SupportBatch86.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok4 (by rfl) (by rfl))⟩,
  ⟨26198, .support (SupportBatch86.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok5 (by rfl) (by rfl))⟩,
  ⟨26205, .support (SupportBatch86.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok5 (by rfl) (by rfl))⟩,
  ⟨26211, .support (SupportBatch86.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok6 (by rfl) (by rfl))⟩,
  ⟨26212, .support (SupportBatch86.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok7 (by rfl) (by rfl))⟩,
  ⟨26213, .support (SupportBatch86.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok7 (by rfl) (by rfl))⟩,
  ⟨26218, .support (SupportBatch86.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok7 (by rfl) (by rfl))⟩,
  ⟨26219, .support (SupportBatch86.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok7 (by rfl) (by rfl))⟩,
  ⟨26220, .support (SupportBatch86.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok8 (by rfl) (by rfl))⟩,
  ⟨26221, .support (SupportBatch86.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok8 (by rfl) (by rfl))⟩,
  ⟨26222, .support (SupportBatch86.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok8 (by rfl) (by rfl))⟩,
  ⟨26224, .support (SupportBatch86.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok8 (by rfl) (by rfl))⟩,
  ⟨26226, .support (SupportBatch86.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok9 (by rfl) (by rfl))⟩,
  ⟨26227, .support (SupportBatch86.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok9 (by rfl) (by rfl))⟩,
  ⟨26229, .support (SupportBatch86.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok9 (by rfl) (by rfl))⟩,
  ⟨26232, .support (SupportBatch86.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok9 (by rfl) (by rfl))⟩,
  ⟨26233, .support (SupportBatch86.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch86.ok10 (by rfl) (by rfl))⟩,
  ⟨26236, .support (SupportBatch86.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch86.ok10 (by rfl) (by rfl))⟩,
  ⟨26237, .support (SupportBatch86.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch86.ok10 (by rfl) (by rfl))⟩,
  ⟨26240, .support (SupportBatch86.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch86.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block436.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block436.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes436
