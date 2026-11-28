module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block166
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch36
public import LinePackings.Certificates.Cases.Order12.SupportBatch37

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes166
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨10210, .support (SupportBatch36.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok47 (by rfl) (by rfl))⟩,
  ⟨10212, .support (SupportBatch36.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok47 (by rfl) (by rfl))⟩,
  ⟨10213, .support (SupportBatch36.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok47 (by rfl) (by rfl))⟩,
  ⟨10214, .support (SupportBatch36.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok48 (by rfl) (by rfl))⟩,
  ⟨10216, .support (SupportBatch36.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok48 (by rfl) (by rfl))⟩,
  ⟨10217, .support (SupportBatch36.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok48 (by rfl) (by rfl))⟩,
  ⟨10218, .support (SupportBatch36.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok48 (by rfl) (by rfl))⟩,
  ⟨10219, .support (SupportBatch36.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch36.ok49 (by rfl) (by rfl))⟩,
  ⟨10220, .support (SupportBatch36.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch36.ok49 (by rfl) (by rfl))⟩,
  ⟨10221, .support (SupportBatch36.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch36.ok49 (by rfl) (by rfl))⟩,
  ⟨10222, .support (SupportBatch36.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch36.ok49 (by rfl) (by rfl))⟩,
  ⟨10223, .support (SupportBatch37.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok0 (by rfl) (by rfl))⟩,
  ⟨10224, .support (SupportBatch37.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok0 (by rfl) (by rfl))⟩,
  ⟨10225, .support (SupportBatch37.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok0 (by rfl) (by rfl))⟩,
  ⟨10226, .support (SupportBatch37.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok0 (by rfl) (by rfl))⟩,
  ⟨10227, .support (SupportBatch37.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok1 (by rfl) (by rfl))⟩,
  ⟨10228, .support (SupportBatch37.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok1 (by rfl) (by rfl))⟩,
  ⟨10229, .support (SupportBatch37.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok1 (by rfl) (by rfl))⟩,
  ⟨10231, .support (SupportBatch37.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok1 (by rfl) (by rfl))⟩,
  ⟨10232, .support (SupportBatch37.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok2 (by rfl) (by rfl))⟩,
  ⟨10233, .support (SupportBatch37.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok2 (by rfl) (by rfl))⟩,
  ⟨10234, .support (SupportBatch37.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok2 (by rfl) (by rfl))⟩,
  ⟨10235, .support (SupportBatch37.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok2 (by rfl) (by rfl))⟩,
  ⟨10236, .support (SupportBatch37.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok3 (by rfl) (by rfl))⟩,
  ⟨10237, .support (SupportBatch37.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok3 (by rfl) (by rfl))⟩,
  ⟨10238, .support (SupportBatch37.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok3 (by rfl) (by rfl))⟩,
  ⟨10239, .support (SupportBatch37.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok3 (by rfl) (by rfl))⟩,
  ⟨10240, .support (SupportBatch37.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok4 (by rfl) (by rfl))⟩,
  ⟨10242, .support (SupportBatch37.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok4 (by rfl) (by rfl))⟩,
  ⟨10243, .support (SupportBatch37.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch37.ok4 (by rfl) (by rfl))⟩,
  ⟨10244, .support (SupportBatch37.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch37.ok4 (by rfl) (by rfl))⟩,
  ⟨10245, .support (SupportBatch37.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch37.ok5 (by rfl) (by rfl))⟩,
  ⟨10247, .support (SupportBatch37.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch37.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block166.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block166.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes166
