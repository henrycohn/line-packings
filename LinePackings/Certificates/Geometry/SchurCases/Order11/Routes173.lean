module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block173
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch49
public import LinePackings.Certificates.Cases.Order11.SupportBatch50

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes173
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨24927, .support (SupportBatch49.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok45 (by rfl) (by rfl))⟩,
  ⟨24928, .support (SupportBatch49.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok45 (by rfl) (by rfl))⟩,
  ⟨24929, .support (SupportBatch49.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok45 (by rfl) (by rfl))⟩,
  ⟨24932, .support (SupportBatch49.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok45 (by rfl) (by rfl))⟩,
  ⟨24937, .support (SupportBatch49.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok46 (by rfl) (by rfl))⟩,
  ⟨24938, .support (SupportBatch49.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok46 (by rfl) (by rfl))⟩,
  ⟨24940, .support (SupportBatch49.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok46 (by rfl) (by rfl))⟩,
  ⟨24967, .support (SupportBatch49.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok48 (by rfl) (by rfl))⟩,
  ⟨24968, .support (SupportBatch49.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok48 (by rfl) (by rfl))⟩,
  ⟨24969, .support (SupportBatch49.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok48 (by rfl) (by rfl))⟩,
  ⟨24970, .support (SupportBatch49.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok48 (by rfl) (by rfl))⟩,
  ⟨24972, .support (SupportBatch49.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch49.ok49 (by rfl) (by rfl))⟩,
  ⟨24973, .support (SupportBatch49.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch49.ok49 (by rfl) (by rfl))⟩,
  ⟨24974, .support (SupportBatch49.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch49.ok49 (by rfl) (by rfl))⟩,
  ⟨24975, .support (SupportBatch49.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch49.ok49 (by rfl) (by rfl))⟩,
  ⟨24976, .support (SupportBatch50.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok0 (by rfl) (by rfl))⟩,
  ⟨24977, .support (SupportBatch50.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok0 (by rfl) (by rfl))⟩,
  ⟨24978, .support (SupportBatch50.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok0 (by rfl) (by rfl))⟩,
  ⟨24979, .support (SupportBatch50.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok0 (by rfl) (by rfl))⟩,
  ⟨24980, .support (SupportBatch50.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok1 (by rfl) (by rfl))⟩,
  ⟨24981, .support (SupportBatch50.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok1 (by rfl) (by rfl))⟩,
  ⟨24982, .support (SupportBatch50.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok1 (by rfl) (by rfl))⟩,
  ⟨24983, .support (SupportBatch50.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok1 (by rfl) (by rfl))⟩,
  ⟨24985, .support (SupportBatch50.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok2 (by rfl) (by rfl))⟩,
  ⟨24986, .support (SupportBatch50.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok2 (by rfl) (by rfl))⟩,
  ⟨24987, .support (SupportBatch50.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok2 (by rfl) (by rfl))⟩,
  ⟨24993, .support (SupportBatch50.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok3 (by rfl) (by rfl))⟩,
  ⟨25022, .support (SupportBatch50.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok3 (by rfl) (by rfl))⟩,
  ⟨25023, .support (SupportBatch50.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok3 (by rfl) (by rfl))⟩,
  ⟨25027, .support (SupportBatch50.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok4 (by rfl) (by rfl))⟩,
  ⟨25030, .support (SupportBatch50.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok4 (by rfl) (by rfl))⟩,
  ⟨25033, .support (SupportBatch50.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok4 (by rfl) (by rfl))⟩,
  ⟨25036, .support (SupportBatch50.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok5 (by rfl) (by rfl))⟩,
  ⟨25038, .support (SupportBatch50.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok5 (by rfl) (by rfl))⟩,
  ⟨25048, .support (SupportBatch50.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok5 (by rfl) (by rfl))⟩,
  ⟨25050, .support (SupportBatch50.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok5 (by rfl) (by rfl))⟩,
  ⟨25051, .support (SupportBatch50.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok6 (by rfl) (by rfl))⟩,
  ⟨25052, .support (SupportBatch50.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok6 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block173.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block173.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes173
