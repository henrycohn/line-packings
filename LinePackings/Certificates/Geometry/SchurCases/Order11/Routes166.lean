module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block166
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch48

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes166
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨24134, .support (SupportBatch48.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok24 (by rfl) (by rfl))⟩,
  ⟨24135, .support (SupportBatch48.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok25 (by rfl) (by rfl))⟩,
  ⟨24136, .support (SupportBatch48.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok25 (by rfl) (by rfl))⟩,
  ⟨24141, .support (SupportBatch48.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok25 (by rfl) (by rfl))⟩,
  ⟨24142, .support (SupportBatch48.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok26 (by rfl) (by rfl))⟩,
  ⟨24143, .support (SupportBatch48.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok26 (by rfl) (by rfl))⟩,
  ⟨24146, .support (SupportBatch48.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok26 (by rfl) (by rfl))⟩,
  ⟨24147, .support (SupportBatch48.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok26 (by rfl) (by rfl))⟩,
  ⟨24149, .support (SupportBatch48.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok27 (by rfl) (by rfl))⟩,
  ⟨24153, .support (SupportBatch48.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok27 (by rfl) (by rfl))⟩,
  ⟨24166, .support (SupportBatch48.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok29 (by rfl) (by rfl))⟩,
  ⟨24168, .support (SupportBatch48.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok29 (by rfl) (by rfl))⟩,
  ⟨24171, .support (SupportBatch48.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok30 (by rfl) (by rfl))⟩,
  ⟨24172, .support (SupportBatch48.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok30 (by rfl) (by rfl))⟩,
  ⟨24173, .support (SupportBatch48.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok30 (by rfl) (by rfl))⟩,
  ⟨24176, .support (SupportBatch48.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok31 (by rfl) (by rfl))⟩,
  ⟨24177, .support (SupportBatch48.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok31 (by rfl) (by rfl))⟩,
  ⟨24179, .support (SupportBatch48.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok31 (by rfl) (by rfl))⟩,
  ⟨24182, .support (SupportBatch48.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok32 (by rfl) (by rfl))⟩,
  ⟨24184, .support (SupportBatch48.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok32 (by rfl) (by rfl))⟩,
  ⟨24186, .support (SupportBatch48.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok32 (by rfl) (by rfl))⟩,
  ⟨24188, .support (SupportBatch48.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok33 (by rfl) (by rfl))⟩,
  ⟨24190, .support (SupportBatch48.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok33 (by rfl) (by rfl))⟩,
  ⟨24192, .support (SupportBatch48.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok33 (by rfl) (by rfl))⟩,
  ⟨24201, .support (SupportBatch48.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok34 (by rfl) (by rfl))⟩,
  ⟨24203, .support (SupportBatch48.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok34 (by rfl) (by rfl))⟩,
  ⟨24204, .support (SupportBatch48.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok34 (by rfl) (by rfl))⟩,
  ⟨24205, .support (SupportBatch48.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok35 (by rfl) (by rfl))⟩,
  ⟨24206, .support (SupportBatch48.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok35 (by rfl) (by rfl))⟩,
  ⟨24207, .support (SupportBatch48.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok35 (by rfl) (by rfl))⟩,
  ⟨24210, .support (SupportBatch48.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok36 (by rfl) (by rfl))⟩,
  ⟨24211, .support (SupportBatch48.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok36 (by rfl) (by rfl))⟩,
  ⟨24212, .support (SupportBatch48.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok36 (by rfl) (by rfl))⟩,
  ⟨24213, .support (SupportBatch48.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok37 (by rfl) (by rfl))⟩,
  ⟨24214, .support (SupportBatch48.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok37 (by rfl) (by rfl))⟩,
  ⟨24216, .support (SupportBatch48.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok37 (by rfl) (by rfl))⟩,
  ⟨24217, .support (SupportBatch48.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok37 (by rfl) (by rfl))⟩,
  ⟨24218, .support (SupportBatch48.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok38 (by rfl) (by rfl))⟩,
  ⟨24219, .support (SupportBatch48.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok38 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block166.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block166.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes166
