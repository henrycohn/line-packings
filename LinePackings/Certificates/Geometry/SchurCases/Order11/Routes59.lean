module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block59
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch20

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes59
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨10406, .support (SupportBatch20.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok1 (by rfl) (by rfl))⟩,
  ⟨10408, .support (SupportBatch20.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok2 (by rfl) (by rfl))⟩,
  ⟨10409, .support (SupportBatch20.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok2 (by rfl) (by rfl))⟩,
  ⟨10410, .support (SupportBatch20.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok2 (by rfl) (by rfl))⟩,
  ⟨10413, .support (SupportBatch20.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok2 (by rfl) (by rfl))⟩,
  ⟨10414, .support (SupportBatch20.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok3 (by rfl) (by rfl))⟩,
  ⟨10415, .support (SupportBatch20.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok3 (by rfl) (by rfl))⟩,
  ⟨10417, .support (SupportBatch20.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok3 (by rfl) (by rfl))⟩,
  ⟨10418, .support (SupportBatch20.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok3 (by rfl) (by rfl))⟩,
  ⟨10419, .support (SupportBatch20.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok4 (by rfl) (by rfl))⟩,
  ⟨10420, .support (SupportBatch20.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok4 (by rfl) (by rfl))⟩,
  ⟨10421, .support (SupportBatch20.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok4 (by rfl) (by rfl))⟩,
  ⟨10422, .support (SupportBatch20.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok4 (by rfl) (by rfl))⟩,
  ⟨10423, .support (SupportBatch20.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok5 (by rfl) (by rfl))⟩,
  ⟨10424, .support (SupportBatch20.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok5 (by rfl) (by rfl))⟩,
  ⟨10425, .support (SupportBatch20.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok5 (by rfl) (by rfl))⟩,
  ⟨10426, .support (SupportBatch20.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok5 (by rfl) (by rfl))⟩,
  ⟨10427, .support (SupportBatch20.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok6 (by rfl) (by rfl))⟩,
  ⟨10429, .support (SupportBatch20.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok6 (by rfl) (by rfl))⟩,
  ⟨10431, .support (SupportBatch20.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok6 (by rfl) (by rfl))⟩,
  ⟨10437, .support (SupportBatch20.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok6 (by rfl) (by rfl))⟩,
  ⟨10439, .support (SupportBatch20.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok7 (by rfl) (by rfl))⟩,
  ⟨10440, .support (SupportBatch20.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok7 (by rfl) (by rfl))⟩,
  ⟨10442, .support (SupportBatch20.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok7 (by rfl) (by rfl))⟩,
  ⟨10444, .support (SupportBatch20.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok7 (by rfl) (by rfl))⟩,
  ⟨10445, .support (SupportBatch20.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok8 (by rfl) (by rfl))⟩,
  ⟨10446, .support (SupportBatch20.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok8 (by rfl) (by rfl))⟩,
  ⟨10447, .support (SupportBatch20.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok8 (by rfl) (by rfl))⟩,
  ⟨10448, .support (SupportBatch20.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok8 (by rfl) (by rfl))⟩,
  ⟨10452, .support (SupportBatch20.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok9 (by rfl) (by rfl))⟩,
  ⟨10454, .support (SupportBatch20.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok9 (by rfl) (by rfl))⟩,
  ⟨10458, .support (SupportBatch20.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok9 (by rfl) (by rfl))⟩,
  ⟨10460, .support (SupportBatch20.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok9 (by rfl) (by rfl))⟩,
  ⟨10461, .support (SupportBatch20.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok10 (by rfl) (by rfl))⟩,
  ⟨10462, .support (SupportBatch20.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok10 (by rfl) (by rfl))⟩,
  ⟨10464, .support (SupportBatch20.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok10 (by rfl) (by rfl))⟩,
  ⟨10465, .support (SupportBatch20.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok11 (by rfl) (by rfl))⟩,
  ⟨10466, .support (SupportBatch20.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok11 (by rfl) (by rfl))⟩,
  ⟨10467, .support (SupportBatch20.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok11 (by rfl) (by rfl))⟩,
  ⟨10468, .support (SupportBatch20.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok11 (by rfl) (by rfl))⟩,
  ⟨10469, .support (SupportBatch20.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok12 (by rfl) (by rfl))⟩,
  ⟨10470, .support (SupportBatch20.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok12 (by rfl) (by rfl))⟩,
  ⟨10472, .support (SupportBatch20.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok12 (by rfl) (by rfl))⟩,
  ⟨10473, .support (SupportBatch20.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch20.ok12 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block59.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block59.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes59
