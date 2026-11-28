module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block102
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch33

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes102
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨15622, .support (SupportBatch33.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok1 (by rfl) (by rfl))⟩,
  ⟨15623, .support (SupportBatch33.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok1 (by rfl) (by rfl))⟩,
  ⟨15624, .support (SupportBatch33.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok1 (by rfl) (by rfl))⟩,
  ⟨15625, .support (SupportBatch33.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok1 (by rfl) (by rfl))⟩,
  ⟨15626, .support (SupportBatch33.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok2 (by rfl) (by rfl))⟩,
  ⟨15627, .support (SupportBatch33.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok2 (by rfl) (by rfl))⟩,
  ⟨15628, .support (SupportBatch33.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok2 (by rfl) (by rfl))⟩,
  ⟨15629, .support (SupportBatch33.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok2 (by rfl) (by rfl))⟩,
  ⟨15630, .support (SupportBatch33.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok3 (by rfl) (by rfl))⟩,
  ⟨15632, .support (SupportBatch33.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok3 (by rfl) (by rfl))⟩,
  ⟨15633, .support (SupportBatch33.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok3 (by rfl) (by rfl))⟩,
  ⟨15634, .support (SupportBatch33.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok3 (by rfl) (by rfl))⟩,
  ⟨15635, .support (SupportBatch33.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok4 (by rfl) (by rfl))⟩,
  ⟨15636, .support (SupportBatch33.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok4 (by rfl) (by rfl))⟩,
  ⟨15638, .support (SupportBatch33.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok4 (by rfl) (by rfl))⟩,
  ⟨15639, .support (SupportBatch33.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok4 (by rfl) (by rfl))⟩,
  ⟨15640, .support (SupportBatch33.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok5 (by rfl) (by rfl))⟩,
  ⟨15641, .support (SupportBatch33.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok5 (by rfl) (by rfl))⟩,
  ⟨15642, .support (SupportBatch33.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok5 (by rfl) (by rfl))⟩,
  ⟨15643, .support (SupportBatch33.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok5 (by rfl) (by rfl))⟩,
  ⟨15644, .support (SupportBatch33.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok6 (by rfl) (by rfl))⟩,
  ⟨15645, .support (SupportBatch33.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok6 (by rfl) (by rfl))⟩,
  ⟨15647, .support (SupportBatch33.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok6 (by rfl) (by rfl))⟩,
  ⟨15648, .support (SupportBatch33.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok6 (by rfl) (by rfl))⟩,
  ⟨15650, .support (SupportBatch33.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok7 (by rfl) (by rfl))⟩,
  ⟨15651, .support (SupportBatch33.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok7 (by rfl) (by rfl))⟩,
  ⟨15652, .support (SupportBatch33.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok7 (by rfl) (by rfl))⟩,
  ⟨15653, .support (SupportBatch33.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok7 (by rfl) (by rfl))⟩,
  ⟨15654, .support (SupportBatch33.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok8 (by rfl) (by rfl))⟩,
  ⟨15655, .support (SupportBatch33.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok8 (by rfl) (by rfl))⟩,
  ⟨15656, .support (SupportBatch33.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok8 (by rfl) (by rfl))⟩,
  ⟨15657, .support (SupportBatch33.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok8 (by rfl) (by rfl))⟩,
  ⟨15658, .support (SupportBatch33.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok9 (by rfl) (by rfl))⟩,
  ⟨15659, .support (SupportBatch33.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok9 (by rfl) (by rfl))⟩,
  ⟨15660, .support (SupportBatch33.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok9 (by rfl) (by rfl))⟩,
  ⟨15661, .support (SupportBatch33.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok9 (by rfl) (by rfl))⟩,
  ⟨15662, .support (SupportBatch33.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok10 (by rfl) (by rfl))⟩,
  ⟨15663, .support (SupportBatch33.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch33.ok10 (by rfl) (by rfl))⟩,
  ⟨15664, .support (SupportBatch33.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch33.ok10 (by rfl) (by rfl))⟩,
  ⟨15665, .support (SupportBatch33.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok10 (by rfl) (by rfl))⟩,
  ⟨15666, .support (SupportBatch33.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch33.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block102.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block102.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes102
