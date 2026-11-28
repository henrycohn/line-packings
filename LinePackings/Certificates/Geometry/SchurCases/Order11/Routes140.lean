module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block140
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch42
public import LinePackings.Certificates.Cases.Order11.SupportBatch43

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes140
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨19298, .support (SupportBatch42.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok44 (by rfl) (by rfl))⟩,
  ⟨19300, .support (SupportBatch42.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok44 (by rfl) (by rfl))⟩,
  ⟨19301, .support (SupportBatch42.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok44 (by rfl) (by rfl))⟩,
  ⟨19310, .support (SupportBatch42.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok44 (by rfl) (by rfl))⟩,
  ⟨19312, .support (SupportBatch42.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok45 (by rfl) (by rfl))⟩,
  ⟨19331, .support (SupportBatch42.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok45 (by rfl) (by rfl))⟩,
  ⟨19333, .support (SupportBatch42.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok45 (by rfl) (by rfl))⟩,
  ⟨19335, .support (SupportBatch42.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok45 (by rfl) (by rfl))⟩,
  ⟨19336, .support (SupportBatch42.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok46 (by rfl) (by rfl))⟩,
  ⟨19337, .support (SupportBatch42.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok46 (by rfl) (by rfl))⟩,
  ⟨19340, .support (SupportBatch42.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok46 (by rfl) (by rfl))⟩,
  ⟨19341, .support (SupportBatch42.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok46 (by rfl) (by rfl))⟩,
  ⟨19343, .support (SupportBatch42.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok47 (by rfl) (by rfl))⟩,
  ⟨19345, .support (SupportBatch42.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok47 (by rfl) (by rfl))⟩,
  ⟨19346, .support (SupportBatch42.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok47 (by rfl) (by rfl))⟩,
  ⟨19351, .support (SupportBatch42.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok47 (by rfl) (by rfl))⟩,
  ⟨19352, .support (SupportBatch42.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok48 (by rfl) (by rfl))⟩,
  ⟨19357, .support (SupportBatch42.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok48 (by rfl) (by rfl))⟩,
  ⟨19360, .support (SupportBatch42.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch42.ok48 (by rfl) (by rfl))⟩,
  ⟨19363, .support (SupportBatch42.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch42.ok48 (by rfl) (by rfl))⟩,
  ⟨19376, .support (SupportBatch42.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch42.ok49 (by rfl) (by rfl))⟩,
  ⟨19381, .support (SupportBatch42.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch42.ok49 (by rfl) (by rfl))⟩,
  ⟨19383, .support (SupportBatch43.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok0 (by rfl) (by rfl))⟩,
  ⟨19386, .support (SupportBatch43.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok0 (by rfl) (by rfl))⟩,
  ⟨19387, .support (SupportBatch43.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok0 (by rfl) (by rfl))⟩,
  ⟨19388, .support (SupportBatch43.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok1 (by rfl) (by rfl))⟩,
  ⟨19391, .support (SupportBatch43.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok1 (by rfl) (by rfl))⟩,
  ⟨19393, .support (SupportBatch43.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok1 (by rfl) (by rfl))⟩,
  ⟨19395, .support (SupportBatch43.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok1 (by rfl) (by rfl))⟩,
  ⟨19397, .support (SupportBatch43.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok2 (by rfl) (by rfl))⟩,
  ⟨19400, .support (SupportBatch43.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok2 (by rfl) (by rfl))⟩,
  ⟨19401, .support (SupportBatch43.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok2 (by rfl) (by rfl))⟩,
  ⟨19402, .support (SupportBatch43.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok3 (by rfl) (by rfl))⟩,
  ⟨19408, .support (SupportBatch43.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok3 (by rfl) (by rfl))⟩,
  ⟨19412, .support (SupportBatch43.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok4 (by rfl) (by rfl))⟩,
  ⟨19414, .support (SupportBatch43.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok4 (by rfl) (by rfl))⟩,
  ⟨19421, .support (SupportBatch43.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok5 (by rfl) (by rfl))⟩,
  ⟨19423, .support (SupportBatch43.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok5 (by rfl) (by rfl))⟩,
  ⟨19425, .support (SupportBatch43.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok5 (by rfl) (by rfl))⟩,
  ⟨19426, .support (SupportBatch43.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok5 (by rfl) (by rfl))⟩,
  ⟨19428, .support (SupportBatch43.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok6 (by rfl) (by rfl))⟩,
  ⟨19432, .support (SupportBatch43.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch43.ok6 (by rfl) (by rfl))⟩,
  ⟨19437, .support (SupportBatch43.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch43.ok6 (by rfl) (by rfl))⟩,
  ⟨19444, .support (SupportBatch43.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch43.ok6 (by rfl) (by rfl))⟩,
  ⟨19445, .support (SupportBatch43.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch43.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block140.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block140.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes140
