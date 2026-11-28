module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block58
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch19
public import LinePackings.Certificates.Cases.Order11.SupportBatch20

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes58
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨10323, .support (SupportBatch19.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok38 (by rfl) (by rfl))⟩,
  ⟨10324, .support (SupportBatch19.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok38 (by rfl) (by rfl))⟩,
  ⟨10325, .support (SupportBatch19.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok38 (by rfl) (by rfl))⟩,
  ⟨10326, .support (SupportBatch19.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok39 (by rfl) (by rfl))⟩,
  ⟨10327, .support (SupportBatch19.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok39 (by rfl) (by rfl))⟩,
  ⟨10331, .support (SupportBatch19.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok39 (by rfl) (by rfl))⟩,
  ⟨10332, .support (SupportBatch19.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok40 (by rfl) (by rfl))⟩,
  ⟨10333, .support (SupportBatch19.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok40 (by rfl) (by rfl))⟩,
  ⟨10334, .support (SupportBatch19.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok40 (by rfl) (by rfl))⟩,
  ⟨10337, .support (SupportBatch19.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok41 (by rfl) (by rfl))⟩,
  ⟨10338, .support (SupportBatch19.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok41 (by rfl) (by rfl))⟩,
  ⟨10339, .support (SupportBatch19.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok41 (by rfl) (by rfl))⟩,
  ⟨10340, .support (SupportBatch19.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok41 (by rfl) (by rfl))⟩,
  ⟨10343, .support (SupportBatch19.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok42 (by rfl) (by rfl))⟩,
  ⟨10344, .support (SupportBatch19.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok42 (by rfl) (by rfl))⟩,
  ⟨10345, .support (SupportBatch19.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok42 (by rfl) (by rfl))⟩,
  ⟨10355, .support (SupportBatch19.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok43 (by rfl) (by rfl))⟩,
  ⟨10356, .support (SupportBatch19.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok43 (by rfl) (by rfl))⟩,
  ⟨10357, .support (SupportBatch19.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok43 (by rfl) (by rfl))⟩,
  ⟨10359, .support (SupportBatch19.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok44 (by rfl) (by rfl))⟩,
  ⟨10360, .support (SupportBatch19.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok44 (by rfl) (by rfl))⟩,
  ⟨10362, .support (SupportBatch19.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok44 (by rfl) (by rfl))⟩,
  ⟨10365, .support (SupportBatch19.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok44 (by rfl) (by rfl))⟩,
  ⟨10367, .support (SupportBatch19.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok45 (by rfl) (by rfl))⟩,
  ⟨10368, .support (SupportBatch19.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok45 (by rfl) (by rfl))⟩,
  ⟨10375, .support (SupportBatch19.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok45 (by rfl) (by rfl))⟩,
  ⟨10376, .support (SupportBatch19.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok46 (by rfl) (by rfl))⟩,
  ⟨10377, .support (SupportBatch19.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok46 (by rfl) (by rfl))⟩,
  ⟨10378, .support (SupportBatch19.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok46 (by rfl) (by rfl))⟩,
  ⟨10379, .support (SupportBatch19.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok46 (by rfl) (by rfl))⟩,
  ⟨10380, .support (SupportBatch19.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok47 (by rfl) (by rfl))⟩,
  ⟨10381, .support (SupportBatch19.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok47 (by rfl) (by rfl))⟩,
  ⟨10382, .support (SupportBatch19.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok47 (by rfl) (by rfl))⟩,
  ⟨10384, .support (SupportBatch19.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch19.ok47 (by rfl) (by rfl))⟩,
  ⟨10389, .support (SupportBatch19.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok48 (by rfl) (by rfl))⟩,
  ⟨10391, .support (SupportBatch19.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok48 (by rfl) (by rfl))⟩,
  ⟨10392, .support (SupportBatch19.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch19.ok48 (by rfl) (by rfl))⟩,
  ⟨10393, .support (SupportBatch19.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch19.ok49 (by rfl) (by rfl))⟩,
  ⟨10395, .support (SupportBatch19.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch19.ok49 (by rfl) (by rfl))⟩,
  ⟨10398, .support (SupportBatch20.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok0 (by rfl) (by rfl))⟩,
  ⟨10399, .support (SupportBatch20.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok0 (by rfl) (by rfl))⟩,
  ⟨10403, .support (SupportBatch20.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch20.ok1 (by rfl) (by rfl))⟩,
  ⟨10404, .support (SupportBatch20.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch20.ok1 (by rfl) (by rfl))⟩,
  ⟨10405, .support (SupportBatch20.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch20.ok1 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block58.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block58.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes58
