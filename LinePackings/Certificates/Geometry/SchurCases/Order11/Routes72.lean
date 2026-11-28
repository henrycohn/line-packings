module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block72
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch23
public import LinePackings.Certificates.Cases.Order11.SupportBatch24

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes72
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨11443, .support (SupportBatch23.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok38 (by rfl) (by rfl))⟩,
  ⟨11444, .support (SupportBatch23.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok38 (by rfl) (by rfl))⟩,
  ⟨11445, .support (SupportBatch23.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok38 (by rfl) (by rfl))⟩,
  ⟨11450, .support (SupportBatch23.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok38 (by rfl) (by rfl))⟩,
  ⟨11452, .support (SupportBatch23.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok39 (by rfl) (by rfl))⟩,
  ⟨11453, .support (SupportBatch23.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok39 (by rfl) (by rfl))⟩,
  ⟨11455, .support (SupportBatch23.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok39 (by rfl) (by rfl))⟩,
  ⟨11457, .support (SupportBatch23.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok40 (by rfl) (by rfl))⟩,
  ⟨11459, .support (SupportBatch23.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok40 (by rfl) (by rfl))⟩,
  ⟨11460, .support (SupportBatch23.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok40 (by rfl) (by rfl))⟩,
  ⟨11462, .support (SupportBatch23.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok40 (by rfl) (by rfl))⟩,
  ⟨11463, .support (SupportBatch23.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok41 (by rfl) (by rfl))⟩,
  ⟨11465, .support (SupportBatch23.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok41 (by rfl) (by rfl))⟩,
  ⟨11467, .support (SupportBatch23.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok41 (by rfl) (by rfl))⟩,
  ⟨11468, .support (SupportBatch23.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok41 (by rfl) (by rfl))⟩,
  ⟨11470, .support (SupportBatch23.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok42 (by rfl) (by rfl))⟩,
  ⟨11472, .support (SupportBatch23.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok42 (by rfl) (by rfl))⟩,
  ⟨11475, .support (SupportBatch23.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok42 (by rfl) (by rfl))⟩,
  ⟨11477, .support (SupportBatch23.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok43 (by rfl) (by rfl))⟩,
  ⟨11479, .support (SupportBatch23.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok43 (by rfl) (by rfl))⟩,
  ⟨11480, .support (SupportBatch23.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok43 (by rfl) (by rfl))⟩,
  ⟨11484, .support (SupportBatch23.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok43 (by rfl) (by rfl))⟩,
  ⟨11488, .support (SupportBatch23.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok44 (by rfl) (by rfl))⟩,
  ⟨11489, .support (SupportBatch23.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok44 (by rfl) (by rfl))⟩,
  ⟨11490, .support (SupportBatch23.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok44 (by rfl) (by rfl))⟩,
  ⟨11491, .support (SupportBatch23.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok44 (by rfl) (by rfl))⟩,
  ⟨11492, .support (SupportBatch23.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok45 (by rfl) (by rfl))⟩,
  ⟨11493, .support (SupportBatch23.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok45 (by rfl) (by rfl))⟩,
  ⟨11494, .support (SupportBatch23.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok45 (by rfl) (by rfl))⟩,
  ⟨11495, .support (SupportBatch23.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok45 (by rfl) (by rfl))⟩,
  ⟨11496, .support (SupportBatch23.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok46 (by rfl) (by rfl))⟩,
  ⟨11497, .support (SupportBatch23.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok46 (by rfl) (by rfl))⟩,
  ⟨11498, .support (SupportBatch23.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok46 (by rfl) (by rfl))⟩,
  ⟨11499, .support (SupportBatch23.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok46 (by rfl) (by rfl))⟩,
  ⟨11500, .support (SupportBatch23.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok47 (by rfl) (by rfl))⟩,
  ⟨11501, .support (SupportBatch23.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok47 (by rfl) (by rfl))⟩,
  ⟨11502, .support (SupportBatch23.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok47 (by rfl) (by rfl))⟩,
  ⟨11503, .support (SupportBatch23.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok47 (by rfl) (by rfl))⟩,
  ⟨11504, .support (SupportBatch23.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok48 (by rfl) (by rfl))⟩,
  ⟨11505, .support (SupportBatch23.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok48 (by rfl) (by rfl))⟩,
  ⟨11506, .support (SupportBatch23.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok48 (by rfl) (by rfl))⟩,
  ⟨11507, .support (SupportBatch23.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch23.ok48 (by rfl) (by rfl))⟩,
  ⟨11508, .support (SupportBatch23.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch23.ok49 (by rfl) (by rfl))⟩,
  ⟨11509, .support (SupportBatch23.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch23.ok49 (by rfl) (by rfl))⟩,
  ⟨11512, .support (SupportBatch23.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch23.ok49 (by rfl) (by rfl))⟩,
  ⟨11513, .support (SupportBatch24.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok0 (by rfl) (by rfl))⟩,
  ⟨11514, .support (SupportBatch24.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch24.ok0 (by rfl) (by rfl))⟩,
  ⟨11515, .support (SupportBatch24.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch24.ok0 (by rfl) (by rfl))⟩,
  ⟨11516, .support (SupportBatch24.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch24.ok0 (by rfl) (by rfl))⟩,
  ⟨11520, .support (SupportBatch24.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch24.ok1 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block72.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block72.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes72
