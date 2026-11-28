module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block197
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch55
public import LinePackings.Certificates.Cases.Order11.SupportBatch56

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes197
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨34437, .support (SupportBatch55.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok37 (by rfl) (by rfl))⟩,
  ⟨34438, .support (SupportBatch55.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok37 (by rfl) (by rfl))⟩,
  ⟨34439, .support (SupportBatch55.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok37 (by rfl) (by rfl))⟩,
  ⟨34440, .support (SupportBatch55.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok38 (by rfl) (by rfl))⟩,
  ⟨34463, .support (SupportBatch55.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok39 (by rfl) (by rfl))⟩,
  ⟨34471, .support (SupportBatch55.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok40 (by rfl) (by rfl))⟩,
  ⟨34476, .support (SupportBatch55.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok40 (by rfl) (by rfl))⟩,
  ⟨34477, .support (SupportBatch55.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok40 (by rfl) (by rfl))⟩,
  ⟨34478, .support (SupportBatch55.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok41 (by rfl) (by rfl))⟩,
  ⟨34481, .support (SupportBatch55.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok41 (by rfl) (by rfl))⟩,
  ⟨34482, .support (SupportBatch55.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok41 (by rfl) (by rfl))⟩,
  ⟨34487, .support (SupportBatch55.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok41 (by rfl) (by rfl))⟩,
  ⟨34493, .support (SupportBatch55.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok42 (by rfl) (by rfl))⟩,
  ⟨34494, .support (SupportBatch55.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok42 (by rfl) (by rfl))⟩,
  ⟨34496, .support (SupportBatch55.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok42 (by rfl) (by rfl))⟩,
  ⟨34511, .support (SupportBatch55.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok44 (by rfl) (by rfl))⟩,
  ⟨34517, .support (SupportBatch55.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok44 (by rfl) (by rfl))⟩,
  ⟨34518, .support (SupportBatch55.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok45 (by rfl) (by rfl))⟩,
  ⟨34519, .support (SupportBatch55.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok45 (by rfl) (by rfl))⟩,
  ⟨34521, .support (SupportBatch55.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok45 (by rfl) (by rfl))⟩,
  ⟨34524, .support (SupportBatch55.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok45 (by rfl) (by rfl))⟩,
  ⟨34528, .support (SupportBatch55.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok46 (by rfl) (by rfl))⟩,
  ⟨34538, .support (SupportBatch55.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok46 (by rfl) (by rfl))⟩,
  ⟨34539, .support (SupportBatch55.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok47 (by rfl) (by rfl))⟩,
  ⟨34541, .support (SupportBatch55.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok47 (by rfl) (by rfl))⟩,
  ⟨34542, .support (SupportBatch55.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok47 (by rfl) (by rfl))⟩,
  ⟨34543, .support (SupportBatch55.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok47 (by rfl) (by rfl))⟩,
  ⟨34549, .support (SupportBatch55.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok48 (by rfl) (by rfl))⟩,
  ⟨34550, .support (SupportBatch55.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok48 (by rfl) (by rfl))⟩,
  ⟨34551, .support (SupportBatch55.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok48 (by rfl) (by rfl))⟩,
  ⟨34552, .support (SupportBatch55.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch55.ok49 (by rfl) (by rfl))⟩,
  ⟨34556, .support (SupportBatch55.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch55.ok49 (by rfl) (by rfl))⟩,
  ⟨34559, .support (SupportBatch55.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch55.ok49 (by rfl) (by rfl))⟩,
  ⟨34560, .support (SupportBatch55.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch55.ok49 (by rfl) (by rfl))⟩,
  ⟨34561, .support (SupportBatch56.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok0 (by rfl) (by rfl))⟩,
  ⟨34564, .support (SupportBatch56.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok0 (by rfl) (by rfl))⟩,
  ⟨34565, .support (SupportBatch56.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok0 (by rfl) (by rfl))⟩,
  ⟨34566, .support (SupportBatch56.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok0 (by rfl) (by rfl))⟩,
  ⟨34567, .support (SupportBatch56.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok1 (by rfl) (by rfl))⟩,
  ⟨34568, .support (SupportBatch56.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok1 (by rfl) (by rfl))⟩,
  ⟨34569, .support (SupportBatch56.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok1 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block197.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block197.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes197
