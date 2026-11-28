module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block246
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch51
public import LinePackings.Certificates.Cases.Order12.SupportBatch52

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes246
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨14094, .support (SupportBatch51.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok42 (by rfl) (by rfl))⟩,
  ⟨14097, .support (SupportBatch51.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok42 (by rfl) (by rfl))⟩,
  ⟨14099, .support (SupportBatch51.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok42 (by rfl) (by rfl))⟩,
  ⟨14100, .support (SupportBatch51.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok42 (by rfl) (by rfl))⟩,
  ⟨14102, .support (SupportBatch51.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok43 (by rfl) (by rfl))⟩,
  ⟨14103, .support (SupportBatch51.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok43 (by rfl) (by rfl))⟩,
  ⟨14105, .support (SupportBatch51.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok43 (by rfl) (by rfl))⟩,
  ⟨14118, .support (SupportBatch51.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok43 (by rfl) (by rfl))⟩,
  ⟨14122, .support (SupportBatch51.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok44 (by rfl) (by rfl))⟩,
  ⟨14123, .support (SupportBatch51.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok44 (by rfl) (by rfl))⟩,
  ⟨14124, .support (SupportBatch51.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok44 (by rfl) (by rfl))⟩,
  ⟨14128, .support (SupportBatch51.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok44 (by rfl) (by rfl))⟩,
  ⟨14132, .support (SupportBatch51.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok45 (by rfl) (by rfl))⟩,
  ⟨14139, .support (SupportBatch51.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok45 (by rfl) (by rfl))⟩,
  ⟨14142, .support (SupportBatch51.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok45 (by rfl) (by rfl))⟩,
  ⟨14144, .support (SupportBatch51.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok45 (by rfl) (by rfl))⟩,
  ⟨14148, .support (SupportBatch51.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok46 (by rfl) (by rfl))⟩,
  ⟨14149, .support (SupportBatch51.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok46 (by rfl) (by rfl))⟩,
  ⟨14150, .support (SupportBatch51.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok46 (by rfl) (by rfl))⟩,
  ⟨14152, .support (SupportBatch51.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok46 (by rfl) (by rfl))⟩,
  ⟨14153, .support (SupportBatch51.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok47 (by rfl) (by rfl))⟩,
  ⟨14154, .support (SupportBatch51.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok47 (by rfl) (by rfl))⟩,
  ⟨14156, .support (SupportBatch51.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok47 (by rfl) (by rfl))⟩,
  ⟨14158, .support (SupportBatch51.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok48 (by rfl) (by rfl))⟩,
  ⟨14160, .support (SupportBatch51.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok48 (by rfl) (by rfl))⟩,
  ⟨14164, .support (SupportBatch51.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok48 (by rfl) (by rfl))⟩,
  ⟨14167, .support (SupportBatch51.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok49 (by rfl) (by rfl))⟩,
  ⟨14168, .support (SupportBatch51.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok49 (by rfl) (by rfl))⟩,
  ⟨14169, .support (SupportBatch51.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok49 (by rfl) (by rfl))⟩,
  ⟨14171, .support (SupportBatch51.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok49 (by rfl) (by rfl))⟩,
  ⟨14175, .support (SupportBatch52.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok0 (by rfl) (by rfl))⟩,
  ⟨14178, .support (SupportBatch52.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok0 (by rfl) (by rfl))⟩,
  ⟨14180, .support (SupportBatch52.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok0 (by rfl) (by rfl))⟩,
  ⟨14184, .support (SupportBatch52.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok0 (by rfl) (by rfl))⟩,
  ⟨14185, .support (SupportBatch52.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok1 (by rfl) (by rfl))⟩,
  ⟨14189, .support (SupportBatch52.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok1 (by rfl) (by rfl))⟩,
  ⟨14190, .support (SupportBatch52.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok1 (by rfl) (by rfl))⟩,
  ⟨14191, .support (SupportBatch52.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok1 (by rfl) (by rfl))⟩,
  ⟨14193, .support (SupportBatch52.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok2 (by rfl) (by rfl))⟩,
  ⟨14194, .support (SupportBatch52.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok2 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block246.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block246.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes246
