module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block13
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch3

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes13
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨982, .support (SupportBatch3.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok35 (by rfl) (by rfl))⟩,
  ⟨985, .support (SupportBatch3.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok36 (by rfl) (by rfl))⟩,
  ⟨986, .support (SupportBatch3.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok36 (by rfl) (by rfl))⟩,
  ⟨987, .support (SupportBatch3.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok36 (by rfl) (by rfl))⟩,
  ⟨989, .support (SupportBatch3.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok36 (by rfl) (by rfl))⟩,
  ⟨990, .support (SupportBatch3.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok37 (by rfl) (by rfl))⟩,
  ⟨991, .support (SupportBatch3.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok37 (by rfl) (by rfl))⟩,
  ⟨992, .support (SupportBatch3.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok37 (by rfl) (by rfl))⟩,
  ⟨994, .support (SupportBatch3.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok37 (by rfl) (by rfl))⟩,
  ⟨995, .support (SupportBatch3.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok38 (by rfl) (by rfl))⟩,
  ⟨999, .support (SupportBatch3.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok38 (by rfl) (by rfl))⟩,
  ⟨1002, .support (SupportBatch3.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok38 (by rfl) (by rfl))⟩,
  ⟨1004, .support (SupportBatch3.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok39 (by rfl) (by rfl))⟩,
  ⟨1005, .support (SupportBatch3.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok39 (by rfl) (by rfl))⟩,
  ⟨1006, .support (SupportBatch3.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok39 (by rfl) (by rfl))⟩,
  ⟨1007, .support (SupportBatch3.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok39 (by rfl) (by rfl))⟩,
  ⟨1009, .support (SupportBatch3.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok40 (by rfl) (by rfl))⟩,
  ⟨1010, .support (SupportBatch3.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok40 (by rfl) (by rfl))⟩,
  ⟨1012, .support (SupportBatch3.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok40 (by rfl) (by rfl))⟩,
  ⟨1019, .support (SupportBatch3.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok40 (by rfl) (by rfl))⟩,
  ⟨1020, .support (SupportBatch3.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok41 (by rfl) (by rfl))⟩,
  ⟨1023, .support (SupportBatch3.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok41 (by rfl) (by rfl))⟩,
  ⟨1027, .support (SupportBatch3.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok41 (by rfl) (by rfl))⟩,
  ⟨1032, .support (SupportBatch3.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok41 (by rfl) (by rfl))⟩,
  ⟨1033, .support (SupportBatch3.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok42 (by rfl) (by rfl))⟩,
  ⟨1034, .support (SupportBatch3.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok42 (by rfl) (by rfl))⟩,
  ⟨1035, .support (SupportBatch3.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok42 (by rfl) (by rfl))⟩,
  ⟨1036, .support (SupportBatch3.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok42 (by rfl) (by rfl))⟩,
  ⟨1037, .support (SupportBatch3.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok43 (by rfl) (by rfl))⟩,
  ⟨1038, .support (SupportBatch3.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok43 (by rfl) (by rfl))⟩,
  ⟨1039, .support (SupportBatch3.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok43 (by rfl) (by rfl))⟩,
  ⟨1040, .support (SupportBatch3.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok43 (by rfl) (by rfl))⟩,
  ⟨1041, .support (SupportBatch3.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok44 (by rfl) (by rfl))⟩,
  ⟨1049, .support (SupportBatch3.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok45 (by rfl) (by rfl))⟩,
  ⟨1050, .support (SupportBatch3.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok45 (by rfl) (by rfl))⟩,
  ⟨1052, .support (SupportBatch3.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok46 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block13.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block13.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes13
