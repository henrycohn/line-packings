module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block38
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch13
public import LinePackings.Certificates.Cases.Order11.SupportBatch14

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes38
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨7096, .support (SupportBatch13.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok32 (by rfl) (by rfl))⟩,
  ⟨7105, .support (SupportBatch13.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok33 (by rfl) (by rfl))⟩,
  ⟨7106, .support (SupportBatch13.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok33 (by rfl) (by rfl))⟩,
  ⟨7108, .support (SupportBatch13.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok33 (by rfl) (by rfl))⟩,
  ⟨7109, .support (SupportBatch13.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok33 (by rfl) (by rfl))⟩,
  ⟨7111, .support (SupportBatch13.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok34 (by rfl) (by rfl))⟩,
  ⟨7112, .support (SupportBatch13.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok34 (by rfl) (by rfl))⟩,
  ⟨7119, .support (SupportBatch13.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok34 (by rfl) (by rfl))⟩,
  ⟨7143, .support (SupportBatch13.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok34 (by rfl) (by rfl))⟩,
  ⟨7145, .support (SupportBatch13.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok35 (by rfl) (by rfl))⟩,
  ⟨7146, .support (SupportBatch13.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok35 (by rfl) (by rfl))⟩,
  ⟨7148, .support (SupportBatch13.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok35 (by rfl) (by rfl))⟩,
  ⟨7157, .support (SupportBatch13.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok35 (by rfl) (by rfl))⟩,
  ⟨7162, .support (SupportBatch13.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok36 (by rfl) (by rfl))⟩,
  ⟨7164, .support (SupportBatch13.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok36 (by rfl) (by rfl))⟩,
  ⟨7176, .support (SupportBatch13.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok36 (by rfl) (by rfl))⟩,
  ⟨7183, .support (SupportBatch13.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok37 (by rfl) (by rfl))⟩,
  ⟨7184, .support (SupportBatch13.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok37 (by rfl) (by rfl))⟩,
  ⟨7192, .support (SupportBatch13.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok38 (by rfl) (by rfl))⟩,
  ⟨7195, .support (SupportBatch13.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok38 (by rfl) (by rfl))⟩,
  ⟨7254, .support (SupportBatch13.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok39 (by rfl) (by rfl))⟩,
  ⟨7256, .support (SupportBatch13.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok39 (by rfl) (by rfl))⟩,
  ⟨7259, .support (SupportBatch13.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok39 (by rfl) (by rfl))⟩,
  ⟨7261, .support (SupportBatch13.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok39 (by rfl) (by rfl))⟩,
  ⟨7263, .support (SupportBatch13.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok40 (by rfl) (by rfl))⟩,
  ⟨7264, .support (SupportBatch13.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok40 (by rfl) (by rfl))⟩,
  ⟨7267, .support (SupportBatch13.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok40 (by rfl) (by rfl))⟩,
  ⟨7272, .support (SupportBatch13.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok40 (by rfl) (by rfl))⟩,
  ⟨7276, .support (SupportBatch13.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok41 (by rfl) (by rfl))⟩,
  ⟨7279, .support (SupportBatch13.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok41 (by rfl) (by rfl))⟩,
  ⟨7288, .support (SupportBatch13.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok41 (by rfl) (by rfl))⟩,
  ⟨7291, .support (SupportBatch13.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok41 (by rfl) (by rfl))⟩,
  ⟨7297, .support (SupportBatch13.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok42 (by rfl) (by rfl))⟩,
  ⟨7299, .support (SupportBatch13.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok42 (by rfl) (by rfl))⟩,
  ⟨7304, .support (SupportBatch13.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok42 (by rfl) (by rfl))⟩,
  ⟨7308, .support (SupportBatch13.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok42 (by rfl) (by rfl))⟩,
  ⟨7309, .support (SupportBatch13.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok43 (by rfl) (by rfl))⟩,
  ⟨7318, .support (SupportBatch13.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok43 (by rfl) (by rfl))⟩,
  ⟨7324, .support (SupportBatch13.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok43 (by rfl) (by rfl))⟩,
  ⟨7331, .support (SupportBatch13.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok44 (by rfl) (by rfl))⟩,
  ⟨7332, .support (SupportBatch13.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok44 (by rfl) (by rfl))⟩,
  ⟨7333, .support (SupportBatch13.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok44 (by rfl) (by rfl))⟩,
  ⟨7360, .support (SupportBatch13.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok44 (by rfl) (by rfl))⟩,
  ⟨7361, .support (SupportBatch13.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok45 (by rfl) (by rfl))⟩,
  ⟨7362, .support (SupportBatch13.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok45 (by rfl) (by rfl))⟩,
  ⟨7363, .support (SupportBatch13.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok45 (by rfl) (by rfl))⟩,
  ⟨7364, .support (SupportBatch13.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok45 (by rfl) (by rfl))⟩,
  ⟨7365, .support (SupportBatch13.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok46 (by rfl) (by rfl))⟩,
  ⟨7366, .support (SupportBatch13.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok46 (by rfl) (by rfl))⟩,
  ⟨7367, .support (SupportBatch13.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok46 (by rfl) (by rfl))⟩,
  ⟨7368, .support (SupportBatch13.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok46 (by rfl) (by rfl))⟩,
  ⟨7369, .support (SupportBatch13.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok47 (by rfl) (by rfl))⟩,
  ⟨7370, .support (SupportBatch13.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok47 (by rfl) (by rfl))⟩,
  ⟨7371, .support (SupportBatch13.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok47 (by rfl) (by rfl))⟩,
  ⟨7372, .support (SupportBatch13.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok47 (by rfl) (by rfl))⟩,
  ⟨7373, .support (SupportBatch13.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok48 (by rfl) (by rfl))⟩,
  ⟨7374, .support (SupportBatch13.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok48 (by rfl) (by rfl))⟩,
  ⟨7375, .support (SupportBatch13.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok48 (by rfl) (by rfl))⟩,
  ⟨7376, .support (SupportBatch13.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok48 (by rfl) (by rfl))⟩,
  ⟨7378, .support (SupportBatch13.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch13.ok49 (by rfl) (by rfl))⟩,
  ⟨7379, .support (SupportBatch13.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch13.ok49 (by rfl) (by rfl))⟩,
  ⟨7380, .support (SupportBatch13.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch13.ok49 (by rfl) (by rfl))⟩,
  ⟨7381, .support (SupportBatch13.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch13.ok49 (by rfl) (by rfl))⟩,
  ⟨7382, .support (SupportBatch14.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch14.ok0 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block38.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block38.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes38
