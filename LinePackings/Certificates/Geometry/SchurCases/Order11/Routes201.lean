module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block201
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch56
public import LinePackings.Certificates.Cases.Order11.SupportBatch57

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes201
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨35024, .support (SupportBatch56.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok37 (by rfl) (by rfl))⟩,
  ⟨35030, .support (SupportBatch56.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok38 (by rfl) (by rfl))⟩,
  ⟨35031, .support (SupportBatch56.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok38 (by rfl) (by rfl))⟩,
  ⟨35043, .support (SupportBatch56.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok40 (by rfl) (by rfl))⟩,
  ⟨35044, .support (SupportBatch56.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok40 (by rfl) (by rfl))⟩,
  ⟨35062, .support (SupportBatch56.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok43 (by rfl) (by rfl))⟩,
  ⟨35064, .support (SupportBatch56.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok43 (by rfl) (by rfl))⟩,
  ⟨35069, .support (SupportBatch56.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok43 (by rfl) (by rfl))⟩,
  ⟨35070, .support (SupportBatch56.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok44 (by rfl) (by rfl))⟩,
  ⟨35083, .support (SupportBatch56.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok44 (by rfl) (by rfl))⟩,
  ⟨35089, .support (SupportBatch56.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok45 (by rfl) (by rfl))⟩,
  ⟨35121, .support (SupportBatch56.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok46 (by rfl) (by rfl))⟩,
  ⟨35127, .support (SupportBatch56.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok46 (by rfl) (by rfl))⟩,
  ⟨35138, .support (SupportBatch56.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok46 (by rfl) (by rfl))⟩,
  ⟨35140, .support (SupportBatch56.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok47 (by rfl) (by rfl))⟩,
  ⟨35141, .support (SupportBatch56.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok47 (by rfl) (by rfl))⟩,
  ⟨35161, .support (SupportBatch56.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok48 (by rfl) (by rfl))⟩,
  ⟨35173, .support (SupportBatch56.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch56.ok48 (by rfl) (by rfl))⟩,
  ⟨35184, .support (SupportBatch56.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch56.ok49 (by rfl) (by rfl))⟩,
  ⟨35195, .support (SupportBatch56.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch56.ok49 (by rfl) (by rfl))⟩,
  ⟨35211, .support (SupportBatch56.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch56.ok49 (by rfl) (by rfl))⟩,
  ⟨35227, .support (SupportBatch57.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok0 (by rfl) (by rfl))⟩,
  ⟨35299, .support (SupportBatch57.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok1 (by rfl) (by rfl))⟩,
  ⟨35321, .support (SupportBatch57.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok2 (by rfl) (by rfl))⟩,
  ⟨35325, .support (SupportBatch57.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok2 (by rfl) (by rfl))⟩,
  ⟨35336, .support (SupportBatch57.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok2 (by rfl) (by rfl))⟩,
  ⟨35338, .support (SupportBatch57.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok2 (by rfl) (by rfl))⟩,
  ⟨35369, .support (SupportBatch57.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok3 (by rfl) (by rfl))⟩,
  ⟨35371, .support (SupportBatch57.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok3 (by rfl) (by rfl))⟩,
  ⟨35448, .support (SupportBatch57.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok3 (by rfl) (by rfl))⟩,
  ⟨35457, .support (SupportBatch57.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok4 (by rfl) (by rfl))⟩,
  ⟨35560, .support (SupportBatch57.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok5 (by rfl) (by rfl))⟩,
  ⟨35564, .support (SupportBatch57.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok5 (by rfl) (by rfl))⟩,
  ⟨35585, .support (SupportBatch57.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok6 (by rfl) (by rfl))⟩,
  ⟨35586, .support (SupportBatch57.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok6 (by rfl) (by rfl))⟩,
  ⟨35588, .support (SupportBatch57.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok6 (by rfl) (by rfl))⟩,
  ⟨35590, .support (SupportBatch57.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok6 (by rfl) (by rfl))⟩,
  ⟨35643, .support (SupportBatch57.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok7 (by rfl) (by rfl))⟩,
  ⟨35653, .support (SupportBatch57.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok7 (by rfl) (by rfl))⟩,
  ⟨36171, .support (SupportBatch57.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok8 (by rfl) (by rfl))⟩,
  ⟨36180, .support (SupportBatch57.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok8 (by rfl) (by rfl))⟩,
  ⟨36182, .support (SupportBatch57.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok9 (by rfl) (by rfl))⟩,
  ⟨36215, .support (SupportBatch57.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok9 (by rfl) (by rfl))⟩,
  ⟨36217, .support (SupportBatch57.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok10 (by rfl) (by rfl))⟩,
  ⟨36246, .support (SupportBatch57.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block201.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block201.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes201
