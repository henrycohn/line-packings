module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block110
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch34
public import LinePackings.Certificates.Cases.Order11.SupportBatch35

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes110
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨16185, .support (SupportBatch34.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok48 (by rfl) (by rfl))⟩,
  ⟨16188, .support (SupportBatch34.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok48 (by rfl) (by rfl))⟩,
  ⟨16189, .support (SupportBatch34.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok49 (by rfl) (by rfl))⟩,
  ⟨16190, .support (SupportBatch34.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok49 (by rfl) (by rfl))⟩,
  ⟨16192, .support (SupportBatch34.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok49 (by rfl) (by rfl))⟩,
  ⟨16193, .support (SupportBatch34.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok49 (by rfl) (by rfl))⟩,
  ⟨16194, .support (SupportBatch35.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok0 (by rfl) (by rfl))⟩,
  ⟨16196, .support (SupportBatch35.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok0 (by rfl) (by rfl))⟩,
  ⟨16197, .support (SupportBatch35.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok0 (by rfl) (by rfl))⟩,
  ⟨16198, .support (SupportBatch35.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok0 (by rfl) (by rfl))⟩,
  ⟨16199, .support (SupportBatch35.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok1 (by rfl) (by rfl))⟩,
  ⟨16201, .support (SupportBatch35.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok1 (by rfl) (by rfl))⟩,
  ⟨16203, .support (SupportBatch35.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok1 (by rfl) (by rfl))⟩,
  ⟨16205, .support (SupportBatch35.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok2 (by rfl) (by rfl))⟩,
  ⟨16206, .support (SupportBatch35.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok2 (by rfl) (by rfl))⟩,
  ⟨16207, .support (SupportBatch35.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok2 (by rfl) (by rfl))⟩,
  ⟨16208, .support (SupportBatch35.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok2 (by rfl) (by rfl))⟩,
  ⟨16211, .support (SupportBatch35.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok3 (by rfl) (by rfl))⟩,
  ⟨16214, .support (SupportBatch35.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok3 (by rfl) (by rfl))⟩,
  ⟨16215, .support (SupportBatch35.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok3 (by rfl) (by rfl))⟩,
  ⟨16216, .support (SupportBatch35.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok4 (by rfl) (by rfl))⟩,
  ⟨16221, .support (SupportBatch35.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok5 (by rfl) (by rfl))⟩,
  ⟨16223, .support (SupportBatch35.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok5 (by rfl) (by rfl))⟩,
  ⟨16224, .support (SupportBatch35.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok5 (by rfl) (by rfl))⟩,
  ⟨16225, .support (SupportBatch35.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok5 (by rfl) (by rfl))⟩,
  ⟨16226, .support (SupportBatch35.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok6 (by rfl) (by rfl))⟩,
  ⟨16227, .support (SupportBatch35.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok6 (by rfl) (by rfl))⟩,
  ⟨16228, .support (SupportBatch35.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok6 (by rfl) (by rfl))⟩,
  ⟨16229, .support (SupportBatch35.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok6 (by rfl) (by rfl))⟩,
  ⟨16230, .support (SupportBatch35.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok7 (by rfl) (by rfl))⟩,
  ⟨16231, .support (SupportBatch35.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok7 (by rfl) (by rfl))⟩,
  ⟨16232, .support (SupportBatch35.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok7 (by rfl) (by rfl))⟩,
  ⟨16233, .support (SupportBatch35.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok7 (by rfl) (by rfl))⟩,
  ⟨16234, .support (SupportBatch35.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok8 (by rfl) (by rfl))⟩,
  ⟨16235, .support (SupportBatch35.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok8 (by rfl) (by rfl))⟩,
  ⟨16237, .support (SupportBatch35.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok8 (by rfl) (by rfl))⟩,
  ⟨16238, .support (SupportBatch35.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok8 (by rfl) (by rfl))⟩,
  ⟨16239, .support (SupportBatch35.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok9 (by rfl) (by rfl))⟩,
  ⟨16240, .support (SupportBatch35.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok9 (by rfl) (by rfl))⟩,
  ⟨16241, .support (SupportBatch35.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok9 (by rfl) (by rfl))⟩,
  ⟨16242, .support (SupportBatch35.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch35.ok9 (by rfl) (by rfl))⟩,
  ⟨16244, .support (SupportBatch35.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch35.ok10 (by rfl) (by rfl))⟩,
  ⟨16245, .support (SupportBatch35.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch35.ok10 (by rfl) (by rfl))⟩,
  ⟨16246, .support (SupportBatch35.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch35.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block110.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block110.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes110
