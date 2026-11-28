module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block191
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch53
public import LinePackings.Certificates.Cases.Order11.SupportBatch54

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes191
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨30809, .support (SupportBatch53.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok41 (by rfl) (by rfl))⟩,
  ⟨30822, .support (SupportBatch53.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok41 (by rfl) (by rfl))⟩,
  ⟨30824, .support (SupportBatch53.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok42 (by rfl) (by rfl))⟩,
  ⟨30841, .support (SupportBatch53.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok42 (by rfl) (by rfl))⟩,
  ⟨30866, .support (SupportBatch53.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok42 (by rfl) (by rfl))⟩,
  ⟨30887, .support (SupportBatch53.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok43 (by rfl) (by rfl))⟩,
  ⟨30900, .support (SupportBatch53.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok43 (by rfl) (by rfl))⟩,
  ⟨30901, .support (SupportBatch53.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok43 (by rfl) (by rfl))⟩,
  ⟨30903, .support (SupportBatch53.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok43 (by rfl) (by rfl))⟩,
  ⟨30906, .support (SupportBatch53.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok44 (by rfl) (by rfl))⟩,
  ⟨30913, .support (SupportBatch53.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok44 (by rfl) (by rfl))⟩,
  ⟨30914, .support (SupportBatch53.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok44 (by rfl) (by rfl))⟩,
  ⟨30935, .support (SupportBatch53.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok44 (by rfl) (by rfl))⟩,
  ⟨31001, .support (SupportBatch53.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok45 (by rfl) (by rfl))⟩,
  ⟨31004, .support (SupportBatch53.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok45 (by rfl) (by rfl))⟩,
  ⟨31029, .support (SupportBatch53.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok45 (by rfl) (by rfl))⟩,
  ⟨31108, .support (SupportBatch53.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok46 (by rfl) (by rfl))⟩,
  ⟨31193, .support (SupportBatch53.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok46 (by rfl) (by rfl))⟩,
  ⟨31222, .support (SupportBatch53.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok46 (by rfl) (by rfl))⟩,
  ⟨31224, .support (SupportBatch53.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok47 (by rfl) (by rfl))⟩,
  ⟨31237, .support (SupportBatch53.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok47 (by rfl) (by rfl))⟩,
  ⟨31271, .support (SupportBatch53.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok48 (by rfl) (by rfl))⟩,
  ⟨31298, .support (SupportBatch53.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok48 (by rfl) (by rfl))⟩,
  ⟨31316, .support (SupportBatch53.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok48 (by rfl) (by rfl))⟩,
  ⟨31443, .support (SupportBatch53.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok49 (by rfl) (by rfl))⟩,
  ⟨31510, .support (SupportBatch53.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok49 (by rfl) (by rfl))⟩,
  ⟨31511, .support (SupportBatch53.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok49 (by rfl) (by rfl))⟩,
  ⟨31625, .support (SupportBatch54.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok0 (by rfl) (by rfl))⟩,
  ⟨31652, .support (SupportBatch54.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok0 (by rfl) (by rfl))⟩,
  ⟨31655, .support (SupportBatch54.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok0 (by rfl) (by rfl))⟩,
  ⟨31677, .support (SupportBatch54.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok1 (by rfl) (by rfl))⟩,
  ⟨31741, .support (SupportBatch54.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok1 (by rfl) (by rfl))⟩,
  ⟨31773, .support (SupportBatch54.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok1 (by rfl) (by rfl))⟩,
  ⟨31780, .support (SupportBatch54.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok1 (by rfl) (by rfl))⟩,
  ⟨31875, .support (SupportBatch54.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok2 (by rfl) (by rfl))⟩,
  ⟨31876, .support (SupportBatch54.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok2 (by rfl) (by rfl))⟩,
  ⟨31967, .support (SupportBatch54.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok2 (by rfl) (by rfl))⟩,
  ⟨32041, .support (SupportBatch54.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok3 (by rfl) (by rfl))⟩,
  ⟨32133, .support (SupportBatch54.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch54.ok3 (by rfl) (by rfl))⟩,
  ⟨32136, .support (SupportBatch54.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok4 (by rfl) (by rfl))⟩,
  ⟨32142, .support (SupportBatch54.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch54.ok4 (by rfl) (by rfl))⟩,
  ⟨32144, .support (SupportBatch54.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch54.ok4 (by rfl) (by rfl))⟩,
  ⟨32156, .support (SupportBatch54.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch54.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block191.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block191.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes191
