module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block129
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch39
public import LinePackings.Certificates.Cases.Order11.SupportBatch40

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes129
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨17595, .support (SupportBatch39.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok43 (by rfl) (by rfl))⟩,
  ⟨17598, .support (SupportBatch39.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok43 (by rfl) (by rfl))⟩,
  ⟨17599, .support (SupportBatch39.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok43 (by rfl) (by rfl))⟩,
  ⟨17600, .support (SupportBatch39.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok44 (by rfl) (by rfl))⟩,
  ⟨17604, .support (SupportBatch39.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok44 (by rfl) (by rfl))⟩,
  ⟨17606, .support (SupportBatch39.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok44 (by rfl) (by rfl))⟩,
  ⟨17607, .support (SupportBatch39.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok44 (by rfl) (by rfl))⟩,
  ⟨17608, .support (SupportBatch39.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok45 (by rfl) (by rfl))⟩,
  ⟨17609, .support (SupportBatch39.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok45 (by rfl) (by rfl))⟩,
  ⟨17610, .support (SupportBatch39.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok45 (by rfl) (by rfl))⟩,
  ⟨17611, .support (SupportBatch39.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok45 (by rfl) (by rfl))⟩,
  ⟨17612, .support (SupportBatch39.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok46 (by rfl) (by rfl))⟩,
  ⟨17613, .support (SupportBatch39.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok46 (by rfl) (by rfl))⟩,
  ⟨17615, .support (SupportBatch39.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok46 (by rfl) (by rfl))⟩,
  ⟨17625, .support (SupportBatch39.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok48 (by rfl) (by rfl))⟩,
  ⟨17629, .support (SupportBatch39.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok48 (by rfl) (by rfl))⟩,
  ⟨17630, .support (SupportBatch39.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok48 (by rfl) (by rfl))⟩,
  ⟨17632, .support (SupportBatch39.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok48 (by rfl) (by rfl))⟩,
  ⟨17633, .support (SupportBatch39.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch39.ok49 (by rfl) (by rfl))⟩,
  ⟨17634, .support (SupportBatch39.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch39.ok49 (by rfl) (by rfl))⟩,
  ⟨17635, .support (SupportBatch39.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch39.ok49 (by rfl) (by rfl))⟩,
  ⟨17636, .support (SupportBatch39.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch39.ok49 (by rfl) (by rfl))⟩,
  ⟨17638, .support (SupportBatch40.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok0 (by rfl) (by rfl))⟩,
  ⟨17639, .support (SupportBatch40.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok0 (by rfl) (by rfl))⟩,
  ⟨17640, .support (SupportBatch40.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok0 (by rfl) (by rfl))⟩,
  ⟨17641, .support (SupportBatch40.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok0 (by rfl) (by rfl))⟩,
  ⟨17642, .support (SupportBatch40.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok1 (by rfl) (by rfl))⟩,
  ⟨17643, .support (SupportBatch40.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok1 (by rfl) (by rfl))⟩,
  ⟨17644, .support (SupportBatch40.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok1 (by rfl) (by rfl))⟩,
  ⟨17645, .support (SupportBatch40.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok1 (by rfl) (by rfl))⟩,
  ⟨17646, .support (SupportBatch40.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok2 (by rfl) (by rfl))⟩,
  ⟨17647, .support (SupportBatch40.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok2 (by rfl) (by rfl))⟩,
  ⟨17648, .support (SupportBatch40.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok2 (by rfl) (by rfl))⟩,
  ⟨17649, .support (SupportBatch40.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok2 (by rfl) (by rfl))⟩,
  ⟨17650, .support (SupportBatch40.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok3 (by rfl) (by rfl))⟩,
  ⟨17651, .support (SupportBatch40.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok3 (by rfl) (by rfl))⟩,
  ⟨17652, .support (SupportBatch40.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok3 (by rfl) (by rfl))⟩,
  ⟨17653, .support (SupportBatch40.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok3 (by rfl) (by rfl))⟩,
  ⟨17657, .support (SupportBatch40.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok4 (by rfl) (by rfl))⟩,
  ⟨17658, .support (SupportBatch40.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok4 (by rfl) (by rfl))⟩,
  ⟨17660, .support (SupportBatch40.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch40.ok4 (by rfl) (by rfl))⟩,
  ⟨17662, .support (SupportBatch40.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch40.ok4 (by rfl) (by rfl))⟩,
  ⟨17663, .support (SupportBatch40.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch40.ok5 (by rfl) (by rfl))⟩,
  ⟨17665, .support (SupportBatch40.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch40.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block129.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block129.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes129
