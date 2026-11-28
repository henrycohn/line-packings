module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block178
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch50
public import LinePackings.Certificates.Cases.Order11.SupportBatch51

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes178
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨25491, .support (SupportBatch50.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok48 (by rfl) (by rfl))⟩,
  ⟨25492, .support (SupportBatch50.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch50.ok48 (by rfl) (by rfl))⟩,
  ⟨25494, .support (SupportBatch50.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch50.ok49 (by rfl) (by rfl))⟩,
  ⟨25504, .support (SupportBatch50.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch50.ok49 (by rfl) (by rfl))⟩,
  ⟨25506, .support (SupportBatch50.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch50.ok49 (by rfl) (by rfl))⟩,
  ⟨25521, .support (SupportBatch51.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok0 (by rfl) (by rfl))⟩,
  ⟨25522, .support (SupportBatch51.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok0 (by rfl) (by rfl))⟩,
  ⟨25523, .support (SupportBatch51.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok0 (by rfl) (by rfl))⟩,
  ⟨25534, .support (SupportBatch51.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok1 (by rfl) (by rfl))⟩,
  ⟨25535, .support (SupportBatch51.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok1 (by rfl) (by rfl))⟩,
  ⟨25540, .support (SupportBatch51.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok1 (by rfl) (by rfl))⟩,
  ⟨25544, .support (SupportBatch51.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok1 (by rfl) (by rfl))⟩,
  ⟨25551, .support (SupportBatch51.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok2 (by rfl) (by rfl))⟩,
  ⟨25565, .support (SupportBatch51.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok2 (by rfl) (by rfl))⟩,
  ⟨25566, .support (SupportBatch51.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok2 (by rfl) (by rfl))⟩,
  ⟨25567, .support (SupportBatch51.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok2 (by rfl) (by rfl))⟩,
  ⟨25568, .support (SupportBatch51.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok3 (by rfl) (by rfl))⟩,
  ⟨25570, .support (SupportBatch51.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok3 (by rfl) (by rfl))⟩,
  ⟨25571, .support (SupportBatch51.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok3 (by rfl) (by rfl))⟩,
  ⟨25572, .support (SupportBatch51.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok3 (by rfl) (by rfl))⟩,
  ⟨25573, .support (SupportBatch51.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok4 (by rfl) (by rfl))⟩,
  ⟨25574, .support (SupportBatch51.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok4 (by rfl) (by rfl))⟩,
  ⟨25575, .support (SupportBatch51.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok4 (by rfl) (by rfl))⟩,
  ⟨25576, .support (SupportBatch51.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok4 (by rfl) (by rfl))⟩,
  ⟨25594, .support (SupportBatch51.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok5 (by rfl) (by rfl))⟩,
  ⟨25616, .support (SupportBatch51.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok5 (by rfl) (by rfl))⟩,
  ⟨25620, .support (SupportBatch51.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok5 (by rfl) (by rfl))⟩,
  ⟨25622, .support (SupportBatch51.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok6 (by rfl) (by rfl))⟩,
  ⟨25625, .support (SupportBatch51.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok6 (by rfl) (by rfl))⟩,
  ⟨25631, .support (SupportBatch51.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok6 (by rfl) (by rfl))⟩,
  ⟨25632, .support (SupportBatch51.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok6 (by rfl) (by rfl))⟩,
  ⟨25633, .support (SupportBatch51.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok7 (by rfl) (by rfl))⟩,
  ⟨25637, .support (SupportBatch51.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block178.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block178.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes178
