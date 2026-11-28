module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block149
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch33
public import LinePackings.Certificates.Cases.Order12.SupportBatch34

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes149
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9475, .support (SupportBatch33.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch33.ok49 (by rfl) (by rfl))⟩,
  ⟨9476, .support (SupportBatch34.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok0 (by rfl) (by rfl))⟩,
  ⟨9479, .support (SupportBatch34.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok0 (by rfl) (by rfl))⟩,
  ⟨9480, .support (SupportBatch34.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok1 (by rfl) (by rfl))⟩,
  ⟨9481, .support (SupportBatch34.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok1 (by rfl) (by rfl))⟩,
  ⟨9482, .support (SupportBatch34.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok1 (by rfl) (by rfl))⟩,
  ⟨9484, .support (SupportBatch34.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok1 (by rfl) (by rfl))⟩,
  ⟨9485, .support (SupportBatch34.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok2 (by rfl) (by rfl))⟩,
  ⟨9486, .support (SupportBatch34.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok2 (by rfl) (by rfl))⟩,
  ⟨9487, .support (SupportBatch34.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok2 (by rfl) (by rfl))⟩,
  ⟨9488, .support (SupportBatch34.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok2 (by rfl) (by rfl))⟩,
  ⟨9489, .support (SupportBatch34.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok3 (by rfl) (by rfl))⟩,
  ⟨9491, .support (SupportBatch34.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok3 (by rfl) (by rfl))⟩,
  ⟨9492, .support (SupportBatch34.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok3 (by rfl) (by rfl))⟩,
  ⟨9493, .support (SupportBatch34.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok3 (by rfl) (by rfl))⟩,
  ⟨9494, .support (SupportBatch34.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok4 (by rfl) (by rfl))⟩,
  ⟨9495, .support (SupportBatch34.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok4 (by rfl) (by rfl))⟩,
  ⟨9496, .support (SupportBatch34.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok4 (by rfl) (by rfl))⟩,
  ⟨9497, .support (SupportBatch34.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok4 (by rfl) (by rfl))⟩,
  ⟨9498, .support (SupportBatch34.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok5 (by rfl) (by rfl))⟩,
  ⟨9499, .support (SupportBatch34.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok5 (by rfl) (by rfl))⟩,
  ⟨9501, .support (SupportBatch34.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok5 (by rfl) (by rfl))⟩,
  ⟨9502, .support (SupportBatch34.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok5 (by rfl) (by rfl))⟩,
  ⟨9503, .support (SupportBatch34.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok6 (by rfl) (by rfl))⟩,
  ⟨9504, .support (SupportBatch34.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok6 (by rfl) (by rfl))⟩,
  ⟨9505, .support (SupportBatch34.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok6 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block149.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block149.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes149
