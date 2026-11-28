module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block251
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch52
public import LinePackings.Certificates.Cases.Order12.SupportBatch53

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes251
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨14524, .support (SupportBatch52.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok46 (by rfl) (by rfl))⟩,
  ⟨14525, .support (SupportBatch52.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok47 (by rfl) (by rfl))⟩,
  ⟨14527, .support (SupportBatch52.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok47 (by rfl) (by rfl))⟩,
  ⟨14529, .support (SupportBatch52.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok47 (by rfl) (by rfl))⟩,
  ⟨14530, .support (SupportBatch52.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok47 (by rfl) (by rfl))⟩,
  ⟨14535, .positive (stress1Chunk_sound StressBatch2.ok12 14535 (by decide))⟩,
  ⟨14536, .support (SupportBatch52.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok48 (by rfl) (by rfl))⟩,
  ⟨14537, .support (SupportBatch52.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok48 (by rfl) (by rfl))⟩,
  ⟨14539, .positive (stress1Chunk_sound StressBatch2.ok12 14539 (by decide))⟩,
  ⟨14540, .support (SupportBatch52.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok48 (by rfl) (by rfl))⟩,
  ⟨14555, .support (SupportBatch52.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok48 (by rfl) (by rfl))⟩,
  ⟨14560, .support (SupportBatch52.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok49 (by rfl) (by rfl))⟩,
  ⟨14562, .support (SupportBatch52.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok49 (by rfl) (by rfl))⟩,
  ⟨14568, .support (SupportBatch52.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok49 (by rfl) (by rfl))⟩,
  ⟨14570, .support (SupportBatch52.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch52.ok49 (by rfl) (by rfl))⟩,
  ⟨14572, .support (SupportBatch53.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok0 (by rfl) (by rfl))⟩,
  ⟨14573, .support (SupportBatch53.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok0 (by rfl) (by rfl))⟩,
  ⟨14574, .support (SupportBatch53.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok0 (by rfl) (by rfl))⟩,
  ⟨14585, .support (SupportBatch53.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok2 (by rfl) (by rfl))⟩,
  ⟨14589, .support (SupportBatch53.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok2 (by rfl) (by rfl))⟩,
  ⟨14591, .support (SupportBatch53.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok2 (by rfl) (by rfl))⟩,
  ⟨14592, .support (SupportBatch53.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok2 (by rfl) (by rfl))⟩,
  ⟨14593, .support (SupportBatch53.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok3 (by rfl) (by rfl))⟩,
  ⟨14607, .support (SupportBatch53.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok3 (by rfl) (by rfl))⟩,
  ⟨14615, .support (SupportBatch53.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok4 (by rfl) (by rfl))⟩,
  ⟨14617, .support (SupportBatch53.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok4 (by rfl) (by rfl))⟩,
  ⟨14618, .support (SupportBatch53.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok4 (by rfl) (by rfl))⟩,
  ⟨14619, .support (SupportBatch53.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok4 (by rfl) (by rfl))⟩,
  ⟨14620, .support (SupportBatch53.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok5 (by rfl) (by rfl))⟩,
  ⟨14626, .support (SupportBatch53.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok5 (by rfl) (by rfl))⟩,
  ⟨14627, .support (SupportBatch53.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok5 (by rfl) (by rfl))⟩,
  ⟨14630, .support (SupportBatch53.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok6 (by rfl) (by rfl))⟩,
  ⟨14635, .support (SupportBatch53.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok6 (by rfl) (by rfl))⟩,
  ⟨14637, .support (SupportBatch53.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok6 (by rfl) (by rfl))⟩,
  ⟨14638, .support (SupportBatch53.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok7 (by rfl) (by rfl))⟩,
  ⟨14640, .support (SupportBatch53.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok7 (by rfl) (by rfl))⟩,
  ⟨14644, .support (SupportBatch53.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok7 (by rfl) (by rfl))⟩,
  ⟨14648, .support (SupportBatch53.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok7 (by rfl) (by rfl))⟩,
  ⟨14650, .support (SupportBatch53.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok8 (by rfl) (by rfl))⟩,
  ⟨14659, .support (SupportBatch53.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok9 (by rfl) (by rfl))⟩,
  ⟨14660, .support (SupportBatch53.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok10 (by rfl) (by rfl))⟩,
  ⟨14661, .positive (stress1Chunk_sound StressBatch2.ok12 14661 (by decide))⟩,
  ⟨14662, .support (SupportBatch53.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch53.ok10 (by rfl) (by rfl))⟩,
  ⟨14663, .support (SupportBatch53.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch53.ok10 (by rfl) (by rfl))⟩,
  ⟨14664, .support (SupportBatch53.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch53.ok10 (by rfl) (by rfl))⟩,
  ⟨14665, .support (SupportBatch53.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch53.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block251.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block251.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes251
