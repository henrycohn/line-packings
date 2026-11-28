module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block214
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch46

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes214
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12441, .support (SupportBatch46.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok1 (by rfl) (by rfl))⟩,
  ⟨12445, .support (SupportBatch46.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok2 (by rfl) (by rfl))⟩,
  ⟨12447, .support (SupportBatch46.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok2 (by rfl) (by rfl))⟩,
  ⟨12448, .support (SupportBatch46.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok3 (by rfl) (by rfl))⟩,
  ⟨12449, .support (SupportBatch46.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok3 (by rfl) (by rfl))⟩,
  ⟨12450, .support (SupportBatch46.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok3 (by rfl) (by rfl))⟩,
  ⟨12451, .support (SupportBatch46.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok3 (by rfl) (by rfl))⟩,
  ⟨12452, .support (SupportBatch46.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok4 (by rfl) (by rfl))⟩,
  ⟨12453, .support (SupportBatch46.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok4 (by rfl) (by rfl))⟩,
  ⟨12454, .support (SupportBatch46.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok4 (by rfl) (by rfl))⟩,
  ⟨12455, .support (SupportBatch46.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok4 (by rfl) (by rfl))⟩,
  ⟨12456, .support (SupportBatch46.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok5 (by rfl) (by rfl))⟩,
  ⟨12457, .support (SupportBatch46.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok5 (by rfl) (by rfl))⟩,
  ⟨12458, .support (SupportBatch46.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok5 (by rfl) (by rfl))⟩,
  ⟨12459, .support (SupportBatch46.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok5 (by rfl) (by rfl))⟩,
  ⟨12460, .support (SupportBatch46.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok6 (by rfl) (by rfl))⟩,
  ⟨12461, .support (SupportBatch46.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok6 (by rfl) (by rfl))⟩,
  ⟨12462, .support (SupportBatch46.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok6 (by rfl) (by rfl))⟩,
  ⟨12463, .support (SupportBatch46.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok6 (by rfl) (by rfl))⟩,
  ⟨12464, .positive (stress1Chunk_sound StressBatch2.ok11 12464 (by decide))⟩,
  ⟨12465, .support (SupportBatch46.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok7 (by rfl) (by rfl))⟩,
  ⟨12466, .support (SupportBatch46.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok7 (by rfl) (by rfl))⟩,
  ⟨12467, .support (SupportBatch46.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok7 (by rfl) (by rfl))⟩,
  ⟨12468, .support (SupportBatch46.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok7 (by rfl) (by rfl))⟩,
  ⟨12469, .support (SupportBatch46.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok8 (by rfl) (by rfl))⟩,
  ⟨12470, .support (SupportBatch46.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok8 (by rfl) (by rfl))⟩,
  ⟨12472, .support (SupportBatch46.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok8 (by rfl) (by rfl))⟩,
  ⟨12473, .support (SupportBatch46.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok8 (by rfl) (by rfl))⟩,
  ⟨12474, .support (SupportBatch46.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok9 (by rfl) (by rfl))⟩,
  ⟨12475, .support (SupportBatch46.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok9 (by rfl) (by rfl))⟩,
  ⟨12476, .support (SupportBatch46.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok9 (by rfl) (by rfl))⟩,
  ⟨12477, .support (SupportBatch46.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok9 (by rfl) (by rfl))⟩,
  ⟨12478, .support (SupportBatch46.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok10 (by rfl) (by rfl))⟩,
  ⟨12479, .support (SupportBatch46.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch46.ok10 (by rfl) (by rfl))⟩,
  ⟨12480, .support (SupportBatch46.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch46.ok10 (by rfl) (by rfl))⟩,
  ⟨12481, .support (SupportBatch46.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch46.ok10 (by rfl) (by rfl))⟩,
  ⟨12482, .support (SupportBatch46.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch46.ok11 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block214.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block214.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes214
