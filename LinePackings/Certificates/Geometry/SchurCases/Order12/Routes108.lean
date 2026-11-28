module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block108
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch25
public import LinePackings.Certificates.Cases.Order12.SupportBatch26

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes108
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨7232, .support (SupportBatch25.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok43 (by rfl) (by rfl))⟩,
  ⟨7233, .support (SupportBatch25.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok43 (by rfl) (by rfl))⟩,
  ⟨7241, .support (SupportBatch25.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok44 (by rfl) (by rfl))⟩,
  ⟨7244, .support (SupportBatch25.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok45 (by rfl) (by rfl))⟩,
  ⟨7245, .support (SupportBatch25.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok45 (by rfl) (by rfl))⟩,
  ⟨7247, .support (SupportBatch25.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok45 (by rfl) (by rfl))⟩,
  ⟨7252, .support (SupportBatch25.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok46 (by rfl) (by rfl))⟩,
  ⟨7253, .support (SupportBatch25.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok46 (by rfl) (by rfl))⟩,
  ⟨7255, .support (SupportBatch25.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok46 (by rfl) (by rfl))⟩,
  ⟨7256, .support (SupportBatch25.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok46 (by rfl) (by rfl))⟩,
  ⟨7257, .support (SupportBatch25.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok47 (by rfl) (by rfl))⟩,
  ⟨7258, .support (SupportBatch25.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok47 (by rfl) (by rfl))⟩,
  ⟨7259, .support (SupportBatch25.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok47 (by rfl) (by rfl))⟩,
  ⟨7266, .support (SupportBatch25.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok47 (by rfl) (by rfl))⟩,
  ⟨7267, .support (SupportBatch25.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok48 (by rfl) (by rfl))⟩,
  ⟨7269, .support (SupportBatch25.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok48 (by rfl) (by rfl))⟩,
  ⟨7277, .support (SupportBatch25.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok49 (by rfl) (by rfl))⟩,
  ⟨7278, .support (SupportBatch25.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok49 (by rfl) (by rfl))⟩,
  ⟨7279, .support (SupportBatch25.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok49 (by rfl) (by rfl))⟩,
  ⟨7280, .positive (stress1Chunk_sound StressBatch1.ok13 7280 (by decide))⟩,
  ⟨7285, .positive (stress1Chunk_sound StressBatch1.ok13 7285 (by decide))⟩,
  ⟨7287, .support (SupportBatch26.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok1 (by rfl) (by rfl))⟩,
  ⟨7288, .support (SupportBatch26.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok1 (by rfl) (by rfl))⟩,
  ⟨7291, .support (SupportBatch26.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok1 (by rfl) (by rfl))⟩,
  ⟨7297, .support (SupportBatch26.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok1 (by rfl) (by rfl))⟩,
  ⟨7298, .support (SupportBatch26.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok2 (by rfl) (by rfl))⟩,
  ⟨7299, .positive (stress1Chunk_sound StressBatch1.ok13 7299 (by decide))⟩,
  ⟨7300, .positive (stress1Chunk_sound StressBatch1.ok13 7300 (by decide))⟩,
  ⟨7302, .support (SupportBatch26.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok2 (by rfl) (by rfl))⟩,
  ⟨7303, .support (SupportBatch26.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok2 (by rfl) (by rfl))⟩,
  ⟨7304, .support (SupportBatch26.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok2 (by rfl) (by rfl))⟩,
  ⟨7307, .support (SupportBatch26.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok3 (by rfl) (by rfl))⟩,
  ⟨7308, .support (SupportBatch26.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok3 (by rfl) (by rfl))⟩,
  ⟨7309, .support (SupportBatch26.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok3 (by rfl) (by rfl))⟩,
  ⟨7310, .support (SupportBatch26.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok3 (by rfl) (by rfl))⟩,
  ⟨7311, .support (SupportBatch26.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok4 (by rfl) (by rfl))⟩,
  ⟨7312, .support (SupportBatch26.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok4 (by rfl) (by rfl))⟩,
  ⟨7314, .support (SupportBatch26.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok4 (by rfl) (by rfl))⟩,
  ⟨7317, .support (SupportBatch26.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok4 (by rfl) (by rfl))⟩,
  ⟨7318, .support (SupportBatch26.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok5 (by rfl) (by rfl))⟩,
  ⟨7319, .support (SupportBatch26.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok5 (by rfl) (by rfl))⟩,
  ⟨7320, .support (SupportBatch26.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok5 (by rfl) (by rfl))⟩,
  ⟨7323, .support (SupportBatch26.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok5 (by rfl) (by rfl))⟩,
  ⟨7324, .support (SupportBatch26.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok6 (by rfl) (by rfl))⟩,
  ⟨7325, .support (SupportBatch26.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok6 (by rfl) (by rfl))⟩,
  ⟨7326, .support (SupportBatch26.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok6 (by rfl) (by rfl))⟩,
  ⟨7334, .support (SupportBatch26.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok6 (by rfl) (by rfl))⟩,
  ⟨7335, .support (SupportBatch26.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block108.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block108.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes108
