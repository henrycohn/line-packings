module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block386
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch75
public import LinePackings.Certificates.Cases.Order12.SupportBatch76

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes386
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨21576, .support (SupportBatch75.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch75.ok33 (by rfl) (by rfl))⟩,
  ⟨21577, .support (SupportBatch75.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch75.ok33 (by rfl) (by rfl))⟩,
  ⟨21579, .support (SupportBatch75.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch75.ok33 (by rfl) (by rfl))⟩,
  ⟨21580, .support (SupportBatch75.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch75.ok34 (by rfl) (by rfl))⟩,
  ⟨21582, .support (SupportBatch76.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok0 (by rfl) (by rfl))⟩,
  ⟨21583, .support (SupportBatch76.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok0 (by rfl) (by rfl))⟩,
  ⟨21588, .support (SupportBatch76.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok0 (by rfl) (by rfl))⟩,
  ⟨21589, .support (SupportBatch76.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok0 (by rfl) (by rfl))⟩,
  ⟨21590, .support (SupportBatch76.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok1 (by rfl) (by rfl))⟩,
  ⟨21592, .support (SupportBatch76.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok1 (by rfl) (by rfl))⟩,
  ⟨21596, .support (SupportBatch76.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok1 (by rfl) (by rfl))⟩,
  ⟨21598, .support (SupportBatch76.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok1 (by rfl) (by rfl))⟩,
  ⟨21599, .support (SupportBatch76.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok2 (by rfl) (by rfl))⟩,
  ⟨21608, .support (SupportBatch76.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok2 (by rfl) (by rfl))⟩,
  ⟨21611, .support (SupportBatch76.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch76.ok3 (by rfl) (by rfl))⟩,
  ⟨21612, .support (SupportBatch76.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch76.ok3 (by rfl) (by rfl))⟩,
  ⟨21641, .support (SupportBatch76.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch76.ok5 (by rfl) (by rfl))⟩,
  ⟨21643, .support (SupportBatch76.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch76.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block386.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block386.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes386
