module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block450
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch88

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes450
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨27204, .support (SupportBatch88.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok37 (by rfl) (by rfl))⟩,
  ⟨27207, .support (SupportBatch88.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok37 (by rfl) (by rfl))⟩,
  ⟨27224, .support (SupportBatch88.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok37 (by rfl) (by rfl))⟩,
  ⟨27226, .support (SupportBatch88.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok38 (by rfl) (by rfl))⟩,
  ⟨27228, .support (SupportBatch88.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok38 (by rfl) (by rfl))⟩,
  ⟨27231, .support (SupportBatch88.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok38 (by rfl) (by rfl))⟩,
  ⟨27234, .support (SupportBatch88.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok38 (by rfl) (by rfl))⟩,
  ⟨27236, .support (SupportBatch88.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok39 (by rfl) (by rfl))⟩,
  ⟨27237, .support (SupportBatch88.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok39 (by rfl) (by rfl))⟩,
  ⟨27238, .support (SupportBatch88.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok39 (by rfl) (by rfl))⟩,
  ⟨27239, .support (SupportBatch88.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok39 (by rfl) (by rfl))⟩,
  ⟨27240, .support (SupportBatch88.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok40 (by rfl) (by rfl))⟩,
  ⟨27247, .support (SupportBatch88.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok40 (by rfl) (by rfl))⟩,
  ⟨27249, .support (SupportBatch88.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok40 (by rfl) (by rfl))⟩,
  ⟨27261, .support (SupportBatch88.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok40 (by rfl) (by rfl))⟩,
  ⟨27264, .support (SupportBatch88.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok41 (by rfl) (by rfl))⟩,
  ⟨27269, .support (SupportBatch88.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch88.ok41 (by rfl) (by rfl))⟩,
  ⟨27270, .support (SupportBatch88.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch88.ok41 (by rfl) (by rfl))⟩,
  ⟨27271, .support (SupportBatch88.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch88.ok41 (by rfl) (by rfl))⟩,
  ⟨27273, .support (SupportBatch88.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch88.ok42 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block450.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block450.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes450
