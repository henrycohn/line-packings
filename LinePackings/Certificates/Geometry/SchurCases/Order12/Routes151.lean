module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block151
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch34

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes151
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨9549, .support (SupportBatch34.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok13 (by rfl) (by rfl))⟩,
  ⟨9553, .support (SupportBatch34.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok14 (by rfl) (by rfl))⟩,
  ⟨9554, .support (SupportBatch34.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok14 (by rfl) (by rfl))⟩,
  ⟨9555, .support (SupportBatch34.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok14 (by rfl) (by rfl))⟩,
  ⟨9556, .support (SupportBatch34.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok14 (by rfl) (by rfl))⟩,
  ⟨9557, .support (SupportBatch34.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok15 (by rfl) (by rfl))⟩,
  ⟨9567, .support (SupportBatch34.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok16 (by rfl) (by rfl))⟩,
  ⟨9568, .support (SupportBatch34.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok16 (by rfl) (by rfl))⟩,
  ⟨9569, .support (SupportBatch34.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok16 (by rfl) (by rfl))⟩,
  ⟨9571, .support (SupportBatch34.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok16 (by rfl) (by rfl))⟩,
  ⟨9572, .support (SupportBatch34.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok17 (by rfl) (by rfl))⟩,
  ⟨9573, .support (SupportBatch34.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok17 (by rfl) (by rfl))⟩,
  ⟨9574, .support (SupportBatch34.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok17 (by rfl) (by rfl))⟩,
  ⟨9576, .support (SupportBatch34.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok17 (by rfl) (by rfl))⟩,
  ⟨9577, .support (SupportBatch34.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok18 (by rfl) (by rfl))⟩,
  ⟨9578, .support (SupportBatch34.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok18 (by rfl) (by rfl))⟩,
  ⟨9579, .support (SupportBatch34.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok18 (by rfl) (by rfl))⟩,
  ⟨9580, .support (SupportBatch34.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok18 (by rfl) (by rfl))⟩,
  ⟨9581, .support (SupportBatch34.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok19 (by rfl) (by rfl))⟩,
  ⟨9582, .support (SupportBatch34.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok19 (by rfl) (by rfl))⟩,
  ⟨9583, .support (SupportBatch34.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok19 (by rfl) (by rfl))⟩,
  ⟨9584, .support (SupportBatch34.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok19 (by rfl) (by rfl))⟩,
  ⟨9585, .support (SupportBatch34.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok20 (by rfl) (by rfl))⟩,
  ⟨9586, .support (SupportBatch34.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch34.ok20 (by rfl) (by rfl))⟩,
  ⟨9587, .support (SupportBatch34.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch34.ok20 (by rfl) (by rfl))⟩,
  ⟨9588, .support (SupportBatch34.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch34.ok20 (by rfl) (by rfl))⟩,
  ⟨9589, .support (SupportBatch34.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch34.ok21 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block151.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block151.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes151
