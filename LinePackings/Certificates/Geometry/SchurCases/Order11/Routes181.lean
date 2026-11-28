module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block181
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch51
public import LinePackings.Certificates.Cases.Order11.SupportBatch52

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes181
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨26789, .support (SupportBatch51.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok40 (by rfl) (by rfl))⟩,
  ⟨26815, .support (SupportBatch51.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok40 (by rfl) (by rfl))⟩,
  ⟨26816, .support (SupportBatch51.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok40 (by rfl) (by rfl))⟩,
  ⟨26817, .support (SupportBatch51.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok41 (by rfl) (by rfl))⟩,
  ⟨26830, .support (SupportBatch51.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok41 (by rfl) (by rfl))⟩,
  ⟨26852, .support (SupportBatch51.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok41 (by rfl) (by rfl))⟩,
  ⟨26854, .support (SupportBatch51.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok42 (by rfl) (by rfl))⟩,
  ⟨26856, .support (SupportBatch51.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok42 (by rfl) (by rfl))⟩,
  ⟨26866, .support (SupportBatch51.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok42 (by rfl) (by rfl))⟩,
  ⟨26886, .support (SupportBatch51.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok42 (by rfl) (by rfl))⟩,
  ⟨26888, .support (SupportBatch51.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok43 (by rfl) (by rfl))⟩,
  ⟨26889, .support (SupportBatch51.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok43 (by rfl) (by rfl))⟩,
  ⟨26890, .support (SupportBatch51.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok43 (by rfl) (by rfl))⟩,
  ⟨26906, .support (SupportBatch51.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok43 (by rfl) (by rfl))⟩,
  ⟨26907, .support (SupportBatch51.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok44 (by rfl) (by rfl))⟩,
  ⟨26908, .support (SupportBatch51.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok44 (by rfl) (by rfl))⟩,
  ⟨26911, .support (SupportBatch51.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok44 (by rfl) (by rfl))⟩,
  ⟨26925, .support (SupportBatch51.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok44 (by rfl) (by rfl))⟩,
  ⟨26938, .support (SupportBatch51.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok45 (by rfl) (by rfl))⟩,
  ⟨26952, .support (SupportBatch51.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok45 (by rfl) (by rfl))⟩,
  ⟨26978, .support (SupportBatch51.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok45 (by rfl) (by rfl))⟩,
  ⟨27055, .support (SupportBatch51.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok45 (by rfl) (by rfl))⟩,
  ⟨27152, .support (SupportBatch51.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok46 (by rfl) (by rfl))⟩,
  ⟨27161, .support (SupportBatch51.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok47 (by rfl) (by rfl))⟩,
  ⟨27204, .support (SupportBatch51.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok47 (by rfl) (by rfl))⟩,
  ⟨27205, .support (SupportBatch51.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok48 (by rfl) (by rfl))⟩,
  ⟨27207, .support (SupportBatch51.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok48 (by rfl) (by rfl))⟩,
  ⟨27215, .support (SupportBatch51.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok48 (by rfl) (by rfl))⟩,
  ⟨27218, .support (SupportBatch51.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok48 (by rfl) (by rfl))⟩,
  ⟨27222, .support (SupportBatch51.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok49 (by rfl) (by rfl))⟩,
  ⟨27243, .support (SupportBatch51.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok49 (by rfl) (by rfl))⟩,
  ⟨27244, .support (SupportBatch51.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok49 (by rfl) (by rfl))⟩,
  ⟨27245, .support (SupportBatch52.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch52.ok0 (by rfl) (by rfl))⟩,
  ⟨27248, .support (SupportBatch52.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch52.ok0 (by rfl) (by rfl))⟩,
  ⟨27253, .support (SupportBatch52.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch52.ok0 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block181.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block181.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes181
