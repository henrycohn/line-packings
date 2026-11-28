module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block123
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch38

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes123
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨17143, .support (SupportBatch38.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok10 (by rfl) (by rfl))⟩,
  ⟨17144, .support (SupportBatch38.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok10 (by rfl) (by rfl))⟩,
  ⟨17145, .support (SupportBatch38.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok11 (by rfl) (by rfl))⟩,
  ⟨17146, .support (SupportBatch38.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok11 (by rfl) (by rfl))⟩,
  ⟨17148, .support (SupportBatch38.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok11 (by rfl) (by rfl))⟩,
  ⟨17149, .support (SupportBatch38.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok12 (by rfl) (by rfl))⟩,
  ⟨17150, .positive (stress1Chunk_sound StressBatch2.ok5 17150 (by decide))⟩,
  ⟨17151, .support (SupportBatch38.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok12 (by rfl) (by rfl))⟩,
  ⟨17152, .support (SupportBatch38.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok12 (by rfl) (by rfl))⟩,
  ⟨17154, .support (SupportBatch38.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok12 (by rfl) (by rfl))⟩,
  ⟨17155, .support (SupportBatch38.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok13 (by rfl) (by rfl))⟩,
  ⟨17157, .support (SupportBatch38.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok13 (by rfl) (by rfl))⟩,
  ⟨17158, .support (SupportBatch38.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok13 (by rfl) (by rfl))⟩,
  ⟨17161, .support (SupportBatch38.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok14 (by rfl) (by rfl))⟩,
  ⟨17164, .support (SupportBatch38.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok14 (by rfl) (by rfl))⟩,
  ⟨17165, .support (SupportBatch38.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok14 (by rfl) (by rfl))⟩,
  ⟨17167, .support (SupportBatch38.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok14 (by rfl) (by rfl))⟩,
  ⟨17174, .support (SupportBatch38.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok15 (by rfl) (by rfl))⟩,
  ⟨17175, .support (SupportBatch38.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok15 (by rfl) (by rfl))⟩,
  ⟨17176, .support (SupportBatch38.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok15 (by rfl) (by rfl))⟩,
  ⟨17177, .support (SupportBatch38.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok15 (by rfl) (by rfl))⟩,
  ⟨17178, .support (SupportBatch38.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok16 (by rfl) (by rfl))⟩,
  ⟨17179, .support (SupportBatch38.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok16 (by rfl) (by rfl))⟩,
  ⟨17185, .support (SupportBatch38.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok16 (by rfl) (by rfl))⟩,
  ⟨17186, .support (SupportBatch38.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok16 (by rfl) (by rfl))⟩,
  ⟨17191, .support (SupportBatch38.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok17 (by rfl) (by rfl))⟩,
  ⟨17192, .support (SupportBatch38.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok17 (by rfl) (by rfl))⟩,
  ⟨17195, .support (SupportBatch38.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok17 (by rfl) (by rfl))⟩,
  ⟨17196, .support (SupportBatch38.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok17 (by rfl) (by rfl))⟩,
  ⟨17197, .support (SupportBatch38.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok18 (by rfl) (by rfl))⟩,
  ⟨17201, .support (SupportBatch38.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok18 (by rfl) (by rfl))⟩,
  ⟨17203, .support (SupportBatch38.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok18 (by rfl) (by rfl))⟩,
  ⟨17204, .support (SupportBatch38.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok18 (by rfl) (by rfl))⟩,
  ⟨17209, .support (SupportBatch38.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok19 (by rfl) (by rfl))⟩,
  ⟨17210, .support (SupportBatch38.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok19 (by rfl) (by rfl))⟩,
  ⟨17211, .support (SupportBatch38.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok19 (by rfl) (by rfl))⟩,
  ⟨17212, .support (SupportBatch38.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok19 (by rfl) (by rfl))⟩,
  ⟨17213, .support (SupportBatch38.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok20 (by rfl) (by rfl))⟩,
  ⟨17214, .support (SupportBatch38.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok20 (by rfl) (by rfl))⟩,
  ⟨17215, .support (SupportBatch38.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok20 (by rfl) (by rfl))⟩,
  ⟨17216, .support (SupportBatch38.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok20 (by rfl) (by rfl))⟩,
  ⟨17217, .support (SupportBatch38.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok21 (by rfl) (by rfl))⟩,
  ⟨17218, .support (SupportBatch38.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok21 (by rfl) (by rfl))⟩,
  ⟨17219, .support (SupportBatch38.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok21 (by rfl) (by rfl))⟩,
  ⟨17220, .support (SupportBatch38.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok21 (by rfl) (by rfl))⟩,
  ⟨17223, .support (SupportBatch38.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok22 (by rfl) (by rfl))⟩,
  ⟨17224, .support (SupportBatch38.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok22 (by rfl) (by rfl))⟩,
  ⟨17225, .support (SupportBatch38.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok22 (by rfl) (by rfl))⟩,
  ⟨17226, .support (SupportBatch38.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok22 (by rfl) (by rfl))⟩,
  ⟨17228, .support (SupportBatch38.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok23 (by rfl) (by rfl))⟩,
  ⟨17229, .support (SupportBatch38.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok23 (by rfl) (by rfl))⟩,
  ⟨17230, .support (SupportBatch38.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch38.ok23 (by rfl) (by rfl))⟩,
  ⟨17231, .support (SupportBatch38.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch38.ok23 (by rfl) (by rfl))⟩,
  ⟨17239, .support (SupportBatch38.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch38.ok24 (by rfl) (by rfl))⟩,
  ⟨17240, .support (SupportBatch38.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch38.ok24 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block123.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block123.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes123
