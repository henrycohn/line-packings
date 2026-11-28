module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block204
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch44

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes204
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12003, .support (SupportBatch44.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok7 (by rfl) (by rfl))⟩,
  ⟨12004, .support (SupportBatch44.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok8 (by rfl) (by rfl))⟩,
  ⟨12005, .support (SupportBatch44.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok8 (by rfl) (by rfl))⟩,
  ⟨12007, .support (SupportBatch44.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok8 (by rfl) (by rfl))⟩,
  ⟨12008, .support (SupportBatch44.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok8 (by rfl) (by rfl))⟩,
  ⟨12009, .support (SupportBatch44.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok9 (by rfl) (by rfl))⟩,
  ⟨12011, .support (SupportBatch44.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok9 (by rfl) (by rfl))⟩,
  ⟨12013, .support (SupportBatch44.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok9 (by rfl) (by rfl))⟩,
  ⟨12014, .support (SupportBatch44.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok9 (by rfl) (by rfl))⟩,
  ⟨12015, .support (SupportBatch44.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok10 (by rfl) (by rfl))⟩,
  ⟨12016, .support (SupportBatch44.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok10 (by rfl) (by rfl))⟩,
  ⟨12017, .support (SupportBatch44.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok10 (by rfl) (by rfl))⟩,
  ⟨12018, .support (SupportBatch44.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok10 (by rfl) (by rfl))⟩,
  ⟨12019, .support (SupportBatch44.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok11 (by rfl) (by rfl))⟩,
  ⟨12020, .support (SupportBatch44.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok11 (by rfl) (by rfl))⟩,
  ⟨12021, .support (SupportBatch44.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok11 (by rfl) (by rfl))⟩,
  ⟨12022, .support (SupportBatch44.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok11 (by rfl) (by rfl))⟩,
  ⟨12023, .support (SupportBatch44.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok12 (by rfl) (by rfl))⟩,
  ⟨12024, .support (SupportBatch44.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok12 (by rfl) (by rfl))⟩,
  ⟨12025, .support (SupportBatch44.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok12 (by rfl) (by rfl))⟩,
  ⟨12026, .support (SupportBatch44.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok12 (by rfl) (by rfl))⟩,
  ⟨12027, .support (SupportBatch44.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok13 (by rfl) (by rfl))⟩,
  ⟨12028, .support (SupportBatch44.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok13 (by rfl) (by rfl))⟩,
  ⟨12029, .support (SupportBatch44.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok13 (by rfl) (by rfl))⟩,
  ⟨12030, .support (SupportBatch44.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch44.ok13 (by rfl) (by rfl))⟩,
  ⟨12031, .support (SupportBatch44.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch44.ok14 (by rfl) (by rfl))⟩,
  ⟨12032, .support (SupportBatch44.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch44.ok14 (by rfl) (by rfl))⟩,
  ⟨12033, .support (SupportBatch44.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch44.ok14 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block204.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block204.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes204
