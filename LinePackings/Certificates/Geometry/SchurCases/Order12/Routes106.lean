module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block106
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch25

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes106
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨7104, .support (SupportBatch25.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok17 (by rfl) (by rfl))⟩,
  ⟨7105, .support (SupportBatch25.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok18 (by rfl) (by rfl))⟩,
  ⟨7106, .support (SupportBatch25.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok18 (by rfl) (by rfl))⟩,
  ⟨7107, .support (SupportBatch25.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok18 (by rfl) (by rfl))⟩,
  ⟨7108, .support (SupportBatch25.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok18 (by rfl) (by rfl))⟩,
  ⟨7110, .support (SupportBatch25.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok19 (by rfl) (by rfl))⟩,
  ⟨7111, .support (SupportBatch25.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok19 (by rfl) (by rfl))⟩,
  ⟨7113, .support (SupportBatch25.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok19 (by rfl) (by rfl))⟩,
  ⟨7114, .support (SupportBatch25.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok19 (by rfl) (by rfl))⟩,
  ⟨7115, .support (SupportBatch25.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok20 (by rfl) (by rfl))⟩,
  ⟨7116, .support (SupportBatch25.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok20 (by rfl) (by rfl))⟩,
  ⟨7117, .support (SupportBatch25.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok20 (by rfl) (by rfl))⟩,
  ⟨7119, .support (SupportBatch25.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok20 (by rfl) (by rfl))⟩,
  ⟨7120, .support (SupportBatch25.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok21 (by rfl) (by rfl))⟩,
  ⟨7121, .support (SupportBatch25.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok21 (by rfl) (by rfl))⟩,
  ⟨7122, .support (SupportBatch25.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok21 (by rfl) (by rfl))⟩,
  ⟨7123, .support (SupportBatch25.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok21 (by rfl) (by rfl))⟩,
  ⟨7124, .support (SupportBatch25.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok22 (by rfl) (by rfl))⟩,
  ⟨7125, .support (SupportBatch25.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok22 (by rfl) (by rfl))⟩,
  ⟨7126, .support (SupportBatch25.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok22 (by rfl) (by rfl))⟩,
  ⟨7127, .support (SupportBatch25.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok22 (by rfl) (by rfl))⟩,
  ⟨7128, .support (SupportBatch25.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok23 (by rfl) (by rfl))⟩,
  ⟨7129, .support (SupportBatch25.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok23 (by rfl) (by rfl))⟩,
  ⟨7130, .support (SupportBatch25.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok23 (by rfl) (by rfl))⟩,
  ⟨7131, .support (SupportBatch25.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok23 (by rfl) (by rfl))⟩,
  ⟨7134, .support (SupportBatch25.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok24 (by rfl) (by rfl))⟩,
  ⟨7135, .support (SupportBatch25.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok24 (by rfl) (by rfl))⟩,
  ⟨7136, .support (SupportBatch25.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok24 (by rfl) (by rfl))⟩,
  ⟨7137, .support (SupportBatch25.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok24 (by rfl) (by rfl))⟩,
  ⟨7138, .support (SupportBatch25.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok25 (by rfl) (by rfl))⟩,
  ⟨7140, .support (SupportBatch25.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok25 (by rfl) (by rfl))⟩,
  ⟨7141, .support (SupportBatch25.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok25 (by rfl) (by rfl))⟩,
  ⟨7142, .support (SupportBatch25.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok25 (by rfl) (by rfl))⟩,
  ⟨7143, .support (SupportBatch25.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok26 (by rfl) (by rfl))⟩,
  ⟨7145, .positive (stress1Chunk_sound StressBatch1.ok12 7145 (by decide))⟩,
  ⟨7146, .support (SupportBatch25.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok26 (by rfl) (by rfl))⟩,
  ⟨7147, .support (SupportBatch25.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok26 (by rfl) (by rfl))⟩,
  ⟨7148, .support (SupportBatch25.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok26 (by rfl) (by rfl))⟩,
  ⟨7149, .support (SupportBatch25.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok27 (by rfl) (by rfl))⟩,
  ⟨7150, .positive (stress1Chunk_sound StressBatch1.ok12 7150 (by decide))⟩,
  ⟨7151, .support (SupportBatch25.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok27 (by rfl) (by rfl))⟩,
  ⟨7154, .support (SupportBatch25.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok27 (by rfl) (by rfl))⟩,
  ⟨7155, .support (SupportBatch25.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok27 (by rfl) (by rfl))⟩,
  ⟨7156, .support (SupportBatch25.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok28 (by rfl) (by rfl))⟩,
  ⟨7158, .support (SupportBatch25.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok28 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block106.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block106.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes106
