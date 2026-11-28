module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block118
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch28

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes118
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨7987, .support (SupportBatch28.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok16 (by rfl) (by rfl))⟩,
  ⟨7988, .support (SupportBatch28.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok17 (by rfl) (by rfl))⟩,
  ⟨7989, .support (SupportBatch28.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok17 (by rfl) (by rfl))⟩,
  ⟨7990, .support (SupportBatch28.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok17 (by rfl) (by rfl))⟩,
  ⟨7991, .support (SupportBatch28.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok17 (by rfl) (by rfl))⟩,
  ⟨7992, .support (SupportBatch28.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok18 (by rfl) (by rfl))⟩,
  ⟨7993, .support (SupportBatch28.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok18 (by rfl) (by rfl))⟩,
  ⟨7994, .support (SupportBatch28.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok18 (by rfl) (by rfl))⟩,
  ⟨7995, .positive (stress1Chunk_sound StressBatch2.ok0 7995 (by decide))⟩,
  ⟨7996, .support (SupportBatch28.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok18 (by rfl) (by rfl))⟩,
  ⟨7997, .support (SupportBatch28.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok19 (by rfl) (by rfl))⟩,
  ⟨7998, .support (SupportBatch28.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok19 (by rfl) (by rfl))⟩,
  ⟨7999, .support (SupportBatch28.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok19 (by rfl) (by rfl))⟩,
  ⟨8000, .support (SupportBatch28.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok19 (by rfl) (by rfl))⟩,
  ⟨8001, .positive (stress1Chunk_sound StressBatch2.ok1 8001 (by decide))⟩,
  ⟨8002, .support (SupportBatch28.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok20 (by rfl) (by rfl))⟩,
  ⟨8003, .support (SupportBatch28.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok20 (by rfl) (by rfl))⟩,
  ⟨8004, .support (SupportBatch28.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok20 (by rfl) (by rfl))⟩,
  ⟨8010, .support (SupportBatch28.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok20 (by rfl) (by rfl))⟩,
  ⟨8012, .support (SupportBatch28.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok21 (by rfl) (by rfl))⟩,
  ⟨8013, .support (SupportBatch28.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok21 (by rfl) (by rfl))⟩,
  ⟨8014, .support (SupportBatch28.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok21 (by rfl) (by rfl))⟩,
  ⟨8015, .support (SupportBatch28.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok21 (by rfl) (by rfl))⟩,
  ⟨8016, .support (SupportBatch28.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok22 (by rfl) (by rfl))⟩,
  ⟨8017, .support (SupportBatch28.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok22 (by rfl) (by rfl))⟩,
  ⟨8018, .support (SupportBatch28.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok22 (by rfl) (by rfl))⟩,
  ⟨8019, .support (SupportBatch28.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok22 (by rfl) (by rfl))⟩,
  ⟨8020, .support (SupportBatch28.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok23 (by rfl) (by rfl))⟩,
  ⟨8021, .support (SupportBatch28.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok23 (by rfl) (by rfl))⟩,
  ⟨8022, .support (SupportBatch28.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok23 (by rfl) (by rfl))⟩,
  ⟨8023, .support (SupportBatch28.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok23 (by rfl) (by rfl))⟩,
  ⟨8027, .support (SupportBatch28.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok24 (by rfl) (by rfl))⟩,
  ⟨8028, .support (SupportBatch28.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok24 (by rfl) (by rfl))⟩,
  ⟨8030, .support (SupportBatch28.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok24 (by rfl) (by rfl))⟩,
  ⟨8031, .support (SupportBatch28.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok24 (by rfl) (by rfl))⟩,
  ⟨8032, .support (SupportBatch28.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok25 (by rfl) (by rfl))⟩,
  ⟨8033, .support (SupportBatch28.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok25 (by rfl) (by rfl))⟩,
  ⟨8034, .support (SupportBatch28.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok25 (by rfl) (by rfl))⟩,
  ⟨8035, .support (SupportBatch28.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok25 (by rfl) (by rfl))⟩,
  ⟨8036, .support (SupportBatch28.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok26 (by rfl) (by rfl))⟩,
  ⟨8037, .support (SupportBatch28.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok26 (by rfl) (by rfl))⟩,
  ⟨8038, .support (SupportBatch28.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok26 (by rfl) (by rfl))⟩,
  ⟨8039, .support (SupportBatch28.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok26 (by rfl) (by rfl))⟩,
  ⟨8043, .positive (stress1Chunk_sound StressBatch2.ok1 8043 (by decide))⟩,
  ⟨8044, .support (SupportBatch28.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok27 (by rfl) (by rfl))⟩,
  ⟨8045, .support (SupportBatch28.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok27 (by rfl) (by rfl))⟩,
  ⟨8046, .support (SupportBatch28.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok27 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block118.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block118.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes118
