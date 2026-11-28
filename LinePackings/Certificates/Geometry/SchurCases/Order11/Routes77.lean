module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block77
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch25

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes77
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨12097, .support (SupportBatch25.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok10 (by rfl) (by rfl))⟩,
  ⟨12099, .support (SupportBatch25.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok10 (by rfl) (by rfl))⟩,
  ⟨12100, .support (SupportBatch25.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok10 (by rfl) (by rfl))⟩,
  ⟨12101, .positive (stress1Chunk_sound StressBatch1.ok12 12101 (by decide))⟩,
  ⟨12102, .support (SupportBatch25.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok10 (by rfl) (by rfl))⟩,
  ⟨12103, .support (SupportBatch25.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok11 (by rfl) (by rfl))⟩,
  ⟨12104, .support (SupportBatch25.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok11 (by rfl) (by rfl))⟩,
  ⟨12107, .support (SupportBatch25.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok11 (by rfl) (by rfl))⟩,
  ⟨12109, .support (SupportBatch25.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok11 (by rfl) (by rfl))⟩,
  ⟨12110, .support (SupportBatch25.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok12 (by rfl) (by rfl))⟩,
  ⟨12111, .support (SupportBatch25.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok12 (by rfl) (by rfl))⟩,
  ⟨12112, .positive (stress1Chunk_sound StressBatch1.ok12 12112 (by decide))⟩,
  ⟨12113, .support (SupportBatch25.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok12 (by rfl) (by rfl))⟩,
  ⟨12114, .support (SupportBatch25.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok12 (by rfl) (by rfl))⟩,
  ⟨12115, .support (SupportBatch25.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok13 (by rfl) (by rfl))⟩,
  ⟨12119, .support (SupportBatch25.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok13 (by rfl) (by rfl))⟩,
  ⟨12122, .support (SupportBatch25.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok13 (by rfl) (by rfl))⟩,
  ⟨12126, .positive (stress1Chunk_sound StressBatch1.ok13 12126 (by decide))⟩,
  ⟨12131, .support (SupportBatch25.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok13 (by rfl) (by rfl))⟩,
  ⟨12143, .support (SupportBatch25.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok14 (by rfl) (by rfl))⟩,
  ⟨12145, .support (SupportBatch25.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok14 (by rfl) (by rfl))⟩,
  ⟨12158, .support (SupportBatch25.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok14 (by rfl) (by rfl))⟩,
  ⟨12165, .support (SupportBatch25.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok15 (by rfl) (by rfl))⟩,
  ⟨12168, .support (SupportBatch25.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok15 (by rfl) (by rfl))⟩,
  ⟨12177, .support (SupportBatch25.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok15 (by rfl) (by rfl))⟩,
  ⟨12181, .support (SupportBatch25.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok15 (by rfl) (by rfl))⟩,
  ⟨12193, .support (SupportBatch25.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok16 (by rfl) (by rfl))⟩,
  ⟨12195, .support (SupportBatch25.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok16 (by rfl) (by rfl))⟩,
  ⟨12199, .support (SupportBatch25.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok16 (by rfl) (by rfl))⟩,
  ⟨12203, .support (SupportBatch25.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok16 (by rfl) (by rfl))⟩,
  ⟨12211, .support (SupportBatch25.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok17 (by rfl) (by rfl))⟩,
  ⟨12212, .support (SupportBatch25.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok17 (by rfl) (by rfl))⟩,
  ⟨12215, .positive (stress1Chunk_sound StressBatch1.ok13 12215 (by decide))⟩,
  ⟨12216, .support (SupportBatch25.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok17 (by rfl) (by rfl))⟩,
  ⟨12217, .support (SupportBatch25.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok18 (by rfl) (by rfl))⟩,
  ⟨12218, .positive (stress1Chunk_sound StressBatch1.ok13 12218 (by decide))⟩,
  ⟨12219, .positive (stress1Chunk_sound StressBatch1.ok13 12219 (by decide))⟩,
  ⟨12220, .support (SupportBatch25.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok18 (by rfl) (by rfl))⟩,
  ⟨12221, .support (SupportBatch25.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok18 (by rfl) (by rfl))⟩,
  ⟨12222, .support (SupportBatch25.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok18 (by rfl) (by rfl))⟩,
  ⟨12225, .support (SupportBatch25.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok19 (by rfl) (by rfl))⟩,
  ⟨12227, .support (SupportBatch25.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok19 (by rfl) (by rfl))⟩,
  ⟨12228, .support (SupportBatch25.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok19 (by rfl) (by rfl))⟩,
  ⟨12229, .support (SupportBatch25.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok19 (by rfl) (by rfl))⟩,
  ⟨12241, .support (SupportBatch25.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok20 (by rfl) (by rfl))⟩,
  ⟨12243, .support (SupportBatch25.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok20 (by rfl) (by rfl))⟩,
  ⟨12246, .support (SupportBatch25.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok20 (by rfl) (by rfl))⟩,
  ⟨12259, .positive (stress1Chunk_sound StressBatch1.ok13 12259 (by decide))⟩,
  ⟨12261, .support (SupportBatch25.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok21 (by rfl) (by rfl))⟩,
  ⟨12263, .support (SupportBatch25.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok21 (by rfl) (by rfl))⟩,
  ⟨12270, .support (SupportBatch25.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok22 (by rfl) (by rfl))⟩,
  ⟨12273, .support (SupportBatch25.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok22 (by rfl) (by rfl))⟩,
  ⟨12276, .support (SupportBatch25.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok22 (by rfl) (by rfl))⟩,
  ⟨12286, .support (SupportBatch25.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok23 (by rfl) (by rfl))⟩,
  ⟨12290, .support (SupportBatch25.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok23 (by rfl) (by rfl))⟩,
  ⟨12291, .positive (stress1Chunk_sound StressBatch1.ok13 12291 (by decide))⟩,
  ⟨12292, .support (SupportBatch25.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok23 (by rfl) (by rfl))⟩,
  ⟨12293, .support (SupportBatch25.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok23 (by rfl) (by rfl))⟩,
  ⟨12294, .support (SupportBatch25.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok24 (by rfl) (by rfl))⟩,
  ⟨12295, .support (SupportBatch25.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok24 (by rfl) (by rfl))⟩,
  ⟨12296, .support (SupportBatch25.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok24 (by rfl) (by rfl))⟩,
  ⟨12298, .support (SupportBatch25.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok24 (by rfl) (by rfl))⟩,
  ⟨12302, .support (SupportBatch25.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok25 (by rfl) (by rfl))⟩,
  ⟨12305, .support (SupportBatch25.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok25 (by rfl) (by rfl))⟩,
  ⟨12310, .support (SupportBatch25.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok25 (by rfl) (by rfl))⟩,
  ⟨12312, .support (SupportBatch25.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok25 (by rfl) (by rfl))⟩,
  ⟨12315, .support (SupportBatch25.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok26 (by rfl) (by rfl))⟩,
  ⟨12319, .positive (stress1Chunk_sound StressBatch1.ok13 12319 (by decide))⟩,
  ⟨12320, .support (SupportBatch25.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok26 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block77.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block77.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes77
