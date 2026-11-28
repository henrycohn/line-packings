module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block466
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch92

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes466
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨30132, .positive (stress1Chunk_sound StressBatch2.ok14 30132 (by decide))⟩,
  ⟨30133, .support (SupportBatch92.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok28 (by rfl) (by rfl))⟩,
  ⟨30137, .support (SupportBatch92.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok28 (by rfl) (by rfl))⟩,
  ⟨30139, .support (SupportBatch92.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok29 (by rfl) (by rfl))⟩,
  ⟨30140, .support (SupportBatch92.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok29 (by rfl) (by rfl))⟩,
  ⟨30141, .support (SupportBatch92.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok29 (by rfl) (by rfl))⟩,
  ⟨30142, .support (SupportBatch92.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok29 (by rfl) (by rfl))⟩,
  ⟨30143, .support (SupportBatch92.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok30 (by rfl) (by rfl))⟩,
  ⟨30144, .support (SupportBatch92.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok30 (by rfl) (by rfl))⟩,
  ⟨30145, .support (SupportBatch92.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok30 (by rfl) (by rfl))⟩,
  ⟨30146, .support (SupportBatch92.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok30 (by rfl) (by rfl))⟩,
  ⟨30147, .support (SupportBatch92.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok31 (by rfl) (by rfl))⟩,
  ⟨30148, .positive (stress1Chunk_sound StressBatch2.ok14 30148 (by decide))⟩,
  ⟨30149, .support (SupportBatch92.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok31 (by rfl) (by rfl))⟩,
  ⟨30150, .support (SupportBatch92.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok31 (by rfl) (by rfl))⟩,
  ⟨30151, .positive (stress1Chunk_sound StressBatch2.ok14 30151 (by decide))⟩,
  ⟨30152, .support (SupportBatch92.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok31 (by rfl) (by rfl))⟩,
  ⟨30153, .support (SupportBatch92.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok32 (by rfl) (by rfl))⟩,
  ⟨30154, .positive (stress1Chunk_sound StressBatch2.ok14 30154 (by decide))⟩,
  ⟨30155, .positive (stress1Chunk_sound StressBatch2.ok14 30155 (by decide))⟩,
  ⟨30156, .positive (stress1Chunk_sound StressBatch2.ok14 30156 (by decide))⟩,
  ⟨30157, .support (SupportBatch92.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok32 (by rfl) (by rfl))⟩,
  ⟨30158, .support (SupportBatch92.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok32 (by rfl) (by rfl))⟩,
  ⟨30159, .support (SupportBatch92.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok32 (by rfl) (by rfl))⟩,
  ⟨30162, .support (SupportBatch92.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok33 (by rfl) (by rfl))⟩,
  ⟨30163, .support (SupportBatch92.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok33 (by rfl) (by rfl))⟩,
  ⟨30164, .support (SupportBatch92.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok33 (by rfl) (by rfl))⟩,
  ⟨30165, .support (SupportBatch92.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok34 (by rfl) (by rfl))⟩,
  ⟨30166, .support (SupportBatch92.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok34 (by rfl) (by rfl))⟩,
  ⟨30167, .support (SupportBatch92.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok34 (by rfl) (by rfl))⟩,
  ⟨30168, .positive (stress1Chunk_sound StressBatch2.ok14 30168 (by decide))⟩,
  ⟨30169, .support (SupportBatch92.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok34 (by rfl) (by rfl))⟩,
  ⟨30170, .support (SupportBatch92.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok35 (by rfl) (by rfl))⟩,
  ⟨30171, .support (SupportBatch92.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok35 (by rfl) (by rfl))⟩,
  ⟨30172, .support (SupportBatch92.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok35 (by rfl) (by rfl))⟩,
  ⟨30177, .positive (stress1Chunk_sound StressBatch2.ok14 30177 (by decide))⟩,
  ⟨30178, .support (SupportBatch92.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok36 (by rfl) (by rfl))⟩,
  ⟨30179, .support (SupportBatch92.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok36 (by rfl) (by rfl))⟩,
  ⟨30180, .positive (stress1Chunk_sound StressBatch2.ok14 30180 (by decide))⟩,
  ⟨30181, .support (SupportBatch92.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch92.ok36 (by rfl) (by rfl))⟩,
  ⟨30182, .positive (stress1Chunk_sound StressBatch2.ok14 30182 (by decide))⟩,
  ⟨30183, .support (SupportBatch92.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch92.ok37 (by rfl) (by rfl))⟩,
  ⟨30184, .support (SupportBatch92.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch92.ok37 (by rfl) (by rfl))⟩,
  ⟨30185, .support (SupportBatch92.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch92.ok37 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block466.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block466.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes466
