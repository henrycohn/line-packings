module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block204
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch57
public import LinePackings.Certificates.Cases.Order11.SupportBatch58

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes204
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨37171, .support (SupportBatch57.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok48 (by rfl) (by rfl))⟩,
  ⟨37176, .support (SupportBatch57.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok48 (by rfl) (by rfl))⟩,
  ⟨37177, .support (SupportBatch57.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch57.ok49 (by rfl) (by rfl))⟩,
  ⟨37178, .positive (stress1Chunk_sound StressBatch2.ok8 37178 (by decide))⟩,
  ⟨37179, .support (SupportBatch57.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch57.ok49 (by rfl) (by rfl))⟩,
  ⟨37180, .support (SupportBatch57.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch57.ok49 (by rfl) (by rfl))⟩,
  ⟨37181, .positive (stress1Chunk_sound StressBatch2.ok8 37181 (by decide))⟩,
  ⟨37182, .support (SupportBatch57.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch57.ok49 (by rfl) (by rfl))⟩,
  ⟨37183, .support (SupportBatch58.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok0 (by rfl) (by rfl))⟩,
  ⟨37184, .support (SupportBatch58.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok0 (by rfl) (by rfl))⟩,
  ⟨37185, .positive (stress1Chunk_sound StressBatch2.ok8 37185 (by decide))⟩,
  ⟨37186, .support (SupportBatch58.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok0 (by rfl) (by rfl))⟩,
  ⟨37187, .support (SupportBatch58.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok0 (by rfl) (by rfl))⟩,
  ⟨37188, .positive (stress1Chunk_sound StressBatch2.ok8 37188 (by decide))⟩,
  ⟨37189, .support (SupportBatch58.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok1 (by rfl) (by rfl))⟩,
  ⟨37190, .support (SupportBatch58.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok1 (by rfl) (by rfl))⟩,
  ⟨37191, .support (SupportBatch58.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok1 (by rfl) (by rfl))⟩,
  ⟨37192, .positive (stress1Chunk_sound StressBatch2.ok8 37192 (by decide))⟩,
  ⟨37193, .support (SupportBatch58.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok1 (by rfl) (by rfl))⟩,
  ⟨37194, .positive (stress1Chunk_sound StressBatch2.ok8 37194 (by decide))⟩,
  ⟨37195, .support (SupportBatch58.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok2 (by rfl) (by rfl))⟩,
  ⟨37196, .support (SupportBatch58.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok2 (by rfl) (by rfl))⟩,
  ⟨37197, .positive (stress1Chunk_sound StressBatch2.ok8 37197 (by decide))⟩,
  ⟨37198, .positive (stress1Chunk_sound StressBatch2.ok8 37198 (by decide))⟩,
  ⟨37199, .support (SupportBatch58.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok2 (by rfl) (by rfl))⟩,
  ⟨37200, .support (SupportBatch58.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok2 (by rfl) (by rfl))⟩,
  ⟨37201, .support (SupportBatch58.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok3 (by rfl) (by rfl))⟩,
  ⟨37203, .support (SupportBatch58.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok3 (by rfl) (by rfl))⟩,
  ⟨37204, .positive (stress1Chunk_sound StressBatch2.ok8 37204 (by decide))⟩,
  ⟨37205, .support (SupportBatch58.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok3 (by rfl) (by rfl))⟩,
  ⟨37206, .support (SupportBatch58.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok3 (by rfl) (by rfl))⟩,
  ⟨37207, .positive (stress1Chunk_sound StressBatch2.ok8 37207 (by decide))⟩,
  ⟨37208, .support (SupportBatch58.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok4 (by rfl) (by rfl))⟩,
  ⟨37209, .support (SupportBatch58.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok4 (by rfl) (by rfl))⟩,
  ⟨37210, .positive (stress1Chunk_sound StressBatch2.ok8 37210 (by decide))⟩,
  ⟨37211, .support (SupportBatch58.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok4 (by rfl) (by rfl))⟩,
  ⟨37212, .support (SupportBatch58.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok4 (by rfl) (by rfl))⟩,
  ⟨37213, .support (SupportBatch58.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok5 (by rfl) (by rfl))⟩,
  ⟨37214, .support (SupportBatch58.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok5 (by rfl) (by rfl))⟩,
  ⟨37215, .support (SupportBatch58.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok5 (by rfl) (by rfl))⟩,
  ⟨37216, .support (SupportBatch58.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok5 (by rfl) (by rfl))⟩,
  ⟨37217, .positive (stress1Chunk_sound StressBatch2.ok8 37217 (by decide))⟩,
  ⟨37218, .support (SupportBatch58.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok6 (by rfl) (by rfl))⟩,
  ⟨37219, .positive (stress1Chunk_sound StressBatch2.ok8 37219 (by decide))⟩,
  ⟨37220, .support (SupportBatch58.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok6 (by rfl) (by rfl))⟩,
  ⟨37221, .support (SupportBatch58.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok6 (by rfl) (by rfl))⟩,
  ⟨37222, .support (SupportBatch58.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok6 (by rfl) (by rfl))⟩,
  ⟨37223, .support (SupportBatch58.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok7 (by rfl) (by rfl))⟩,
  ⟨37224, .positive (stress1Chunk_sound StressBatch2.ok8 37224 (by decide))⟩,
  ⟨37225, .support (SupportBatch58.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok7 (by rfl) (by rfl))⟩,
  ⟨37226, .support (SupportBatch58.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok7 (by rfl) (by rfl))⟩,
  ⟨37228, .support (SupportBatch58.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok7 (by rfl) (by rfl))⟩,
  ⟨37233, .support (SupportBatch58.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok8 (by rfl) (by rfl))⟩,
  ⟨37236, .support (SupportBatch58.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok8 (by rfl) (by rfl))⟩,
  ⟨37239, .support (SupportBatch58.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok8 (by rfl) (by rfl))⟩,
  ⟨37247, .support (SupportBatch58.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok8 (by rfl) (by rfl))⟩,
  ⟨37249, .support (SupportBatch58.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok9 (by rfl) (by rfl))⟩,
  ⟨37254, .support (SupportBatch58.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok9 (by rfl) (by rfl))⟩,
  ⟨37255, .support (SupportBatch58.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok9 (by rfl) (by rfl))⟩,
  ⟨37258, .support (SupportBatch58.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok10 (by rfl) (by rfl))⟩,
  ⟨37271, .support (SupportBatch58.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok10 (by rfl) (by rfl))⟩,
  ⟨37277, .support (SupportBatch58.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok10 (by rfl) (by rfl))⟩,
  ⟨37279, .support (SupportBatch58.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch58.ok10 (by rfl) (by rfl))⟩,
  ⟨37281, .support (SupportBatch58.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch58.ok11 (by rfl) (by rfl))⟩,
  ⟨37282, .support (SupportBatch58.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch58.ok11 (by rfl) (by rfl))⟩,
  ⟨37283, .support (SupportBatch58.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch58.ok11 (by rfl) (by rfl))⟩,
  ⟨37284, .positive (stress1Chunk_sound StressBatch2.ok8 37284 (by decide))⟩,
  ⟨37285, .positive (stress1Chunk_sound StressBatch2.ok8 37285 (by decide))⟩]

theorem accepted : ∀ r ∈ Block204.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block204.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes204
