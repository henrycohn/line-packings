module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block74
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch1
public import LinePackings.Certificates.Cases.Order12.SupportBatch17
public import LinePackings.Certificates.Cases.Order12.SupportBatch18

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes74
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨5127, .support (SupportBatch17.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok49 (by rfl) (by rfl))⟩,
  ⟨5128, .support (SupportBatch17.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok49 (by rfl) (by rfl))⟩,
  ⟨5129, .support (SupportBatch18.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok0 (by rfl) (by rfl))⟩,
  ⟨5130, .support (SupportBatch18.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok0 (by rfl) (by rfl))⟩,
  ⟨5131, .support (SupportBatch18.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok0 (by rfl) (by rfl))⟩,
  ⟨5133, .support (SupportBatch18.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok0 (by rfl) (by rfl))⟩,
  ⟨5134, .support (SupportBatch18.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok1 (by rfl) (by rfl))⟩,
  ⟨5135, .support (SupportBatch18.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok1 (by rfl) (by rfl))⟩,
  ⟨5136, .support (SupportBatch18.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok1 (by rfl) (by rfl))⟩,
  ⟨5137, .support (SupportBatch18.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok1 (by rfl) (by rfl))⟩,
  ⟨5138, .support (SupportBatch18.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok2 (by rfl) (by rfl))⟩,
  ⟨5139, .positive (stress1Chunk_sound StressBatch1.ok5 5139 (by decide))⟩,
  ⟨5140, .positive (stress1Chunk_sound StressBatch1.ok5 5140 (by decide))⟩,
  ⟨5141, .positive (stress1Chunk_sound StressBatch1.ok5 5141 (by decide))⟩,
  ⟨5142, .positive (stress1Chunk_sound StressBatch1.ok5 5142 (by decide))⟩,
  ⟨5143, .positive (stress1Chunk_sound StressBatch1.ok5 5143 (by decide))⟩,
  ⟨5144, .support (SupportBatch18.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok2 (by rfl) (by rfl))⟩,
  ⟨5145, .support (SupportBatch18.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok2 (by rfl) (by rfl))⟩,
  ⟨5149, .support (SupportBatch18.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok3 (by rfl) (by rfl))⟩,
  ⟨5150, .support (SupportBatch18.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok3 (by rfl) (by rfl))⟩,
  ⟨5151, .support (SupportBatch18.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok4 (by rfl) (by rfl))⟩,
  ⟨5152, .support (SupportBatch18.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok4 (by rfl) (by rfl))⟩,
  ⟨5153, .support (SupportBatch18.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok4 (by rfl) (by rfl))⟩,
  ⟨5154, .support (SupportBatch18.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok4 (by rfl) (by rfl))⟩,
  ⟨5155, .support (SupportBatch18.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok5 (by rfl) (by rfl))⟩,
  ⟨5156, .support (SupportBatch18.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok5 (by rfl) (by rfl))⟩,
  ⟨5157, .support (SupportBatch18.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok5 (by rfl) (by rfl))⟩,
  ⟨5158, .support (SupportBatch18.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok5 (by rfl) (by rfl))⟩,
  ⟨5159, .support (SupportBatch18.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok6 (by rfl) (by rfl))⟩,
  ⟨5160, .support (SupportBatch18.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok6 (by rfl) (by rfl))⟩,
  ⟨5161, .support (SupportBatch18.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok6 (by rfl) (by rfl))⟩,
  ⟨5162, .support (SupportBatch18.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok6 (by rfl) (by rfl))⟩,
  ⟨5163, .support (SupportBatch18.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok7 (by rfl) (by rfl))⟩,
  ⟨5164, .positive (stress1Chunk_sound StressBatch1.ok5 5164 (by decide))⟩,
  ⟨5165, .positive (stress1Chunk_sound StressBatch1.ok5 5165 (by decide))⟩,
  ⟨5166, .positive (stress1Chunk_sound StressBatch1.ok5 5166 (by decide))⟩,
  ⟨5167, .positive (stress1Chunk_sound StressBatch1.ok6 5167 (by decide))⟩,
  ⟨5168, .support (SupportBatch18.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok7 (by rfl) (by rfl))⟩,
  ⟨5169, .support (SupportBatch18.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok7 (by rfl) (by rfl))⟩,
  ⟨5170, .support (SupportBatch18.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok7 (by rfl) (by rfl))⟩,
  ⟨5171, .support (SupportBatch18.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok8 (by rfl) (by rfl))⟩,
  ⟨5172, .support (SupportBatch18.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok8 (by rfl) (by rfl))⟩,
  ⟨5173, .support (SupportBatch18.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok8 (by rfl) (by rfl))⟩,
  ⟨5174, .support (SupportBatch18.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok8 (by rfl) (by rfl))⟩,
  ⟨5175, .support (SupportBatch18.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok9 (by rfl) (by rfl))⟩,
  ⟨5176, .support (SupportBatch18.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok9 (by rfl) (by rfl))⟩,
  ⟨5177, .support (SupportBatch18.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok9 (by rfl) (by rfl))⟩,
  ⟨5178, .support (SupportBatch18.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok9 (by rfl) (by rfl))⟩,
  ⟨5179, .support (SupportBatch18.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok10 (by rfl) (by rfl))⟩,
  ⟨5180, .support (SupportBatch18.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok10 (by rfl) (by rfl))⟩,
  ⟨5181, .support (SupportBatch18.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok10 (by rfl) (by rfl))⟩,
  ⟨5182, .support (SupportBatch18.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok10 (by rfl) (by rfl))⟩,
  ⟨5183, .support (SupportBatch18.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok11 (by rfl) (by rfl))⟩,
  ⟨5184, .support (SupportBatch18.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok11 (by rfl) (by rfl))⟩,
  ⟨5185, .positive (stress1Chunk_sound StressBatch1.ok6 5185 (by decide))⟩,
  ⟨5186, .positive (stress1Chunk_sound StressBatch1.ok6 5186 (by decide))⟩,
  ⟨5187, .positive (stress1Chunk_sound StressBatch1.ok6 5187 (by decide))⟩,
  ⟨5189, .positive (stress1Chunk_sound StressBatch1.ok6 5189 (by decide))⟩,
  ⟨5190, .positive (stress1Chunk_sound StressBatch1.ok6 5190 (by decide))⟩,
  ⟨5191, .positive (stress1Chunk_sound StressBatch1.ok6 5191 (by decide))⟩,
  ⟨5192, .positive (stress1Chunk_sound StressBatch1.ok6 5192 (by decide))⟩,
  ⟨5193, .positive (stress1Chunk_sound StressBatch1.ok6 5193 (by decide))⟩,
  ⟨5194, .positive (stress1Chunk_sound StressBatch1.ok6 5194 (by decide))⟩,
  ⟨5195, .positive (stress1Chunk_sound StressBatch1.ok6 5195 (by decide))⟩,
  ⟨5196, .support (SupportBatch18.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok11 (by rfl) (by rfl))⟩,
  ⟨5197, .support (SupportBatch18.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok11 (by rfl) (by rfl))⟩,
  ⟨5198, .positive (stress1Chunk_sound StressBatch1.ok6 5198 (by decide))⟩,
  ⟨5199, .support (SupportBatch18.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok12 (by rfl) (by rfl))⟩,
  ⟨5200, .support (SupportBatch18.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok12 (by rfl) (by rfl))⟩,
  ⟨5201, .positive (stress1Chunk_sound StressBatch1.ok6 5201 (by decide))⟩,
  ⟨5202, .support (SupportBatch18.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok12 (by rfl) (by rfl))⟩,
  ⟨5203, .support (SupportBatch18.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok12 (by rfl) (by rfl))⟩,
  ⟨5204, .support (SupportBatch18.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok13 (by rfl) (by rfl))⟩,
  ⟨5206, .support (SupportBatch18.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok13 (by rfl) (by rfl))⟩,
  ⟨5207, .support (SupportBatch18.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok13 (by rfl) (by rfl))⟩,
  ⟨5208, .support (SupportBatch18.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok14 (by rfl) (by rfl))⟩,
  ⟨5209, .support (SupportBatch18.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok14 (by rfl) (by rfl))⟩,
  ⟨5212, .support (SupportBatch18.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok14 (by rfl) (by rfl))⟩,
  ⟨5213, .support (SupportBatch18.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok14 (by rfl) (by rfl))⟩,
  ⟨5214, .support (SupportBatch18.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok15 (by rfl) (by rfl))⟩,
  ⟨5215, .support (SupportBatch18.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok15 (by rfl) (by rfl))⟩,
  ⟨5216, .positive (stress1Chunk_sound StressBatch1.ok6 5216 (by decide))⟩,
  ⟨5217, .support (SupportBatch18.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok15 (by rfl) (by rfl))⟩,
  ⟨5218, .support (SupportBatch18.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok15 (by rfl) (by rfl))⟩,
  ⟨5219, .support (SupportBatch18.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok16 (by rfl) (by rfl))⟩,
  ⟨5220, .support (SupportBatch18.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok16 (by rfl) (by rfl))⟩,
  ⟨5221, .support (SupportBatch18.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok16 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block74.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block74.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes74
