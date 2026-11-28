module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block30
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch10
public import LinePackings.Certificates.Cases.Order11.SupportBatch11

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes30
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨4799, .support (SupportBatch10.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok48 (by rfl) (by rfl))⟩,
  ⟨4800, .support (SupportBatch10.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok48 (by rfl) (by rfl))⟩,
  ⟨4801, .support (SupportBatch10.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch10.ok49 (by rfl) (by rfl))⟩,
  ⟨4802, .support (SupportBatch10.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch10.ok49 (by rfl) (by rfl))⟩,
  ⟨4803, .support (SupportBatch10.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch10.ok49 (by rfl) (by rfl))⟩,
  ⟨4805, .support (SupportBatch10.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch10.ok49 (by rfl) (by rfl))⟩,
  ⟨4807, .support (SupportBatch11.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok0 (by rfl) (by rfl))⟩,
  ⟨4808, .support (SupportBatch11.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok0 (by rfl) (by rfl))⟩,
  ⟨4809, .positive (stress1Chunk_sound StressBatch1.ok2 4809 (by decide))⟩,
  ⟨4810, .support (SupportBatch11.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok0 (by rfl) (by rfl))⟩,
  ⟨4811, .support (SupportBatch11.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok0 (by rfl) (by rfl))⟩,
  ⟨4812, .support (SupportBatch11.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok1 (by rfl) (by rfl))⟩,
  ⟨4813, .support (SupportBatch11.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok1 (by rfl) (by rfl))⟩,
  ⟨4815, .support (SupportBatch11.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok1 (by rfl) (by rfl))⟩,
  ⟨4817, .support (SupportBatch11.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok1 (by rfl) (by rfl))⟩,
  ⟨4818, .support (SupportBatch11.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok2 (by rfl) (by rfl))⟩,
  ⟨4820, .positive (stress1Chunk_sound StressBatch1.ok2 4820 (by decide))⟩,
  ⟨4821, .support (SupportBatch11.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok2 (by rfl) (by rfl))⟩,
  ⟨4822, .support (SupportBatch11.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok2 (by rfl) (by rfl))⟩,
  ⟨4947, .positive (stress1Chunk_sound StressBatch1.ok2 4947 (by decide))⟩,
  ⟨4950, .support (SupportBatch11.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok2 (by rfl) (by rfl))⟩,
  ⟨4953, .support (SupportBatch11.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok3 (by rfl) (by rfl))⟩,
  ⟨4956, .support (SupportBatch11.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok3 (by rfl) (by rfl))⟩,
  ⟨4962, .positive (stress1Chunk_sound StressBatch1.ok3 4962 (by decide))⟩,
  ⟨4963, .support (SupportBatch11.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok3 (by rfl) (by rfl))⟩,
  ⟨4966, .support (SupportBatch11.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok3 (by rfl) (by rfl))⟩,
  ⟨4970, .positive (stress1Chunk_sound StressBatch1.ok3 4970 (by decide))⟩,
  ⟨4972, .support (SupportBatch11.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok4 (by rfl) (by rfl))⟩,
  ⟨4973, .support (SupportBatch11.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok4 (by rfl) (by rfl))⟩,
  ⟨4975, .support (SupportBatch11.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok4 (by rfl) (by rfl))⟩,
  ⟨4978, .positive (stress1Chunk_sound StressBatch1.ok3 4978 (by decide))⟩,
  ⟨4979, .support (SupportBatch11.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok4 (by rfl) (by rfl))⟩,
  ⟨4980, .support (SupportBatch11.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok5 (by rfl) (by rfl))⟩,
  ⟨4984, .support (SupportBatch11.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok5 (by rfl) (by rfl))⟩,
  ⟨4996, .support (SupportBatch11.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok5 (by rfl) (by rfl))⟩,
  ⟨4998, .support (SupportBatch11.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok5 (by rfl) (by rfl))⟩,
  ⟨4999, .support (SupportBatch11.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok6 (by rfl) (by rfl))⟩,
  ⟨5001, .positive (stress1Chunk_sound StressBatch1.ok3 5001 (by decide))⟩,
  ⟨5002, .support (SupportBatch11.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok6 (by rfl) (by rfl))⟩,
  ⟨5003, .positive (stress1Chunk_sound StressBatch1.ok3 5003 (by decide))⟩,
  ⟨5004, .support (SupportBatch11.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok6 (by rfl) (by rfl))⟩,
  ⟨5005, .support (SupportBatch11.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok6 (by rfl) (by rfl))⟩,
  ⟨5007, .support (SupportBatch11.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok7 (by rfl) (by rfl))⟩,
  ⟨5009, .support (SupportBatch11.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok7 (by rfl) (by rfl))⟩,
  ⟨5010, .support (SupportBatch11.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok7 (by rfl) (by rfl))⟩,
  ⟨5012, .positive (stress1Chunk_sound StressBatch1.ok3 5012 (by decide))⟩,
  ⟨5013, .support (SupportBatch11.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok7 (by rfl) (by rfl))⟩,
  ⟨5015, .support (SupportBatch11.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok8 (by rfl) (by rfl))⟩,
  ⟨5016, .support (SupportBatch11.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok8 (by rfl) (by rfl))⟩,
  ⟨5047, .support (SupportBatch11.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok8 (by rfl) (by rfl))⟩,
  ⟨5060, .support (SupportBatch11.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok9 (by rfl) (by rfl))⟩,
  ⟨5064, .support (SupportBatch11.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok9 (by rfl) (by rfl))⟩,
  ⟨5066, .support (SupportBatch11.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok9 (by rfl) (by rfl))⟩,
  ⟨5067, .support (SupportBatch11.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok9 (by rfl) (by rfl))⟩,
  ⟨5068, .positive (stress1Chunk_sound StressBatch1.ok3 5068 (by decide))⟩,
  ⟨5070, .support (SupportBatch11.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok10 (by rfl) (by rfl))⟩,
  ⟨5072, .support (SupportBatch11.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok10 (by rfl) (by rfl))⟩,
  ⟨5074, .support (SupportBatch11.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok10 (by rfl) (by rfl))⟩,
  ⟨5076, .support (SupportBatch11.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok10 (by rfl) (by rfl))⟩,
  ⟨5078, .support (SupportBatch11.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok11 (by rfl) (by rfl))⟩,
  ⟨5079, .support (SupportBatch11.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok11 (by rfl) (by rfl))⟩,
  ⟨5082, .support (SupportBatch11.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok11 (by rfl) (by rfl))⟩,
  ⟨5088, .support (SupportBatch11.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok11 (by rfl) (by rfl))⟩,
  ⟨5096, .support (SupportBatch11.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok12 (by rfl) (by rfl))⟩,
  ⟨5097, .support (SupportBatch11.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok12 (by rfl) (by rfl))⟩,
  ⟨5098, .support (SupportBatch11.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok12 (by rfl) (by rfl))⟩,
  ⟨5100, .support (SupportBatch11.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok12 (by rfl) (by rfl))⟩,
  ⟨5101, .support (SupportBatch11.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok13 (by rfl) (by rfl))⟩,
  ⟨5102, .support (SupportBatch11.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok13 (by rfl) (by rfl))⟩,
  ⟨5103, .support (SupportBatch11.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok13 (by rfl) (by rfl))⟩,
  ⟨5104, .support (SupportBatch11.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok13 (by rfl) (by rfl))⟩,
  ⟨5117, .support (SupportBatch11.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok14 (by rfl) (by rfl))⟩,
  ⟨5119, .support (SupportBatch11.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok14 (by rfl) (by rfl))⟩,
  ⟨5128, .positive (stress1Chunk_sound StressBatch1.ok3 5128 (by decide))⟩,
  ⟨5131, .positive (stress1Chunk_sound StressBatch1.ok3 5131 (by decide))⟩,
  ⟨5132, .support (SupportBatch11.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok14 (by rfl) (by rfl))⟩,
  ⟨5133, .positive (stress1Chunk_sound StressBatch1.ok3 5133 (by decide))⟩,
  ⟨5134, .support (SupportBatch11.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok14 (by rfl) (by rfl))⟩,
  ⟨5135, .support (SupportBatch11.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok15 (by rfl) (by rfl))⟩,
  ⟨5137, .support (SupportBatch11.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok15 (by rfl) (by rfl))⟩,
  ⟨5138, .support (SupportBatch11.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok15 (by rfl) (by rfl))⟩,
  ⟨5142, .support (SupportBatch11.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch11.ok15 (by rfl) (by rfl))⟩,
  ⟨5146, .positive (stress1Chunk_sound StressBatch1.ok3 5146 (by decide))⟩,
  ⟨5147, .support (SupportBatch11.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch11.ok16 (by rfl) (by rfl))⟩,
  ⟨5153, .support (SupportBatch11.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch11.ok16 (by rfl) (by rfl))⟩,
  ⟨5161, .support (SupportBatch11.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch11.ok16 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block30.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block30.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes30
