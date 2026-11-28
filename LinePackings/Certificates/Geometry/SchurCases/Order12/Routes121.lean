module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block121
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch29

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes121
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨8202, .positive (stress1Chunk_sound StressBatch2.ok1 8202 (by decide))⟩,
  ⟨8203, .positive (stress1Chunk_sound StressBatch2.ok1 8203 (by decide))⟩,
  ⟨8204, .support (SupportBatch29.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok4 (by rfl) (by rfl))⟩,
  ⟨8205, .positive (stress1Chunk_sound StressBatch2.ok2 8205 (by decide))⟩,
  ⟨8206, .support (SupportBatch29.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok4 (by rfl) (by rfl))⟩,
  ⟨8208, .support (SupportBatch29.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok4 (by rfl) (by rfl))⟩,
  ⟨8209, .support (SupportBatch29.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok5 (by rfl) (by rfl))⟩,
  ⟨8210, .support (SupportBatch29.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok5 (by rfl) (by rfl))⟩,
  ⟨8212, .support (SupportBatch29.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok5 (by rfl) (by rfl))⟩,
  ⟨8213, .support (SupportBatch29.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok5 (by rfl) (by rfl))⟩,
  ⟨8214, .support (SupportBatch29.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok6 (by rfl) (by rfl))⟩,
  ⟨8215, .support (SupportBatch29.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok6 (by rfl) (by rfl))⟩,
  ⟨8216, .support (SupportBatch29.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok6 (by rfl) (by rfl))⟩,
  ⟨8217, .support (SupportBatch29.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok6 (by rfl) (by rfl))⟩,
  ⟨8218, .support (SupportBatch29.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok7 (by rfl) (by rfl))⟩,
  ⟨8219, .support (SupportBatch29.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok7 (by rfl) (by rfl))⟩,
  ⟨8220, .support (SupportBatch29.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok7 (by rfl) (by rfl))⟩,
  ⟨8221, .support (SupportBatch29.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok7 (by rfl) (by rfl))⟩,
  ⟨8222, .support (SupportBatch29.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok8 (by rfl) (by rfl))⟩,
  ⟨8224, .support (SupportBatch29.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok8 (by rfl) (by rfl))⟩,
  ⟨8226, .support (SupportBatch29.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok8 (by rfl) (by rfl))⟩,
  ⟨8227, .support (SupportBatch29.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok8 (by rfl) (by rfl))⟩,
  ⟨8228, .support (SupportBatch29.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok9 (by rfl) (by rfl))⟩,
  ⟨8230, .support (SupportBatch29.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok9 (by rfl) (by rfl))⟩,
  ⟨8233, .support (SupportBatch29.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok9 (by rfl) (by rfl))⟩,
  ⟨8235, .support (SupportBatch29.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok9 (by rfl) (by rfl))⟩,
  ⟨8236, .support (SupportBatch29.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok10 (by rfl) (by rfl))⟩,
  ⟨8237, .support (SupportBatch29.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok10 (by rfl) (by rfl))⟩,
  ⟨8238, .support (SupportBatch29.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok10 (by rfl) (by rfl))⟩,
  ⟨8239, .support (SupportBatch29.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok10 (by rfl) (by rfl))⟩,
  ⟨8240, .support (SupportBatch29.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok11 (by rfl) (by rfl))⟩,
  ⟨8242, .support (SupportBatch29.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok11 (by rfl) (by rfl))⟩,
  ⟨8243, .positive (stress1Chunk_sound StressBatch2.ok2 8243 (by decide))⟩,
  ⟨8244, .support (SupportBatch29.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok11 (by rfl) (by rfl))⟩,
  ⟨8245, .support (SupportBatch29.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok11 (by rfl) (by rfl))⟩,
  ⟨8247, .support (SupportBatch29.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok12 (by rfl) (by rfl))⟩,
  ⟨8248, .support (SupportBatch29.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok12 (by rfl) (by rfl))⟩,
  ⟨8249, .support (SupportBatch29.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok12 (by rfl) (by rfl))⟩,
  ⟨8251, .support (SupportBatch29.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok12 (by rfl) (by rfl))⟩,
  ⟨8252, .support (SupportBatch29.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok13 (by rfl) (by rfl))⟩,
  ⟨8253, .support (SupportBatch29.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok13 (by rfl) (by rfl))⟩,
  ⟨8254, .support (SupportBatch29.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok13 (by rfl) (by rfl))⟩,
  ⟨8255, .support (SupportBatch29.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok13 (by rfl) (by rfl))⟩,
  ⟨8256, .support (SupportBatch29.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok14 (by rfl) (by rfl))⟩,
  ⟨8257, .support (SupportBatch29.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok14 (by rfl) (by rfl))⟩,
  ⟨8258, .support (SupportBatch29.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok14 (by rfl) (by rfl))⟩,
  ⟨8259, .support (SupportBatch29.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok14 (by rfl) (by rfl))⟩,
  ⟨8260, .support (SupportBatch29.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok15 (by rfl) (by rfl))⟩,
  ⟨8261, .support (SupportBatch29.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok15 (by rfl) (by rfl))⟩,
  ⟨8263, .support (SupportBatch29.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok15 (by rfl) (by rfl))⟩,
  ⟨8264, .support (SupportBatch29.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok15 (by rfl) (by rfl))⟩,
  ⟨8268, .support (SupportBatch29.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok16 (by rfl) (by rfl))⟩,
  ⟨8270, .support (SupportBatch29.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok16 (by rfl) (by rfl))⟩,
  ⟨8272, .support (SupportBatch29.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok16 (by rfl) (by rfl))⟩,
  ⟨8273, .support (SupportBatch29.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok16 (by rfl) (by rfl))⟩,
  ⟨8277, .support (SupportBatch29.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok17 (by rfl) (by rfl))⟩,
  ⟨8280, .support (SupportBatch29.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok17 (by rfl) (by rfl))⟩,
  ⟨8284, .support (SupportBatch29.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok17 (by rfl) (by rfl))⟩,
  ⟨8288, .positive (stress1Chunk_sound StressBatch2.ok2 8288 (by decide))⟩,
  ⟨8289, .support (SupportBatch29.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok17 (by rfl) (by rfl))⟩,
  ⟨8292, .support (SupportBatch29.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok18 (by rfl) (by rfl))⟩,
  ⟨8293, .support (SupportBatch29.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok18 (by rfl) (by rfl))⟩,
  ⟨8294, .support (SupportBatch29.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok19 (by rfl) (by rfl))⟩,
  ⟨8298, .support (SupportBatch29.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok19 (by rfl) (by rfl))⟩,
  ⟨8299, .support (SupportBatch29.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok19 (by rfl) (by rfl))⟩,
  ⟨8300, .support (SupportBatch29.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok19 (by rfl) (by rfl))⟩,
  ⟨8301, .support (SupportBatch29.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok20 (by rfl) (by rfl))⟩,
  ⟨8302, .support (SupportBatch29.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok20 (by rfl) (by rfl))⟩,
  ⟨8303, .positive (stress1Chunk_sound StressBatch2.ok2 8303 (by decide))⟩,
  ⟨8304, .support (SupportBatch29.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok20 (by rfl) (by rfl))⟩,
  ⟨8305, .positive (stress1Chunk_sound StressBatch2.ok2 8305 (by decide))⟩,
  ⟨8306, .support (SupportBatch29.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok20 (by rfl) (by rfl))⟩,
  ⟨8307, .positive (stress1Chunk_sound StressBatch2.ok2 8307 (by decide))⟩,
  ⟨8308, .positive (stress1Chunk_sound StressBatch2.ok2 8308 (by decide))⟩,
  ⟨8309, .positive (stress1Chunk_sound StressBatch2.ok2 8309 (by decide))⟩,
  ⟨8310, .positive (stress1Chunk_sound StressBatch2.ok2 8310 (by decide))⟩]

theorem accepted : ∀ r ∈ Block121.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block121.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes121
