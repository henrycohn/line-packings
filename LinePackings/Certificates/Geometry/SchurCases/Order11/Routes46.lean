module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block46
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch16

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes46
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨8345, .support (SupportBatch16.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok4 (by rfl) (by rfl))⟩,
  ⟨8346, .support (SupportBatch16.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok4 (by rfl) (by rfl))⟩,
  ⟨8347, .support (SupportBatch16.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok4 (by rfl) (by rfl))⟩,
  ⟨8348, .support (SupportBatch16.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok5 (by rfl) (by rfl))⟩,
  ⟨8350, .support (SupportBatch16.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok5 (by rfl) (by rfl))⟩,
  ⟨8351, .support (SupportBatch16.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok5 (by rfl) (by rfl))⟩,
  ⟨8352, .support (SupportBatch16.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok5 (by rfl) (by rfl))⟩,
  ⟨8353, .support (SupportBatch16.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok6 (by rfl) (by rfl))⟩,
  ⟨8354, .support (SupportBatch16.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok6 (by rfl) (by rfl))⟩,
  ⟨8355, .support (SupportBatch16.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok6 (by rfl) (by rfl))⟩,
  ⟨8356, .support (SupportBatch16.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok6 (by rfl) (by rfl))⟩,
  ⟨8357, .support (SupportBatch16.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok7 (by rfl) (by rfl))⟩,
  ⟨8359, .support (SupportBatch16.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok7 (by rfl) (by rfl))⟩,
  ⟨8360, .support (SupportBatch16.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok7 (by rfl) (by rfl))⟩,
  ⟨8361, .support (SupportBatch16.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok7 (by rfl) (by rfl))⟩,
  ⟨8362, .support (SupportBatch16.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok8 (by rfl) (by rfl))⟩,
  ⟨8364, .support (SupportBatch16.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok8 (by rfl) (by rfl))⟩,
  ⟨8365, .support (SupportBatch16.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok8 (by rfl) (by rfl))⟩,
  ⟨8366, .support (SupportBatch16.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok8 (by rfl) (by rfl))⟩,
  ⟨8367, .support (SupportBatch16.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok9 (by rfl) (by rfl))⟩,
  ⟨8368, .support (SupportBatch16.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok9 (by rfl) (by rfl))⟩,
  ⟨8402, .support (SupportBatch16.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok9 (by rfl) (by rfl))⟩,
  ⟨8403, .positive (stress1Chunk_sound StressBatch1.ok8 8403 (by decide))⟩,
  ⟨8404, .support (SupportBatch16.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok9 (by rfl) (by rfl))⟩,
  ⟨8405, .support (SupportBatch16.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok10 (by rfl) (by rfl))⟩,
  ⟨8406, .positive (stress1Chunk_sound StressBatch1.ok8 8406 (by decide))⟩,
  ⟨8408, .support (SupportBatch16.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok10 (by rfl) (by rfl))⟩,
  ⟨8409, .support (SupportBatch16.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok10 (by rfl) (by rfl))⟩,
  ⟨8410, .support (SupportBatch16.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok11 (by rfl) (by rfl))⟩,
  ⟨8412, .support (SupportBatch16.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok11 (by rfl) (by rfl))⟩,
  ⟨8414, .support (SupportBatch16.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok11 (by rfl) (by rfl))⟩,
  ⟨8415, .support (SupportBatch16.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok11 (by rfl) (by rfl))⟩,
  ⟨8416, .support (SupportBatch16.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok12 (by rfl) (by rfl))⟩,
  ⟨8418, .support (SupportBatch16.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok12 (by rfl) (by rfl))⟩,
  ⟨8422, .support (SupportBatch16.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok12 (by rfl) (by rfl))⟩,
  ⟨8423, .support (SupportBatch16.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok12 (by rfl) (by rfl))⟩,
  ⟨8424, .support (SupportBatch16.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok13 (by rfl) (by rfl))⟩,
  ⟨8425, .support (SupportBatch16.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok13 (by rfl) (by rfl))⟩,
  ⟨8436, .support (SupportBatch16.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok13 (by rfl) (by rfl))⟩,
  ⟨8437, .support (SupportBatch16.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok13 (by rfl) (by rfl))⟩,
  ⟨8438, .support (SupportBatch16.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok14 (by rfl) (by rfl))⟩,
  ⟨8439, .positive (stress1Chunk_sound StressBatch1.ok8 8439 (by decide))⟩,
  ⟨8440, .support (SupportBatch16.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok14 (by rfl) (by rfl))⟩,
  ⟨8443, .positive (stress1Chunk_sound StressBatch1.ok8 8443 (by decide))⟩,
  ⟨8444, .support (SupportBatch16.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok14 (by rfl) (by rfl))⟩,
  ⟨8445, .support (SupportBatch16.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok15 (by rfl) (by rfl))⟩,
  ⟨8446, .support (SupportBatch16.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok15 (by rfl) (by rfl))⟩,
  ⟨8447, .positive (stress1Chunk_sound StressBatch1.ok8 8447 (by decide))⟩,
  ⟨8448, .support (SupportBatch16.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok15 (by rfl) (by rfl))⟩,
  ⟨8449, .support (SupportBatch16.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok15 (by rfl) (by rfl))⟩,
  ⟨8451, .support (SupportBatch16.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok16 (by rfl) (by rfl))⟩,
  ⟨8452, .support (SupportBatch16.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok16 (by rfl) (by rfl))⟩,
  ⟨8454, .support (SupportBatch16.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok16 (by rfl) (by rfl))⟩,
  ⟨8455, .support (SupportBatch16.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok16 (by rfl) (by rfl))⟩,
  ⟨8461, .support (SupportBatch16.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok17 (by rfl) (by rfl))⟩,
  ⟨8463, .support (SupportBatch16.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok17 (by rfl) (by rfl))⟩,
  ⟨8464, .positive (stress1Chunk_sound StressBatch1.ok8 8464 (by decide))⟩,
  ⟨8465, .support (SupportBatch16.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok17 (by rfl) (by rfl))⟩,
  ⟨8468, .support (SupportBatch16.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok17 (by rfl) (by rfl))⟩,
  ⟨8469, .support (SupportBatch16.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok18 (by rfl) (by rfl))⟩,
  ⟨8470, .support (SupportBatch16.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok18 (by rfl) (by rfl))⟩,
  ⟨8471, .support (SupportBatch16.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok18 (by rfl) (by rfl))⟩,
  ⟨8472, .positive (stress1Chunk_sound StressBatch1.ok8 8472 (by decide))⟩,
  ⟨8473, .support (SupportBatch16.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok18 (by rfl) (by rfl))⟩,
  ⟨8474, .positive (stress1Chunk_sound StressBatch1.ok8 8474 (by decide))⟩,
  ⟨8475, .support (SupportBatch16.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok19 (by rfl) (by rfl))⟩,
  ⟨8476, .support (SupportBatch16.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok19 (by rfl) (by rfl))⟩,
  ⟨8478, .support (SupportBatch16.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok19 (by rfl) (by rfl))⟩,
  ⟨8498, .support (SupportBatch16.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok20 (by rfl) (by rfl))⟩,
  ⟨8501, .support (SupportBatch16.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok20 (by rfl) (by rfl))⟩,
  ⟨8547, .support (SupportBatch16.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch16.ok20 (by rfl) (by rfl))⟩,
  ⟨8548, .support (SupportBatch16.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch16.ok20 (by rfl) (by rfl))⟩,
  ⟨8551, .support (SupportBatch16.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok21 (by rfl) (by rfl))⟩,
  ⟨8552, .support (SupportBatch16.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch16.ok21 (by rfl) (by rfl))⟩,
  ⟨8553, .support (SupportBatch16.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch16.ok22 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block46.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block46.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes46
