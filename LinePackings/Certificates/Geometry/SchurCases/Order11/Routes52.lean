module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block52
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch17
public import LinePackings.Certificates.Cases.Order11.SupportBatch18

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes52
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨9632, .support (SupportBatch17.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok48 (by rfl) (by rfl))⟩,
  ⟨9634, .support (SupportBatch17.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok48 (by rfl) (by rfl))⟩,
  ⟨9636, .support (SupportBatch17.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok48 (by rfl) (by rfl))⟩,
  ⟨9637, .support (SupportBatch17.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok48 (by rfl) (by rfl))⟩,
  ⟨9638, .support (SupportBatch17.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch17.ok49 (by rfl) (by rfl))⟩,
  ⟨9639, .support (SupportBatch17.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch17.ok49 (by rfl) (by rfl))⟩,
  ⟨9644, .support (SupportBatch17.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch17.ok49 (by rfl) (by rfl))⟩,
  ⟨9646, .support (SupportBatch17.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch17.ok49 (by rfl) (by rfl))⟩,
  ⟨9647, .support (SupportBatch18.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok0 (by rfl) (by rfl))⟩,
  ⟨9648, .support (SupportBatch18.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok0 (by rfl) (by rfl))⟩,
  ⟨9649, .support (SupportBatch18.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok0 (by rfl) (by rfl))⟩,
  ⟨9651, .support (SupportBatch18.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok0 (by rfl) (by rfl))⟩,
  ⟨9652, .positive (stress1Chunk_sound StressBatch1.ok8 9652 (by decide))⟩,
  ⟨9653, .support (SupportBatch18.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok1 (by rfl) (by rfl))⟩,
  ⟨9654, .support (SupportBatch18.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok1 (by rfl) (by rfl))⟩,
  ⟨9659, .support (SupportBatch18.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok1 (by rfl) (by rfl))⟩,
  ⟨9661, .support (SupportBatch18.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok2 (by rfl) (by rfl))⟩,
  ⟨9662, .support (SupportBatch18.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok2 (by rfl) (by rfl))⟩,
  ⟨9664, .support (SupportBatch18.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok2 (by rfl) (by rfl))⟩,
  ⟨9671, .support (SupportBatch18.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok2 (by rfl) (by rfl))⟩,
  ⟨9672, .support (SupportBatch18.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok3 (by rfl) (by rfl))⟩,
  ⟨9673, .support (SupportBatch18.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok3 (by rfl) (by rfl))⟩,
  ⟨9674, .support (SupportBatch18.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok3 (by rfl) (by rfl))⟩,
  ⟨9675, .support (SupportBatch18.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok3 (by rfl) (by rfl))⟩,
  ⟨9676, .support (SupportBatch18.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok4 (by rfl) (by rfl))⟩,
  ⟨9677, .support (SupportBatch18.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok4 (by rfl) (by rfl))⟩,
  ⟨9678, .support (SupportBatch18.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok4 (by rfl) (by rfl))⟩,
  ⟨9679, .support (SupportBatch18.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok4 (by rfl) (by rfl))⟩,
  ⟨9680, .support (SupportBatch18.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok5 (by rfl) (by rfl))⟩,
  ⟨9681, .support (SupportBatch18.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok5 (by rfl) (by rfl))⟩,
  ⟨9682, .support (SupportBatch18.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok5 (by rfl) (by rfl))⟩,
  ⟨9689, .support (SupportBatch18.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok5 (by rfl) (by rfl))⟩,
  ⟨9691, .support (SupportBatch18.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok6 (by rfl) (by rfl))⟩,
  ⟨9692, .support (SupportBatch18.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok6 (by rfl) (by rfl))⟩,
  ⟨9702, .support (SupportBatch18.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok6 (by rfl) (by rfl))⟩,
  ⟨9703, .support (SupportBatch18.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok6 (by rfl) (by rfl))⟩,
  ⟨9704, .support (SupportBatch18.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok7 (by rfl) (by rfl))⟩,
  ⟨9705, .support (SupportBatch18.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok7 (by rfl) (by rfl))⟩,
  ⟨9706, .support (SupportBatch18.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok7 (by rfl) (by rfl))⟩,
  ⟨9707, .support (SupportBatch18.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok7 (by rfl) (by rfl))⟩,
  ⟨9709, .support (SupportBatch18.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok8 (by rfl) (by rfl))⟩,
  ⟨9710, .support (SupportBatch18.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok8 (by rfl) (by rfl))⟩,
  ⟨9711, .support (SupportBatch18.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok8 (by rfl) (by rfl))⟩,
  ⟨9712, .support (SupportBatch18.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok9 (by rfl) (by rfl))⟩,
  ⟨9713, .support (SupportBatch18.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok9 (by rfl) (by rfl))⟩,
  ⟨9714, .support (SupportBatch18.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok9 (by rfl) (by rfl))⟩,
  ⟨9715, .support (SupportBatch18.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok9 (by rfl) (by rfl))⟩,
  ⟨9723, .support (SupportBatch18.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok10 (by rfl) (by rfl))⟩,
  ⟨9724, .positive (stress1Chunk_sound StressBatch1.ok8 9724 (by decide))⟩,
  ⟨9725, .support (SupportBatch18.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok10 (by rfl) (by rfl))⟩,
  ⟨9726, .support (SupportBatch18.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok10 (by rfl) (by rfl))⟩,
  ⟨9727, .support (SupportBatch18.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok10 (by rfl) (by rfl))⟩,
  ⟨9728, .positive (stress1Chunk_sound StressBatch1.ok8 9728 (by decide))⟩,
  ⟨9729, .support (SupportBatch18.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok11 (by rfl) (by rfl))⟩,
  ⟨9730, .support (SupportBatch18.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok11 (by rfl) (by rfl))⟩,
  ⟨9731, .positive (stress1Chunk_sound StressBatch1.ok8 9731 (by decide))⟩,
  ⟨9732, .support (SupportBatch18.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok11 (by rfl) (by rfl))⟩,
  ⟨9733, .support (SupportBatch18.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok11 (by rfl) (by rfl))⟩,
  ⟨9735, .positive (stress1Chunk_sound StressBatch1.ok8 9735 (by decide))⟩,
  ⟨9736, .support (SupportBatch18.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok12 (by rfl) (by rfl))⟩,
  ⟨9737, .support (SupportBatch18.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok12 (by rfl) (by rfl))⟩,
  ⟨9738, .support (SupportBatch18.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok12 (by rfl) (by rfl))⟩,
  ⟨9739, .support (SupportBatch18.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok12 (by rfl) (by rfl))⟩,
  ⟨9740, .support (SupportBatch18.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok13 (by rfl) (by rfl))⟩,
  ⟨9741, .support (SupportBatch18.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok13 (by rfl) (by rfl))⟩,
  ⟨9742, .support (SupportBatch18.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok13 (by rfl) (by rfl))⟩,
  ⟨9743, .support (SupportBatch18.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch18.ok13 (by rfl) (by rfl))⟩,
  ⟨9744, .support (SupportBatch18.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch18.ok14 (by rfl) (by rfl))⟩,
  ⟨9745, .support (SupportBatch18.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch18.ok14 (by rfl) (by rfl))⟩,
  ⟨9746, .support (SupportBatch18.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch18.ok14 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block52.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block52.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes52
