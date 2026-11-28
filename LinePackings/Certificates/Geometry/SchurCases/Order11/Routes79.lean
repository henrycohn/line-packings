module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block79
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch1
public import LinePackings.Certificates.Cases.Order11.SupportBatch25
public import LinePackings.Certificates.Cases.Order11.SupportBatch26

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes79
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨12538, .support (SupportBatch25.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok44 (by rfl) (by rfl))⟩,
  ⟨12541, .support (SupportBatch25.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok45 (by rfl) (by rfl))⟩,
  ⟨12542, .support (SupportBatch25.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok45 (by rfl) (by rfl))⟩,
  ⟨12543, .support (SupportBatch25.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok45 (by rfl) (by rfl))⟩,
  ⟨12547, .support (SupportBatch25.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok46 (by rfl) (by rfl))⟩,
  ⟨12548, .support (SupportBatch25.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok46 (by rfl) (by rfl))⟩,
  ⟨12549, .support (SupportBatch25.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok46 (by rfl) (by rfl))⟩,
  ⟨12550, .support (SupportBatch25.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok46 (by rfl) (by rfl))⟩,
  ⟨12555, .support (SupportBatch25.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok47 (by rfl) (by rfl))⟩,
  ⟨12556, .positive (stress1Chunk_sound StressBatch1.ok13 12556 (by decide))⟩,
  ⟨12557, .support (SupportBatch25.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok47 (by rfl) (by rfl))⟩,
  ⟨12558, .support (SupportBatch25.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok48 (by rfl) (by rfl))⟩,
  ⟨12563, .support (SupportBatch25.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok48 (by rfl) (by rfl))⟩,
  ⟨12567, .support (SupportBatch25.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok48 (by rfl) (by rfl))⟩,
  ⟨12568, .positive (stress1Chunk_sound StressBatch1.ok13 12568 (by decide))⟩,
  ⟨12570, .support (SupportBatch25.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch25.ok49 (by rfl) (by rfl))⟩,
  ⟨12571, .support (SupportBatch25.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch25.ok49 (by rfl) (by rfl))⟩,
  ⟨12572, .positive (stress1Chunk_sound StressBatch1.ok13 12572 (by decide))⟩,
  ⟨12573, .support (SupportBatch25.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch25.ok49 (by rfl) (by rfl))⟩,
  ⟨12574, .support (SupportBatch25.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch25.ok49 (by rfl) (by rfl))⟩,
  ⟨12575, .support (SupportBatch26.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok0 (by rfl) (by rfl))⟩,
  ⟨12578, .support (SupportBatch26.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok0 (by rfl) (by rfl))⟩,
  ⟨12580, .support (SupportBatch26.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok1 (by rfl) (by rfl))⟩,
  ⟨12581, .support (SupportBatch26.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok1 (by rfl) (by rfl))⟩,
  ⟨12582, .support (SupportBatch26.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok1 (by rfl) (by rfl))⟩,
  ⟨12583, .positive (stress1Chunk_sound StressBatch1.ok13 12583 (by decide))⟩,
  ⟨12584, .support (SupportBatch26.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok1 (by rfl) (by rfl))⟩,
  ⟨12585, .support (SupportBatch26.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok2 (by rfl) (by rfl))⟩,
  ⟨12587, .support (SupportBatch26.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok2 (by rfl) (by rfl))⟩,
  ⟨12589, .support (SupportBatch26.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok2 (by rfl) (by rfl))⟩,
  ⟨12590, .support (SupportBatch26.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok2 (by rfl) (by rfl))⟩,
  ⟨12592, .support (SupportBatch26.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok3 (by rfl) (by rfl))⟩,
  ⟨12596, .support (SupportBatch26.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok3 (by rfl) (by rfl))⟩,
  ⟨12599, .support (SupportBatch26.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok3 (by rfl) (by rfl))⟩,
  ⟨12605, .support (SupportBatch26.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok3 (by rfl) (by rfl))⟩,
  ⟨12607, .support (SupportBatch26.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok4 (by rfl) (by rfl))⟩,
  ⟨12608, .support (SupportBatch26.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok4 (by rfl) (by rfl))⟩,
  ⟨12611, .support (SupportBatch26.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok4 (by rfl) (by rfl))⟩,
  ⟨12612, .support (SupportBatch26.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok4 (by rfl) (by rfl))⟩,
  ⟨12616, .support (SupportBatch26.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok5 (by rfl) (by rfl))⟩,
  ⟨12626, .support (SupportBatch26.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok5 (by rfl) (by rfl))⟩,
  ⟨12627, .support (SupportBatch26.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok5 (by rfl) (by rfl))⟩,
  ⟨12629, .support (SupportBatch26.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok5 (by rfl) (by rfl))⟩,
  ⟨12636, .support (SupportBatch26.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok6 (by rfl) (by rfl))⟩,
  ⟨12637, .support (SupportBatch26.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok6 (by rfl) (by rfl))⟩,
  ⟨12640, .support (SupportBatch26.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok6 (by rfl) (by rfl))⟩,
  ⟨12641, .support (SupportBatch26.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok6 (by rfl) (by rfl))⟩,
  ⟨12642, .support (SupportBatch26.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok7 (by rfl) (by rfl))⟩,
  ⟨12643, .support (SupportBatch26.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok7 (by rfl) (by rfl))⟩,
  ⟨12648, .support (SupportBatch26.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok7 (by rfl) (by rfl))⟩,
  ⟨12654, .support (SupportBatch26.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok7 (by rfl) (by rfl))⟩,
  ⟨12659, .support (SupportBatch26.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok8 (by rfl) (by rfl))⟩,
  ⟨12660, .support (SupportBatch26.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok8 (by rfl) (by rfl))⟩,
  ⟨12665, .support (SupportBatch26.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok8 (by rfl) (by rfl))⟩,
  ⟨12667, .support (SupportBatch26.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok8 (by rfl) (by rfl))⟩,
  ⟨12669, .support (SupportBatch26.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok9 (by rfl) (by rfl))⟩,
  ⟨12671, .support (SupportBatch26.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok9 (by rfl) (by rfl))⟩,
  ⟨12673, .positive (stress1Chunk_sound StressBatch1.ok14 12673 (by decide))⟩,
  ⟨12676, .support (SupportBatch26.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok10 (by rfl) (by rfl))⟩,
  ⟨12679, .support (SupportBatch26.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok10 (by rfl) (by rfl))⟩,
  ⟨12680, .support (SupportBatch26.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok10 (by rfl) (by rfl))⟩,
  ⟨12682, .support (SupportBatch26.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok11 (by rfl) (by rfl))⟩,
  ⟨12684, .support (SupportBatch26.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok11 (by rfl) (by rfl))⟩,
  ⟨12687, .support (SupportBatch26.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok11 (by rfl) (by rfl))⟩,
  ⟨12692, .support (SupportBatch26.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok11 (by rfl) (by rfl))⟩,
  ⟨12695, .support (SupportBatch26.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok12 (by rfl) (by rfl))⟩,
  ⟨12698, .support (SupportBatch26.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok12 (by rfl) (by rfl))⟩,
  ⟨12700, .support (SupportBatch26.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok12 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block79.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block79.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes79
