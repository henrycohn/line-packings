module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block82
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch26
public import LinePackings.Certificates.Cases.Order11.SupportBatch27

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes82
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨13142, .support (SupportBatch26.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok48 (by rfl) (by rfl))⟩,
  ⟨13143, .support (SupportBatch26.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok48 (by rfl) (by rfl))⟩,
  ⟨13144, .support (SupportBatch26.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok48 (by rfl) (by rfl))⟩,
  ⟨13145, .support (SupportBatch26.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok48 (by rfl) (by rfl))⟩,
  ⟨13146, .support (SupportBatch26.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch26.ok49 (by rfl) (by rfl))⟩,
  ⟨13148, .support (SupportBatch26.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch26.ok49 (by rfl) (by rfl))⟩,
  ⟨13151, .support (SupportBatch26.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch26.ok49 (by rfl) (by rfl))⟩,
  ⟨13153, .support (SupportBatch26.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch26.ok49 (by rfl) (by rfl))⟩,
  ⟨13155, .support (SupportBatch27.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok0 (by rfl) (by rfl))⟩,
  ⟨13156, .support (SupportBatch27.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok0 (by rfl) (by rfl))⟩,
  ⟨13157, .support (SupportBatch27.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok0 (by rfl) (by rfl))⟩,
  ⟨13160, .support (SupportBatch27.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok0 (by rfl) (by rfl))⟩,
  ⟨13162, .support (SupportBatch27.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok1 (by rfl) (by rfl))⟩,
  ⟨13163, .support (SupportBatch27.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok1 (by rfl) (by rfl))⟩,
  ⟨13164, .support (SupportBatch27.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok1 (by rfl) (by rfl))⟩,
  ⟨13165, .support (SupportBatch27.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok1 (by rfl) (by rfl))⟩,
  ⟨13166, .support (SupportBatch27.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok2 (by rfl) (by rfl))⟩,
  ⟨13168, .positive (stress1Chunk_sound StressBatch2.ok0 13168 (by decide))⟩,
  ⟨13169, .support (SupportBatch27.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok2 (by rfl) (by rfl))⟩,
  ⟨13170, .support (SupportBatch27.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok2 (by rfl) (by rfl))⟩,
  ⟨13171, .positive (stress1Chunk_sound StressBatch2.ok0 13171 (by decide))⟩,
  ⟨13173, .positive (stress1Chunk_sound StressBatch2.ok0 13173 (by decide))⟩,
  ⟨13174, .support (SupportBatch27.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok2 (by rfl) (by rfl))⟩,
  ⟨13175, .support (SupportBatch27.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok3 (by rfl) (by rfl))⟩,
  ⟨13176, .support (SupportBatch27.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok3 (by rfl) (by rfl))⟩,
  ⟨13179, .support (SupportBatch27.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok3 (by rfl) (by rfl))⟩,
  ⟨13180, .support (SupportBatch27.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok4 (by rfl) (by rfl))⟩,
  ⟨13184, .support (SupportBatch27.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok4 (by rfl) (by rfl))⟩,
  ⟨13185, .support (SupportBatch27.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok4 (by rfl) (by rfl))⟩,
  ⟨13189, .support (SupportBatch27.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok4 (by rfl) (by rfl))⟩,
  ⟨13191, .positive (stress1Chunk_sound StressBatch2.ok0 13191 (by decide))⟩,
  ⟨13192, .support (SupportBatch27.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok5 (by rfl) (by rfl))⟩,
  ⟨13193, .support (SupportBatch27.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok5 (by rfl) (by rfl))⟩,
  ⟨13194, .support (SupportBatch27.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok5 (by rfl) (by rfl))⟩,
  ⟨13195, .positive (stress1Chunk_sound StressBatch2.ok0 13195 (by decide))⟩,
  ⟨13196, .support (SupportBatch27.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok5 (by rfl) (by rfl))⟩,
  ⟨13197, .support (SupportBatch27.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok6 (by rfl) (by rfl))⟩,
  ⟨13198, .support (SupportBatch27.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok6 (by rfl) (by rfl))⟩,
  ⟨13199, .support (SupportBatch27.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok6 (by rfl) (by rfl))⟩,
  ⟨13202, .support (SupportBatch27.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok6 (by rfl) (by rfl))⟩,
  ⟨13203, .support (SupportBatch27.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok7 (by rfl) (by rfl))⟩,
  ⟨13207, .support (SupportBatch27.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok8 (by rfl) (by rfl))⟩,
  ⟨13208, .positive (stress1Chunk_sound StressBatch2.ok0 13208 (by decide))⟩,
  ⟨13209, .support (SupportBatch27.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok8 (by rfl) (by rfl))⟩,
  ⟨13210, .support (SupportBatch27.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok8 (by rfl) (by rfl))⟩,
  ⟨13211, .support (SupportBatch27.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok8 (by rfl) (by rfl))⟩,
  ⟨13212, .support (SupportBatch27.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok9 (by rfl) (by rfl))⟩,
  ⟨13215, .support (SupportBatch27.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok9 (by rfl) (by rfl))⟩,
  ⟨13216, .support (SupportBatch27.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok9 (by rfl) (by rfl))⟩,
  ⟨13218, .support (SupportBatch27.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok10 (by rfl) (by rfl))⟩,
  ⟨13219, .support (SupportBatch27.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok10 (by rfl) (by rfl))⟩,
  ⟨13223, .support (SupportBatch27.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok10 (by rfl) (by rfl))⟩,
  ⟨13224, .support (SupportBatch27.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok10 (by rfl) (by rfl))⟩,
  ⟨13225, .support (SupportBatch27.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok11 (by rfl) (by rfl))⟩,
  ⟨13228, .support (SupportBatch27.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok11 (by rfl) (by rfl))⟩,
  ⟨13229, .support (SupportBatch27.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok11 (by rfl) (by rfl))⟩,
  ⟨13237, .support (SupportBatch27.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok11 (by rfl) (by rfl))⟩,
  ⟨13239, .support (SupportBatch27.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok12 (by rfl) (by rfl))⟩,
  ⟨13240, .positive (stress1Chunk_sound StressBatch2.ok0 13240 (by decide))⟩,
  ⟨13241, .positive (stress1Chunk_sound StressBatch2.ok0 13241 (by decide))⟩,
  ⟨13242, .support (SupportBatch27.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok12 (by rfl) (by rfl))⟩,
  ⟨13243, .positive (stress1Chunk_sound StressBatch2.ok0 13243 (by decide))⟩,
  ⟨13244, .support (SupportBatch27.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok12 (by rfl) (by rfl))⟩,
  ⟨13245, .support (SupportBatch27.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok12 (by rfl) (by rfl))⟩,
  ⟨13246, .support (SupportBatch27.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok13 (by rfl) (by rfl))⟩,
  ⟨13247, .support (SupportBatch27.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch27.ok13 (by rfl) (by rfl))⟩,
  ⟨13248, .support (SupportBatch27.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch27.ok13 (by rfl) (by rfl))⟩,
  ⟨13250, .support (SupportBatch27.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch27.ok13 (by rfl) (by rfl))⟩,
  ⟨13251, .support (SupportBatch27.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch27.ok14 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block82.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block82.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes82
