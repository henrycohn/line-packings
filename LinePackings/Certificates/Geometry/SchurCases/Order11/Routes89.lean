module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block89
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch28
public import LinePackings.Certificates.Cases.Order11.SupportBatch29

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes89
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨13919, .support (SupportBatch28.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok48 (by rfl) (by rfl))⟩,
  ⟨13923, .support (SupportBatch28.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch28.ok48 (by rfl) (by rfl))⟩,
  ⟨13948, .support (SupportBatch28.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok48 (by rfl) (by rfl))⟩,
  ⟨13949, .support (SupportBatch28.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok48 (by rfl) (by rfl))⟩,
  ⟨13953, .support (SupportBatch28.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch28.ok49 (by rfl) (by rfl))⟩,
  ⟨13992, .support (SupportBatch28.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch28.ok49 (by rfl) (by rfl))⟩,
  ⟨13993, .support (SupportBatch28.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch28.ok49 (by rfl) (by rfl))⟩,
  ⟨13994, .support (SupportBatch29.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok0 (by rfl) (by rfl))⟩,
  ⟨13995, .support (SupportBatch29.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok0 (by rfl) (by rfl))⟩,
  ⟨13996, .support (SupportBatch29.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok0 (by rfl) (by rfl))⟩,
  ⟨13998, .support (SupportBatch29.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok0 (by rfl) (by rfl))⟩,
  ⟨13999, .support (SupportBatch29.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok1 (by rfl) (by rfl))⟩,
  ⟨14000, .support (SupportBatch29.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok1 (by rfl) (by rfl))⟩,
  ⟨14001, .support (SupportBatch29.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok1 (by rfl) (by rfl))⟩,
  ⟨14003, .support (SupportBatch29.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok1 (by rfl) (by rfl))⟩,
  ⟨14011, .support (SupportBatch29.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok2 (by rfl) (by rfl))⟩,
  ⟨14013, .support (SupportBatch29.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok2 (by rfl) (by rfl))⟩,
  ⟨14014, .support (SupportBatch29.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok2 (by rfl) (by rfl))⟩,
  ⟨14015, .support (SupportBatch29.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok2 (by rfl) (by rfl))⟩,
  ⟨14017, .support (SupportBatch29.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok3 (by rfl) (by rfl))⟩,
  ⟨14018, .support (SupportBatch29.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok3 (by rfl) (by rfl))⟩,
  ⟨14019, .support (SupportBatch29.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok3 (by rfl) (by rfl))⟩,
  ⟨14026, .positive (stress1Chunk_sound StressBatch2.ok1 14026 (by decide))⟩,
  ⟨14027, .positive (stress1Chunk_sound StressBatch2.ok1 14027 (by decide))⟩,
  ⟨14028, .support (SupportBatch29.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok4 (by rfl) (by rfl))⟩,
  ⟨14029, .support (SupportBatch29.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok4 (by rfl) (by rfl))⟩,
  ⟨14030, .support (SupportBatch29.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok4 (by rfl) (by rfl))⟩,
  ⟨14031, .support (SupportBatch29.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok4 (by rfl) (by rfl))⟩,
  ⟨14032, .support (SupportBatch29.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok5 (by rfl) (by rfl))⟩,
  ⟨14033, .support (SupportBatch29.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok5 (by rfl) (by rfl))⟩,
  ⟨14034, .support (SupportBatch29.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok5 (by rfl) (by rfl))⟩,
  ⟨14035, .support (SupportBatch29.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok5 (by rfl) (by rfl))⟩,
  ⟨14036, .support (SupportBatch29.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok6 (by rfl) (by rfl))⟩,
  ⟨14046, .support (SupportBatch29.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok6 (by rfl) (by rfl))⟩,
  ⟨14047, .support (SupportBatch29.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok6 (by rfl) (by rfl))⟩,
  ⟨14048, .support (SupportBatch29.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok6 (by rfl) (by rfl))⟩,
  ⟨14050, .support (SupportBatch29.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok7 (by rfl) (by rfl))⟩,
  ⟨14052, .support (SupportBatch29.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok7 (by rfl) (by rfl))⟩,
  ⟨14053, .support (SupportBatch29.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok7 (by rfl) (by rfl))⟩,
  ⟨14056, .support (SupportBatch29.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok7 (by rfl) (by rfl))⟩,
  ⟨14059, .support (SupportBatch29.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok8 (by rfl) (by rfl))⟩,
  ⟨14060, .support (SupportBatch29.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok8 (by rfl) (by rfl))⟩,
  ⟨14062, .support (SupportBatch29.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok8 (by rfl) (by rfl))⟩,
  ⟨14064, .support (SupportBatch29.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok9 (by rfl) (by rfl))⟩,
  ⟨14067, .support (SupportBatch29.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok9 (by rfl) (by rfl))⟩,
  ⟨14068, .support (SupportBatch29.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok9 (by rfl) (by rfl))⟩,
  ⟨14069, .support (SupportBatch29.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok9 (by rfl) (by rfl))⟩,
  ⟨14079, .positive (stress1Chunk_sound StressBatch2.ok2 14079 (by decide))⟩,
  ⟨14080, .support (SupportBatch29.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok10 (by rfl) (by rfl))⟩,
  ⟨14082, .support (SupportBatch29.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok10 (by rfl) (by rfl))⟩,
  ⟨14083, .support (SupportBatch29.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok10 (by rfl) (by rfl))⟩,
  ⟨14084, .support (SupportBatch29.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok10 (by rfl) (by rfl))⟩,
  ⟨14085, .support (SupportBatch29.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok11 (by rfl) (by rfl))⟩,
  ⟨14086, .support (SupportBatch29.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok11 (by rfl) (by rfl))⟩,
  ⟨14088, .support (SupportBatch29.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok11 (by rfl) (by rfl))⟩,
  ⟨14089, .support (SupportBatch29.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok11 (by rfl) (by rfl))⟩,
  ⟨14090, .support (SupportBatch29.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok12 (by rfl) (by rfl))⟩,
  ⟨14091, .support (SupportBatch29.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok12 (by rfl) (by rfl))⟩,
  ⟨14093, .support (SupportBatch29.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok12 (by rfl) (by rfl))⟩,
  ⟨14094, .support (SupportBatch29.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok12 (by rfl) (by rfl))⟩,
  ⟨14095, .support (SupportBatch29.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok13 (by rfl) (by rfl))⟩,
  ⟨14103, .support (SupportBatch29.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok13 (by rfl) (by rfl))⟩,
  ⟨14105, .positive (stress1Chunk_sound StressBatch2.ok2 14105 (by decide))⟩,
  ⟨14106, .support (SupportBatch29.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok13 (by rfl) (by rfl))⟩,
  ⟨14108, .positive (stress1Chunk_sound StressBatch2.ok2 14108 (by decide))⟩,
  ⟨14109, .support (SupportBatch29.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok13 (by rfl) (by rfl))⟩,
  ⟨14110, .positive (stress1Chunk_sound StressBatch2.ok2 14110 (by decide))⟩,
  ⟨14111, .support (SupportBatch29.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok14 (by rfl) (by rfl))⟩,
  ⟨14112, .support (SupportBatch29.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok14 (by rfl) (by rfl))⟩,
  ⟨14113, .support (SupportBatch29.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok14 (by rfl) (by rfl))⟩,
  ⟨14115, .support (SupportBatch29.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok14 (by rfl) (by rfl))⟩,
  ⟨14116, .support (SupportBatch29.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok15 (by rfl) (by rfl))⟩,
  ⟨14118, .support (SupportBatch29.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch29.ok15 (by rfl) (by rfl))⟩,
  ⟨14121, .support (SupportBatch29.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok15 (by rfl) (by rfl))⟩,
  ⟨14125, .support (SupportBatch29.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok16 (by rfl) (by rfl))⟩,
  ⟨14130, .support (SupportBatch29.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch29.ok17 (by rfl) (by rfl))⟩,
  ⟨14132, .support (SupportBatch29.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch29.ok17 (by rfl) (by rfl))⟩,
  ⟨14134, .support (SupportBatch29.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch29.ok18 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block89.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block89.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes89
