module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block6
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch0
public import LinePackings.Certificates.Cases.Order11.SupportBatch2

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes6
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨970, .support (SupportBatch2.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok15 (by rfl) (by rfl))⟩,
  ⟨971, .support (SupportBatch2.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok15 (by rfl) (by rfl))⟩,
  ⟨973, .support (SupportBatch2.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok15 (by rfl) (by rfl))⟩,
  ⟨974, .support (SupportBatch2.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok16 (by rfl) (by rfl))⟩,
  ⟨977, .support (SupportBatch2.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok16 (by rfl) (by rfl))⟩,
  ⟨978, .support (SupportBatch2.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok16 (by rfl) (by rfl))⟩,
  ⟨979, .support (SupportBatch2.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok16 (by rfl) (by rfl))⟩,
  ⟨980, .support (SupportBatch2.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok17 (by rfl) (by rfl))⟩,
  ⟨982, .positive (stress1Chunk_sound StressBatch0.ok6 982 (by decide))⟩,
  ⟨985, .support (SupportBatch2.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok17 (by rfl) (by rfl))⟩,
  ⟨987, .support (SupportBatch2.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok17 (by rfl) (by rfl))⟩,
  ⟨988, .positive (stress1Chunk_sound StressBatch0.ok6 988 (by decide))⟩,
  ⟨989, .support (SupportBatch2.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok17 (by rfl) (by rfl))⟩,
  ⟨990, .support (SupportBatch2.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok18 (by rfl) (by rfl))⟩,
  ⟨991, .support (SupportBatch2.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok18 (by rfl) (by rfl))⟩,
  ⟨993, .support (SupportBatch2.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok18 (by rfl) (by rfl))⟩,
  ⟨994, .positive (stress1Chunk_sound StressBatch0.ok6 994 (by decide))⟩,
  ⟨995, .support (SupportBatch2.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok18 (by rfl) (by rfl))⟩,
  ⟨996, .support (SupportBatch2.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok19 (by rfl) (by rfl))⟩,
  ⟨997, .support (SupportBatch2.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok19 (by rfl) (by rfl))⟩,
  ⟨998, .support (SupportBatch2.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok19 (by rfl) (by rfl))⟩,
  ⟨999, .support (SupportBatch2.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok19 (by rfl) (by rfl))⟩,
  ⟨1000, .positive (stress1Chunk_sound StressBatch0.ok6 1000 (by decide))⟩,
  ⟨1001, .support (SupportBatch2.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok20 (by rfl) (by rfl))⟩,
  ⟨1002, .support (SupportBatch2.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok20 (by rfl) (by rfl))⟩,
  ⟨1003, .positive (stress1Chunk_sound StressBatch0.ok6 1003 (by decide))⟩,
  ⟨1004, .support (SupportBatch2.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok20 (by rfl) (by rfl))⟩,
  ⟨1005, .support (SupportBatch2.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok20 (by rfl) (by rfl))⟩,
  ⟨1006, .support (SupportBatch2.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok21 (by rfl) (by rfl))⟩,
  ⟨1007, .support (SupportBatch2.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok21 (by rfl) (by rfl))⟩,
  ⟨1009, .support (SupportBatch2.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok21 (by rfl) (by rfl))⟩,
  ⟨1010, .positive (stress1Chunk_sound StressBatch0.ok6 1010 (by decide))⟩,
  ⟨1011, .support (SupportBatch2.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok21 (by rfl) (by rfl))⟩,
  ⟨1012, .support (SupportBatch2.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok22 (by rfl) (by rfl))⟩,
  ⟨1013, .support (SupportBatch2.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok22 (by rfl) (by rfl))⟩,
  ⟨1014, .support (SupportBatch2.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok22 (by rfl) (by rfl))⟩,
  ⟨1016, .support (SupportBatch2.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok22 (by rfl) (by rfl))⟩,
  ⟨1017, .support (SupportBatch2.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok23 (by rfl) (by rfl))⟩,
  ⟨1019, .support (SupportBatch2.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok23 (by rfl) (by rfl))⟩,
  ⟨1022, .positive (stress1Chunk_sound StressBatch0.ok6 1022 (by decide))⟩,
  ⟨1023, .positive (stress1Chunk_sound StressBatch0.ok6 1023 (by decide))⟩,
  ⟨1024, .support (SupportBatch2.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok23 (by rfl) (by rfl))⟩,
  ⟨1025, .support (SupportBatch2.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok23 (by rfl) (by rfl))⟩,
  ⟨1026, .positive (stress1Chunk_sound StressBatch0.ok6 1026 (by decide))⟩,
  ⟨1027, .support (SupportBatch2.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok24 (by rfl) (by rfl))⟩,
  ⟨1029, .support (SupportBatch2.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok24 (by rfl) (by rfl))⟩,
  ⟨1030, .support (SupportBatch2.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok24 (by rfl) (by rfl))⟩,
  ⟨1031, .support (SupportBatch2.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok24 (by rfl) (by rfl))⟩,
  ⟨1032, .positive (stress1Chunk_sound StressBatch0.ok6 1032 (by decide))⟩,
  ⟨1033, .support (SupportBatch2.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok25 (by rfl) (by rfl))⟩,
  ⟨1034, .support (SupportBatch2.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok25 (by rfl) (by rfl))⟩,
  ⟨1035, .support (SupportBatch2.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok25 (by rfl) (by rfl))⟩,
  ⟨1036, .positive (stress1Chunk_sound StressBatch0.ok6 1036 (by decide))⟩,
  ⟨1037, .support (SupportBatch2.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok25 (by rfl) (by rfl))⟩,
  ⟨1038, .positive (stress1Chunk_sound StressBatch0.ok6 1038 (by decide))⟩,
  ⟨1039, .support (SupportBatch2.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok26 (by rfl) (by rfl))⟩,
  ⟨1040, .support (SupportBatch2.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok26 (by rfl) (by rfl))⟩,
  ⟨1041, .support (SupportBatch2.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok26 (by rfl) (by rfl))⟩,
  ⟨1042, .positive (stress1Chunk_sound StressBatch0.ok6 1042 (by decide))⟩,
  ⟨1043, .support (SupportBatch2.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok26 (by rfl) (by rfl))⟩,
  ⟨1044, .support (SupportBatch2.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok27 (by rfl) (by rfl))⟩,
  ⟨1046, .support (SupportBatch2.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok27 (by rfl) (by rfl))⟩,
  ⟨1049, .support (SupportBatch2.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok27 (by rfl) (by rfl))⟩,
  ⟨1051, .positive (stress1Chunk_sound StressBatch0.ok6 1051 (by decide))⟩,
  ⟨1052, .support (SupportBatch2.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok27 (by rfl) (by rfl))⟩,
  ⟨1053, .support (SupportBatch2.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok28 (by rfl) (by rfl))⟩,
  ⟨1054, .positive (stress1Chunk_sound StressBatch0.ok6 1054 (by decide))⟩,
  ⟨1055, .support (SupportBatch2.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok28 (by rfl) (by rfl))⟩,
  ⟨1056, .support (SupportBatch2.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok28 (by rfl) (by rfl))⟩,
  ⟨1057, .support (SupportBatch2.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok28 (by rfl) (by rfl))⟩,
  ⟨1060, .support (SupportBatch2.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok29 (by rfl) (by rfl))⟩,
  ⟨1061, .support (SupportBatch2.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok29 (by rfl) (by rfl))⟩,
  ⟨1062, .support (SupportBatch2.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok29 (by rfl) (by rfl))⟩,
  ⟨1063, .support (SupportBatch2.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok29 (by rfl) (by rfl))⟩,
  ⟨1064, .support (SupportBatch2.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok30 (by rfl) (by rfl))⟩,
  ⟨1065, .support (SupportBatch2.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok30 (by rfl) (by rfl))⟩,
  ⟨1066, .support (SupportBatch2.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok30 (by rfl) (by rfl))⟩,
  ⟨1067, .support (SupportBatch2.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok30 (by rfl) (by rfl))⟩,
  ⟨1068, .support (SupportBatch2.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok31 (by rfl) (by rfl))⟩,
  ⟨1070, .support (SupportBatch2.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok31 (by rfl) (by rfl))⟩,
  ⟨1071, .support (SupportBatch2.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok31 (by rfl) (by rfl))⟩,
  ⟨1072, .positive (stress1Chunk_sound StressBatch0.ok6 1072 (by decide))⟩,
  ⟨1074, .support (SupportBatch2.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok32 (by rfl) (by rfl))⟩,
  ⟨1075, .positive (stress1Chunk_sound StressBatch0.ok6 1075 (by decide))⟩,
  ⟨1076, .support (SupportBatch2.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok32 (by rfl) (by rfl))⟩,
  ⟨1077, .positive (stress1Chunk_sound StressBatch0.ok6 1077 (by decide))⟩,
  ⟨1078, .support (SupportBatch2.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok32 (by rfl) (by rfl))⟩,
  ⟨1079, .positive (stress1Chunk_sound StressBatch0.ok6 1079 (by decide))⟩]

theorem accepted : ∀ r ∈ Block6.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block6.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes6
