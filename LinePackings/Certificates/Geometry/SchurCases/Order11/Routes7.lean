module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block7
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.StressBatch0
public import LinePackings.Certificates.Cases.Order11.SupportBatch2
public import LinePackings.Certificates.Cases.Order11.SupportBatch3

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes7
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨1080, .support (SupportBatch2.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok32 (by rfl) (by rfl))⟩,
  ⟨1081, .support (SupportBatch2.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok33 (by rfl) (by rfl))⟩,
  ⟨1082, .support (SupportBatch2.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok33 (by rfl) (by rfl))⟩,
  ⟨1083, .support (SupportBatch2.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok33 (by rfl) (by rfl))⟩,
  ⟨1085, .positive (stress1Chunk_sound StressBatch0.ok7 1085 (by decide))⟩,
  ⟨1086, .support (SupportBatch2.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok33 (by rfl) (by rfl))⟩,
  ⟨1087, .support (SupportBatch2.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok34 (by rfl) (by rfl))⟩,
  ⟨1088, .support (SupportBatch2.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok34 (by rfl) (by rfl))⟩,
  ⟨1089, .support (SupportBatch2.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok34 (by rfl) (by rfl))⟩,
  ⟨1090, .support (SupportBatch2.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok34 (by rfl) (by rfl))⟩,
  ⟨1092, .support (SupportBatch2.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok35 (by rfl) (by rfl))⟩,
  ⟨1094, .support (SupportBatch2.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok35 (by rfl) (by rfl))⟩,
  ⟨1095, .support (SupportBatch2.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok35 (by rfl) (by rfl))⟩,
  ⟨1097, .positive (stress1Chunk_sound StressBatch0.ok7 1097 (by decide))⟩,
  ⟨1098, .support (SupportBatch2.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok35 (by rfl) (by rfl))⟩,
  ⟨1099, .support (SupportBatch2.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok36 (by rfl) (by rfl))⟩,
  ⟨1100, .support (SupportBatch2.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok36 (by rfl) (by rfl))⟩,
  ⟨1101, .support (SupportBatch2.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok36 (by rfl) (by rfl))⟩,
  ⟨1104, .support (SupportBatch2.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok37 (by rfl) (by rfl))⟩,
  ⟨1105, .support (SupportBatch2.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok37 (by rfl) (by rfl))⟩,
  ⟨1106, .support (SupportBatch2.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok37 (by rfl) (by rfl))⟩,
  ⟨1107, .support (SupportBatch2.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok37 (by rfl) (by rfl))⟩,
  ⟨1108, .support (SupportBatch2.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok38 (by rfl) (by rfl))⟩,
  ⟨1112, .support (SupportBatch2.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok38 (by rfl) (by rfl))⟩,
  ⟨1113, .support (SupportBatch2.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok38 (by rfl) (by rfl))⟩,
  ⟨1114, .support (SupportBatch2.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok38 (by rfl) (by rfl))⟩,
  ⟨1115, .support (SupportBatch2.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok39 (by rfl) (by rfl))⟩,
  ⟨1116, .support (SupportBatch2.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok39 (by rfl) (by rfl))⟩,
  ⟨1117, .support (SupportBatch2.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok39 (by rfl) (by rfl))⟩,
  ⟨1118, .support (SupportBatch2.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok39 (by rfl) (by rfl))⟩,
  ⟨1121, .support (SupportBatch2.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok40 (by rfl) (by rfl))⟩,
  ⟨1123, .support (SupportBatch2.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok40 (by rfl) (by rfl))⟩,
  ⟨1124, .support (SupportBatch2.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok40 (by rfl) (by rfl))⟩,
  ⟨1125, .support (SupportBatch2.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok41 (by rfl) (by rfl))⟩,
  ⟨1126, .positive (stress1Chunk_sound StressBatch0.ok7 1126 (by decide))⟩,
  ⟨1127, .support (SupportBatch2.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok41 (by rfl) (by rfl))⟩,
  ⟨1128, .support (SupportBatch2.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok41 (by rfl) (by rfl))⟩,
  ⟨1130, .support (SupportBatch2.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok41 (by rfl) (by rfl))⟩,
  ⟨1131, .support (SupportBatch2.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok42 (by rfl) (by rfl))⟩,
  ⟨1132, .support (SupportBatch2.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok42 (by rfl) (by rfl))⟩,
  ⟨1133, .support (SupportBatch2.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok42 (by rfl) (by rfl))⟩,
  ⟨1136, .support (SupportBatch2.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok42 (by rfl) (by rfl))⟩,
  ⟨1138, .support (SupportBatch2.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok43 (by rfl) (by rfl))⟩,
  ⟨1139, .support (SupportBatch2.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok43 (by rfl) (by rfl))⟩,
  ⟨1140, .support (SupportBatch2.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok43 (by rfl) (by rfl))⟩,
  ⟨1141, .support (SupportBatch2.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok43 (by rfl) (by rfl))⟩,
  ⟨1142, .support (SupportBatch2.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok44 (by rfl) (by rfl))⟩,
  ⟨1143, .positive (stress1Chunk_sound StressBatch0.ok7 1143 (by decide))⟩,
  ⟨1144, .support (SupportBatch2.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok44 (by rfl) (by rfl))⟩,
  ⟨1145, .positive (stress1Chunk_sound StressBatch0.ok7 1145 (by decide))⟩,
  ⟨1146, .support (SupportBatch2.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok44 (by rfl) (by rfl))⟩,
  ⟨1148, .support (SupportBatch2.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok44 (by rfl) (by rfl))⟩,
  ⟨1149, .support (SupportBatch2.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok45 (by rfl) (by rfl))⟩,
  ⟨1150, .support (SupportBatch2.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok45 (by rfl) (by rfl))⟩,
  ⟨1151, .support (SupportBatch2.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok45 (by rfl) (by rfl))⟩,
  ⟨1152, .positive (stress1Chunk_sound StressBatch0.ok7 1152 (by decide))⟩,
  ⟨1153, .positive (stress1Chunk_sound StressBatch0.ok7 1153 (by decide))⟩,
  ⟨1156, .support (SupportBatch2.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok46 (by rfl) (by rfl))⟩,
  ⟨1158, .support (SupportBatch2.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok46 (by rfl) (by rfl))⟩,
  ⟨1159, .support (SupportBatch2.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok46 (by rfl) (by rfl))⟩,
  ⟨1160, .support (SupportBatch2.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok46 (by rfl) (by rfl))⟩,
  ⟨1161, .support (SupportBatch2.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok47 (by rfl) (by rfl))⟩,
  ⟨1162, .support (SupportBatch2.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok47 (by rfl) (by rfl))⟩,
  ⟨1174, .support (SupportBatch2.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok47 (by rfl) (by rfl))⟩,
  ⟨1176, .support (SupportBatch2.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok47 (by rfl) (by rfl))⟩,
  ⟨1177, .support (SupportBatch2.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok48 (by rfl) (by rfl))⟩,
  ⟨1178, .support (SupportBatch2.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok48 (by rfl) (by rfl))⟩,
  ⟨1180, .support (SupportBatch2.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok48 (by rfl) (by rfl))⟩,
  ⟨1183, .support (SupportBatch2.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok48 (by rfl) (by rfl))⟩,
  ⟨1187, .support (SupportBatch2.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok49 (by rfl) (by rfl))⟩,
  ⟨1189, .support (SupportBatch2.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok49 (by rfl) (by rfl))⟩,
  ⟨1192, .support (SupportBatch2.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok49 (by rfl) (by rfl))⟩,
  ⟨1193, .support (SupportBatch2.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok49 (by rfl) (by rfl))⟩,
  ⟨1196, .support (SupportBatch3.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok0 (by rfl) (by rfl))⟩,
  ⟨1198, .support (SupportBatch3.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok0 (by rfl) (by rfl))⟩,
  ⟨1202, .support (SupportBatch3.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok0 (by rfl) (by rfl))⟩,
  ⟨1208, .support (SupportBatch3.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok0 (by rfl) (by rfl))⟩,
  ⟨1210, .support (SupportBatch3.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok1 (by rfl) (by rfl))⟩,
  ⟨1212, .support (SupportBatch3.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok1 (by rfl) (by rfl))⟩,
  ⟨1213, .support (SupportBatch3.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok1 (by rfl) (by rfl))⟩,
  ⟨1214, .support (SupportBatch3.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok1 (by rfl) (by rfl))⟩,
  ⟨1220, .support (SupportBatch3.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok2 (by rfl) (by rfl))⟩,
  ⟨1222, .support (SupportBatch3.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok2 (by rfl) (by rfl))⟩,
  ⟨1228, .support (SupportBatch3.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok2 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block7.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block7.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes7
