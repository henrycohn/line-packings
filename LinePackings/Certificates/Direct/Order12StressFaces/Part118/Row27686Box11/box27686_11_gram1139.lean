module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1138_left.bind (run row27686Orientation.signs 16 0x71837083817387a173818173807387a1738187317183817387a18471718387a1))).map Grid.toRows)
private def box27686_11_gram1139_run0 : Option (Grid 12) := box27686_11_gram1139_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1139_run0_eq : (box27686_11_gram1138_left.bind (run row27686Orientation.signs 16 0x71837083817387a173818173807387a1738187317183817387a18471718387a1)) = box27686_11_gram1139_run0 := by decide +kernel

private theorem box27686_11_gram1139_run : box27686_11_gram1138_left.bind (run row27686Orientation.signs 16 0x71837083817387a173818173807387a1738187317183817387a18471718387a1) = box27686_11_gram1139_run0 :=
  box27686_11_gram1139_run0_eq

private def box27686_11_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1139_run0 0 0 1 10 (42833702452090) false).map Grid.toRows)
private def box27686_11_gram1139_left : Option (Grid 12) := box27686_11_gram1139_leftRows.map Grid.ofRows
private theorem box27686_11_gram1139_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1139_run0 0 0 1 10 (42833702452090) false = box27686_11_gram1139_left := by decide +kernel

private def box27686_11_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1139_run0 0 0 1 10 (42833702452090) true).map Grid.toRows)
private def box27686_11_gram1139_right : Option (Grid 12) := box27686_11_gram1139_rightRows.map Grid.ofRows
private theorem box27686_11_gram1139_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1139_run0 0 0 1 10 (42833702452090) true = box27686_11_gram1139_right := by decide +kernel

private def box27686_11_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1139_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640b098b197648791837183b083817321736072b06287a1b7817381708140817651983197318731903180318490978032709840864084a764a5b193b783b18391837183817380739143607287a175a17381708140819871a4717651645197318731803184909840b3a884a7a38771838173807387a175a154a17381a47143717031))).map Grid.toRows)
private def box27686_11_gram1140_run0 : Option (Grid 12) := box27686_11_gram1140_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1140_run0_eq : (box27686_11_gram1139_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640b098b197648791837183b083817321736072b06287a1b7817381708140817651983197318731903180318490978032709840864084a764a5b193b783b18391837183817380739143607287a175a17381708140819871a4717651645197318731803184909840b3a884a7a38771838173807387a175a154a17381a47143717031)) = box27686_11_gram1140_run0 := by decide +kernel

private def box27686_11_gram1140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1140_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640b098b197648791837183b083817321736072b06287a1b7817381708140817651983197318731903180318490978032709840864084a764a5b193b783b1839183))).map Grid.toRows)
private def box27686_11_gram1140_run32 : Option (Grid 12) := box27686_11_gram1140_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1140_run32_eq : (box27686_11_gram1140_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640b098b197648791837183b083817321736072b06287a1b7817381708140817651983197318731903180318490978032709840864084a764a5b193b783b1839183)) = box27686_11_gram1140_run32 := by decide +kernel

private def box27686_11_gram1140_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1140_run32.bind (run row27686Orientation.signs 15 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640))).map Grid.toRows)
private def box27686_11_gram1140_run64 : Option (Grid 12) := box27686_11_gram1140_run64Rows.map Grid.ofRows
private theorem box27686_11_gram1140_run64_eq : (box27686_11_gram1140_run32.bind (run row27686Orientation.signs 15 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640)) = box27686_11_gram1140_run64 := by decide +kernel

private theorem box27686_11_gram1140_run : box27686_11_gram1139_left.bind (run row27686Orientation.signs 79 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640b098b197648791837183b083817321736072b06287a1b7817381708140817651983197318731903180318490978032709840864084a764a5b193b783b18391837183817380739143607287a175a17381708140819871a4717651645197318731803184909840b3a884a7a38771838173807387a175a154a17381a47143717031) = box27686_11_gram1140_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640b098b197648791837183b083817321736072b06287a1b7817381708140817651983197318731903180318490978032709840864084a764a5b193b783b18391837183817380739143607287a175a17381708140819871a4717651645197318731803184909840b3a884a7a38771838173807387a175a154a17381a47143717031 box27686_11_gram1140_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640b098b197648791837183b083817321736072b06287a1b7817381708140817651983197318731903180318490978032709840864084a764a5b193b783b1839183 box27686_11_gram1140_run32_eq (box27686_11_gram1140_run64_eq))

def box27686_11_gram1140 : Tree 12 := .close 79 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640b098b197648791837183b083817321736072b06287a1b7817381708140817651983197318731903180318490978032709840864084a764a5b193b783b18391837183817380739143607287a175a17381708140819871a4717651645197318731803184909840b3a884a7a38771838173807387a175a154a17381a47143717031
private theorem box27686_11_gram1140_checked : box27686_11_gram1140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1139_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1140_run (by decide +kernel)

private def box27686_11_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1139_right.bind (run row27686Orientation.signs 3 0xa387718387a1))).map Grid.toRows)
private def box27686_11_gram1141_run0 : Option (Grid 12) := box27686_11_gram1141_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1141_run0_eq : (box27686_11_gram1139_right.bind (run row27686Orientation.signs 3 0xa387718387a1)) = box27686_11_gram1141_run0 := by decide +kernel

private theorem box27686_11_gram1141_run : box27686_11_gram1139_right.bind (run row27686Orientation.signs 3 0xa387718387a1) = box27686_11_gram1141_run0 :=
  box27686_11_gram1141_run0_eq

private def box27686_11_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1141_run0 0 0 3 7 (131531924717916) false).map Grid.toRows)
private def box27686_11_gram1141_left : Option (Grid 12) := box27686_11_gram1141_leftRows.map Grid.ofRows
private theorem box27686_11_gram1141_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1141_run0 0 0 3 7 (131531924717916) false = box27686_11_gram1141_left := by decide +kernel

private def box27686_11_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1141_run0 0 0 3 7 (131531924717916) true).map Grid.toRows)
private def box27686_11_gram1141_right : Option (Grid 12) := box27686_11_gram1141_rightRows.map Grid.ofRows
private theorem box27686_11_gram1141_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1141_run0 0 0 3 7 (131531924717916) true = box27686_11_gram1141_right := by decide +kernel

private def box27686_11_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1141_left.bind (run row27686Orientation.signs 20 0xb183847340818490b398983190318031918398309230b783b0838173a07380739143437170313270))).map Grid.toRows)
private def box27686_11_gram1142_run0 : Option (Grid 12) := box27686_11_gram1142_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1142_run0_eq : (box27686_11_gram1141_left.bind (run row27686Orientation.signs 20 0xb183847340818490b398983190318031918398309230b783b0838173a07380739143437170313270)) = box27686_11_gram1142_run0 := by decide +kernel

private theorem box27686_11_gram1142_run : box27686_11_gram1141_left.bind (run row27686Orientation.signs 20 0xb183847340818490b398983190318031918398309230b783b0838173a07380739143437170313270) = box27686_11_gram1142_run0 :=
  box27686_11_gram1142_run0_eq

private def box27686_11_gram1142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1142_run0 0 0 1 7 (-32418371590699) false).map Grid.toRows)
private def box27686_11_gram1142_left : Option (Grid 12) := box27686_11_gram1142_leftRows.map Grid.ofRows
private theorem box27686_11_gram1142_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1142_run0 0 0 1 7 (-32418371590699) false = box27686_11_gram1142_left := by decide +kernel

private def box27686_11_gram1142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1142_run0 0 0 1 7 (-32418371590699) true).map Grid.toRows)
private def box27686_11_gram1142_right : Option (Grid 12) := box27686_11_gram1142_rightRows.map Grid.ofRows
private theorem box27686_11_gram1142_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1142_run0 0 0 1 7 (-32418371590699) true = box27686_11_gram1142_right := by decide +kernel

private def box27686_11_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1142_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_11_gram1143_run0 : Option (Grid 12) := box27686_11_gram1143_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1143_run0_eq : (box27686_11_gram1142_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_11_gram1143_run0 := by decide +kernel

private theorem box27686_11_gram1143_run : box27686_11_gram1142_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_11_gram1143_run0 :=
  box27686_11_gram1143_run0_eq

def box27686_11_gram1143 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_11_gram1143_checked : box27686_11_gram1143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1142_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1143_run (by decide +kernel)

private def box27686_11_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1142_right.bind (run row27686Orientation.signs 25 0xb78140816472b0626320b1978473427321736072b78185717651849043909780327075a17081408163714371973187317031))).map Grid.toRows)
private def box27686_11_gram1144_run0 : Option (Grid 12) := box27686_11_gram1144_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1144_run0_eq : (box27686_11_gram1142_right.bind (run row27686Orientation.signs 25 0xb78140816472b0626320b1978473427321736072b78185717651849043909780327075a17081408163714371973187317031)) = box27686_11_gram1144_run0 := by decide +kernel

private theorem box27686_11_gram1144_run : box27686_11_gram1142_right.bind (run row27686Orientation.signs 25 0xb78140816472b0626320b1978473427321736072b78185717651849043909780327075a17081408163714371973187317031) = box27686_11_gram1144_run0 :=
  box27686_11_gram1144_run0_eq

private def box27686_11_gram1144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1144_run0 0 0 1 10 (54488759318377) false).map Grid.toRows)
private def box27686_11_gram1144_left : Option (Grid 12) := box27686_11_gram1144_leftRows.map Grid.ofRows
private theorem box27686_11_gram1144_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1144_run0 0 0 1 10 (54488759318377) false = box27686_11_gram1144_left := by decide +kernel

private def box27686_11_gram1144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1144_run0 0 0 1 10 (54488759318377) true).map Grid.toRows)
private def box27686_11_gram1144_right : Option (Grid 12) := box27686_11_gram1144_rightRows.map Grid.ofRows
private theorem box27686_11_gram1144_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1144_run0 0 0 1 10 (54488759318377) true = box27686_11_gram1144_right := by decide +kernel

private def box27686_11_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1144_left.bind (run row27686Orientation.signs 32 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a971983197319031803197808640b197a387a9839183817380737653645387a175a184a154a1a471a271))).map Grid.toRows)
private def box27686_11_gram1145_run0 : Option (Grid 12) := box27686_11_gram1145_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1145_run0_eq : (box27686_11_gram1144_left.bind (run row27686Orientation.signs 32 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a971983197319031803197808640b197a387a9839183817380737653645387a175a184a154a1a471a271)) = box27686_11_gram1145_run0 := by decide +kernel

private def box27686_11_gram1145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1145_run0.bind (run row27686Orientation.signs 15 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197))).map Grid.toRows)
private def box27686_11_gram1145_run32 : Option (Grid 12) := box27686_11_gram1145_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1145_run32_eq : (box27686_11_gram1145_run0.bind (run row27686Orientation.signs 15 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197)) = box27686_11_gram1145_run32 := by decide +kernel

private theorem box27686_11_gram1145_run : box27686_11_gram1144_left.bind (run row27686Orientation.signs 47 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a971983197319031803197808640b197a387a9839183817380737653645387a175a184a154a1a471a271) = box27686_11_gram1145_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a971983197319031803197808640b197a387a9839183817380737653645387a175a184a154a1a471a271 box27686_11_gram1145_run0_eq (box27686_11_gram1145_run32_eq)

def box27686_11_gram1145 : Tree 12 := .close 47 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a971983197319031803197808640b197a387a9839183817380737653645387a175a184a154a1a471a271
private theorem box27686_11_gram1145_checked : box27686_11_gram1145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1144_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1145_run (by decide +kernel)

private def box27686_11_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1144_right.bind (run row27686Orientation.signs 32 0xb78164a592a0a6908640632063b996b8b1974081a27164518490864061a5a685a9832173607287a185a184a1b781a08170814081a9717651645180313270b197a38761a5a685a9839183817387a185a184a170815471817387a175a1a471a371))).map Grid.toRows)
private def box27686_11_gram1146_run0 : Option (Grid 12) := box27686_11_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1146_run0_eq : (box27686_11_gram1144_right.bind (run row27686Orientation.signs 32 0xb78164a592a0a6908640632063b996b8b1974081a27164518490864061a5a685a9832173607287a185a184a1b781a08170814081a9717651645180313270b197a38761a5a685a9839183817387a185a184a170815471817387a175a1a471a371)) = box27686_11_gram1146_run0 := by decide +kernel

private def box27686_11_gram1146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1146_run0.bind (run row27686Orientation.signs 16 0xb78164a592a0a6908640632063b996b8b1974081a27164518490864061a5a685))).map Grid.toRows)
private def box27686_11_gram1146_run32 : Option (Grid 12) := box27686_11_gram1146_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1146_run32_eq : (box27686_11_gram1146_run0.bind (run row27686Orientation.signs 16 0xb78164a592a0a6908640632063b996b8b1974081a27164518490864061a5a685)) = box27686_11_gram1146_run32 := by decide +kernel

private theorem box27686_11_gram1146_run : box27686_11_gram1144_right.bind (run row27686Orientation.signs 48 0xb78164a592a0a6908640632063b996b8b1974081a27164518490864061a5a685a9832173607287a185a184a1b781a08170814081a9717651645180313270b197a38761a5a685a9839183817387a185a184a170815471817387a175a1a471a371) = box27686_11_gram1146_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb78164a592a0a6908640632063b996b8b1974081a27164518490864061a5a685a9832173607287a185a184a1b781a08170814081a9717651645180313270b197a38761a5a685a9839183817387a185a184a170815471817387a175a1a471a371 box27686_11_gram1146_run0_eq (box27686_11_gram1146_run32_eq)

private def box27686_11_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1146_run32 0 0 3 7 (120736981271120) false).map Grid.toRows)
private def box27686_11_gram1146_left : Option (Grid 12) := box27686_11_gram1146_leftRows.map Grid.ofRows
private theorem box27686_11_gram1146_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1146_run32 0 0 3 7 (120736981271120) false = box27686_11_gram1146_left := by decide +kernel

private def box27686_11_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1146_run32 0 0 3 7 (120736981271120) true).map Grid.toRows)
private def box27686_11_gram1146_right : Option (Grid 12) := box27686_11_gram1146_rightRows.map Grid.ofRows
private theorem box27686_11_gram1146_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1146_run32 0 0 3 7 (120736981271120) true = box27686_11_gram1146_right := by decide +kernel

private def box27686_11_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1146_left.bind (run row27686Orientation.signs 32 0x7680762086b996b860b8b0986084807364539672b06287a184a17081408198319731903192a0849063708640b29764a5a6856084a9839783918385738173a07380737653a37153717031))).map Grid.toRows)
private def box27686_11_gram1147_run0 : Option (Grid 12) := box27686_11_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1147_run0_eq : (box27686_11_gram1146_left.bind (run row27686Orientation.signs 32 0x7680762086b996b860b8b0986084807364539672b06287a184a17081408198319731903192a0849063708640b29764a5a6856084a9839783918385738173a07380737653a37153717031)) = box27686_11_gram1147_run0 := by decide +kernel

private def box27686_11_gram1147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1147_run0.bind (run row27686Orientation.signs 5 0x7680762086b996b860b8))).map Grid.toRows)
private def box27686_11_gram1147_run32 : Option (Grid 12) := box27686_11_gram1147_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1147_run32_eq : (box27686_11_gram1147_run0.bind (run row27686Orientation.signs 5 0x7680762086b996b860b8)) = box27686_11_gram1147_run32 := by decide +kernel

private theorem box27686_11_gram1147_run : box27686_11_gram1146_left.bind (run row27686Orientation.signs 37 0x7680762086b996b860b8b0986084807364539672b06287a184a17081408198319731903192a0849063708640b29764a5a6856084a9839783918385738173a07380737653a37153717031) = box27686_11_gram1147_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x7680762086b996b860b8b0986084807364539672b06287a184a17081408198319731903192a0849063708640b29764a5a6856084a9839783918385738173a07380737653a37153717031 box27686_11_gram1147_run0_eq (box27686_11_gram1147_run32_eq)

def box27686_11_gram1147 : Tree 12 := .close 37 0x7680762086b996b860b8b0986084807364539672b06287a184a17081408198319731903192a0849063708640b29764a5a6856084a9839783918385738173a07380737653a37153717031
private theorem box27686_11_gram1147_checked : box27686_11_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1146_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1147_run (by decide +kernel)

private def box27686_11_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1146_right.bind (run row27686Orientation.signs 25 0x76326371768063703270762086b960a996b8a08761a5a685a98371837083857380739672a9719871a3713271973187317031))).map Grid.toRows)
private def box27686_11_gram1148_run0 : Option (Grid 12) := box27686_11_gram1148_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1148_run0_eq : (box27686_11_gram1146_right.bind (run row27686Orientation.signs 25 0x76326371768063703270762086b960a996b8a08761a5a685a98371837083857380739672a9719871a3713271973187317031)) = box27686_11_gram1148_run0 := by decide +kernel

private theorem box27686_11_gram1148_run : box27686_11_gram1146_right.bind (run row27686Orientation.signs 25 0x76326371768063703270762086b960a996b8a08761a5a685a98371837083857380739672a9719871a3713271973187317031) = box27686_11_gram1148_run0 :=
  box27686_11_gram1148_run0_eq

def box27686_11_gram1148 : Tree 12 := .close 25 0x76326371768063703270762086b960a996b8a08761a5a685a98371837083857380739672a9719871a3713271973187317031
private theorem box27686_11_gram1148_checked : box27686_11_gram1148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1146_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1148_run (by decide +kernel)

def box27686_11_gram1146 : Tree 12 := .split 48 0xb78164a592a0a6908640632063b996b8b1974081a27164518490864061a5a685a9832173607287a185a184a1b781a08170814081a9717651645180313270b197a38761a5a685a9839183817387a185a184a170815471817387a175a1a471a371 3 7 (120736981271120) box27686_11_gram1147 box27686_11_gram1148
private theorem box27686_11_gram1146_checked : box27686_11_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1144_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1146_run box27686_11_gram1146_left_eq box27686_11_gram1146_right_eq box27686_11_gram1147_checked box27686_11_gram1148_checked

def box27686_11_gram1144 : Tree 12 := .split 25 0xb78140816472b0626320b1978473427321736072b78185717651849043909780327075a17081408163714371973187317031 1 10 (54488759318377) box27686_11_gram1145 box27686_11_gram1146
private theorem box27686_11_gram1144_checked : box27686_11_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1142_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1144_run box27686_11_gram1144_left_eq box27686_11_gram1144_right_eq box27686_11_gram1145_checked box27686_11_gram1146_checked

def box27686_11_gram1142 : Tree 12 := .split 20 0xb183847340818490b398983190318031918398309230b783b0838173a07380739143437170313270 1 7 (-32418371590699) box27686_11_gram1143 box27686_11_gram1144
private theorem box27686_11_gram1142_checked : box27686_11_gram1142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1141_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1142_run box27686_11_gram1142_left_eq box27686_11_gram1142_right_eq box27686_11_gram1143_checked box27686_11_gram1144_checked

private def box27686_11_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1141_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_11_gram1149_run0 : Option (Grid 12) := box27686_11_gram1149_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1149_run0_eq : (box27686_11_gram1141_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_11_gram1149_run0 := by decide +kernel

private theorem box27686_11_gram1149_run : box27686_11_gram1141_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_11_gram1149_run0 :=
  box27686_11_gram1149_run0_eq

def box27686_11_gram1149 : Tree 12 := .close 1 0x8731
private theorem box27686_11_gram1149_checked : box27686_11_gram1149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1141_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1149_run (by decide +kernel)

def box27686_11_gram1141 : Tree 12 := .split 3 0xa387718387a1 3 7 (131531924717916) box27686_11_gram1142 box27686_11_gram1149
private theorem box27686_11_gram1141_checked : box27686_11_gram1141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1139_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1141_run box27686_11_gram1141_left_eq box27686_11_gram1141_right_eq box27686_11_gram1142_checked box27686_11_gram1149_checked

def box27686_11_gram1139 : Tree 12 := .split 16 0x71837083817387a173818173807387a1738187317183817387a18471718387a1 1 10 (42833702452090) box27686_11_gram1140 box27686_11_gram1141
theorem box27686_11_gram1139_checked : box27686_11_gram1139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1138_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1139_run box27686_11_gram1139_left_eq box27686_11_gram1139_right_eq box27686_11_gram1140_checked box27686_11_gram1141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
