module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1078_left.bind (run row27686Orientation.signs 9 0x817387a171837083817387a18471718387a1))).map Grid.toRows)
private def box27686_10_gram1079_run0 : Option (Grid 12) := box27686_10_gram1079_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1079_run0_eq : (box27686_10_gram1078_left.bind (run row27686Orientation.signs 9 0x817387a171837083817387a18471718387a1)) = box27686_10_gram1079_run0 := by decide +kernel

private theorem box27686_10_gram1079_run : box27686_10_gram1078_left.bind (run row27686Orientation.signs 9 0x817387a171837083817387a18471718387a1) = box27686_10_gram1079_run0 :=
  box27686_10_gram1079_run0_eq

private def box27686_10_gram1079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1079_run0 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram1079_left : Option (Grid 12) := box27686_10_gram1079_leftRows.map Grid.ofRows
private theorem box27686_10_gram1079_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1079_run0 0 0 1 10 (42338082536305) false = box27686_10_gram1079_left := by decide +kernel

private def box27686_10_gram1079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1079_run0 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram1079_right : Option (Grid 12) := box27686_10_gram1079_rightRows.map Grid.ofRows
private theorem box27686_10_gram1079_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1079_run0 0 0 1 10 (42338082536305) true = box27686_10_gram1079_right := by decide +kernel

private def box27686_10_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1079_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a1b7817381708140815471765198319731873190318031849097803270984084a7b193b783b18391837183817380739143607287a175a17381708140819871a471437197318731803184909840b3a8a387718384738173807387a1738187317031))).map Grid.toRows)
private def box27686_10_gram1080_run0 : Option (Grid 12) := box27686_10_gram1080_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1080_run0_eq : (box27686_10_gram1079_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a1b7817381708140815471765198319731873190318031849097803270984084a7b193b783b18391837183817380739143607287a175a17381708140819871a471437197318731803184909840b3a8a387718384738173807387a1738187317031)) = box27686_10_gram1080_run0 := by decide +kernel

private def box27686_10_gram1080_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1080_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a1b7817381708140815471765198319731873190318031849097803270984084a7))).map Grid.toRows)
private def box27686_10_gram1080_run32 : Option (Grid 12) := box27686_10_gram1080_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1080_run32_eq : (box27686_10_gram1080_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a1b7817381708140815471765198319731873190318031849097803270984084a7)) = box27686_10_gram1080_run32 := by decide +kernel

private def box27686_10_gram1080_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1080_run32.bind (run row27686Orientation.signs 11 0x32103287218782b67183217387a1b2a1ba817381ba71))).map Grid.toRows)
private def box27686_10_gram1080_run64 : Option (Grid 12) := box27686_10_gram1080_run64Rows.map Grid.ofRows
private theorem box27686_10_gram1080_run64_eq : (box27686_10_gram1080_run32.bind (run row27686Orientation.signs 11 0x32103287218782b67183217387a1b2a1ba817381ba71)) = box27686_10_gram1080_run64 := by decide +kernel

private theorem box27686_10_gram1080_run : box27686_10_gram1079_left.bind (run row27686Orientation.signs 75 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a1b7817381708140815471765198319731873190318031849097803270984084a7b193b783b18391837183817380739143607287a175a17381708140819871a471437197318731803184909840b3a8a387718384738173807387a1738187317031) = box27686_10_gram1080_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a1b7817381708140815471765198319731873190318031849097803270984084a7b193b783b18391837183817380739143607287a175a17381708140819871a471437197318731803184909840b3a8a387718384738173807387a1738187317031 box27686_10_gram1080_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a1b7817381708140815471765198319731873190318031849097803270984084a7 box27686_10_gram1080_run32_eq (box27686_10_gram1080_run64_eq))

def box27686_10_gram1080 : Tree 12 := .close 75 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a1b7817381708140815471765198319731873190318031849097803270984084a7b193b783b18391837183817380739143607287a175a17381708140819871a471437197318731803184909840b3a8a387718384738173807387a1738187317031
private theorem box27686_10_gram1080_checked : box27686_10_gram1080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1079_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1080_run (by decide +kernel)

private def box27686_10_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1079_right.bind (run row27686Orientation.signs 2 0xa38787a1))).map Grid.toRows)
private def box27686_10_gram1081_run0 : Option (Grid 12) := box27686_10_gram1081_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1081_run0_eq : (box27686_10_gram1079_right.bind (run row27686Orientation.signs 2 0xa38787a1)) = box27686_10_gram1081_run0 := by decide +kernel

private theorem box27686_10_gram1081_run : box27686_10_gram1079_right.bind (run row27686Orientation.signs 2 0xa38787a1) = box27686_10_gram1081_run0 :=
  box27686_10_gram1081_run0_eq

private def box27686_10_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1081_run0 0 0 3 7 (131204584691475) false).map Grid.toRows)
private def box27686_10_gram1081_left : Option (Grid 12) := box27686_10_gram1081_leftRows.map Grid.ofRows
private theorem box27686_10_gram1081_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1081_run0 0 0 3 7 (131204584691475) false = box27686_10_gram1081_left := by decide +kernel

private def box27686_10_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1081_run0 0 0 3 7 (131204584691475) true).map Grid.toRows)
private def box27686_10_gram1081_right : Option (Grid 12) := box27686_10_gram1081_rightRows.map Grid.ofRows
private theorem box27686_10_gram1081_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1081_run0 0 0 3 7 (131204584691475) true = box27686_10_gram1081_right := by decide +kernel

private def box27686_10_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1081_left.bind (run row27686Orientation.signs 19 0xb180b09898319031b0a8b783918384739273a081987180319780918097838173a07380737031))).map Grid.toRows)
private def box27686_10_gram1082_run0 : Option (Grid 12) := box27686_10_gram1082_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1082_run0_eq : (box27686_10_gram1081_left.bind (run row27686Orientation.signs 19 0xb180b09898319031b0a8b783918384739273a081987180319780918097838173a07380737031)) = box27686_10_gram1082_run0 := by decide +kernel

private theorem box27686_10_gram1082_run : box27686_10_gram1081_left.bind (run row27686Orientation.signs 19 0xb180b09898319031b0a8b783918384739273a081987180319780918097838173a07380737031) = box27686_10_gram1082_run0 :=
  box27686_10_gram1082_run0_eq

private def box27686_10_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1082_run0 0 0 1 7 (-32063017905278) false).map Grid.toRows)
private def box27686_10_gram1082_left : Option (Grid 12) := box27686_10_gram1082_leftRows.map Grid.ofRows
private theorem box27686_10_gram1082_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1082_run0 0 0 1 7 (-32063017905278) false = box27686_10_gram1082_left := by decide +kernel

private def box27686_10_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1082_run0 0 0 1 7 (-32063017905278) true).map Grid.toRows)
private def box27686_10_gram1082_right : Option (Grid 12) := box27686_10_gram1082_rightRows.map Grid.ofRows
private theorem box27686_10_gram1082_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1082_run0 0 0 1 7 (-32063017905278) true = box27686_10_gram1082_right := by decide +kernel

private def box27686_10_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1082_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_10_gram1083_run0 : Option (Grid 12) := box27686_10_gram1083_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1083_run0_eq : (box27686_10_gram1082_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_10_gram1083_run0 := by decide +kernel

private theorem box27686_10_gram1083_run : box27686_10_gram1082_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_10_gram1083_run0 :=
  box27686_10_gram1083_run0_eq

def box27686_10_gram1083 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_10_gram1083_checked : box27686_10_gram1083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1082_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1083_run (by decide +kernel)

private def box27686_10_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1082_right.bind (run row27686Orientation.signs 21 0x6472607242732173b78140818571765184909780327075a184a170814081a47163714371973187317031))).map Grid.toRows)
private def box27686_10_gram1084_run0 : Option (Grid 12) := box27686_10_gram1084_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1084_run0_eq : (box27686_10_gram1082_right.bind (run row27686Orientation.signs 21 0x6472607242732173b78140818571765184909780327075a184a170814081a47163714371973187317031)) = box27686_10_gram1084_run0 := by decide +kernel

private theorem box27686_10_gram1084_run : box27686_10_gram1082_right.bind (run row27686Orientation.signs 21 0x6472607242732173b78140818571765184909780327075a184a170814081a47163714371973187317031) = box27686_10_gram1084_run0 :=
  box27686_10_gram1084_run0_eq

private def box27686_10_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1084_run0 0 0 1 10 (54015346685615) false).map Grid.toRows)
private def box27686_10_gram1084_left : Option (Grid 12) := box27686_10_gram1084_leftRows.map Grid.ofRows
private theorem box27686_10_gram1084_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1084_run0 0 0 1 10 (54015346685615) false = box27686_10_gram1084_left := by decide +kernel

private def box27686_10_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1084_run0 0 0 1 10 (54015346685615) true).map Grid.toRows)
private def box27686_10_gram1084_right : Option (Grid 12) := box27686_10_gram1084_rightRows.map Grid.ofRows
private theorem box27686_10_gram1084_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1084_run0 0 0 1 10 (54015346685615) true = box27686_10_gram1084_right := by decide +kernel

private def box27686_10_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1084_left.bind (run row27686Orientation.signs 32 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a971983197319031803197808640b197a387a98391838173807376536453b06287a175a184a154a1a471a2716320))).map Grid.toRows)
private def box27686_10_gram1085_run0 : Option (Grid 12) := box27686_10_gram1085_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1085_run0_eq : (box27686_10_gram1084_left.bind (run row27686Orientation.signs 32 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a971983197319031803197808640b197a387a98391838173807376536453b06287a175a184a154a1a471a2716320)) = box27686_10_gram1085_run0 := by decide +kernel

private def box27686_10_gram1085_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1085_run0.bind (run row27686Orientation.signs 17 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685a983))).map Grid.toRows)
private def box27686_10_gram1085_run32 : Option (Grid 12) := box27686_10_gram1085_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1085_run32_eq : (box27686_10_gram1085_run0.bind (run row27686Orientation.signs 17 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685a983)) = box27686_10_gram1085_run32 := by decide +kernel

private theorem box27686_10_gram1085_run : box27686_10_gram1084_left.bind (run row27686Orientation.signs 49 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a971983197319031803197808640b197a387a98391838173807376536453b06287a175a184a154a1a471a2716320) = box27686_10_gram1085_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a971983197319031803197808640b197a387a98391838173807376536453b06287a175a184a154a1a471a2716320 box27686_10_gram1085_run0_eq (box27686_10_gram1085_run32_eq)

def box27686_10_gram1085 : Tree 12 := .close 49 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a0817081a971983197319031803197808640b197a387a98391838173807376536453b06287a175a184a154a1a471a2716320
private theorem box27686_10_gram1085_checked : box27686_10_gram1085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1084_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1085_run (by decide +kernel)

private def box27686_10_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1084_right.bind (run row27686Orientation.signs 32 0x8640632063b996b864a5b7814081645192a0a690864096b8b398849043903270864061a5a685a98391838173b197a387607287a185a184a1b781a08170814081a9715471645198319731903180319780b19761a5a685a98391838173765387a185a175a184a154a1a471a371a2716320))).map Grid.toRows)
private def box27686_10_gram1086_run0 : Option (Grid 12) := box27686_10_gram1086_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1086_run0_eq : (box27686_10_gram1084_right.bind (run row27686Orientation.signs 32 0x8640632063b996b864a5b7814081645192a0a690864096b8b398849043903270864061a5a685a98391838173b197a387607287a185a184a1b781a08170814081a9715471645198319731903180319780b19761a5a685a98391838173765387a185a175a184a154a1a471a371a2716320)) = box27686_10_gram1086_run0 := by decide +kernel

private def box27686_10_gram1086_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1086_run0.bind (run row27686Orientation.signs 24 0x8640632063b996b864a5b7814081645192a0a690864096b8b398849043903270864061a5a685a98391838173b197a387))).map Grid.toRows)
private def box27686_10_gram1086_run32 : Option (Grid 12) := box27686_10_gram1086_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1086_run32_eq : (box27686_10_gram1086_run0.bind (run row27686Orientation.signs 24 0x8640632063b996b864a5b7814081645192a0a690864096b8b398849043903270864061a5a685a98391838173b197a387)) = box27686_10_gram1086_run32 := by decide +kernel

private theorem box27686_10_gram1086_run : box27686_10_gram1084_right.bind (run row27686Orientation.signs 56 0x8640632063b996b864a5b7814081645192a0a690864096b8b398849043903270864061a5a685a98391838173b197a387607287a185a184a1b781a08170814081a9715471645198319731903180319780b19761a5a685a98391838173765387a185a175a184a154a1a471a371a2716320) = box27686_10_gram1086_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x8640632063b996b864a5b7814081645192a0a690864096b8b398849043903270864061a5a685a98391838173b197a387607287a185a184a1b781a08170814081a9715471645198319731903180319780b19761a5a685a98391838173765387a185a175a184a154a1a471a371a2716320 box27686_10_gram1086_run0_eq (box27686_10_gram1086_run32_eq)

private def box27686_10_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1086_run32 0 0 3 7 (120425474936444) false).map Grid.toRows)
private def box27686_10_gram1086_left : Option (Grid 12) := box27686_10_gram1086_leftRows.map Grid.ofRows
private theorem box27686_10_gram1086_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1086_run32 0 0 3 7 (120425474936444) false = box27686_10_gram1086_left := by decide +kernel

private def box27686_10_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1086_run32 0 0 3 7 (120425474936444) true).map Grid.toRows)
private def box27686_10_gram1086_right : Option (Grid 12) := box27686_10_gram1086_rightRows.map Grid.ofRows
private theorem box27686_10_gram1086_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1086_run32 0 0 3 7 (120425474936444) true = box27686_10_gram1086_right := by decide +kernel

private def box27686_10_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1086_left.bind (run row27686Orientation.signs 30 0x8760762086b996b860b8b098807396726072b06287a1708198319731903192a08640b2976084a983978391838173a073807376536453a37153717031))).map Grid.toRows)
private def box27686_10_gram1087_run0 : Option (Grid 12) := box27686_10_gram1087_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1087_run0_eq : (box27686_10_gram1086_left.bind (run row27686Orientation.signs 30 0x8760762086b996b860b8b098807396726072b06287a1708198319731903192a08640b2976084a983978391838173a073807376536453a37153717031)) = box27686_10_gram1087_run0 := by decide +kernel

private theorem box27686_10_gram1087_run : box27686_10_gram1086_left.bind (run row27686Orientation.signs 30 0x8760762086b996b860b8b098807396726072b06287a1708198319731903192a08640b2976084a983978391838173a073807376536453a37153717031) = box27686_10_gram1087_run0 :=
  box27686_10_gram1087_run0_eq

def box27686_10_gram1087 : Tree 12 := .close 30 0x8760762086b996b860b8b098807396726072b06287a1708198319731903192a08640b2976084a983978391838173a073807376536453a37153717031
private theorem box27686_10_gram1087_checked : box27686_10_gram1087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1086_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1087_run (by decide +kernel)

private def box27686_10_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1086_right.bind (run row27686Orientation.signs 25 0x76326371768063703270762086b960a996b8a08761a5a685a98371837083857380739672a9719871a3713271973187317031))).map Grid.toRows)
private def box27686_10_gram1088_run0 : Option (Grid 12) := box27686_10_gram1088_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1088_run0_eq : (box27686_10_gram1086_right.bind (run row27686Orientation.signs 25 0x76326371768063703270762086b960a996b8a08761a5a685a98371837083857380739672a9719871a3713271973187317031)) = box27686_10_gram1088_run0 := by decide +kernel

private theorem box27686_10_gram1088_run : box27686_10_gram1086_right.bind (run row27686Orientation.signs 25 0x76326371768063703270762086b960a996b8a08761a5a685a98371837083857380739672a9719871a3713271973187317031) = box27686_10_gram1088_run0 :=
  box27686_10_gram1088_run0_eq

def box27686_10_gram1088 : Tree 12 := .close 25 0x76326371768063703270762086b960a996b8a08761a5a685a98371837083857380739672a9719871a3713271973187317031
private theorem box27686_10_gram1088_checked : box27686_10_gram1088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1086_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1088_run (by decide +kernel)

def box27686_10_gram1086 : Tree 12 := .split 56 0x8640632063b996b864a5b7814081645192a0a690864096b8b398849043903270864061a5a685a98391838173b197a387607287a185a184a1b781a08170814081a9715471645198319731903180319780b19761a5a685a98391838173765387a185a175a184a154a1a471a371a2716320 3 7 (120425474936444) box27686_10_gram1087 box27686_10_gram1088
private theorem box27686_10_gram1086_checked : box27686_10_gram1086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1084_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1086_run box27686_10_gram1086_left_eq box27686_10_gram1086_right_eq box27686_10_gram1087_checked box27686_10_gram1088_checked

def box27686_10_gram1084 : Tree 12 := .split 21 0x6472607242732173b78140818571765184909780327075a184a170814081a47163714371973187317031 1 10 (54015346685615) box27686_10_gram1085 box27686_10_gram1086
private theorem box27686_10_gram1084_checked : box27686_10_gram1084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1082_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1084_run box27686_10_gram1084_left_eq box27686_10_gram1084_right_eq box27686_10_gram1085_checked box27686_10_gram1086_checked

def box27686_10_gram1082 : Tree 12 := .split 19 0xb180b09898319031b0a8b783918384739273a081987180319780918097838173a07380737031 1 7 (-32063017905278) box27686_10_gram1083 box27686_10_gram1084
private theorem box27686_10_gram1082_checked : box27686_10_gram1082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1081_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1082_run box27686_10_gram1082_left_eq box27686_10_gram1082_right_eq box27686_10_gram1083_checked box27686_10_gram1084_checked

private def box27686_10_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1081_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_10_gram1089_run0 : Option (Grid 12) := box27686_10_gram1089_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1089_run0_eq : (box27686_10_gram1081_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_10_gram1089_run0 := by decide +kernel

private theorem box27686_10_gram1089_run : box27686_10_gram1081_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_10_gram1089_run0 :=
  box27686_10_gram1089_run0_eq

def box27686_10_gram1089 : Tree 12 := .close 1 0x8731
private theorem box27686_10_gram1089_checked : box27686_10_gram1089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1081_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1089_run (by decide +kernel)

def box27686_10_gram1081 : Tree 12 := .split 2 0xa38787a1 3 7 (131204584691475) box27686_10_gram1082 box27686_10_gram1089
private theorem box27686_10_gram1081_checked : box27686_10_gram1081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1079_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1081_run box27686_10_gram1081_left_eq box27686_10_gram1081_right_eq box27686_10_gram1082_checked box27686_10_gram1089_checked

def box27686_10_gram1079 : Tree 12 := .split 9 0x817387a171837083817387a18471718387a1 1 10 (42338082536305) box27686_10_gram1080 box27686_10_gram1081
theorem box27686_10_gram1079_checked : box27686_10_gram1079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1078_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1079_run box27686_10_gram1079_left_eq box27686_10_gram1079_right_eq box27686_10_gram1080_checked box27686_10_gram1081_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
