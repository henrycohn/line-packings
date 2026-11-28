module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_12_gram1187_run : box27686_12_gram1186_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1186_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1186_left

private def box27686_12_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1186_left 0 0 1 7 (-53364309918818) false).map Grid.toRows)
private def box27686_12_gram1187_left : Option (Grid 12) := box27686_12_gram1187_leftRows.map Grid.ofRows
private theorem box27686_12_gram1187_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1186_left 0 0 1 7 (-53364309918818) false = box27686_12_gram1187_left := by decide +kernel

private def box27686_12_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1186_left 0 0 1 7 (-53364309918818) true).map Grid.toRows)
private def box27686_12_gram1187_right : Option (Grid 12) := box27686_12_gram1187_rightRows.map Grid.ofRows
private theorem box27686_12_gram1187_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1186_left 0 0 1 7 (-53364309918818) true = box27686_12_gram1187_right := by decide +kernel

private def box27686_12_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1187_left.bind (run row27686Orientation.signs 11 0x82a1a281a27182718731213071a881a7827332718731))).map Grid.toRows)
private def box27686_12_gram1188_run0 : Option (Grid 12) := box27686_12_gram1188_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1188_run0_eq : (box27686_12_gram1187_left.bind (run row27686Orientation.signs 11 0x82a1a281a27182718731213071a881a7827332718731)) = box27686_12_gram1188_run0 := by decide +kernel

private theorem box27686_12_gram1188_run : box27686_12_gram1187_left.bind (run row27686Orientation.signs 11 0x82a1a281a27182718731213071a881a7827332718731) = box27686_12_gram1188_run0 :=
  box27686_12_gram1188_run0_eq

def box27686_12_gram1188 : Tree 12 := .close 11 0x82a1a281a27182718731213071a881a7827332718731
private theorem box27686_12_gram1188_checked : box27686_12_gram1188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1187_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1188_run (by decide +kernel)

private def box27686_12_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1187_right.bind (run row27686Orientation.signs 20 0x7183708381738073914387a173814371873171837083817387a173817183817387a18173807387a1))).map Grid.toRows)
private def box27686_12_gram1189_run0 : Option (Grid 12) := box27686_12_gram1189_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1189_run0_eq : (box27686_12_gram1187_right.bind (run row27686Orientation.signs 20 0x7183708381738073914387a173814371873171837083817387a173817183817387a18173807387a1)) = box27686_12_gram1189_run0 := by decide +kernel

private theorem box27686_12_gram1189_run : box27686_12_gram1187_right.bind (run row27686Orientation.signs 20 0x7183708381738073914387a173814371873171837083817387a173817183817387a18173807387a1) = box27686_12_gram1189_run0 :=
  box27686_12_gram1189_run0_eq

private def box27686_12_gram1189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1189_run0 0 0 1 10 (43329746641927) false).map Grid.toRows)
private def box27686_12_gram1189_left : Option (Grid 12) := box27686_12_gram1189_leftRows.map Grid.ofRows
private theorem box27686_12_gram1189_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1189_run0 0 0 1 10 (43329746641927) false = box27686_12_gram1189_left := by decide +kernel

private def box27686_12_gram1189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1189_run0 0 0 1 10 (43329746641927) true).map Grid.toRows)
private def box27686_12_gram1189_right : Option (Grid 12) := box27686_12_gram1189_rightRows.map Grid.ofRows
private theorem box27686_12_gram1189_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1189_run0 0 0 1 10 (43329746641927) true = box27686_12_gram1189_right := by decide +kernel

private def box27686_12_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1189_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640b098b197648764a591837183b08381732173607287a1b7817381708140815471765198319731873190318031849097803270984084a7b084b193b783b183918371838173807387a175a1738170814081a471873180318490b3a884a7a38771838173807387a173819871a471973187317031))).map Grid.toRows)
private def box27686_12_gram1190_run0 : Option (Grid 12) := box27686_12_gram1190_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1190_run0_eq : (box27686_12_gram1189_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640b098b197648764a591837183b08381732173607287a1b7817381708140815471765198319731873190318031849097803270984084a7b084b193b783b183918371838173807387a175a1738170814081a471873180318490b3a884a7a38771838173807387a173819871a471973187317031)) = box27686_12_gram1190_run0 := by decide +kernel

private def box27686_12_gram1190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1190_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640b098b197648764a591837183b08381732173607287a1b7817381708140815471765198319731873190318031849097803270))).map Grid.toRows)
private def box27686_12_gram1190_run32 : Option (Grid 12) := box27686_12_gram1190_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1190_run32_eq : (box27686_12_gram1190_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640b098b197648764a591837183b08381732173607287a1b7817381708140815471765198319731873190318031849097803270)) = box27686_12_gram1190_run32 := by decide +kernel

private def box27686_12_gram1190_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1190_run32.bind (run row27686Orientation.signs 8 0x32103287218782b67183217387a1b2a1))).map Grid.toRows)
private def box27686_12_gram1190_run64 : Option (Grid 12) := box27686_12_gram1190_run64Rows.map Grid.ofRows
private theorem box27686_12_gram1190_run64_eq : (box27686_12_gram1190_run32.bind (run row27686Orientation.signs 8 0x32103287218782b67183217387a1b2a1)) = box27686_12_gram1190_run64 := by decide +kernel

private theorem box27686_12_gram1190_run : box27686_12_gram1189_left.bind (run row27686Orientation.signs 72 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640b098b197648764a591837183b08381732173607287a1b7817381708140815471765198319731873190318031849097803270984084a7b084b193b783b183918371838173807387a175a1738170814081a471873180318490b3a884a7a38771838173807387a173819871a471973187317031) = box27686_12_gram1190_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640b098b197648764a591837183b08381732173607287a1b7817381708140815471765198319731873190318031849097803270984084a7b084b193b783b183918371838173807387a175a1738170814081a471873180318490b3a884a7a38771838173807387a173819871a471973187317031 box27686_12_gram1190_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640b098b197648764a591837183b08381732173607287a1b7817381708140815471765198319731873190318031849097803270 box27686_12_gram1190_run32_eq (box27686_12_gram1190_run64_eq))

def box27686_12_gram1190 : Tree 12 := .close 72 0x32103287218782b67183217387a1b2a1ba817381ba71a271b18032708640b098b197648764a591837183b08381732173607287a1b7817381708140815471765198319731873190318031849097803270984084a7b084b193b783b183918371838173807387a175a1738170814081a471873180318490b3a884a7a38771838173807387a173819871a471973187317031
private theorem box27686_12_gram1190_checked : box27686_12_gram1190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1189_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1190_run (by decide +kernel)

private def box27686_12_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1189_right.bind (run row27686Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27686_12_gram1191_run0 : Option (Grid 12) := box27686_12_gram1191_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1191_run0_eq : (box27686_12_gram1189_right.bind (run row27686Orientation.signs 1 0xa387)) = box27686_12_gram1191_run0 := by decide +kernel

private theorem box27686_12_gram1191_run : box27686_12_gram1189_right.bind (run row27686Orientation.signs 1 0xa387) = box27686_12_gram1191_run0 :=
  box27686_12_gram1191_run0_eq

private def box27686_12_gram1191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1191_run0 0 0 3 7 (131858238260448) false).map Grid.toRows)
private def box27686_12_gram1191_left : Option (Grid 12) := box27686_12_gram1191_leftRows.map Grid.ofRows
private theorem box27686_12_gram1191_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1191_run0 0 0 3 7 (131858238260448) false = box27686_12_gram1191_left := by decide +kernel

private def box27686_12_gram1191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1191_run0 0 0 3 7 (131858238260448) true).map Grid.toRows)
private def box27686_12_gram1191_right : Option (Grid 12) := box27686_12_gram1191_rightRows.map Grid.ofRows
private theorem box27686_12_gram1191_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1191_run0 0 0 3 7 (131858238260448) true = box27686_12_gram1191_right := by decide +kernel

private def box27686_12_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1191_left.bind (run row27686Orientation.signs 21 0xb18340818490b398983190318031b7839183b08384739273817387a175a1327098308173a07380737031))).map Grid.toRows)
private def box27686_12_gram1192_run0 : Option (Grid 12) := box27686_12_gram1192_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1192_run0_eq : (box27686_12_gram1191_left.bind (run row27686Orientation.signs 21 0xb18340818490b398983190318031b7839183b08384739273817387a175a1327098308173a07380737031)) = box27686_12_gram1192_run0 := by decide +kernel

private theorem box27686_12_gram1192_run : box27686_12_gram1191_left.bind (run row27686Orientation.signs 21 0xb18340818490b398983190318031b7839183b08384739273817387a175a1327098308173a07380737031) = box27686_12_gram1192_run0 :=
  box27686_12_gram1192_run0_eq

private def box27686_12_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1192_run0 0 0 1 7 (-32773876791552) false).map Grid.toRows)
private def box27686_12_gram1192_left : Option (Grid 12) := box27686_12_gram1192_leftRows.map Grid.ofRows
private theorem box27686_12_gram1192_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1192_run0 0 0 1 7 (-32773876791552) false = box27686_12_gram1192_left := by decide +kernel

private def box27686_12_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1192_run0 0 0 1 7 (-32773876791552) true).map Grid.toRows)
private def box27686_12_gram1192_right : Option (Grid 12) := box27686_12_gram1192_rightRows.map Grid.ofRows
private theorem box27686_12_gram1192_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1192_run0 0 0 1 7 (-32773876791552) true = box27686_12_gram1192_right := by decide +kernel

private def box27686_12_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1192_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_12_gram1193_run0 : Option (Grid 12) := box27686_12_gram1193_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1193_run0_eq : (box27686_12_gram1192_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_12_gram1193_run0 := by decide +kernel

private theorem box27686_12_gram1193_run : box27686_12_gram1192_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_12_gram1193_run0 :=
  box27686_12_gram1193_run0_eq

def box27686_12_gram1193 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_12_gram1193_checked : box27686_12_gram1193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1192_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1193_run (by decide +kernel)

private def box27686_12_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1192_right.bind (run row27686Orientation.signs 24 0x64728490632042732173b7814081857197803270b197a983978384736072b78170816371437176519731873170314390))).map Grid.toRows)
private def box27686_12_gram1194_run0 : Option (Grid 12) := box27686_12_gram1194_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1194_run0_eq : (box27686_12_gram1192_right.bind (run row27686Orientation.signs 24 0x64728490632042732173b7814081857197803270b197a983978384736072b78170816371437176519731873170314390)) = box27686_12_gram1194_run0 := by decide +kernel

private theorem box27686_12_gram1194_run : box27686_12_gram1192_right.bind (run row27686Orientation.signs 24 0x64728490632042732173b7814081857197803270b197a983978384736072b78170816371437176519731873170314390) = box27686_12_gram1194_run0 :=
  box27686_12_gram1194_run0_eq

private def box27686_12_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1194_run0 0 0 1 10 (54962565919902) false).map Grid.toRows)
private def box27686_12_gram1194_left : Option (Grid 12) := box27686_12_gram1194_leftRows.map Grid.ofRows
private theorem box27686_12_gram1194_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1194_run0 0 0 1 10 (54962565919902) false = box27686_12_gram1194_left := by decide +kernel

private def box27686_12_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1194_run0 0 0 1 10 (54962565919902) true).map Grid.toRows)
private def box27686_12_gram1194_right : Option (Grid 12) := box27686_12_gram1194_rightRows.map Grid.ofRows
private theorem box27686_12_gram1194_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1194_run0 0 0 1 10 (54962565919902) true = box27686_12_gram1194_right := by decide +kernel

private def box27686_12_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1194_left.bind (run row27686Orientation.signs 32 0x831080b990b8b0629831803160a996b8b297a685a9838173607287a185a192a1b781a381a0817081a97198319731803192a097808640b197a387a9839183817380737653645387a175a184a154a1a081a971a471a371a271))).map Grid.toRows)
private def box27686_12_gram1195_run0 : Option (Grid 12) := box27686_12_gram1195_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1195_run0_eq : (box27686_12_gram1194_left.bind (run row27686Orientation.signs 32 0x831080b990b8b0629831803160a996b8b297a685a9838173607287a185a192a1b781a381a0817081a97198319731803192a097808640b197a387a9839183817380737653645387a175a184a154a1a081a971a471a371a271)) = box27686_12_gram1195_run0 := by decide +kernel

private def box27686_12_gram1195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1195_run0.bind (run row27686Orientation.signs 12 0x831080b990b8b0629831803160a996b8b297a685a9838173))).map Grid.toRows)
private def box27686_12_gram1195_run32 : Option (Grid 12) := box27686_12_gram1195_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1195_run32_eq : (box27686_12_gram1195_run0.bind (run row27686Orientation.signs 12 0x831080b990b8b0629831803160a996b8b297a685a9838173)) = box27686_12_gram1195_run32 := by decide +kernel

private theorem box27686_12_gram1195_run : box27686_12_gram1194_left.bind (run row27686Orientation.signs 44 0x831080b990b8b0629831803160a996b8b297a685a9838173607287a185a192a1b781a381a0817081a97198319731803192a097808640b197a387a9839183817380737653645387a175a184a154a1a081a971a471a371a271) = box27686_12_gram1195_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x831080b990b8b0629831803160a996b8b297a685a9838173607287a185a192a1b781a381a0817081a97198319731803192a097808640b197a387a9839183817380737653645387a175a184a154a1a081a971a471a371a271 box27686_12_gram1195_run0_eq (box27686_12_gram1195_run32_eq)

def box27686_12_gram1195 : Tree 12 := .close 44 0x831080b990b8b0629831803160a996b8b297a685a9838173607287a185a192a1b781a381a0817081a97198319731803192a097808640b197a387a9839183817380737653645387a175a184a154a1a081a971a471a371a271
private theorem box27686_12_gram1195_checked : box27686_12_gram1195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1194_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1195_run (by decide +kernel)

private def box27686_12_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1194_right.bind (run row27686Orientation.signs 32 0xb781b19764a5b78192a0a69063b996b8b19786406320b3989183607287a184a1a08170814081a971547164519831803161a5a685a983817387a185a175a184a154a1a471a371a271))).map Grid.toRows)
private def box27686_12_gram1196_run0 : Option (Grid 12) := box27686_12_gram1196_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1196_run0_eq : (box27686_12_gram1194_right.bind (run row27686Orientation.signs 32 0xb781b19764a5b78192a0a69063b996b8b19786406320b3989183607287a184a1a08170814081a971547164519831803161a5a685a983817387a185a175a184a154a1a471a371a271)) = box27686_12_gram1196_run0 := by decide +kernel

private def box27686_12_gram1196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1196_run0.bind (run row27686Orientation.signs 4 0xb781b19764a5b781))).map Grid.toRows)
private def box27686_12_gram1196_run32 : Option (Grid 12) := box27686_12_gram1196_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1196_run32_eq : (box27686_12_gram1196_run0.bind (run row27686Orientation.signs 4 0xb781b19764a5b781)) = box27686_12_gram1196_run32 := by decide +kernel

private theorem box27686_12_gram1196_run : box27686_12_gram1194_right.bind (run row27686Orientation.signs 36 0xb781b19764a5b78192a0a69063b996b8b19786406320b3989183607287a184a1a08170814081a971547164519831803161a5a685a983817387a185a175a184a154a1a471a371a271) = box27686_12_gram1196_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb781b19764a5b78192a0a69063b996b8b19786406320b3989183607287a184a1a08170814081a971547164519831803161a5a685a983817387a185a175a184a154a1a471a371a271 box27686_12_gram1196_run0_eq (box27686_12_gram1196_run32_eq)

private def box27686_12_gram1196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1196_run32 0 0 3 7 (121048240115551) false).map Grid.toRows)
private def box27686_12_gram1196_left : Option (Grid 12) := box27686_12_gram1196_leftRows.map Grid.ofRows
private theorem box27686_12_gram1196_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1196_run32 0 0 3 7 (121048240115551) false = box27686_12_gram1196_left := by decide +kernel

private def box27686_12_gram1196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1196_run32 0 0 3 7 (121048240115551) true).map Grid.toRows)
private def box27686_12_gram1196_right : Option (Grid 12) := box27686_12_gram1196_rightRows.map Grid.ofRows
private theorem box27686_12_gram1196_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1196_run32 0 0 3 7 (121048240115551) true = box27686_12_gram1196_right := by decide +kernel

private def box27686_12_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1196_left.bind (run row27686Orientation.signs 32 0x7680762086b996b860b8b09860848073645396726072b06287a184a17081408198319731903192a0849063708640b2976084a983978391838173a073807376536453a37153717031))).map Grid.toRows)
private def box27686_12_gram1197_run0 : Option (Grid 12) := box27686_12_gram1197_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1197_run0_eq : (box27686_12_gram1196_left.bind (run row27686Orientation.signs 32 0x7680762086b996b860b8b09860848073645396726072b06287a184a17081408198319731903192a0849063708640b2976084a983978391838173a073807376536453a37153717031)) = box27686_12_gram1197_run0 := by decide +kernel

private def box27686_12_gram1197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1197_run0.bind (run row27686Orientation.signs 4 0x7680762086b996b8))).map Grid.toRows)
private def box27686_12_gram1197_run32 : Option (Grid 12) := box27686_12_gram1197_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1197_run32_eq : (box27686_12_gram1197_run0.bind (run row27686Orientation.signs 4 0x7680762086b996b8)) = box27686_12_gram1197_run32 := by decide +kernel

private theorem box27686_12_gram1197_run : box27686_12_gram1196_left.bind (run row27686Orientation.signs 36 0x7680762086b996b860b8b09860848073645396726072b06287a184a17081408198319731903192a0849063708640b2976084a983978391838173a073807376536453a37153717031) = box27686_12_gram1197_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x7680762086b996b860b8b09860848073645396726072b06287a184a17081408198319731903192a0849063708640b2976084a983978391838173a073807376536453a37153717031 box27686_12_gram1197_run0_eq (box27686_12_gram1197_run32_eq)

def box27686_12_gram1197 : Tree 12 := .close 36 0x7680762086b996b860b8b09860848073645396726072b06287a184a17081408198319731903192a0849063708640b2976084a983978391838173a073807376536453a37153717031
private theorem box27686_12_gram1197_checked : box27686_12_gram1197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1196_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1197_run (by decide +kernel)

private def box27686_12_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1196_right.bind (run row27686Orientation.signs 13 0x7062768086b960a996b8a08780739672a9719871973187317031))).map Grid.toRows)
private def box27686_12_gram1198_run0 : Option (Grid 12) := box27686_12_gram1198_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1198_run0_eq : (box27686_12_gram1196_right.bind (run row27686Orientation.signs 13 0x7062768086b960a996b8a08780739672a9719871973187317031)) = box27686_12_gram1198_run0 := by decide +kernel

private theorem box27686_12_gram1198_run : box27686_12_gram1196_right.bind (run row27686Orientation.signs 13 0x7062768086b960a996b8a08780739672a9719871973187317031) = box27686_12_gram1198_run0 :=
  box27686_12_gram1198_run0_eq

def box27686_12_gram1198 : Tree 12 := .close 13 0x7062768086b960a996b8a08780739672a9719871973187317031
private theorem box27686_12_gram1198_checked : box27686_12_gram1198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1196_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1198_run (by decide +kernel)

def box27686_12_gram1196 : Tree 12 := .split 36 0xb781b19764a5b78192a0a69063b996b8b19786406320b3989183607287a184a1a08170814081a971547164519831803161a5a685a983817387a185a175a184a154a1a471a371a271 3 7 (121048240115551) box27686_12_gram1197 box27686_12_gram1198
private theorem box27686_12_gram1196_checked : box27686_12_gram1196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1194_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1196_run box27686_12_gram1196_left_eq box27686_12_gram1196_right_eq box27686_12_gram1197_checked box27686_12_gram1198_checked

def box27686_12_gram1194 : Tree 12 := .split 24 0x64728490632042732173b7814081857197803270b197a983978384736072b78170816371437176519731873170314390 1 10 (54962565919902) box27686_12_gram1195 box27686_12_gram1196
private theorem box27686_12_gram1194_checked : box27686_12_gram1194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1192_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1194_run box27686_12_gram1194_left_eq box27686_12_gram1194_right_eq box27686_12_gram1195_checked box27686_12_gram1196_checked

def box27686_12_gram1192 : Tree 12 := .split 21 0xb18340818490b398983190318031b7839183b08384739273817387a175a1327098308173a07380737031 1 7 (-32773876791552) box27686_12_gram1193 box27686_12_gram1194
private theorem box27686_12_gram1192_checked : box27686_12_gram1192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1191_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1192_run box27686_12_gram1192_left_eq box27686_12_gram1192_right_eq box27686_12_gram1193_checked box27686_12_gram1194_checked

private def box27686_12_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1191_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_12_gram1199_run0 : Option (Grid 12) := box27686_12_gram1199_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1199_run0_eq : (box27686_12_gram1191_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_12_gram1199_run0 := by decide +kernel

private theorem box27686_12_gram1199_run : box27686_12_gram1191_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_12_gram1199_run0 :=
  box27686_12_gram1199_run0_eq

def box27686_12_gram1199 : Tree 12 := .close 1 0x8731
private theorem box27686_12_gram1199_checked : box27686_12_gram1199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1191_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1199_run (by decide +kernel)

def box27686_12_gram1191 : Tree 12 := .split 1 0xa387 3 7 (131858238260448) box27686_12_gram1192 box27686_12_gram1199
private theorem box27686_12_gram1191_checked : box27686_12_gram1191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1189_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1191_run box27686_12_gram1191_left_eq box27686_12_gram1191_right_eq box27686_12_gram1192_checked box27686_12_gram1199_checked

def box27686_12_gram1189 : Tree 12 := .split 20 0x7183708381738073914387a173814371873171837083817387a173817183817387a18173807387a1 1 10 (43329746641927) box27686_12_gram1190 box27686_12_gram1191
private theorem box27686_12_gram1189_checked : box27686_12_gram1189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1187_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1189_run box27686_12_gram1189_left_eq box27686_12_gram1189_right_eq box27686_12_gram1190_checked box27686_12_gram1191_checked

def box27686_12_gram1187 : Tree 12 := .split 0 0x0 1 7 (-53364309918818) box27686_12_gram1188 box27686_12_gram1189
theorem box27686_12_gram1187_checked : box27686_12_gram1187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1186_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1187_run box27686_12_gram1187_left_eq box27686_12_gram1187_right_eq box27686_12_gram1188_checked box27686_12_gram1189_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
