module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1161_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_12_gram1185_run0 : Option (Grid 11) := box17503_12_gram1185_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1185_run0_eq : (box17503_12_gram1161_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_12_gram1185_run0 := by decide +kernel

private theorem box17503_12_gram1185_run : box17503_12_gram1161_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_12_gram1185_run0 :=
  box17503_12_gram1185_run0_eq

private def box17503_12_gram1185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1185_run0 0 0 8 10 (-50680265935301) false).map Grid.toRows)
private def box17503_12_gram1185_left : Option (Grid 11) := box17503_12_gram1185_leftRows.map Grid.ofRows
private theorem box17503_12_gram1185_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1185_run0 0 0 8 10 (-50680265935301) false = box17503_12_gram1185_left := by decide +kernel

private def box17503_12_gram1185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1185_run0 0 0 8 10 (-50680265935301) true).map Grid.toRows)
private def box17503_12_gram1185_right : Option (Grid 11) := box17503_12_gram1185_rightRows.map Grid.ofRows
private theorem box17503_12_gram1185_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1185_run0 0 0 8 10 (-50680265935301) true = box17503_12_gram1185_right := by decide +kernel

private theorem box17503_12_gram1186_run : box17503_12_gram1185_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1185_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1185_left

private def box17503_12_gram1186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1185_left 0 0 1 8 (55018027423748) false).map Grid.toRows)
private def box17503_12_gram1186_left : Option (Grid 11) := box17503_12_gram1186_leftRows.map Grid.ofRows
private theorem box17503_12_gram1186_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1185_left 0 0 1 8 (55018027423748) false = box17503_12_gram1186_left := by decide +kernel

private def box17503_12_gram1186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1185_left 0 0 1 8 (55018027423748) true).map Grid.toRows)
private def box17503_12_gram1186_right : Option (Grid 11) := box17503_12_gram1186_rightRows.map Grid.ofRows
private theorem box17503_12_gram1186_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1185_left 0 0 1 8 (55018027423748) true = box17503_12_gram1186_right := by decide +kernel

private def box17503_12_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1186_left.bind (run row17503Orientation.signs 4 0x4031438184a17081))).map Grid.toRows)
private def box17503_12_gram1187_run0 : Option (Grid 11) := box17503_12_gram1187_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1187_run0_eq : (box17503_12_gram1186_left.bind (run row17503Orientation.signs 4 0x4031438184a17081)) = box17503_12_gram1187_run0 := by decide +kernel

private theorem box17503_12_gram1187_run : box17503_12_gram1186_left.bind (run row17503Orientation.signs 4 0x4031438184a17081) = box17503_12_gram1187_run0 :=
  box17503_12_gram1187_run0_eq

private def box17503_12_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1187_run0 0 0 1 10 (174951694146125) false).map Grid.toRows)
private def box17503_12_gram1187_left : Option (Grid 11) := box17503_12_gram1187_leftRows.map Grid.ofRows
private theorem box17503_12_gram1187_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1187_run0 0 0 1 10 (174951694146125) false = box17503_12_gram1187_left := by decide +kernel

private def box17503_12_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1187_run0 0 0 1 10 (174951694146125) true).map Grid.toRows)
private def box17503_12_gram1187_right : Option (Grid 11) := box17503_12_gram1187_rightRows.map Grid.ofRows
private theorem box17503_12_gram1187_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1187_run0 0 0 1 10 (174951694146125) true = box17503_12_gram1187_right := by decide +kernel

private def box17503_12_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1187_left.bind (run row17503Orientation.signs 8 0x8041403184a043a0a310a081a07140314310))).map Grid.toRows)
private def box17503_12_gram1188_run0 : Option (Grid 11) := box17503_12_gram1188_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1188_run0_eq : (box17503_12_gram1187_left.bind (run row17503Orientation.signs 8 0x8041403184a043a0a310a081a07140314310)) = box17503_12_gram1188_run0 := by decide +kernel

private def box17503_12_gram1188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1188_run0.bind (run row17503Orientation.signs 1 0x8041))).map Grid.toRows)
private def box17503_12_gram1188_run8 : Option (Grid 11) := box17503_12_gram1188_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1188_run8_eq : (box17503_12_gram1188_run0.bind (run row17503Orientation.signs 1 0x8041)) = box17503_12_gram1188_run8 := by decide +kernel

private theorem box17503_12_gram1188_run : box17503_12_gram1187_left.bind (run row17503Orientation.signs 9 0x8041403184a043a0a310a081a07140314310) = box17503_12_gram1188_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x8041403184a043a0a310a081a07140314310 box17503_12_gram1188_run0_eq (box17503_12_gram1188_run8_eq)

def box17503_12_gram1188 : Tree 11 := .close 9 0x8041403184a043a0a310a081a07140314310
private theorem box17503_12_gram1188_checked : box17503_12_gram1188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1187_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1188_run (by decide +kernel)

private def box17503_12_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1187_right.bind (run row17503Orientation.signs 8 0xa180a140a0814081a04180418431403184a081a0a180a140431080a1a081a071a04140314310))).map Grid.toRows)
private def box17503_12_gram1189_run0 : Option (Grid 11) := box17503_12_gram1189_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1189_run0_eq : (box17503_12_gram1187_right.bind (run row17503Orientation.signs 8 0xa180a140a0814081a04180418431403184a081a0a180a140431080a1a081a071a04140314310)) = box17503_12_gram1189_run0 := by decide +kernel

private def box17503_12_gram1189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1189_run0.bind (run row17503Orientation.signs 8 0xa180a140a0814081a04180418431403184a081a0a180))).map Grid.toRows)
private def box17503_12_gram1189_run8 : Option (Grid 11) := box17503_12_gram1189_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1189_run8_eq : (box17503_12_gram1189_run0.bind (run row17503Orientation.signs 8 0xa180a140a0814081a04180418431403184a081a0a180)) = box17503_12_gram1189_run8 := by decide +kernel

private def box17503_12_gram1189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1189_run8.bind (run row17503Orientation.signs 3 0xa180a140a081))).map Grid.toRows)
private def box17503_12_gram1189_run16 : Option (Grid 11) := box17503_12_gram1189_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1189_run16_eq : (box17503_12_gram1189_run8.bind (run row17503Orientation.signs 3 0xa180a140a081)) = box17503_12_gram1189_run16 := by decide +kernel

private theorem box17503_12_gram1189_run : box17503_12_gram1187_right.bind (run row17503Orientation.signs 19 0xa180a140a0814081a04180418431403184a081a0a180a140431080a1a081a071a04140314310) = box17503_12_gram1189_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa180a140a0814081a04180418431403184a081a0a180a140431080a1a081a071a04140314310 box17503_12_gram1189_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa180a140a0814081a04180418431403184a081a0a180 box17503_12_gram1189_run8_eq (box17503_12_gram1189_run16_eq))

def box17503_12_gram1189 : Tree 11 := .close 19 0xa180a140a0814081a04180418431403184a081a0a180a140431080a1a081a071a04140314310
private theorem box17503_12_gram1189_checked : box17503_12_gram1189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1187_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1189_run (by decide +kernel)

def box17503_12_gram1187 : Tree 11 := .split 4 0x4031438184a17081 1 10 (174951694146125) box17503_12_gram1188 box17503_12_gram1189
private theorem box17503_12_gram1187_checked : box17503_12_gram1187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1186_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1187_run box17503_12_gram1187_left_eq box17503_12_gram1187_right_eq box17503_12_gram1188_checked box17503_12_gram1189_checked

private def box17503_12_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1186_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram1190_run0 : Option (Grid 11) := box17503_12_gram1190_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1190_run0_eq : (box17503_12_gram1186_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram1190_run0 := by decide +kernel

private theorem box17503_12_gram1190_run : box17503_12_gram1186_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram1190_run0 :=
  box17503_12_gram1190_run0_eq

private def box17503_12_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1190_run0 0 0 1 10 (174951694146125) false).map Grid.toRows)
private def box17503_12_gram1190_left : Option (Grid 11) := box17503_12_gram1190_leftRows.map Grid.ofRows
private theorem box17503_12_gram1190_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1190_run0 0 0 1 10 (174951694146125) false = box17503_12_gram1190_left := by decide +kernel

private def box17503_12_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1190_run0 0 0 1 10 (174951694146125) true).map Grid.toRows)
private def box17503_12_gram1190_right : Option (Grid 11) := box17503_12_gram1190_rightRows.map Grid.ofRows
private theorem box17503_12_gram1190_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1190_run0 0 0 1 10 (174951694146125) true = box17503_12_gram1190_right := by decide +kernel

private def box17503_12_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1190_left.bind (run row17503Orientation.signs 1 0xa031))).map Grid.toRows)
private def box17503_12_gram1191_run0 : Option (Grid 11) := box17503_12_gram1191_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1191_run0_eq : (box17503_12_gram1190_left.bind (run row17503Orientation.signs 1 0xa031)) = box17503_12_gram1191_run0 := by decide +kernel

private theorem box17503_12_gram1191_run : box17503_12_gram1190_left.bind (run row17503Orientation.signs 1 0xa031) = box17503_12_gram1191_run0 :=
  box17503_12_gram1191_run0_eq

private def box17503_12_gram1191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1191_run0 0 0 8 10 (-75534551577466) false).map Grid.toRows)
private def box17503_12_gram1191_left : Option (Grid 11) := box17503_12_gram1191_leftRows.map Grid.ofRows
private theorem box17503_12_gram1191_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1191_run0 0 0 8 10 (-75534551577466) false = box17503_12_gram1191_left := by decide +kernel

private def box17503_12_gram1191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1191_run0 0 0 8 10 (-75534551577466) true).map Grid.toRows)
private def box17503_12_gram1191_right : Option (Grid 11) := box17503_12_gram1191_rightRows.map Grid.ofRows
private theorem box17503_12_gram1191_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1191_run0 0 0 8 10 (-75534551577466) true = box17503_12_gram1191_right := by decide +kernel

private theorem box17503_12_gram1192_run : box17503_12_gram1191_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1191_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1191_left

private def box17503_12_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1191_left 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram1192_left : Option (Grid 11) := box17503_12_gram1192_leftRows.map Grid.ofRows
private theorem box17503_12_gram1192_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1191_left 0 0 1 8 (79149352817838) false = box17503_12_gram1192_left := by decide +kernel

private def box17503_12_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1191_left 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram1192_right : Option (Grid 11) := box17503_12_gram1192_rightRows.map Grid.ofRows
private theorem box17503_12_gram1192_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1191_left 0 0 1 8 (79149352817838) true = box17503_12_gram1192_right := by decide +kernel

private def box17503_12_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1192_left.bind (run row17503Orientation.signs 8 0xa940a920a28592859084906260329231403182a032a021a0a9809580a28593849184908460524381904184a082a0a250a310431050a891a440a1a0818031))).map Grid.toRows)
private def box17503_12_gram1193_run0 : Option (Grid 11) := box17503_12_gram1193_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1193_run0_eq : (box17503_12_gram1192_left.bind (run row17503Orientation.signs 8 0xa940a920a28592859084906260329231403182a032a021a0a9809580a28593849184908460524381904184a082a0a250a310431050a891a440a1a0818031)) = box17503_12_gram1193_run0 := by decide +kernel

private def box17503_12_gram1193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1193_run0.bind (run row17503Orientation.signs 8 0xa940a920a28592859084906260329231403182a032a021a0a9809580a28593849184908460524381904184a082a0))).map Grid.toRows)
private def box17503_12_gram1193_run8 : Option (Grid 11) := box17503_12_gram1193_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1193_run8_eq : (box17503_12_gram1193_run0.bind (run row17503Orientation.signs 8 0xa940a920a28592859084906260329231403182a032a021a0a9809580a28593849184908460524381904184a082a0)) = box17503_12_gram1193_run8 := by decide +kernel

private def box17503_12_gram1193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1193_run8.bind (run row17503Orientation.signs 8 0xa940a920a28592859084906260329231403182a032a021a0a9809580a285))).map Grid.toRows)
private def box17503_12_gram1193_run16 : Option (Grid 11) := box17503_12_gram1193_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1193_run16_eq : (box17503_12_gram1193_run8.bind (run row17503Orientation.signs 8 0xa940a920a28592859084906260329231403182a032a021a0a9809580a285)) = box17503_12_gram1193_run16 := by decide +kernel

private def box17503_12_gram1193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1193_run16.bind (run row17503Orientation.signs 7 0xa940a920a2859285908490626032))).map Grid.toRows)
private def box17503_12_gram1193_run24 : Option (Grid 11) := box17503_12_gram1193_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1193_run24_eq : (box17503_12_gram1193_run16.bind (run row17503Orientation.signs 7 0xa940a920a2859285908490626032)) = box17503_12_gram1193_run24 := by decide +kernel

private theorem box17503_12_gram1193_run : box17503_12_gram1192_left.bind (run row17503Orientation.signs 31 0xa940a920a28592859084906260329231403182a032a021a0a9809580a28593849184908460524381904184a082a0a250a310431050a891a440a1a0818031) = box17503_12_gram1193_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa940a920a28592859084906260329231403182a032a021a0a9809580a28593849184908460524381904184a082a0a250a310431050a891a440a1a0818031 box17503_12_gram1193_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa940a920a28592859084906260329231403182a032a021a0a9809580a28593849184908460524381904184a082a0 box17503_12_gram1193_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa940a920a28592859084906260329231403182a032a021a0a9809580a285 box17503_12_gram1193_run16_eq (box17503_12_gram1193_run24_eq)))

def box17503_12_gram1193 : Tree 11 := .close 31 0xa940a920a28592859084906260329231403182a032a021a0a9809580a28593849184908460524381904184a082a0a250a310431050a891a440a1a0818031
private theorem box17503_12_gram1193_checked : box17503_12_gram1193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1192_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1193_run (by decide +kernel)

private def box17503_12_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1192_right.bind (run row17503Orientation.signs 8 0x904151a49184408184a0a08140818031))).map Grid.toRows)
private def box17503_12_gram1194_run0 : Option (Grid 11) := box17503_12_gram1194_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1194_run0_eq : (box17503_12_gram1192_right.bind (run row17503Orientation.signs 8 0x904151a49184408184a0a08140818031)) = box17503_12_gram1194_run0 := by decide +kernel

private theorem box17503_12_gram1194_run : box17503_12_gram1192_right.bind (run row17503Orientation.signs 8 0x904151a49184408184a0a08140818031) = box17503_12_gram1194_run0 :=
  box17503_12_gram1194_run0_eq

private def box17503_12_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1194_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram1194_left : Option (Grid 11) := box17503_12_gram1194_leftRows.map Grid.ofRows
private theorem box17503_12_gram1194_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1194_run0 0 0 1 10 (162524551325042) false = box17503_12_gram1194_left := by decide +kernel

private def box17503_12_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1194_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram1194_right : Option (Grid 11) := box17503_12_gram1194_rightRows.map Grid.ofRows
private theorem box17503_12_gram1194_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1194_run0 0 0 1 10 (162524551325042) true = box17503_12_gram1194_right := by decide +kernel

private def box17503_12_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1194_left.bind (run row17503Orientation.signs 8 0xa251519891849580908484a051a850a8a081))).map Grid.toRows)
private def box17503_12_gram1195_run0 : Option (Grid 11) := box17503_12_gram1195_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1195_run0_eq : (box17503_12_gram1194_left.bind (run row17503Orientation.signs 8 0xa251519891849580908484a051a850a8a081)) = box17503_12_gram1195_run0 := by decide +kernel

private def box17503_12_gram1195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1195_run0.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_12_gram1195_run8 : Option (Grid 11) := box17503_12_gram1195_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1195_run8_eq : (box17503_12_gram1195_run0.bind (run row17503Orientation.signs 1 0xa251)) = box17503_12_gram1195_run8 := by decide +kernel

private theorem box17503_12_gram1195_run : box17503_12_gram1194_left.bind (run row17503Orientation.signs 9 0xa251519891849580908484a051a850a8a081) = box17503_12_gram1195_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa251519891849580908484a051a850a8a081 box17503_12_gram1195_run0_eq (box17503_12_gram1195_run8_eq)

private def box17503_12_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1195_run8 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1195_left : Option (Grid 11) := box17503_12_gram1195_leftRows.map Grid.ofRows
private theorem box17503_12_gram1195_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1195_run8 0 0 8 10 (-87961694398549) false = box17503_12_gram1195_left := by decide +kernel

private def box17503_12_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1195_run8 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1195_right : Option (Grid 11) := box17503_12_gram1195_rightRows.map Grid.ofRows
private theorem box17503_12_gram1195_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1195_run8 0 0 8 10 (-87961694398549) true = box17503_12_gram1195_right := by decide +kernel

private def box17503_12_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1195_left.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a1a98182a021a0a28591849084408184a082a09580a25050a8))).map Grid.toRows)
private def box17503_12_gram1196_run0 : Option (Grid 11) := box17503_12_gram1196_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1196_run0_eq : (box17503_12_gram1195_left.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a1a98182a021a0a28591849084408184a082a09580a25050a8)) = box17503_12_gram1196_run0 := by decide +kernel

private def box17503_12_gram1196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1196_run0.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a1a98182a021a0a285))).map Grid.toRows)
private def box17503_12_gram1196_run8 : Option (Grid 11) := box17503_12_gram1196_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1196_run8_eq : (box17503_12_gram1196_run0.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a1a98182a021a0a285)) = box17503_12_gram1196_run8 := by decide +kernel

private def box17503_12_gram1196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1196_run8.bind (run row17503Orientation.signs 2 0x50a2a092))).map Grid.toRows)
private def box17503_12_gram1196_run16 : Option (Grid 11) := box17503_12_gram1196_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1196_run16_eq : (box17503_12_gram1196_run8.bind (run row17503Orientation.signs 2 0x50a2a092)) = box17503_12_gram1196_run16 := by decide +kernel

private theorem box17503_12_gram1196_run : box17503_12_gram1195_left.bind (run row17503Orientation.signs 18 0x50a2a09250929582905292a1a98182a021a0a28591849084408184a082a09580a25050a8) = box17503_12_gram1196_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x50a2a09250929582905292a1a98182a021a0a28591849084408184a082a09580a25050a8 box17503_12_gram1196_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x50a2a09250929582905292a1a98182a021a0a285 box17503_12_gram1196_run8_eq (box17503_12_gram1196_run16_eq))

def box17503_12_gram1196 : Tree 11 := .close 18 0x50a2a09250929582905292a1a98182a021a0a28591849084408184a082a09580a25050a8
private theorem box17503_12_gram1196_checked : box17503_12_gram1196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1195_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1196_run (by decide +kernel)

private def box17503_12_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1195_right.bind (run row17503Orientation.signs 8 0xa94292a1a291a981a92142a021a021a94298a28592859184a981408184a082a0a285a081408182a0))).map Grid.toRows)
private def box17503_12_gram1197_run0 : Option (Grid 11) := box17503_12_gram1197_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1197_run0_eq : (box17503_12_gram1195_right.bind (run row17503Orientation.signs 8 0xa94292a1a291a981a92142a021a021a94298a28592859184a981408184a082a0a285a081408182a0)) = box17503_12_gram1197_run0 := by decide +kernel

private def box17503_12_gram1197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1197_run0.bind (run row17503Orientation.signs 8 0xa94292a1a291a981a92142a021a021a94298a28592859184))).map Grid.toRows)
private def box17503_12_gram1197_run8 : Option (Grid 11) := box17503_12_gram1197_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1197_run8_eq : (box17503_12_gram1197_run0.bind (run row17503Orientation.signs 8 0xa94292a1a291a981a92142a021a021a94298a28592859184)) = box17503_12_gram1197_run8 := by decide +kernel

private def box17503_12_gram1197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1197_run8.bind (run row17503Orientation.signs 4 0xa94292a1a291a981))).map Grid.toRows)
private def box17503_12_gram1197_run16 : Option (Grid 11) := box17503_12_gram1197_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1197_run16_eq : (box17503_12_gram1197_run8.bind (run row17503Orientation.signs 4 0xa94292a1a291a981)) = box17503_12_gram1197_run16 := by decide +kernel

private theorem box17503_12_gram1197_run : box17503_12_gram1195_right.bind (run row17503Orientation.signs 20 0xa94292a1a291a981a92142a021a021a94298a28592859184a981408184a082a0a285a081408182a0) = box17503_12_gram1197_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa94292a1a291a981a92142a021a021a94298a28592859184a981408184a082a0a285a081408182a0 box17503_12_gram1197_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa94292a1a291a981a92142a021a021a94298a28592859184 box17503_12_gram1197_run8_eq (box17503_12_gram1197_run16_eq))

def box17503_12_gram1197 : Tree 11 := .close 20 0xa94292a1a291a981a92142a021a021a94298a28592859184a981408184a082a0a285a081408182a0
private theorem box17503_12_gram1197_checked : box17503_12_gram1197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1195_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1197_run (by decide +kernel)

def box17503_12_gram1195 : Tree 11 := .split 9 0xa251519891849580908484a051a850a8a081 8 10 (-87961694398549) box17503_12_gram1196 box17503_12_gram1197
private theorem box17503_12_gram1195_checked : box17503_12_gram1195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1194_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1195_run box17503_12_gram1195_left_eq box17503_12_gram1195_right_eq box17503_12_gram1196_checked box17503_12_gram1197_checked

private def box17503_12_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1194_right.bind (run row17503Orientation.signs 3 0xa25050a8a041))).map Grid.toRows)
private def box17503_12_gram1198_run0 : Option (Grid 11) := box17503_12_gram1198_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1198_run0_eq : (box17503_12_gram1194_right.bind (run row17503Orientation.signs 3 0xa25050a8a041)) = box17503_12_gram1198_run0 := by decide +kernel

private theorem box17503_12_gram1198_run : box17503_12_gram1194_right.bind (run row17503Orientation.signs 3 0xa25050a8a041) = box17503_12_gram1198_run0 :=
  box17503_12_gram1198_run0_eq

private def box17503_12_gram1198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1198_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1198_left : Option (Grid 11) := box17503_12_gram1198_leftRows.map Grid.ofRows
private theorem box17503_12_gram1198_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1198_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram1198_left := by decide +kernel

private def box17503_12_gram1198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1198_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1198_right : Option (Grid 11) := box17503_12_gram1198_rightRows.map Grid.ofRows
private theorem box17503_12_gram1198_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1198_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram1198_right := by decide +kernel

private def box17503_12_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1198_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a9809580a920a28592a1908182a021a0a980a285918490626052908184a082a0a25050a8))).map Grid.toRows)
private def box17503_12_gram1199_run0 : Option (Grid 11) := box17503_12_gram1199_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1199_run0_eq : (box17503_12_gram1198_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a9809580a920a28592a1908182a021a0a980a285918490626052908184a082a0a25050a8)) = box17503_12_gram1199_run0 := by decide +kernel

private def box17503_12_gram1199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1199_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a9809580a920a28592a1908182a021a0a980a285))).map Grid.toRows)
private def box17503_12_gram1199_run8 : Option (Grid 11) := box17503_12_gram1199_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1199_run8_eq : (box17503_12_gram1199_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a9809580a920a28592a1908182a021a0a980a285)) = box17503_12_gram1199_run8 := by decide +kernel

private def box17503_12_gram1199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1199_run8.bind (run row17503Orientation.signs 7 0x90a2a092905292a121a0a9809580))).map Grid.toRows)
private def box17503_12_gram1199_run16 : Option (Grid 11) := box17503_12_gram1199_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1199_run16_eq : (box17503_12_gram1199_run8.bind (run row17503Orientation.signs 7 0x90a2a092905292a121a0a9809580)) = box17503_12_gram1199_run16 := by decide +kernel

private theorem box17503_12_gram1199_run : box17503_12_gram1198_left.bind (run row17503Orientation.signs 23 0x90a2a092905292a121a0a9809580a920a28592a1908182a021a0a980a285918490626052908184a082a0a25050a8) = box17503_12_gram1199_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90a2a092905292a121a0a9809580a920a28592a1908182a021a0a980a285918490626052908184a082a0a25050a8 box17503_12_gram1199_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90a2a092905292a121a0a9809580a920a28592a1908182a021a0a980a285 box17503_12_gram1199_run8_eq (box17503_12_gram1199_run16_eq))

def box17503_12_gram1199 : Tree 11 := .close 23 0x90a2a092905292a121a0a9809580a920a28592a1908182a021a0a980a285918490626052908184a082a0a25050a8
private theorem box17503_12_gram1199_checked : box17503_12_gram1199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1198_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1199_run (by decide +kernel)

private def box17503_12_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1198_right.bind (run row17503Orientation.signs 8 0xa092905292a1a981908121a0a920a285928591849084954354a1938184a082a0431053a851a890a8a2859184a3814381a081408184a082a0))).map Grid.toRows)
private def box17503_12_gram1200_run0 : Option (Grid 11) := box17503_12_gram1200_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1200_run0_eq : (box17503_12_gram1198_right.bind (run row17503Orientation.signs 8 0xa092905292a1a981908121a0a920a285928591849084954354a1938184a082a0431053a851a890a8a2859184a3814381a081408184a082a0)) = box17503_12_gram1200_run0 := by decide +kernel

private def box17503_12_gram1200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1200_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a981908121a0a920a285928591849084954354a1938184a082a0431053a851a890a8))).map Grid.toRows)
private def box17503_12_gram1200_run8 : Option (Grid 11) := box17503_12_gram1200_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1200_run8_eq : (box17503_12_gram1200_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a981908121a0a920a285928591849084954354a1938184a082a0431053a851a890a8)) = box17503_12_gram1200_run8 := by decide +kernel

private def box17503_12_gram1200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1200_run8.bind (run row17503Orientation.signs 8 0xa092905292a1a981908121a0a920a2859285918490849543))).map Grid.toRows)
private def box17503_12_gram1200_run16 : Option (Grid 11) := box17503_12_gram1200_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1200_run16_eq : (box17503_12_gram1200_run8.bind (run row17503Orientation.signs 8 0xa092905292a1a981908121a0a920a2859285918490849543)) = box17503_12_gram1200_run16 := by decide +kernel

private def box17503_12_gram1200_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1200_run16.bind (run row17503Orientation.signs 4 0xa092905292a1a981))).map Grid.toRows)
private def box17503_12_gram1200_run24 : Option (Grid 11) := box17503_12_gram1200_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1200_run24_eq : (box17503_12_gram1200_run16.bind (run row17503Orientation.signs 4 0xa092905292a1a981)) = box17503_12_gram1200_run24 := by decide +kernel

private theorem box17503_12_gram1200_run : box17503_12_gram1198_right.bind (run row17503Orientation.signs 28 0xa092905292a1a981908121a0a920a285928591849084954354a1938184a082a0431053a851a890a8a2859184a3814381a081408184a082a0) = box17503_12_gram1200_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa092905292a1a981908121a0a920a285928591849084954354a1938184a082a0431053a851a890a8a2859184a3814381a081408184a082a0 box17503_12_gram1200_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa092905292a1a981908121a0a920a285928591849084954354a1938184a082a0431053a851a890a8 box17503_12_gram1200_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa092905292a1a981908121a0a920a2859285918490849543 box17503_12_gram1200_run16_eq (box17503_12_gram1200_run24_eq)))

def box17503_12_gram1200 : Tree 11 := .close 28 0xa092905292a1a981908121a0a920a285928591849084954354a1938184a082a0431053a851a890a8a2859184a3814381a081408184a082a0
private theorem box17503_12_gram1200_checked : box17503_12_gram1200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1198_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1200_run (by decide +kernel)

def box17503_12_gram1198 : Tree 11 := .split 3 0xa25050a8a041 8 10 (-87961694398549) box17503_12_gram1199 box17503_12_gram1200
private theorem box17503_12_gram1198_checked : box17503_12_gram1198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1194_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1198_run box17503_12_gram1198_left_eq box17503_12_gram1198_right_eq box17503_12_gram1199_checked box17503_12_gram1200_checked

def box17503_12_gram1194 : Tree 11 := .split 8 0x904151a49184408184a0a08140818031 1 10 (162524551325042) box17503_12_gram1195 box17503_12_gram1198
private theorem box17503_12_gram1194_checked : box17503_12_gram1194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1192_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1194_run box17503_12_gram1194_left_eq box17503_12_gram1194_right_eq box17503_12_gram1195_checked box17503_12_gram1198_checked

def box17503_12_gram1192 : Tree 11 := .split 0 0x0 1 8 (79149352817838) box17503_12_gram1193 box17503_12_gram1194
private theorem box17503_12_gram1192_checked : box17503_12_gram1192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1191_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1192_run box17503_12_gram1192_left_eq box17503_12_gram1192_right_eq box17503_12_gram1193_checked box17503_12_gram1194_checked

private def box17503_12_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1191_right.bind (run row17503Orientation.signs 5 0x9041918484a040a1a081))).map Grid.toRows)
private def box17503_12_gram1201_run0 : Option (Grid 11) := box17503_12_gram1201_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1201_run0_eq : (box17503_12_gram1191_right.bind (run row17503Orientation.signs 5 0x9041918484a040a1a081)) = box17503_12_gram1201_run0 := by decide +kernel

private theorem box17503_12_gram1201_run : box17503_12_gram1191_right.bind (run row17503Orientation.signs 5 0x9041918484a040a1a081) = box17503_12_gram1201_run0 :=
  box17503_12_gram1201_run0_eq

private def box17503_12_gram1201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1201_run0 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram1201_left : Option (Grid 11) := box17503_12_gram1201_leftRows.map Grid.ofRows
private theorem box17503_12_gram1201_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1201_run0 0 0 1 8 (79149352817838) false = box17503_12_gram1201_left := by decide +kernel

private def box17503_12_gram1201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1201_run0 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram1201_right : Option (Grid 11) := box17503_12_gram1201_rightRows.map Grid.ofRows
private theorem box17503_12_gram1201_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1201_run0 0 0 1 8 (79149352817838) true = box17503_12_gram1201_right := by decide +kernel

private def box17503_12_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1201_left.bind (run row17503Orientation.signs 7 0x8041403184a043104381a0818041))).map Grid.toRows)
private def box17503_12_gram1202_run0 : Option (Grid 11) := box17503_12_gram1202_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1202_run0_eq : (box17503_12_gram1201_left.bind (run row17503Orientation.signs 7 0x8041403184a043104381a0818041)) = box17503_12_gram1202_run0 := by decide +kernel

private theorem box17503_12_gram1202_run : box17503_12_gram1201_left.bind (run row17503Orientation.signs 7 0x8041403184a043104381a0818041) = box17503_12_gram1202_run0 :=
  box17503_12_gram1202_run0_eq

def box17503_12_gram1202 : Tree 11 := .close 7 0x8041403184a043104381a0818041
private theorem box17503_12_gram1202_checked : box17503_12_gram1202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1201_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1202_run (by decide +kernel)

private def box17503_12_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1201_right.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298a2859285918493819081403184a082a042a095804310a2859184403184a082a0a250431050a84381a0818031))).map Grid.toRows)
private def box17503_12_gram1203_run0 : Option (Grid 11) := box17503_12_gram1203_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1203_run0_eq : (box17503_12_gram1201_right.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298a2859285918493819081403184a082a042a095804310a2859184403184a082a0a250431050a84381a0818031)) = box17503_12_gram1203_run0 := by decide +kernel

private def box17503_12_gram1203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1203_run0.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298a2859285918493819081403184a082a042a095804310a28591844031))).map Grid.toRows)
private def box17503_12_gram1203_run8 : Option (Grid 11) := box17503_12_gram1203_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1203_run8_eq : (box17503_12_gram1203_run0.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298a2859285918493819081403184a082a042a095804310a28591844031)) = box17503_12_gram1203_run8 := by decide +kernel

private def box17503_12_gram1203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1203_run8.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298a28592859184938190814031))).map Grid.toRows)
private def box17503_12_gram1203_run16 : Option (Grid 11) := box17503_12_gram1203_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1203_run16_eq : (box17503_12_gram1203_run8.bind (run row17503Orientation.signs 8 0x80949052923121a09580324043104298a28592859184938190814031)) = box17503_12_gram1203_run16 := by decide +kernel

private def box17503_12_gram1203_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1203_run16.bind (run row17503Orientation.signs 6 0x80949052923121a095803240))).map Grid.toRows)
private def box17503_12_gram1203_run24 : Option (Grid 11) := box17503_12_gram1203_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1203_run24_eq : (box17503_12_gram1203_run16.bind (run row17503Orientation.signs 6 0x80949052923121a095803240)) = box17503_12_gram1203_run24 := by decide +kernel

private theorem box17503_12_gram1203_run : box17503_12_gram1201_right.bind (run row17503Orientation.signs 30 0x80949052923121a09580324043104298a2859285918493819081403184a082a042a095804310a2859184403184a082a0a250431050a84381a0818031) = box17503_12_gram1203_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x80949052923121a09580324043104298a2859285918493819081403184a082a042a095804310a2859184403184a082a0a250431050a84381a0818031 box17503_12_gram1203_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x80949052923121a09580324043104298a2859285918493819081403184a082a042a095804310a28591844031 box17503_12_gram1203_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x80949052923121a09580324043104298a28592859184938190814031 box17503_12_gram1203_run16_eq (box17503_12_gram1203_run24_eq)))

def box17503_12_gram1203 : Tree 11 := .close 30 0x80949052923121a09580324043104298a2859285918493819081403184a082a042a095804310a2859184403184a082a0a250431050a84381a0818031
private theorem box17503_12_gram1203_checked : box17503_12_gram1203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1201_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1203_run (by decide +kernel)

def box17503_12_gram1201 : Tree 11 := .split 5 0x9041918484a040a1a081 1 8 (79149352817838) box17503_12_gram1202 box17503_12_gram1203
private theorem box17503_12_gram1201_checked : box17503_12_gram1201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1191_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1201_run box17503_12_gram1201_left_eq box17503_12_gram1201_right_eq box17503_12_gram1202_checked box17503_12_gram1203_checked

def box17503_12_gram1191 : Tree 11 := .split 1 0xa031 8 10 (-75534551577466) box17503_12_gram1192 box17503_12_gram1201
private theorem box17503_12_gram1191_checked : box17503_12_gram1191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1190_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1191_run box17503_12_gram1191_left_eq box17503_12_gram1191_right_eq box17503_12_gram1192_checked box17503_12_gram1201_checked

private def box17503_12_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1190_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box17503_12_gram1204_run0 : Option (Grid 11) := box17503_12_gram1204_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1204_run0_eq : (box17503_12_gram1190_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_12_gram1204_run0 := by decide +kernel

private theorem box17503_12_gram1204_run : box17503_12_gram1190_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_12_gram1204_run0 :=
  box17503_12_gram1204_run0_eq

private def box17503_12_gram1204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1204_run0 0 0 8 10 (-75534551577466) false).map Grid.toRows)
private def box17503_12_gram1204_left : Option (Grid 11) := box17503_12_gram1204_leftRows.map Grid.ofRows
private theorem box17503_12_gram1204_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1204_run0 0 0 8 10 (-75534551577466) false = box17503_12_gram1204_left := by decide +kernel

private def box17503_12_gram1204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1204_run0 0 0 8 10 (-75534551577466) true).map Grid.toRows)
private def box17503_12_gram1204_right : Option (Grid 11) := box17503_12_gram1204_rightRows.map Grid.ofRows
private theorem box17503_12_gram1204_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1204_run0 0 0 8 10 (-75534551577466) true = box17503_12_gram1204_right := by decide +kernel

private theorem box17503_12_gram1205_run : box17503_12_gram1204_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1204_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1204_left

private def box17503_12_gram1205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1204_left 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram1205_left : Option (Grid 11) := box17503_12_gram1205_leftRows.map Grid.ofRows
private theorem box17503_12_gram1205_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1204_left 0 0 1 8 (79149352817838) false = box17503_12_gram1205_left := by decide +kernel

private def box17503_12_gram1205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1204_left 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram1205_right : Option (Grid 11) := box17503_12_gram1205_rightRows.map Grid.ofRows
private theorem box17503_12_gram1205_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1204_left 0 0 1 8 (79149352817838) true = box17503_12_gram1205_right := by decide +kernel

private def box17503_12_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1205_left.bind (run row17503Orientation.signs 8 0x905292a09580a94090a4905292a09580a92092a3a94393819081a341a9804310a285918490818431403182a032a043109076a28590a4605297814381408184a082a0a980a250a31050a891a490a440a1a081708187318031))).map Grid.toRows)
private def box17503_12_gram1206_run0 : Option (Grid 11) := box17503_12_gram1206_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1206_run0_eq : (box17503_12_gram1205_left.bind (run row17503Orientation.signs 8 0x905292a09580a94090a4905292a09580a92092a3a94393819081a341a9804310a285918490818431403182a032a043109076a28590a4605297814381408184a082a0a980a250a31050a891a490a440a1a081708187318031)) = box17503_12_gram1206_run0 := by decide +kernel

private def box17503_12_gram1206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1206_run0.bind (run row17503Orientation.signs 8 0x905292a09580a94090a4905292a09580a92092a3a94393819081a341a9804310a285918490818431403182a032a043109076a28590a4605297814381408184a082a0a980a250a310))).map Grid.toRows)
private def box17503_12_gram1206_run8 : Option (Grid 11) := box17503_12_gram1206_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1206_run8_eq : (box17503_12_gram1206_run0.bind (run row17503Orientation.signs 8 0x905292a09580a94090a4905292a09580a92092a3a94393819081a341a9804310a285918490818431403182a032a043109076a28590a4605297814381408184a082a0a980a250a310)) = box17503_12_gram1206_run8 := by decide +kernel

private def box17503_12_gram1206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1206_run8.bind (run row17503Orientation.signs 8 0x905292a09580a94090a4905292a09580a92092a3a94393819081a341a9804310a285918490818431403182a032a043109076a28590a46052))).map Grid.toRows)
private def box17503_12_gram1206_run16 : Option (Grid 11) := box17503_12_gram1206_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1206_run16_eq : (box17503_12_gram1206_run8.bind (run row17503Orientation.signs 8 0x905292a09580a94090a4905292a09580a92092a3a94393819081a341a9804310a285918490818431403182a032a043109076a28590a46052)) = box17503_12_gram1206_run16 := by decide +kernel

private def box17503_12_gram1206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1206_run16.bind (run row17503Orientation.signs 8 0x905292a09580a94090a4905292a09580a92092a3a94393819081a341a9804310a285918490818431))).map Grid.toRows)
private def box17503_12_gram1206_run24 : Option (Grid 11) := box17503_12_gram1206_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1206_run24_eq : (box17503_12_gram1206_run16.bind (run row17503Orientation.signs 8 0x905292a09580a94090a4905292a09580a92092a3a94393819081a341a9804310a285918490818431)) = box17503_12_gram1206_run24 := by decide +kernel

private def box17503_12_gram1206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1206_run24.bind (run row17503Orientation.signs 8 0x905292a09580a94090a4905292a09580a92092a3a9439381))).map Grid.toRows)
private def box17503_12_gram1206_run32 : Option (Grid 11) := box17503_12_gram1206_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1206_run32_eq : (box17503_12_gram1206_run24.bind (run row17503Orientation.signs 8 0x905292a09580a94090a4905292a09580a92092a3a9439381)) = box17503_12_gram1206_run32 := by decide +kernel

private def box17503_12_gram1206_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1206_run32.bind (run row17503Orientation.signs 4 0x905292a09580a940))).map Grid.toRows)
private def box17503_12_gram1206_run40 : Option (Grid 11) := box17503_12_gram1206_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1206_run40_eq : (box17503_12_gram1206_run32.bind (run row17503Orientation.signs 4 0x905292a09580a940)) = box17503_12_gram1206_run40 := by decide +kernel

private theorem box17503_12_gram1206_run : box17503_12_gram1205_left.bind (run row17503Orientation.signs 44 0x905292a09580a94090a4905292a09580a92092a3a94393819081a341a9804310a285918490818431403182a032a043109076a28590a4605297814381408184a082a0a980a250a31050a891a490a440a1a081708187318031) = box17503_12_gram1206_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x905292a09580a94090a4905292a09580a92092a3a94393819081a341a9804310a285918490818431403182a032a043109076a28590a4605297814381408184a082a0a980a250a31050a891a490a440a1a081708187318031 box17503_12_gram1206_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x905292a09580a94090a4905292a09580a92092a3a94393819081a341a9804310a285918490818431403182a032a043109076a28590a4605297814381408184a082a0a980a250a310 box17503_12_gram1206_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x905292a09580a94090a4905292a09580a92092a3a94393819081a341a9804310a285918490818431403182a032a043109076a28590a46052 box17503_12_gram1206_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x905292a09580a94090a4905292a09580a92092a3a94393819081a341a9804310a285918490818431 box17503_12_gram1206_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a09580a94090a4905292a09580a92092a3a9439381 box17503_12_gram1206_run32_eq (box17503_12_gram1206_run40_eq)))))

def box17503_12_gram1206 : Tree 11 := .close 44 0x905292a09580a94090a4905292a09580a92092a3a94393819081a341a9804310a285918490818431403182a032a043109076a28590a4605297814381408184a082a0a980a250a31050a891a490a440a1a081708187318031
private theorem box17503_12_gram1206_checked : box17503_12_gram1206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1205_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1206_run (by decide +kernel)

private def box17503_12_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1205_right.bind (run row17503Orientation.signs 4 0x91a4a98191a48031))).map Grid.toRows)
private def box17503_12_gram1207_run0 : Option (Grid 11) := box17503_12_gram1207_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1207_run0_eq : (box17503_12_gram1205_right.bind (run row17503Orientation.signs 4 0x91a4a98191a48031)) = box17503_12_gram1207_run0 := by decide +kernel

private theorem box17503_12_gram1207_run : box17503_12_gram1205_right.bind (run row17503Orientation.signs 4 0x91a4a98191a48031) = box17503_12_gram1207_run0 :=
  box17503_12_gram1207_run0_eq

private def box17503_12_gram1207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1207_run0 0 0 1 10 (187378836967208) false).map Grid.toRows)
private def box17503_12_gram1207_left : Option (Grid 11) := box17503_12_gram1207_leftRows.map Grid.ofRows
private theorem box17503_12_gram1207_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1207_run0 0 0 1 10 (187378836967208) false = box17503_12_gram1207_left := by decide +kernel

private def box17503_12_gram1207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1207_run0 0 0 1 10 (187378836967208) true).map Grid.toRows)
private def box17503_12_gram1207_right : Option (Grid 11) := box17503_12_gram1207_rightRows.map Grid.ofRows
private theorem box17503_12_gram1207_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1207_run0 0 0 1 10 (187378836967208) true = box17503_12_gram1207_right := by decide +kernel

private def box17503_12_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1207_left.bind (run row17503Orientation.signs 8 0x908191a4a980908182a0a28591a482a0a980a2859081904182a0a25050a891a440a1a981a081))).map Grid.toRows)
private def box17503_12_gram1208_run0 : Option (Grid 11) := box17503_12_gram1208_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1208_run0_eq : (box17503_12_gram1207_left.bind (run row17503Orientation.signs 8 0x908191a4a980908182a0a28591a482a0a980a2859081904182a0a25050a891a440a1a981a081)) = box17503_12_gram1208_run0 := by decide +kernel

private def box17503_12_gram1208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1208_run0.bind (run row17503Orientation.signs 8 0x908191a4a980908182a0a28591a482a0a980a2859081))).map Grid.toRows)
private def box17503_12_gram1208_run8 : Option (Grid 11) := box17503_12_gram1208_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1208_run8_eq : (box17503_12_gram1208_run0.bind (run row17503Orientation.signs 8 0x908191a4a980908182a0a28591a482a0a980a2859081)) = box17503_12_gram1208_run8 := by decide +kernel

private def box17503_12_gram1208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1208_run8.bind (run row17503Orientation.signs 3 0x908191a4a980))).map Grid.toRows)
private def box17503_12_gram1208_run16 : Option (Grid 11) := box17503_12_gram1208_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1208_run16_eq : (box17503_12_gram1208_run8.bind (run row17503Orientation.signs 3 0x908191a4a980)) = box17503_12_gram1208_run16 := by decide +kernel

private theorem box17503_12_gram1208_run : box17503_12_gram1207_left.bind (run row17503Orientation.signs 19 0x908191a4a980908182a0a28591a482a0a980a2859081904182a0a25050a891a440a1a981a081) = box17503_12_gram1208_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x908191a4a980908182a0a28591a482a0a980a2859081904182a0a25050a891a440a1a981a081 box17503_12_gram1208_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x908191a4a980908182a0a28591a482a0a980a2859081 box17503_12_gram1208_run8_eq (box17503_12_gram1208_run16_eq))

private def box17503_12_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1208_run16 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1208_left : Option (Grid 11) := box17503_12_gram1208_leftRows.map Grid.ofRows
private theorem box17503_12_gram1208_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1208_run16 0 0 8 10 (-87961694398549) false = box17503_12_gram1208_left := by decide +kernel

private def box17503_12_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1208_run16 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1208_right : Option (Grid 11) := box17503_12_gram1208_rightRows.map Grid.ofRows
private theorem box17503_12_gram1208_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1208_run16 0 0 8 10 (-87961694398549) true = box17503_12_gram1208_right := by decide +kernel

private def box17503_12_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1208_left.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9419180a92091a4905292a1a9819081a92091a4906292a121a0a9809580a920a2859062605292a1908121a050a882a5a28591a4a980))).map Grid.toRows)
private def box17503_12_gram1209_run0 : Option (Grid 11) := box17503_12_gram1209_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1209_run0_eq : (box17503_12_gram1208_left.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9419180a92091a4905292a1a9819081a92091a4906292a121a0a9809580a920a2859062605292a1908121a050a882a5a28591a4a980)) = box17503_12_gram1209_run0 := by decide +kernel

private def box17503_12_gram1209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1209_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9419180a92091a4905292a1a9819081a92091a4906292a121a0a9809580a920a28590626052))).map Grid.toRows)
private def box17503_12_gram1209_run8 : Option (Grid 11) := box17503_12_gram1209_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1209_run8_eq : (box17503_12_gram1209_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9419180a92091a4905292a1a9819081a92091a4906292a121a0a9809580a920a28590626052)) = box17503_12_gram1209_run8 := by decide +kernel

private def box17503_12_gram1209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1209_run8.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9419180a92091a4905292a1a9819081a92091a49062))).map Grid.toRows)
private def box17503_12_gram1209_run16 : Option (Grid 11) := box17503_12_gram1209_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1209_run16_eq : (box17503_12_gram1209_run8.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9419180a92091a4905292a1a9819081a92091a49062)) = box17503_12_gram1209_run16 := by decide +kernel

private def box17503_12_gram1209_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1209_run16.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9419180a920))).map Grid.toRows)
private def box17503_12_gram1209_run24 : Option (Grid 11) := box17503_12_gram1209_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1209_run24_eq : (box17503_12_gram1209_run16.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9419180a920)) = box17503_12_gram1209_run24 := by decide +kernel

private theorem box17503_12_gram1209_run : box17503_12_gram1208_left.bind (run row17503Orientation.signs 32 0xa092905292a1a2919081a9419180a92091a4905292a1a9819081a92091a4906292a121a0a9809580a920a2859062605292a1908121a050a882a5a28591a4a980) = box17503_12_gram1209_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa092905292a1a2919081a9419180a92091a4905292a1a9819081a92091a4906292a121a0a9809580a920a2859062605292a1908121a050a882a5a28591a4a980 box17503_12_gram1209_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa092905292a1a2919081a9419180a92091a4905292a1a9819081a92091a4906292a121a0a9809580a920a28590626052 box17503_12_gram1209_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa092905292a1a2919081a9419180a92091a4905292a1a9819081a92091a49062 box17503_12_gram1209_run16_eq (box17503_12_gram1209_run24_eq)))

def box17503_12_gram1209 : Tree 11 := .close 32 0xa092905292a1a2919081a9419180a92091a4905292a1a9819081a92091a4906292a121a0a9809580a920a2859062605292a1908121a050a882a5a28591a4a980
private theorem box17503_12_gram1209_checked : box17503_12_gram1209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1208_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1209_run (by decide +kernel)

private def box17503_12_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1208_right.bind (run row17503Orientation.signs 8 0xa940a92090a4905292a1a920a2859285918490849062605292a1408184a082a021a0958050a8a081))).map Grid.toRows)
private def box17503_12_gram1210_run0 : Option (Grid 11) := box17503_12_gram1210_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1210_run0_eq : (box17503_12_gram1208_right.bind (run row17503Orientation.signs 8 0xa940a92090a4905292a1a920a2859285918490849062605292a1408184a082a021a0958050a8a081)) = box17503_12_gram1210_run0 := by decide +kernel

private def box17503_12_gram1210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1210_run0.bind (run row17503Orientation.signs 8 0xa940a92090a4905292a1a920a28592859184908490626052))).map Grid.toRows)
private def box17503_12_gram1210_run8 : Option (Grid 11) := box17503_12_gram1210_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1210_run8_eq : (box17503_12_gram1210_run0.bind (run row17503Orientation.signs 8 0xa940a92090a4905292a1a920a28592859184908490626052)) = box17503_12_gram1210_run8 := by decide +kernel

private def box17503_12_gram1210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1210_run8.bind (run row17503Orientation.signs 4 0xa940a92090a49052))).map Grid.toRows)
private def box17503_12_gram1210_run16 : Option (Grid 11) := box17503_12_gram1210_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1210_run16_eq : (box17503_12_gram1210_run8.bind (run row17503Orientation.signs 4 0xa940a92090a49052)) = box17503_12_gram1210_run16 := by decide +kernel

private theorem box17503_12_gram1210_run : box17503_12_gram1208_right.bind (run row17503Orientation.signs 20 0xa940a92090a4905292a1a920a2859285918490849062605292a1408184a082a021a0958050a8a081) = box17503_12_gram1210_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa940a92090a4905292a1a920a2859285918490849062605292a1408184a082a021a0958050a8a081 box17503_12_gram1210_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa940a92090a4905292a1a920a28592859184908490626052 box17503_12_gram1210_run8_eq (box17503_12_gram1210_run16_eq))

def box17503_12_gram1210 : Tree 11 := .close 20 0xa940a92090a4905292a1a920a2859285918490849062605292a1408184a082a021a0958050a8a081
private theorem box17503_12_gram1210_checked : box17503_12_gram1210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1208_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1210_run (by decide +kernel)

def box17503_12_gram1208 : Tree 11 := .split 19 0x908191a4a980908182a0a28591a482a0a980a2859081904182a0a25050a891a440a1a981a081 8 10 (-87961694398549) box17503_12_gram1209 box17503_12_gram1210
private theorem box17503_12_gram1208_checked : box17503_12_gram1208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1207_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1208_run box17503_12_gram1208_left_eq box17503_12_gram1208_right_eq box17503_12_gram1209_checked box17503_12_gram1210_checked

private def box17503_12_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1207_right.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a9806480a285908182a0a28591a46052a981904182a050a886a791a4718387a184a140a1a981a271a041a031))).map Grid.toRows)
private def box17503_12_gram1211_run0 : Option (Grid 11) := box17503_12_gram1211_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1211_run0_eq : (box17503_12_gram1207_right.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a9806480a285908182a0a28591a46052a981904182a050a886a791a4718387a184a140a1a981a271a041a031)) = box17503_12_gram1211_run0 := by decide +kernel

private def box17503_12_gram1211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1211_run0.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a9806480a285908182a0a28591a46052a981904182a050a886a791a4))).map Grid.toRows)
private def box17503_12_gram1211_run8 : Option (Grid 11) := box17503_12_gram1211_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1211_run8_eq : (box17503_12_gram1211_run0.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a9806480a285908182a0a28591a46052a981904182a050a886a791a4)) = box17503_12_gram1211_run8 := by decide +kernel

private def box17503_12_gram1211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1211_run8.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a9806480a285908182a0a285))).map Grid.toRows)
private def box17503_12_gram1211_run16 : Option (Grid 11) := box17503_12_gram1211_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1211_run16_eq : (box17503_12_gram1211_run8.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a9806480a285908182a0a285)) = box17503_12_gram1211_run16 := by decide +kernel

private def box17503_12_gram1211_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1211_run16.bind (run row17503Orientation.signs 2 0x91a4a980))).map Grid.toRows)
private def box17503_12_gram1211_run24 : Option (Grid 11) := box17503_12_gram1211_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1211_run24_eq : (box17503_12_gram1211_run16.bind (run row17503Orientation.signs 2 0x91a4a980)) = box17503_12_gram1211_run24 := by decide +kernel

private theorem box17503_12_gram1211_run : box17503_12_gram1207_right.bind (run row17503Orientation.signs 26 0x91a4a980908191a4a9806480a285908182a0a28591a46052a981904182a050a886a791a4718387a184a140a1a981a271a041a031) = box17503_12_gram1211_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x91a4a980908191a4a9806480a285908182a0a28591a46052a981904182a050a886a791a4718387a184a140a1a981a271a041a031 box17503_12_gram1211_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x91a4a980908191a4a9806480a285908182a0a28591a46052a981904182a050a886a791a4 box17503_12_gram1211_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x91a4a980908191a4a9806480a285908182a0a285 box17503_12_gram1211_run16_eq (box17503_12_gram1211_run24_eq)))

private def box17503_12_gram1211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1211_run24 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1211_left : Option (Grid 11) := box17503_12_gram1211_leftRows.map Grid.ofRows
private theorem box17503_12_gram1211_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1211_run24 0 0 8 10 (-87961694398549) false = box17503_12_gram1211_left := by decide +kernel

private def box17503_12_gram1211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1211_run24 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1211_right : Option (Grid 11) := box17503_12_gram1211_rightRows.map Grid.ofRows
private theorem box17503_12_gram1211_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1211_run24 0 0 8 10 (-87961694398549) true = box17503_12_gram1211_right := by decide +kernel

private def box17503_12_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1211_left.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042408184906480824032404310429692a39062605293814081a371927142a021a0a980648091a850a886a782a5a28591a4608492a3718387a184a19781a38193819081a980))).map Grid.toRows)
private def box17503_12_gram1212_run0 : Option (Grid 11) := box17503_12_gram1212_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1212_run0_eq : (box17503_12_gram1211_left.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042408184906480824032404310429692a39062605293814081a371927142a021a0a980648091a850a886a782a5a28591a4608492a3718387a184a19781a38193819081a980)) = box17503_12_gram1212_run0 := by decide +kernel

private def box17503_12_gram1212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1212_run0.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042408184906480824032404310429692a39062605293814081a371927142a021a0a980648091a850a886a782a5a28591a4608492a3))).map Grid.toRows)
private def box17503_12_gram1212_run8 : Option (Grid 11) := box17503_12_gram1212_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1212_run8_eq : (box17503_12_gram1212_run0.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042408184906480824032404310429692a39062605293814081a371927142a021a0a980648091a850a886a782a5a28591a4608492a3)) = box17503_12_gram1212_run8 := by decide +kernel

private def box17503_12_gram1212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1212_run8.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042408184906480824032404310429692a39062605293814081a371927142a021a0a9806480))).map Grid.toRows)
private def box17503_12_gram1212_run16 : Option (Grid 11) := box17503_12_gram1212_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1212_run16_eq : (box17503_12_gram1212_run8.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042408184906480824032404310429692a39062605293814081a371927142a021a0a9806480)) = box17503_12_gram1212_run16 := by decide +kernel

private def box17503_12_gram1212_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1212_run16.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042408184906480824032404310429692a390626052))).map Grid.toRows)
private def box17503_12_gram1212_run24 : Option (Grid 11) := box17503_12_gram1212_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1212_run24_eq : (box17503_12_gram1212_run16.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a042408184906480824032404310429692a390626052)) = box17503_12_gram1212_run24 := by decide +kernel

private def box17503_12_gram1212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1212_run24.bind (run row17503Orientation.signs 7 0xa2404296a28592a3a04240818490))).map Grid.toRows)
private def box17503_12_gram1212_run32 : Option (Grid 11) := box17503_12_gram1212_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1212_run32_eq : (box17503_12_gram1212_run24.bind (run row17503Orientation.signs 7 0xa2404296a28592a3a04240818490)) = box17503_12_gram1212_run32 := by decide +kernel

private theorem box17503_12_gram1212_run : box17503_12_gram1211_left.bind (run row17503Orientation.signs 39 0xa2404296a28592a3a042408184906480824032404310429692a39062605293814081a371927142a021a0a980648091a850a886a782a5a28591a4608492a3718387a184a19781a38193819081a980) = box17503_12_gram1212_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa2404296a28592a3a042408184906480824032404310429692a39062605293814081a371927142a021a0a980648091a850a886a782a5a28591a4608492a3718387a184a19781a38193819081a980 box17503_12_gram1212_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa2404296a28592a3a042408184906480824032404310429692a39062605293814081a371927142a021a0a980648091a850a886a782a5a28591a4608492a3 box17503_12_gram1212_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa2404296a28592a3a042408184906480824032404310429692a39062605293814081a371927142a021a0a9806480 box17503_12_gram1212_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa2404296a28592a3a042408184906480824032404310429692a390626052 box17503_12_gram1212_run24_eq (box17503_12_gram1212_run32_eq))))

def box17503_12_gram1212 : Tree 11 := .close 39 0xa2404296a28592a3a042408184906480824032404310429692a39062605293814081a371927142a021a0a980648091a850a886a782a5a28591a4608492a3718387a184a19781a38193819081a980
private theorem box17503_12_gram1212_checked : box17503_12_gram1212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1211_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1212_run (by decide +kernel)

private def box17503_12_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1211_right.bind (run row17503Orientation.signs 8 0xa14221a0a2404296a285928582a042a0958050a8a081))).map Grid.toRows)
private def box17503_12_gram1213_run0 : Option (Grid 11) := box17503_12_gram1213_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1213_run0_eq : (box17503_12_gram1211_right.bind (run row17503Orientation.signs 8 0xa14221a0a2404296a285928582a042a0958050a8a081)) = box17503_12_gram1213_run0 := by decide +kernel

private def box17503_12_gram1213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1213_run0.bind (run row17503Orientation.signs 3 0xa14221a0a240))).map Grid.toRows)
private def box17503_12_gram1213_run8 : Option (Grid 11) := box17503_12_gram1213_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1213_run8_eq : (box17503_12_gram1213_run0.bind (run row17503Orientation.signs 3 0xa14221a0a240)) = box17503_12_gram1213_run8 := by decide +kernel

private theorem box17503_12_gram1213_run : box17503_12_gram1211_right.bind (run row17503Orientation.signs 11 0xa14221a0a2404296a285928582a042a0958050a8a081) = box17503_12_gram1213_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa14221a0a2404296a285928582a042a0958050a8a081 box17503_12_gram1213_run0_eq (box17503_12_gram1213_run8_eq)

def box17503_12_gram1213 : Tree 11 := .close 11 0xa14221a0a2404296a285928582a042a0958050a8a081
private theorem box17503_12_gram1213_checked : box17503_12_gram1213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1211_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1213_run (by decide +kernel)

def box17503_12_gram1211 : Tree 11 := .split 26 0x91a4a980908191a4a9806480a285908182a0a28591a46052a981904182a050a886a791a4718387a184a140a1a981a271a041a031 8 10 (-87961694398549) box17503_12_gram1212 box17503_12_gram1213
private theorem box17503_12_gram1211_checked : box17503_12_gram1211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1207_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1211_run box17503_12_gram1211_left_eq box17503_12_gram1211_right_eq box17503_12_gram1212_checked box17503_12_gram1213_checked

def box17503_12_gram1207 : Tree 11 := .split 4 0x91a4a98191a48031 1 10 (187378836967208) box17503_12_gram1208 box17503_12_gram1211
private theorem box17503_12_gram1207_checked : box17503_12_gram1207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1205_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1207_run box17503_12_gram1207_left_eq box17503_12_gram1207_right_eq box17503_12_gram1208_checked box17503_12_gram1211_checked

def box17503_12_gram1205 : Tree 11 := .split 0 0x0 1 8 (79149352817838) box17503_12_gram1206 box17503_12_gram1207
private theorem box17503_12_gram1205_checked : box17503_12_gram1205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1204_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1205_run box17503_12_gram1205_left_eq box17503_12_gram1205_right_eq box17503_12_gram1206_checked box17503_12_gram1207_checked

private def box17503_12_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1204_right.bind (run row17503Orientation.signs 4 0x431084a140a1a081))).map Grid.toRows)
private def box17503_12_gram1214_run0 : Option (Grid 11) := box17503_12_gram1214_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1214_run0_eq : (box17503_12_gram1204_right.bind (run row17503Orientation.signs 4 0x431084a140a1a081)) = box17503_12_gram1214_run0 := by decide +kernel

private theorem box17503_12_gram1214_run : box17503_12_gram1204_right.bind (run row17503Orientation.signs 4 0x431084a140a1a081) = box17503_12_gram1214_run0 :=
  box17503_12_gram1214_run0_eq

private def box17503_12_gram1214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1214_run0 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram1214_left : Option (Grid 11) := box17503_12_gram1214_leftRows.map Grid.ofRows
private theorem box17503_12_gram1214_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1214_run0 0 0 1 8 (79149352817838) false = box17503_12_gram1214_left := by decide +kernel

private def box17503_12_gram1214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1214_run0 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram1214_right : Option (Grid 11) := box17503_12_gram1214_rightRows.map Grid.ofRows
private theorem box17503_12_gram1214_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1214_run0 0 0 1 8 (79149352817838) true = box17503_12_gram1214_right := by decide +kernel

private def box17503_12_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1214_left.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a2859384918490844381843184a082a0a250a310431050a890a4a081408184318031))).map Grid.toRows)
private def box17503_12_gram1215_run0 : Option (Grid 11) := box17503_12_gram1215_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1215_run0_eq : (box17503_12_gram1214_left.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a2859384918490844381843184a082a0a250a310431050a890a4a081408184318031)) = box17503_12_gram1215_run0 := by decide +kernel

private def box17503_12_gram1215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1215_run0.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a2859384918490844381843184a082a0a250))).map Grid.toRows)
private def box17503_12_gram1215_run8 : Option (Grid 11) := box17503_12_gram1215_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1215_run8_eq : (box17503_12_gram1215_run0.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a2859384918490844381843184a082a0a250)) = box17503_12_gram1215_run8 := by decide +kernel

private def box17503_12_gram1215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1215_run8.bind (run row17503Orientation.signs 7 0x90529081923132a021a09580a285))).map Grid.toRows)
private def box17503_12_gram1215_run16 : Option (Grid 11) := box17503_12_gram1215_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1215_run16_eq : (box17503_12_gram1215_run8.bind (run row17503Orientation.signs 7 0x90529081923132a021a09580a285)) = box17503_12_gram1215_run16 := by decide +kernel

private theorem box17503_12_gram1215_run : box17503_12_gram1214_left.bind (run row17503Orientation.signs 23 0x90529081923132a021a09580a2859384918490844381843184a082a0a250a310431050a890a4a081408184318031) = box17503_12_gram1215_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90529081923132a021a09580a2859384918490844381843184a082a0a250a310431050a890a4a081408184318031 box17503_12_gram1215_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90529081923132a021a09580a2859384918490844381843184a082a0a250 box17503_12_gram1215_run8_eq (box17503_12_gram1215_run16_eq))

def box17503_12_gram1215 : Tree 11 := .close 23 0x90529081923132a021a09580a2859384918490844381843184a082a0a250a310431050a890a4a081408184318031
private theorem box17503_12_gram1215_checked : box17503_12_gram1215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1214_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1215_run (by decide +kernel)

private def box17503_12_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1214_right.bind (run row17503Orientation.signs 8 0x9184843140314310a2859041403182a04310a28591844381408184a082a0a0818031))).map Grid.toRows)
private def box17503_12_gram1216_run0 : Option (Grid 11) := box17503_12_gram1216_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1216_run0_eq : (box17503_12_gram1214_right.bind (run row17503Orientation.signs 8 0x9184843140314310a2859041403182a04310a28591844381408184a082a0a0818031)) = box17503_12_gram1216_run0 := by decide +kernel

private def box17503_12_gram1216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1216_run0.bind (run row17503Orientation.signs 8 0x9184843140314310a2859041403182a04310))).map Grid.toRows)
private def box17503_12_gram1216_run8 : Option (Grid 11) := box17503_12_gram1216_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1216_run8_eq : (box17503_12_gram1216_run0.bind (run row17503Orientation.signs 8 0x9184843140314310a2859041403182a04310)) = box17503_12_gram1216_run8 := by decide +kernel

private def box17503_12_gram1216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1216_run8.bind (run row17503Orientation.signs 1 0x9184))).map Grid.toRows)
private def box17503_12_gram1216_run16 : Option (Grid 11) := box17503_12_gram1216_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1216_run16_eq : (box17503_12_gram1216_run8.bind (run row17503Orientation.signs 1 0x9184)) = box17503_12_gram1216_run16 := by decide +kernel

private theorem box17503_12_gram1216_run : box17503_12_gram1214_right.bind (run row17503Orientation.signs 17 0x9184843140314310a2859041403182a04310a28591844381408184a082a0a0818031) = box17503_12_gram1216_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9184843140314310a2859041403182a04310a28591844381408184a082a0a0818031 box17503_12_gram1216_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9184843140314310a2859041403182a04310 box17503_12_gram1216_run8_eq (box17503_12_gram1216_run16_eq))

private def box17503_12_gram1216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1216_run16 0 0 1 10 (187378836967208) false).map Grid.toRows)
private def box17503_12_gram1216_left : Option (Grid 11) := box17503_12_gram1216_leftRows.map Grid.ofRows
private theorem box17503_12_gram1216_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1216_run16 0 0 1 10 (187378836967208) false = box17503_12_gram1216_left := by decide +kernel

private def box17503_12_gram1216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1216_run16 0 0 1 10 (187378836967208) true).map Grid.toRows)
private def box17503_12_gram1216_right : Option (Grid 11) := box17503_12_gram1216_rightRows.map Grid.ofRows
private theorem box17503_12_gram1216_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1216_run16 0 0 1 10 (187378836967208) true = box17503_12_gram1216_right := by decide +kernel

private def box17503_12_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1216_left.bind (run row17503Orientation.signs 8 0xa298a285829492a3a943938142a0a98032404298a28592859184438184a082a042a09580a310431050a840a1a0819081))).map Grid.toRows)
private def box17503_12_gram1217_run0 : Option (Grid 11) := box17503_12_gram1217_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1217_run0_eq : (box17503_12_gram1216_left.bind (run row17503Orientation.signs 8 0xa298a285829492a3a943938142a0a98032404298a28592859184438184a082a042a09580a310431050a840a1a0819081)) = box17503_12_gram1217_run0 := by decide +kernel

private def box17503_12_gram1217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1217_run0.bind (run row17503Orientation.signs 8 0xa298a285829492a3a943938142a0a98032404298a28592859184438184a082a0))).map Grid.toRows)
private def box17503_12_gram1217_run8 : Option (Grid 11) := box17503_12_gram1217_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1217_run8_eq : (box17503_12_gram1217_run0.bind (run row17503Orientation.signs 8 0xa298a285829492a3a943938142a0a98032404298a28592859184438184a082a0)) = box17503_12_gram1217_run8 := by decide +kernel

private def box17503_12_gram1217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1217_run8.bind (run row17503Orientation.signs 8 0xa298a285829492a3a943938142a0a980))).map Grid.toRows)
private def box17503_12_gram1217_run16 : Option (Grid 11) := box17503_12_gram1217_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1217_run16_eq : (box17503_12_gram1217_run8.bind (run row17503Orientation.signs 8 0xa298a285829492a3a943938142a0a980)) = box17503_12_gram1217_run16 := by decide +kernel

private theorem box17503_12_gram1217_run : box17503_12_gram1216_left.bind (run row17503Orientation.signs 24 0xa298a285829492a3a943938142a0a98032404298a28592859184438184a082a042a09580a310431050a840a1a0819081) = box17503_12_gram1217_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa298a285829492a3a943938142a0a98032404298a28592859184438184a082a042a09580a310431050a840a1a0819081 box17503_12_gram1217_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa298a285829492a3a943938142a0a98032404298a28592859184438184a082a0 box17503_12_gram1217_run8_eq (box17503_12_gram1217_run16_eq))

def box17503_12_gram1217 : Tree 11 := .close 24 0xa298a285829492a3a943938142a0a98032404298a28592859184438184a082a042a09580a310431050a840a1a0819081
private theorem box17503_12_gram1217_checked : box17503_12_gram1217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1216_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1217_run (by decide +kernel)

private def box17503_12_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1216_right.bind (run row17503Orientation.signs 8 0x809490a2905295a392a3a94393a853a8a285a9439381438184a082a032a0a980a310431050a8918440a19081a04184314310))).map Grid.toRows)
private def box17503_12_gram1218_run0 : Option (Grid 11) := box17503_12_gram1218_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1218_run0_eq : (box17503_12_gram1216_right.bind (run row17503Orientation.signs 8 0x809490a2905295a392a3a94393a853a8a285a9439381438184a082a032a0a980a310431050a8918440a19081a04184314310)) = box17503_12_gram1218_run0 := by decide +kernel

private def box17503_12_gram1218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1218_run0.bind (run row17503Orientation.signs 8 0x809490a2905295a392a3a94393a853a8a285a9439381438184a082a032a0a980a310))).map Grid.toRows)
private def box17503_12_gram1218_run8 : Option (Grid 11) := box17503_12_gram1218_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1218_run8_eq : (box17503_12_gram1218_run0.bind (run row17503Orientation.signs 8 0x809490a2905295a392a3a94393a853a8a285a9439381438184a082a032a0a980a310)) = box17503_12_gram1218_run8 := by decide +kernel

private def box17503_12_gram1218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1218_run8.bind (run row17503Orientation.signs 8 0x809490a2905295a392a3a94393a853a8a285))).map Grid.toRows)
private def box17503_12_gram1218_run16 : Option (Grid 11) := box17503_12_gram1218_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1218_run16_eq : (box17503_12_gram1218_run8.bind (run row17503Orientation.signs 8 0x809490a2905295a392a3a94393a853a8a285)) = box17503_12_gram1218_run16 := by decide +kernel

private def box17503_12_gram1218_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1218_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_12_gram1218_run24 : Option (Grid 11) := box17503_12_gram1218_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1218_run24_eq : (box17503_12_gram1218_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_12_gram1218_run24 := by decide +kernel

private theorem box17503_12_gram1218_run : box17503_12_gram1216_right.bind (run row17503Orientation.signs 25 0x809490a2905295a392a3a94393a853a8a285a9439381438184a082a032a0a980a310431050a8918440a19081a04184314310) = box17503_12_gram1218_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490a2905295a392a3a94393a853a8a285a9439381438184a082a032a0a980a310431050a8918440a19081a04184314310 box17503_12_gram1218_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2905295a392a3a94393a853a8a285a9439381438184a082a032a0a980a310 box17503_12_gram1218_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905295a392a3a94393a853a8a285 box17503_12_gram1218_run16_eq (box17503_12_gram1218_run24_eq)))

def box17503_12_gram1218 : Tree 11 := .close 25 0x809490a2905295a392a3a94393a853a8a285a9439381438184a082a032a0a980a310431050a8918440a19081a04184314310
private theorem box17503_12_gram1218_checked : box17503_12_gram1218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1216_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1218_run (by decide +kernel)

def box17503_12_gram1216 : Tree 11 := .split 17 0x9184843140314310a2859041403182a04310a28591844381408184a082a0a0818031 1 10 (187378836967208) box17503_12_gram1217 box17503_12_gram1218
private theorem box17503_12_gram1216_checked : box17503_12_gram1216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1214_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1216_run box17503_12_gram1216_left_eq box17503_12_gram1216_right_eq box17503_12_gram1217_checked box17503_12_gram1218_checked

def box17503_12_gram1214 : Tree 11 := .split 4 0x431084a140a1a081 1 8 (79149352817838) box17503_12_gram1215 box17503_12_gram1216
private theorem box17503_12_gram1214_checked : box17503_12_gram1214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1204_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1214_run box17503_12_gram1214_left_eq box17503_12_gram1214_right_eq box17503_12_gram1215_checked box17503_12_gram1216_checked

def box17503_12_gram1204 : Tree 11 := .split 2 0xa041a031 8 10 (-75534551577466) box17503_12_gram1205 box17503_12_gram1214
private theorem box17503_12_gram1204_checked : box17503_12_gram1204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1190_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1204_run box17503_12_gram1204_left_eq box17503_12_gram1204_right_eq box17503_12_gram1205_checked box17503_12_gram1214_checked

def box17503_12_gram1190 : Tree 11 := .split 1 0x8031 1 10 (174951694146125) box17503_12_gram1191 box17503_12_gram1204
private theorem box17503_12_gram1190_checked : box17503_12_gram1190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1186_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1190_run box17503_12_gram1190_left_eq box17503_12_gram1190_right_eq box17503_12_gram1191_checked box17503_12_gram1204_checked

def box17503_12_gram1186 : Tree 11 := .split 0 0x0 1 8 (55018027423748) box17503_12_gram1187 box17503_12_gram1190
private theorem box17503_12_gram1186_checked : box17503_12_gram1186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1185_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1186_run box17503_12_gram1186_left_eq box17503_12_gram1186_right_eq box17503_12_gram1187_checked box17503_12_gram1190_checked

private theorem box17503_12_gram1219_run : box17503_12_gram1185_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1185_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1185_right

private def box17503_12_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1185_right 0 0 1 8 (55018027423748) false).map Grid.toRows)
private def box17503_12_gram1219_left : Option (Grid 11) := box17503_12_gram1219_leftRows.map Grid.ofRows
private theorem box17503_12_gram1219_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1185_right 0 0 1 8 (55018027423748) false = box17503_12_gram1219_left := by decide +kernel

private def box17503_12_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1185_right 0 0 1 8 (55018027423748) true).map Grid.toRows)
private def box17503_12_gram1219_right : Option (Grid 11) := box17503_12_gram1219_rightRows.map Grid.ofRows
private theorem box17503_12_gram1219_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1185_right 0 0 1 8 (55018027423748) true = box17503_12_gram1219_right := by decide +kernel

private def box17503_12_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1219_left.bind (run row17503Orientation.signs 7 0x8041403184a043a040a1a381a081))).map Grid.toRows)
private def box17503_12_gram1220_run0 : Option (Grid 11) := box17503_12_gram1220_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1220_run0_eq : (box17503_12_gram1219_left.bind (run row17503Orientation.signs 7 0x8041403184a043a040a1a381a081)) = box17503_12_gram1220_run0 := by decide +kernel

private theorem box17503_12_gram1220_run : box17503_12_gram1219_left.bind (run row17503Orientation.signs 7 0x8041403184a043a040a1a381a081) = box17503_12_gram1220_run0 :=
  box17503_12_gram1220_run0_eq

def box17503_12_gram1220 : Tree 11 := .close 7 0x8041403184a043a040a1a381a081
private theorem box17503_12_gram1220_checked : box17503_12_gram1220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1219_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1220_run (by decide +kernel)

private def box17503_12_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1219_right.bind (run row17503Orientation.signs 8 0x4031438184a0431040314310438184a040a1a081a0838031))).map Grid.toRows)
private def box17503_12_gram1221_run0 : Option (Grid 11) := box17503_12_gram1221_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1221_run0_eq : (box17503_12_gram1219_right.bind (run row17503Orientation.signs 8 0x4031438184a0431040314310438184a040a1a081a0838031)) = box17503_12_gram1221_run0 := by decide +kernel

private def box17503_12_gram1221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1221_run0.bind (run row17503Orientation.signs 4 0x4031438184a04310))).map Grid.toRows)
private def box17503_12_gram1221_run8 : Option (Grid 11) := box17503_12_gram1221_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1221_run8_eq : (box17503_12_gram1221_run0.bind (run row17503Orientation.signs 4 0x4031438184a04310)) = box17503_12_gram1221_run8 := by decide +kernel

private theorem box17503_12_gram1221_run : box17503_12_gram1219_right.bind (run row17503Orientation.signs 12 0x4031438184a0431040314310438184a040a1a081a0838031) = box17503_12_gram1221_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x4031438184a0431040314310438184a040a1a081a0838031 box17503_12_gram1221_run0_eq (box17503_12_gram1221_run8_eq)

private def box17503_12_gram1221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1221_run8 0 0 1 10 (174951694146125) false).map Grid.toRows)
private def box17503_12_gram1221_left : Option (Grid 11) := box17503_12_gram1221_leftRows.map Grid.ofRows
private theorem box17503_12_gram1221_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1221_run8 0 0 1 10 (174951694146125) false = box17503_12_gram1221_left := by decide +kernel

private def box17503_12_gram1221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1221_run8 0 0 1 10 (174951694146125) true).map Grid.toRows)
private def box17503_12_gram1221_right : Option (Grid 11) := box17503_12_gram1221_rightRows.map Grid.ofRows
private theorem box17503_12_gram1221_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1221_run8 0 0 1 10 (174951694146125) true = box17503_12_gram1221_right := by decide +kernel

private def box17503_12_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1221_left.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a380a180a25021304310321050a89384918490844381a081a041804184319031403184a081a021a0a180a84021304310321093844381a08180418431403184a081a021a04310a08140314310))).map Grid.toRows)
private def box17503_12_gram1222_run0 : Option (Grid 11) := box17503_12_gram1222_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1222_run0_eq : (box17503_12_gram1221_left.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a380a180a25021304310321050a89384918490844381a081a041804184319031403184a081a021a0a180a84021304310321093844381a08180418431403184a081a021a04310a08140314310)) = box17503_12_gram1222_run0 := by decide +kernel

private def box17503_12_gram1222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1222_run0.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a380a180a25021304310321050a89384918490844381a081a041804184319031403184a081a021a0a180a84021304310321093844381a08180418431))).map Grid.toRows)
private def box17503_12_gram1222_run8 : Option (Grid 11) := box17503_12_gram1222_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1222_run8_eq : (box17503_12_gram1222_run0.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a380a180a25021304310321050a89384918490844381a081a041804184319031403184a081a021a0a180a84021304310321093844381a08180418431)) = box17503_12_gram1222_run8 := by decide +kernel

private def box17503_12_gram1222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1222_run8.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a380a180a25021304310321050a89384918490844381a081a041804184319031403184a081a021a0a180a840))).map Grid.toRows)
private def box17503_12_gram1222_run16 : Option (Grid 11) := box17503_12_gram1222_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1222_run16_eq : (box17503_12_gram1222_run8.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a380a180a25021304310321050a89384918490844381a081a041804184319031403184a081a021a0a180a840)) = box17503_12_gram1222_run16 := by decide +kernel

private def box17503_12_gram1222_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1222_run16.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a380a180a25021304310321050a89384918490844381a081a0418041))).map Grid.toRows)
private def box17503_12_gram1222_run24 : Option (Grid 11) := box17503_12_gram1222_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1222_run24_eq : (box17503_12_gram1222_run16.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a380a180a25021304310321050a89384918490844381a081a0418041)) = box17503_12_gram1222_run24 := by decide +kernel

private def box17503_12_gram1222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1222_run24.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a380a180a250213043103210))).map Grid.toRows)
private def box17503_12_gram1222_run32 : Option (Grid 11) := box17503_12_gram1222_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1222_run32_eq : (box17503_12_gram1222_run24.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a380a180a250213043103210)) = box17503_12_gram1222_run32 := by decide +kernel

private def box17503_12_gram1222_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1222_run32.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a0))).map Grid.toRows)
private def box17503_12_gram1222_run40 : Option (Grid 11) := box17503_12_gram1222_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1222_run40_eq : (box17503_12_gram1222_run32.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a0)) = box17503_12_gram1222_run40 := by decide +kernel

private theorem box17503_12_gram1222_run : box17503_12_gram1221_left.bind (run row17503Orientation.signs 48 0x90849052804184319231403184a032a021a09580a380a180a25021304310321050a89384918490844381a081a041804184319031403184a081a021a0a180a84021304310321093844381a08180418431403184a081a021a04310a08140314310) = box17503_12_gram1222_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x90849052804184319231403184a032a021a09580a380a180a25021304310321050a89384918490844381a081a041804184319031403184a081a021a0a180a84021304310321093844381a08180418431403184a081a021a04310a08140314310 box17503_12_gram1222_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x90849052804184319231403184a032a021a09580a380a180a25021304310321050a89384918490844381a081a041804184319031403184a081a021a0a180a84021304310321093844381a08180418431 box17503_12_gram1222_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x90849052804184319231403184a032a021a09580a380a180a25021304310321050a89384918490844381a081a041804184319031403184a081a021a0a180a840 box17503_12_gram1222_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x90849052804184319231403184a032a021a09580a380a180a25021304310321050a89384918490844381a081a0418041 box17503_12_gram1222_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x90849052804184319231403184a032a021a09580a380a180a250213043103210 box17503_12_gram1222_run32_eq (box17503_12_gram1222_run40_eq)))))

def box17503_12_gram1222 : Tree 11 := .close 48 0x90849052804184319231403184a032a021a09580a380a180a25021304310321050a89384918490844381a081a041804184319031403184a081a021a0a180a84021304310321093844381a08180418431403184a081a021a04310a08140314310
private theorem box17503_12_gram1222_checked : box17503_12_gram1222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1221_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1222_run (by decide +kernel)

private def box17503_12_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1221_right.bind (run row17503Orientation.signs 8 0x43818041403184a0431043818041403184a0431043818041403184a043104031431093844381a9418041403184a09184438180418431403184a04310a04140314310))).map Grid.toRows)
private def box17503_12_gram1223_run0 : Option (Grid 11) := box17503_12_gram1223_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1223_run0_eq : (box17503_12_gram1221_right.bind (run row17503Orientation.signs 8 0x43818041403184a0431043818041403184a0431043818041403184a043104031431093844381a9418041403184a09184438180418431403184a04310a04140314310)) = box17503_12_gram1223_run0 := by decide +kernel

private def box17503_12_gram1223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1223_run0.bind (run row17503Orientation.signs 8 0x43818041403184a0431043818041403184a0431043818041403184a043104031431093844381a9418041403184a091844381))).map Grid.toRows)
private def box17503_12_gram1223_run8 : Option (Grid 11) := box17503_12_gram1223_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1223_run8_eq : (box17503_12_gram1223_run0.bind (run row17503Orientation.signs 8 0x43818041403184a0431043818041403184a0431043818041403184a043104031431093844381a9418041403184a091844381)) = box17503_12_gram1223_run8 := by decide +kernel

private def box17503_12_gram1223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1223_run8.bind (run row17503Orientation.signs 8 0x43818041403184a0431043818041403184a0431043818041403184a0431040314310))).map Grid.toRows)
private def box17503_12_gram1223_run16 : Option (Grid 11) := box17503_12_gram1223_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1223_run16_eq : (box17503_12_gram1223_run8.bind (run row17503Orientation.signs 8 0x43818041403184a0431043818041403184a0431043818041403184a0431040314310)) = box17503_12_gram1223_run16 := by decide +kernel

private def box17503_12_gram1223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1223_run16.bind (run row17503Orientation.signs 8 0x43818041403184a0431043818041403184a0))).map Grid.toRows)
private def box17503_12_gram1223_run24 : Option (Grid 11) := box17503_12_gram1223_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1223_run24_eq : (box17503_12_gram1223_run16.bind (run row17503Orientation.signs 8 0x43818041403184a0431043818041403184a0)) = box17503_12_gram1223_run24 := by decide +kernel

private def box17503_12_gram1223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1223_run24.bind (run row17503Orientation.signs 1 0x4381))).map Grid.toRows)
private def box17503_12_gram1223_run32 : Option (Grid 11) := box17503_12_gram1223_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1223_run32_eq : (box17503_12_gram1223_run24.bind (run row17503Orientation.signs 1 0x4381)) = box17503_12_gram1223_run32 := by decide +kernel

private theorem box17503_12_gram1223_run : box17503_12_gram1221_right.bind (run row17503Orientation.signs 33 0x43818041403184a0431043818041403184a0431043818041403184a043104031431093844381a9418041403184a09184438180418431403184a04310a04140314310) = box17503_12_gram1223_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x43818041403184a0431043818041403184a0431043818041403184a043104031431093844381a9418041403184a09184438180418431403184a04310a04140314310 box17503_12_gram1223_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x43818041403184a0431043818041403184a0431043818041403184a043104031431093844381a9418041403184a091844381 box17503_12_gram1223_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x43818041403184a0431043818041403184a0431043818041403184a0431040314310 box17503_12_gram1223_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x43818041403184a0431043818041403184a0 box17503_12_gram1223_run24_eq (box17503_12_gram1223_run32_eq))))

private def box17503_12_gram1223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1223_run32 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram1223_left : Option (Grid 11) := box17503_12_gram1223_leftRows.map Grid.ofRows
private theorem box17503_12_gram1223_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1223_run32 0 0 1 8 (79149352817838) false = box17503_12_gram1223_left := by decide +kernel

private def box17503_12_gram1223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1223_run32 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram1223_right : Option (Grid 11) := box17503_12_gram1223_rightRows.map Grid.ofRows
private theorem box17503_12_gram1223_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1223_run32 0 0 1 8 (79149352817838) true = box17503_12_gram1223_right := by decide +kernel

private def box17503_12_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1223_left.bind (run row17503Orientation.signs 3 0xa084a0818431))).map Grid.toRows)
private def box17503_12_gram1224_run0 : Option (Grid 11) := box17503_12_gram1224_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1224_run0_eq : (box17503_12_gram1223_left.bind (run row17503Orientation.signs 3 0xa084a0818431)) = box17503_12_gram1224_run0 := by decide +kernel

private theorem box17503_12_gram1224_run : box17503_12_gram1223_left.bind (run row17503Orientation.signs 3 0xa084a0818431) = box17503_12_gram1224_run0 :=
  box17503_12_gram1224_run0_eq

def box17503_12_gram1224 : Tree 11 := .close 3 0xa084a0818431
private theorem box17503_12_gram1224_checked : box17503_12_gram1224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1223_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1224_run (by decide +kernel)

private def box17503_12_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1223_right.bind (run row17503Orientation.signs 8 0x93212180213082103210219882a59184a293a943a3418431923182a032a0a840431093a8a2859184a943a3418431403182a0a840431093a8a285a9434381a3418431403184a082a0a84043104381a08184318031403184a04310))).map Grid.toRows)
private def box17503_12_gram1225_run0 : Option (Grid 11) := box17503_12_gram1225_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1225_run0_eq : (box17503_12_gram1223_right.bind (run row17503Orientation.signs 8 0x93212180213082103210219882a59184a293a943a3418431923182a032a0a840431093a8a2859184a943a3418431403182a0a840431093a8a285a9434381a3418431403184a082a0a84043104381a08184318031403184a04310)) = box17503_12_gram1225_run0 := by decide +kernel

private def box17503_12_gram1225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1225_run0.bind (run row17503Orientation.signs 8 0x93212180213082103210219882a59184a293a943a3418431923182a032a0a840431093a8a2859184a943a3418431403182a0a840431093a8a285a9434381a3418431403184a082a0a840))).map Grid.toRows)
private def box17503_12_gram1225_run8 : Option (Grid 11) := box17503_12_gram1225_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1225_run8_eq : (box17503_12_gram1225_run0.bind (run row17503Orientation.signs 8 0x93212180213082103210219882a59184a293a943a3418431923182a032a0a840431093a8a2859184a943a3418431403182a0a840431093a8a285a9434381a3418431403184a082a0a840)) = box17503_12_gram1225_run8 := by decide +kernel

private def box17503_12_gram1225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1225_run8.bind (run row17503Orientation.signs 8 0x93212180213082103210219882a59184a293a943a3418431923182a032a0a840431093a8a2859184a943a3418431403182a0a840431093a8a285))).map Grid.toRows)
private def box17503_12_gram1225_run16 : Option (Grid 11) := box17503_12_gram1225_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1225_run16_eq : (box17503_12_gram1225_run8.bind (run row17503Orientation.signs 8 0x93212180213082103210219882a59184a293a943a3418431923182a032a0a840431093a8a2859184a943a3418431403182a0a840431093a8a285)) = box17503_12_gram1225_run16 := by decide +kernel

private def box17503_12_gram1225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1225_run16.bind (run row17503Orientation.signs 8 0x93212180213082103210219882a59184a293a943a3418431923182a032a0a840431093a8a2859184a943))).map Grid.toRows)
private def box17503_12_gram1225_run24 : Option (Grid 11) := box17503_12_gram1225_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1225_run24_eq : (box17503_12_gram1225_run16.bind (run row17503Orientation.signs 8 0x93212180213082103210219882a59184a293a943a3418431923182a032a0a840431093a8a2859184a943)) = box17503_12_gram1225_run24 := by decide +kernel

private def box17503_12_gram1225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1225_run24.bind (run row17503Orientation.signs 8 0x93212180213082103210219882a59184a293a943a34184319231))).map Grid.toRows)
private def box17503_12_gram1225_run32 : Option (Grid 11) := box17503_12_gram1225_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1225_run32_eq : (box17503_12_gram1225_run24.bind (run row17503Orientation.signs 8 0x93212180213082103210219882a59184a293a943a34184319231)) = box17503_12_gram1225_run32 := by decide +kernel

private def box17503_12_gram1225_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1225_run32.bind (run row17503Orientation.signs 5 0x93212180213082103210))).map Grid.toRows)
private def box17503_12_gram1225_run40 : Option (Grid 11) := box17503_12_gram1225_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1225_run40_eq : (box17503_12_gram1225_run32.bind (run row17503Orientation.signs 5 0x93212180213082103210)) = box17503_12_gram1225_run40 := by decide +kernel

private theorem box17503_12_gram1225_run : box17503_12_gram1223_right.bind (run row17503Orientation.signs 45 0x93212180213082103210219882a59184a293a943a3418431923182a032a0a840431093a8a2859184a943a3418431403182a0a840431093a8a285a9434381a3418431403184a082a0a84043104381a08184318031403184a04310) = box17503_12_gram1225_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x93212180213082103210219882a59184a293a943a3418431923182a032a0a840431093a8a2859184a943a3418431403182a0a840431093a8a285a9434381a3418431403184a082a0a84043104381a08184318031403184a04310 box17503_12_gram1225_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x93212180213082103210219882a59184a293a943a3418431923182a032a0a840431093a8a2859184a943a3418431403182a0a840431093a8a285a9434381a3418431403184a082a0a840 box17503_12_gram1225_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x93212180213082103210219882a59184a293a943a3418431923182a032a0a840431093a8a2859184a943a3418431403182a0a840431093a8a285 box17503_12_gram1225_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x93212180213082103210219882a59184a293a943a3418431923182a032a0a840431093a8a2859184a943 box17503_12_gram1225_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x93212180213082103210219882a59184a293a943a34184319231 box17503_12_gram1225_run32_eq (box17503_12_gram1225_run40_eq)))))

def box17503_12_gram1225 : Tree 11 := .close 45 0x93212180213082103210219882a59184a293a943a3418431923182a032a0a840431093a8a2859184a943a3418431403182a0a840431093a8a285a9434381a3418431403184a082a0a84043104381a08184318031403184a04310
private theorem box17503_12_gram1225_checked : box17503_12_gram1225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1223_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1225_run (by decide +kernel)

def box17503_12_gram1223 : Tree 11 := .split 33 0x43818041403184a0431043818041403184a0431043818041403184a043104031431093844381a9418041403184a09184438180418431403184a04310a04140314310 1 8 (79149352817838) box17503_12_gram1224 box17503_12_gram1225
private theorem box17503_12_gram1223_checked : box17503_12_gram1223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1221_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1223_run box17503_12_gram1223_left_eq box17503_12_gram1223_right_eq box17503_12_gram1224_checked box17503_12_gram1225_checked

def box17503_12_gram1221 : Tree 11 := .split 12 0x4031438184a0431040314310438184a040a1a081a0838031 1 10 (174951694146125) box17503_12_gram1222 box17503_12_gram1223
private theorem box17503_12_gram1221_checked : box17503_12_gram1221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1219_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1221_run box17503_12_gram1221_left_eq box17503_12_gram1221_right_eq box17503_12_gram1222_checked box17503_12_gram1223_checked

def box17503_12_gram1219 : Tree 11 := .split 0 0x0 1 8 (55018027423748) box17503_12_gram1220 box17503_12_gram1221
private theorem box17503_12_gram1219_checked : box17503_12_gram1219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1185_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1219_run box17503_12_gram1219_left_eq box17503_12_gram1219_right_eq box17503_12_gram1220_checked box17503_12_gram1221_checked

def box17503_12_gram1185 : Tree 11 := .split 1 0xa041 8 10 (-50680265935301) box17503_12_gram1186 box17503_12_gram1219
theorem box17503_12_gram1185_checked : box17503_12_gram1185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1161_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1185_run box17503_12_gram1185_left_eq box17503_12_gram1185_right_eq box17503_12_gram1186_checked box17503_12_gram1219_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
