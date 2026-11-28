module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_22_gram1183_run : box27686_22_gram1182_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1182_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1182_left

private def box27686_22_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1182_left 0 0 1 10 (93948630028776) false).map Grid.toRows)
private def box27686_22_gram1183_left : Option (Grid 12) := box27686_22_gram1183_leftRows.map Grid.ofRows
private theorem box27686_22_gram1183_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1182_left 0 0 1 10 (93948630028776) false = box27686_22_gram1183_left := by decide +kernel

private def box27686_22_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1182_left 0 0 1 10 (93948630028776) true).map Grid.toRows)
private def box27686_22_gram1183_right : Option (Grid 12) := box27686_22_gram1183_rightRows.map Grid.ofRows
private theorem box27686_22_gram1183_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1182_left 0 0 1 10 (93948630028776) true = box27686_22_gram1183_right := by decide +kernel

private def box27686_22_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1183_left.bind (run row27686Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27686_22_gram1184_run0 : Option (Grid 12) := box27686_22_gram1184_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1184_run0_eq : (box27686_22_gram1183_left.bind (run row27686Orientation.signs 1 0x3210)) = box27686_22_gram1184_run0 := by decide +kernel

private theorem box27686_22_gram1184_run : box27686_22_gram1183_left.bind (run row27686Orientation.signs 1 0x3210) = box27686_22_gram1184_run0 :=
  box27686_22_gram1184_run0_eq

private def box27686_22_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1184_run0 0 0 3 7 (101378774236981) false).map Grid.toRows)
private def box27686_22_gram1184_left : Option (Grid 12) := box27686_22_gram1184_leftRows.map Grid.ofRows
private theorem box27686_22_gram1184_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1184_run0 0 0 3 7 (101378774236981) false = box27686_22_gram1184_left := by decide +kernel

private def box27686_22_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1184_run0 0 0 3 7 (101378774236981) true).map Grid.toRows)
private def box27686_22_gram1184_right : Option (Grid 12) := box27686_22_gram1184_rightRows.map Grid.ofRows
private theorem box27686_22_gram1184_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1184_run0 0 0 3 7 (101378774236981) true = box27686_22_gram1184_right := by decide +kernel

private def box27686_22_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1184_left.bind (run row27686Orientation.signs 17 0x9174978391839173817387a1873181939180917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_22_gram1185_run0 : Option (Grid 12) := box27686_22_gram1185_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1185_run0_eq : (box27686_22_gram1184_left.bind (run row27686Orientation.signs 17 0x9174978391839173817387a1873181939180917497839830807387a187a3a3717031)) = box27686_22_gram1185_run0 := by decide +kernel

private theorem box27686_22_gram1185_run : box27686_22_gram1184_left.bind (run row27686Orientation.signs 17 0x9174978391839173817387a1873181939180917497839830807387a187a3a3717031) = box27686_22_gram1185_run0 :=
  box27686_22_gram1185_run0_eq

def box27686_22_gram1185 : Tree 12 := .close 17 0x9174978391839173817387a1873181939180917497839830807387a187a3a3717031
private theorem box27686_22_gram1185_checked : box27686_22_gram1185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1184_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1185_run (by decide +kernel)

private def box27686_22_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1184_right.bind (run row27686Orientation.signs 27 0x87a187318193917497839830807387a187a282a1a2712130321082732130321021303210213032102130a2739173a371327187317031))).map Grid.toRows)
private def box27686_22_gram1186_run0 : Option (Grid 12) := box27686_22_gram1186_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1186_run0_eq : (box27686_22_gram1184_right.bind (run row27686Orientation.signs 27 0x87a187318193917497839830807387a187a282a1a2712130321082732130321021303210213032102130a2739173a371327187317031)) = box27686_22_gram1186_run0 := by decide +kernel

private theorem box27686_22_gram1186_run : box27686_22_gram1184_right.bind (run row27686Orientation.signs 27 0x87a187318193917497839830807387a187a282a1a2712130321082732130321021303210213032102130a2739173a371327187317031) = box27686_22_gram1186_run0 :=
  box27686_22_gram1186_run0_eq

def box27686_22_gram1186 : Tree 12 := .close 27 0x87a187318193917497839830807387a187a282a1a2712130321082732130321021303210213032102130a2739173a371327187317031
private theorem box27686_22_gram1186_checked : box27686_22_gram1186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1184_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1186_run (by decide +kernel)

def box27686_22_gram1184 : Tree 12 := .split 1 0x3210 3 7 (101378774236981) box27686_22_gram1185 box27686_22_gram1186
private theorem box27686_22_gram1184_checked : box27686_22_gram1184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1183_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1184_run box27686_22_gram1184_left_eq box27686_22_gram1184_right_eq box27686_22_gram1185_checked box27686_22_gram1186_checked

private def box27686_22_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1183_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_22_gram1187_run0 : Option (Grid 12) := box27686_22_gram1187_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1187_run0_eq : (box27686_22_gram1183_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_22_gram1187_run0 := by decide +kernel

private theorem box27686_22_gram1187_run : box27686_22_gram1183_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_22_gram1187_run0 :=
  box27686_22_gram1187_run0_eq

private def box27686_22_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1187_run0 0 0 3 7 (101378774236981) false).map Grid.toRows)
private def box27686_22_gram1187_left : Option (Grid 12) := box27686_22_gram1187_leftRows.map Grid.ofRows
private theorem box27686_22_gram1187_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1187_run0 0 0 3 7 (101378774236981) false = box27686_22_gram1187_left := by decide +kernel

private def box27686_22_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1187_run0 0 0 3 7 (101378774236981) true).map Grid.toRows)
private def box27686_22_gram1187_right : Option (Grid 12) := box27686_22_gram1187_rightRows.map Grid.ofRows
private theorem box27686_22_gram1187_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1187_run0 0 0 3 7 (101378774236981) true = box27686_22_gram1187_right := by decide +kernel

private theorem box27686_22_gram1188_run : box27686_22_gram1187_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1187_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1187_left

private def box27686_22_gram1188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1187_left 0 0 1 7 (-59722300216938) false).map Grid.toRows)
private def box27686_22_gram1188_left : Option (Grid 12) := box27686_22_gram1188_leftRows.map Grid.ofRows
private theorem box27686_22_gram1188_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1187_left 0 0 1 7 (-59722300216938) false = box27686_22_gram1188_left := by decide +kernel

private def box27686_22_gram1188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1187_left 0 0 1 7 (-59722300216938) true).map Grid.toRows)
private def box27686_22_gram1188_right : Option (Grid 12) := box27686_22_gram1188_rightRows.map Grid.ofRows
private theorem box27686_22_gram1188_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1187_left 0 0 1 7 (-59722300216938) true = box27686_22_gram1188_right := by decide +kernel

private def box27686_22_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1188_left.bind (run row27686Orientation.signs 32 0x8174817387a1873184909840819391738173807387a1903191748193978387a1917481939783917387a1917481939783983084a78493807387a14031983087a380739143a471a371437187317031))).map Grid.toRows)
private def box27686_22_gram1189_run0 : Option (Grid 12) := box27686_22_gram1189_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1189_run0_eq : (box27686_22_gram1188_left.bind (run row27686Orientation.signs 32 0x8174817387a1873184909840819391738173807387a1903191748193978387a1917481939783917387a1917481939783983084a78493807387a14031983087a380739143a471a371437187317031)) = box27686_22_gram1189_run0 := by decide +kernel

private def box27686_22_gram1189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1189_run0.bind (run row27686Orientation.signs 7 0x8174817387a18731849098408193))).map Grid.toRows)
private def box27686_22_gram1189_run32 : Option (Grid 12) := box27686_22_gram1189_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1189_run32_eq : (box27686_22_gram1189_run0.bind (run row27686Orientation.signs 7 0x8174817387a18731849098408193)) = box27686_22_gram1189_run32 := by decide +kernel

private theorem box27686_22_gram1189_run : box27686_22_gram1188_left.bind (run row27686Orientation.signs 39 0x8174817387a1873184909840819391738173807387a1903191748193978387a1917481939783917387a1917481939783983084a78493807387a14031983087a380739143a471a371437187317031) = box27686_22_gram1189_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x8174817387a1873184909840819391738173807387a1903191748193978387a1917481939783917387a1917481939783983084a78493807387a14031983087a380739143a471a371437187317031 box27686_22_gram1189_run0_eq (box27686_22_gram1189_run32_eq)

def box27686_22_gram1189 : Tree 12 := .close 39 0x8174817387a1873184909840819391738173807387a1903191748193978387a1917481939783917387a1917481939783983084a78493807387a14031983087a380739143a471a371437187317031
private theorem box27686_22_gram1189_checked : box27686_22_gram1189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1188_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1189_run (by decide +kernel)

private def box27686_22_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1188_right.bind (run row27686Orientation.signs 13 0x984084a09273807387a1327084a787a3a073a072a471a3717031))).map Grid.toRows)
private def box27686_22_gram1190_run0 : Option (Grid 12) := box27686_22_gram1190_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1190_run0_eq : (box27686_22_gram1188_right.bind (run row27686Orientation.signs 13 0x984084a09273807387a1327084a787a3a073a072a471a3717031)) = box27686_22_gram1190_run0 := by decide +kernel

private theorem box27686_22_gram1190_run : box27686_22_gram1188_right.bind (run row27686Orientation.signs 13 0x984084a09273807387a1327084a787a3a073a072a471a3717031) = box27686_22_gram1190_run0 :=
  box27686_22_gram1190_run0_eq

private def box27686_22_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1190_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram1190_left : Option (Grid 12) := box27686_22_gram1190_leftRows.map Grid.ofRows
private theorem box27686_22_gram1190_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1190_run0 0 0 1 10 (105357406632722) false = box27686_22_gram1190_left := by decide +kernel

private def box27686_22_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1190_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram1190_right : Option (Grid 12) := box27686_22_gram1190_rightRows.map Grid.ofRows
private theorem box27686_22_gram1190_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1190_run0 0 0 1 10 (105357406632722) true = box27686_22_gram1190_right := by decide +kernel

private def box27686_22_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1190_left.bind (run row27686Orientation.signs 14 0x87a187318193917391749783817387a18731819391739174978387a1))).map Grid.toRows)
private def box27686_22_gram1191_run0 : Option (Grid 12) := box27686_22_gram1191_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1191_run0_eq : (box27686_22_gram1190_left.bind (run row27686Orientation.signs 14 0x87a187318193917391749783817387a18731819391739174978387a1)) = box27686_22_gram1191_run0 := by decide +kernel

private theorem box27686_22_gram1191_run : box27686_22_gram1190_left.bind (run row27686Orientation.signs 14 0x87a187318193917391749783817387a18731819391739174978387a1) = box27686_22_gram1191_run0 :=
  box27686_22_gram1191_run0_eq

def box27686_22_gram1191 : Tree 12 := .close 14 0x87a187318193917391749783817387a18731819391739174978387a1
private theorem box27686_22_gram1191_checked : box27686_22_gram1191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1190_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1191_run (by decide +kernel)

private def box27686_22_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1190_right.bind (run row27686Orientation.signs 5 0x403143a775a1a471a371))).map Grid.toRows)
private def box27686_22_gram1192_run0 : Option (Grid 12) := box27686_22_gram1192_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1192_run0_eq : (box27686_22_gram1190_right.bind (run row27686Orientation.signs 5 0x403143a775a1a471a371)) = box27686_22_gram1192_run0 := by decide +kernel

private theorem box27686_22_gram1192_run : box27686_22_gram1190_right.bind (run row27686Orientation.signs 5 0x403143a775a1a471a371) = box27686_22_gram1192_run0 :=
  box27686_22_gram1192_run0_eq

private def box27686_22_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1192_run0 0 0 3 7 (95453350801911) false).map Grid.toRows)
private def box27686_22_gram1192_left : Option (Grid 12) := box27686_22_gram1192_leftRows.map Grid.ofRows
private theorem box27686_22_gram1192_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1192_run0 0 0 3 7 (95453350801911) false = box27686_22_gram1192_left := by decide +kernel

private def box27686_22_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1192_run0 0 0 3 7 (95453350801911) true).map Grid.toRows)
private def box27686_22_gram1192_right : Option (Grid 12) := box27686_22_gram1192_rightRows.map Grid.ofRows
private theorem box27686_22_gram1192_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1192_run0 0 0 3 7 (95453350801911) true = box27686_22_gram1192_right := by decide +kernel

private def box27686_22_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1192_left.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b597b297b19791748193978382739173817387a1b78195719731873192a0a9409840b1849174b79381939783b18391738173807387a1903184a0b39891748193978387a198409174849381939783a273527321738073914387a1403184a0327043a78193a983a07380739143a072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1193_run0 : Option (Grid 12) := box27686_22_gram1193_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1193_run0_eq : (box27686_22_gram1192_left.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b597b297b19791748193978382739173817387a1b78195719731873192a0a9409840b1849174b79381939783b18391738173807387a1903184a0b39891748193978387a198409174849381939783a273527321738073914387a1403184a0327043a78193a983a07380739143a072a371537143717031)) = box27686_22_gram1193_run0 := by decide +kernel

private def box27686_22_gram1193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1193_run0.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b597b297b19791748193978382739173817387a1b78195719731873192a0a9409840b1849174b79381939783b18391738173807387a1))).map Grid.toRows)
private def box27686_22_gram1193_run32 : Option (Grid 12) := box27686_22_gram1193_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1193_run32_eq : (box27686_22_gram1193_run0.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b597b297b19791748193978382739173817387a1b78195719731873192a0a9409840b1849174b79381939783b18391738173807387a1)) = box27686_22_gram1193_run32 := by decide +kernel

private theorem box27686_22_gram1193_run : box27686_22_gram1192_left.bind (run row27686Orientation.signs 64 0x52b6b28182718731b198b597b297b19791748193978382739173817387a1b78195719731873192a0a9409840b1849174b79381939783b18391738173807387a1903184a0b39891748193978387a198409174849381939783a273527321738073914387a1403184a0327043a78193a983a07380739143a072a371537143717031) = box27686_22_gram1193_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x52b6b28182718731b198b597b297b19791748193978382739173817387a1b78195719731873192a0a9409840b1849174b79381939783b18391738173807387a1903184a0b39891748193978387a198409174849381939783a273527321738073914387a1403184a0327043a78193a983a07380739143a072a371537143717031 box27686_22_gram1193_run0_eq (box27686_22_gram1193_run32_eq)

def box27686_22_gram1193 : Tree 12 := .close 64 0x52b6b28182718731b198b597b297b19791748193978382739173817387a1b78195719731873192a0a9409840b1849174b79381939783b18391738173807387a1903184a0b39891748193978387a198409174849381939783a273527321738073914387a1403184a0327043a78193a983a07380739143a072a371537143717031
private theorem box27686_22_gram1193_checked : box27686_22_gram1193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1192_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1193_run (by decide +kernel)

private def box27686_22_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1192_right.bind (run row27686Orientation.signs 32 0x52b6b28121a0b19882a7b597b19791748193978382739173817387a1b781a0819571973187319840b198b1979174819397839173817387a1b7819731873184a09840b18491749783b1838173807387a1b398819398409174b7939783817387a184a0b3988193984091749783807387a184a084938193914343a7a27352732173a0738073a3715371437132717031))).map Grid.toRows)
private def box27686_22_gram1194_run0 : Option (Grid 12) := box27686_22_gram1194_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1194_run0_eq : (box27686_22_gram1192_right.bind (run row27686Orientation.signs 32 0x52b6b28121a0b19882a7b597b19791748193978382739173817387a1b781a0819571973187319840b198b1979174819397839173817387a1b7819731873184a09840b18491749783b1838173807387a1b398819398409174b7939783817387a184a0b3988193984091749783807387a184a084938193914343a7a27352732173a0738073a3715371437132717031)) = box27686_22_gram1194_run0 := by decide +kernel

private def box27686_22_gram1194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1194_run0.bind (run row27686Orientation.signs 32 0x52b6b28121a0b19882a7b597b19791748193978382739173817387a1b781a0819571973187319840b198b1979174819397839173817387a1b7819731873184a09840b18491749783b18381738073))).map Grid.toRows)
private def box27686_22_gram1194_run32 : Option (Grid 12) := box27686_22_gram1194_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1194_run32_eq : (box27686_22_gram1194_run0.bind (run row27686Orientation.signs 32 0x52b6b28121a0b19882a7b597b19791748193978382739173817387a1b781a0819571973187319840b198b1979174819397839173817387a1b7819731873184a09840b18491749783b18381738073)) = box27686_22_gram1194_run32 := by decide +kernel

private def box27686_22_gram1194_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1194_run32.bind (run row27686Orientation.signs 7 0x52b6b28121a0b19882a7b597b197))).map Grid.toRows)
private def box27686_22_gram1194_run64 : Option (Grid 12) := box27686_22_gram1194_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1194_run64_eq : (box27686_22_gram1194_run32.bind (run row27686Orientation.signs 7 0x52b6b28121a0b19882a7b597b197)) = box27686_22_gram1194_run64 := by decide +kernel

private theorem box27686_22_gram1194_run : box27686_22_gram1192_right.bind (run row27686Orientation.signs 71 0x52b6b28121a0b19882a7b597b19791748193978382739173817387a1b781a0819571973187319840b198b1979174819397839173817387a1b7819731873184a09840b18491749783b1838173807387a1b398819398409174b7939783817387a184a0b3988193984091749783807387a184a084938193914343a7a27352732173a0738073a3715371437132717031) = box27686_22_gram1194_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x52b6b28121a0b19882a7b597b19791748193978382739173817387a1b781a0819571973187319840b198b1979174819397839173817387a1b7819731873184a09840b18491749783b1838173807387a1b398819398409174b7939783817387a184a0b3988193984091749783807387a184a084938193914343a7a27352732173a0738073a3715371437132717031 box27686_22_gram1194_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x52b6b28121a0b19882a7b597b19791748193978382739173817387a1b781a0819571973187319840b198b1979174819397839173817387a1b7819731873184a09840b18491749783b18381738073 box27686_22_gram1194_run32_eq (box27686_22_gram1194_run64_eq))

def box27686_22_gram1194 : Tree 12 := .close 71 0x52b6b28121a0b19882a7b597b19791748193978382739173817387a1b781a0819571973187319840b198b1979174819397839173817387a1b7819731873184a09840b18491749783b1838173807387a1b398819398409174b7939783817387a184a0b3988193984091749783807387a184a084938193914343a7a27352732173a0738073a3715371437132717031
private theorem box27686_22_gram1194_checked : box27686_22_gram1194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1192_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1194_run (by decide +kernel)

def box27686_22_gram1192 : Tree 12 := .split 5 0x403143a775a1a471a371 3 7 (95453350801911) box27686_22_gram1193 box27686_22_gram1194
private theorem box27686_22_gram1192_checked : box27686_22_gram1192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1190_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1192_run box27686_22_gram1192_left_eq box27686_22_gram1192_right_eq box27686_22_gram1193_checked box27686_22_gram1194_checked

def box27686_22_gram1190 : Tree 12 := .split 13 0x984084a09273807387a1327084a787a3a073a072a471a3717031 1 10 (105357406632722) box27686_22_gram1191 box27686_22_gram1192
private theorem box27686_22_gram1190_checked : box27686_22_gram1190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1188_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1190_run box27686_22_gram1190_left_eq box27686_22_gram1190_right_eq box27686_22_gram1191_checked box27686_22_gram1192_checked

def box27686_22_gram1188 : Tree 12 := .split 0 0x0 1 7 (-59722300216938) box27686_22_gram1189 box27686_22_gram1190
private theorem box27686_22_gram1188_checked : box27686_22_gram1188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1187_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1188_run box27686_22_gram1188_left_eq box27686_22_gram1188_right_eq box27686_22_gram1189_checked box27686_22_gram1190_checked

private def box27686_22_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1187_right.bind (run row27686Orientation.signs 9 0xa05192303210a27321735073a37132717031))).map Grid.toRows)
private def box27686_22_gram1195_run0 : Option (Grid 12) := box27686_22_gram1195_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1195_run0_eq : (box27686_22_gram1187_right.bind (run row27686Orientation.signs 9 0xa05192303210a27321735073a37132717031)) = box27686_22_gram1195_run0 := by decide +kernel

private theorem box27686_22_gram1195_run : box27686_22_gram1187_right.bind (run row27686Orientation.signs 9 0xa05192303210a27321735073a37132717031) = box27686_22_gram1195_run0 :=
  box27686_22_gram1195_run0_eq

private def box27686_22_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1195_run0 0 0 1 7 (-59722300216938) false).map Grid.toRows)
private def box27686_22_gram1195_left : Option (Grid 12) := box27686_22_gram1195_leftRows.map Grid.ofRows
private theorem box27686_22_gram1195_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1195_run0 0 0 1 7 (-59722300216938) false = box27686_22_gram1195_left := by decide +kernel

private def box27686_22_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1195_run0 0 0 1 7 (-59722300216938) true).map Grid.toRows)
private def box27686_22_gram1195_right : Option (Grid 12) := box27686_22_gram1195_rightRows.map Grid.ofRows
private theorem box27686_22_gram1195_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1195_run0 0 0 1 7 (-59722300216938) true = box27686_22_gram1195_right := by decide +kernel

private def box27686_22_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1195_left.bind (run row27686Orientation.signs 32 0x87a18731a1748193817387a1a480a0849174819397838173807387a140818490a4809174819397838173807387a14081873184a0849098409174819397838173807387a1917481939783817387a191749783817387a18193917384a0917497838173804387a187a084a084909840804384a0403184a787a3a0738073a471a37143717031))).map Grid.toRows)
private def box27686_22_gram1196_run0 : Option (Grid 12) := box27686_22_gram1196_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1196_run0_eq : (box27686_22_gram1195_left.bind (run row27686Orientation.signs 32 0x87a18731a1748193817387a1a480a0849174819397838173807387a140818490a4809174819397838173807387a14081873184a0849098409174819397838173807387a1917481939783817387a191749783817387a18193917384a0917497838173804387a187a084a084909840804384a0403184a787a3a0738073a471a37143717031)) = box27686_22_gram1196_run0 := by decide +kernel

private def box27686_22_gram1196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1196_run0.bind (run row27686Orientation.signs 32 0x87a18731a1748193817387a1a480a0849174819397838173807387a140818490a4809174819397838173807387a14081873184a0849098409174819397838173807387a1))).map Grid.toRows)
private def box27686_22_gram1196_run32 : Option (Grid 12) := box27686_22_gram1196_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1196_run32_eq : (box27686_22_gram1196_run0.bind (run row27686Orientation.signs 32 0x87a18731a1748193817387a1a480a0849174819397838173807387a140818490a4809174819397838173807387a14081873184a0849098409174819397838173807387a1)) = box27686_22_gram1196_run32 := by decide +kernel

private def box27686_22_gram1196_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1196_run32.bind (run row27686Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box27686_22_gram1196_run64 : Option (Grid 12) := box27686_22_gram1196_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1196_run64_eq : (box27686_22_gram1196_run32.bind (run row27686Orientation.signs 2 0x87a18731)) = box27686_22_gram1196_run64 := by decide +kernel

private theorem box27686_22_gram1196_run : box27686_22_gram1195_left.bind (run row27686Orientation.signs 66 0x87a18731a1748193817387a1a480a0849174819397838173807387a140818490a4809174819397838173807387a14081873184a0849098409174819397838173807387a1917481939783817387a191749783817387a18193917384a0917497838173804387a187a084a084909840804384a0403184a787a3a0738073a471a37143717031) = box27686_22_gram1196_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x87a18731a1748193817387a1a480a0849174819397838173807387a140818490a4809174819397838173807387a14081873184a0849098409174819397838173807387a1917481939783817387a191749783817387a18193917384a0917497838173804387a187a084a084909840804384a0403184a787a3a0738073a471a37143717031 box27686_22_gram1196_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x87a18731a1748193817387a1a480a0849174819397838173807387a140818490a4809174819397838173807387a14081873184a0849098409174819397838173807387a1 box27686_22_gram1196_run32_eq (box27686_22_gram1196_run64_eq))

def box27686_22_gram1196 : Tree 12 := .close 66 0x87a18731a1748193817387a1a480a0849174819397838173807387a140818490a4809174819397838173807387a14081873184a0849098409174819397838173807387a1917481939783817387a191749783817387a18193917384a0917497838173804387a187a084a084909840804384a0403184a787a3a0738073a471a37143717031
private theorem box27686_22_gram1196_checked : box27686_22_gram1196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1195_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1196_run (by decide +kernel)

private def box27686_22_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1195_right.bind (run row27686Orientation.signs 13 0x98408490807387a1403184a787a3a4718471a371437187317031))).map Grid.toRows)
private def box27686_22_gram1197_run0 : Option (Grid 12) := box27686_22_gram1197_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1197_run0_eq : (box27686_22_gram1195_right.bind (run row27686Orientation.signs 13 0x98408490807387a1403184a787a3a4718471a371437187317031)) = box27686_22_gram1197_run0 := by decide +kernel

private theorem box27686_22_gram1197_run : box27686_22_gram1195_right.bind (run row27686Orientation.signs 13 0x98408490807387a1403184a787a3a4718471a371437187317031) = box27686_22_gram1197_run0 :=
  box27686_22_gram1197_run0_eq

private def box27686_22_gram1197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1197_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram1197_left : Option (Grid 12) := box27686_22_gram1197_leftRows.map Grid.ofRows
private theorem box27686_22_gram1197_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1197_run0 0 0 1 10 (105357406632722) false = box27686_22_gram1197_left := by decide +kernel

private def box27686_22_gram1197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1197_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram1197_right : Option (Grid 12) := box27686_22_gram1197_rightRows.map Grid.ofRows
private theorem box27686_22_gram1197_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1197_run0 0 0 1 10 (105357406632722) true = box27686_22_gram1197_right := by decide +kernel

private def box27686_22_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1197_left.bind (run row27686Orientation.signs 25 0x8174817387a184909840819390319174978391838173807387a14081873184a081939173817391749783a073807387a1a471))).map Grid.toRows)
private def box27686_22_gram1198_run0 : Option (Grid 12) := box27686_22_gram1198_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1198_run0_eq : (box27686_22_gram1197_left.bind (run row27686Orientation.signs 25 0x8174817387a184909840819390319174978391838173807387a14081873184a081939173817391749783a073807387a1a471)) = box27686_22_gram1198_run0 := by decide +kernel

private theorem box27686_22_gram1198_run : box27686_22_gram1197_left.bind (run row27686Orientation.signs 25 0x8174817387a184909840819390319174978391838173807387a14081873184a081939173817391749783a073807387a1a471) = box27686_22_gram1198_run0 :=
  box27686_22_gram1198_run0_eq

def box27686_22_gram1198 : Tree 12 := .close 25 0x8174817387a184909840819390319174978391838173807387a14081873184a081939173817391749783a073807387a1a471
private theorem box27686_22_gram1198_checked : box27686_22_gram1198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1197_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1198_run (by decide +kernel)

private def box27686_22_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1197_right.bind (run row27686Orientation.signs 6 0x32705471705175a1a471a051))).map Grid.toRows)
private def box27686_22_gram1199_run0 : Option (Grid 12) := box27686_22_gram1199_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1199_run0_eq : (box27686_22_gram1197_right.bind (run row27686Orientation.signs 6 0x32705471705175a1a471a051)) = box27686_22_gram1199_run0 := by decide +kernel

private theorem box27686_22_gram1199_run : box27686_22_gram1197_right.bind (run row27686Orientation.signs 6 0x32705471705175a1a471a051) = box27686_22_gram1199_run0 :=
  box27686_22_gram1199_run0_eq

private def box27686_22_gram1199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1199_run0 0 0 3 7 (107304197672051) false).map Grid.toRows)
private def box27686_22_gram1199_left : Option (Grid 12) := box27686_22_gram1199_leftRows.map Grid.ofRows
private theorem box27686_22_gram1199_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1199_run0 0 0 3 7 (107304197672051) false = box27686_22_gram1199_left := by decide +kernel

private def box27686_22_gram1199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1199_run0 0 0 3 7 (107304197672051) true).map Grid.toRows)
private def box27686_22_gram1199_right : Option (Grid 12) := box27686_22_gram1199_rightRows.map Grid.ofRows
private theorem box27686_22_gram1199_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1199_run0 0 0 3 7 (107304197672051) true = box27686_22_gram1199_right := by decide +kernel

private def box27686_22_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1199_left.bind (run row27686Orientation.signs 18 0xb7939783b1832130b3988193984391435031403184a0327043a7a0738073a37153717031))).map Grid.toRows)
private def box27686_22_gram1200_run0 : Option (Grid 12) := box27686_22_gram1200_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1200_run0_eq : (box27686_22_gram1199_left.bind (run row27686Orientation.signs 18 0xb7939783b1832130b3988193984391435031403184a0327043a7a0738073a37153717031)) = box27686_22_gram1200_run0 := by decide +kernel

private theorem box27686_22_gram1200_run : box27686_22_gram1199_left.bind (run row27686Orientation.signs 18 0xb7939783b1832130b3988193984391435031403184a0327043a7a0738073a37153717031) = box27686_22_gram1200_run0 :=
  box27686_22_gram1200_run0_eq

private def box27686_22_gram1200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1200_run0 0 0 1 7 (-54017911914965) false).map Grid.toRows)
private def box27686_22_gram1200_left : Option (Grid 12) := box27686_22_gram1200_leftRows.map Grid.ofRows
private theorem box27686_22_gram1200_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1200_run0 0 0 1 7 (-54017911914965) false = box27686_22_gram1200_left := by decide +kernel

private def box27686_22_gram1200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1200_run0 0 0 1 7 (-54017911914965) true).map Grid.toRows)
private def box27686_22_gram1200_right : Option (Grid 12) := box27686_22_gram1200_rightRows.map Grid.ofRows
private theorem box27686_22_gram1200_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1200_run0 0 0 1 7 (-54017911914965) true = box27686_22_gram1200_right := by decide +kernel

private def box27686_22_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1200_left.bind (run row27686Orientation.signs 32 0x856282618541862182a086b996b896a561a58673827352738173a653765398439543635287a152a195715471537184a03270a940213063206075a08484938193a9835273817380735073914387a175a1a471a37163715371437132717031))).map Grid.toRows)
private def box27686_22_gram1201_run0 : Option (Grid 12) := box27686_22_gram1201_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1201_run0_eq : (box27686_22_gram1200_left.bind (run row27686Orientation.signs 32 0x856282618541862182a086b996b896a561a58673827352738173a653765398439543635287a152a195715471537184a03270a940213063206075a08484938193a9835273817380735073914387a175a1a471a37163715371437132717031)) = box27686_22_gram1201_run0 := by decide +kernel

private def box27686_22_gram1201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1201_run0.bind (run row27686Orientation.signs 15 0x856282618541862182a086b996b896a561a58673827352738173a6537653))).map Grid.toRows)
private def box27686_22_gram1201_run32 : Option (Grid 12) := box27686_22_gram1201_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1201_run32_eq : (box27686_22_gram1201_run0.bind (run row27686Orientation.signs 15 0x856282618541862182a086b996b896a561a58673827352738173a6537653)) = box27686_22_gram1201_run32 := by decide +kernel

private theorem box27686_22_gram1201_run : box27686_22_gram1200_left.bind (run row27686Orientation.signs 47 0x856282618541862182a086b996b896a561a58673827352738173a653765398439543635287a152a195715471537184a03270a940213063206075a08484938193a9835273817380735073914387a175a1a471a37163715371437132717031) = box27686_22_gram1201_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x856282618541862182a086b996b896a561a58673827352738173a653765398439543635287a152a195715471537184a03270a940213063206075a08484938193a9835273817380735073914387a175a1a471a37163715371437132717031 box27686_22_gram1201_run0_eq (box27686_22_gram1201_run32_eq)

def box27686_22_gram1201 : Tree 12 := .close 47 0x856282618541862182a086b996b896a561a58673827352738173a653765398439543635287a152a195715471537184a03270a940213063206075a08484938193a9835273817380735073914387a175a1a471a37163715371437132717031
private theorem box27686_22_gram1201_checked : box27686_22_gram1201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1200_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1201_run (by decide +kernel)

private def box27686_22_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1200_right.bind (run row27686Orientation.signs 32 0xb176b79561759783b753b792b56287a1b281957197419541762192a082a021a0a940b398b198b19761a5917481939783827352738173a6537653984391439043b792635287a152a1b78154715371a271527197418731403184a092a021a03270a940632043a7607587a3b1938193a983a073984391439043a072607275a1a471a3714371a2717031))).map Grid.toRows)
private def box27686_22_gram1202_run0 : Option (Grid 12) := box27686_22_gram1202_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1202_run0_eq : (box27686_22_gram1200_right.bind (run row27686Orientation.signs 32 0xb176b79561759783b753b792b56287a1b281957197419541762192a082a021a0a940b398b198b19761a5917481939783827352738173a6537653984391439043b792635287a152a1b78154715371a271527197418731403184a092a021a03270a940632043a7607587a3b1938193a983a073984391439043a072607275a1a471a3714371a2717031)) = box27686_22_gram1202_run0 := by decide +kernel

private def box27686_22_gram1202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1202_run0.bind (run row27686Orientation.signs 32 0xb176b79561759783b753b792b56287a1b281957197419541762192a082a021a0a940b398b198b19761a5917481939783827352738173a6537653984391439043b792635287a152a1))).map Grid.toRows)
private def box27686_22_gram1202_run32 : Option (Grid 12) := box27686_22_gram1202_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1202_run32_eq : (box27686_22_gram1202_run0.bind (run row27686Orientation.signs 32 0xb176b79561759783b753b792b56287a1b281957197419541762192a082a021a0a940b398b198b19761a5917481939783827352738173a6537653984391439043b792635287a152a1)) = box27686_22_gram1202_run32 := by decide +kernel

private def box27686_22_gram1202_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1202_run32.bind (run row27686Orientation.signs 4 0xb176b79561759783))).map Grid.toRows)
private def box27686_22_gram1202_run64 : Option (Grid 12) := box27686_22_gram1202_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1202_run64_eq : (box27686_22_gram1202_run32.bind (run row27686Orientation.signs 4 0xb176b79561759783)) = box27686_22_gram1202_run64 := by decide +kernel

private theorem box27686_22_gram1202_run : box27686_22_gram1200_right.bind (run row27686Orientation.signs 68 0xb176b79561759783b753b792b56287a1b281957197419541762192a082a021a0a940b398b198b19761a5917481939783827352738173a6537653984391439043b792635287a152a1b78154715371a271527197418731403184a092a021a03270a940632043a7607587a3b1938193a983a073984391439043a072607275a1a471a3714371a2717031) = box27686_22_gram1202_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xb176b79561759783b753b792b56287a1b281957197419541762192a082a021a0a940b398b198b19761a5917481939783827352738173a6537653984391439043b792635287a152a1b78154715371a271527197418731403184a092a021a03270a940632043a7607587a3b1938193a983a073984391439043a072607275a1a471a3714371a2717031 box27686_22_gram1202_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xb176b79561759783b753b792b56287a1b281957197419541762192a082a021a0a940b398b198b19761a5917481939783827352738173a6537653984391439043b792635287a152a1 box27686_22_gram1202_run32_eq (box27686_22_gram1202_run64_eq))

def box27686_22_gram1202 : Tree 12 := .close 68 0xb176b79561759783b753b792b56287a1b281957197419541762192a082a021a0a940b398b198b19761a5917481939783827352738173a6537653984391439043b792635287a152a1b78154715371a271527197418731403184a092a021a03270a940632043a7607587a3b1938193a983a073984391439043a072607275a1a471a3714371a2717031
private theorem box27686_22_gram1202_checked : box27686_22_gram1202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1200_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1202_run (by decide +kernel)

def box27686_22_gram1200 : Tree 12 := .split 18 0xb7939783b1832130b3988193984391435031403184a0327043a7a0738073a37153717031 1 7 (-54017911914965) box27686_22_gram1201 box27686_22_gram1202
private theorem box27686_22_gram1200_checked : box27686_22_gram1200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1199_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1200_run box27686_22_gram1200_left_eq box27686_22_gram1200_right_eq box27686_22_gram1201_checked box27686_22_gram1202_checked

private def box27686_22_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1199_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597838621762182a0984096b861a5807387a19571a271a621862184a082a0984021308493819380739753765398439543914390436372615287a152a1a27195415431403184a03270213043a75273a0738073a371537132717031))).map Grid.toRows)
private def box27686_22_gram1203_run0 : Option (Grid 12) := box27686_22_gram1203_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1203_run0_eq : (box27686_22_gram1199_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597838621762182a0984096b861a5807387a19571a271a621862184a082a0984021308493819380739753765398439543914390436372615287a152a1a27195415431403184a03270213043a75273a0738073a371537132717031)) = box27686_22_gram1203_run0 := by decide +kernel

private def box27686_22_gram1203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1203_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b69675637597838621762182a0984096b861a5807387a19571a271a6218621))).map Grid.toRows)
private def box27686_22_gram1203_run32 : Option (Grid 12) := box27686_22_gram1203_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1203_run32_eq : (box27686_22_gram1203_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b69675637597838621762182a0984096b861a5807387a19571a271a6218621)) = box27686_22_gram1203_run32 := by decide +kernel

private theorem box27686_22_gram1203_run : box27686_22_gram1199_right.bind (run row27686Orientation.signs 51 0x63b996b8b39898b69675637597838621762182a0984096b861a5807387a19571a271a621862184a082a0984021308493819380739753765398439543914390436372615287a152a1a27195415431403184a03270213043a75273a0738073a371537132717031) = box27686_22_gram1203_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b996b8b39898b69675637597838621762182a0984096b861a5807387a19571a271a621862184a082a0984021308493819380739753765398439543914390436372615287a152a1a27195415431403184a03270213043a75273a0738073a371537132717031 box27686_22_gram1203_run0_eq (box27686_22_gram1203_run32_eq)

def box27686_22_gram1203 : Tree 12 := .close 51 0x63b996b8b39898b69675637597838621762182a0984096b861a5807387a19571a271a621862184a082a0984021308493819380739753765398439543914390436372615287a152a1a27195415431403184a03270213043a75273a0738073a371537132717031
private theorem box27686_22_gram1203_checked : box27686_22_gram1203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1199_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1203_run (by decide +kernel)

def box27686_22_gram1199 : Tree 12 := .split 6 0x32705471705175a1a471a051 3 7 (107304197672051) box27686_22_gram1200 box27686_22_gram1203
private theorem box27686_22_gram1199_checked : box27686_22_gram1199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1197_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1199_run box27686_22_gram1199_left_eq box27686_22_gram1199_right_eq box27686_22_gram1200_checked box27686_22_gram1203_checked

def box27686_22_gram1197 : Tree 12 := .split 13 0x98408490807387a1403184a787a3a4718471a371437187317031 1 10 (105357406632722) box27686_22_gram1198 box27686_22_gram1199
private theorem box27686_22_gram1197_checked : box27686_22_gram1197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1195_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1197_run box27686_22_gram1197_left_eq box27686_22_gram1197_right_eq box27686_22_gram1198_checked box27686_22_gram1199_checked

def box27686_22_gram1195 : Tree 12 := .split 9 0xa05192303210a27321735073a37132717031 1 7 (-59722300216938) box27686_22_gram1196 box27686_22_gram1197
private theorem box27686_22_gram1195_checked : box27686_22_gram1195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1187_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1195_run box27686_22_gram1195_left_eq box27686_22_gram1195_right_eq box27686_22_gram1196_checked box27686_22_gram1197_checked

def box27686_22_gram1187 : Tree 12 := .split 1 0x75a1 3 7 (101378774236981) box27686_22_gram1188 box27686_22_gram1195
private theorem box27686_22_gram1187_checked : box27686_22_gram1187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1183_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1187_run box27686_22_gram1187_left_eq box27686_22_gram1187_right_eq box27686_22_gram1188_checked box27686_22_gram1195_checked

def box27686_22_gram1183 : Tree 12 := .split 0 0x0 1 10 (93948630028776) box27686_22_gram1184 box27686_22_gram1187
theorem box27686_22_gram1183_checked : box27686_22_gram1183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1182_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1183_run box27686_22_gram1183_left_eq box27686_22_gram1183_right_eq box27686_22_gram1184_checked box27686_22_gram1187_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
