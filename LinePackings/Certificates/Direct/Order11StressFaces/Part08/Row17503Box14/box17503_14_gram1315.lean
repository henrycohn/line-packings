module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1291_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_14_gram1315_run0 : Option (Grid 11) := box17503_14_gram1315_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1315_run0_eq : (box17503_14_gram1291_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram1315_run0 := by decide +kernel

private theorem box17503_14_gram1315_run : box17503_14_gram1291_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_14_gram1315_run0 :=
  box17503_14_gram1315_run0_eq

private def box17503_14_gram1315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1315_run0 0 0 8 10 (-52726045636846) false).map Grid.toRows)
private def box17503_14_gram1315_left : Option (Grid 11) := box17503_14_gram1315_leftRows.map Grid.ofRows
private theorem box17503_14_gram1315_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1315_run0 0 0 8 10 (-52726045636846) false = box17503_14_gram1315_left := by decide +kernel

private def box17503_14_gram1315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1315_run0 0 0 8 10 (-52726045636846) true).map Grid.toRows)
private def box17503_14_gram1315_right : Option (Grid 11) := box17503_14_gram1315_rightRows.map Grid.ofRows
private theorem box17503_14_gram1315_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1315_run0 0 0 8 10 (-52726045636846) true = box17503_14_gram1315_right := by decide +kernel

private theorem box17503_14_gram1316_run : box17503_14_gram1315_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1315_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1315_left

private def box17503_14_gram1316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1315_left 0 0 1 8 (56924552795319) false).map Grid.toRows)
private def box17503_14_gram1316_left : Option (Grid 11) := box17503_14_gram1316_leftRows.map Grid.ofRows
private theorem box17503_14_gram1316_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1315_left 0 0 1 8 (56924552795319) false = box17503_14_gram1316_left := by decide +kernel

private def box17503_14_gram1316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1315_left 0 0 1 8 (56924552795319) true).map Grid.toRows)
private def box17503_14_gram1316_right : Option (Grid 11) := box17503_14_gram1316_rightRows.map Grid.ofRows
private theorem box17503_14_gram1316_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1315_left 0 0 1 8 (56924552795319) true = box17503_14_gram1316_right := by decide +kernel

private def box17503_14_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1316_left.bind (run row17503Orientation.signs 1 0x7081))).map Grid.toRows)
private def box17503_14_gram1317_run0 : Option (Grid 11) := box17503_14_gram1317_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1317_run0_eq : (box17503_14_gram1316_left.bind (run row17503Orientation.signs 1 0x7081)) = box17503_14_gram1317_run0 := by decide +kernel

private theorem box17503_14_gram1317_run : box17503_14_gram1316_left.bind (run row17503Orientation.signs 1 0x7081) = box17503_14_gram1317_run0 :=
  box17503_14_gram1317_run0_eq

private def box17503_14_gram1317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1317_run0 0 0 1 10 (176009099206376) false).map Grid.toRows)
private def box17503_14_gram1317_left : Option (Grid 11) := box17503_14_gram1317_leftRows.map Grid.ofRows
private theorem box17503_14_gram1317_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1317_run0 0 0 1 10 (176009099206376) false = box17503_14_gram1317_left := by decide +kernel

private def box17503_14_gram1317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1317_run0 0 0 1 10 (176009099206376) true).map Grid.toRows)
private def box17503_14_gram1317_right : Option (Grid 11) := box17503_14_gram1317_rightRows.map Grid.ofRows
private theorem box17503_14_gram1317_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1317_run0 0 0 1 10 (176009099206376) true = box17503_14_gram1317_right := by decide +kernel

private def box17503_14_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1317_left.bind (run row17503Orientation.signs 6 0x804184a080a140a1a081a071))).map Grid.toRows)
private def box17503_14_gram1318_run0 : Option (Grid 11) := box17503_14_gram1318_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1318_run0_eq : (box17503_14_gram1317_left.bind (run row17503Orientation.signs 6 0x804184a080a140a1a081a071)) = box17503_14_gram1318_run0 := by decide +kernel

private theorem box17503_14_gram1318_run : box17503_14_gram1317_left.bind (run row17503Orientation.signs 6 0x804184a080a140a1a081a071) = box17503_14_gram1318_run0 :=
  box17503_14_gram1318_run0_eq

def box17503_14_gram1318 : Tree 11 := .close 6 0x804184a080a140a1a081a071
private theorem box17503_14_gram1318_checked : box17503_14_gram1318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1317_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1318_run (by decide +kernel)

private def box17503_14_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1317_right.bind (run row17503Orientation.signs 8 0x8041403184a043104381804184a040a1a081a071a041))).map Grid.toRows)
private def box17503_14_gram1319_run0 : Option (Grid 11) := box17503_14_gram1319_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1319_run0_eq : (box17503_14_gram1317_right.bind (run row17503Orientation.signs 8 0x8041403184a043104381804184a040a1a081a071a041)) = box17503_14_gram1319_run0 := by decide +kernel

private def box17503_14_gram1319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1319_run0.bind (run row17503Orientation.signs 3 0x8041403184a0))).map Grid.toRows)
private def box17503_14_gram1319_run8 : Option (Grid 11) := box17503_14_gram1319_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1319_run8_eq : (box17503_14_gram1319_run0.bind (run row17503Orientation.signs 3 0x8041403184a0)) = box17503_14_gram1319_run8 := by decide +kernel

private theorem box17503_14_gram1319_run : box17503_14_gram1317_right.bind (run row17503Orientation.signs 11 0x8041403184a043104381804184a040a1a081a071a041) = box17503_14_gram1319_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x8041403184a043104381804184a040a1a081a071a041 box17503_14_gram1319_run0_eq (box17503_14_gram1319_run8_eq)

def box17503_14_gram1319 : Tree 11 := .close 11 0x8041403184a043104381804184a040a1a081a071a041
private theorem box17503_14_gram1319_checked : box17503_14_gram1319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1317_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1319_run (by decide +kernel)

def box17503_14_gram1317 : Tree 11 := .split 1 0x7081 1 10 (176009099206376) box17503_14_gram1318 box17503_14_gram1319
private theorem box17503_14_gram1317_checked : box17503_14_gram1317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1316_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1317_run box17503_14_gram1317_left_eq box17503_14_gram1317_right_eq box17503_14_gram1318_checked box17503_14_gram1319_checked

private def box17503_14_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1316_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_14_gram1320_run0 : Option (Grid 11) := box17503_14_gram1320_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1320_run0_eq : (box17503_14_gram1316_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_14_gram1320_run0 := by decide +kernel

private theorem box17503_14_gram1320_run : box17503_14_gram1316_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_14_gram1320_run0 :=
  box17503_14_gram1320_run0_eq

private def box17503_14_gram1320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1320_run0 0 0 1 10 (176009099206376) false).map Grid.toRows)
private def box17503_14_gram1320_left : Option (Grid 11) := box17503_14_gram1320_leftRows.map Grid.ofRows
private theorem box17503_14_gram1320_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1320_run0 0 0 1 10 (176009099206376) false = box17503_14_gram1320_left := by decide +kernel

private def box17503_14_gram1320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1320_run0 0 0 1 10 (176009099206376) true).map Grid.toRows)
private def box17503_14_gram1320_right : Option (Grid 11) := box17503_14_gram1320_rightRows.map Grid.ofRows
private theorem box17503_14_gram1320_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1320_run0 0 0 1 10 (176009099206376) true = box17503_14_gram1320_right := by decide +kernel

private def box17503_14_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1320_left.bind (run row17503Orientation.signs 1 0xa031))).map Grid.toRows)
private def box17503_14_gram1321_run0 : Option (Grid 11) := box17503_14_gram1321_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1321_run0_eq : (box17503_14_gram1320_left.bind (run row17503Orientation.signs 1 0xa031)) = box17503_14_gram1321_run0 := by decide +kernel

private theorem box17503_14_gram1321_run : box17503_14_gram1320_left.bind (run row17503Orientation.signs 1 0xa031) = box17503_14_gram1321_run0 :=
  box17503_14_gram1321_run0_eq

private def box17503_14_gram1321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1321_run0 0 0 8 10 (-77382656350752) false).map Grid.toRows)
private def box17503_14_gram1321_left : Option (Grid 11) := box17503_14_gram1321_leftRows.map Grid.ofRows
private theorem box17503_14_gram1321_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1321_run0 0 0 8 10 (-77382656350752) false = box17503_14_gram1321_left := by decide +kernel

private def box17503_14_gram1321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1321_run0 0 0 8 10 (-77382656350752) true).map Grid.toRows)
private def box17503_14_gram1321_right : Option (Grid 11) := box17503_14_gram1321_rightRows.map Grid.ofRows
private theorem box17503_14_gram1321_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1321_run0 0 0 8 10 (-77382656350752) true = box17503_14_gram1321_right := by decide +kernel

private theorem box17503_14_gram1322_run : box17503_14_gram1321_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1321_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1321_left

private def box17503_14_gram1322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1321_left 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram1322_left : Option (Grid 11) := box17503_14_gram1322_leftRows.map Grid.ofRows
private theorem box17503_14_gram1322_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1321_left 0 0 1 8 (80881412316146) false = box17503_14_gram1322_left := by decide +kernel

private def box17503_14_gram1322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1321_left 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram1322_right : Option (Grid 11) := box17503_14_gram1322_rightRows.map Grid.ofRows
private theorem box17503_14_gram1322_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1321_left 0 0 1 8 (80881412316146) true = box17503_14_gram1322_right := by decide +kernel

private def box17503_14_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1322_left.bind (run row17503Orientation.signs 8 0x403143104031a98043104381403184a0431043814081904184a040a1a0818031))).map Grid.toRows)
private def box17503_14_gram1323_run0 : Option (Grid 11) := box17503_14_gram1323_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1323_run0_eq : (box17503_14_gram1322_left.bind (run row17503Orientation.signs 8 0x403143104031a98043104381403184a0431043814081904184a040a1a0818031)) = box17503_14_gram1323_run0 := by decide +kernel

private def box17503_14_gram1323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1323_run0.bind (run row17503Orientation.signs 8 0x403143104031a98043104381403184a0))).map Grid.toRows)
private def box17503_14_gram1323_run8 : Option (Grid 11) := box17503_14_gram1323_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1323_run8_eq : (box17503_14_gram1323_run0.bind (run row17503Orientation.signs 8 0x403143104031a98043104381403184a0)) = box17503_14_gram1323_run8 := by decide +kernel

private theorem box17503_14_gram1323_run : box17503_14_gram1322_left.bind (run row17503Orientation.signs 16 0x403143104031a98043104381403184a0431043814081904184a040a1a0818031) = box17503_14_gram1323_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x403143104031a98043104381403184a0431043814081904184a040a1a0818031 box17503_14_gram1323_run0_eq (box17503_14_gram1323_run8_eq)

private def box17503_14_gram1323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1323_run8 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram1323_left : Option (Grid 11) := box17503_14_gram1323_leftRows.map Grid.ofRows
private theorem box17503_14_gram1323_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1323_run8 0 0 1 10 (163680793849423) false = box17503_14_gram1323_left := by decide +kernel

private def box17503_14_gram1323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1323_run8 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram1323_right : Option (Grid 11) := box17503_14_gram1323_rightRows.map Grid.ofRows
private theorem box17503_14_gram1323_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1323_run8 0 0 1 10 (163680793849423) true = box17503_14_gram1323_right := by decide +kernel

private def box17503_14_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1323_left.bind (run row17503Orientation.signs 8 0xa920a285908492a3a253a943906260526032923184a082a032a021a0a250431053a850a893849184a081a341))).map Grid.toRows)
private def box17503_14_gram1324_run0 : Option (Grid 11) := box17503_14_gram1324_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1324_run0_eq : (box17503_14_gram1323_left.bind (run row17503Orientation.signs 8 0xa920a285908492a3a253a943906260526032923184a082a032a021a0a250431053a850a893849184a081a341)) = box17503_14_gram1324_run0 := by decide +kernel

private def box17503_14_gram1324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1324_run0.bind (run row17503Orientation.signs 8 0xa920a285908492a3a253a943906260526032923184a082a032a021a0))).map Grid.toRows)
private def box17503_14_gram1324_run8 : Option (Grid 11) := box17503_14_gram1324_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1324_run8_eq : (box17503_14_gram1324_run0.bind (run row17503Orientation.signs 8 0xa920a285908492a3a253a943906260526032923184a082a032a021a0)) = box17503_14_gram1324_run8 := by decide +kernel

private def box17503_14_gram1324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1324_run8.bind (run row17503Orientation.signs 6 0xa920a285908492a3a253a943))).map Grid.toRows)
private def box17503_14_gram1324_run16 : Option (Grid 11) := box17503_14_gram1324_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1324_run16_eq : (box17503_14_gram1324_run8.bind (run row17503Orientation.signs 6 0xa920a285908492a3a253a943)) = box17503_14_gram1324_run16 := by decide +kernel

private theorem box17503_14_gram1324_run : box17503_14_gram1323_left.bind (run row17503Orientation.signs 22 0xa920a285908492a3a253a943906260526032923184a082a032a021a0a250431053a850a893849184a081a341) = box17503_14_gram1324_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa920a285908492a3a253a943906260526032923184a082a032a021a0a250431053a850a893849184a081a341 box17503_14_gram1324_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa920a285908492a3a253a943906260526032923184a082a032a021a0 box17503_14_gram1324_run8_eq (box17503_14_gram1324_run16_eq))

def box17503_14_gram1324 : Tree 11 := .close 22 0xa920a285908492a3a253a943906260526032923184a082a032a021a0a250431053a850a893849184a081a341
private theorem box17503_14_gram1324_checked : box17503_14_gram1324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1323_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1324_run (by decide +kernel)

private def box17503_14_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1323_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2859384918492a382a3a253a943843184a032a0a250431053a850a89384a341a04140314310))).map Grid.toRows)
private def box17503_14_gram1325_run0 : Option (Grid 11) := box17503_14_gram1325_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1325_run0_eq : (box17503_14_gram1323_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2859384918492a382a3a253a943843184a032a0a250431053a850a89384a341a04140314310)) = box17503_14_gram1325_run0 := by decide +kernel

private def box17503_14_gram1325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1325_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2859384918492a382a3a253a943843184a032a0a250))).map Grid.toRows)
private def box17503_14_gram1325_run8 : Option (Grid 11) := box17503_14_gram1325_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1325_run8_eq : (box17503_14_gram1325_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2859384918492a382a3a253a943843184a032a0a250)) = box17503_14_gram1325_run8 := by decide +kernel

private def box17503_14_gram1325_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1325_run8.bind (run row17503Orientation.signs 6 0x312032a921a9a28593849184))).map Grid.toRows)
private def box17503_14_gram1325_run16 : Option (Grid 11) := box17503_14_gram1325_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1325_run16_eq : (box17503_14_gram1325_run8.bind (run row17503Orientation.signs 6 0x312032a921a9a28593849184)) = box17503_14_gram1325_run16 := by decide +kernel

private theorem box17503_14_gram1325_run : box17503_14_gram1323_right.bind (run row17503Orientation.signs 22 0x312032a921a9a2859384918492a382a3a253a943843184a032a0a250431053a850a89384a341a04140314310) = box17503_14_gram1325_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312032a921a9a2859384918492a382a3a253a943843184a032a0a250431053a850a89384a341a04140314310 box17503_14_gram1325_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a9a2859384918492a382a3a253a943843184a032a0a250 box17503_14_gram1325_run8_eq (box17503_14_gram1325_run16_eq))

def box17503_14_gram1325 : Tree 11 := .close 22 0x312032a921a9a2859384918492a382a3a253a943843184a032a0a250431053a850a89384a341a04140314310
private theorem box17503_14_gram1325_checked : box17503_14_gram1325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1323_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1325_run (by decide +kernel)

def box17503_14_gram1323 : Tree 11 := .split 16 0x403143104031a98043104381403184a0431043814081904184a040a1a0818031 1 10 (163680793849423) box17503_14_gram1324 box17503_14_gram1325
private theorem box17503_14_gram1323_checked : box17503_14_gram1323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1322_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1323_run box17503_14_gram1323_left_eq box17503_14_gram1323_right_eq box17503_14_gram1324_checked box17503_14_gram1325_checked

private def box17503_14_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1322_right.bind (run row17503Orientation.signs 7 0x9041408184a091a4a08140818031))).map Grid.toRows)
private def box17503_14_gram1326_run0 : Option (Grid 11) := box17503_14_gram1326_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1326_run0_eq : (box17503_14_gram1322_right.bind (run row17503Orientation.signs 7 0x9041408184a091a4a08140818031)) = box17503_14_gram1326_run0 := by decide +kernel

private theorem box17503_14_gram1326_run : box17503_14_gram1322_right.bind (run row17503Orientation.signs 7 0x9041408184a091a4a08140818031) = box17503_14_gram1326_run0 :=
  box17503_14_gram1326_run0_eq

private def box17503_14_gram1326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1326_run0 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram1326_left : Option (Grid 11) := box17503_14_gram1326_leftRows.map Grid.ofRows
private theorem box17503_14_gram1326_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1326_run0 0 0 1 10 (163680793849423) false = box17503_14_gram1326_left := by decide +kernel

private def box17503_14_gram1326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1326_run0 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram1326_right : Option (Grid 11) := box17503_14_gram1326_rightRows.map Grid.ofRows
private theorem box17503_14_gram1326_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1326_run0 0 0 1 10 (163680793849423) true = box17503_14_gram1326_right := by decide +kernel

private def box17503_14_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1326_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_14_gram1327_run0 : Option (Grid 11) := box17503_14_gram1327_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1327_run0_eq : (box17503_14_gram1326_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_14_gram1327_run0 := by decide +kernel

private theorem box17503_14_gram1327_run : box17503_14_gram1326_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_14_gram1327_run0 :=
  box17503_14_gram1327_run0_eq

private def box17503_14_gram1327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1327_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram1327_left : Option (Grid 11) := box17503_14_gram1327_leftRows.map Grid.ofRows
private theorem box17503_14_gram1327_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1327_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram1327_left := by decide +kernel

private def box17503_14_gram1327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1327_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram1327_right : Option (Grid 11) := box17503_14_gram1327_rightRows.map Grid.ofRows
private theorem box17503_14_gram1327_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1327_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram1327_right := by decide +kernel

private def box17503_14_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1327_left.bind (run row17503Orientation.signs 8 0xa94292a1a29142a021a09180a940a92021a94298a285905292a1408182a021a0a9809580a2859184908484a082a0a25050a882a5408184a0))).map Grid.toRows)
private def box17503_14_gram1328_run0 : Option (Grid 11) := box17503_14_gram1328_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1328_run0_eq : (box17503_14_gram1327_left.bind (run row17503Orientation.signs 8 0xa94292a1a29142a021a09180a940a92021a94298a285905292a1408182a021a0a9809580a2859184908484a082a0a25050a882a5408184a0)) = box17503_14_gram1328_run0 := by decide +kernel

private def box17503_14_gram1328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1328_run0.bind (run row17503Orientation.signs 8 0xa94292a1a29142a021a09180a940a92021a94298a285905292a1408182a021a0a9809580a2859184))).map Grid.toRows)
private def box17503_14_gram1328_run8 : Option (Grid 11) := box17503_14_gram1328_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1328_run8_eq : (box17503_14_gram1328_run0.bind (run row17503Orientation.signs 8 0xa94292a1a29142a021a09180a940a92021a94298a285905292a1408182a021a0a9809580a2859184)) = box17503_14_gram1328_run8 := by decide +kernel

private def box17503_14_gram1328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1328_run8.bind (run row17503Orientation.signs 8 0xa94292a1a29142a021a09180a940a92021a94298a2859052))).map Grid.toRows)
private def box17503_14_gram1328_run16 : Option (Grid 11) := box17503_14_gram1328_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1328_run16_eq : (box17503_14_gram1328_run8.bind (run row17503Orientation.signs 8 0xa94292a1a29142a021a09180a940a92021a94298a2859052)) = box17503_14_gram1328_run16 := by decide +kernel

private def box17503_14_gram1328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1328_run16.bind (run row17503Orientation.signs 4 0xa94292a1a29142a0))).map Grid.toRows)
private def box17503_14_gram1328_run24 : Option (Grid 11) := box17503_14_gram1328_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1328_run24_eq : (box17503_14_gram1328_run16.bind (run row17503Orientation.signs 4 0xa94292a1a29142a0)) = box17503_14_gram1328_run24 := by decide +kernel

private theorem box17503_14_gram1328_run : box17503_14_gram1327_left.bind (run row17503Orientation.signs 28 0xa94292a1a29142a021a09180a940a92021a94298a285905292a1408182a021a0a9809580a2859184908484a082a0a25050a882a5408184a0) = box17503_14_gram1328_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa94292a1a29142a021a09180a940a92021a94298a285905292a1408182a021a0a9809580a2859184908484a082a0a25050a882a5408184a0 box17503_14_gram1328_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa94292a1a29142a021a09180a940a92021a94298a285905292a1408182a021a0a9809580a2859184 box17503_14_gram1328_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa94292a1a29142a021a09180a940a92021a94298a2859052 box17503_14_gram1328_run16_eq (box17503_14_gram1328_run24_eq)))

def box17503_14_gram1328 : Tree 11 := .close 28 0xa94292a1a29142a021a09180a940a92021a94298a285905292a1408182a021a0a9809580a2859184908484a082a0a25050a882a5408184a0
private theorem box17503_14_gram1328_checked : box17503_14_gram1328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1327_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1328_run (by decide +kernel)

private def box17503_14_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1327_right.bind (run row17503Orientation.signs 8 0x905292a1a981908121a09580a2859184908184a082a0a25050a89184a08184a0))).map Grid.toRows)
private def box17503_14_gram1329_run0 : Option (Grid 11) := box17503_14_gram1329_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1329_run0_eq : (box17503_14_gram1327_right.bind (run row17503Orientation.signs 8 0x905292a1a981908121a09580a2859184908184a082a0a25050a89184a08184a0)) = box17503_14_gram1329_run0 := by decide +kernel

private def box17503_14_gram1329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1329_run0.bind (run row17503Orientation.signs 8 0x905292a1a981908121a09580a2859184))).map Grid.toRows)
private def box17503_14_gram1329_run8 : Option (Grid 11) := box17503_14_gram1329_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1329_run8_eq : (box17503_14_gram1329_run0.bind (run row17503Orientation.signs 8 0x905292a1a981908121a09580a2859184)) = box17503_14_gram1329_run8 := by decide +kernel

private theorem box17503_14_gram1329_run : box17503_14_gram1327_right.bind (run row17503Orientation.signs 16 0x905292a1a981908121a09580a2859184908184a082a0a25050a89184a08184a0) = box17503_14_gram1329_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x905292a1a981908121a09580a2859184908184a082a0a25050a89184a08184a0 box17503_14_gram1329_run0_eq (box17503_14_gram1329_run8_eq)

def box17503_14_gram1329 : Tree 11 := .close 16 0x905292a1a981908121a09580a2859184908184a082a0a25050a89184a08184a0
private theorem box17503_14_gram1329_checked : box17503_14_gram1329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1327_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1329_run (by decide +kernel)

def box17503_14_gram1327 : Tree 11 := .split 1 0xa081 8 10 (-89710961707705) box17503_14_gram1328 box17503_14_gram1329
private theorem box17503_14_gram1327_checked : box17503_14_gram1327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1326_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1327_run box17503_14_gram1327_left_eq box17503_14_gram1327_right_eq box17503_14_gram1328_checked box17503_14_gram1329_checked

private def box17503_14_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1326_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_14_gram1330_run0 : Option (Grid 11) := box17503_14_gram1330_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1330_run0_eq : (box17503_14_gram1326_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram1330_run0 := by decide +kernel

private theorem box17503_14_gram1330_run : box17503_14_gram1326_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_14_gram1330_run0 :=
  box17503_14_gram1330_run0_eq

private def box17503_14_gram1330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1330_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram1330_left : Option (Grid 11) := box17503_14_gram1330_leftRows.map Grid.ofRows
private theorem box17503_14_gram1330_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1330_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram1330_left := by decide +kernel

private def box17503_14_gram1330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1330_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram1330_right : Option (Grid 11) := box17503_14_gram1330_rightRows.map Grid.ofRows
private theorem box17503_14_gram1330_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1330_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram1330_right := by decide +kernel

private def box17503_14_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1330_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a940a920a28591a2905292a182a021a0a9809580a2859184908184a082a0a2859184408184a082a0a25050a882a5))).map Grid.toRows)
private def box17503_14_gram1331_run0 : Option (Grid 11) := box17503_14_gram1331_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1331_run0_eq : (box17503_14_gram1330_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a940a920a28591a2905292a182a021a0a9809580a2859184908184a082a0a2859184408184a082a0a25050a882a5)) = box17503_14_gram1331_run0 := by decide +kernel

private def box17503_14_gram1331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1331_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a940a920a28591a2905292a182a021a0a9809580a2859184908184a082a0))).map Grid.toRows)
private def box17503_14_gram1331_run8 : Option (Grid 11) := box17503_14_gram1331_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1331_run8_eq : (box17503_14_gram1331_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a940a920a28591a2905292a182a021a0a9809580a2859184908184a082a0)) = box17503_14_gram1331_run8 := by decide +kernel

private def box17503_14_gram1331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1331_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a940a920a28591a2905292a182a0))).map Grid.toRows)
private def box17503_14_gram1331_run16 : Option (Grid 11) := box17503_14_gram1331_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1331_run16_eq : (box17503_14_gram1331_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a940a920a28591a2905292a182a0)) = box17503_14_gram1331_run16 := by decide +kernel

private def box17503_14_gram1331_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1331_run16.bind (run row17503Orientation.signs 4 0x90a2a092905292a1))).map Grid.toRows)
private def box17503_14_gram1331_run24 : Option (Grid 11) := box17503_14_gram1331_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1331_run24_eq : (box17503_14_gram1331_run16.bind (run row17503Orientation.signs 4 0x90a2a092905292a1)) = box17503_14_gram1331_run24 := by decide +kernel

private theorem box17503_14_gram1331_run : box17503_14_gram1330_left.bind (run row17503Orientation.signs 28 0x90a2a092905292a19081a940a920a28591a2905292a182a021a0a9809580a2859184908184a082a0a2859184408184a082a0a25050a882a5) = box17503_14_gram1331_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90a2a092905292a19081a940a920a28591a2905292a182a021a0a9809580a2859184908184a082a0a2859184408184a082a0a25050a882a5 box17503_14_gram1331_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90a2a092905292a19081a940a920a28591a2905292a182a021a0a9809580a2859184908184a082a0 box17503_14_gram1331_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90a2a092905292a19081a940a920a28591a2905292a182a0 box17503_14_gram1331_run16_eq (box17503_14_gram1331_run24_eq)))

def box17503_14_gram1331 : Tree 11 := .close 28 0x90a2a092905292a19081a940a920a28591a2905292a182a021a0a9809580a2859184908184a082a0a2859184408184a082a0a25050a882a5
private theorem box17503_14_gram1331_checked : box17503_14_gram1331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1330_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1331_run (by decide +kernel)

private def box17503_14_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1330_right.bind (run row17503Orientation.signs 8 0xa940a920905292a1a9819081408121a09580a2859184908484a082a0a25050a8a081))).map Grid.toRows)
private def box17503_14_gram1332_run0 : Option (Grid 11) := box17503_14_gram1332_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1332_run0_eq : (box17503_14_gram1330_right.bind (run row17503Orientation.signs 8 0xa940a920905292a1a9819081408121a09580a2859184908484a082a0a25050a8a081)) = box17503_14_gram1332_run0 := by decide +kernel

private def box17503_14_gram1332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1332_run0.bind (run row17503Orientation.signs 8 0xa940a920905292a1a9819081408121a09580))).map Grid.toRows)
private def box17503_14_gram1332_run8 : Option (Grid 11) := box17503_14_gram1332_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1332_run8_eq : (box17503_14_gram1332_run0.bind (run row17503Orientation.signs 8 0xa940a920905292a1a9819081408121a09580)) = box17503_14_gram1332_run8 := by decide +kernel

private def box17503_14_gram1332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1332_run8.bind (run row17503Orientation.signs 1 0xa940))).map Grid.toRows)
private def box17503_14_gram1332_run16 : Option (Grid 11) := box17503_14_gram1332_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1332_run16_eq : (box17503_14_gram1332_run8.bind (run row17503Orientation.signs 1 0xa940)) = box17503_14_gram1332_run16 := by decide +kernel

private theorem box17503_14_gram1332_run : box17503_14_gram1330_right.bind (run row17503Orientation.signs 17 0xa940a920905292a1a9819081408121a09580a2859184908484a082a0a25050a8a081) = box17503_14_gram1332_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa940a920905292a1a9819081408121a09580a2859184908484a082a0a25050a8a081 box17503_14_gram1332_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa940a920905292a1a9819081408121a09580 box17503_14_gram1332_run8_eq (box17503_14_gram1332_run16_eq))

def box17503_14_gram1332 : Tree 11 := .close 17 0xa940a920905292a1a9819081408121a09580a2859184908484a082a0a25050a8a081
private theorem box17503_14_gram1332_checked : box17503_14_gram1332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1330_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1332_run (by decide +kernel)

def box17503_14_gram1330 : Tree 11 := .split 1 0xa041 8 10 (-89710961707705) box17503_14_gram1331 box17503_14_gram1332
private theorem box17503_14_gram1330_checked : box17503_14_gram1330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1326_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1330_run box17503_14_gram1330_left_eq box17503_14_gram1330_right_eq box17503_14_gram1331_checked box17503_14_gram1332_checked

def box17503_14_gram1326 : Tree 11 := .split 7 0x9041408184a091a4a08140818031 1 10 (163680793849423) box17503_14_gram1327 box17503_14_gram1330
private theorem box17503_14_gram1326_checked : box17503_14_gram1326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1322_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1326_run box17503_14_gram1326_left_eq box17503_14_gram1326_right_eq box17503_14_gram1327_checked box17503_14_gram1330_checked

def box17503_14_gram1322 : Tree 11 := .split 0 0x0 1 8 (80881412316146) box17503_14_gram1323 box17503_14_gram1326
private theorem box17503_14_gram1322_checked : box17503_14_gram1322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1321_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1322_run box17503_14_gram1322_left_eq box17503_14_gram1322_right_eq box17503_14_gram1323_checked box17503_14_gram1326_checked

private def box17503_14_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1321_right.bind (run row17503Orientation.signs 5 0x9041918484a040a1a081))).map Grid.toRows)
private def box17503_14_gram1333_run0 : Option (Grid 11) := box17503_14_gram1333_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1333_run0_eq : (box17503_14_gram1321_right.bind (run row17503Orientation.signs 5 0x9041918484a040a1a081)) = box17503_14_gram1333_run0 := by decide +kernel

private theorem box17503_14_gram1333_run : box17503_14_gram1321_right.bind (run row17503Orientation.signs 5 0x9041918484a040a1a081) = box17503_14_gram1333_run0 :=
  box17503_14_gram1333_run0_eq

private def box17503_14_gram1333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1333_run0 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram1333_left : Option (Grid 11) := box17503_14_gram1333_leftRows.map Grid.ofRows
private theorem box17503_14_gram1333_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1333_run0 0 0 1 8 (80881412316146) false = box17503_14_gram1333_left := by decide +kernel

private def box17503_14_gram1333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1333_run0 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram1333_right : Option (Grid 11) := box17503_14_gram1333_rightRows.map Grid.ofRows
private theorem box17503_14_gram1333_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1333_run0 0 0 1 8 (80881412316146) true = box17503_14_gram1333_right := by decide +kernel

private def box17503_14_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1333_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a0814081843180314310))).map Grid.toRows)
private def box17503_14_gram1334_run0 : Option (Grid 11) := box17503_14_gram1334_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1334_run0_eq : (box17503_14_gram1333_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a0814081843180314310)) = box17503_14_gram1334_run0 := by decide +kernel

private def box17503_14_gram1334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1334_run0.bind (run row17503Orientation.signs 2 0x80414031))).map Grid.toRows)
private def box17503_14_gram1334_run8 : Option (Grid 11) := box17503_14_gram1334_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1334_run8_eq : (box17503_14_gram1334_run0.bind (run row17503Orientation.signs 2 0x80414031)) = box17503_14_gram1334_run8 := by decide +kernel

private theorem box17503_14_gram1334_run : box17503_14_gram1333_left.bind (run row17503Orientation.signs 10 0x8041403184a043104381a0814081843180314310) = box17503_14_gram1334_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x8041403184a043104381a0814081843180314310 box17503_14_gram1334_run0_eq (box17503_14_gram1334_run8_eq)

def box17503_14_gram1334 : Tree 11 := .close 10 0x8041403184a043104381a0814081843180314310
private theorem box17503_14_gram1334_checked : box17503_14_gram1334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1333_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1334_run (by decide +kernel)

private def box17503_14_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1333_right.bind (run row17503Orientation.signs 8 0xa940a920a2858294924390529381403142a0a980324043104298a285928582a042a09580a2859081403182a04310a28591844381403184a082a0a250431050a84381a08140818031))).map Grid.toRows)
private def box17503_14_gram1335_run0 : Option (Grid 11) := box17503_14_gram1335_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1335_run0_eq : (box17503_14_gram1333_right.bind (run row17503Orientation.signs 8 0xa940a920a2858294924390529381403142a0a980324043104298a285928582a042a09580a2859081403182a04310a28591844381403184a082a0a250431050a84381a08140818031)) = box17503_14_gram1335_run0 := by decide +kernel

private def box17503_14_gram1335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1335_run0.bind (run row17503Orientation.signs 8 0xa940a920a2858294924390529381403142a0a980324043104298a285928582a042a09580a2859081403182a04310a28591844381403184a0))).map Grid.toRows)
private def box17503_14_gram1335_run8 : Option (Grid 11) := box17503_14_gram1335_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1335_run8_eq : (box17503_14_gram1335_run0.bind (run row17503Orientation.signs 8 0xa940a920a2858294924390529381403142a0a980324043104298a285928582a042a09580a2859081403182a04310a28591844381403184a0)) = box17503_14_gram1335_run8 := by decide +kernel

private def box17503_14_gram1335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1335_run8.bind (run row17503Orientation.signs 8 0xa940a920a2858294924390529381403142a0a980324043104298a285928582a042a09580a2859081))).map Grid.toRows)
private def box17503_14_gram1335_run16 : Option (Grid 11) := box17503_14_gram1335_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1335_run16_eq : (box17503_14_gram1335_run8.bind (run row17503Orientation.signs 8 0xa940a920a2858294924390529381403142a0a980324043104298a285928582a042a09580a2859081)) = box17503_14_gram1335_run16 := by decide +kernel

private def box17503_14_gram1335_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1335_run16.bind (run row17503Orientation.signs 8 0xa940a920a2858294924390529381403142a0a98032404310))).map Grid.toRows)
private def box17503_14_gram1335_run24 : Option (Grid 11) := box17503_14_gram1335_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1335_run24_eq : (box17503_14_gram1335_run16.bind (run row17503Orientation.signs 8 0xa940a920a2858294924390529381403142a0a98032404310)) = box17503_14_gram1335_run24 := by decide +kernel

private def box17503_14_gram1335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1335_run24.bind (run row17503Orientation.signs 4 0xa940a920a2858294))).map Grid.toRows)
private def box17503_14_gram1335_run32 : Option (Grid 11) := box17503_14_gram1335_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1335_run32_eq : (box17503_14_gram1335_run24.bind (run row17503Orientation.signs 4 0xa940a920a2858294)) = box17503_14_gram1335_run32 := by decide +kernel

private theorem box17503_14_gram1335_run : box17503_14_gram1333_right.bind (run row17503Orientation.signs 36 0xa940a920a2858294924390529381403142a0a980324043104298a285928582a042a09580a2859081403182a04310a28591844381403184a082a0a250431050a84381a08140818031) = box17503_14_gram1335_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa940a920a2858294924390529381403142a0a980324043104298a285928582a042a09580a2859081403182a04310a28591844381403184a082a0a250431050a84381a08140818031 box17503_14_gram1335_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa940a920a2858294924390529381403142a0a980324043104298a285928582a042a09580a2859081403182a04310a28591844381403184a0 box17503_14_gram1335_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa940a920a2858294924390529381403142a0a980324043104298a285928582a042a09580a2859081 box17503_14_gram1335_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa940a920a2858294924390529381403142a0a98032404310 box17503_14_gram1335_run24_eq (box17503_14_gram1335_run32_eq))))

def box17503_14_gram1335 : Tree 11 := .close 36 0xa940a920a2858294924390529381403142a0a980324043104298a285928582a042a09580a2859081403182a04310a28591844381403184a082a0a250431050a84381a08140818031
private theorem box17503_14_gram1335_checked : box17503_14_gram1335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1333_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1335_run (by decide +kernel)

def box17503_14_gram1333 : Tree 11 := .split 5 0x9041918484a040a1a081 1 8 (80881412316146) box17503_14_gram1334 box17503_14_gram1335
private theorem box17503_14_gram1333_checked : box17503_14_gram1333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1321_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1333_run box17503_14_gram1333_left_eq box17503_14_gram1333_right_eq box17503_14_gram1334_checked box17503_14_gram1335_checked

def box17503_14_gram1321 : Tree 11 := .split 1 0xa031 8 10 (-77382656350752) box17503_14_gram1322 box17503_14_gram1333
private theorem box17503_14_gram1321_checked : box17503_14_gram1321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1320_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1321_run box17503_14_gram1321_left_eq box17503_14_gram1321_right_eq box17503_14_gram1322_checked box17503_14_gram1333_checked

private def box17503_14_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1320_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box17503_14_gram1336_run0 : Option (Grid 11) := box17503_14_gram1336_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1336_run0_eq : (box17503_14_gram1320_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_14_gram1336_run0 := by decide +kernel

private theorem box17503_14_gram1336_run : box17503_14_gram1320_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_14_gram1336_run0 :=
  box17503_14_gram1336_run0_eq

private def box17503_14_gram1336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1336_run0 0 0 8 10 (-77382656350752) false).map Grid.toRows)
private def box17503_14_gram1336_left : Option (Grid 11) := box17503_14_gram1336_leftRows.map Grid.ofRows
private theorem box17503_14_gram1336_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1336_run0 0 0 8 10 (-77382656350752) false = box17503_14_gram1336_left := by decide +kernel

private def box17503_14_gram1336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1336_run0 0 0 8 10 (-77382656350752) true).map Grid.toRows)
private def box17503_14_gram1336_right : Option (Grid 11) := box17503_14_gram1336_rightRows.map Grid.ofRows
private theorem box17503_14_gram1336_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1336_run0 0 0 8 10 (-77382656350752) true = box17503_14_gram1336_right := by decide +kernel

private theorem box17503_14_gram1337_run : box17503_14_gram1336_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1336_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1336_left

private def box17503_14_gram1337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1336_left 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram1337_left : Option (Grid 11) := box17503_14_gram1337_leftRows.map Grid.ofRows
private theorem box17503_14_gram1337_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1336_left 0 0 1 8 (80881412316146) false = box17503_14_gram1337_left := by decide +kernel

private def box17503_14_gram1337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1336_left 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram1337_right : Option (Grid 11) := box17503_14_gram1337_rightRows.map Grid.ofRows
private theorem box17503_14_gram1337_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1336_left 0 0 1 8 (80881412316146) true = box17503_14_gram1337_right := by decide +kernel

private def box17503_14_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1337_left.bind (run row17503Orientation.signs 8 0x40818431a9804310a285918490814081843182a04310a285918490418431403182a04310a28591a460524381408184a082a050a8a08140818031))).map Grid.toRows)
private def box17503_14_gram1338_run0 : Option (Grid 11) := box17503_14_gram1338_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1338_run0_eq : (box17503_14_gram1337_left.bind (run row17503Orientation.signs 8 0x40818431a9804310a285918490814081843182a04310a285918490418431403182a04310a28591a460524381408184a082a050a8a08140818031)) = box17503_14_gram1338_run0 := by decide +kernel

private def box17503_14_gram1338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1338_run0.bind (run row17503Orientation.signs 8 0x40818431a9804310a285918490814081843182a04310a285918490418431403182a04310a28591a46052))).map Grid.toRows)
private def box17503_14_gram1338_run8 : Option (Grid 11) := box17503_14_gram1338_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1338_run8_eq : (box17503_14_gram1338_run0.bind (run row17503Orientation.signs 8 0x40818431a9804310a285918490814081843182a04310a285918490418431403182a04310a28591a46052)) = box17503_14_gram1338_run8 := by decide +kernel

private def box17503_14_gram1338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1338_run8.bind (run row17503Orientation.signs 8 0x40818431a9804310a285918490814081843182a04310a2859184))).map Grid.toRows)
private def box17503_14_gram1338_run16 : Option (Grid 11) := box17503_14_gram1338_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1338_run16_eq : (box17503_14_gram1338_run8.bind (run row17503Orientation.signs 8 0x40818431a9804310a285918490814081843182a04310a2859184)) = box17503_14_gram1338_run16 := by decide +kernel

private def box17503_14_gram1338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1338_run16.bind (run row17503Orientation.signs 5 0x40818431a9804310a285))).map Grid.toRows)
private def box17503_14_gram1338_run24 : Option (Grid 11) := box17503_14_gram1338_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1338_run24_eq : (box17503_14_gram1338_run16.bind (run row17503Orientation.signs 5 0x40818431a9804310a285)) = box17503_14_gram1338_run24 := by decide +kernel

private theorem box17503_14_gram1338_run : box17503_14_gram1337_left.bind (run row17503Orientation.signs 29 0x40818431a9804310a285918490814081843182a04310a285918490418431403182a04310a28591a460524381408184a082a050a8a08140818031) = box17503_14_gram1338_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x40818431a9804310a285918490814081843182a04310a285918490418431403182a04310a28591a460524381408184a082a050a8a08140818031 box17503_14_gram1338_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x40818431a9804310a285918490814081843182a04310a285918490418431403182a04310a28591a46052 box17503_14_gram1338_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x40818431a9804310a285918490814081843182a04310a2859184 box17503_14_gram1338_run16_eq (box17503_14_gram1338_run24_eq)))

private def box17503_14_gram1338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1338_run24 0 0 1 10 (188337404563329) false).map Grid.toRows)
private def box17503_14_gram1338_left : Option (Grid 11) := box17503_14_gram1338_leftRows.map Grid.ofRows
private theorem box17503_14_gram1338_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1338_run24 0 0 1 10 (188337404563329) false = box17503_14_gram1338_left := by decide +kernel

private def box17503_14_gram1338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1338_run24 0 0 1 10 (188337404563329) true).map Grid.toRows)
private def box17503_14_gram1338_right : Option (Grid 11) := box17503_14_gram1338_rightRows.map Grid.ofRows
private theorem box17503_14_gram1338_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1338_run24 0 0 1 10 (188337404563329) true = box17503_14_gram1338_right := by decide +kernel

private def box17503_14_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1338_left.bind (run row17503Orientation.signs 8 0xa940a920a2859084906260526032408184a082a032a0a31050a892a1a0814081843121a04310))).map Grid.toRows)
private def box17503_14_gram1339_run0 : Option (Grid 11) := box17503_14_gram1339_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1339_run0_eq : (box17503_14_gram1338_left.bind (run row17503Orientation.signs 8 0xa940a920a2859084906260526032408184a082a032a0a31050a892a1a0814081843121a04310)) = box17503_14_gram1339_run0 := by decide +kernel

private def box17503_14_gram1339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1339_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859084906260526032408184a082a032a0))).map Grid.toRows)
private def box17503_14_gram1339_run8 : Option (Grid 11) := box17503_14_gram1339_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1339_run8_eq : (box17503_14_gram1339_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859084906260526032408184a082a032a0)) = box17503_14_gram1339_run8 := by decide +kernel

private def box17503_14_gram1339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1339_run8.bind (run row17503Orientation.signs 3 0xa940a920a285))).map Grid.toRows)
private def box17503_14_gram1339_run16 : Option (Grid 11) := box17503_14_gram1339_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1339_run16_eq : (box17503_14_gram1339_run8.bind (run row17503Orientation.signs 3 0xa940a920a285)) = box17503_14_gram1339_run16 := by decide +kernel

private theorem box17503_14_gram1339_run : box17503_14_gram1338_left.bind (run row17503Orientation.signs 19 0xa940a920a2859084906260526032408184a082a032a0a31050a892a1a0814081843121a04310) = box17503_14_gram1339_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa940a920a2859084906260526032408184a082a032a0a31050a892a1a0814081843121a04310 box17503_14_gram1339_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa940a920a2859084906260526032408184a082a032a0 box17503_14_gram1339_run8_eq (box17503_14_gram1339_run16_eq))

def box17503_14_gram1339 : Tree 11 := .close 19 0xa940a920a2859084906260526032408184a082a032a0a31050a892a1a0814081843121a04310
private theorem box17503_14_gram1339_checked : box17503_14_gram1339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1338_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1339_run (by decide +kernel)

private def box17503_14_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1338_right.bind (run row17503Orientation.signs 8 0xa240429692a3a943938132a0648086a787a3a341a041))).map Grid.toRows)
private def box17503_14_gram1340_run0 : Option (Grid 11) := box17503_14_gram1340_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1340_run0_eq : (box17503_14_gram1338_right.bind (run row17503Orientation.signs 8 0xa240429692a3a943938132a0648086a787a3a341a041)) = box17503_14_gram1340_run0 := by decide +kernel

private def box17503_14_gram1340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1340_run0.bind (run row17503Orientation.signs 3 0xa240429692a3))).map Grid.toRows)
private def box17503_14_gram1340_run8 : Option (Grid 11) := box17503_14_gram1340_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1340_run8_eq : (box17503_14_gram1340_run0.bind (run row17503Orientation.signs 3 0xa240429692a3)) = box17503_14_gram1340_run8 := by decide +kernel

private theorem box17503_14_gram1340_run : box17503_14_gram1338_right.bind (run row17503Orientation.signs 11 0xa240429692a3a943938132a0648086a787a3a341a041) = box17503_14_gram1340_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa240429692a3a943938132a0648086a787a3a341a041 box17503_14_gram1340_run0_eq (box17503_14_gram1340_run8_eq)

def box17503_14_gram1340 : Tree 11 := .close 11 0xa240429692a3a943938132a0648086a787a3a341a041
private theorem box17503_14_gram1340_checked : box17503_14_gram1340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1338_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1340_run (by decide +kernel)

def box17503_14_gram1338 : Tree 11 := .split 29 0x40818431a9804310a285918490814081843182a04310a285918490418431403182a04310a28591a460524381408184a082a050a8a08140818031 1 10 (188337404563329) box17503_14_gram1339 box17503_14_gram1340
private theorem box17503_14_gram1338_checked : box17503_14_gram1338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1337_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1338_run box17503_14_gram1338_left_eq box17503_14_gram1338_right_eq box17503_14_gram1339_checked box17503_14_gram1340_checked

private def box17503_14_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1337_right.bind (run row17503Orientation.signs 2 0x91a48031))).map Grid.toRows)
private def box17503_14_gram1341_run0 : Option (Grid 11) := box17503_14_gram1341_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1341_run0_eq : (box17503_14_gram1337_right.bind (run row17503Orientation.signs 2 0x91a48031)) = box17503_14_gram1341_run0 := by decide +kernel

private theorem box17503_14_gram1341_run : box17503_14_gram1337_right.bind (run row17503Orientation.signs 2 0x91a48031) = box17503_14_gram1341_run0 :=
  box17503_14_gram1341_run0_eq

private def box17503_14_gram1341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1341_run0 0 0 1 10 (188337404563329) false).map Grid.toRows)
private def box17503_14_gram1341_left : Option (Grid 11) := box17503_14_gram1341_leftRows.map Grid.ofRows
private theorem box17503_14_gram1341_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1341_run0 0 0 1 10 (188337404563329) false = box17503_14_gram1341_left := by decide +kernel

private def box17503_14_gram1341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1341_run0 0 0 1 10 (188337404563329) true).map Grid.toRows)
private def box17503_14_gram1341_right : Option (Grid 11) := box17503_14_gram1341_rightRows.map Grid.ofRows
private theorem box17503_14_gram1341_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1341_run0 0 0 1 10 (188337404563329) true = box17503_14_gram1341_right := by decide +kernel

private def box17503_14_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1341_left.bind (run row17503Orientation.signs 8 0x908191a4a981904191a440a1a981a081))).map Grid.toRows)
private def box17503_14_gram1342_run0 : Option (Grid 11) := box17503_14_gram1342_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1342_run0_eq : (box17503_14_gram1341_left.bind (run row17503Orientation.signs 8 0x908191a4a981904191a440a1a981a081)) = box17503_14_gram1342_run0 := by decide +kernel

private theorem box17503_14_gram1342_run : box17503_14_gram1341_left.bind (run row17503Orientation.signs 8 0x908191a4a981904191a440a1a981a081) = box17503_14_gram1342_run0 :=
  box17503_14_gram1342_run0_eq

private def box17503_14_gram1342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1342_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram1342_left : Option (Grid 11) := box17503_14_gram1342_leftRows.map Grid.ofRows
private theorem box17503_14_gram1342_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1342_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram1342_left := by decide +kernel

private def box17503_14_gram1342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1342_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram1342_right : Option (Grid 11) := box17503_14_gram1342_rightRows.map Grid.ofRows
private theorem box17503_14_gram1342_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1342_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram1342_right := by decide +kernel

private def box17503_14_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1342_left.bind (run row17503Orientation.signs 8 0xa042408184a0429692a3a04232404296a285928582a042a0a980958064804310a285605293819081408182a0a25050a886a791a487a184a1a381a980))).map Grid.toRows)
private def box17503_14_gram1343_run0 : Option (Grid 11) := box17503_14_gram1343_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1343_run0_eq : (box17503_14_gram1342_left.bind (run row17503Orientation.signs 8 0xa042408184a0429692a3a04232404296a285928582a042a0a980958064804310a285605293819081408182a0a25050a886a791a487a184a1a381a980)) = box17503_14_gram1343_run0 := by decide +kernel

private def box17503_14_gram1343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1343_run0.bind (run row17503Orientation.signs 8 0xa042408184a0429692a3a04232404296a285928582a042a0a980958064804310a285605293819081408182a0))).map Grid.toRows)
private def box17503_14_gram1343_run8 : Option (Grid 11) := box17503_14_gram1343_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1343_run8_eq : (box17503_14_gram1343_run0.bind (run row17503Orientation.signs 8 0xa042408184a0429692a3a04232404296a285928582a042a0a980958064804310a285605293819081408182a0)) = box17503_14_gram1343_run8 := by decide +kernel

private def box17503_14_gram1343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1343_run8.bind (run row17503Orientation.signs 8 0xa042408184a0429692a3a04232404296a285928582a042a0a9809580))).map Grid.toRows)
private def box17503_14_gram1343_run16 : Option (Grid 11) := box17503_14_gram1343_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1343_run16_eq : (box17503_14_gram1343_run8.bind (run row17503Orientation.signs 8 0xa042408184a0429692a3a04232404296a285928582a042a0a9809580)) = box17503_14_gram1343_run16 := by decide +kernel

private def box17503_14_gram1343_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1343_run16.bind (run row17503Orientation.signs 6 0xa042408184a0429692a3a042))).map Grid.toRows)
private def box17503_14_gram1343_run24 : Option (Grid 11) := box17503_14_gram1343_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1343_run24_eq : (box17503_14_gram1343_run16.bind (run row17503Orientation.signs 6 0xa042408184a0429692a3a042)) = box17503_14_gram1343_run24 := by decide +kernel

private theorem box17503_14_gram1343_run : box17503_14_gram1342_left.bind (run row17503Orientation.signs 30 0xa042408184a0429692a3a04232404296a285928582a042a0a980958064804310a285605293819081408182a0a25050a886a791a487a184a1a381a980) = box17503_14_gram1343_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa042408184a0429692a3a04232404296a285928582a042a0a980958064804310a285605293819081408182a0a25050a886a791a487a184a1a381a980 box17503_14_gram1343_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa042408184a0429692a3a04232404296a285928582a042a0a980958064804310a285605293819081408182a0 box17503_14_gram1343_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa042408184a0429692a3a04232404296a285928582a042a0a9809580 box17503_14_gram1343_run16_eq (box17503_14_gram1343_run24_eq)))

def box17503_14_gram1343 : Tree 11 := .close 30 0xa042408184a0429692a3a04232404296a285928582a042a0a980958064804310a285605293819081408182a0a25050a886a791a487a184a1a381a980
private theorem box17503_14_gram1343_checked : box17503_14_gram1343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1342_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1343_run (by decide +kernel)

private def box17503_14_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1342_right.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908195a891a4a92092859062a9809580a2859285908182a021a0a2859184605284a082a09580a25050a8a081))).map Grid.toRows)
private def box17503_14_gram1344_run0 : Option (Grid 11) := box17503_14_gram1344_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1344_run0_eq : (box17503_14_gram1342_right.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908195a891a4a92092859062a9809580a2859285908182a021a0a2859184605284a082a09580a25050a8a081)) = box17503_14_gram1344_run0 := by decide +kernel

private def box17503_14_gram1344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1344_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908195a891a4a92092859062a9809580a2859285908182a021a0a285))).map Grid.toRows)
private def box17503_14_gram1344_run8 : Option (Grid 11) := box17503_14_gram1344_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1344_run8_eq : (box17503_14_gram1344_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908195a891a4a92092859062a9809580a2859285908182a021a0a285)) = box17503_14_gram1344_run8 := by decide +kernel

private def box17503_14_gram1344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1344_run8.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908195a891a4a92092859062))).map Grid.toRows)
private def box17503_14_gram1344_run16 : Option (Grid 11) := box17503_14_gram1344_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1344_run16_eq : (box17503_14_gram1344_run8.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908195a891a4a92092859062)) = box17503_14_gram1344_run16 := by decide +kernel

private def box17503_14_gram1344_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1344_run16.bind (run row17503Orientation.signs 2 0x90a29052))).map Grid.toRows)
private def box17503_14_gram1344_run24 : Option (Grid 11) := box17503_14_gram1344_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1344_run24_eq : (box17503_14_gram1344_run16.bind (run row17503Orientation.signs 2 0x90a29052)) = box17503_14_gram1344_run24 := by decide +kernel

private theorem box17503_14_gram1344_run : box17503_14_gram1342_right.bind (run row17503Orientation.signs 26 0x90a2905292a1a981908195a891a4a92092859062a9809580a2859285908182a021a0a2859184605284a082a09580a25050a8a081) = box17503_14_gram1344_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x90a2905292a1a981908195a891a4a92092859062a9809580a2859285908182a021a0a2859184605284a082a09580a25050a8a081 box17503_14_gram1344_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x90a2905292a1a981908195a891a4a92092859062a9809580a2859285908182a021a0a285 box17503_14_gram1344_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x90a2905292a1a981908195a891a4a92092859062 box17503_14_gram1344_run16_eq (box17503_14_gram1344_run24_eq)))

def box17503_14_gram1344 : Tree 11 := .close 26 0x90a2905292a1a981908195a891a4a92092859062a9809580a2859285908182a021a0a2859184605284a082a09580a25050a8a081
private theorem box17503_14_gram1344_checked : box17503_14_gram1344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1342_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1344_run (by decide +kernel)

def box17503_14_gram1342 : Tree 11 := .split 8 0x908191a4a981904191a440a1a981a081 8 10 (-89710961707705) box17503_14_gram1343 box17503_14_gram1344
private theorem box17503_14_gram1342_checked : box17503_14_gram1342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1341_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1342_run box17503_14_gram1342_left_eq box17503_14_gram1342_right_eq box17503_14_gram1343_checked box17503_14_gram1344_checked

private def box17503_14_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1341_right.bind (run row17503Orientation.signs 8 0xa0424296a28592a3a9419180824032403210429690629381927142a021a0a28591a4978182a0a9806480a285608460529081904184a082a050a886a791a4718387a184a143a140a1a981a271a341a041a031))).map Grid.toRows)
private def box17503_14_gram1345_run0 : Option (Grid 11) := box17503_14_gram1345_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1345_run0_eq : (box17503_14_gram1341_right.bind (run row17503Orientation.signs 8 0xa0424296a28592a3a9419180824032403210429690629381927142a021a0a28591a4978182a0a9806480a285608460529081904184a082a050a886a791a4718387a184a143a140a1a981a271a341a041a031)) = box17503_14_gram1345_run0 := by decide +kernel

private def box17503_14_gram1345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1345_run0.bind (run row17503Orientation.signs 8 0xa0424296a28592a3a9419180824032403210429690629381927142a021a0a28591a4978182a0a9806480a285608460529081904184a082a050a886a791a4718387a1))).map Grid.toRows)
private def box17503_14_gram1345_run8 : Option (Grid 11) := box17503_14_gram1345_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1345_run8_eq : (box17503_14_gram1345_run0.bind (run row17503Orientation.signs 8 0xa0424296a28592a3a9419180824032403210429690629381927142a021a0a28591a4978182a0a9806480a285608460529081904184a082a050a886a791a4718387a1)) = box17503_14_gram1345_run8 := by decide +kernel

private def box17503_14_gram1345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1345_run8.bind (run row17503Orientation.signs 8 0xa0424296a28592a3a9419180824032403210429690629381927142a021a0a28591a4978182a0a9806480a285608460529081))).map Grid.toRows)
private def box17503_14_gram1345_run16 : Option (Grid 11) := box17503_14_gram1345_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1345_run16_eq : (box17503_14_gram1345_run8.bind (run row17503Orientation.signs 8 0xa0424296a28592a3a9419180824032403210429690629381927142a021a0a28591a4978182a0a9806480a285608460529081)) = box17503_14_gram1345_run16 := by decide +kernel

private def box17503_14_gram1345_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1345_run16.bind (run row17503Orientation.signs 8 0xa0424296a28592a3a9419180824032403210429690629381927142a021a0a28591a4))).map Grid.toRows)
private def box17503_14_gram1345_run24 : Option (Grid 11) := box17503_14_gram1345_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1345_run24_eq : (box17503_14_gram1345_run16.bind (run row17503Orientation.signs 8 0xa0424296a28592a3a9419180824032403210429690629381927142a021a0a28591a4)) = box17503_14_gram1345_run24 := by decide +kernel

private def box17503_14_gram1345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1345_run24.bind (run row17503Orientation.signs 8 0xa0424296a28592a3a9419180824032403210))).map Grid.toRows)
private def box17503_14_gram1345_run32 : Option (Grid 11) := box17503_14_gram1345_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1345_run32_eq : (box17503_14_gram1345_run24.bind (run row17503Orientation.signs 8 0xa0424296a28592a3a9419180824032403210)) = box17503_14_gram1345_run32 := by decide +kernel

private def box17503_14_gram1345_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1345_run32.bind (run row17503Orientation.signs 1 0xa042))).map Grid.toRows)
private def box17503_14_gram1345_run40 : Option (Grid 11) := box17503_14_gram1345_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1345_run40_eq : (box17503_14_gram1345_run32.bind (run row17503Orientation.signs 1 0xa042)) = box17503_14_gram1345_run40 := by decide +kernel

private theorem box17503_14_gram1345_run : box17503_14_gram1341_right.bind (run row17503Orientation.signs 41 0xa0424296a28592a3a9419180824032403210429690629381927142a021a0a28591a4978182a0a9806480a285608460529081904184a082a050a886a791a4718387a184a143a140a1a981a271a341a041a031) = box17503_14_gram1345_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa0424296a28592a3a9419180824032403210429690629381927142a021a0a28591a4978182a0a9806480a285608460529081904184a082a050a886a791a4718387a184a143a140a1a981a271a341a041a031 box17503_14_gram1345_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa0424296a28592a3a9419180824032403210429690629381927142a021a0a28591a4978182a0a9806480a285608460529081904184a082a050a886a791a4718387a1 box17503_14_gram1345_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa0424296a28592a3a9419180824032403210429690629381927142a021a0a28591a4978182a0a9806480a285608460529081 box17503_14_gram1345_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa0424296a28592a3a9419180824032403210429690629381927142a021a0a28591a4 box17503_14_gram1345_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa0424296a28592a3a9419180824032403210 box17503_14_gram1345_run32_eq (box17503_14_gram1345_run40_eq)))))

def box17503_14_gram1345 : Tree 11 := .close 41 0xa0424296a28592a3a9419180824032403210429690629381927142a021a0a28591a4978182a0a9806480a285608460529081904184a082a050a886a791a4718387a184a143a140a1a981a271a341a041a031
private theorem box17503_14_gram1345_checked : box17503_14_gram1345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1341_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1345_run (by decide +kernel)

def box17503_14_gram1341 : Tree 11 := .split 2 0x91a48031 1 10 (188337404563329) box17503_14_gram1342 box17503_14_gram1345
private theorem box17503_14_gram1341_checked : box17503_14_gram1341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1337_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1341_run box17503_14_gram1341_left_eq box17503_14_gram1341_right_eq box17503_14_gram1342_checked box17503_14_gram1345_checked

def box17503_14_gram1337 : Tree 11 := .split 0 0x0 1 8 (80881412316146) box17503_14_gram1338 box17503_14_gram1341
private theorem box17503_14_gram1337_checked : box17503_14_gram1337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1336_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1337_run box17503_14_gram1337_left_eq box17503_14_gram1337_right_eq box17503_14_gram1338_checked box17503_14_gram1341_checked

private def box17503_14_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1336_right.bind (run row17503Orientation.signs 4 0x84a0431040a1a081))).map Grid.toRows)
private def box17503_14_gram1346_run0 : Option (Grid 11) := box17503_14_gram1346_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1346_run0_eq : (box17503_14_gram1336_right.bind (run row17503Orientation.signs 4 0x84a0431040a1a081)) = box17503_14_gram1346_run0 := by decide +kernel

private theorem box17503_14_gram1346_run : box17503_14_gram1336_right.bind (run row17503Orientation.signs 4 0x84a0431040a1a081) = box17503_14_gram1346_run0 :=
  box17503_14_gram1346_run0_eq

private def box17503_14_gram1346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1346_run0 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram1346_left : Option (Grid 11) := box17503_14_gram1346_leftRows.map Grid.ofRows
private theorem box17503_14_gram1346_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1346_run0 0 0 1 8 (80881412316146) false = box17503_14_gram1346_left := by decide +kernel

private def box17503_14_gram1346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1346_run0 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram1346_right : Option (Grid 11) := box17503_14_gram1346_rightRows.map Grid.ofRows
private theorem box17503_14_gram1346_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1346_run0 0 0 1 8 (80881412316146) true = box17503_14_gram1346_right := by decide +kernel

private def box17503_14_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1346_left.bind (run row17503Orientation.signs 8 0x8094905280419231403184a032a021a09580431050a8a2859384918490844381904180418431403184a082a0a250a310431050a84381a081408184318031))).map Grid.toRows)
private def box17503_14_gram1347_run0 : Option (Grid 11) := box17503_14_gram1347_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1347_run0_eq : (box17503_14_gram1346_left.bind (run row17503Orientation.signs 8 0x8094905280419231403184a032a021a09580431050a8a2859384918490844381904180418431403184a082a0a250a310431050a84381a081408184318031)) = box17503_14_gram1347_run0 := by decide +kernel

private def box17503_14_gram1347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1347_run0.bind (run row17503Orientation.signs 8 0x8094905280419231403184a032a021a09580431050a8a2859384918490844381904180418431403184a082a0a250))).map Grid.toRows)
private def box17503_14_gram1347_run8 : Option (Grid 11) := box17503_14_gram1347_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1347_run8_eq : (box17503_14_gram1347_run0.bind (run row17503Orientation.signs 8 0x8094905280419231403184a032a021a09580431050a8a2859384918490844381904180418431403184a082a0a250)) = box17503_14_gram1347_run8 := by decide +kernel

private def box17503_14_gram1347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1347_run8.bind (run row17503Orientation.signs 8 0x8094905280419231403184a032a021a09580431050a8a285938491849084))).map Grid.toRows)
private def box17503_14_gram1347_run16 : Option (Grid 11) := box17503_14_gram1347_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1347_run16_eq : (box17503_14_gram1347_run8.bind (run row17503Orientation.signs 8 0x8094905280419231403184a032a021a09580431050a8a285938491849084)) = box17503_14_gram1347_run16 := by decide +kernel

private def box17503_14_gram1347_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1347_run16.bind (run row17503Orientation.signs 7 0x8094905280419231403184a032a0))).map Grid.toRows)
private def box17503_14_gram1347_run24 : Option (Grid 11) := box17503_14_gram1347_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1347_run24_eq : (box17503_14_gram1347_run16.bind (run row17503Orientation.signs 7 0x8094905280419231403184a032a0)) = box17503_14_gram1347_run24 := by decide +kernel

private theorem box17503_14_gram1347_run : box17503_14_gram1346_left.bind (run row17503Orientation.signs 31 0x8094905280419231403184a032a021a09580431050a8a2859384918490844381904180418431403184a082a0a250a310431050a84381a081408184318031) = box17503_14_gram1347_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8094905280419231403184a032a021a09580431050a8a2859384918490844381904180418431403184a082a0a250a310431050a84381a081408184318031 box17503_14_gram1347_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8094905280419231403184a032a021a09580431050a8a2859384918490844381904180418431403184a082a0a250 box17503_14_gram1347_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905280419231403184a032a021a09580431050a8a285938491849084 box17503_14_gram1347_run16_eq (box17503_14_gram1347_run24_eq)))

def box17503_14_gram1347 : Tree 11 := .close 31 0x8094905280419231403184a032a021a09580431050a8a2859384918490844381904180418431403184a082a0a250a310431050a84381a081408184318031
private theorem box17503_14_gram1347_checked : box17503_14_gram1347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1346_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1347_run (by decide +kernel)

private def box17503_14_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1346_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a0818031))).map Grid.toRows)
private def box17503_14_gram1348_run0 : Option (Grid 11) := box17503_14_gram1348_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1348_run0_eq : (box17503_14_gram1346_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a0818031)) = box17503_14_gram1348_run0 := by decide +kernel

private theorem box17503_14_gram1348_run : box17503_14_gram1346_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a0818031) = box17503_14_gram1348_run0 :=
  box17503_14_gram1348_run0_eq

private def box17503_14_gram1348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1348_run0 0 0 1 10 (188337404563329) false).map Grid.toRows)
private def box17503_14_gram1348_left : Option (Grid 11) := box17503_14_gram1348_leftRows.map Grid.ofRows
private theorem box17503_14_gram1348_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1348_run0 0 0 1 10 (188337404563329) false = box17503_14_gram1348_left := by decide +kernel

private def box17503_14_gram1348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1348_run0 0 0 1 10 (188337404563329) true).map Grid.toRows)
private def box17503_14_gram1348_right : Option (Grid 11) := box17503_14_gram1348_rightRows.map Grid.ofRows
private theorem box17503_14_gram1348_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1348_run0 0 0 1 10 (188337404563329) true = box17503_14_gram1348_right := by decide +kernel

private def box17503_14_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1348_left.bind (run row17503Orientation.signs 8 0x809490a29052958092a892a3a9439381a980a285918490844381904184a082a032a0a310431050a891a440a1a081))).map Grid.toRows)
private def box17503_14_gram1349_run0 : Option (Grid 11) := box17503_14_gram1349_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1349_run0_eq : (box17503_14_gram1348_left.bind (run row17503Orientation.signs 8 0x809490a29052958092a892a3a9439381a980a285918490844381904184a082a032a0a310431050a891a440a1a081)) = box17503_14_gram1349_run0 := by decide +kernel

private def box17503_14_gram1349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1349_run0.bind (run row17503Orientation.signs 8 0x809490a29052958092a892a3a9439381a980a285918490844381904184a0))).map Grid.toRows)
private def box17503_14_gram1349_run8 : Option (Grid 11) := box17503_14_gram1349_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1349_run8_eq : (box17503_14_gram1349_run0.bind (run row17503Orientation.signs 8 0x809490a29052958092a892a3a9439381a980a285918490844381904184a0)) = box17503_14_gram1349_run8 := by decide +kernel

private def box17503_14_gram1349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1349_run8.bind (run row17503Orientation.signs 7 0x809490a29052958092a892a3a943))).map Grid.toRows)
private def box17503_14_gram1349_run16 : Option (Grid 11) := box17503_14_gram1349_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1349_run16_eq : (box17503_14_gram1349_run8.bind (run row17503Orientation.signs 7 0x809490a29052958092a892a3a943)) = box17503_14_gram1349_run16 := by decide +kernel

private theorem box17503_14_gram1349_run : box17503_14_gram1348_left.bind (run row17503Orientation.signs 23 0x809490a29052958092a892a3a9439381a980a285918490844381904184a082a032a0a310431050a891a440a1a081) = box17503_14_gram1349_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a29052958092a892a3a9439381a980a285918490844381904184a082a032a0a310431050a891a440a1a081 box17503_14_gram1349_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a29052958092a892a3a9439381a980a285918490844381904184a0 box17503_14_gram1349_run8_eq (box17503_14_gram1349_run16_eq))

def box17503_14_gram1349 : Tree 11 := .close 23 0x809490a29052958092a892a3a9439381a980a285918490844381904184a082a032a0a310431050a891a440a1a081
private theorem box17503_14_gram1349_checked : box17503_14_gram1349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1348_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1349_run (by decide +kernel)

private def box17503_14_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1348_right.bind (run row17503Orientation.signs 8 0x87a354a360524381843184a054a082a0a310431053a850a840a1a041a310))).map Grid.toRows)
private def box17503_14_gram1350_run0 : Option (Grid 11) := box17503_14_gram1350_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1350_run0_eq : (box17503_14_gram1348_right.bind (run row17503Orientation.signs 8 0x87a354a360524381843184a054a082a0a310431053a850a840a1a041a310)) = box17503_14_gram1350_run0 := by decide +kernel

private def box17503_14_gram1350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1350_run0.bind (run row17503Orientation.signs 7 0x87a354a360524381843184a054a0))).map Grid.toRows)
private def box17503_14_gram1350_run8 : Option (Grid 11) := box17503_14_gram1350_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1350_run8_eq : (box17503_14_gram1350_run0.bind (run row17503Orientation.signs 7 0x87a354a360524381843184a054a0)) = box17503_14_gram1350_run8 := by decide +kernel

private theorem box17503_14_gram1350_run : box17503_14_gram1348_right.bind (run row17503Orientation.signs 15 0x87a354a360524381843184a054a082a0a310431053a850a840a1a041a310) = box17503_14_gram1350_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x87a354a360524381843184a054a082a0a310431053a850a840a1a041a310 box17503_14_gram1350_run0_eq (box17503_14_gram1350_run8_eq)

private def box17503_14_gram1350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1350_run8 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram1350_left : Option (Grid 11) := box17503_14_gram1350_leftRows.map Grid.ofRows
private theorem box17503_14_gram1350_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1350_run8 0 0 8 10 (-65054350993799) false = box17503_14_gram1350_left := by decide +kernel

private def box17503_14_gram1350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1350_run8 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram1350_right : Option (Grid 11) := box17503_14_gram1350_rightRows.map Grid.ofRows
private theorem box17503_14_gram1350_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1350_run8 0 0 8 10 (-65054350993799) true = box17503_14_gram1350_right := by decide +kernel

private def box17503_14_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1350_left.bind (run row17503Orientation.signs 8 0x321032a882a521a4a25321a0a2403240429692859543938142a0648053a886a7a285918487a184a0))).map Grid.toRows)
private def box17503_14_gram1351_run0 : Option (Grid 11) := box17503_14_gram1351_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1351_run0_eq : (box17503_14_gram1350_left.bind (run row17503Orientation.signs 8 0x321032a882a521a4a25321a0a2403240429692859543938142a0648053a886a7a285918487a184a0)) = box17503_14_gram1351_run0 := by decide +kernel

private def box17503_14_gram1351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1351_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a4a25321a0a24032404296928595439381))).map Grid.toRows)
private def box17503_14_gram1351_run8 : Option (Grid 11) := box17503_14_gram1351_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1351_run8_eq : (box17503_14_gram1351_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a4a25321a0a24032404296928595439381)) = box17503_14_gram1351_run8 := by decide +kernel

private def box17503_14_gram1351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1351_run8.bind (run row17503Orientation.signs 4 0x321032a882a521a4))).map Grid.toRows)
private def box17503_14_gram1351_run16 : Option (Grid 11) := box17503_14_gram1351_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1351_run16_eq : (box17503_14_gram1351_run8.bind (run row17503Orientation.signs 4 0x321032a882a521a4)) = box17503_14_gram1351_run16 := by decide +kernel

private theorem box17503_14_gram1351_run : box17503_14_gram1350_left.bind (run row17503Orientation.signs 20 0x321032a882a521a4a25321a0a2403240429692859543938142a0648053a886a7a285918487a184a0) = box17503_14_gram1351_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a882a521a4a25321a0a2403240429692859543938142a0648053a886a7a285918487a184a0 box17503_14_gram1351_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a882a521a4a25321a0a24032404296928595439381 box17503_14_gram1351_run8_eq (box17503_14_gram1351_run16_eq))

def box17503_14_gram1351 : Tree 11 := .close 20 0x321032a882a521a4a25321a0a2403240429692859543938142a0648053a886a7a285918487a184a0
private theorem box17503_14_gram1351_checked : box17503_14_gram1351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1350_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1351_run (by decide +kernel)

private def box17503_14_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1350_right.bind (run row17503Orientation.signs 8 0x91828291928192318231213032a993a8a2859184a943a9819381438184a082a032a0a3104310918440a1a08184a0))).map Grid.toRows)
private def box17503_14_gram1352_run0 : Option (Grid 11) := box17503_14_gram1352_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1352_run0_eq : (box17503_14_gram1350_right.bind (run row17503Orientation.signs 8 0x91828291928192318231213032a993a8a2859184a943a9819381438184a082a032a0a3104310918440a1a08184a0)) = box17503_14_gram1352_run0 := by decide +kernel

private def box17503_14_gram1352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1352_run0.bind (run row17503Orientation.signs 8 0x91828291928192318231213032a993a8a2859184a943a9819381438184a0))).map Grid.toRows)
private def box17503_14_gram1352_run8 : Option (Grid 11) := box17503_14_gram1352_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1352_run8_eq : (box17503_14_gram1352_run0.bind (run row17503Orientation.signs 8 0x91828291928192318231213032a993a8a2859184a943a9819381438184a0)) = box17503_14_gram1352_run8 := by decide +kernel

private def box17503_14_gram1352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1352_run8.bind (run row17503Orientation.signs 7 0x91828291928192318231213032a9))).map Grid.toRows)
private def box17503_14_gram1352_run16 : Option (Grid 11) := box17503_14_gram1352_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1352_run16_eq : (box17503_14_gram1352_run8.bind (run row17503Orientation.signs 7 0x91828291928192318231213032a9)) = box17503_14_gram1352_run16 := by decide +kernel

private theorem box17503_14_gram1352_run : box17503_14_gram1350_right.bind (run row17503Orientation.signs 23 0x91828291928192318231213032a993a8a2859184a943a9819381438184a082a032a0a3104310918440a1a08184a0) = box17503_14_gram1352_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x91828291928192318231213032a993a8a2859184a943a9819381438184a082a032a0a3104310918440a1a08184a0 box17503_14_gram1352_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x91828291928192318231213032a993a8a2859184a943a9819381438184a0 box17503_14_gram1352_run8_eq (box17503_14_gram1352_run16_eq))

def box17503_14_gram1352 : Tree 11 := .close 23 0x91828291928192318231213032a993a8a2859184a943a9819381438184a082a032a0a3104310918440a1a08184a0
private theorem box17503_14_gram1352_checked : box17503_14_gram1352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1350_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1352_run (by decide +kernel)

def box17503_14_gram1350 : Tree 11 := .split 15 0x87a354a360524381843184a054a082a0a310431053a850a840a1a041a310 8 10 (-65054350993799) box17503_14_gram1351 box17503_14_gram1352
private theorem box17503_14_gram1350_checked : box17503_14_gram1350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1348_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1350_run box17503_14_gram1350_left_eq box17503_14_gram1350_right_eq box17503_14_gram1351_checked box17503_14_gram1352_checked

def box17503_14_gram1348 : Tree 11 := .split 8 0xa28582a0a28582a0a28582a0a0818031 1 10 (188337404563329) box17503_14_gram1349 box17503_14_gram1350
private theorem box17503_14_gram1348_checked : box17503_14_gram1348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1346_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1348_run box17503_14_gram1348_left_eq box17503_14_gram1348_right_eq box17503_14_gram1349_checked box17503_14_gram1350_checked

def box17503_14_gram1346 : Tree 11 := .split 4 0x84a0431040a1a081 1 8 (80881412316146) box17503_14_gram1347 box17503_14_gram1348
private theorem box17503_14_gram1346_checked : box17503_14_gram1346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1336_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1346_run box17503_14_gram1346_left_eq box17503_14_gram1346_right_eq box17503_14_gram1347_checked box17503_14_gram1348_checked

def box17503_14_gram1336 : Tree 11 := .split 2 0xa041a031 8 10 (-77382656350752) box17503_14_gram1337 box17503_14_gram1346
private theorem box17503_14_gram1336_checked : box17503_14_gram1336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1320_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1336_run box17503_14_gram1336_left_eq box17503_14_gram1336_right_eq box17503_14_gram1337_checked box17503_14_gram1346_checked

def box17503_14_gram1320 : Tree 11 := .split 1 0x8031 1 10 (176009099206376) box17503_14_gram1321 box17503_14_gram1336
private theorem box17503_14_gram1320_checked : box17503_14_gram1320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1316_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1320_run box17503_14_gram1320_left_eq box17503_14_gram1320_right_eq box17503_14_gram1321_checked box17503_14_gram1336_checked

def box17503_14_gram1316 : Tree 11 := .split 0 0x0 1 8 (56924552795319) box17503_14_gram1317 box17503_14_gram1320
private theorem box17503_14_gram1316_checked : box17503_14_gram1316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1315_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1316_run box17503_14_gram1316_left_eq box17503_14_gram1316_right_eq box17503_14_gram1317_checked box17503_14_gram1320_checked

private theorem box17503_14_gram1353_run : box17503_14_gram1315_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1315_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1315_right

private def box17503_14_gram1353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1315_right 0 0 1 8 (56924552795319) false).map Grid.toRows)
private def box17503_14_gram1353_left : Option (Grid 11) := box17503_14_gram1353_leftRows.map Grid.ofRows
private theorem box17503_14_gram1353_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1315_right 0 0 1 8 (56924552795319) false = box17503_14_gram1353_left := by decide +kernel

private def box17503_14_gram1353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1315_right 0 0 1 8 (56924552795319) true).map Grid.toRows)
private def box17503_14_gram1353_right : Option (Grid 11) := box17503_14_gram1353_rightRows.map Grid.ofRows
private theorem box17503_14_gram1353_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1315_right 0 0 1 8 (56924552795319) true = box17503_14_gram1353_right := by decide +kernel

private def box17503_14_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1353_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081))).map Grid.toRows)
private def box17503_14_gram1354_run0 : Option (Grid 11) := box17503_14_gram1354_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1354_run0_eq : (box17503_14_gram1353_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081)) = box17503_14_gram1354_run0 := by decide +kernel

private theorem box17503_14_gram1354_run : box17503_14_gram1353_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081) = box17503_14_gram1354_run0 :=
  box17503_14_gram1354_run0_eq

def box17503_14_gram1354 : Tree 11 := .close 7 0x8041403184a0431040a14381a081
private theorem box17503_14_gram1354_checked : box17503_14_gram1354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1353_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1354_run (by decide +kernel)

private def box17503_14_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1353_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_14_gram1355_run0 : Option (Grid 11) := box17503_14_gram1355_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1355_run0_eq : (box17503_14_gram1353_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_14_gram1355_run0 := by decide +kernel

private theorem box17503_14_gram1355_run : box17503_14_gram1353_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_14_gram1355_run0 :=
  box17503_14_gram1355_run0_eq

private def box17503_14_gram1355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1355_run0 0 0 1 10 (176009099206376) false).map Grid.toRows)
private def box17503_14_gram1355_left : Option (Grid 11) := box17503_14_gram1355_leftRows.map Grid.ofRows
private theorem box17503_14_gram1355_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1355_run0 0 0 1 10 (176009099206376) false = box17503_14_gram1355_left := by decide +kernel

private def box17503_14_gram1355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1355_run0 0 0 1 10 (176009099206376) true).map Grid.toRows)
private def box17503_14_gram1355_right : Option (Grid 11) := box17503_14_gram1355_rightRows.map Grid.ofRows
private theorem box17503_14_gram1355_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1355_run0 0 0 1 10 (176009099206376) true = box17503_14_gram1355_right := by decide +kernel

private def box17503_14_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1355_left.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a341804184319031403184a082a0a250a840431050a8938480418431403184a0a840431080418431403184a081a043109184804140314381a08184a081a0431040a1a081))).map Grid.toRows)
private def box17503_14_gram1356_run0 : Option (Grid 11) := box17503_14_gram1356_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1356_run0_eq : (box17503_14_gram1355_left.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a341804184319031403184a082a0a250a840431050a8938480418431403184a0a840431080418431403184a081a043109184804140314381a08184a081a0431040a1a081)) = box17503_14_gram1356_run0 := by decide +kernel

private def box17503_14_gram1356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1356_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a341804184319031403184a082a0a250a840431050a8938480418431403184a0a840431080418431403184a081a0431091848041))).map Grid.toRows)
private def box17503_14_gram1356_run8 : Option (Grid 11) := box17503_14_gram1356_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1356_run8_eq : (box17503_14_gram1356_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a341804184319031403184a082a0a250a840431050a8938480418431403184a0a840431080418431403184a081a0431091848041)) = box17503_14_gram1356_run8 := by decide +kernel

private def box17503_14_gram1356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1356_run8.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a341804184319031403184a082a0a250a840431050a8938480418431403184a0a8404310))).map Grid.toRows)
private def box17503_14_gram1356_run16 : Option (Grid 11) := box17503_14_gram1356_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1356_run16_eq : (box17503_14_gram1356_run8.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a341804184319031403184a082a0a250a840431050a8938480418431403184a0a8404310)) = box17503_14_gram1356_run16 := by decide +kernel

private def box17503_14_gram1356_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1356_run16.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a341804184319031403184a082a0a250a8404310))).map Grid.toRows)
private def box17503_14_gram1356_run24 : Option (Grid 11) := box17503_14_gram1356_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1356_run24_eq : (box17503_14_gram1356_run16.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a341804184319031403184a082a0a250a8404310)) = box17503_14_gram1356_run24 := by decide +kernel

private def box17503_14_gram1356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1356_run24.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a3418041))).map Grid.toRows)
private def box17503_14_gram1356_run32 : Option (Grid 11) := box17503_14_gram1356_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1356_run32_eq : (box17503_14_gram1356_run24.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a3418041)) = box17503_14_gram1356_run32 := by decide +kernel

private def box17503_14_gram1356_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1356_run32.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a285))).map Grid.toRows)
private def box17503_14_gram1356_run40 : Option (Grid 11) := box17503_14_gram1356_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1356_run40_eq : (box17503_14_gram1356_run32.bind (run row17503Orientation.signs 8 0x9052923132a021a0958095a850a8a285)) = box17503_14_gram1356_run40 := by decide +kernel

private theorem box17503_14_gram1356_run : box17503_14_gram1355_left.bind (run row17503Orientation.signs 48 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a341804184319031403184a082a0a250a840431050a8938480418431403184a0a840431080418431403184a081a043109184804140314381a08184a081a0431040a1a081) = box17503_14_gram1356_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a341804184319031403184a082a0a250a840431050a8938480418431403184a0a840431080418431403184a081a043109184804140314381a08184a081a0431040a1a081 box17503_14_gram1356_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a341804184319031403184a082a0a250a840431050a8938480418431403184a0a840431080418431403184a081a0431091848041 box17503_14_gram1356_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a341804184319031403184a082a0a250a840431050a8938480418431403184a0a8404310 box17503_14_gram1356_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a341804184319031403184a082a0a250a8404310 box17503_14_gram1356_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a3418041 box17503_14_gram1356_run32_eq (box17503_14_gram1356_run40_eq)))))

def box17503_14_gram1356 : Tree 11 := .close 48 0x9052923132a021a0958095a850a8a2859384918490848143a9814381a341804184319031403184a082a0a250a840431050a8938480418431403184a0a840431080418431403184a081a043109184804140314381a08184a081a0431040a1a081
private theorem box17503_14_gram1356_checked : box17503_14_gram1356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1355_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1356_run (by decide +kernel)

private def box17503_14_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1355_right.bind (run row17503Orientation.signs 7 0x90419184438184a040a1a081a041))).map Grid.toRows)
private def box17503_14_gram1357_run0 : Option (Grid 11) := box17503_14_gram1357_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1357_run0_eq : (box17503_14_gram1355_right.bind (run row17503Orientation.signs 7 0x90419184438184a040a1a081a041)) = box17503_14_gram1357_run0 := by decide +kernel

private theorem box17503_14_gram1357_run : box17503_14_gram1355_right.bind (run row17503Orientation.signs 7 0x90419184438184a040a1a081a041) = box17503_14_gram1357_run0 :=
  box17503_14_gram1357_run0_eq

private def box17503_14_gram1357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1357_run0 0 0 8 10 (-28069434922940) false).map Grid.toRows)
private def box17503_14_gram1357_left : Option (Grid 11) := box17503_14_gram1357_leftRows.map Grid.ofRows
private theorem box17503_14_gram1357_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1357_run0 0 0 8 10 (-28069434922940) false = box17503_14_gram1357_left := by decide +kernel

private def box17503_14_gram1357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1357_run0 0 0 8 10 (-28069434922940) true).map Grid.toRows)
private def box17503_14_gram1357_right : Option (Grid 11) := box17503_14_gram1357_rightRows.map Grid.ofRows
private theorem box17503_14_gram1357_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1357_run0 0 0 8 10 (-28069434922940) true = box17503_14_gram1357_right := by decide +kernel

private def box17503_14_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1357_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28543108431403182a04310a285403182a04310))).map Grid.toRows)
private def box17503_14_gram1358_run0 : Option (Grid 11) := box17503_14_gram1358_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1358_run0_eq : (box17503_14_gram1357_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28543108431403182a04310a285403182a04310)) = box17503_14_gram1358_run0 := by decide +kernel

private def box17503_14_gram1358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1358_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a2854310))).map Grid.toRows)
private def box17503_14_gram1358_run8 : Option (Grid 11) := box17503_14_gram1358_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1358_run8_eq : (box17503_14_gram1358_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a2854310)) = box17503_14_gram1358_run8 := by decide +kernel

private theorem box17503_14_gram1358_run : box17503_14_gram1357_left.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a28543108431403182a04310a285403182a04310) = box17503_14_gram1358_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28543108431403182a04310a285403182a04310 box17503_14_gram1358_run0_eq (box17503_14_gram1358_run8_eq)

private def box17503_14_gram1358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1358_run8 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram1358_left : Option (Grid 11) := box17503_14_gram1358_leftRows.map Grid.ofRows
private theorem box17503_14_gram1358_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1358_run8 0 0 1 8 (80881412316146) false = box17503_14_gram1358_left := by decide +kernel

private def box17503_14_gram1358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1358_run8 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram1358_right : Option (Grid 11) := box17503_14_gram1358_rightRows.map Grid.ofRows
private theorem box17503_14_gram1358_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1358_run8 0 0 1 8 (80881412316146) true = box17503_14_gram1358_right := by decide +kernel

private def box17503_14_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1358_left.bind (run row17503Orientation.signs 4 0xa180a140a0818041))).map Grid.toRows)
private def box17503_14_gram1359_run0 : Option (Grid 11) := box17503_14_gram1359_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1359_run0_eq : (box17503_14_gram1358_left.bind (run row17503Orientation.signs 4 0xa180a140a0818041)) = box17503_14_gram1359_run0 := by decide +kernel

private theorem box17503_14_gram1359_run : box17503_14_gram1358_left.bind (run row17503Orientation.signs 4 0xa180a140a0818041) = box17503_14_gram1359_run0 :=
  box17503_14_gram1359_run0_eq

def box17503_14_gram1359 : Tree 11 := .close 4 0xa180a140a0818041
private theorem box17503_14_gram1359_checked : box17503_14_gram1359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1358_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1359_run (by decide +kernel)

private def box17503_14_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1358_right.bind (run row17503Orientation.signs 8 0x809490524031958092a8a28592a3a943938143819081a34184a082a032a0a980a31050a891844381a08190818031))).map Grid.toRows)
private def box17503_14_gram1360_run0 : Option (Grid 11) := box17503_14_gram1360_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1360_run0_eq : (box17503_14_gram1358_right.bind (run row17503Orientation.signs 8 0x809490524031958092a8a28592a3a943938143819081a34184a082a032a0a980a31050a891844381a08190818031)) = box17503_14_gram1360_run0 := by decide +kernel

private def box17503_14_gram1360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1360_run0.bind (run row17503Orientation.signs 8 0x809490524031958092a8a28592a3a943938143819081a34184a082a032a0))).map Grid.toRows)
private def box17503_14_gram1360_run8 : Option (Grid 11) := box17503_14_gram1360_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1360_run8_eq : (box17503_14_gram1360_run0.bind (run row17503Orientation.signs 8 0x809490524031958092a8a28592a3a943938143819081a34184a082a032a0)) = box17503_14_gram1360_run8 := by decide +kernel

private def box17503_14_gram1360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1360_run8.bind (run row17503Orientation.signs 7 0x809490524031958092a8a28592a3))).map Grid.toRows)
private def box17503_14_gram1360_run16 : Option (Grid 11) := box17503_14_gram1360_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1360_run16_eq : (box17503_14_gram1360_run8.bind (run row17503Orientation.signs 7 0x809490524031958092a8a28592a3)) = box17503_14_gram1360_run16 := by decide +kernel

private theorem box17503_14_gram1360_run : box17503_14_gram1358_right.bind (run row17503Orientation.signs 23 0x809490524031958092a8a28592a3a943938143819081a34184a082a032a0a980a31050a891844381a08190818031) = box17503_14_gram1360_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490524031958092a8a28592a3a943938143819081a34184a082a032a0a980a31050a891844381a08190818031 box17503_14_gram1360_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490524031958092a8a28592a3a943938143819081a34184a082a032a0 box17503_14_gram1360_run8_eq (box17503_14_gram1360_run16_eq))

def box17503_14_gram1360 : Tree 11 := .close 23 0x809490524031958092a8a28592a3a943938143819081a34184a082a032a0a980a31050a891844381a08190818031
private theorem box17503_14_gram1360_checked : box17503_14_gram1360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1358_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1360_run (by decide +kernel)

def box17503_14_gram1358 : Tree 11 := .split 14 0xa28582a0a28582a0a28543108431403182a04310a285403182a04310 1 8 (80881412316146) box17503_14_gram1359 box17503_14_gram1360
private theorem box17503_14_gram1358_checked : box17503_14_gram1358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1357_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1358_run box17503_14_gram1358_left_eq box17503_14_gram1358_right_eq box17503_14_gram1359_checked box17503_14_gram1360_checked

private def box17503_14_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1357_right.bind (run row17503Orientation.signs 8 0x8041403184a043104381a081804184a081a0a140a0818041403184a04310))).map Grid.toRows)
private def box17503_14_gram1361_run0 : Option (Grid 11) := box17503_14_gram1361_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1361_run0_eq : (box17503_14_gram1357_right.bind (run row17503Orientation.signs 8 0x8041403184a043104381a081804184a081a0a140a0818041403184a04310)) = box17503_14_gram1361_run0 := by decide +kernel

private def box17503_14_gram1361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1361_run0.bind (run row17503Orientation.signs 7 0x8041403184a043104381a0818041))).map Grid.toRows)
private def box17503_14_gram1361_run8 : Option (Grid 11) := box17503_14_gram1361_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1361_run8_eq : (box17503_14_gram1361_run0.bind (run row17503Orientation.signs 7 0x8041403184a043104381a0818041)) = box17503_14_gram1361_run8 := by decide +kernel

private theorem box17503_14_gram1361_run : box17503_14_gram1357_right.bind (run row17503Orientation.signs 15 0x8041403184a043104381a081804184a081a0a140a0818041403184a04310) = box17503_14_gram1361_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8041403184a043104381a081804184a081a0a140a0818041403184a04310 box17503_14_gram1361_run0_eq (box17503_14_gram1361_run8_eq)

def box17503_14_gram1361 : Tree 11 := .close 15 0x8041403184a043104381a081804184a081a0a140a0818041403184a04310
private theorem box17503_14_gram1361_checked : box17503_14_gram1361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1357_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1361_run (by decide +kernel)

def box17503_14_gram1357 : Tree 11 := .split 7 0x90419184438184a040a1a081a041 8 10 (-28069434922940) box17503_14_gram1358 box17503_14_gram1361
private theorem box17503_14_gram1357_checked : box17503_14_gram1357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1355_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1357_run box17503_14_gram1357_left_eq box17503_14_gram1357_right_eq box17503_14_gram1358_checked box17503_14_gram1361_checked

def box17503_14_gram1355 : Tree 11 := .split 1 0x8031 1 10 (176009099206376) box17503_14_gram1356 box17503_14_gram1357
private theorem box17503_14_gram1355_checked : box17503_14_gram1355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1353_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1355_run box17503_14_gram1355_left_eq box17503_14_gram1355_right_eq box17503_14_gram1356_checked box17503_14_gram1357_checked

def box17503_14_gram1353 : Tree 11 := .split 0 0x0 1 8 (56924552795319) box17503_14_gram1354 box17503_14_gram1355
private theorem box17503_14_gram1353_checked : box17503_14_gram1353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1315_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1353_run box17503_14_gram1353_left_eq box17503_14_gram1353_right_eq box17503_14_gram1354_checked box17503_14_gram1355_checked

def box17503_14_gram1315 : Tree 11 := .split 1 0xa041 8 10 (-52726045636846) box17503_14_gram1316 box17503_14_gram1353
theorem box17503_14_gram1315_checked : box17503_14_gram1315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1291_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1315_run box17503_14_gram1315_left_eq box17503_14_gram1315_right_eq box17503_14_gram1316_checked box17503_14_gram1353_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
