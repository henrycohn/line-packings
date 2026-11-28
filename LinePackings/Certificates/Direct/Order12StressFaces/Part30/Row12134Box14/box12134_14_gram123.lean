module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.Bounds

/-! # Gram checks for row 12134 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram122_left.bind (run row12134Orientation.signs 1 0xa173))).map Grid.toRows)
private def box12134_14_gram123_run0 : Option (Grid 12) := box12134_14_gram123_run0Rows.map Grid.ofRows
private theorem box12134_14_gram123_run0_eq : (box12134_14_gram122_left.bind (run row12134Orientation.signs 1 0xa173)) = box12134_14_gram123_run0 := by decide +kernel

private theorem box12134_14_gram123_run : box12134_14_gram122_left.bind (run row12134Orientation.signs 1 0xa173) = box12134_14_gram123_run0 :=
  box12134_14_gram123_run0_eq

private def box12134_14_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram123_run0 0 0 9 10 (119053892000608) false).map Grid.toRows)
private def box12134_14_gram123_left : Option (Grid 12) := box12134_14_gram123_leftRows.map Grid.ofRows
private theorem box12134_14_gram123_left_eq : splitChild? row12134Orientation.signs box12134_14_gram123_run0 0 0 9 10 (119053892000608) false = box12134_14_gram123_left := by decide +kernel

private def box12134_14_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram123_run0 0 0 9 10 (119053892000608) true).map Grid.toRows)
private def box12134_14_gram123_right : Option (Grid 12) := box12134_14_gram123_rightRows.map Grid.ofRows
private theorem box12134_14_gram123_right_eq : splitChild? row12134Orientation.signs box12134_14_gram123_run0 0 0 9 10 (119053892000608) true = box12134_14_gram123_right := by decide +kernel

private def box12134_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram123_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_14_gram124_run0 : Option (Grid 12) := box12134_14_gram124_run0Rows.map Grid.ofRows
private theorem box12134_14_gram124_run0_eq : (box12134_14_gram123_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_14_gram124_run0 := by decide +kernel

private theorem box12134_14_gram124_run : box12134_14_gram123_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_14_gram124_run0 :=
  box12134_14_gram124_run0_eq

private def box12134_14_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram124_run0 0 0 3 9 (164191656871557) false).map Grid.toRows)
private def box12134_14_gram124_left : Option (Grid 12) := box12134_14_gram124_leftRows.map Grid.ofRows
private theorem box12134_14_gram124_left_eq : splitChild? row12134Orientation.signs box12134_14_gram124_run0 0 0 3 9 (164191656871557) false = box12134_14_gram124_left := by decide +kernel

private def box12134_14_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram124_run0 0 0 3 9 (164191656871557) true).map Grid.toRows)
private def box12134_14_gram124_right : Option (Grid 12) := box12134_14_gram124_rightRows.map Grid.ofRows
private theorem box12134_14_gram124_right_eq : splitChild? row12134Orientation.signs box12134_14_gram124_run0 0 0 3 9 (164191656871557) true = box12134_14_gram124_right := by decide +kernel

private theorem box12134_14_gram125_run : box12134_14_gram124_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram124_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram124_left

private def box12134_14_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram124_left 0 0 3 10 (-164191656871557) false).map Grid.toRows)
private def box12134_14_gram125_left : Option (Grid 12) := box12134_14_gram125_leftRows.map Grid.ofRows
private theorem box12134_14_gram125_left_eq : splitChild? row12134Orientation.signs box12134_14_gram124_left 0 0 3 10 (-164191656871557) false = box12134_14_gram125_left := by decide +kernel

private def box12134_14_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram124_left 0 0 3 10 (-164191656871557) true).map Grid.toRows)
private def box12134_14_gram125_right : Option (Grid 12) := box12134_14_gram125_rightRows.map Grid.ofRows
private theorem box12134_14_gram125_right_eq : splitChild? row12134Orientation.signs box12134_14_gram124_left 0 0 3 10 (-164191656871557) true = box12134_14_gram125_right := by decide +kernel

private def box12134_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram125_left.bind (run row12134Orientation.signs 20 0x90739741743040877194708491748493978391838173874343a1403143a787a38493a873a17343a1))).map Grid.toRows)
private def box12134_14_gram126_run0 : Option (Grid 12) := box12134_14_gram126_run0Rows.map Grid.ofRows
private theorem box12134_14_gram126_run0_eq : (box12134_14_gram125_left.bind (run row12134Orientation.signs 20 0x90739741743040877194708491748493978391838173874343a1403143a787a38493a873a17343a1)) = box12134_14_gram126_run0 := by decide +kernel

private theorem box12134_14_gram126_run : box12134_14_gram125_left.bind (run row12134Orientation.signs 20 0x90739741743040877194708491748493978391838173874343a1403143a787a38493a873a17343a1) = box12134_14_gram126_run0 :=
  box12134_14_gram126_run0_eq

def box12134_14_gram126 : Tree 12 := .close 20 0x90739741743040877194708491748493978391838173874343a1403143a787a38493a873a17343a1
private theorem box12134_14_gram126_checked : box12134_14_gram126.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram125_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram126_run (by decide +kernel)

private theorem box12134_14_gram127_run : box12134_14_gram125_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram125_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram125_right

private def box12134_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram125_right 0 0 9 10 (73916127129659) false).map Grid.toRows)
private def box12134_14_gram127_left : Option (Grid 12) := box12134_14_gram127_leftRows.map Grid.ofRows
private theorem box12134_14_gram127_left_eq : splitChild? row12134Orientation.signs box12134_14_gram125_right 0 0 9 10 (73916127129659) false = box12134_14_gram127_left := by decide +kernel

private def box12134_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram125_right 0 0 9 10 (73916127129659) true).map Grid.toRows)
private def box12134_14_gram127_right : Option (Grid 12) := box12134_14_gram127_rightRows.map Grid.ofRows
private theorem box12134_14_gram127_right_eq : splitChild? row12134Orientation.signs box12134_14_gram125_right 0 0 9 10 (73916127129659) true = box12134_14_gram127_right := by decide +kernel

private def box12134_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram127_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_14_gram128_run0 : Option (Grid 12) := box12134_14_gram128_run0Rows.map Grid.ofRows
private theorem box12134_14_gram128_run0_eq : (box12134_14_gram127_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_14_gram128_run0 := by decide +kernel

private theorem box12134_14_gram128_run : box12134_14_gram127_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_14_gram128_run0 :=
  box12134_14_gram128_run0_eq

def box12134_14_gram128 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_14_gram128_checked : box12134_14_gram128.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram127_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram128_run (by decide +kernel)

private theorem box12134_14_gram129_run : box12134_14_gram127_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram127_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram127_right

private def box12134_14_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram127_right 0 0 3 9 (141622774436082) false).map Grid.toRows)
private def box12134_14_gram129_left : Option (Grid 12) := box12134_14_gram129_leftRows.map Grid.ofRows
private theorem box12134_14_gram129_left_eq : splitChild? row12134Orientation.signs box12134_14_gram127_right 0 0 3 9 (141622774436082) false = box12134_14_gram129_left := by decide +kernel

private def box12134_14_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram127_right 0 0 3 9 (141622774436082) true).map Grid.toRows)
private def box12134_14_gram129_right : Option (Grid 12) := box12134_14_gram129_rightRows.map Grid.ofRows
private theorem box12134_14_gram129_right_eq : splitChild? row12134Orientation.signs box12134_14_gram127_right 0 0 3 9 (141622774436082) true = box12134_14_gram129_right := by decide +kernel

private def box12134_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram129_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_14_gram130_run0 : Option (Grid 12) := box12134_14_gram130_run0Rows.map Grid.ofRows
private theorem box12134_14_gram130_run0_eq : (box12134_14_gram129_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_14_gram130_run0 := by decide +kernel

private theorem box12134_14_gram130_run : box12134_14_gram129_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_14_gram130_run0 :=
  box12134_14_gram130_run0_eq

private def box12134_14_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram130_run0 0 0 3 10 (-141622774436083) false).map Grid.toRows)
private def box12134_14_gram130_left : Option (Grid 12) := box12134_14_gram130_leftRows.map Grid.ofRows
private theorem box12134_14_gram130_left_eq : splitChild? row12134Orientation.signs box12134_14_gram130_run0 0 0 3 10 (-141622774436083) false = box12134_14_gram130_left := by decide +kernel

private def box12134_14_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram130_run0 0 0 3 10 (-141622774436083) true).map Grid.toRows)
private def box12134_14_gram130_right : Option (Grid 12) := box12134_14_gram130_rightRows.map Grid.ofRows
private theorem box12134_14_gram130_right_eq : splitChild? row12134Orientation.signs box12134_14_gram130_run0 0 0 3 10 (-141622774436083) true = box12134_14_gram130_right := by decide +kernel

private def box12134_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram130_left.bind (run row12134Orientation.signs 11 0x8073874180318174847181748493817343a787a3a893))).map Grid.toRows)
private def box12134_14_gram131_run0 : Option (Grid 12) := box12134_14_gram131_run0Rows.map Grid.ofRows
private theorem box12134_14_gram131_run0_eq : (box12134_14_gram130_left.bind (run row12134Orientation.signs 11 0x8073874180318174847181748493817343a787a3a893)) = box12134_14_gram131_run0 := by decide +kernel

private theorem box12134_14_gram131_run : box12134_14_gram130_left.bind (run row12134Orientation.signs 11 0x8073874180318174847181748493817343a787a3a893) = box12134_14_gram131_run0 :=
  box12134_14_gram131_run0_eq

def box12134_14_gram131 : Tree 12 := .close 11 0x8073874180318174847181748493817343a787a3a893
private theorem box12134_14_gram131_checked : box12134_14_gram131.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram130_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram131_run (by decide +kernel)

private def box12134_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram130_right.bind (run row12134Orientation.signs 5 0x97839183817387a3a893))).map Grid.toRows)
private def box12134_14_gram132_run0 : Option (Grid 12) := box12134_14_gram132_run0Rows.map Grid.ofRows
private theorem box12134_14_gram132_run0_eq : (box12134_14_gram130_right.bind (run row12134Orientation.signs 5 0x97839183817387a3a893)) = box12134_14_gram132_run0 := by decide +kernel

private theorem box12134_14_gram132_run : box12134_14_gram130_right.bind (run row12134Orientation.signs 5 0x97839183817387a3a893) = box12134_14_gram132_run0 :=
  box12134_14_gram132_run0_eq

private def box12134_14_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram132_run0 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram132_left : Option (Grid 12) := box12134_14_gram132_leftRows.map Grid.ofRows
private theorem box12134_14_gram132_left_eq : splitChild? row12134Orientation.signs box12134_14_gram132_run0 0 0 9 10 (96485009565133) false = box12134_14_gram132_left := by decide +kernel

private def box12134_14_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram132_run0 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram132_right : Option (Grid 12) := box12134_14_gram132_rightRows.map Grid.ofRows
private theorem box12134_14_gram132_right_eq : splitChild? row12134Orientation.signs box12134_14_gram132_run0 0 0 9 10 (96485009565133) true = box12134_14_gram132_right := by decide +kernel

private def box12134_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram132_left.bind (run row12134Orientation.signs 8 0x91879174817487938493974143a997a4))).map Grid.toRows)
private def box12134_14_gram133_run0 : Option (Grid 12) := box12134_14_gram133_run0Rows.map Grid.ofRows
private theorem box12134_14_gram133_run0_eq : (box12134_14_gram132_left.bind (run row12134Orientation.signs 8 0x91879174817487938493974143a997a4)) = box12134_14_gram133_run0 := by decide +kernel

private theorem box12134_14_gram133_run : box12134_14_gram132_left.bind (run row12134Orientation.signs 8 0x91879174817487938493974143a997a4) = box12134_14_gram133_run0 :=
  box12134_14_gram133_run0_eq

def box12134_14_gram133 : Tree 12 := .close 8 0x91879174817487938493974143a997a4
private theorem box12134_14_gram133_checked : box12134_14_gram133.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram132_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram133_run (by decide +kernel)

private def box12134_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram132_right.bind (run row12134Orientation.signs 19 0x908797a390a387939783a07387919741903197bab79471949783918370838173b4a987a3a893))).map Grid.toRows)
private def box12134_14_gram134_run0 : Option (Grid 12) := box12134_14_gram134_run0Rows.map Grid.ofRows
private theorem box12134_14_gram134_run0_eq : (box12134_14_gram132_right.bind (run row12134Orientation.signs 19 0x908797a390a387939783a07387919741903197bab79471949783918370838173b4a987a3a893)) = box12134_14_gram134_run0 := by decide +kernel

private theorem box12134_14_gram134_run : box12134_14_gram132_right.bind (run row12134Orientation.signs 19 0x908797a390a387939783a07387919741903197bab79471949783918370838173b4a987a3a893) = box12134_14_gram134_run0 :=
  box12134_14_gram134_run0_eq

def box12134_14_gram134 : Tree 12 := .close 19 0x908797a390a387939783a07387919741903197bab79471949783918370838173b4a987a3a893
private theorem box12134_14_gram134_checked : box12134_14_gram134.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram132_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram134_run (by decide +kernel)

def box12134_14_gram132 : Tree 12 := .split 5 0x97839183817387a3a893 9 10 (96485009565133) box12134_14_gram133 box12134_14_gram134
private theorem box12134_14_gram132_checked : box12134_14_gram132.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram130_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram132_run box12134_14_gram132_left_eq box12134_14_gram132_right_eq box12134_14_gram133_checked box12134_14_gram134_checked

def box12134_14_gram130 : Tree 12 := .split 1 0x8193 3 10 (-141622774436083) box12134_14_gram131 box12134_14_gram132
private theorem box12134_14_gram130_checked : box12134_14_gram130.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram129_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram130_run box12134_14_gram130_left_eq box12134_14_gram130_right_eq box12134_14_gram131_checked box12134_14_gram132_checked

private def box12134_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram129_right.bind (run row12134Orientation.signs 4 0x817387a3a8938193))).map Grid.toRows)
private def box12134_14_gram135_run0 : Option (Grid 12) := box12134_14_gram135_run0Rows.map Grid.ofRows
private theorem box12134_14_gram135_run0_eq : (box12134_14_gram129_right.bind (run row12134Orientation.signs 4 0x817387a3a8938193)) = box12134_14_gram135_run0 := by decide +kernel

private theorem box12134_14_gram135_run : box12134_14_gram129_right.bind (run row12134Orientation.signs 4 0x817387a3a8938193) = box12134_14_gram135_run0 :=
  box12134_14_gram135_run0_eq

private def box12134_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram135_run0 0 0 3 10 (-141622774436083) false).map Grid.toRows)
private def box12134_14_gram135_left : Option (Grid 12) := box12134_14_gram135_leftRows.map Grid.ofRows
private theorem box12134_14_gram135_left_eq : splitChild? row12134Orientation.signs box12134_14_gram135_run0 0 0 3 10 (-141622774436083) false = box12134_14_gram135_left := by decide +kernel

private def box12134_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram135_run0 0 0 3 10 (-141622774436083) true).map Grid.toRows)
private def box12134_14_gram135_right : Option (Grid 12) := box12134_14_gram135_rightRows.map Grid.ofRows
private theorem box12134_14_gram135_right_eq : splitChild? row12134Orientation.signs box12134_14_gram135_run0 0 0 3 10 (-141622774436083) true = box12134_14_gram135_right := by decide +kernel

private def box12134_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram135_left.bind (run row12134Orientation.signs 9 0x8174849371838173847143a787a3a893a873))).map Grid.toRows)
private def box12134_14_gram136_run0 : Option (Grid 12) := box12134_14_gram136_run0Rows.map Grid.ofRows
private theorem box12134_14_gram136_run0_eq : (box12134_14_gram135_left.bind (run row12134Orientation.signs 9 0x8174849371838173847143a787a3a893a873)) = box12134_14_gram136_run0 := by decide +kernel

private theorem box12134_14_gram136_run : box12134_14_gram135_left.bind (run row12134Orientation.signs 9 0x8174849371838173847143a787a3a893a873) = box12134_14_gram136_run0 :=
  box12134_14_gram136_run0_eq

def box12134_14_gram136 : Tree 12 := .close 9 0x8174849371838173847143a787a3a893a873
private theorem box12134_14_gram136_checked : box12134_14_gram136.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram135_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram136_run (by decide +kernel)

private def box12134_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram135_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893))).map Grid.toRows)
private def box12134_14_gram137_run0 : Option (Grid 12) := box12134_14_gram137_run0Rows.map Grid.ofRows
private theorem box12134_14_gram137_run0_eq : (box12134_14_gram135_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893)) = box12134_14_gram137_run0 := by decide +kernel

private theorem box12134_14_gram137_run : box12134_14_gram135_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893) = box12134_14_gram137_run0 :=
  box12134_14_gram137_run0_eq

def box12134_14_gram137 : Tree 12 := .close 5 0x30414398847187a3a893
private theorem box12134_14_gram137_checked : box12134_14_gram137.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram135_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram137_run (by decide +kernel)

def box12134_14_gram135 : Tree 12 := .split 4 0x817387a3a8938193 3 10 (-141622774436083) box12134_14_gram136 box12134_14_gram137
private theorem box12134_14_gram135_checked : box12134_14_gram135.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram129_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram135_run box12134_14_gram135_left_eq box12134_14_gram135_right_eq box12134_14_gram136_checked box12134_14_gram137_checked

def box12134_14_gram129 : Tree 12 := .split 0 0x0 3 9 (141622774436082) box12134_14_gram130 box12134_14_gram135
private theorem box12134_14_gram129_checked : box12134_14_gram129.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram127_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram129_run box12134_14_gram129_left_eq box12134_14_gram129_right_eq box12134_14_gram130_checked box12134_14_gram135_checked

def box12134_14_gram127 : Tree 12 := .split 0 0x0 9 10 (73916127129659) box12134_14_gram128 box12134_14_gram129
private theorem box12134_14_gram127_checked : box12134_14_gram127.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram125_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram127_run box12134_14_gram127_left_eq box12134_14_gram127_right_eq box12134_14_gram128_checked box12134_14_gram129_checked

def box12134_14_gram125 : Tree 12 := .split 0 0x0 3 10 (-164191656871557) box12134_14_gram126 box12134_14_gram127
private theorem box12134_14_gram125_checked : box12134_14_gram125.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram124_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram125_run box12134_14_gram125_left_eq box12134_14_gram125_right_eq box12134_14_gram126_checked box12134_14_gram127_checked

private theorem box12134_14_gram138_run : box12134_14_gram124_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram124_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram124_right

private def box12134_14_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram124_right 0 0 3 10 (-164191656871557) false).map Grid.toRows)
private def box12134_14_gram138_left : Option (Grid 12) := box12134_14_gram138_leftRows.map Grid.ofRows
private theorem box12134_14_gram138_left_eq : splitChild? row12134Orientation.signs box12134_14_gram124_right 0 0 3 10 (-164191656871557) false = box12134_14_gram138_left := by decide +kernel

private def box12134_14_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram124_right 0 0 3 10 (-164191656871557) true).map Grid.toRows)
private def box12134_14_gram138_right : Option (Grid 12) := box12134_14_gram138_rightRows.map Grid.ofRows
private theorem box12134_14_gram138_right_eq : splitChild? row12134Orientation.signs box12134_14_gram124_right 0 0 3 10 (-164191656871557) true = box12134_14_gram138_right := by decide +kernel

private def box12134_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram138_left.bind (run row12134Orientation.signs 3 0xa043439191a3))).map Grid.toRows)
private def box12134_14_gram139_run0 : Option (Grid 12) := box12134_14_gram139_run0Rows.map Grid.ofRows
private theorem box12134_14_gram139_run0_eq : (box12134_14_gram138_left.bind (run row12134Orientation.signs 3 0xa043439191a3)) = box12134_14_gram139_run0 := by decide +kernel

private theorem box12134_14_gram139_run : box12134_14_gram138_left.bind (run row12134Orientation.signs 3 0xa043439191a3) = box12134_14_gram139_run0 :=
  box12134_14_gram139_run0_eq

def box12134_14_gram139 : Tree 12 := .close 3 0xa043439191a3
private theorem box12134_14_gram139_checked : box12134_14_gram139.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram138_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram139_run (by decide +kernel)

private theorem box12134_14_gram140_run : box12134_14_gram138_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram138_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram138_right

private def box12134_14_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram138_right 0 0 9 10 (73916127129659) false).map Grid.toRows)
private def box12134_14_gram140_left : Option (Grid 12) := box12134_14_gram140_leftRows.map Grid.ofRows
private theorem box12134_14_gram140_left_eq : splitChild? row12134Orientation.signs box12134_14_gram138_right 0 0 9 10 (73916127129659) false = box12134_14_gram140_left := by decide +kernel

private def box12134_14_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram138_right 0 0 9 10 (73916127129659) true).map Grid.toRows)
private def box12134_14_gram140_right : Option (Grid 12) := box12134_14_gram140_rightRows.map Grid.ofRows
private theorem box12134_14_gram140_right_eq : splitChild? row12134Orientation.signs box12134_14_gram138_right 0 0 9 10 (73916127129659) true = box12134_14_gram140_right := by decide +kernel

private def box12134_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram140_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_14_gram141_run0 : Option (Grid 12) := box12134_14_gram141_run0Rows.map Grid.ofRows
private theorem box12134_14_gram141_run0_eq : (box12134_14_gram140_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_14_gram141_run0 := by decide +kernel

private theorem box12134_14_gram141_run : box12134_14_gram140_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_14_gram141_run0 :=
  box12134_14_gram141_run0_eq

def box12134_14_gram141 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_14_gram141_checked : box12134_14_gram141.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram140_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram141_run (by decide +kernel)

private def box12134_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram140_right.bind (run row12134Orientation.signs 1 0x91a3))).map Grid.toRows)
private def box12134_14_gram142_run0 : Option (Grid 12) := box12134_14_gram142_run0Rows.map Grid.ofRows
private theorem box12134_14_gram142_run0_eq : (box12134_14_gram140_right.bind (run row12134Orientation.signs 1 0x91a3)) = box12134_14_gram142_run0 := by decide +kernel

private theorem box12134_14_gram142_run : box12134_14_gram140_right.bind (run row12134Orientation.signs 1 0x91a3) = box12134_14_gram142_run0 :=
  box12134_14_gram142_run0_eq

private def box12134_14_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram142_run0 0 0 3 9 (186760539307031) false).map Grid.toRows)
private def box12134_14_gram142_left : Option (Grid 12) := box12134_14_gram142_leftRows.map Grid.ofRows
private theorem box12134_14_gram142_left_eq : splitChild? row12134Orientation.signs box12134_14_gram142_run0 0 0 3 9 (186760539307031) false = box12134_14_gram142_left := by decide +kernel

private def box12134_14_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram142_run0 0 0 3 9 (186760539307031) true).map Grid.toRows)
private def box12134_14_gram142_right : Option (Grid 12) := box12134_14_gram142_rightRows.map Grid.ofRows
private theorem box12134_14_gram142_right_eq : splitChild? row12134Orientation.signs box12134_14_gram142_run0 0 0 3 9 (186760539307031) true = box12134_14_gram142_right := by decide +kernel

private def box12134_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram142_left.bind (run row12134Orientation.signs 7 0xa04343988471817387a3a8938193))).map Grid.toRows)
private def box12134_14_gram143_run0 : Option (Grid 12) := box12134_14_gram143_run0Rows.map Grid.ofRows
private theorem box12134_14_gram143_run0_eq : (box12134_14_gram142_left.bind (run row12134Orientation.signs 7 0xa04343988471817387a3a8938193)) = box12134_14_gram143_run0 := by decide +kernel

private theorem box12134_14_gram143_run : box12134_14_gram142_left.bind (run row12134Orientation.signs 7 0xa04343988471817387a3a8938193) = box12134_14_gram143_run0 :=
  box12134_14_gram143_run0_eq

def box12134_14_gram143 : Tree 12 := .close 7 0xa04343988471817387a3a8938193
private theorem box12134_14_gram143_checked : box12134_14_gram143.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram142_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram143_run (by decide +kernel)

private def box12134_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram142_right.bind (run row12134Orientation.signs 12 0x819781949174978384719741873187a391a3a89381939783))).map Grid.toRows)
private def box12134_14_gram144_run0 : Option (Grid 12) := box12134_14_gram144_run0Rows.map Grid.ofRows
private theorem box12134_14_gram144_run0_eq : (box12134_14_gram142_right.bind (run row12134Orientation.signs 12 0x819781949174978384719741873187a391a3a89381939783)) = box12134_14_gram144_run0 := by decide +kernel

private theorem box12134_14_gram144_run : box12134_14_gram142_right.bind (run row12134Orientation.signs 12 0x819781949174978384719741873187a391a3a89381939783) = box12134_14_gram144_run0 :=
  box12134_14_gram144_run0_eq

def box12134_14_gram144 : Tree 12 := .close 12 0x819781949174978384719741873187a391a3a89381939783
private theorem box12134_14_gram144_checked : box12134_14_gram144.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram142_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram144_run (by decide +kernel)

def box12134_14_gram142 : Tree 12 := .split 1 0x91a3 3 9 (186760539307031) box12134_14_gram143 box12134_14_gram144
private theorem box12134_14_gram142_checked : box12134_14_gram142.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram140_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram142_run box12134_14_gram142_left_eq box12134_14_gram142_right_eq box12134_14_gram143_checked box12134_14_gram144_checked

def box12134_14_gram140 : Tree 12 := .split 0 0x0 9 10 (73916127129659) box12134_14_gram141 box12134_14_gram142
private theorem box12134_14_gram140_checked : box12134_14_gram140.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram138_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram140_run box12134_14_gram140_left_eq box12134_14_gram140_right_eq box12134_14_gram141_checked box12134_14_gram142_checked

def box12134_14_gram138 : Tree 12 := .split 0 0x0 3 10 (-164191656871557) box12134_14_gram139 box12134_14_gram140
private theorem box12134_14_gram138_checked : box12134_14_gram138.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram124_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram138_run box12134_14_gram138_left_eq box12134_14_gram138_right_eq box12134_14_gram139_checked box12134_14_gram140_checked

def box12134_14_gram124 : Tree 12 := .split 1 0x97a4 3 9 (164191656871557) box12134_14_gram125 box12134_14_gram138
private theorem box12134_14_gram124_checked : box12134_14_gram124.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram123_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram124_run box12134_14_gram124_left_eq box12134_14_gram124_right_eq box12134_14_gram125_checked box12134_14_gram138_checked

private def box12134_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram123_right.bind (run row12134Orientation.signs 4 0x91a4a894a19491a3))).map Grid.toRows)
private def box12134_14_gram145_run0 : Option (Grid 12) := box12134_14_gram145_run0Rows.map Grid.ofRows
private theorem box12134_14_gram145_run0_eq : (box12134_14_gram123_right.bind (run row12134Orientation.signs 4 0x91a4a894a19491a3)) = box12134_14_gram145_run0 := by decide +kernel

private theorem box12134_14_gram145_run : box12134_14_gram123_right.bind (run row12134Orientation.signs 4 0x91a4a894a19491a3) = box12134_14_gram145_run0 :=
  box12134_14_gram145_run0_eq

private def box12134_14_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram145_run0 0 0 3 9 (164191656871557) false).map Grid.toRows)
private def box12134_14_gram145_left : Option (Grid 12) := box12134_14_gram145_leftRows.map Grid.ofRows
private theorem box12134_14_gram145_left_eq : splitChild? row12134Orientation.signs box12134_14_gram145_run0 0 0 3 9 (164191656871557) false = box12134_14_gram145_left := by decide +kernel

private def box12134_14_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram145_run0 0 0 3 9 (164191656871557) true).map Grid.toRows)
private def box12134_14_gram145_right : Option (Grid 12) := box12134_14_gram145_rightRows.map Grid.ofRows
private theorem box12134_14_gram145_right_eq : splitChild? row12134Orientation.signs box12134_14_gram145_run0 0 0 3 9 (164191656871557) true = box12134_14_gram145_right := by decide +kernel

private def box12134_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram145_left.bind (run row12134Orientation.signs 4 0xa3948193a0939031))).map Grid.toRows)
private def box12134_14_gram146_run0 : Option (Grid 12) := box12134_14_gram146_run0Rows.map Grid.ofRows
private theorem box12134_14_gram146_run0_eq : (box12134_14_gram145_left.bind (run row12134Orientation.signs 4 0xa3948193a0939031)) = box12134_14_gram146_run0 := by decide +kernel

private theorem box12134_14_gram146_run : box12134_14_gram145_left.bind (run row12134Orientation.signs 4 0xa3948193a0939031) = box12134_14_gram146_run0 :=
  box12134_14_gram146_run0_eq

private def box12134_14_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram146_run0 0 0 9 10 (164191656871557) false).map Grid.toRows)
private def box12134_14_gram146_left : Option (Grid 12) := box12134_14_gram146_leftRows.map Grid.ofRows
private theorem box12134_14_gram146_left_eq : splitChild? row12134Orientation.signs box12134_14_gram146_run0 0 0 9 10 (164191656871557) false = box12134_14_gram146_left := by decide +kernel

private def box12134_14_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram146_run0 0 0 9 10 (164191656871557) true).map Grid.toRows)
private def box12134_14_gram146_right : Option (Grid 12) := box12134_14_gram146_rightRows.map Grid.ofRows
private theorem box12134_14_gram146_right_eq : splitChild? row12134Orientation.signs box12134_14_gram146_run0 0 0 9 10 (164191656871557) true = box12134_14_gram146_right := by decide +kernel

private def box12134_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram146_left.bind (run row12134Orientation.signs 1 0x97ba))).map Grid.toRows)
private def box12134_14_gram147_run0 : Option (Grid 12) := box12134_14_gram147_run0Rows.map Grid.ofRows
private theorem box12134_14_gram147_run0_eq : (box12134_14_gram146_left.bind (run row12134Orientation.signs 1 0x97ba)) = box12134_14_gram147_run0 := by decide +kernel

private theorem box12134_14_gram147_run : box12134_14_gram146_left.bind (run row12134Orientation.signs 1 0x97ba) = box12134_14_gram147_run0 :=
  box12134_14_gram147_run0_eq

private def box12134_14_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram147_run0 0 0 3 10 (-155449388393771) false).map Grid.toRows)
private def box12134_14_gram147_left : Option (Grid 12) := box12134_14_gram147_leftRows.map Grid.ofRows
private theorem box12134_14_gram147_left_eq : splitChild? row12134Orientation.signs box12134_14_gram147_run0 0 0 3 10 (-155449388393771) false = box12134_14_gram147_left := by decide +kernel

private def box12134_14_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram147_run0 0 0 3 10 (-155449388393771) true).map Grid.toRows)
private def box12134_14_gram147_right : Option (Grid 12) := box12134_14_gram147_rightRows.map Grid.ofRows
private theorem box12134_14_gram147_right_eq : splitChild? row12134Orientation.signs box12134_14_gram147_run0 0 0 3 10 (-155449388393771) true = box12134_14_gram147_right := by decide +kernel

private def box12134_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram147_left.bind (run row12134Orientation.signs 10 0x9471974197a871a4a19487a391a3a893a87393a1))).map Grid.toRows)
private def box12134_14_gram148_run0 : Option (Grid 12) := box12134_14_gram148_run0Rows.map Grid.ofRows
private theorem box12134_14_gram148_run0_eq : (box12134_14_gram147_left.bind (run row12134Orientation.signs 10 0x9471974197a871a4a19487a391a3a893a87393a1)) = box12134_14_gram148_run0 := by decide +kernel

private theorem box12134_14_gram148_run : box12134_14_gram147_left.bind (run row12134Orientation.signs 10 0x9471974197a871a4a19487a391a3a893a87393a1) = box12134_14_gram148_run0 :=
  box12134_14_gram148_run0_eq

def box12134_14_gram148 : Tree 12 := .close 10 0x9471974197a871a4a19487a391a3a893a87393a1
private theorem box12134_14_gram148_checked : box12134_14_gram148.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram147_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram148_run (by decide +kernel)

private def box12134_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram147_right.bind (run row12134Orientation.signs 32 0x947197417194917497839183817387a1a890a19491838173a073a081a8719031a19487a3918370838173a871a89087a390a3a093a073a8719031a890a19490a3918370838173a073708187a3))).map Grid.toRows)
private def box12134_14_gram149_run0 : Option (Grid 12) := box12134_14_gram149_run0Rows.map Grid.ofRows
private theorem box12134_14_gram149_run0_eq : (box12134_14_gram147_right.bind (run row12134Orientation.signs 32 0x947197417194917497839183817387a1a890a19491838173a073a081a8719031a19487a3918370838173a871a89087a390a3a093a073a8719031a890a19490a3918370838173a073708187a3)) = box12134_14_gram149_run0 := by decide +kernel

private def box12134_14_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram149_run0.bind (run row12134Orientation.signs 6 0x947197417194917497839183))).map Grid.toRows)
private def box12134_14_gram149_run32 : Option (Grid 12) := box12134_14_gram149_run32Rows.map Grid.ofRows
private theorem box12134_14_gram149_run32_eq : (box12134_14_gram149_run0.bind (run row12134Orientation.signs 6 0x947197417194917497839183)) = box12134_14_gram149_run32 := by decide +kernel

private theorem box12134_14_gram149_run : box12134_14_gram147_right.bind (run row12134Orientation.signs 38 0x947197417194917497839183817387a1a890a19491838173a073a081a8719031a19487a3918370838173a871a89087a390a3a093a073a8719031a890a19490a3918370838173a073708187a3) = box12134_14_gram149_run32 :=
  run_from_eq row12134Orientation.signs 32 6 0x947197417194917497839183817387a1a890a19491838173a073a081a8719031a19487a3918370838173a871a89087a390a3a093a073a8719031a890a19490a3918370838173a073708187a3 box12134_14_gram149_run0_eq (box12134_14_gram149_run32_eq)

def box12134_14_gram149 : Tree 12 := .close 38 0x947197417194917497839183817387a1a890a19491838173a073a081a8719031a19487a3918370838173a871a89087a390a3a093a073a8719031a890a19490a3918370838173a073708187a3
private theorem box12134_14_gram149_checked : box12134_14_gram149.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram147_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram149_run (by decide +kernel)

def box12134_14_gram147 : Tree 12 := .split 1 0x97ba 3 10 (-155449388393771) box12134_14_gram148 box12134_14_gram149
private theorem box12134_14_gram147_checked : box12134_14_gram147.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram146_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram147_run box12134_14_gram147_left_eq box12134_14_gram147_right_eq box12134_14_gram148_checked box12134_14_gram149_checked

private def box12134_14_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram146_right.bind (run row12134Orientation.signs 2 0x91a491a3))).map Grid.toRows)
private def box12134_14_gram150_run0 : Option (Grid 12) := box12134_14_gram150_run0Rows.map Grid.ofRows
private theorem box12134_14_gram150_run0_eq : (box12134_14_gram146_right.bind (run row12134Orientation.signs 2 0x91a491a3)) = box12134_14_gram150_run0 := by decide +kernel

private theorem box12134_14_gram150_run : box12134_14_gram146_right.bind (run row12134Orientation.signs 2 0x91a491a3) = box12134_14_gram150_run0 :=
  box12134_14_gram150_run0_eq

def box12134_14_gram150 : Tree 12 := .close 2 0x91a491a3
private theorem box12134_14_gram150_checked : box12134_14_gram150.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram146_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram150_run (by decide +kernel)

def box12134_14_gram146 : Tree 12 := .split 4 0xa3948193a0939031 9 10 (164191656871557) box12134_14_gram147 box12134_14_gram150
private theorem box12134_14_gram146_checked : box12134_14_gram146.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram145_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram146_run box12134_14_gram146_left_eq box12134_14_gram146_right_eq box12134_14_gram147_checked box12134_14_gram150_checked

private def box12134_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram145_right.bind (run row12134Orientation.signs 11 0x9174975397a193a1a94153a95398a19491a3a9319731))).map Grid.toRows)
private def box12134_14_gram151_run0 : Option (Grid 12) := box12134_14_gram151_run0Rows.map Grid.ofRows
private theorem box12134_14_gram151_run0_eq : (box12134_14_gram145_right.bind (run row12134Orientation.signs 11 0x9174975397a193a1a94153a95398a19491a3a9319731)) = box12134_14_gram151_run0 := by decide +kernel

private theorem box12134_14_gram151_run : box12134_14_gram145_right.bind (run row12134Orientation.signs 11 0x9174975397a193a1a94153a95398a19491a3a9319731) = box12134_14_gram151_run0 :=
  box12134_14_gram151_run0_eq

def box12134_14_gram151 : Tree 12 := .close 11 0x9174975397a193a1a94153a95398a19491a3a9319731
private theorem box12134_14_gram151_checked : box12134_14_gram151.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram145_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram151_run (by decide +kernel)

def box12134_14_gram145 : Tree 12 := .split 4 0x91a4a894a19491a3 3 9 (164191656871557) box12134_14_gram146 box12134_14_gram151
private theorem box12134_14_gram145_checked : box12134_14_gram145.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram123_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram145_run box12134_14_gram145_left_eq box12134_14_gram145_right_eq box12134_14_gram146_checked box12134_14_gram151_checked

def box12134_14_gram123 : Tree 12 := .split 1 0xa173 9 10 (119053892000608) box12134_14_gram124 box12134_14_gram145
theorem box12134_14_gram123_checked : box12134_14_gram123.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram122_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram123_run box12134_14_gram123_left_eq box12134_14_gram123_right_eq box12134_14_gram124_checked box12134_14_gram145_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
