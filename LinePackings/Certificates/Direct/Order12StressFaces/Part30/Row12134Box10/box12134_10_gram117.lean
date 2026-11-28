module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.Bounds

/-! # Gram checks for row 12134 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram116_left.bind (run row12134Orientation.signs 1 0xa173))).map Grid.toRows)
private def box12134_10_gram117_run0 : Option (Grid 12) := box12134_10_gram117_run0Rows.map Grid.ofRows
private theorem box12134_10_gram117_run0_eq : (box12134_10_gram116_left.bind (run row12134Orientation.signs 1 0xa173)) = box12134_10_gram117_run0 := by decide +kernel

private theorem box12134_10_gram117_run : box12134_10_gram116_left.bind (run row12134Orientation.signs 1 0xa173) = box12134_10_gram117_run0 :=
  box12134_10_gram117_run0_eq

private def box12134_10_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram117_run0 0 0 9 10 (116128698489512) false).map Grid.toRows)
private def box12134_10_gram117_left : Option (Grid 12) := box12134_10_gram117_leftRows.map Grid.ofRows
private theorem box12134_10_gram117_left_eq : splitChild? row12134Orientation.signs box12134_10_gram117_run0 0 0 9 10 (116128698489512) false = box12134_10_gram117_left := by decide +kernel

private def box12134_10_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram117_run0 0 0 9 10 (116128698489512) true).map Grid.toRows)
private def box12134_10_gram117_right : Option (Grid 12) := box12134_10_gram117_rightRows.map Grid.ofRows
private theorem box12134_10_gram117_right_eq : splitChild? row12134Orientation.signs box12134_10_gram117_run0 0 0 9 10 (116128698489512) true = box12134_10_gram117_right := by decide +kernel

private def box12134_10_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram117_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_10_gram118_run0 : Option (Grid 12) := box12134_10_gram118_run0Rows.map Grid.ofRows
private theorem box12134_10_gram118_run0_eq : (box12134_10_gram117_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_10_gram118_run0 := by decide +kernel

private theorem box12134_10_gram118_run : box12134_10_gram117_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_10_gram118_run0 :=
  box12134_10_gram118_run0_eq

private def box12134_10_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram118_run0 0 0 3 9 (161990188302143) false).map Grid.toRows)
private def box12134_10_gram118_left : Option (Grid 12) := box12134_10_gram118_leftRows.map Grid.ofRows
private theorem box12134_10_gram118_left_eq : splitChild? row12134Orientation.signs box12134_10_gram118_run0 0 0 3 9 (161990188302143) false = box12134_10_gram118_left := by decide +kernel

private def box12134_10_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram118_run0 0 0 3 9 (161990188302143) true).map Grid.toRows)
private def box12134_10_gram118_right : Option (Grid 12) := box12134_10_gram118_rightRows.map Grid.ofRows
private theorem box12134_10_gram118_right_eq : splitChild? row12134Orientation.signs box12134_10_gram118_run0 0 0 3 9 (161990188302143) true = box12134_10_gram118_right := by decide +kernel

private def box12134_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram118_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_10_gram119_run0 : Option (Grid 12) := box12134_10_gram119_run0Rows.map Grid.ofRows
private theorem box12134_10_gram119_run0_eq : (box12134_10_gram118_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_10_gram119_run0 := by decide +kernel

private theorem box12134_10_gram119_run : box12134_10_gram118_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_10_gram119_run0 :=
  box12134_10_gram119_run0_eq

private def box12134_10_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram119_run0 0 0 3 10 (-161990188302143) false).map Grid.toRows)
private def box12134_10_gram119_left : Option (Grid 12) := box12134_10_gram119_leftRows.map Grid.ofRows
private theorem box12134_10_gram119_left_eq : splitChild? row12134Orientation.signs box12134_10_gram119_run0 0 0 3 10 (-161990188302143) false = box12134_10_gram119_left := by decide +kernel

private def box12134_10_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram119_run0 0 0 3 10 (-161990188302143) true).map Grid.toRows)
private def box12134_10_gram119_right : Option (Grid 12) := box12134_10_gram119_rightRows.map Grid.ofRows
private theorem box12134_10_gram119_right_eq : splitChild? row12134Orientation.signs box12134_10_gram119_run0 0 0 3 10 (-161990188302143) true = box12134_10_gram119_right := by decide +kernel

private def box12134_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram119_left.bind (run row12134Orientation.signs 21 0x437043104087708480748743847171947084817484939783874391438143403143a787a38493a87343a1))).map Grid.toRows)
private def box12134_10_gram120_run0 : Option (Grid 12) := box12134_10_gram120_run0Rows.map Grid.ofRows
private theorem box12134_10_gram120_run0_eq : (box12134_10_gram119_left.bind (run row12134Orientation.signs 21 0x437043104087708480748743847171947084817484939783874391438143403143a787a38493a87343a1)) = box12134_10_gram120_run0 := by decide +kernel

private theorem box12134_10_gram120_run : box12134_10_gram119_left.bind (run row12134Orientation.signs 21 0x437043104087708480748743847171947084817484939783874391438143403143a787a38493a87343a1) = box12134_10_gram120_run0 :=
  box12134_10_gram120_run0_eq

def box12134_10_gram120 : Tree 12 := .close 21 0x437043104087708480748743847171947084817484939783874391438143403143a787a38493a87343a1
private theorem box12134_10_gram120_checked : box12134_10_gram120.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram119_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram120_run (by decide +kernel)

private theorem box12134_10_gram121_run : box12134_10_gram119_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram119_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram119_right

private def box12134_10_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram119_right 0 0 9 10 (70267208676881) false).map Grid.toRows)
private def box12134_10_gram121_left : Option (Grid 12) := box12134_10_gram121_leftRows.map Grid.ofRows
private theorem box12134_10_gram121_left_eq : splitChild? row12134Orientation.signs box12134_10_gram119_right 0 0 9 10 (70267208676881) false = box12134_10_gram121_left := by decide +kernel

private def box12134_10_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram119_right 0 0 9 10 (70267208676881) true).map Grid.toRows)
private def box12134_10_gram121_right : Option (Grid 12) := box12134_10_gram121_rightRows.map Grid.ofRows
private theorem box12134_10_gram121_right_eq : splitChild? row12134Orientation.signs box12134_10_gram119_right 0 0 9 10 (70267208676881) true = box12134_10_gram121_right := by decide +kernel

private def box12134_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram121_left.bind (run row12134Orientation.signs 18 0x43a9a9b487a3a8b48493b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_10_gram122_run0 : Option (Grid 12) := box12134_10_gram122_run0Rows.map Grid.ofRows
private theorem box12134_10_gram122_run0_eq : (box12134_10_gram121_left.bind (run row12134Orientation.signs 18 0x43a9a9b487a3a8b48493b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4)) = box12134_10_gram122_run0 := by decide +kernel

private theorem box12134_10_gram122_run : box12134_10_gram121_left.bind (run row12134Orientation.signs 18 0x43a9a9b487a3a8b48493b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4) = box12134_10_gram122_run0 :=
  box12134_10_gram122_run0_eq

private def box12134_10_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram122_run0 0 0 3 9 (139059443395827) false).map Grid.toRows)
private def box12134_10_gram122_left : Option (Grid 12) := box12134_10_gram122_leftRows.map Grid.ofRows
private theorem box12134_10_gram122_left_eq : splitChild? row12134Orientation.signs box12134_10_gram122_run0 0 0 3 9 (139059443395827) false = box12134_10_gram122_left := by decide +kernel

private def box12134_10_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram122_run0 0 0 3 9 (139059443395827) true).map Grid.toRows)
private def box12134_10_gram122_right : Option (Grid 12) := box12134_10_gram122_rightRows.map Grid.ofRows
private theorem box12134_10_gram122_right_eq : splitChild? row12134Orientation.signs box12134_10_gram122_run0 0 0 3 9 (139059443395827) true = box12134_10_gram122_right := by decide +kernel

private def box12134_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram122_left.bind (run row12134Orientation.signs 9 0x3194917497a39783874143a9849381938173))).map Grid.toRows)
private def box12134_10_gram123_run0 : Option (Grid 12) := box12134_10_gram123_run0Rows.map Grid.ofRows
private theorem box12134_10_gram123_run0_eq : (box12134_10_gram122_left.bind (run row12134Orientation.signs 9 0x3194917497a39783874143a9849381938173)) = box12134_10_gram123_run0 := by decide +kernel

private theorem box12134_10_gram123_run : box12134_10_gram122_left.bind (run row12134Orientation.signs 9 0x3194917497a39783874143a9849381938173) = box12134_10_gram123_run0 :=
  box12134_10_gram123_run0_eq

def box12134_10_gram123 : Tree 12 := .close 9 0x3194917497a39783874143a9849381938173
private theorem box12134_10_gram123_checked : box12134_10_gram123.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram122_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram123_run (by decide +kernel)

private def box12134_10_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram122_right.bind (run row12134Orientation.signs 10 0x91a7a194917497839143874143a9849381938173))).map Grid.toRows)
private def box12134_10_gram124_run0 : Option (Grid 12) := box12134_10_gram124_run0Rows.map Grid.ofRows
private theorem box12134_10_gram124_run0_eq : (box12134_10_gram122_right.bind (run row12134Orientation.signs 10 0x91a7a194917497839143874143a9849381938173)) = box12134_10_gram124_run0 := by decide +kernel

private theorem box12134_10_gram124_run : box12134_10_gram122_right.bind (run row12134Orientation.signs 10 0x91a7a194917497839143874143a9849381938173) = box12134_10_gram124_run0 :=
  box12134_10_gram124_run0_eq

def box12134_10_gram124 : Tree 12 := .close 10 0x91a7a194917497839143874143a9849381938173
private theorem box12134_10_gram124_checked : box12134_10_gram124.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram122_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram124_run (by decide +kernel)

def box12134_10_gram122 : Tree 12 := .split 18 0x43a9a9b487a3a8b48493b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4 3 9 (139059443395827) box12134_10_gram123 box12134_10_gram124
private theorem box12134_10_gram122_checked : box12134_10_gram122.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram121_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram122_run box12134_10_gram122_left_eq box12134_10_gram122_right_eq box12134_10_gram123_checked box12134_10_gram124_checked

private def box12134_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram121_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_10_gram125_run0 : Option (Grid 12) := box12134_10_gram125_run0Rows.map Grid.ofRows
private theorem box12134_10_gram125_run0_eq : (box12134_10_gram121_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_10_gram125_run0 := by decide +kernel

private theorem box12134_10_gram125_run : box12134_10_gram121_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_10_gram125_run0 :=
  box12134_10_gram125_run0_eq

private def box12134_10_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram125_run0 0 0 3 9 (139059443395827) false).map Grid.toRows)
private def box12134_10_gram125_left : Option (Grid 12) := box12134_10_gram125_leftRows.map Grid.ofRows
private theorem box12134_10_gram125_left_eq : splitChild? row12134Orientation.signs box12134_10_gram125_run0 0 0 3 9 (139059443395827) false = box12134_10_gram125_left := by decide +kernel

private def box12134_10_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram125_run0 0 0 3 9 (139059443395827) true).map Grid.toRows)
private def box12134_10_gram125_right : Option (Grid 12) := box12134_10_gram125_rightRows.map Grid.ofRows
private theorem box12134_10_gram125_right_eq : splitChild? row12134Orientation.signs box12134_10_gram125_run0 0 0 3 9 (139059443395827) true = box12134_10_gram125_right := by decide +kernel

private def box12134_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram125_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_10_gram126_run0 : Option (Grid 12) := box12134_10_gram126_run0Rows.map Grid.ofRows
private theorem box12134_10_gram126_run0_eq : (box12134_10_gram125_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_10_gram126_run0 := by decide +kernel

private theorem box12134_10_gram126_run : box12134_10_gram125_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_10_gram126_run0 :=
  box12134_10_gram126_run0_eq

private def box12134_10_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram126_run0 0 0 3 10 (-139059443395828) false).map Grid.toRows)
private def box12134_10_gram126_left : Option (Grid 12) := box12134_10_gram126_leftRows.map Grid.ofRows
private theorem box12134_10_gram126_left_eq : splitChild? row12134Orientation.signs box12134_10_gram126_run0 0 0 3 10 (-139059443395828) false = box12134_10_gram126_left := by decide +kernel

private def box12134_10_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram126_run0 0 0 3 10 (-139059443395828) true).map Grid.toRows)
private def box12134_10_gram126_right : Option (Grid 12) := box12134_10_gram126_rightRows.map Grid.ofRows
private theorem box12134_10_gram126_right_eq : splitChild? row12134Orientation.signs box12134_10_gram126_run0 0 0 3 10 (-139059443395828) true = box12134_10_gram126_right := by decide +kernel

private def box12134_10_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram126_left.bind (run row12134Orientation.signs 8 0x8471874181748493817343a787a3a893))).map Grid.toRows)
private def box12134_10_gram127_run0 : Option (Grid 12) := box12134_10_gram127_run0Rows.map Grid.ofRows
private theorem box12134_10_gram127_run0_eq : (box12134_10_gram126_left.bind (run row12134Orientation.signs 8 0x8471874181748493817343a787a3a893)) = box12134_10_gram127_run0 := by decide +kernel

private theorem box12134_10_gram127_run : box12134_10_gram126_left.bind (run row12134Orientation.signs 8 0x8471874181748493817343a787a3a893) = box12134_10_gram127_run0 :=
  box12134_10_gram127_run0_eq

def box12134_10_gram127 : Tree 12 := .close 8 0x8471874181748493817343a787a3a893
private theorem box12134_10_gram127_checked : box12134_10_gram127.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram126_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram127_run (by decide +kernel)

private def box12134_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram126_right.bind (run row12134Orientation.signs 14 0xa973974197bab794719497a39783874184939183817343a787a3a893))).map Grid.toRows)
private def box12134_10_gram128_run0 : Option (Grid 12) := box12134_10_gram128_run0Rows.map Grid.ofRows
private theorem box12134_10_gram128_run0_eq : (box12134_10_gram126_right.bind (run row12134Orientation.signs 14 0xa973974197bab794719497a39783874184939183817343a787a3a893)) = box12134_10_gram128_run0 := by decide +kernel

private theorem box12134_10_gram128_run : box12134_10_gram126_right.bind (run row12134Orientation.signs 14 0xa973974197bab794719497a39783874184939183817343a787a3a893) = box12134_10_gram128_run0 :=
  box12134_10_gram128_run0_eq

def box12134_10_gram128 : Tree 12 := .close 14 0xa973974197bab794719497a39783874184939183817343a787a3a893
private theorem box12134_10_gram128_checked : box12134_10_gram128.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram126_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram128_run (by decide +kernel)

def box12134_10_gram126 : Tree 12 := .split 1 0x8193 3 10 (-139059443395828) box12134_10_gram127 box12134_10_gram128
private theorem box12134_10_gram126_checked : box12134_10_gram126.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram125_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram126_run box12134_10_gram126_left_eq box12134_10_gram126_right_eq box12134_10_gram127_checked box12134_10_gram128_checked

private def box12134_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram125_right.bind (run row12134Orientation.signs 4 0x817387a3a8938193))).map Grid.toRows)
private def box12134_10_gram129_run0 : Option (Grid 12) := box12134_10_gram129_run0Rows.map Grid.ofRows
private theorem box12134_10_gram129_run0_eq : (box12134_10_gram125_right.bind (run row12134Orientation.signs 4 0x817387a3a8938193)) = box12134_10_gram129_run0 := by decide +kernel

private theorem box12134_10_gram129_run : box12134_10_gram125_right.bind (run row12134Orientation.signs 4 0x817387a3a8938193) = box12134_10_gram129_run0 :=
  box12134_10_gram129_run0_eq

private def box12134_10_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram129_run0 0 0 3 10 (-139059443395828) false).map Grid.toRows)
private def box12134_10_gram129_left : Option (Grid 12) := box12134_10_gram129_leftRows.map Grid.ofRows
private theorem box12134_10_gram129_left_eq : splitChild? row12134Orientation.signs box12134_10_gram129_run0 0 0 3 10 (-139059443395828) false = box12134_10_gram129_left := by decide +kernel

private def box12134_10_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram129_run0 0 0 3 10 (-139059443395828) true).map Grid.toRows)
private def box12134_10_gram129_right : Option (Grid 12) := box12134_10_gram129_rightRows.map Grid.ofRows
private theorem box12134_10_gram129_right_eq : splitChild? row12134Orientation.signs box12134_10_gram129_run0 0 0 3 10 (-139059443395828) true = box12134_10_gram129_right := by decide +kernel

private def box12134_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram129_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893))).map Grid.toRows)
private def box12134_10_gram130_run0 : Option (Grid 12) := box12134_10_gram130_run0Rows.map Grid.ofRows
private theorem box12134_10_gram130_run0_eq : (box12134_10_gram129_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893)) = box12134_10_gram130_run0 := by decide +kernel

private theorem box12134_10_gram130_run : box12134_10_gram129_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893) = box12134_10_gram130_run0 :=
  box12134_10_gram130_run0_eq

def box12134_10_gram130 : Tree 12 := .close 7 0x817484938173847143a787a3a893
private theorem box12134_10_gram130_checked : box12134_10_gram130.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram129_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram130_run (by decide +kernel)

private def box12134_10_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram129_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893))).map Grid.toRows)
private def box12134_10_gram131_run0 : Option (Grid 12) := box12134_10_gram131_run0Rows.map Grid.ofRows
private theorem box12134_10_gram131_run0_eq : (box12134_10_gram129_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893)) = box12134_10_gram131_run0 := by decide +kernel

private theorem box12134_10_gram131_run : box12134_10_gram129_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893) = box12134_10_gram131_run0 :=
  box12134_10_gram131_run0_eq

def box12134_10_gram131 : Tree 12 := .close 5 0x30414398847187a3a893
private theorem box12134_10_gram131_checked : box12134_10_gram131.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram129_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram131_run (by decide +kernel)

def box12134_10_gram129 : Tree 12 := .split 4 0x817387a3a8938193 3 10 (-139059443395828) box12134_10_gram130 box12134_10_gram131
private theorem box12134_10_gram129_checked : box12134_10_gram129.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram125_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram129_run box12134_10_gram129_left_eq box12134_10_gram129_right_eq box12134_10_gram130_checked box12134_10_gram131_checked

def box12134_10_gram125 : Tree 12 := .split 1 0xb4a9 3 9 (139059443395827) box12134_10_gram126 box12134_10_gram129
private theorem box12134_10_gram125_checked : box12134_10_gram125.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram121_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram125_run box12134_10_gram125_left_eq box12134_10_gram125_right_eq box12134_10_gram126_checked box12134_10_gram129_checked

def box12134_10_gram121 : Tree 12 := .split 0 0x0 9 10 (70267208676881) box12134_10_gram122 box12134_10_gram125
private theorem box12134_10_gram121_checked : box12134_10_gram121.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram119_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram121_run box12134_10_gram121_left_eq box12134_10_gram121_right_eq box12134_10_gram122_checked box12134_10_gram125_checked

def box12134_10_gram119 : Tree 12 := .split 1 0x8193 3 10 (-161990188302143) box12134_10_gram120 box12134_10_gram121
private theorem box12134_10_gram119_checked : box12134_10_gram119.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram118_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram119_run box12134_10_gram119_left_eq box12134_10_gram119_right_eq box12134_10_gram120_checked box12134_10_gram121_checked

private theorem box12134_10_gram132_run : box12134_10_gram118_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram118_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram118_right

private def box12134_10_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram118_right 0 0 3 10 (-161990188302143) false).map Grid.toRows)
private def box12134_10_gram132_left : Option (Grid 12) := box12134_10_gram132_leftRows.map Grid.ofRows
private theorem box12134_10_gram132_left_eq : splitChild? row12134Orientation.signs box12134_10_gram118_right 0 0 3 10 (-161990188302143) false = box12134_10_gram132_left := by decide +kernel

private def box12134_10_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram118_right 0 0 3 10 (-161990188302143) true).map Grid.toRows)
private def box12134_10_gram132_right : Option (Grid 12) := box12134_10_gram132_rightRows.map Grid.ofRows
private theorem box12134_10_gram132_right_eq : splitChild? row12134Orientation.signs box12134_10_gram118_right 0 0 3 10 (-161990188302143) true = box12134_10_gram132_right := by decide +kernel

private def box12134_10_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram132_left.bind (run row12134Orientation.signs 16 0x84718490817481738743904384319031403143a787a391a38193a873914343a1))).map Grid.toRows)
private def box12134_10_gram133_run0 : Option (Grid 12) := box12134_10_gram133_run0Rows.map Grid.ofRows
private theorem box12134_10_gram133_run0_eq : (box12134_10_gram132_left.bind (run row12134Orientation.signs 16 0x84718490817481738743904384319031403143a787a391a38193a873914343a1)) = box12134_10_gram133_run0 := by decide +kernel

private theorem box12134_10_gram133_run : box12134_10_gram132_left.bind (run row12134Orientation.signs 16 0x84718490817481738743904384319031403143a787a391a38193a873914343a1) = box12134_10_gram133_run0 :=
  box12134_10_gram133_run0_eq

def box12134_10_gram133 : Tree 12 := .close 16 0x84718490817481738743904384319031403143a787a391a38193a873914343a1
private theorem box12134_10_gram133_checked : box12134_10_gram133.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram132_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram133_run (by decide +kernel)

private theorem box12134_10_gram134_run : box12134_10_gram132_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram132_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram132_right

private def box12134_10_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram132_right 0 0 9 10 (70267208676881) false).map Grid.toRows)
private def box12134_10_gram134_left : Option (Grid 12) := box12134_10_gram134_leftRows.map Grid.ofRows
private theorem box12134_10_gram134_left_eq : splitChild? row12134Orientation.signs box12134_10_gram132_right 0 0 9 10 (70267208676881) false = box12134_10_gram134_left := by decide +kernel

private def box12134_10_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram132_right 0 0 9 10 (70267208676881) true).map Grid.toRows)
private def box12134_10_gram134_right : Option (Grid 12) := box12134_10_gram134_rightRows.map Grid.ofRows
private theorem box12134_10_gram134_right_eq : splitChild? row12134Orientation.signs box12134_10_gram132_right 0 0 9 10 (70267208676881) true = box12134_10_gram134_right := by decide +kernel

private def box12134_10_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram134_left.bind (run row12134Orientation.signs 18 0x84b9b8a9b4a9a9b4a8b487a3b4a9a9b4a8b484b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_10_gram135_run0 : Option (Grid 12) := box12134_10_gram135_run0Rows.map Grid.ofRows
private theorem box12134_10_gram135_run0_eq : (box12134_10_gram134_left.bind (run row12134Orientation.signs 18 0x84b9b8a9b4a9a9b4a8b487a3b4a9a9b4a8b484b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_10_gram135_run0 := by decide +kernel

private theorem box12134_10_gram135_run : box12134_10_gram134_left.bind (run row12134Orientation.signs 18 0x84b9b8a9b4a9a9b4a8b487a3b4a9a9b4a8b484b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_10_gram135_run0 :=
  box12134_10_gram135_run0_eq

private def box12134_10_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram135_run0 0 0 3 9 (184920933208458) false).map Grid.toRows)
private def box12134_10_gram135_left : Option (Grid 12) := box12134_10_gram135_leftRows.map Grid.ofRows
private theorem box12134_10_gram135_left_eq : splitChild? row12134Orientation.signs box12134_10_gram135_run0 0 0 3 9 (184920933208458) false = box12134_10_gram135_left := by decide +kernel

private def box12134_10_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram135_run0 0 0 3 9 (184920933208458) true).map Grid.toRows)
private def box12134_10_gram135_right : Option (Grid 12) := box12134_10_gram135_rightRows.map Grid.ofRows
private theorem box12134_10_gram135_right_eq : splitChild? row12134Orientation.signs box12134_10_gram135_run0 0 0 3 9 (184920933208458) true = box12134_10_gram135_right := by decide +kernel

private def box12134_10_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram135_left.bind (run row12134Orientation.signs 13 0xa043403143988493a07370818471873143a987a3819391838173))).map Grid.toRows)
private def box12134_10_gram136_run0 : Option (Grid 12) := box12134_10_gram136_run0Rows.map Grid.ofRows
private theorem box12134_10_gram136_run0_eq : (box12134_10_gram135_left.bind (run row12134Orientation.signs 13 0xa043403143988493a07370818471873143a987a3819391838173)) = box12134_10_gram136_run0 := by decide +kernel

private theorem box12134_10_gram136_run : box12134_10_gram135_left.bind (run row12134Orientation.signs 13 0xa043403143988493a07370818471873143a987a3819391838173) = box12134_10_gram136_run0 :=
  box12134_10_gram136_run0_eq

def box12134_10_gram136 : Tree 12 := .close 13 0xa043403143988493a07370818471873143a987a3819391838173
private theorem box12134_10_gram136_checked : box12134_10_gram136.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram135_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram136_run (by decide +kernel)

private def box12134_10_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram135_right.bind (run row12134Orientation.signs 14 0x90a490a3a07370818731403143a94398a9b487a3a893819391838173))).map Grid.toRows)
private def box12134_10_gram137_run0 : Option (Grid 12) := box12134_10_gram137_run0Rows.map Grid.ofRows
private theorem box12134_10_gram137_run0_eq : (box12134_10_gram135_right.bind (run row12134Orientation.signs 14 0x90a490a3a07370818731403143a94398a9b487a3a893819391838173)) = box12134_10_gram137_run0 := by decide +kernel

private theorem box12134_10_gram137_run : box12134_10_gram135_right.bind (run row12134Orientation.signs 14 0x90a490a3a07370818731403143a94398a9b487a3a893819391838173) = box12134_10_gram137_run0 :=
  box12134_10_gram137_run0_eq

def box12134_10_gram137 : Tree 12 := .close 14 0x90a490a3a07370818731403143a94398a9b487a3a893819391838173
private theorem box12134_10_gram137_checked : box12134_10_gram137.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram135_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram137_run (by decide +kernel)

def box12134_10_gram135 : Tree 12 := .split 18 0x84b9b8a9b4a9a9b4a8b487a3b4a9a9b4a8b484b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9 3 9 (184920933208458) box12134_10_gram136 box12134_10_gram137
private theorem box12134_10_gram135_checked : box12134_10_gram135.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram134_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram135_run box12134_10_gram135_left_eq box12134_10_gram135_right_eq box12134_10_gram136_checked box12134_10_gram137_checked

private def box12134_10_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram134_right.bind (run row12134Orientation.signs 1 0x91a3))).map Grid.toRows)
private def box12134_10_gram138_run0 : Option (Grid 12) := box12134_10_gram138_run0Rows.map Grid.ofRows
private theorem box12134_10_gram138_run0_eq : (box12134_10_gram134_right.bind (run row12134Orientation.signs 1 0x91a3)) = box12134_10_gram138_run0 := by decide +kernel

private theorem box12134_10_gram138_run : box12134_10_gram134_right.bind (run row12134Orientation.signs 1 0x91a3) = box12134_10_gram138_run0 :=
  box12134_10_gram138_run0_eq

private def box12134_10_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram138_run0 0 0 3 9 (184920933208458) false).map Grid.toRows)
private def box12134_10_gram138_left : Option (Grid 12) := box12134_10_gram138_leftRows.map Grid.ofRows
private theorem box12134_10_gram138_left_eq : splitChild? row12134Orientation.signs box12134_10_gram138_run0 0 0 3 9 (184920933208458) false = box12134_10_gram138_left := by decide +kernel

private def box12134_10_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram138_run0 0 0 3 9 (184920933208458) true).map Grid.toRows)
private def box12134_10_gram138_right : Option (Grid 12) := box12134_10_gram138_rightRows.map Grid.ofRows
private theorem box12134_10_gram138_right_eq : splitChild? row12134Orientation.signs box12134_10_gram138_run0 0 0 3 9 (184920933208458) true = box12134_10_gram138_right := by decide +kernel

private def box12134_10_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram138_left.bind (run row12134Orientation.signs 16 0xa0434031431043988493a073708184718731403143988173847187a3a8938193))).map Grid.toRows)
private def box12134_10_gram139_run0 : Option (Grid 12) := box12134_10_gram139_run0Rows.map Grid.ofRows
private theorem box12134_10_gram139_run0_eq : (box12134_10_gram138_left.bind (run row12134Orientation.signs 16 0xa0434031431043988493a073708184718731403143988173847187a3a8938193)) = box12134_10_gram139_run0 := by decide +kernel

private theorem box12134_10_gram139_run : box12134_10_gram138_left.bind (run row12134Orientation.signs 16 0xa0434031431043988493a073708184718731403143988173847187a3a8938193) = box12134_10_gram139_run0 :=
  box12134_10_gram139_run0_eq

def box12134_10_gram139 : Tree 12 := .close 16 0xa0434031431043988493a073708184718731403143988173847187a3a8938193
private theorem box12134_10_gram139_checked : box12134_10_gram139.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram138_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram139_run (by decide +kernel)

private def box12134_10_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram138_right.bind (run row12134Orientation.signs 14 0x81978194917497839183817384719741873187a391a3a89381939783))).map Grid.toRows)
private def box12134_10_gram140_run0 : Option (Grid 12) := box12134_10_gram140_run0Rows.map Grid.ofRows
private theorem box12134_10_gram140_run0_eq : (box12134_10_gram138_right.bind (run row12134Orientation.signs 14 0x81978194917497839183817384719741873187a391a3a89381939783)) = box12134_10_gram140_run0 := by decide +kernel

private theorem box12134_10_gram140_run : box12134_10_gram138_right.bind (run row12134Orientation.signs 14 0x81978194917497839183817384719741873187a391a3a89381939783) = box12134_10_gram140_run0 :=
  box12134_10_gram140_run0_eq

def box12134_10_gram140 : Tree 12 := .close 14 0x81978194917497839183817384719741873187a391a3a89381939783
private theorem box12134_10_gram140_checked : box12134_10_gram140.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram138_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram140_run (by decide +kernel)

def box12134_10_gram138 : Tree 12 := .split 1 0x91a3 3 9 (184920933208458) box12134_10_gram139 box12134_10_gram140
private theorem box12134_10_gram138_checked : box12134_10_gram138.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram134_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram138_run box12134_10_gram138_left_eq box12134_10_gram138_right_eq box12134_10_gram139_checked box12134_10_gram140_checked

def box12134_10_gram134 : Tree 12 := .split 0 0x0 9 10 (70267208676881) box12134_10_gram135 box12134_10_gram138
private theorem box12134_10_gram134_checked : box12134_10_gram134.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram132_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram134_run box12134_10_gram134_left_eq box12134_10_gram134_right_eq box12134_10_gram135_checked box12134_10_gram138_checked

def box12134_10_gram132 : Tree 12 := .split 0 0x0 3 10 (-161990188302143) box12134_10_gram133 box12134_10_gram134
private theorem box12134_10_gram132_checked : box12134_10_gram132.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram118_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram132_run box12134_10_gram132_left_eq box12134_10_gram132_right_eq box12134_10_gram133_checked box12134_10_gram134_checked

def box12134_10_gram118 : Tree 12 := .split 1 0x97a4 3 9 (161990188302143) box12134_10_gram119 box12134_10_gram132
private theorem box12134_10_gram118_checked : box12134_10_gram118.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram117_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram118_run box12134_10_gram118_left_eq box12134_10_gram118_right_eq box12134_10_gram119_checked box12134_10_gram132_checked

private def box12134_10_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram117_right.bind (run row12134Orientation.signs 4 0x95ba53a991a4a894))).map Grid.toRows)
private def box12134_10_gram141_run0 : Option (Grid 12) := box12134_10_gram141_run0Rows.map Grid.ofRows
private theorem box12134_10_gram141_run0_eq : (box12134_10_gram117_right.bind (run row12134Orientation.signs 4 0x95ba53a991a4a894)) = box12134_10_gram141_run0 := by decide +kernel

private theorem box12134_10_gram141_run : box12134_10_gram117_right.bind (run row12134Orientation.signs 4 0x95ba53a991a4a894) = box12134_10_gram141_run0 :=
  box12134_10_gram141_run0_eq

private def box12134_10_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram141_run0 0 0 3 9 (161990188302143) false).map Grid.toRows)
private def box12134_10_gram141_left : Option (Grid 12) := box12134_10_gram141_leftRows.map Grid.ofRows
private theorem box12134_10_gram141_left_eq : splitChild? row12134Orientation.signs box12134_10_gram141_run0 0 0 3 9 (161990188302143) false = box12134_10_gram141_left := by decide +kernel

private def box12134_10_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram141_run0 0 0 3 9 (161990188302143) true).map Grid.toRows)
private def box12134_10_gram141_right : Option (Grid 12) := box12134_10_gram141_rightRows.map Grid.ofRows
private theorem box12134_10_gram141_right_eq : splitChild? row12134Orientation.signs box12134_10_gram141_run0 0 0 3 9 (161990188302143) true = box12134_10_gram141_right := by decide +kernel

private def box12134_10_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram141_left.bind (run row12134Orientation.signs 2 0xa3948193))).map Grid.toRows)
private def box12134_10_gram142_run0 : Option (Grid 12) := box12134_10_gram142_run0Rows.map Grid.ofRows
private theorem box12134_10_gram142_run0_eq : (box12134_10_gram141_left.bind (run row12134Orientation.signs 2 0xa3948193)) = box12134_10_gram142_run0 := by decide +kernel

private theorem box12134_10_gram142_run : box12134_10_gram141_left.bind (run row12134Orientation.signs 2 0xa3948193) = box12134_10_gram142_run0 :=
  box12134_10_gram142_run0_eq

private def box12134_10_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram142_run0 0 0 9 10 (161990188302143) false).map Grid.toRows)
private def box12134_10_gram142_left : Option (Grid 12) := box12134_10_gram142_leftRows.map Grid.ofRows
private theorem box12134_10_gram142_left_eq : splitChild? row12134Orientation.signs box12134_10_gram142_run0 0 0 9 10 (161990188302143) false = box12134_10_gram142_left := by decide +kernel

private def box12134_10_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram142_run0 0 0 9 10 (161990188302143) true).map Grid.toRows)
private def box12134_10_gram142_right : Option (Grid 12) := box12134_10_gram142_rightRows.map Grid.ofRows
private theorem box12134_10_gram142_right_eq : splitChild? row12134Orientation.signs box12134_10_gram142_run0 0 0 9 10 (161990188302143) true = box12134_10_gram142_right := by decide +kernel

private def box12134_10_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram142_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_10_gram143_run0 : Option (Grid 12) := box12134_10_gram143_run0Rows.map Grid.ofRows
private theorem box12134_10_gram143_run0_eq : (box12134_10_gram142_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_10_gram143_run0 := by decide +kernel

private theorem box12134_10_gram143_run : box12134_10_gram142_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_10_gram143_run0 :=
  box12134_10_gram143_run0_eq

private def box12134_10_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram143_run0 0 0 3 10 (-157086073070179) false).map Grid.toRows)
private def box12134_10_gram143_left : Option (Grid 12) := box12134_10_gram143_leftRows.map Grid.ofRows
private theorem box12134_10_gram143_left_eq : splitChild? row12134Orientation.signs box12134_10_gram143_run0 0 0 3 10 (-157086073070179) false = box12134_10_gram143_left := by decide +kernel

private def box12134_10_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram143_run0 0 0 3 10 (-157086073070179) true).map Grid.toRows)
private def box12134_10_gram143_right : Option (Grid 12) := box12134_10_gram143_rightRows.map Grid.ofRows
private theorem box12134_10_gram143_right_eq : splitChild? row12134Orientation.signs box12134_10_gram143_run0 0 0 3 10 (-157086073070179) true = box12134_10_gram143_right := by decide +kernel

private def box12134_10_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram143_left.bind (run row12134Orientation.signs 8 0xb7a1b75151a95198b194a19475a391a3))).map Grid.toRows)
private def box12134_10_gram144_run0 : Option (Grid 12) := box12134_10_gram144_run0Rows.map Grid.ofRows
private theorem box12134_10_gram144_run0_eq : (box12134_10_gram143_left.bind (run row12134Orientation.signs 8 0xb7a1b75151a95198b194a19475a391a3)) = box12134_10_gram144_run0 := by decide +kernel

private theorem box12134_10_gram144_run : box12134_10_gram143_left.bind (run row12134Orientation.signs 8 0xb7a1b75151a95198b194a19475a391a3) = box12134_10_gram144_run0 :=
  box12134_10_gram144_run0_eq

def box12134_10_gram144 : Tree 12 := .close 8 0xb7a1b75151a95198b194a19475a391a3
private theorem box12134_10_gram144_checked : box12134_10_gram144.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram143_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram144_run (by decide +kernel)

private def box12134_10_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram143_right.bind (run row12134Orientation.signs 32 0x974197317194917497839183817387a1a871a890a19491838173a073903187a3918370838173a871a89087a390a3a093a0739031a890a19490a3a093918370838173a0737081903187a391a3))).map Grid.toRows)
private def box12134_10_gram145_run0 : Option (Grid 12) := box12134_10_gram145_run0Rows.map Grid.ofRows
private theorem box12134_10_gram145_run0_eq : (box12134_10_gram143_right.bind (run row12134Orientation.signs 32 0x974197317194917497839183817387a1a871a890a19491838173a073903187a3918370838173a871a89087a390a3a093a0739031a890a19490a3a093918370838173a0737081903187a391a3)) = box12134_10_gram145_run0 := by decide +kernel

private def box12134_10_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram145_run0.bind (run row12134Orientation.signs 6 0x974197317194917497839183))).map Grid.toRows)
private def box12134_10_gram145_run32 : Option (Grid 12) := box12134_10_gram145_run32Rows.map Grid.ofRows
private theorem box12134_10_gram145_run32_eq : (box12134_10_gram145_run0.bind (run row12134Orientation.signs 6 0x974197317194917497839183)) = box12134_10_gram145_run32 := by decide +kernel

private theorem box12134_10_gram145_run : box12134_10_gram143_right.bind (run row12134Orientation.signs 38 0x974197317194917497839183817387a1a871a890a19491838173a073903187a3918370838173a871a89087a390a3a093a0739031a890a19490a3a093918370838173a0737081903187a391a3) = box12134_10_gram145_run32 :=
  run_from_eq row12134Orientation.signs 32 6 0x974197317194917497839183817387a1a871a890a19491838173a073903187a3918370838173a871a89087a390a3a093a0739031a890a19490a3a093918370838173a0737081903187a391a3 box12134_10_gram145_run0_eq (box12134_10_gram145_run32_eq)

def box12134_10_gram145 : Tree 12 := .close 38 0x974197317194917497839183817387a1a871a890a19491838173a073903187a3918370838173a871a89087a390a3a093a0739031a890a19490a3a093918370838173a0737081903187a391a3
private theorem box12134_10_gram145_checked : box12134_10_gram145.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram143_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram145_run (by decide +kernel)

def box12134_10_gram143 : Tree 12 := .split 2 0x97bab4a9 3 10 (-157086073070179) box12134_10_gram144 box12134_10_gram145
private theorem box12134_10_gram143_checked : box12134_10_gram143.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram142_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram143_run box12134_10_gram143_left_eq box12134_10_gram143_right_eq box12134_10_gram144_checked box12134_10_gram145_checked

private def box12134_10_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram142_right.bind (run row12134Orientation.signs 1 0x53a9))).map Grid.toRows)
private def box12134_10_gram146_run0 : Option (Grid 12) := box12134_10_gram146_run0Rows.map Grid.ofRows
private theorem box12134_10_gram146_run0_eq : (box12134_10_gram142_right.bind (run row12134Orientation.signs 1 0x53a9)) = box12134_10_gram146_run0 := by decide +kernel

private theorem box12134_10_gram146_run : box12134_10_gram142_right.bind (run row12134Orientation.signs 1 0x53a9) = box12134_10_gram146_run0 :=
  box12134_10_gram146_run0_eq

def box12134_10_gram146 : Tree 12 := .close 1 0x53a9
private theorem box12134_10_gram146_checked : box12134_10_gram146.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram142_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram146_run (by decide +kernel)

def box12134_10_gram142 : Tree 12 := .split 2 0xa3948193 9 10 (161990188302143) box12134_10_gram143 box12134_10_gram146
private theorem box12134_10_gram142_checked : box12134_10_gram142.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram141_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram142_run box12134_10_gram142_left_eq box12134_10_gram142_right_eq box12134_10_gram143_checked box12134_10_gram146_checked

private def box12134_10_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram141_right.bind (run row12134Orientation.signs 18 0xa87187a9a897819797a5a19475a38193958387539741a931973153a95398a394a19491a3))).map Grid.toRows)
private def box12134_10_gram147_run0 : Option (Grid 12) := box12134_10_gram147_run0Rows.map Grid.ofRows
private theorem box12134_10_gram147_run0_eq : (box12134_10_gram141_right.bind (run row12134Orientation.signs 18 0xa87187a9a897819797a5a19475a38193958387539741a931973153a95398a394a19491a3)) = box12134_10_gram147_run0 := by decide +kernel

private theorem box12134_10_gram147_run : box12134_10_gram141_right.bind (run row12134Orientation.signs 18 0xa87187a9a897819797a5a19475a38193958387539741a931973153a95398a394a19491a3) = box12134_10_gram147_run0 :=
  box12134_10_gram147_run0_eq

def box12134_10_gram147 : Tree 12 := .close 18 0xa87187a9a897819797a5a19475a38193958387539741a931973153a95398a394a19491a3
private theorem box12134_10_gram147_checked : box12134_10_gram147.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram141_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram147_run (by decide +kernel)

def box12134_10_gram141 : Tree 12 := .split 4 0x95ba53a991a4a894 3 9 (161990188302143) box12134_10_gram142 box12134_10_gram147
private theorem box12134_10_gram141_checked : box12134_10_gram141.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram117_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram141_run box12134_10_gram141_left_eq box12134_10_gram141_right_eq box12134_10_gram142_checked box12134_10_gram147_checked

def box12134_10_gram117 : Tree 12 := .split 1 0xa173 9 10 (116128698489512) box12134_10_gram118 box12134_10_gram141
theorem box12134_10_gram117_checked : box12134_10_gram117.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram116_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram117_run box12134_10_gram117_left_eq box12134_10_gram117_right_eq box12134_10_gram118_checked box12134_10_gram141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
