module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.Bounds

/-! # Gram checks for row 11104 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram0_right.bind (run row11104Orientation.signs 6 0x321043656543213043613261))).map Grid.toRows)
private def box11104_15_gram124_run0 : Option (Grid 12) := box11104_15_gram124_run0Rows.map Grid.ofRows
private theorem box11104_15_gram124_run0_eq : (box11104_15_gram0_right.bind (run row11104Orientation.signs 6 0x321043656543213043613261)) = box11104_15_gram124_run0 := by decide +kernel

private theorem box11104_15_gram124_run : box11104_15_gram0_right.bind (run row11104Orientation.signs 6 0x321043656543213043613261) = box11104_15_gram124_run0 :=
  box11104_15_gram124_run0_eq

private def box11104_15_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram124_run0 0 0 3 4 (57028404160057) false).map Grid.toRows)
private def box11104_15_gram124_left : Option (Grid 12) := box11104_15_gram124_leftRows.map Grid.ofRows
private theorem box11104_15_gram124_left_eq : splitChild? row11104Orientation.signs box11104_15_gram124_run0 0 0 3 4 (57028404160057) false = box11104_15_gram124_left := by decide +kernel

private def box11104_15_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram124_run0 0 0 3 4 (57028404160057) true).map Grid.toRows)
private def box11104_15_gram124_right : Option (Grid 12) := box11104_15_gram124_rightRows.map Grid.ofRows
private theorem box11104_15_gram124_right_eq : splitChild? row11104Orientation.signs box11104_15_gram124_run0 0 0 3 4 (57028404160057) true = box11104_15_gram124_right := by decide +kernel

private def box11104_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram124_left.bind (run row11104Orientation.signs 14 0x7561756275bab59395835183726381639543b3986394936484536543))).map Grid.toRows)
private def box11104_15_gram125_run0 : Option (Grid 12) := box11104_15_gram125_run0Rows.map Grid.ofRows
private theorem box11104_15_gram125_run0_eq : (box11104_15_gram124_left.bind (run row11104Orientation.signs 14 0x7561756275bab59395835183726381639543b3986394936484536543)) = box11104_15_gram125_run0 := by decide +kernel

private theorem box11104_15_gram125_run : box11104_15_gram124_left.bind (run row11104Orientation.signs 14 0x7561756275bab59395835183726381639543b3986394936484536543) = box11104_15_gram125_run0 :=
  box11104_15_gram125_run0_eq

private def box11104_15_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram125_run0 0 0 3 6 (131258850340163) false).map Grid.toRows)
private def box11104_15_gram125_left : Option (Grid 12) := box11104_15_gram125_leftRows.map Grid.ofRows
private theorem box11104_15_gram125_left_eq : splitChild? row11104Orientation.signs box11104_15_gram125_run0 0 0 3 6 (131258850340163) false = box11104_15_gram125_left := by decide +kernel

private def box11104_15_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram125_run0 0 0 3 6 (131258850340163) true).map Grid.toRows)
private def box11104_15_gram125_right : Option (Grid 12) := box11104_15_gram125_rightRows.map Grid.ofRows
private theorem box11104_15_gram125_right_eq : splitChild? row11104Orientation.signs box11104_15_gram125_run0 0 0 3 6 (131258850340163) true = box11104_15_gram125_right := by decide +kernel

private def box11104_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram125_left.bind (run row11104Orientation.signs 2 0x75635463))).map Grid.toRows)
private def box11104_15_gram126_run0 : Option (Grid 12) := box11104_15_gram126_run0Rows.map Grid.ofRows
private theorem box11104_15_gram126_run0_eq : (box11104_15_gram125_left.bind (run row11104Orientation.signs 2 0x75635463)) = box11104_15_gram126_run0 := by decide +kernel

private theorem box11104_15_gram126_run : box11104_15_gram125_left.bind (run row11104Orientation.signs 2 0x75635463) = box11104_15_gram126_run0 :=
  box11104_15_gram126_run0_eq

private def box11104_15_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram126_run0 0 0 3 4 (43452388056829) false).map Grid.toRows)
private def box11104_15_gram126_left : Option (Grid 12) := box11104_15_gram126_leftRows.map Grid.ofRows
private theorem box11104_15_gram126_left_eq : splitChild? row11104Orientation.signs box11104_15_gram126_run0 0 0 3 4 (43452388056829) false = box11104_15_gram126_left := by decide +kernel

private def box11104_15_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram126_run0 0 0 3 4 (43452388056829) true).map Grid.toRows)
private def box11104_15_gram126_right : Option (Grid 12) := box11104_15_gram126_rightRows.map Grid.ofRows
private theorem box11104_15_gram126_right_eq : splitChild? row11104Orientation.signs box11104_15_gram126_run0 0 0 3 4 (43452388056829) true = box11104_15_gram126_right := by decide +kernel

private def box11104_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram126_left.bind (run row11104Orientation.signs 7 0x75b88753b3989364b57384537453))).map Grid.toRows)
private def box11104_15_gram127_run0 : Option (Grid 12) := box11104_15_gram127_run0Rows.map Grid.ofRows
private theorem box11104_15_gram127_run0_eq : (box11104_15_gram126_left.bind (run row11104Orientation.signs 7 0x75b88753b3989364b57384537453)) = box11104_15_gram127_run0 := by decide +kernel

private theorem box11104_15_gram127_run : box11104_15_gram126_left.bind (run row11104Orientation.signs 7 0x75b88753b3989364b57384537453) = box11104_15_gram127_run0 :=
  box11104_15_gram127_run0_eq

private def box11104_15_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram127_run0 0 0 3 6 (121065031064963) false).map Grid.toRows)
private def box11104_15_gram127_left : Option (Grid 12) := box11104_15_gram127_leftRows.map Grid.ofRows
private theorem box11104_15_gram127_left_eq : splitChild? row11104Orientation.signs box11104_15_gram127_run0 0 0 3 6 (121065031064963) false = box11104_15_gram127_left := by decide +kernel

private def box11104_15_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram127_run0 0 0 3 6 (121065031064963) true).map Grid.toRows)
private def box11104_15_gram127_right : Option (Grid 12) := box11104_15_gram127_rightRows.map Grid.ofRows
private theorem box11104_15_gram127_right_eq : splitChild? row11104Orientation.signs box11104_15_gram127_run0 0 0 3 6 (121065031064963) true = box11104_15_gram127_right := by decide +kernel

private def box11104_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram127_left.bind (run row11104Orientation.signs 17 0x53b7b386b685b5736573864375b875638753845353b8b3979764b573876375637463))).map Grid.toRows)
private def box11104_15_gram128_run0 : Option (Grid 12) := box11104_15_gram128_run0Rows.map Grid.ofRows
private theorem box11104_15_gram128_run0_eq : (box11104_15_gram127_left.bind (run row11104Orientation.signs 17 0x53b7b386b685b5736573864375b875638753845353b8b3979764b573876375637463)) = box11104_15_gram128_run0 := by decide +kernel

private theorem box11104_15_gram128_run : box11104_15_gram127_left.bind (run row11104Orientation.signs 17 0x53b7b386b685b5736573864375b875638753845353b8b3979764b573876375637463) = box11104_15_gram128_run0 :=
  box11104_15_gram128_run0_eq

def box11104_15_gram128 : Tree 12 := .close 17 0x53b7b386b685b5736573864375b875638753845353b8b3979764b573876375637463
private theorem box11104_15_gram128_checked : box11104_15_gram128.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram127_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram128_run (by decide +kernel)

private def box11104_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram127_right.bind (run row11104Orientation.signs 10 0x53b7b386b376b6858694b673b573756384636543))).map Grid.toRows)
private def box11104_15_gram129_run0 : Option (Grid 12) := box11104_15_gram129_run0Rows.map Grid.ofRows
private theorem box11104_15_gram129_run0_eq : (box11104_15_gram127_right.bind (run row11104Orientation.signs 10 0x53b7b386b376b6858694b673b573756384636543)) = box11104_15_gram129_run0 := by decide +kernel

private theorem box11104_15_gram129_run : box11104_15_gram127_right.bind (run row11104Orientation.signs 10 0x53b7b386b376b6858694b673b573756384636543) = box11104_15_gram129_run0 :=
  box11104_15_gram129_run0_eq

def box11104_15_gram129 : Tree 12 := .close 10 0x53b7b386b376b6858694b673b573756384636543
private theorem box11104_15_gram129_checked : box11104_15_gram129.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram127_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram129_run (by decide +kernel)

def box11104_15_gram127 : Tree 12 := .split 7 0x75b88753b3989364b57384537453 3 6 (121065031064963) box11104_15_gram128 box11104_15_gram129
private theorem box11104_15_gram127_checked : box11104_15_gram127.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram126_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram127_run box11104_15_gram127_left_eq box11104_15_gram127_right_eq box11104_15_gram128_checked box11104_15_gram129_checked

private def box11104_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram126_right.bind (run row11104Orientation.signs 25 0xb254b4835483b573b2737563726384536342653232404230432053b8b398b397b285936432648254b5737563846365434031))).map Grid.toRows)
private def box11104_15_gram130_run0 : Option (Grid 12) := box11104_15_gram130_run0Rows.map Grid.ofRows
private theorem box11104_15_gram130_run0_eq : (box11104_15_gram126_right.bind (run row11104Orientation.signs 25 0xb254b4835483b573b2737563726384536342653232404230432053b8b398b397b285936432648254b5737563846365434031)) = box11104_15_gram130_run0 := by decide +kernel

private theorem box11104_15_gram130_run : box11104_15_gram126_right.bind (run row11104Orientation.signs 25 0xb254b4835483b573b2737563726384536342653232404230432053b8b398b397b285936432648254b5737563846365434031) = box11104_15_gram130_run0 :=
  box11104_15_gram130_run0_eq

def box11104_15_gram130 : Tree 12 := .close 25 0xb254b4835483b573b2737563726384536342653232404230432053b8b398b397b285936432648254b5737563846365434031
private theorem box11104_15_gram130_checked : box11104_15_gram130.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram126_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram130_run (by decide +kernel)

def box11104_15_gram126 : Tree 12 := .split 2 0x75635463 3 4 (43452388056829) box11104_15_gram127 box11104_15_gram130
private theorem box11104_15_gram126_checked : box11104_15_gram126.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram125_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram126_run box11104_15_gram126_left_eq box11104_15_gram126_right_eq box11104_15_gram127_checked box11104_15_gram130_checked

private def box11104_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram125_right.bind (run row11104Orientation.signs 9 0xb386b376b6858694b673b573756384636543))).map Grid.toRows)
private def box11104_15_gram131_run0 : Option (Grid 12) := box11104_15_gram131_run0Rows.map Grid.ofRows
private theorem box11104_15_gram131_run0_eq : (box11104_15_gram125_right.bind (run row11104Orientation.signs 9 0xb386b376b6858694b673b573756384636543)) = box11104_15_gram131_run0 := by decide +kernel

private theorem box11104_15_gram131_run : box11104_15_gram125_right.bind (run row11104Orientation.signs 9 0xb386b376b6858694b673b573756384636543) = box11104_15_gram131_run0 :=
  box11104_15_gram131_run0_eq

def box11104_15_gram131 : Tree 12 := .close 9 0xb386b376b6858694b673b573756384636543
private theorem box11104_15_gram131_checked : box11104_15_gram131.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram125_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram131_run (by decide +kernel)

def box11104_15_gram125 : Tree 12 := .split 14 0x7561756275bab59395835183726381639543b3986394936484536543 3 6 (131258850340163) box11104_15_gram126 box11104_15_gram131
private theorem box11104_15_gram125_checked : box11104_15_gram125.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram124_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram125_run box11104_15_gram125_left_eq box11104_15_gram125_right_eq box11104_15_gram126_checked box11104_15_gram131_checked

private def box11104_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram124_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_15_gram132_run0 : Option (Grid 12) := box11104_15_gram132_run0Rows.map Grid.ofRows
private theorem box11104_15_gram132_run0_eq : (box11104_15_gram124_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_15_gram132_run0 := by decide +kernel

private theorem box11104_15_gram132_run : box11104_15_gram124_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_15_gram132_run0 :=
  box11104_15_gram132_run0_eq

def box11104_15_gram132 : Tree 12 := .close 3 0x432032644031
private theorem box11104_15_gram132_checked : box11104_15_gram132.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram124_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram132_run (by decide +kernel)

def box11104_15_gram124 : Tree 12 := .split 6 0x321043656543213043613261 3 4 (57028404160057) box11104_15_gram125 box11104_15_gram132
theorem box11104_15_gram124_checked : box11104_15_gram124.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram124_run box11104_15_gram124_left_eq box11104_15_gram124_right_eq box11104_15_gram125_checked box11104_15_gram132_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
