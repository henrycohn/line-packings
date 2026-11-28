module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1102_left.bind (run row27686Orientation.signs 7 0x5073a97475a1a471437175317031))).map Grid.toRows)
private def box27686_14_gram1103_run0 : Option (Grid 12) := box27686_14_gram1103_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1103_run0_eq : (box27686_14_gram1102_left.bind (run row27686Orientation.signs 7 0x5073a97475a1a471437175317031)) = box27686_14_gram1103_run0 := by decide +kernel

private theorem box27686_14_gram1103_run : box27686_14_gram1102_left.bind (run row27686Orientation.signs 7 0x5073a97475a1a471437175317031) = box27686_14_gram1103_run0 :=
  box27686_14_gram1103_run0_eq

private def box27686_14_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1103_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
private def box27686_14_gram1103_left : Option (Grid 12) := box27686_14_gram1103_leftRows.map Grid.ofRows
private theorem box27686_14_gram1103_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1103_run0 0 0 1 10 (137029133327610) false = box27686_14_gram1103_left := by decide +kernel

private def box27686_14_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1103_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
private def box27686_14_gram1103_right : Option (Grid 12) := box27686_14_gram1103_rightRows.map Grid.ofRows
private theorem box27686_14_gram1103_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1103_run0 0 0 1 10 (137029133327610) true = box27686_14_gram1103_right := by decide +kernel

private def box27686_14_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1103_left.bind (run row27686Orientation.signs 7 0xa3414031435175a154a1a471a051))).map Grid.toRows)
private def box27686_14_gram1104_run0 : Option (Grid 12) := box27686_14_gram1104_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1104_run0_eq : (box27686_14_gram1103_left.bind (run row27686Orientation.signs 7 0xa3414031435175a154a1a471a051)) = box27686_14_gram1104_run0 := by decide +kernel

private theorem box27686_14_gram1104_run : box27686_14_gram1103_left.bind (run row27686Orientation.signs 7 0xa3414031435175a154a1a471a051) = box27686_14_gram1104_run0 :=
  box27686_14_gram1104_run0_eq

private def box27686_14_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1104_run0 0 0 3 7 (74934844523091) false).map Grid.toRows)
private def box27686_14_gram1104_left : Option (Grid 12) := box27686_14_gram1104_leftRows.map Grid.ofRows
private theorem box27686_14_gram1104_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1104_run0 0 0 3 7 (74934844523091) false = box27686_14_gram1104_left := by decide +kernel

private def box27686_14_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1104_run0 0 0 3 7 (74934844523091) true).map Grid.toRows)
private def box27686_14_gram1104_right : Option (Grid 12) := box27686_14_gram1104_rightRows.map Grid.ofRows
private theorem box27686_14_gram1104_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1104_run0 0 0 3 7 (74934844523091) true = box27686_14_gram1104_right := by decide +kernel

private def box27686_14_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1104_left.bind (run row27686Orientation.signs 32 0xa741a490a98080a990a8a084a174807398a087a084a0a4908490a980a94090a8a084807387a084a0a4908490a980807398a087a084a0a983807387a09830807387a0a940a375a07380737031))).map Grid.toRows)
private def box27686_14_gram1105_run0 : Option (Grid 12) := box27686_14_gram1105_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1105_run0_eq : (box27686_14_gram1104_left.bind (run row27686Orientation.signs 32 0xa741a490a98080a990a8a084a174807398a087a084a0a4908490a980a94090a8a084807387a084a0a4908490a980807398a087a084a0a983807387a09830807387a0a940a375a07380737031)) = box27686_14_gram1105_run0 := by decide +kernel

private def box27686_14_gram1105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1105_run0.bind (run row27686Orientation.signs 6 0xa741a490a98080a990a8a084))).map Grid.toRows)
private def box27686_14_gram1105_run32 : Option (Grid 12) := box27686_14_gram1105_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1105_run32_eq : (box27686_14_gram1105_run0.bind (run row27686Orientation.signs 6 0xa741a490a98080a990a8a084)) = box27686_14_gram1105_run32 := by decide +kernel

private theorem box27686_14_gram1105_run : box27686_14_gram1104_left.bind (run row27686Orientation.signs 38 0xa741a490a98080a990a8a084a174807398a087a084a0a4908490a980a94090a8a084807387a084a0a4908490a980807398a087a084a0a983807387a09830807387a0a940a375a07380737031) = box27686_14_gram1105_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa741a490a98080a990a8a084a174807398a087a084a0a4908490a980a94090a8a084807387a084a0a4908490a980807398a087a084a0a983807387a09830807387a0a940a375a07380737031 box27686_14_gram1105_run0_eq (box27686_14_gram1105_run32_eq)

def box27686_14_gram1105 : Tree 12 := .close 38 0xa741a490a98080a990a8a084a174807398a087a084a0a4908490a980a94090a8a084807387a084a0a4908490a980807398a087a084a0a983807387a09830807387a0a940a375a07380737031
private theorem box27686_14_gram1105_checked : box27686_14_gram1105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1104_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1105_run (by decide +kernel)

private def box27686_14_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1104_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_14_gram1106_run0 : Option (Grid 12) := box27686_14_gram1106_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1106_run0_eq : (box27686_14_gram1104_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_14_gram1106_run0 := by decide +kernel

private theorem box27686_14_gram1106_run : box27686_14_gram1104_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_14_gram1106_run0 :=
  box27686_14_gram1106_run0_eq

def box27686_14_gram1106 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_14_gram1106_checked : box27686_14_gram1106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1104_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1106_run (by decide +kernel)

def box27686_14_gram1104 : Tree 12 := .split 7 0xa3414031435175a154a1a471a051 3 7 (74934844523091) box27686_14_gram1105 box27686_14_gram1106
private theorem box27686_14_gram1104_checked : box27686_14_gram1104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1103_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1104_run box27686_14_gram1104_left_eq box27686_14_gram1104_right_eq box27686_14_gram1105_checked box27686_14_gram1106_checked

private def box27686_14_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1103_right.bind (run row27686Orientation.signs 3 0xa751753171a5))).map Grid.toRows)
private def box27686_14_gram1107_run0 : Option (Grid 12) := box27686_14_gram1107_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1107_run0_eq : (box27686_14_gram1103_right.bind (run row27686Orientation.signs 3 0xa751753171a5)) = box27686_14_gram1107_run0 := by decide +kernel

private theorem box27686_14_gram1107_run : box27686_14_gram1103_right.bind (run row27686Orientation.signs 3 0xa751753171a5) = box27686_14_gram1107_run0 :=
  box27686_14_gram1107_run0_eq

def box27686_14_gram1107 : Tree 12 := .close 3 0xa751753171a5
private theorem box27686_14_gram1107_checked : box27686_14_gram1107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1103_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1107_run (by decide +kernel)

def box27686_14_gram1103 : Tree 12 := .split 7 0x5073a97475a1a471437175317031 1 10 (137029133327610) box27686_14_gram1104 box27686_14_gram1107
theorem box27686_14_gram1103_checked : box27686_14_gram1103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1102_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1103_run box27686_14_gram1103_left_eq box27686_14_gram1103_right_eq box27686_14_gram1104_checked box27686_14_gram1107_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
