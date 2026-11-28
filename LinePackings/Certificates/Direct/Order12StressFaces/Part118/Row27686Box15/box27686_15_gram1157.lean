module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1156_left.bind (run row27686Orientation.signs 7 0xa974507375a1a471437175317031))).map Grid.toRows)
private def box27686_15_gram1157_run0 : Option (Grid 12) := box27686_15_gram1157_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1157_run0_eq : (box27686_15_gram1156_left.bind (run row27686Orientation.signs 7 0xa974507375a1a471437175317031)) = box27686_15_gram1157_run0 := by decide +kernel

private theorem box27686_15_gram1157_run : box27686_15_gram1156_left.bind (run row27686Orientation.signs 7 0xa974507375a1a471437175317031) = box27686_15_gram1157_run0 :=
  box27686_15_gram1157_run0_eq

private def box27686_15_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1157_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
private def box27686_15_gram1157_left : Option (Grid 12) := box27686_15_gram1157_leftRows.map Grid.ofRows
private theorem box27686_15_gram1157_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1157_run0 0 0 1 10 (137347822306155) false = box27686_15_gram1157_left := by decide +kernel

private def box27686_15_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1157_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
private def box27686_15_gram1157_right : Option (Grid 12) := box27686_15_gram1157_rightRows.map Grid.ofRows
private theorem box27686_15_gram1157_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1157_run0 0 0 1 10 (137347822306155) true = box27686_15_gram1157_right := by decide +kernel

private def box27686_15_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1157_left.bind (run row27686Orientation.signs 9 0x40314351a3415471435175a154a1a471a051))).map Grid.toRows)
private def box27686_15_gram1158_run0 : Option (Grid 12) := box27686_15_gram1158_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1158_run0_eq : (box27686_15_gram1157_left.bind (run row27686Orientation.signs 9 0x40314351a3415471435175a154a1a471a051)) = box27686_15_gram1158_run0 := by decide +kernel

private theorem box27686_15_gram1158_run : box27686_15_gram1157_left.bind (run row27686Orientation.signs 9 0x40314351a3415471435175a154a1a471a051) = box27686_15_gram1158_run0 :=
  box27686_15_gram1158_run0_eq

private def box27686_15_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1158_run0 0 0 3 7 (75275052380290) false).map Grid.toRows)
private def box27686_15_gram1158_left : Option (Grid 12) := box27686_15_gram1158_leftRows.map Grid.ofRows
private theorem box27686_15_gram1158_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1158_run0 0 0 3 7 (75275052380290) false = box27686_15_gram1158_left := by decide +kernel

private def box27686_15_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1158_run0 0 0 3 7 (75275052380290) true).map Grid.toRows)
private def box27686_15_gram1158_right : Option (Grid 12) := box27686_15_gram1158_rightRows.map Grid.ofRows
private theorem box27686_15_gram1158_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1158_run0 0 0 3 7 (75275052380290) true = box27686_15_gram1158_right := by decide +kernel

private def box27686_15_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1158_left.bind (run row27686Orientation.signs 32 0xa741a490a98080a990a8a084a174807387a0a4908490a980a940984090a8a084807387a084a08490807398a087a084a0a983807387a09830807387a0a940a375a07380737031))).map Grid.toRows)
private def box27686_15_gram1159_run0 : Option (Grid 12) := box27686_15_gram1159_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1159_run0_eq : (box27686_15_gram1158_left.bind (run row27686Orientation.signs 32 0xa741a490a98080a990a8a084a174807387a0a4908490a980a940984090a8a084807387a084a08490807398a087a084a0a983807387a09830807387a0a940a375a07380737031)) = box27686_15_gram1159_run0 := by decide +kernel

private def box27686_15_gram1159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1159_run0.bind (run row27686Orientation.signs 3 0xa741a490a980))).map Grid.toRows)
private def box27686_15_gram1159_run32 : Option (Grid 12) := box27686_15_gram1159_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1159_run32_eq : (box27686_15_gram1159_run0.bind (run row27686Orientation.signs 3 0xa741a490a980)) = box27686_15_gram1159_run32 := by decide +kernel

private theorem box27686_15_gram1159_run : box27686_15_gram1158_left.bind (run row27686Orientation.signs 35 0xa741a490a98080a990a8a084a174807387a0a4908490a980a940984090a8a084807387a084a08490807398a087a084a0a983807387a09830807387a0a940a375a07380737031) = box27686_15_gram1159_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa741a490a98080a990a8a084a174807387a0a4908490a980a940984090a8a084807387a084a08490807398a087a084a0a983807387a09830807387a0a940a375a07380737031 box27686_15_gram1159_run0_eq (box27686_15_gram1159_run32_eq)

def box27686_15_gram1159 : Tree 12 := .close 35 0xa741a490a98080a990a8a084a174807387a0a4908490a980a940984090a8a084807387a084a08490807398a087a084a0a983807387a09830807387a0a940a375a07380737031
private theorem box27686_15_gram1159_checked : box27686_15_gram1159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1158_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1159_run (by decide +kernel)

private def box27686_15_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1158_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_15_gram1160_run0 : Option (Grid 12) := box27686_15_gram1160_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1160_run0_eq : (box27686_15_gram1158_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_15_gram1160_run0 := by decide +kernel

private theorem box27686_15_gram1160_run : box27686_15_gram1158_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_15_gram1160_run0 :=
  box27686_15_gram1160_run0_eq

def box27686_15_gram1160 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_15_gram1160_checked : box27686_15_gram1160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1158_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1160_run (by decide +kernel)

def box27686_15_gram1158 : Tree 12 := .split 9 0x40314351a3415471435175a154a1a471a051 3 7 (75275052380290) box27686_15_gram1159 box27686_15_gram1160
private theorem box27686_15_gram1158_checked : box27686_15_gram1158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1157_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1158_run box27686_15_gram1158_left_eq box27686_15_gram1158_right_eq box27686_15_gram1159_checked box27686_15_gram1160_checked

private def box27686_15_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1157_right.bind (run row27686Orientation.signs 3 0xa751753171a5))).map Grid.toRows)
private def box27686_15_gram1161_run0 : Option (Grid 12) := box27686_15_gram1161_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1161_run0_eq : (box27686_15_gram1157_right.bind (run row27686Orientation.signs 3 0xa751753171a5)) = box27686_15_gram1161_run0 := by decide +kernel

private theorem box27686_15_gram1161_run : box27686_15_gram1157_right.bind (run row27686Orientation.signs 3 0xa751753171a5) = box27686_15_gram1161_run0 :=
  box27686_15_gram1161_run0_eq

def box27686_15_gram1161 : Tree 12 := .close 3 0xa751753171a5
private theorem box27686_15_gram1161_checked : box27686_15_gram1161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1157_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1161_run (by decide +kernel)

def box27686_15_gram1157 : Tree 12 := .split 7 0xa974507375a1a471437175317031 1 10 (137347822306155) box27686_15_gram1158 box27686_15_gram1161
theorem box27686_15_gram1157_checked : box27686_15_gram1157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1156_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1157_run box27686_15_gram1157_left_eq box27686_15_gram1157_right_eq box27686_15_gram1158_checked box27686_15_gram1161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
