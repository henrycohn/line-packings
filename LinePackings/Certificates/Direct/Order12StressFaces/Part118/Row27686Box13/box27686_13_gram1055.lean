module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1054_left.bind (run row27686Orientation.signs 7 0xa974507375a1a471437175317031))).map Grid.toRows)
private def box27686_13_gram1055_run0 : Option (Grid 12) := box27686_13_gram1055_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1055_run0_eq : (box27686_13_gram1054_left.bind (run row27686Orientation.signs 7 0xa974507375a1a471437175317031)) = box27686_13_gram1055_run0 := by decide +kernel

private theorem box27686_13_gram1055_run : box27686_13_gram1054_left.bind (run row27686Orientation.signs 7 0xa974507375a1a471437175317031) = box27686_13_gram1055_run0 :=
  box27686_13_gram1055_run0_eq

private def box27686_13_gram1055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1055_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram1055_left : Option (Grid 12) := box27686_13_gram1055_leftRows.map Grid.ofRows
private theorem box27686_13_gram1055_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1055_run0 0 0 1 10 (136710626180799) false = box27686_13_gram1055_left := by decide +kernel

private def box27686_13_gram1055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1055_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram1055_right : Option (Grid 12) := box27686_13_gram1055_rightRows.map Grid.ofRows
private theorem box27686_13_gram1055_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1055_run0 0 0 1 10 (136710626180799) true = box27686_13_gram1055_right := by decide +kernel

private def box27686_13_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1055_left.bind (run row27686Orientation.signs 7 0xa34140314351547175a1a471a051))).map Grid.toRows)
private def box27686_13_gram1056_run0 : Option (Grid 12) := box27686_13_gram1056_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1056_run0_eq : (box27686_13_gram1055_left.bind (run row27686Orientation.signs 7 0xa34140314351547175a1a471a051)) = box27686_13_gram1056_run0 := by decide +kernel

private theorem box27686_13_gram1056_run : box27686_13_gram1055_left.bind (run row27686Orientation.signs 7 0xa34140314351547175a1a471a051) = box27686_13_gram1056_run0 :=
  box27686_13_gram1056_run0_eq

private def box27686_13_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1056_run0 0 0 3 7 (74595369451563) false).map Grid.toRows)
private def box27686_13_gram1056_left : Option (Grid 12) := box27686_13_gram1056_leftRows.map Grid.ofRows
private theorem box27686_13_gram1056_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1056_run0 0 0 3 7 (74595369451563) false = box27686_13_gram1056_left := by decide +kernel

private def box27686_13_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1056_run0 0 0 3 7 (74595369451563) true).map Grid.toRows)
private def box27686_13_gram1056_right : Option (Grid 12) := box27686_13_gram1056_rightRows.map Grid.ofRows
private theorem box27686_13_gram1056_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1056_run0 0 0 3 7 (74595369451563) true = box27686_13_gram1056_right := by decide +kernel

private def box27686_13_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1056_left.bind (run row27686Orientation.signs 32 0xa980a94080a990a8a084807398a087a08490a980a480a940984090a880a4a084807387a084a0a4908490a983807398a087a084a0a983807387a09830807387a0a940a375a07380737031))).map Grid.toRows)
private def box27686_13_gram1057_run0 : Option (Grid 12) := box27686_13_gram1057_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1057_run0_eq : (box27686_13_gram1056_left.bind (run row27686Orientation.signs 32 0xa980a94080a990a8a084807398a087a08490a980a480a940984090a880a4a084807387a084a0a4908490a983807398a087a084a0a983807387a09830807387a0a940a375a07380737031)) = box27686_13_gram1057_run0 := by decide +kernel

private def box27686_13_gram1057_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1057_run0.bind (run row27686Orientation.signs 5 0xa980a94080a990a8a084))).map Grid.toRows)
private def box27686_13_gram1057_run32 : Option (Grid 12) := box27686_13_gram1057_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1057_run32_eq : (box27686_13_gram1057_run0.bind (run row27686Orientation.signs 5 0xa980a94080a990a8a084)) = box27686_13_gram1057_run32 := by decide +kernel

private theorem box27686_13_gram1057_run : box27686_13_gram1056_left.bind (run row27686Orientation.signs 37 0xa980a94080a990a8a084807398a087a08490a980a480a940984090a880a4a084807387a084a0a4908490a983807398a087a084a0a983807387a09830807387a0a940a375a07380737031) = box27686_13_gram1057_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa980a94080a990a8a084807398a087a08490a980a480a940984090a880a4a084807387a084a0a4908490a983807398a087a084a0a983807387a09830807387a0a940a375a07380737031 box27686_13_gram1057_run0_eq (box27686_13_gram1057_run32_eq)

def box27686_13_gram1057 : Tree 12 := .close 37 0xa980a94080a990a8a084807398a087a08490a980a480a940984090a880a4a084807387a084a0a4908490a983807398a087a084a0a983807387a09830807387a0a940a375a07380737031
private theorem box27686_13_gram1057_checked : box27686_13_gram1057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1056_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1057_run (by decide +kernel)

private def box27686_13_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1056_right.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_13_gram1058_run0 : Option (Grid 12) := box27686_13_gram1058_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1058_run0_eq : (box27686_13_gram1056_right.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_13_gram1058_run0 := by decide +kernel

private theorem box27686_13_gram1058_run : box27686_13_gram1056_right.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_13_gram1058_run0 :=
  box27686_13_gram1058_run0_eq

def box27686_13_gram1058 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_13_gram1058_checked : box27686_13_gram1058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1056_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1058_run (by decide +kernel)

def box27686_13_gram1056 : Tree 12 := .split 7 0xa34140314351547175a1a471a051 3 7 (74595369451563) box27686_13_gram1057 box27686_13_gram1058
private theorem box27686_13_gram1056_checked : box27686_13_gram1056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1055_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1056_run box27686_13_gram1056_left_eq box27686_13_gram1056_right_eq box27686_13_gram1057_checked box27686_13_gram1058_checked

private def box27686_13_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1055_right.bind (run row27686Orientation.signs 4 0xa751753171a575a1))).map Grid.toRows)
private def box27686_13_gram1059_run0 : Option (Grid 12) := box27686_13_gram1059_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1059_run0_eq : (box27686_13_gram1055_right.bind (run row27686Orientation.signs 4 0xa751753171a575a1)) = box27686_13_gram1059_run0 := by decide +kernel

private theorem box27686_13_gram1059_run : box27686_13_gram1055_right.bind (run row27686Orientation.signs 4 0xa751753171a575a1) = box27686_13_gram1059_run0 :=
  box27686_13_gram1059_run0_eq

def box27686_13_gram1059 : Tree 12 := .close 4 0xa751753171a575a1
private theorem box27686_13_gram1059_checked : box27686_13_gram1059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1055_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1059_run (by decide +kernel)

def box27686_13_gram1055 : Tree 12 := .split 7 0xa974507375a1a471437175317031 1 10 (136710626180799) box27686_13_gram1056 box27686_13_gram1059
theorem box27686_13_gram1055_checked : box27686_13_gram1055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1054_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1055_run box27686_13_gram1055_left_eq box27686_13_gram1055_right_eq box27686_13_gram1056_checked box27686_13_gram1059_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
