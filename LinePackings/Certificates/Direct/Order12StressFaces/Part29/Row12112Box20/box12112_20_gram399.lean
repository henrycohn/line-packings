module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_20_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram329_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_20_gram399_run0 : Option (Grid 12) := box12112_20_gram399_run0Rows.map Grid.ofRows
private theorem box12112_20_gram399_run0_eq : (box12112_20_gram329_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_20_gram399_run0 := by decide +kernel

private theorem box12112_20_gram399_run : box12112_20_gram329_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_20_gram399_run0 :=
  box12112_20_gram399_run0_eq

private def box12112_20_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram399_run0 0 0 2 3 (56573398103085) false).map Grid.toRows)
private def box12112_20_gram399_left : Option (Grid 12) := box12112_20_gram399_leftRows.map Grid.ofRows
private theorem box12112_20_gram399_left_eq : splitChild? row12112Orientation.signs box12112_20_gram399_run0 0 0 2 3 (56573398103085) false = box12112_20_gram399_left := by decide +kernel

private def box12112_20_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram399_run0 0 0 2 3 (56573398103085) true).map Grid.toRows)
private def box12112_20_gram399_right : Option (Grid 12) := box12112_20_gram399_rightRows.map Grid.ofRows
private theorem box12112_20_gram399_right_eq : splitChild? row12112Orientation.signs box12112_20_gram399_run0 0 0 2 3 (56573398103085) true = box12112_20_gram399_right := by decide +kernel

private def box12112_20_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram399_left.bind (run row12112Orientation.signs 3 0x863286526532))).map Grid.toRows)
private def box12112_20_gram400_run0 : Option (Grid 12) := box12112_20_gram400_run0Rows.map Grid.ofRows
private theorem box12112_20_gram400_run0_eq : (box12112_20_gram399_left.bind (run row12112Orientation.signs 3 0x863286526532)) = box12112_20_gram400_run0 := by decide +kernel

private theorem box12112_20_gram400_run : box12112_20_gram399_left.bind (run row12112Orientation.signs 3 0x863286526532) = box12112_20_gram400_run0 :=
  box12112_20_gram400_run0_eq

private def box12112_20_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram400_run0 0 0 3 6 (-53873226238796) false).map Grid.toRows)
private def box12112_20_gram400_left : Option (Grid 12) := box12112_20_gram400_leftRows.map Grid.ofRows
private theorem box12112_20_gram400_left_eq : splitChild? row12112Orientation.signs box12112_20_gram400_run0 0 0 3 6 (-53873226238796) false = box12112_20_gram400_left := by decide +kernel

private def box12112_20_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram400_run0 0 0 3 6 (-53873226238796) true).map Grid.toRows)
private def box12112_20_gram400_right : Option (Grid 12) := box12112_20_gram400_rightRows.map Grid.ofRows
private theorem box12112_20_gram400_right_eq : splitChild? row12112Orientation.signs box12112_20_gram400_run0 0 0 3 6 (-53873226238796) true = box12112_20_gram400_right := by decide +kernel

private def box12112_20_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram400_left.bind (run row12112Orientation.signs 7 0x63b77683863263b7768363b77683))).map Grid.toRows)
private def box12112_20_gram401_run0 : Option (Grid 12) := box12112_20_gram401_run0Rows.map Grid.ofRows
private theorem box12112_20_gram401_run0_eq : (box12112_20_gram400_left.bind (run row12112Orientation.signs 7 0x63b77683863263b7768363b77683)) = box12112_20_gram401_run0 := by decide +kernel

private theorem box12112_20_gram401_run : box12112_20_gram400_left.bind (run row12112Orientation.signs 7 0x63b77683863263b7768363b77683) = box12112_20_gram401_run0 :=
  box12112_20_gram401_run0_eq

def box12112_20_gram401 : Tree 12 := .close 7 0x63b77683863263b7768363b77683
private theorem box12112_20_gram401_checked : box12112_20_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram400_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram401_run (by decide +kernel)

private def box12112_20_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram400_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_20_gram402_run0 : Option (Grid 12) := box12112_20_gram402_run0Rows.map Grid.ofRows
private theorem box12112_20_gram402_run0_eq : (box12112_20_gram400_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_20_gram402_run0 := by decide +kernel

private theorem box12112_20_gram402_run : box12112_20_gram400_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_20_gram402_run0 :=
  box12112_20_gram402_run0_eq

def box12112_20_gram402 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_20_gram402_checked : box12112_20_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram400_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram402_run (by decide +kernel)

def box12112_20_gram400 : Tree 12 := .split 3 0x863286526532 3 6 (-53873226238796) box12112_20_gram401 box12112_20_gram402
private theorem box12112_20_gram400_checked : box12112_20_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram399_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram400_run box12112_20_gram400_left_eq box12112_20_gram400_right_eq box12112_20_gram401_checked box12112_20_gram402_checked

private def box12112_20_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram399_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_20_gram403_run0 : Option (Grid 12) := box12112_20_gram403_run0Rows.map Grid.ofRows
private theorem box12112_20_gram403_run0_eq : (box12112_20_gram399_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_20_gram403_run0 := by decide +kernel

private theorem box12112_20_gram403_run : box12112_20_gram399_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_20_gram403_run0 :=
  box12112_20_gram403_run0_eq

def box12112_20_gram403 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_20_gram403_checked : box12112_20_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram399_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram403_run (by decide +kernel)

def box12112_20_gram399 : Tree 12 := .split 1 0x4285 2 3 (56573398103085) box12112_20_gram400 box12112_20_gram403
theorem box12112_20_gram399_checked : box12112_20_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram329_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram399_run box12112_20_gram399_left_eq box12112_20_gram399_right_eq box12112_20_gram400_checked box12112_20_gram403_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
