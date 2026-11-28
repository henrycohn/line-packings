module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram335_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_21_gram409_run0 : Option (Grid 12) := box12112_21_gram409_run0Rows.map Grid.ofRows
private theorem box12112_21_gram409_run0_eq : (box12112_21_gram335_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_21_gram409_run0 := by decide +kernel

private theorem box12112_21_gram409_run : box12112_21_gram335_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_21_gram409_run0 :=
  box12112_21_gram409_run0_eq

private def box12112_21_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram409_run0 0 0 2 3 (57050201249959) false).map Grid.toRows)
private def box12112_21_gram409_left : Option (Grid 12) := box12112_21_gram409_leftRows.map Grid.ofRows
private theorem box12112_21_gram409_left_eq : splitChild? row12112Orientation.signs box12112_21_gram409_run0 0 0 2 3 (57050201249959) false = box12112_21_gram409_left := by decide +kernel

private def box12112_21_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram409_run0 0 0 2 3 (57050201249959) true).map Grid.toRows)
private def box12112_21_gram409_right : Option (Grid 12) := box12112_21_gram409_rightRows.map Grid.ofRows
private theorem box12112_21_gram409_right_eq : splitChild? row12112Orientation.signs box12112_21_gram409_run0 0 0 2 3 (57050201249959) true = box12112_21_gram409_right := by decide +kernel

private def box12112_21_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram409_left.bind (run row12112Orientation.signs 3 0x863286526532))).map Grid.toRows)
private def box12112_21_gram410_run0 : Option (Grid 12) := box12112_21_gram410_run0Rows.map Grid.ofRows
private theorem box12112_21_gram410_run0_eq : (box12112_21_gram409_left.bind (run row12112Orientation.signs 3 0x863286526532)) = box12112_21_gram410_run0 := by decide +kernel

private theorem box12112_21_gram410_run : box12112_21_gram409_left.bind (run row12112Orientation.signs 3 0x863286526532) = box12112_21_gram410_run0 :=
  box12112_21_gram410_run0_eq

private def box12112_21_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram410_run0 0 0 3 6 (-53188228579910) false).map Grid.toRows)
private def box12112_21_gram410_left : Option (Grid 12) := box12112_21_gram410_leftRows.map Grid.ofRows
private theorem box12112_21_gram410_left_eq : splitChild? row12112Orientation.signs box12112_21_gram410_run0 0 0 3 6 (-53188228579910) false = box12112_21_gram410_left := by decide +kernel

private def box12112_21_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram410_run0 0 0 3 6 (-53188228579910) true).map Grid.toRows)
private def box12112_21_gram410_right : Option (Grid 12) := box12112_21_gram410_rightRows.map Grid.ofRows
private theorem box12112_21_gram410_right_eq : splitChild? row12112Orientation.signs box12112_21_gram410_run0 0 0 3 6 (-53188228579910) true = box12112_21_gram410_right := by decide +kernel

private def box12112_21_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram410_left.bind (run row12112Orientation.signs 8 0x63b77683863263b77683863263b77683))).map Grid.toRows)
private def box12112_21_gram411_run0 : Option (Grid 12) := box12112_21_gram411_run0Rows.map Grid.ofRows
private theorem box12112_21_gram411_run0_eq : (box12112_21_gram410_left.bind (run row12112Orientation.signs 8 0x63b77683863263b77683863263b77683)) = box12112_21_gram411_run0 := by decide +kernel

private theorem box12112_21_gram411_run : box12112_21_gram410_left.bind (run row12112Orientation.signs 8 0x63b77683863263b77683863263b77683) = box12112_21_gram411_run0 :=
  box12112_21_gram411_run0_eq

def box12112_21_gram411 : Tree 12 := .close 8 0x63b77683863263b77683863263b77683
private theorem box12112_21_gram411_checked : box12112_21_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram410_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram411_run (by decide +kernel)

private def box12112_21_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram410_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_21_gram412_run0 : Option (Grid 12) := box12112_21_gram412_run0Rows.map Grid.ofRows
private theorem box12112_21_gram412_run0_eq : (box12112_21_gram410_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_21_gram412_run0 := by decide +kernel

private theorem box12112_21_gram412_run : box12112_21_gram410_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_21_gram412_run0 :=
  box12112_21_gram412_run0_eq

def box12112_21_gram412 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_21_gram412_checked : box12112_21_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram410_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram412_run (by decide +kernel)

def box12112_21_gram410 : Tree 12 := .split 3 0x863286526532 3 6 (-53188228579910) box12112_21_gram411 box12112_21_gram412
private theorem box12112_21_gram410_checked : box12112_21_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram409_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram410_run box12112_21_gram410_left_eq box12112_21_gram410_right_eq box12112_21_gram411_checked box12112_21_gram412_checked

private def box12112_21_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram409_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_21_gram413_run0 : Option (Grid 12) := box12112_21_gram413_run0Rows.map Grid.ofRows
private theorem box12112_21_gram413_run0_eq : (box12112_21_gram409_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_21_gram413_run0 := by decide +kernel

private theorem box12112_21_gram413_run : box12112_21_gram409_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_21_gram413_run0 :=
  box12112_21_gram413_run0_eq

def box12112_21_gram413 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_21_gram413_checked : box12112_21_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram409_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram413_run (by decide +kernel)

def box12112_21_gram409 : Tree 12 := .split 1 0x4285 2 3 (57050201249959) box12112_21_gram410 box12112_21_gram413
theorem box12112_21_gram409_checked : box12112_21_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram335_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram409_run box12112_21_gram409_left_eq box12112_21_gram409_right_eq box12112_21_gram410_checked box12112_21_gram413_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
