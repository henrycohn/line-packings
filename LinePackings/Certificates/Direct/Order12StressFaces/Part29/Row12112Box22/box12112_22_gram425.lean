module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram345_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_22_gram425_run0 : Option (Grid 12) := box12112_22_gram425_run0Rows.map Grid.ofRows
private theorem box12112_22_gram425_run0_eq : (box12112_22_gram345_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_22_gram425_run0 := by decide +kernel

private theorem box12112_22_gram425_run : box12112_22_gram345_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_22_gram425_run0 :=
  box12112_22_gram425_run0_eq

private def box12112_22_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram425_run0 0 0 2 3 (57527428670519) false).map Grid.toRows)
private def box12112_22_gram425_left : Option (Grid 12) := box12112_22_gram425_leftRows.map Grid.ofRows
private theorem box12112_22_gram425_left_eq : splitChild? row12112Orientation.signs box12112_22_gram425_run0 0 0 2 3 (57527428670519) false = box12112_22_gram425_left := by decide +kernel

private def box12112_22_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram425_run0 0 0 2 3 (57527428670519) true).map Grid.toRows)
private def box12112_22_gram425_right : Option (Grid 12) := box12112_22_gram425_rightRows.map Grid.ofRows
private theorem box12112_22_gram425_right_eq : splitChild? row12112Orientation.signs box12112_22_gram425_run0 0 0 2 3 (57527428670519) true = box12112_22_gram425_right := by decide +kernel

private def box12112_22_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram425_left.bind (run row12112Orientation.signs 7 0x9283936292866082863286526532))).map Grid.toRows)
private def box12112_22_gram426_run0 : Option (Grid 12) := box12112_22_gram426_run0Rows.map Grid.ofRows
private theorem box12112_22_gram426_run0_eq : (box12112_22_gram425_left.bind (run row12112Orientation.signs 7 0x9283936292866082863286526532)) = box12112_22_gram426_run0 := by decide +kernel

private theorem box12112_22_gram426_run : box12112_22_gram425_left.bind (run row12112Orientation.signs 7 0x9283936292866082863286526532) = box12112_22_gram426_run0 :=
  box12112_22_gram426_run0_eq

private def box12112_22_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram426_run0 0 0 3 6 (-52682235074837) false).map Grid.toRows)
private def box12112_22_gram426_left : Option (Grid 12) := box12112_22_gram426_leftRows.map Grid.ofRows
private theorem box12112_22_gram426_left_eq : splitChild? row12112Orientation.signs box12112_22_gram426_run0 0 0 3 6 (-52682235074837) false = box12112_22_gram426_left := by decide +kernel

private def box12112_22_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram426_run0 0 0 3 6 (-52682235074837) true).map Grid.toRows)
private def box12112_22_gram426_right : Option (Grid 12) := box12112_22_gram426_rightRows.map Grid.ofRows
private theorem box12112_22_gram426_right_eq : splitChild? row12112Orientation.signs box12112_22_gram426_run0 0 0 3 6 (-52682235074837) true = box12112_22_gram426_right := by decide +kernel

private def box12112_22_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram426_left.bind (run row12112Orientation.signs 10 0x63b77683863263b77683863263b7768363b77683))).map Grid.toRows)
private def box12112_22_gram427_run0 : Option (Grid 12) := box12112_22_gram427_run0Rows.map Grid.ofRows
private theorem box12112_22_gram427_run0_eq : (box12112_22_gram426_left.bind (run row12112Orientation.signs 10 0x63b77683863263b77683863263b7768363b77683)) = box12112_22_gram427_run0 := by decide +kernel

private theorem box12112_22_gram427_run : box12112_22_gram426_left.bind (run row12112Orientation.signs 10 0x63b77683863263b77683863263b7768363b77683) = box12112_22_gram427_run0 :=
  box12112_22_gram427_run0_eq

def box12112_22_gram427 : Tree 12 := .close 10 0x63b77683863263b77683863263b7768363b77683
private theorem box12112_22_gram427_checked : box12112_22_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram426_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram427_run (by decide +kernel)

private def box12112_22_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram426_right.bind (run row12112Orientation.signs 19 0x5432428182418431842143212130429854969586328692838263816363829362863261326130))).map Grid.toRows)
private def box12112_22_gram428_run0 : Option (Grid 12) := box12112_22_gram428_run0Rows.map Grid.ofRows
private theorem box12112_22_gram428_run0_eq : (box12112_22_gram426_right.bind (run row12112Orientation.signs 19 0x5432428182418431842143212130429854969586328692838263816363829362863261326130)) = box12112_22_gram428_run0 := by decide +kernel

private theorem box12112_22_gram428_run : box12112_22_gram426_right.bind (run row12112Orientation.signs 19 0x5432428182418431842143212130429854969586328692838263816363829362863261326130) = box12112_22_gram428_run0 :=
  box12112_22_gram428_run0_eq

def box12112_22_gram428 : Tree 12 := .close 19 0x5432428182418431842143212130429854969586328692838263816363829362863261326130
private theorem box12112_22_gram428_checked : box12112_22_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram426_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram428_run (by decide +kernel)

def box12112_22_gram426 : Tree 12 := .split 7 0x9283936292866082863286526532 3 6 (-52682235074837) box12112_22_gram427 box12112_22_gram428
private theorem box12112_22_gram426_checked : box12112_22_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram425_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram426_run box12112_22_gram426_left_eq box12112_22_gram426_right_eq box12112_22_gram427_checked box12112_22_gram428_checked

private def box12112_22_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram425_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_22_gram429_run0 : Option (Grid 12) := box12112_22_gram429_run0Rows.map Grid.ofRows
private theorem box12112_22_gram429_run0_eq : (box12112_22_gram425_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_22_gram429_run0 := by decide +kernel

private theorem box12112_22_gram429_run : box12112_22_gram425_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_22_gram429_run0 :=
  box12112_22_gram429_run0_eq

def box12112_22_gram429 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_22_gram429_checked : box12112_22_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram425_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram429_run (by decide +kernel)

def box12112_22_gram425 : Tree 12 := .split 1 0x4285 2 3 (57527428670519) box12112_22_gram426 box12112_22_gram429
theorem box12112_22_gram425_checked : box12112_22_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram345_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram425_run box12112_22_gram425_left_eq box12112_22_gram425_right_eq box12112_22_gram426_checked box12112_22_gram429_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
