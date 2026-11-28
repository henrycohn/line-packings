module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram363_right.bind (run row12112Orientation.signs 2 0x42856582))).map Grid.toRows)
private def box12112_23_gram443_run0 : Option (Grid 12) := box12112_23_gram443_run0Rows.map Grid.ofRows
private theorem box12112_23_gram443_run0_eq : (box12112_23_gram363_right.bind (run row12112Orientation.signs 2 0x42856582)) = box12112_23_gram443_run0 := by decide +kernel

private theorem box12112_23_gram443_run : box12112_23_gram363_right.bind (run row12112Orientation.signs 2 0x42856582) = box12112_23_gram443_run0 :=
  box12112_23_gram443_run0_eq

private def box12112_23_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram443_run0 0 0 2 3 (58005080364761) false).map Grid.toRows)
private def box12112_23_gram443_left : Option (Grid 12) := box12112_23_gram443_leftRows.map Grid.ofRows
private theorem box12112_23_gram443_left_eq : splitChild? row12112Orientation.signs box12112_23_gram443_run0 0 0 2 3 (58005080364761) false = box12112_23_gram443_left := by decide +kernel

private def box12112_23_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram443_run0 0 0 2 3 (58005080364761) true).map Grid.toRows)
private def box12112_23_gram443_right : Option (Grid 12) := box12112_23_gram443_rightRows.map Grid.ofRows
private theorem box12112_23_gram443_right_eq : splitChild? row12112Orientation.signs box12112_23_gram443_run0 0 0 2 3 (58005080364761) true = box12112_23_gram443_right := by decide +kernel

private def box12112_23_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram443_left.bind (run row12112Orientation.signs 7 0x9283936292866082863286526532))).map Grid.toRows)
private def box12112_23_gram444_run0 : Option (Grid 12) := box12112_23_gram444_run0Rows.map Grid.ofRows
private theorem box12112_23_gram444_run0_eq : (box12112_23_gram443_left.bind (run row12112Orientation.signs 7 0x9283936292866082863286526532)) = box12112_23_gram444_run0 := by decide +kernel

private theorem box12112_23_gram444_run : box12112_23_gram443_left.bind (run row12112Orientation.signs 7 0x9283936292866082863286526532) = box12112_23_gram444_run0 :=
  box12112_23_gram444_run0_eq

private def box12112_23_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram444_run0 0 0 3 6 (-52174765499981) false).map Grid.toRows)
private def box12112_23_gram444_left : Option (Grid 12) := box12112_23_gram444_leftRows.map Grid.ofRows
private theorem box12112_23_gram444_left_eq : splitChild? row12112Orientation.signs box12112_23_gram444_run0 0 0 3 6 (-52174765499981) false = box12112_23_gram444_left := by decide +kernel

private def box12112_23_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram444_run0 0 0 3 6 (-52174765499981) true).map Grid.toRows)
private def box12112_23_gram444_right : Option (Grid 12) := box12112_23_gram444_rightRows.map Grid.ofRows
private theorem box12112_23_gram444_right_eq : splitChild? row12112Orientation.signs box12112_23_gram444_run0 0 0 3 6 (-52174765499981) true = box12112_23_gram444_right := by decide +kernel

private def box12112_23_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram444_left.bind (run row12112Orientation.signs 19 0x63b77683863263b77683863263b77683863263b7768363b77683863263b77683863263b77683))).map Grid.toRows)
private def box12112_23_gram445_run0 : Option (Grid 12) := box12112_23_gram445_run0Rows.map Grid.ofRows
private theorem box12112_23_gram445_run0_eq : (box12112_23_gram444_left.bind (run row12112Orientation.signs 19 0x63b77683863263b77683863263b77683863263b7768363b77683863263b77683863263b77683)) = box12112_23_gram445_run0 := by decide +kernel

private theorem box12112_23_gram445_run : box12112_23_gram444_left.bind (run row12112Orientation.signs 19 0x63b77683863263b77683863263b77683863263b7768363b77683863263b77683863263b77683) = box12112_23_gram445_run0 :=
  box12112_23_gram445_run0_eq

def box12112_23_gram445 : Tree 12 := .close 19 0x63b77683863263b77683863263b77683863263b7768363b77683863263b77683863263b77683
private theorem box12112_23_gram445_checked : box12112_23_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram444_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram445_run (by decide +kernel)

private def box12112_23_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram444_right.bind (run row12112Orientation.signs 18 0x843243818431842143212130429832868465928382638163638293628632653261326130))).map Grid.toRows)
private def box12112_23_gram446_run0 : Option (Grid 12) := box12112_23_gram446_run0Rows.map Grid.ofRows
private theorem box12112_23_gram446_run0_eq : (box12112_23_gram444_right.bind (run row12112Orientation.signs 18 0x843243818431842143212130429832868465928382638163638293628632653261326130)) = box12112_23_gram446_run0 := by decide +kernel

private theorem box12112_23_gram446_run : box12112_23_gram444_right.bind (run row12112Orientation.signs 18 0x843243818431842143212130429832868465928382638163638293628632653261326130) = box12112_23_gram446_run0 :=
  box12112_23_gram446_run0_eq

def box12112_23_gram446 : Tree 12 := .close 18 0x843243818431842143212130429832868465928382638163638293628632653261326130
private theorem box12112_23_gram446_checked : box12112_23_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram444_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram446_run (by decide +kernel)

def box12112_23_gram444 : Tree 12 := .split 7 0x9283936292866082863286526532 3 6 (-52174765499981) box12112_23_gram445 box12112_23_gram446
private theorem box12112_23_gram444_checked : box12112_23_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram443_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram444_run box12112_23_gram444_left_eq box12112_23_gram444_right_eq box12112_23_gram445_checked box12112_23_gram446_checked

private def box12112_23_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram443_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_23_gram447_run0 : Option (Grid 12) := box12112_23_gram447_run0Rows.map Grid.ofRows
private theorem box12112_23_gram447_run0_eq : (box12112_23_gram443_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_23_gram447_run0 := by decide +kernel

private theorem box12112_23_gram447_run : box12112_23_gram443_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_23_gram447_run0 :=
  box12112_23_gram447_run0_eq

def box12112_23_gram447 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_23_gram447_checked : box12112_23_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram443_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram447_run (by decide +kernel)

def box12112_23_gram443 : Tree 12 := .split 2 0x42856582 2 3 (58005080364761) box12112_23_gram444 box12112_23_gram447
theorem box12112_23_gram443_checked : box12112_23_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram363_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram443_run box12112_23_gram443_left_eq box12112_23_gram443_right_eq box12112_23_gram444_checked box12112_23_gram447_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
