module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_19_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram319_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_19_gram387_run0 : Option (Grid 12) := box12112_19_gram387_run0Rows.map Grid.ofRows
private theorem box12112_19_gram387_run0_eq : (box12112_19_gram319_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_19_gram387_run0 := by decide +kernel

private theorem box12112_19_gram387_run : box12112_19_gram319_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_19_gram387_run0 :=
  box12112_19_gram387_run0_eq

private def box12112_19_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram387_run0 0 0 2 3 (56097019229900) false).map Grid.toRows)
private def box12112_19_gram387_left : Option (Grid 12) := box12112_19_gram387_leftRows.map Grid.ofRows
private theorem box12112_19_gram387_left_eq : splitChild? row12112Orientation.signs box12112_19_gram387_run0 0 0 2 3 (56097019229900) false = box12112_19_gram387_left := by decide +kernel

private def box12112_19_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram387_run0 0 0 2 3 (56097019229900) true).map Grid.toRows)
private def box12112_19_gram387_right : Option (Grid 12) := box12112_19_gram387_rightRows.map Grid.ofRows
private theorem box12112_19_gram387_right_eq : splitChild? row12112Orientation.signs box12112_19_gram387_run0 0 0 2 3 (56097019229900) true = box12112_19_gram387_right := by decide +kernel

private def box12112_19_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram387_left.bind (run row12112Orientation.signs 3 0x863286526532))).map Grid.toRows)
private def box12112_19_gram388_run0 : Option (Grid 12) := box12112_19_gram388_run0Rows.map Grid.ofRows
private theorem box12112_19_gram388_run0_eq : (box12112_19_gram387_left.bind (run row12112Orientation.signs 3 0x863286526532)) = box12112_19_gram388_run0 := by decide +kernel

private theorem box12112_19_gram388_run : box12112_19_gram387_left.bind (run row12112Orientation.signs 3 0x863286526532) = box12112_19_gram388_run0 :=
  box12112_19_gram388_run0_eq

private def box12112_19_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram388_run0 0 0 3 6 (-54707986783793) false).map Grid.toRows)
private def box12112_19_gram388_left : Option (Grid 12) := box12112_19_gram388_leftRows.map Grid.ofRows
private theorem box12112_19_gram388_left_eq : splitChild? row12112Orientation.signs box12112_19_gram388_run0 0 0 3 6 (-54707986783793) false = box12112_19_gram388_left := by decide +kernel

private def box12112_19_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram388_run0 0 0 3 6 (-54707986783793) true).map Grid.toRows)
private def box12112_19_gram388_right : Option (Grid 12) := box12112_19_gram388_rightRows.map Grid.ofRows
private theorem box12112_19_gram388_right_eq : splitChild? row12112Orientation.signs box12112_19_gram388_run0 0 0 3 6 (-54707986783793) true = box12112_19_gram388_right := by decide +kernel

private def box12112_19_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram388_left.bind (run row12112Orientation.signs 6 0x63b7768363b7768363b77683))).map Grid.toRows)
private def box12112_19_gram389_run0 : Option (Grid 12) := box12112_19_gram389_run0Rows.map Grid.ofRows
private theorem box12112_19_gram389_run0_eq : (box12112_19_gram388_left.bind (run row12112Orientation.signs 6 0x63b7768363b7768363b77683)) = box12112_19_gram389_run0 := by decide +kernel

private theorem box12112_19_gram389_run : box12112_19_gram388_left.bind (run row12112Orientation.signs 6 0x63b7768363b7768363b77683) = box12112_19_gram389_run0 :=
  box12112_19_gram389_run0_eq

def box12112_19_gram389 : Tree 12 := .close 6 0x63b7768363b7768363b77683
private theorem box12112_19_gram389_checked : box12112_19_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram388_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram389_run (by decide +kernel)

private def box12112_19_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram388_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_19_gram390_run0 : Option (Grid 12) := box12112_19_gram390_run0Rows.map Grid.ofRows
private theorem box12112_19_gram390_run0_eq : (box12112_19_gram388_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_19_gram390_run0 := by decide +kernel

private theorem box12112_19_gram390_run : box12112_19_gram388_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_19_gram390_run0 :=
  box12112_19_gram390_run0_eq

def box12112_19_gram390 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_19_gram390_checked : box12112_19_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram388_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram390_run (by decide +kernel)

def box12112_19_gram388 : Tree 12 := .split 3 0x863286526532 3 6 (-54707986783793) box12112_19_gram389 box12112_19_gram390
private theorem box12112_19_gram388_checked : box12112_19_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram387_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram388_run box12112_19_gram388_left_eq box12112_19_gram388_right_eq box12112_19_gram389_checked box12112_19_gram390_checked

private def box12112_19_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram387_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_19_gram391_run0 : Option (Grid 12) := box12112_19_gram391_run0Rows.map Grid.ofRows
private theorem box12112_19_gram391_run0_eq : (box12112_19_gram387_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_19_gram391_run0 := by decide +kernel

private theorem box12112_19_gram391_run : box12112_19_gram387_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_19_gram391_run0 :=
  box12112_19_gram391_run0_eq

def box12112_19_gram391 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_19_gram391_checked : box12112_19_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram387_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram391_run (by decide +kernel)

def box12112_19_gram387 : Tree 12 := .split 1 0x4285 2 3 (56097019229900) box12112_19_gram388 box12112_19_gram391
theorem box12112_19_gram387_checked : box12112_19_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram319_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram387_run box12112_19_gram387_left_eq box12112_19_gram387_right_eq box12112_19_gram388_checked box12112_19_gram391_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
