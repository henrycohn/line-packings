module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram506_right.bind (run row12112Orientation.signs 4 0x6130428560828652))).map Grid.toRows)
private def box12112_29_gram634_run0 : Option (Grid 12) := box12112_29_gram634_run0Rows.map Grid.ofRows
private theorem box12112_29_gram634_run0_eq : (box12112_29_gram506_right.bind (run row12112Orientation.signs 4 0x6130428560828652)) = box12112_29_gram634_run0 := by decide +kernel

private theorem box12112_29_gram634_run : box12112_29_gram506_right.bind (run row12112Orientation.signs 4 0x6130428560828652) = box12112_29_gram634_run0 :=
  box12112_29_gram634_run0_eq

private def box12112_29_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram634_run0 0 0 2 3 (60879900277411) false).map Grid.toRows)
private def box12112_29_gram634_left : Option (Grid 12) := box12112_29_gram634_leftRows.map Grid.ofRows
private theorem box12112_29_gram634_left_eq : splitChild? row12112Orientation.signs box12112_29_gram634_run0 0 0 2 3 (60879900277411) false = box12112_29_gram634_left := by decide +kernel

private def box12112_29_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram634_run0 0 0 2 3 (60879900277411) true).map Grid.toRows)
private def box12112_29_gram634_right : Option (Grid 12) := box12112_29_gram634_rightRows.map Grid.ofRows
private theorem box12112_29_gram634_right_eq : splitChild? row12112Orientation.signs box12112_29_gram634_run0 0 0 2 3 (60879900277411) true = box12112_29_gram634_right := by decide +kernel

private def box12112_29_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram634_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_29_gram635_run0 : Option (Grid 12) := box12112_29_gram635_run0Rows.map Grid.ofRows
private theorem box12112_29_gram635_run0_eq : (box12112_29_gram634_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_29_gram635_run0 := by decide +kernel

private theorem box12112_29_gram635_run : box12112_29_gram634_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_29_gram635_run0 :=
  box12112_29_gram635_run0_eq

def box12112_29_gram635 : Tree 12 := .close 3 0x865286326532
private theorem box12112_29_gram635_checked : box12112_29_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram634_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram635_run (by decide +kernel)

private def box12112_29_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram634_right.bind (run row12112Orientation.signs 2 0x42102130))).map Grid.toRows)
private def box12112_29_gram636_run0 : Option (Grid 12) := box12112_29_gram636_run0Rows.map Grid.ofRows
private theorem box12112_29_gram636_run0_eq : (box12112_29_gram634_right.bind (run row12112Orientation.signs 2 0x42102130)) = box12112_29_gram636_run0 := by decide +kernel

private theorem box12112_29_gram636_run : box12112_29_gram634_right.bind (run row12112Orientation.signs 2 0x42102130) = box12112_29_gram636_run0 :=
  box12112_29_gram636_run0_eq

private def box12112_29_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram636_run0 0 0 3 6 (-2111913671677) false).map Grid.toRows)
private def box12112_29_gram636_left : Option (Grid 12) := box12112_29_gram636_leftRows.map Grid.ofRows
private theorem box12112_29_gram636_left_eq : splitChild? row12112Orientation.signs box12112_29_gram636_run0 0 0 3 6 (-2111913671677) false = box12112_29_gram636_left := by decide +kernel

private def box12112_29_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram636_run0 0 0 3 6 (-2111913671677) true).map Grid.toRows)
private def box12112_29_gram636_right : Option (Grid 12) := box12112_29_gram636_rightRows.map Grid.ofRows
private theorem box12112_29_gram636_right_eq : splitChild? row12112Orientation.signs box12112_29_gram636_run0 0 0 3 6 (-2111913671677) true = box12112_29_gram636_right := by decide +kernel

private def box12112_29_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram636_left.bind (run row12112Orientation.signs 2 0x81636132))).map Grid.toRows)
private def box12112_29_gram637_run0 : Option (Grid 12) := box12112_29_gram637_run0Rows.map Grid.ofRows
private theorem box12112_29_gram637_run0_eq : (box12112_29_gram636_left.bind (run row12112Orientation.signs 2 0x81636132)) = box12112_29_gram637_run0 := by decide +kernel

private theorem box12112_29_gram637_run : box12112_29_gram636_left.bind (run row12112Orientation.signs 2 0x81636132) = box12112_29_gram637_run0 :=
  box12112_29_gram637_run0_eq

private def box12112_29_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram637_run0 0 0 2 8 (-51827411798674) false).map Grid.toRows)
private def box12112_29_gram637_left : Option (Grid 12) := box12112_29_gram637_leftRows.map Grid.ofRows
private theorem box12112_29_gram637_left_eq : splitChild? row12112Orientation.signs box12112_29_gram637_run0 0 0 2 8 (-51827411798674) false = box12112_29_gram637_left := by decide +kernel

private def box12112_29_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram637_run0 0 0 2 8 (-51827411798674) true).map Grid.toRows)
private def box12112_29_gram637_right : Option (Grid 12) := box12112_29_gram637_rightRows.map Grid.ofRows
private theorem box12112_29_gram637_right_eq : splitChild? row12112Orientation.signs box12112_29_gram637_run0 0 0 2 8 (-51827411798674) true = box12112_29_gram637_right := by decide +kernel

private def box12112_29_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram637_left.bind (run row12112Orientation.signs 7 0x4031432140214285438184218132))).map Grid.toRows)
private def box12112_29_gram638_run0 : Option (Grid 12) := box12112_29_gram638_run0Rows.map Grid.ofRows
private theorem box12112_29_gram638_run0_eq : (box12112_29_gram637_left.bind (run row12112Orientation.signs 7 0x4031432140214285438184218132)) = box12112_29_gram638_run0 := by decide +kernel

private theorem box12112_29_gram638_run : box12112_29_gram637_left.bind (run row12112Orientation.signs 7 0x4031432140214285438184218132) = box12112_29_gram638_run0 :=
  box12112_29_gram638_run0_eq

def box12112_29_gram638 : Tree 12 := .close 7 0x4031432140214285438184218132
private theorem box12112_29_gram638_checked : box12112_29_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram637_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram638_run (by decide +kernel)

private def box12112_29_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram637_right.bind (run row12112Orientation.signs 5 0x84318421432142858132))).map Grid.toRows)
private def box12112_29_gram639_run0 : Option (Grid 12) := box12112_29_gram639_run0Rows.map Grid.ofRows
private theorem box12112_29_gram639_run0_eq : (box12112_29_gram637_right.bind (run row12112Orientation.signs 5 0x84318421432142858132)) = box12112_29_gram639_run0 := by decide +kernel

private theorem box12112_29_gram639_run : box12112_29_gram637_right.bind (run row12112Orientation.signs 5 0x84318421432142858132) = box12112_29_gram639_run0 :=
  box12112_29_gram639_run0_eq

def box12112_29_gram639 : Tree 12 := .close 5 0x84318421432142858132
private theorem box12112_29_gram639_checked : box12112_29_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram637_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram639_run (by decide +kernel)

def box12112_29_gram637 : Tree 12 := .split 2 0x81636132 2 8 (-51827411798674) box12112_29_gram638 box12112_29_gram639
private theorem box12112_29_gram637_checked : box12112_29_gram637.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram636_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram637_run box12112_29_gram637_left_eq box12112_29_gram637_right_eq box12112_29_gram638_checked box12112_29_gram639_checked

private def box12112_29_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram636_right.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_29_gram640_run0 : Option (Grid 12) := box12112_29_gram640_run0Rows.map Grid.ofRows
private theorem box12112_29_gram640_run0_eq : (box12112_29_gram636_right.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_29_gram640_run0 := by decide +kernel

private theorem box12112_29_gram640_run : box12112_29_gram636_right.bind (run row12112Orientation.signs 2 0x86526532) = box12112_29_gram640_run0 :=
  box12112_29_gram640_run0_eq

private def box12112_29_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram640_run0 0 0 2 8 (-51827411798674) false).map Grid.toRows)
private def box12112_29_gram640_left : Option (Grid 12) := box12112_29_gram640_leftRows.map Grid.ofRows
private theorem box12112_29_gram640_left_eq : splitChild? row12112Orientation.signs box12112_29_gram640_run0 0 0 2 8 (-51827411798674) false = box12112_29_gram640_left := by decide +kernel

private def box12112_29_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram640_run0 0 0 2 8 (-51827411798674) true).map Grid.toRows)
private def box12112_29_gram640_right : Option (Grid 12) := box12112_29_gram640_rightRows.map Grid.ofRows
private theorem box12112_29_gram640_right_eq : splitChild? row12112Orientation.signs box12112_29_gram640_run0 0 0 2 8 (-51827411798674) true = box12112_29_gram640_right := by decide +kernel

private def box12112_29_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram640_left.bind (run row12112Orientation.signs 14 0x82418431842143212130429892863286846581636582618286328132))).map Grid.toRows)
private def box12112_29_gram641_run0 : Option (Grid 12) := box12112_29_gram641_run0Rows.map Grid.ofRows
private theorem box12112_29_gram641_run0_eq : (box12112_29_gram640_left.bind (run row12112Orientation.signs 14 0x82418431842143212130429892863286846581636582618286328132)) = box12112_29_gram641_run0 := by decide +kernel

private theorem box12112_29_gram641_run : box12112_29_gram640_left.bind (run row12112Orientation.signs 14 0x82418431842143212130429892863286846581636582618286328132) = box12112_29_gram641_run0 :=
  box12112_29_gram641_run0_eq

def box12112_29_gram641 : Tree 12 := .close 14 0x82418431842143212130429892863286846581636582618286328132
private theorem box12112_29_gram641_checked : box12112_29_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram640_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram641_run (by decide +kernel)

private def box12112_29_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram640_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_29_gram642_run0 : Option (Grid 12) := box12112_29_gram642_run0Rows.map Grid.ofRows
private theorem box12112_29_gram642_run0_eq : (box12112_29_gram640_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_29_gram642_run0 := by decide +kernel

private theorem box12112_29_gram642_run : box12112_29_gram640_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_29_gram642_run0 :=
  box12112_29_gram642_run0_eq

def box12112_29_gram642 : Tree 12 := .close 1 0x8632
private theorem box12112_29_gram642_checked : box12112_29_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram640_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram642_run (by decide +kernel)

def box12112_29_gram640 : Tree 12 := .split 2 0x86526532 2 8 (-51827411798674) box12112_29_gram641 box12112_29_gram642
private theorem box12112_29_gram640_checked : box12112_29_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram636_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram640_run box12112_29_gram640_left_eq box12112_29_gram640_right_eq box12112_29_gram641_checked box12112_29_gram642_checked

def box12112_29_gram636 : Tree 12 := .split 2 0x42102130 3 6 (-2111913671677) box12112_29_gram637 box12112_29_gram640
private theorem box12112_29_gram636_checked : box12112_29_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram634_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram636_run box12112_29_gram636_left_eq box12112_29_gram636_right_eq box12112_29_gram637_checked box12112_29_gram640_checked

def box12112_29_gram634 : Tree 12 := .split 4 0x6130428560828652 2 3 (60879900277411) box12112_29_gram635 box12112_29_gram636
theorem box12112_29_gram634_checked : box12112_29_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram506_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram634_run box12112_29_gram634_left_eq box12112_29_gram634_right_eq box12112_29_gram635_checked box12112_29_gram636_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
