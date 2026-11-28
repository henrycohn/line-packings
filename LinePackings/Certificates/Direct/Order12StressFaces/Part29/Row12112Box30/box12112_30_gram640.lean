module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram506_right.bind (run row12112Orientation.signs 4 0x6130428560828652))).map Grid.toRows)
private def box12112_30_gram640_run0 : Option (Grid 12) := box12112_30_gram640_run0Rows.map Grid.ofRows
private theorem box12112_30_gram640_run0_eq : (box12112_30_gram506_right.bind (run row12112Orientation.signs 4 0x6130428560828652)) = box12112_30_gram640_run0 := by decide +kernel

private theorem box12112_30_gram640_run : box12112_30_gram506_right.bind (run row12112Orientation.signs 4 0x6130428560828652) = box12112_30_gram640_run0 :=
  box12112_30_gram640_run0_eq

private def box12112_30_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram640_run0 0 0 2 3 (61360521887359) false).map Grid.toRows)
private def box12112_30_gram640_left : Option (Grid 12) := box12112_30_gram640_leftRows.map Grid.ofRows
private theorem box12112_30_gram640_left_eq : splitChild? row12112Orientation.signs box12112_30_gram640_run0 0 0 2 3 (61360521887359) false = box12112_30_gram640_left := by decide +kernel

private def box12112_30_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram640_run0 0 0 2 3 (61360521887359) true).map Grid.toRows)
private def box12112_30_gram640_right : Option (Grid 12) := box12112_30_gram640_rightRows.map Grid.ofRows
private theorem box12112_30_gram640_right_eq : splitChild? row12112Orientation.signs box12112_30_gram640_run0 0 0 2 3 (61360521887359) true = box12112_30_gram640_right := by decide +kernel

private def box12112_30_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram640_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_30_gram641_run0 : Option (Grid 12) := box12112_30_gram641_run0Rows.map Grid.ofRows
private theorem box12112_30_gram641_run0_eq : (box12112_30_gram640_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_30_gram641_run0 := by decide +kernel

private theorem box12112_30_gram641_run : box12112_30_gram640_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_30_gram641_run0 :=
  box12112_30_gram641_run0_eq

def box12112_30_gram641 : Tree 12 := .close 3 0x865286326532
private theorem box12112_30_gram641_checked : box12112_30_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram640_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram641_run (by decide +kernel)

private def box12112_30_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram640_right.bind (run row12112Orientation.signs 2 0x42102130))).map Grid.toRows)
private def box12112_30_gram642_run0 : Option (Grid 12) := box12112_30_gram642_run0Rows.map Grid.ofRows
private theorem box12112_30_gram642_run0_eq : (box12112_30_gram640_right.bind (run row12112Orientation.signs 2 0x42102130)) = box12112_30_gram642_run0 := by decide +kernel

private theorem box12112_30_gram642_run : box12112_30_gram640_right.bind (run row12112Orientation.signs 2 0x42102130) = box12112_30_gram642_run0 :=
  box12112_30_gram642_run0_eq

private def box12112_30_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram642_run0 0 0 3 6 (-1654642292265) false).map Grid.toRows)
private def box12112_30_gram642_left : Option (Grid 12) := box12112_30_gram642_leftRows.map Grid.ofRows
private theorem box12112_30_gram642_left_eq : splitChild? row12112Orientation.signs box12112_30_gram642_run0 0 0 3 6 (-1654642292265) false = box12112_30_gram642_left := by decide +kernel

private def box12112_30_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram642_run0 0 0 3 6 (-1654642292265) true).map Grid.toRows)
private def box12112_30_gram642_right : Option (Grid 12) := box12112_30_gram642_rightRows.map Grid.ofRows
private theorem box12112_30_gram642_right_eq : splitChild? row12112Orientation.signs box12112_30_gram642_run0 0 0 3 6 (-1654642292265) true = box12112_30_gram642_right := by decide +kernel

private def box12112_30_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram642_left.bind (run row12112Orientation.signs 2 0x81636132))).map Grid.toRows)
private def box12112_30_gram643_run0 : Option (Grid 12) := box12112_30_gram643_run0Rows.map Grid.ofRows
private theorem box12112_30_gram643_run0_eq : (box12112_30_gram642_left.bind (run row12112Orientation.signs 2 0x81636132)) = box12112_30_gram643_run0 := by decide +kernel

private theorem box12112_30_gram643_run : box12112_30_gram642_left.bind (run row12112Orientation.signs 2 0x81636132) = box12112_30_gram643_run0 :=
  box12112_30_gram643_run0_eq

private def box12112_30_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram643_run0 0 0 2 8 (-52331092921399) false).map Grid.toRows)
private def box12112_30_gram643_left : Option (Grid 12) := box12112_30_gram643_leftRows.map Grid.ofRows
private theorem box12112_30_gram643_left_eq : splitChild? row12112Orientation.signs box12112_30_gram643_run0 0 0 2 8 (-52331092921399) false = box12112_30_gram643_left := by decide +kernel

private def box12112_30_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram643_run0 0 0 2 8 (-52331092921399) true).map Grid.toRows)
private def box12112_30_gram643_right : Option (Grid 12) := box12112_30_gram643_rightRows.map Grid.ofRows
private theorem box12112_30_gram643_right_eq : splitChild? row12112Orientation.signs box12112_30_gram643_run0 0 0 2 8 (-52331092921399) true = box12112_30_gram643_right := by decide +kernel

private def box12112_30_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram643_left.bind (run row12112Orientation.signs 7 0x4031432140214285438184218132))).map Grid.toRows)
private def box12112_30_gram644_run0 : Option (Grid 12) := box12112_30_gram644_run0Rows.map Grid.ofRows
private theorem box12112_30_gram644_run0_eq : (box12112_30_gram643_left.bind (run row12112Orientation.signs 7 0x4031432140214285438184218132)) = box12112_30_gram644_run0 := by decide +kernel

private theorem box12112_30_gram644_run : box12112_30_gram643_left.bind (run row12112Orientation.signs 7 0x4031432140214285438184218132) = box12112_30_gram644_run0 :=
  box12112_30_gram644_run0_eq

def box12112_30_gram644 : Tree 12 := .close 7 0x4031432140214285438184218132
private theorem box12112_30_gram644_checked : box12112_30_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram643_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram644_run (by decide +kernel)

private def box12112_30_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram643_right.bind (run row12112Orientation.signs 5 0x84318421432142858132))).map Grid.toRows)
private def box12112_30_gram645_run0 : Option (Grid 12) := box12112_30_gram645_run0Rows.map Grid.ofRows
private theorem box12112_30_gram645_run0_eq : (box12112_30_gram643_right.bind (run row12112Orientation.signs 5 0x84318421432142858132)) = box12112_30_gram645_run0 := by decide +kernel

private theorem box12112_30_gram645_run : box12112_30_gram643_right.bind (run row12112Orientation.signs 5 0x84318421432142858132) = box12112_30_gram645_run0 :=
  box12112_30_gram645_run0_eq

def box12112_30_gram645 : Tree 12 := .close 5 0x84318421432142858132
private theorem box12112_30_gram645_checked : box12112_30_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram643_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram645_run (by decide +kernel)

def box12112_30_gram643 : Tree 12 := .split 2 0x81636132 2 8 (-52331092921399) box12112_30_gram644 box12112_30_gram645
private theorem box12112_30_gram643_checked : box12112_30_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram642_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram643_run box12112_30_gram643_left_eq box12112_30_gram643_right_eq box12112_30_gram644_checked box12112_30_gram645_checked

private theorem box12112_30_gram646_run : box12112_30_gram642_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram642_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram642_right

private def box12112_30_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram642_right 0 0 2 8 (-52331092921399) false).map Grid.toRows)
private def box12112_30_gram646_left : Option (Grid 12) := box12112_30_gram646_leftRows.map Grid.ofRows
private theorem box12112_30_gram646_left_eq : splitChild? row12112Orientation.signs box12112_30_gram642_right 0 0 2 8 (-52331092921399) false = box12112_30_gram646_left := by decide +kernel

private def box12112_30_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram642_right 0 0 2 8 (-52331092921399) true).map Grid.toRows)
private def box12112_30_gram646_right : Option (Grid 12) := box12112_30_gram646_rightRows.map Grid.ofRows
private theorem box12112_30_gram646_right_eq : splitChild? row12112Orientation.signs box12112_30_gram642_right 0 0 2 8 (-52331092921399) true = box12112_30_gram646_right := by decide +kernel

private def box12112_30_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram646_left.bind (run row12112Orientation.signs 9 0x403143214021428543818421816361828132))).map Grid.toRows)
private def box12112_30_gram647_run0 : Option (Grid 12) := box12112_30_gram647_run0Rows.map Grid.ofRows
private theorem box12112_30_gram647_run0_eq : (box12112_30_gram646_left.bind (run row12112Orientation.signs 9 0x403143214021428543818421816361828132)) = box12112_30_gram647_run0 := by decide +kernel

private theorem box12112_30_gram647_run : box12112_30_gram646_left.bind (run row12112Orientation.signs 9 0x403143214021428543818421816361828132) = box12112_30_gram647_run0 :=
  box12112_30_gram647_run0_eq

def box12112_30_gram647 : Tree 12 := .close 9 0x403143214021428543818421816361828132
private theorem box12112_30_gram647_checked : box12112_30_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram646_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram647_run (by decide +kernel)

private def box12112_30_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram646_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_30_gram648_run0 : Option (Grid 12) := box12112_30_gram648_run0Rows.map Grid.ofRows
private theorem box12112_30_gram648_run0_eq : (box12112_30_gram646_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_30_gram648_run0 := by decide +kernel

private theorem box12112_30_gram648_run : box12112_30_gram646_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_30_gram648_run0 :=
  box12112_30_gram648_run0_eq

def box12112_30_gram648 : Tree 12 := .close 2 0x86528632
private theorem box12112_30_gram648_checked : box12112_30_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram646_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram648_run (by decide +kernel)

def box12112_30_gram646 : Tree 12 := .split 0 0x0 2 8 (-52331092921399) box12112_30_gram647 box12112_30_gram648
private theorem box12112_30_gram646_checked : box12112_30_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram642_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram646_run box12112_30_gram646_left_eq box12112_30_gram646_right_eq box12112_30_gram647_checked box12112_30_gram648_checked

def box12112_30_gram642 : Tree 12 := .split 2 0x42102130 3 6 (-1654642292265) box12112_30_gram643 box12112_30_gram646
private theorem box12112_30_gram642_checked : box12112_30_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram640_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram642_run box12112_30_gram642_left_eq box12112_30_gram642_right_eq box12112_30_gram643_checked box12112_30_gram646_checked

def box12112_30_gram640 : Tree 12 := .split 4 0x6130428560828652 2 3 (61360521887359) box12112_30_gram641 box12112_30_gram642
theorem box12112_30_gram640_checked : box12112_30_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram506_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram640_run box12112_30_gram640_left_eq box12112_30_gram640_right_eq box12112_30_gram641_checked box12112_30_gram642_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
