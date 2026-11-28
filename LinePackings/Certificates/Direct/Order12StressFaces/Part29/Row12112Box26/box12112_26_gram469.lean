module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram383_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_26_gram469_run0 : Option (Grid 12) := box12112_26_gram469_run0Rows.map Grid.ofRows
private theorem box12112_26_gram469_run0_eq : (box12112_26_gram383_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_26_gram469_run0 := by decide +kernel

private theorem box12112_26_gram469_run : box12112_26_gram383_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_26_gram469_run0 :=
  box12112_26_gram469_run0_eq

private def box12112_26_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram469_run0 0 0 2 3 (59440581089563) false).map Grid.toRows)
private def box12112_26_gram469_left : Option (Grid 12) := box12112_26_gram469_leftRows.map Grid.ofRows
private theorem box12112_26_gram469_left_eq : splitChild? row12112Orientation.signs box12112_26_gram469_run0 0 0 2 3 (59440581089563) false = box12112_26_gram469_left := by decide +kernel

private def box12112_26_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram469_run0 0 0 2 3 (59440581089563) true).map Grid.toRows)
private def box12112_26_gram469_right : Option (Grid 12) := box12112_26_gram469_rightRows.map Grid.ofRows
private theorem box12112_26_gram469_right_eq : splitChild? row12112Orientation.signs box12112_26_gram469_run0 0 0 2 3 (59440581089563) true = box12112_26_gram469_right := by decide +kernel

private def box12112_26_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram469_left.bind (run row12112Orientation.signs 8 0x92839362928686326082865265322130))).map Grid.toRows)
private def box12112_26_gram470_run0 : Option (Grid 12) := box12112_26_gram470_run0Rows.map Grid.ofRows
private theorem box12112_26_gram470_run0_eq : (box12112_26_gram469_left.bind (run row12112Orientation.signs 8 0x92839362928686326082865265322130)) = box12112_26_gram470_run0 := by decide +kernel

private theorem box12112_26_gram470_run : box12112_26_gram469_left.bind (run row12112Orientation.signs 8 0x92839362928686326082865265322130) = box12112_26_gram470_run0 :=
  box12112_26_gram470_run0_eq

private def box12112_26_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram470_run0 0 0 3 6 (-50643487233730) false).map Grid.toRows)
private def box12112_26_gram470_left : Option (Grid 12) := box12112_26_gram470_leftRows.map Grid.ofRows
private theorem box12112_26_gram470_left_eq : splitChild? row12112Orientation.signs box12112_26_gram470_run0 0 0 3 6 (-50643487233730) false = box12112_26_gram470_left := by decide +kernel

private def box12112_26_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram470_run0 0 0 3 6 (-50643487233730) true).map Grid.toRows)
private def box12112_26_gram470_right : Option (Grid 12) := box12112_26_gram470_rightRows.map Grid.ofRows
private theorem box12112_26_gram470_right_eq : splitChild? row12112Orientation.signs box12112_26_gram470_run0 0 0 3 6 (-50643487233730) true = box12112_26_gram470_right := by decide +kernel

private def box12112_26_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram470_left.bind (run row12112Orientation.signs 1 0x9362))).map Grid.toRows)
private def box12112_26_gram471_run0 : Option (Grid 12) := box12112_26_gram471_run0Rows.map Grid.ofRows
private theorem box12112_26_gram471_run0_eq : (box12112_26_gram470_left.bind (run row12112Orientation.signs 1 0x9362)) = box12112_26_gram471_run0 := by decide +kernel

private theorem box12112_26_gram471_run : box12112_26_gram470_left.bind (run row12112Orientation.signs 1 0x9362) = box12112_26_gram471_run0 :=
  box12112_26_gram471_run0_eq

private def box12112_26_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram471_run0 0 0 2 8 (-50318914074801) false).map Grid.toRows)
private def box12112_26_gram471_left : Option (Grid 12) := box12112_26_gram471_leftRows.map Grid.ofRows
private theorem box12112_26_gram471_left_eq : splitChild? row12112Orientation.signs box12112_26_gram471_run0 0 0 2 8 (-50318914074801) false = box12112_26_gram471_left := by decide +kernel

private def box12112_26_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram471_run0 0 0 2 8 (-50318914074801) true).map Grid.toRows)
private def box12112_26_gram471_right : Option (Grid 12) := box12112_26_gram471_rightRows.map Grid.ofRows
private theorem box12112_26_gram471_right_eq : splitChild? row12112Orientation.signs box12112_26_gram471_run0 0 0 2 8 (-50318914074801) true = box12112_26_gram471_right := by decide +kernel

private def box12112_26_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram471_left.bind (run row12112Orientation.signs 2 0x42989283))).map Grid.toRows)
private def box12112_26_gram472_run0 : Option (Grid 12) := box12112_26_gram472_run0Rows.map Grid.ofRows
private theorem box12112_26_gram472_run0_eq : (box12112_26_gram471_left.bind (run row12112Orientation.signs 2 0x42989283)) = box12112_26_gram472_run0 := by decide +kernel

private theorem box12112_26_gram472_run : box12112_26_gram471_left.bind (run row12112Orientation.signs 2 0x42989283) = box12112_26_gram472_run0 :=
  box12112_26_gram472_run0_eq

private def box12112_26_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram472_run0 0 0 2 3 (43561436595945) false).map Grid.toRows)
private def box12112_26_gram472_left : Option (Grid 12) := box12112_26_gram472_leftRows.map Grid.ofRows
private theorem box12112_26_gram472_left_eq : splitChild? row12112Orientation.signs box12112_26_gram472_run0 0 0 2 3 (43561436595945) false = box12112_26_gram472_left := by decide +kernel

private def box12112_26_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram472_run0 0 0 2 3 (43561436595945) true).map Grid.toRows)
private def box12112_26_gram472_right : Option (Grid 12) := box12112_26_gram472_rightRows.map Grid.ofRows
private theorem box12112_26_gram472_right_eq : splitChild? row12112Orientation.signs box12112_26_gram472_run0 0 0 2 3 (43561436595945) true = box12112_26_gram472_right := by decide +kernel

private def box12112_26_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram472_left.bind (run row12112Orientation.signs 9 0x843184214321218042989283813280322130))).map Grid.toRows)
private def box12112_26_gram473_run0 : Option (Grid 12) := box12112_26_gram473_run0Rows.map Grid.ofRows
private theorem box12112_26_gram473_run0_eq : (box12112_26_gram472_left.bind (run row12112Orientation.signs 9 0x843184214321218042989283813280322130)) = box12112_26_gram473_run0 := by decide +kernel

private theorem box12112_26_gram473_run : box12112_26_gram472_left.bind (run row12112Orientation.signs 9 0x843184214321218042989283813280322130) = box12112_26_gram473_run0 :=
  box12112_26_gram473_run0_eq

def box12112_26_gram473 : Tree 12 := .close 9 0x843184214321218042989283813280322130
private theorem box12112_26_gram473_checked : box12112_26_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram472_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram473_run (by decide +kernel)

private def box12112_26_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram472_right.bind (run row12112Orientation.signs 5 0x81438432813243212130))).map Grid.toRows)
private def box12112_26_gram474_run0 : Option (Grid 12) := box12112_26_gram474_run0Rows.map Grid.ofRows
private theorem box12112_26_gram474_run0_eq : (box12112_26_gram472_right.bind (run row12112Orientation.signs 5 0x81438432813243212130)) = box12112_26_gram474_run0 := by decide +kernel

private theorem box12112_26_gram474_run : box12112_26_gram472_right.bind (run row12112Orientation.signs 5 0x81438432813243212130) = box12112_26_gram474_run0 :=
  box12112_26_gram474_run0_eq

def box12112_26_gram474 : Tree 12 := .close 5 0x81438432813243212130
private theorem box12112_26_gram474_checked : box12112_26_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram472_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram474_run (by decide +kernel)

def box12112_26_gram472 : Tree 12 := .split 2 0x42989283 2 3 (43561436595945) box12112_26_gram473 box12112_26_gram474
private theorem box12112_26_gram472_checked : box12112_26_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram471_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram472_run box12112_26_gram472_left_eq box12112_26_gram472_right_eq box12112_26_gram473_checked box12112_26_gram474_checked

private def box12112_26_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram471_right.bind (run row12112Orientation.signs 8 0x84318421432121304298328686328132))).map Grid.toRows)
private def box12112_26_gram475_run0 : Option (Grid 12) := box12112_26_gram475_run0Rows.map Grid.ofRows
private theorem box12112_26_gram475_run0_eq : (box12112_26_gram471_right.bind (run row12112Orientation.signs 8 0x84318421432121304298328686328132)) = box12112_26_gram475_run0 := by decide +kernel

private theorem box12112_26_gram475_run : box12112_26_gram471_right.bind (run row12112Orientation.signs 8 0x84318421432121304298328686328132) = box12112_26_gram475_run0 :=
  box12112_26_gram475_run0_eq

def box12112_26_gram475 : Tree 12 := .close 8 0x84318421432121304298328686328132
private theorem box12112_26_gram475_checked : box12112_26_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram471_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram475_run (by decide +kernel)

def box12112_26_gram471 : Tree 12 := .split 1 0x9362 2 8 (-50318914074801) box12112_26_gram472 box12112_26_gram475
private theorem box12112_26_gram471_checked : box12112_26_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram470_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram471_run box12112_26_gram471_left_eq box12112_26_gram471_right_eq box12112_26_gram472_checked box12112_26_gram475_checked

private def box12112_26_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram470_right.bind (run row12112Orientation.signs 14 0x81434382813284318421432121304298928632868163863261326130))).map Grid.toRows)
private def box12112_26_gram476_run0 : Option (Grid 12) := box12112_26_gram476_run0Rows.map Grid.ofRows
private theorem box12112_26_gram476_run0_eq : (box12112_26_gram470_right.bind (run row12112Orientation.signs 14 0x81434382813284318421432121304298928632868163863261326130)) = box12112_26_gram476_run0 := by decide +kernel

private theorem box12112_26_gram476_run : box12112_26_gram470_right.bind (run row12112Orientation.signs 14 0x81434382813284318421432121304298928632868163863261326130) = box12112_26_gram476_run0 :=
  box12112_26_gram476_run0_eq

def box12112_26_gram476 : Tree 12 := .close 14 0x81434382813284318421432121304298928632868163863261326130
private theorem box12112_26_gram476_checked : box12112_26_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram470_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram476_run (by decide +kernel)

def box12112_26_gram470 : Tree 12 := .split 8 0x92839362928686326082865265322130 3 6 (-50643487233730) box12112_26_gram471 box12112_26_gram476
private theorem box12112_26_gram470_checked : box12112_26_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram469_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram470_run box12112_26_gram470_left_eq box12112_26_gram470_right_eq box12112_26_gram471_checked box12112_26_gram476_checked

private def box12112_26_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram469_right.bind (run row12112Orientation.signs 9 0x204142314031428543818421421081322130))).map Grid.toRows)
private def box12112_26_gram477_run0 : Option (Grid 12) := box12112_26_gram477_run0Rows.map Grid.ofRows
private theorem box12112_26_gram477_run0_eq : (box12112_26_gram469_right.bind (run row12112Orientation.signs 9 0x204142314031428543818421421081322130)) = box12112_26_gram477_run0 := by decide +kernel

private theorem box12112_26_gram477_run : box12112_26_gram469_right.bind (run row12112Orientation.signs 9 0x204142314031428543818421421081322130) = box12112_26_gram477_run0 :=
  box12112_26_gram477_run0_eq

def box12112_26_gram477 : Tree 12 := .close 9 0x204142314031428543818421421081322130
private theorem box12112_26_gram477_checked : box12112_26_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram469_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram477_run (by decide +kernel)

def box12112_26_gram469 : Tree 12 := .split 1 0x4285 2 3 (59440581089563) box12112_26_gram470 box12112_26_gram477
theorem box12112_26_gram469_checked : box12112_26_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram383_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram469_run box12112_26_gram469_left_eq box12112_26_gram469_right_eq box12112_26_gram470_checked box12112_26_gram477_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
