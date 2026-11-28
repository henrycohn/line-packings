module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box08.Bounds

/-! # Gram checks for row 29424 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram0_left.bind (run row29424Orientation.signs 5 0x60316174764060828720))).map Grid.toRows)
private def box29424_8_gram1_run0 : Option (Grid 12) := box29424_8_gram1_run0Rows.map Grid.ofRows
private theorem box29424_8_gram1_run0_eq : (box29424_8_gram0_left.bind (run row29424Orientation.signs 5 0x60316174764060828720)) = box29424_8_gram1_run0 := by decide +kernel

private theorem box29424_8_gram1_run : box29424_8_gram0_left.bind (run row29424Orientation.signs 5 0x60316174764060828720) = box29424_8_gram1_run0 :=
  box29424_8_gram1_run0_eq

private def box29424_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram1_run0 0 0 2 4 (-102340453267250) false).map Grid.toRows)
private def box29424_8_gram1_left : Option (Grid 12) := box29424_8_gram1_leftRows.map Grid.ofRows
private theorem box29424_8_gram1_left_eq : splitChild? row29424Orientation.signs box29424_8_gram1_run0 0 0 2 4 (-102340453267250) false = box29424_8_gram1_left := by decide +kernel

private def box29424_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram1_run0 0 0 2 4 (-102340453267250) true).map Grid.toRows)
private def box29424_8_gram1_right : Option (Grid 12) := box29424_8_gram1_rightRows.map Grid.ofRows
private theorem box29424_8_gram1_right_eq : splitChild? row29424Orientation.signs box29424_8_gram1_run0 0 0 2 4 (-102340453267250) true = box29424_8_gram1_right := by decide +kernel

private def box29424_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram1_left.bind (run row29424Orientation.signs 7 0x8740813084728764847283408420))).map Grid.toRows)
private def box29424_8_gram2_run0 : Option (Grid 12) := box29424_8_gram2_run0Rows.map Grid.ofRows
private theorem box29424_8_gram2_run0_eq : (box29424_8_gram1_left.bind (run row29424Orientation.signs 7 0x8740813084728764847283408420)) = box29424_8_gram2_run0 := by decide +kernel

private theorem box29424_8_gram2_run : box29424_8_gram1_left.bind (run row29424Orientation.signs 7 0x8740813084728764847283408420) = box29424_8_gram2_run0 :=
  box29424_8_gram2_run0_eq

private def box29424_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram2_run0 0 0 2 4 (-138139875990185) false).map Grid.toRows)
private def box29424_8_gram2_left : Option (Grid 12) := box29424_8_gram2_leftRows.map Grid.ofRows
private theorem box29424_8_gram2_left_eq : splitChild? row29424Orientation.signs box29424_8_gram2_run0 0 0 2 4 (-138139875990185) false = box29424_8_gram2_left := by decide +kernel

private def box29424_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram2_run0 0 0 2 4 (-138139875990185) true).map Grid.toRows)
private def box29424_8_gram2_right : Option (Grid 12) := box29424_8_gram2_rightRows.map Grid.ofRows
private theorem box29424_8_gram2_right_eq : splitChild? row29424Orientation.signs box29424_8_gram2_run0 0 0 2 4 (-138139875990185) true = box29424_8_gram2_right := by decide +kernel

private def box29424_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram2_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_8_gram3_run0 : Option (Grid 12) := box29424_8_gram3_run0Rows.map Grid.ofRows
private theorem box29424_8_gram3_run0_eq : (box29424_8_gram2_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_8_gram3_run0 := by decide +kernel

private theorem box29424_8_gram3_run : box29424_8_gram2_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_8_gram3_run0 :=
  box29424_8_gram3_run0_eq

def box29424_8_gram3 : Tree 12 := .close 1 0x4120
private theorem box29424_8_gram3_checked : box29424_8_gram3.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box29424_8_gram3_run (by decide +kernel)

private def box29424_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram2_right.bind (run row29424Orientation.signs 32 0xa0517140a187a186a68487648672816270625061a4707140a08760846174a682768270828621814071408764a0827082867280427640a28760848672847287427642))).map Grid.toRows)
private def box29424_8_gram4_run0 : Option (Grid 12) := box29424_8_gram4_run0Rows.map Grid.ofRows
private theorem box29424_8_gram4_run0_eq : (box29424_8_gram2_right.bind (run row29424Orientation.signs 32 0xa0517140a187a186a68487648672816270625061a4707140a08760846174a682768270828621814071408764a0827082867280427640a28760848672847287427642)) = box29424_8_gram4_run0 := by decide +kernel

private def box29424_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram4_run0.bind (run row29424Orientation.signs 1 0xa051))).map Grid.toRows)
private def box29424_8_gram4_run32 : Option (Grid 12) := box29424_8_gram4_run32Rows.map Grid.ofRows
private theorem box29424_8_gram4_run32_eq : (box29424_8_gram4_run0.bind (run row29424Orientation.signs 1 0xa051)) = box29424_8_gram4_run32 := by decide +kernel

private theorem box29424_8_gram4_run : box29424_8_gram2_right.bind (run row29424Orientation.signs 33 0xa0517140a187a186a68487648672816270625061a4707140a08760846174a682768270828621814071408764a0827082867280427640a28760848672847287427642) = box29424_8_gram4_run32 :=
  run_from_eq row29424Orientation.signs 32 1 0xa0517140a187a186a68487648672816270625061a4707140a08760846174a682768270828621814071408764a0827082867280427640a28760848672847287427642 box29424_8_gram4_run0_eq (box29424_8_gram4_run32_eq)

private def box29424_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram4_run32 0 0 0 8 (102381157740637) false).map Grid.toRows)
private def box29424_8_gram4_left : Option (Grid 12) := box29424_8_gram4_leftRows.map Grid.ofRows
private theorem box29424_8_gram4_left_eq : splitChild? row29424Orientation.signs box29424_8_gram4_run32 0 0 0 8 (102381157740637) false = box29424_8_gram4_left := by decide +kernel

private def box29424_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram4_run32 0 0 0 8 (102381157740637) true).map Grid.toRows)
private def box29424_8_gram4_right : Option (Grid 12) := box29424_8_gram4_rightRows.map Grid.ofRows
private theorem box29424_8_gram4_right_eq : splitChild? row29424Orientation.signs box29424_8_gram4_run32 0 0 0 8 (102381157740637) true = box29424_8_gram4_right := by decide +kernel

private def box29424_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram4_left.bind (run row29424Orientation.signs 11 0x87647682867284727642862142808470874081408420))).map Grid.toRows)
private def box29424_8_gram5_run0 : Option (Grid 12) := box29424_8_gram5_run0Rows.map Grid.ofRows
private theorem box29424_8_gram5_run0_eq : (box29424_8_gram4_left.bind (run row29424Orientation.signs 11 0x87647682867284727642862142808470874081408420)) = box29424_8_gram5_run0 := by decide +kernel

private theorem box29424_8_gram5_run : box29424_8_gram4_left.bind (run row29424Orientation.signs 11 0x87647682867284727642862142808470874081408420) = box29424_8_gram5_run0 :=
  box29424_8_gram5_run0_eq

def box29424_8_gram5 : Tree 12 := .close 11 0x87647682867284727642862142808470874081408420
private theorem box29424_8_gram5_checked : box29424_8_gram5.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box29424_8_gram5_run (by decide +kernel)

private def box29424_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram4_right.bind (run row29424Orientation.signs 32 0x87a585a45481a4708540754075a854a885a450a4a084a051a47084708540a140541050a4a08470825471a051a47075a885a7a18750a4a0848764768270825471a05175418621a4708470854081407140a18750a48764768270825471a05175418621a470847081407140a187a087876476827082862184708140))).map Grid.toRows)
private def box29424_8_gram6_run0 : Option (Grid 12) := box29424_8_gram6_run0Rows.map Grid.ofRows
private theorem box29424_8_gram6_run0_eq : (box29424_8_gram4_right.bind (run row29424Orientation.signs 32 0x87a585a45481a4708540754075a854a885a450a4a084a051a47084708540a140541050a4a08470825471a051a47075a885a7a18750a4a0848764768270825471a05175418621a4708470854081407140a18750a48764768270825471a05175418621a470847081407140a187a087876476827082862184708140)) = box29424_8_gram6_run0 := by decide +kernel

private def box29424_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram6_run0.bind (run row29424Orientation.signs 29 0x87a585a45481a4708540754075a854a885a450a4a084a051a47084708540a140541050a4a08470825471a051a47075a885a7a18750a4a0848764))).map Grid.toRows)
private def box29424_8_gram6_run32 : Option (Grid 12) := box29424_8_gram6_run32Rows.map Grid.ofRows
private theorem box29424_8_gram6_run32_eq : (box29424_8_gram6_run0.bind (run row29424Orientation.signs 29 0x87a585a45481a4708540754075a854a885a450a4a084a051a47084708540a140541050a4a08470825471a051a47075a885a7a18750a4a0848764)) = box29424_8_gram6_run32 := by decide +kernel

private theorem box29424_8_gram6_run : box29424_8_gram4_right.bind (run row29424Orientation.signs 61 0x87a585a45481a4708540754075a854a885a450a4a084a051a47084708540a140541050a4a08470825471a051a47075a885a7a18750a4a0848764768270825471a05175418621a4708470854081407140a18750a48764768270825471a05175418621a470847081407140a187a087876476827082862184708140) = box29424_8_gram6_run32 :=
  run_from_eq row29424Orientation.signs 32 29 0x87a585a45481a4708540754075a854a885a450a4a084a051a47084708540a140541050a4a08470825471a051a47075a885a7a18750a4a0848764768270825471a05175418621a4708470854081407140a18750a48764768270825471a05175418621a470847081407140a187a087876476827082862184708140 box29424_8_gram6_run0_eq (box29424_8_gram6_run32_eq)

def box29424_8_gram6 : Tree 12 := .close 61 0x87a585a45481a4708540754075a854a885a450a4a084a051a47084708540a140541050a4a08470825471a051a47075a885a7a18750a4a0848764768270825471a05175418621a4708470854081407140a18750a48764768270825471a05175418621a470847081407140a187a087876476827082862184708140
private theorem box29424_8_gram6_checked : box29424_8_gram6.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box29424_8_gram6_run (by decide +kernel)

def box29424_8_gram4 : Tree 12 := .split 33 0xa0517140a187a186a68487648672816270625061a4707140a08760846174a682768270828621814071408764a0827082867280427640a28760848672847287427642 0 8 (102381157740637) box29424_8_gram5 box29424_8_gram6
private theorem box29424_8_gram4_checked : box29424_8_gram4.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box29424_8_gram4_run box29424_8_gram4_left_eq box29424_8_gram4_right_eq box29424_8_gram5_checked box29424_8_gram6_checked

def box29424_8_gram2 : Tree 12 := .split 7 0x8740813084728764847283408420 2 4 (-138139875990185) box29424_8_gram3 box29424_8_gram4
private theorem box29424_8_gram2_checked : box29424_8_gram2.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box29424_8_gram2_run box29424_8_gram2_left_eq box29424_8_gram2_right_eq box29424_8_gram3_checked box29424_8_gram4_checked

private def box29424_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram1_right.bind (run row29424Orientation.signs 7 0x3210806221707140846270627642))).map Grid.toRows)
private def box29424_8_gram7_run0 : Option (Grid 12) := box29424_8_gram7_run0Rows.map Grid.ofRows
private theorem box29424_8_gram7_run0_eq : (box29424_8_gram1_right.bind (run row29424Orientation.signs 7 0x3210806221707140846270627642)) = box29424_8_gram7_run0 := by decide +kernel

private theorem box29424_8_gram7_run : box29424_8_gram1_right.bind (run row29424Orientation.signs 7 0x3210806221707140846270627642) = box29424_8_gram7_run0 :=
  box29424_8_gram7_run0_eq

private def box29424_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram7_run0 0 0 0 8 (81917718716208) false).map Grid.toRows)
private def box29424_8_gram7_left : Option (Grid 12) := box29424_8_gram7_leftRows.map Grid.ofRows
private theorem box29424_8_gram7_left_eq : splitChild? row29424Orientation.signs box29424_8_gram7_run0 0 0 0 8 (81917718716208) false = box29424_8_gram7_left := by decide +kernel

private def box29424_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram7_run0 0 0 0 8 (81917718716208) true).map Grid.toRows)
private def box29424_8_gram7_right : Option (Grid 12) := box29424_8_gram7_rightRows.map Grid.ofRows
private theorem box29424_8_gram7_right_eq : splitChild? row29424Orientation.signs box29424_8_gram7_run0 0 0 0 8 (81917718716208) true = box29424_8_gram7_right := by decide +kernel

private def box29424_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram7_left.bind (run row29424Orientation.signs 10 0x3120324042303210218632808340813084208320))).map Grid.toRows)
private def box29424_8_gram8_run0 : Option (Grid 12) := box29424_8_gram8_run0Rows.map Grid.ofRows
private theorem box29424_8_gram8_run0_eq : (box29424_8_gram7_left.bind (run row29424Orientation.signs 10 0x3120324042303210218632808340813084208320)) = box29424_8_gram8_run0 := by decide +kernel

private theorem box29424_8_gram8_run : box29424_8_gram7_left.bind (run row29424Orientation.signs 10 0x3120324042303210218632808340813084208320) = box29424_8_gram8_run0 :=
  box29424_8_gram8_run0_eq

def box29424_8_gram8 : Tree 12 := .close 10 0x3120324042303210218632808340813084208320
private theorem box29424_8_gram8_checked : box29424_8_gram8.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box29424_8_gram8_run (by decide +kernel)

private def box29424_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram7_right.bind (run row29424Orientation.signs 1 0x8370))).map Grid.toRows)
private def box29424_8_gram9_run0 : Option (Grid 12) := box29424_8_gram9_run0Rows.map Grid.ofRows
private theorem box29424_8_gram9_run0_eq : (box29424_8_gram7_right.bind (run row29424Orientation.signs 1 0x8370)) = box29424_8_gram9_run0 := by decide +kernel

private theorem box29424_8_gram9_run : box29424_8_gram7_right.bind (run row29424Orientation.signs 1 0x8370) = box29424_8_gram9_run0 :=
  box29424_8_gram9_run0_eq

private def box29424_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram9_run0 0 0 2 4 (-62285743832671) false).map Grid.toRows)
private def box29424_8_gram9_left : Option (Grid 12) := box29424_8_gram9_leftRows.map Grid.ofRows
private theorem box29424_8_gram9_left_eq : splitChild? row29424Orientation.signs box29424_8_gram9_run0 0 0 2 4 (-62285743832671) false = box29424_8_gram9_left := by decide +kernel

private def box29424_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram9_run0 0 0 2 4 (-62285743832671) true).map Grid.toRows)
private def box29424_8_gram9_right : Option (Grid 12) := box29424_8_gram9_rightRows.map Grid.ofRows
private theorem box29424_8_gram9_right_eq : splitChild? row29424Orientation.signs box29424_8_gram9_run0 0 0 2 4 (-62285743832671) true = box29424_8_gram9_right := by decide +kernel

private def box29424_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram9_left.bind (run row29424Orientation.signs 8 0x31203240324121402130328083408420))).map Grid.toRows)
private def box29424_8_gram10_run0 : Option (Grid 12) := box29424_8_gram10_run0Rows.map Grid.ofRows
private theorem box29424_8_gram10_run0_eq : (box29424_8_gram9_left.bind (run row29424Orientation.signs 8 0x31203240324121402130328083408420)) = box29424_8_gram10_run0 := by decide +kernel

private theorem box29424_8_gram10_run : box29424_8_gram9_left.bind (run row29424Orientation.signs 8 0x31203240324121402130328083408420) = box29424_8_gram10_run0 :=
  box29424_8_gram10_run0_eq

def box29424_8_gram10 : Tree 12 := .close 8 0x31203240324121402130328083408420
private theorem box29424_8_gram10_checked : box29424_8_gram10.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box29424_8_gram10_run (by decide +kernel)

private def box29424_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram9_right.bind (run row29424Orientation.signs 3 0x432132402140))).map Grid.toRows)
private def box29424_8_gram11_run0 : Option (Grid 12) := box29424_8_gram11_run0Rows.map Grid.ofRows
private theorem box29424_8_gram11_run0_eq : (box29424_8_gram9_right.bind (run row29424Orientation.signs 3 0x432132402140)) = box29424_8_gram11_run0 := by decide +kernel

private theorem box29424_8_gram11_run : box29424_8_gram9_right.bind (run row29424Orientation.signs 3 0x432132402140) = box29424_8_gram11_run0 :=
  box29424_8_gram11_run0_eq

def box29424_8_gram11 : Tree 12 := .close 3 0x432132402140
private theorem box29424_8_gram11_checked : box29424_8_gram11.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box29424_8_gram11_run (by decide +kernel)

def box29424_8_gram9 : Tree 12 := .split 1 0x8370 2 4 (-62285743832671) box29424_8_gram10 box29424_8_gram11
private theorem box29424_8_gram9_checked : box29424_8_gram9.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box29424_8_gram9_run box29424_8_gram9_left_eq box29424_8_gram9_right_eq box29424_8_gram10_checked box29424_8_gram11_checked

def box29424_8_gram7 : Tree 12 := .split 7 0x3210806221707140846270627642 0 8 (81917718716208) box29424_8_gram8 box29424_8_gram9
private theorem box29424_8_gram7_checked : box29424_8_gram7.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box29424_8_gram7_run box29424_8_gram7_left_eq box29424_8_gram7_right_eq box29424_8_gram8_checked box29424_8_gram9_checked

def box29424_8_gram1 : Tree 12 := .split 5 0x60316174764060828720 2 4 (-102340453267250) box29424_8_gram2 box29424_8_gram7
theorem box29424_8_gram1_checked : box29424_8_gram1.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box29424_8_gram1_run box29424_8_gram1_left_eq box29424_8_gram1_right_eq box29424_8_gram2_checked box29424_8_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
