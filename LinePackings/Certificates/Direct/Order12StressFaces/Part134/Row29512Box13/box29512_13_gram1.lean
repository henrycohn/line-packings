module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.Bounds

/-! # Gram checks for row 29512 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_13_gram1_run : box29512_13_gram0_left.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram0_left :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram0_left

private def box29512_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram0_left 0 0 0 8 (120321873988820) false).map Grid.toRows)
private def box29512_13_gram1_left : Option (Grid 12) := box29512_13_gram1_leftRows.map Grid.ofRows
private theorem box29512_13_gram1_left_eq : splitChild? row29512Orientation.signs box29512_13_gram0_left 0 0 0 8 (120321873988820) false = box29512_13_gram1_left := by decide +kernel

private def box29512_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram0_left 0 0 0 8 (120321873988820) true).map Grid.toRows)
private def box29512_13_gram1_right : Option (Grid 12) := box29512_13_gram1_rightRows.map Grid.ofRows
private theorem box29512_13_gram1_right_eq : splitChild? row29512Orientation.signs box29512_13_gram0_left 0 0 0 8 (120321873988820) true = box29512_13_gram1_right := by decide +kernel

private def box29512_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram1_left.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
private def box29512_13_gram2_run0 : Option (Grid 12) := box29512_13_gram2_run0Rows.map Grid.ofRows
private theorem box29512_13_gram2_run0_eq : (box29512_13_gram1_left.bind (run row29512Orientation.signs 1 0x8340)) = box29512_13_gram2_run0 := by decide +kernel

private theorem box29512_13_gram2_run : box29512_13_gram1_left.bind (run row29512Orientation.signs 1 0x8340) = box29512_13_gram2_run0 :=
  box29512_13_gram2_run0_eq

private def box29512_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram2_run0 0 0 4 8 (-163640562402262) false).map Grid.toRows)
private def box29512_13_gram2_left : Option (Grid 12) := box29512_13_gram2_leftRows.map Grid.ofRows
private theorem box29512_13_gram2_left_eq : splitChild? row29512Orientation.signs box29512_13_gram2_run0 0 0 4 8 (-163640562402262) false = box29512_13_gram2_left := by decide +kernel

private def box29512_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram2_run0 0 0 4 8 (-163640562402262) true).map Grid.toRows)
private def box29512_13_gram2_right : Option (Grid 12) := box29512_13_gram2_rightRows.map Grid.ofRows
private theorem box29512_13_gram2_right_eq : splitChild? row29512Orientation.signs box29512_13_gram2_run0 0 0 4 8 (-163640562402262) true = box29512_13_gram2_right := by decide +kernel

private def box29512_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram2_left.bind (run row29512Orientation.signs 9 0x83a0a3808340a098a9849084948380438340))).map Grid.toRows)
private def box29512_13_gram3_run0 : Option (Grid 12) := box29512_13_gram3_run0Rows.map Grid.ofRows
private theorem box29512_13_gram3_run0_eq : (box29512_13_gram2_left.bind (run row29512Orientation.signs 9 0x83a0a3808340a098a9849084948380438340)) = box29512_13_gram3_run0 := by decide +kernel

private theorem box29512_13_gram3_run : box29512_13_gram2_left.bind (run row29512Orientation.signs 9 0x83a0a3808340a098a9849084948380438340) = box29512_13_gram3_run0 :=
  box29512_13_gram3_run0_eq

def box29512_13_gram3 : Tree 12 := .close 9 0x83a0a3808340a098a9849084948380438340
private theorem box29512_13_gram3_checked : box29512_13_gram3.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram3_run (by decide +kernel)

private def box29512_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram2_right.bind (run row29512Orientation.signs 1 0x81a4))).map Grid.toRows)
private def box29512_13_gram4_run0 : Option (Grid 12) := box29512_13_gram4_run0Rows.map Grid.ofRows
private theorem box29512_13_gram4_run0_eq : (box29512_13_gram2_right.bind (run row29512Orientation.signs 1 0x81a4)) = box29512_13_gram4_run0 := by decide +kernel

private theorem box29512_13_gram4_run : box29512_13_gram2_right.bind (run row29512Orientation.signs 1 0x81a4) = box29512_13_gram4_run0 :=
  box29512_13_gram4_run0_eq

private def box29512_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram4_run0 0 0 0 8 (76002818065444) false).map Grid.toRows)
private def box29512_13_gram4_left : Option (Grid 12) := box29512_13_gram4_leftRows.map Grid.ofRows
private theorem box29512_13_gram4_left_eq : splitChild? row29512Orientation.signs box29512_13_gram4_run0 0 0 0 8 (76002818065444) false = box29512_13_gram4_left := by decide +kernel

private def box29512_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram4_run0 0 0 0 8 (76002818065444) true).map Grid.toRows)
private def box29512_13_gram4_right : Option (Grid 12) := box29512_13_gram4_rightRows.map Grid.ofRows
private theorem box29512_13_gram4_right_eq : splitChild? row29512Orientation.signs box29512_13_gram4_run0 0 0 0 8 (76002818065444) true = box29512_13_gram4_right := by decide +kernel

private def box29512_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram4_left.bind (run row29512Orientation.signs 3 0x847087408720))).map Grid.toRows)
private def box29512_13_gram5_run0 : Option (Grid 12) := box29512_13_gram5_run0Rows.map Grid.ofRows
private theorem box29512_13_gram5_run0_eq : (box29512_13_gram4_left.bind (run row29512Orientation.signs 3 0x847087408720)) = box29512_13_gram5_run0 := by decide +kernel

private theorem box29512_13_gram5_run : box29512_13_gram4_left.bind (run row29512Orientation.signs 3 0x847087408720) = box29512_13_gram5_run0 :=
  box29512_13_gram5_run0_eq

def box29512_13_gram5 : Tree 12 := .close 3 0x847087408720
private theorem box29512_13_gram5_checked : box29512_13_gram5.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram5_run (by decide +kernel)

private def box29512_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram4_right.bind (run row29512Orientation.signs 6 0xa098a7848791814081308720))).map Grid.toRows)
private def box29512_13_gram6_run0 : Option (Grid 12) := box29512_13_gram6_run0Rows.map Grid.ofRows
private theorem box29512_13_gram6_run0_eq : (box29512_13_gram4_right.bind (run row29512Orientation.signs 6 0xa098a7848791814081308720)) = box29512_13_gram6_run0 := by decide +kernel

private theorem box29512_13_gram6_run : box29512_13_gram4_right.bind (run row29512Orientation.signs 6 0xa098a7848791814081308720) = box29512_13_gram6_run0 :=
  box29512_13_gram6_run0_eq

private def box29512_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram6_run0 0 0 4 8 (-140980850685607) false).map Grid.toRows)
private def box29512_13_gram6_left : Option (Grid 12) := box29512_13_gram6_leftRows.map Grid.ofRows
private theorem box29512_13_gram6_left_eq : splitChild? row29512Orientation.signs box29512_13_gram6_run0 0 0 4 8 (-140980850685607) false = box29512_13_gram6_left := by decide +kernel

private def box29512_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram6_run0 0 0 4 8 (-140980850685607) true).map Grid.toRows)
private def box29512_13_gram6_right : Option (Grid 12) := box29512_13_gram6_rightRows.map Grid.ofRows
private theorem box29512_13_gram6_right_eq : splitChild? row29512Orientation.signs box29512_13_gram6_run0 0 0 4 8 (-140980850685607) true = box29512_13_gram6_right := by decide +kernel

private def box29512_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram6_left.bind (run row29512Orientation.signs 3 0xa874a7808740))).map Grid.toRows)
private def box29512_13_gram7_run0 : Option (Grid 12) := box29512_13_gram7_run0Rows.map Grid.ofRows
private theorem box29512_13_gram7_run0_eq : (box29512_13_gram6_left.bind (run row29512Orientation.signs 3 0xa874a7808740)) = box29512_13_gram7_run0 := by decide +kernel

private theorem box29512_13_gram7_run : box29512_13_gram6_left.bind (run row29512Orientation.signs 3 0xa874a7808740) = box29512_13_gram7_run0 :=
  box29512_13_gram7_run0_eq

def box29512_13_gram7 : Tree 12 := .close 3 0xa874a7808740
private theorem box29512_13_gram7_checked : box29512_13_gram7.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram7_run (by decide +kernel)

private def box29512_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram6_right.bind (run row29512Orientation.signs 3 0xa874a7808740))).map Grid.toRows)
private def box29512_13_gram8_run0 : Option (Grid 12) := box29512_13_gram8_run0Rows.map Grid.ofRows
private theorem box29512_13_gram8_run0_eq : (box29512_13_gram6_right.bind (run row29512Orientation.signs 3 0xa874a7808740)) = box29512_13_gram8_run0 := by decide +kernel

private theorem box29512_13_gram8_run : box29512_13_gram6_right.bind (run row29512Orientation.signs 3 0xa874a7808740) = box29512_13_gram8_run0 :=
  box29512_13_gram8_run0_eq

def box29512_13_gram8 : Tree 12 := .close 3 0xa874a7808740
private theorem box29512_13_gram8_checked : box29512_13_gram8.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram8_run (by decide +kernel)

def box29512_13_gram6 : Tree 12 := .split 6 0xa098a7848791814081308720 4 8 (-140980850685607) box29512_13_gram7 box29512_13_gram8
private theorem box29512_13_gram6_checked : box29512_13_gram6.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram6_run box29512_13_gram6_left_eq box29512_13_gram6_right_eq box29512_13_gram7_checked box29512_13_gram8_checked

def box29512_13_gram4 : Tree 12 := .split 1 0x81a4 0 8 (76002818065444) box29512_13_gram5 box29512_13_gram6
private theorem box29512_13_gram4_checked : box29512_13_gram4.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram4_run box29512_13_gram4_left_eq box29512_13_gram4_right_eq box29512_13_gram5_checked box29512_13_gram6_checked

def box29512_13_gram2 : Tree 12 := .split 1 0x8340 4 8 (-163640562402262) box29512_13_gram3 box29512_13_gram4
private theorem box29512_13_gram2_checked : box29512_13_gram2.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram2_run box29512_13_gram2_left_eq box29512_13_gram2_right_eq box29512_13_gram3_checked box29512_13_gram4_checked

private theorem box29512_13_gram9_run : box29512_13_gram1_right.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram1_right :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram1_right

private def box29512_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram1_right 0 0 4 8 (-163640562402262) false).map Grid.toRows)
private def box29512_13_gram9_left : Option (Grid 12) := box29512_13_gram9_leftRows.map Grid.ofRows
private theorem box29512_13_gram9_left_eq : splitChild? row29512Orientation.signs box29512_13_gram1_right 0 0 4 8 (-163640562402262) false = box29512_13_gram9_left := by decide +kernel

private def box29512_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram1_right 0 0 4 8 (-163640562402262) true).map Grid.toRows)
private def box29512_13_gram9_right : Option (Grid 12) := box29512_13_gram9_rightRows.map Grid.ofRows
private theorem box29512_13_gram9_right_eq : splitChild? row29512Orientation.signs box29512_13_gram1_right 0 0 4 8 (-163640562402262) true = box29512_13_gram9_right := by decide +kernel

private def box29512_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram9_left.bind (run row29512Orientation.signs 32 0x80626091967186719761876181306187618587a487947694819471946194809485a3647296818490429092809740943092309130813076b86498819480949084837494838340))).map Grid.toRows)
private def box29512_13_gram10_run0 : Option (Grid 12) := box29512_13_gram10_run0Rows.map Grid.ofRows
private theorem box29512_13_gram10_run0_eq : (box29512_13_gram9_left.bind (run row29512Orientation.signs 32 0x80626091967186719761876181306187618587a487947694819471946194809485a3647296818490429092809740943092309130813076b86498819480949084837494838340)) = box29512_13_gram10_run0 := by decide +kernel

private def box29512_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram10_run0.bind (run row29512Orientation.signs 3 0x806260919671))).map Grid.toRows)
private def box29512_13_gram10_run32 : Option (Grid 12) := box29512_13_gram10_run32Rows.map Grid.ofRows
private theorem box29512_13_gram10_run32_eq : (box29512_13_gram10_run0.bind (run row29512Orientation.signs 3 0x806260919671)) = box29512_13_gram10_run32 := by decide +kernel

private theorem box29512_13_gram10_run : box29512_13_gram9_left.bind (run row29512Orientation.signs 35 0x80626091967186719761876181306187618587a487947694819471946194809485a3647296818490429092809740943092309130813076b86498819480949084837494838340) = box29512_13_gram10_run32 :=
  run_from_eq row29512Orientation.signs 32 3 0x80626091967186719761876181306187618587a487947694819471946194809485a3647296818490429092809740943092309130813076b86498819480949084837494838340 box29512_13_gram10_run0_eq (box29512_13_gram10_run32_eq)

def box29512_13_gram10 : Tree 12 := .close 35 0x80626091967186719761876181306187618587a487947694819471946194809485a3647296818490429092809740943092309130813076b86498819480949084837494838340
private theorem box29512_13_gram10_checked : box29512_13_gram10.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram10_run (by decide +kernel)

private theorem box29512_13_gram11_run : box29512_13_gram9_right.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram9_right :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram9_right

private def box29512_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram9_right 0 0 0 8 (164640929912196) false).map Grid.toRows)
private def box29512_13_gram11_left : Option (Grid 12) := box29512_13_gram11_leftRows.map Grid.ofRows
private theorem box29512_13_gram11_left_eq : splitChild? row29512Orientation.signs box29512_13_gram9_right 0 0 0 8 (164640929912196) false = box29512_13_gram11_left := by decide +kernel

private def box29512_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram9_right 0 0 0 8 (164640929912196) true).map Grid.toRows)
private def box29512_13_gram11_right : Option (Grid 12) := box29512_13_gram11_rightRows.map Grid.ofRows
private theorem box29512_13_gram11_right_eq : splitChild? row29512Orientation.signs box29512_13_gram9_right 0 0 0 8 (164640929912196) true = box29512_13_gram11_right := by decide +kernel

private def box29512_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram11_left.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
private def box29512_13_gram12_run0 : Option (Grid 12) := box29512_13_gram12_run0Rows.map Grid.ofRows
private theorem box29512_13_gram12_run0_eq : (box29512_13_gram11_left.bind (run row29512Orientation.signs 1 0x8340)) = box29512_13_gram12_run0 := by decide +kernel

private theorem box29512_13_gram12_run : box29512_13_gram11_left.bind (run row29512Orientation.signs 1 0x8340) = box29512_13_gram12_run0 :=
  box29512_13_gram12_run0_eq

private def box29512_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram12_run0 0 0 4 8 (-140980850685607) false).map Grid.toRows)
private def box29512_13_gram12_left : Option (Grid 12) := box29512_13_gram12_leftRows.map Grid.ofRows
private theorem box29512_13_gram12_left_eq : splitChild? row29512Orientation.signs box29512_13_gram12_run0 0 0 4 8 (-140980850685607) false = box29512_13_gram12_left := by decide +kernel

private def box29512_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram12_run0 0 0 4 8 (-140980850685607) true).map Grid.toRows)
private def box29512_13_gram12_right : Option (Grid 12) := box29512_13_gram12_rightRows.map Grid.ofRows
private theorem box29512_13_gram12_right_eq : splitChild? row29512Orientation.signs box29512_13_gram12_run0 0 0 4 8 (-140980850685607) true = box29512_13_gram12_right := by decide +kernel

private def box29512_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram12_left.bind (run row29512Orientation.signs 9 0x81a4a174a283213087a4a784a28432808340))).map Grid.toRows)
private def box29512_13_gram13_run0 : Option (Grid 12) := box29512_13_gram13_run0Rows.map Grid.ofRows
private theorem box29512_13_gram13_run0_eq : (box29512_13_gram12_left.bind (run row29512Orientation.signs 9 0x81a4a174a283213087a4a784a28432808340)) = box29512_13_gram13_run0 := by decide +kernel

private theorem box29512_13_gram13_run : box29512_13_gram12_left.bind (run row29512Orientation.signs 9 0x81a4a174a283213087a4a784a28432808340) = box29512_13_gram13_run0 :=
  box29512_13_gram13_run0_eq

private def box29512_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram13_run0 0 0 0 8 (142481401950508) false).map Grid.toRows)
private def box29512_13_gram13_left : Option (Grid 12) := box29512_13_gram13_leftRows.map Grid.ofRows
private theorem box29512_13_gram13_left_eq : splitChild? row29512Orientation.signs box29512_13_gram13_run0 0 0 0 8 (142481401950508) false = box29512_13_gram13_left := by decide +kernel

private def box29512_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram13_run0 0 0 0 8 (142481401950508) true).map Grid.toRows)
private def box29512_13_gram13_right : Option (Grid 12) := box29512_13_gram13_rightRows.map Grid.ofRows
private theorem box29512_13_gram13_right_eq : splitChild? row29512Orientation.signs box29512_13_gram13_run0 0 0 0 8 (142481401950508) true = box29512_13_gram13_right := by decide +kernel

private def box29512_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram13_left.bind (run row29512Orientation.signs 15 0x3081834184a08310a08781a4a784a184a082a13232808740834081408130))).map Grid.toRows)
private def box29512_13_gram14_run0 : Option (Grid 12) := box29512_13_gram14_run0Rows.map Grid.ofRows
private theorem box29512_13_gram14_run0_eq : (box29512_13_gram13_left.bind (run row29512Orientation.signs 15 0x3081834184a08310a08781a4a784a184a082a13232808740834081408130)) = box29512_13_gram14_run0 := by decide +kernel

private theorem box29512_13_gram14_run : box29512_13_gram13_left.bind (run row29512Orientation.signs 15 0x3081834184a08310a08781a4a784a184a082a13232808740834081408130) = box29512_13_gram14_run0 :=
  box29512_13_gram14_run0_eq

def box29512_13_gram14 : Tree 12 := .close 15 0x3081834184a08310a08781a4a784a184a082a13232808740834081408130
private theorem box29512_13_gram14_checked : box29512_13_gram14.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram14_run (by decide +kernel)

private def box29512_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram13_right.bind (run row29512Orientation.signs 32 0x817661a5a165a6726172768186712170a7408740714087a4a28370828761a7407140213061a57082a6727681876132a061a5a685a283a672768132a0a740a340a1406185a084a04161a581a4a184a132879185a3a28385323280834081408130))).map Grid.toRows)
private def box29512_13_gram15_run0 : Option (Grid 12) := box29512_13_gram15_run0Rows.map Grid.ofRows
private theorem box29512_13_gram15_run0_eq : (box29512_13_gram13_right.bind (run row29512Orientation.signs 32 0x817661a5a165a6726172768186712170a7408740714087a4a28370828761a7407140213061a57082a6727681876132a061a5a685a283a672768132a0a740a340a1406185a084a04161a581a4a184a132879185a3a28385323280834081408130)) = box29512_13_gram15_run0 := by decide +kernel

private def box29512_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram15_run0.bind (run row29512Orientation.signs 16 0x817661a5a165a6726172768186712170a7408740714087a4a28370828761a740))).map Grid.toRows)
private def box29512_13_gram15_run32 : Option (Grid 12) := box29512_13_gram15_run32Rows.map Grid.ofRows
private theorem box29512_13_gram15_run32_eq : (box29512_13_gram15_run0.bind (run row29512Orientation.signs 16 0x817661a5a165a6726172768186712170a7408740714087a4a28370828761a740)) = box29512_13_gram15_run32 := by decide +kernel

private theorem box29512_13_gram15_run : box29512_13_gram13_right.bind (run row29512Orientation.signs 48 0x817661a5a165a6726172768186712170a7408740714087a4a28370828761a7407140213061a57082a6727681876132a061a5a685a283a672768132a0a740a340a1406185a084a04161a581a4a184a132879185a3a28385323280834081408130) = box29512_13_gram15_run32 :=
  run_from_eq row29512Orientation.signs 32 16 0x817661a5a165a6726172768186712170a7408740714087a4a28370828761a7407140213061a57082a6727681876132a061a5a685a283a672768132a0a740a340a1406185a084a04161a581a4a184a132879185a3a28385323280834081408130 box29512_13_gram15_run0_eq (box29512_13_gram15_run32_eq)

def box29512_13_gram15 : Tree 12 := .close 48 0x817661a5a165a6726172768186712170a7408740714087a4a28370828761a7407140213061a57082a6727681876132a061a5a685a283a672768132a0a740a340a1406185a084a04161a581a4a184a132879185a3a28385323280834081408130
private theorem box29512_13_gram15_checked : box29512_13_gram15.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram15_run (by decide +kernel)

def box29512_13_gram13 : Tree 12 := .split 9 0x81a4a174a283213087a4a784a28432808340 0 8 (142481401950508) box29512_13_gram14 box29512_13_gram15
private theorem box29512_13_gram13_checked : box29512_13_gram13.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram13_run box29512_13_gram13_left_eq box29512_13_gram13_right_eq box29512_13_gram14_checked box29512_13_gram15_checked

private def box29512_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram12_right.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_13_gram16_run0 : Option (Grid 12) := box29512_13_gram16_run0Rows.map Grid.ofRows
private theorem box29512_13_gram16_run0_eq : (box29512_13_gram12_right.bind (run row29512Orientation.signs 1 0xa284)) = box29512_13_gram16_run0 := by decide +kernel

private theorem box29512_13_gram16_run : box29512_13_gram12_right.bind (run row29512Orientation.signs 1 0xa284) = box29512_13_gram16_run0 :=
  box29512_13_gram16_run0_eq

private def box29512_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram16_run0 0 0 0 8 (142481401950508) false).map Grid.toRows)
private def box29512_13_gram16_left : Option (Grid 12) := box29512_13_gram16_leftRows.map Grid.ofRows
private theorem box29512_13_gram16_left_eq : splitChild? row29512Orientation.signs box29512_13_gram16_run0 0 0 0 8 (142481401950508) false = box29512_13_gram16_left := by decide +kernel

private def box29512_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram16_run0 0 0 0 8 (142481401950508) true).map Grid.toRows)
private def box29512_13_gram16_right : Option (Grid 12) := box29512_13_gram16_rightRows.map Grid.ofRows
private theorem box29512_13_gram16_right_eq : splitChild? row29512Orientation.signs box29512_13_gram16_run0 0 0 0 8 (142481401950508) true = box29512_13_gram16_right := by decide +kernel

private def box29512_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram16_left.bind (run row29512Orientation.signs 6 0x80a4a084a082a28332808340))).map Grid.toRows)
private def box29512_13_gram17_run0 : Option (Grid 12) := box29512_13_gram17_run0Rows.map Grid.ofRows
private theorem box29512_13_gram17_run0_eq : (box29512_13_gram16_left.bind (run row29512Orientation.signs 6 0x80a4a084a082a28332808340)) = box29512_13_gram17_run0 := by decide +kernel

private theorem box29512_13_gram17_run : box29512_13_gram16_left.bind (run row29512Orientation.signs 6 0x80a4a084a082a28332808340) = box29512_13_gram17_run0 :=
  box29512_13_gram17_run0_eq

def box29512_13_gram17 : Tree 12 := .close 6 0x80a4a084a082a28332808340
private theorem box29512_13_gram17_checked : box29512_13_gram17.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram17_run (by decide +kernel)

private def box29512_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram16_right.bind (run row29512Orientation.signs 5 0x2130a283328083408130))).map Grid.toRows)
private def box29512_13_gram18_run0 : Option (Grid 12) := box29512_13_gram18_run0Rows.map Grid.ofRows
private theorem box29512_13_gram18_run0_eq : (box29512_13_gram16_right.bind (run row29512Orientation.signs 5 0x2130a283328083408130)) = box29512_13_gram18_run0 := by decide +kernel

private theorem box29512_13_gram18_run : box29512_13_gram16_right.bind (run row29512Orientation.signs 5 0x2130a283328083408130) = box29512_13_gram18_run0 :=
  box29512_13_gram18_run0_eq

private def box29512_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram18_run0 0 0 4 8 (-129650994827279) false).map Grid.toRows)
private def box29512_13_gram18_left : Option (Grid 12) := box29512_13_gram18_leftRows.map Grid.ofRows
private theorem box29512_13_gram18_left_eq : splitChild? row29512Orientation.signs box29512_13_gram18_run0 0 0 4 8 (-129650994827279) false = box29512_13_gram18_left := by decide +kernel

private def box29512_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram18_run0 0 0 4 8 (-129650994827279) true).map Grid.toRows)
private def box29512_13_gram18_right : Option (Grid 12) := box29512_13_gram18_rightRows.map Grid.ofRows
private theorem box29512_13_gram18_right_eq : splitChild? row29512Orientation.signs box29512_13_gram18_run0 0 0 4 8 (-129650994827279) true = box29512_13_gram18_right := by decide +kernel

private def box29512_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram18_left.bind (run row29512Orientation.signs 29 0xa1656184a672647264814280a740a14081406187618580a4a08485a3a28364727681a341a04161a5a685a1848532a13242803280874083408140))).map Grid.toRows)
private def box29512_13_gram19_run0 : Option (Grid 12) := box29512_13_gram19_run0Rows.map Grid.ofRows
private theorem box29512_13_gram19_run0_eq : (box29512_13_gram18_left.bind (run row29512Orientation.signs 29 0xa1656184a672647264814280a740a14081406187618580a4a08485a3a28364727681a341a04161a5a685a1848532a13242803280874083408140)) = box29512_13_gram19_run0 := by decide +kernel

private theorem box29512_13_gram19_run : box29512_13_gram18_left.bind (run row29512Orientation.signs 29 0xa1656184a672647264814280a740a14081406187618580a4a08485a3a28364727681a341a04161a5a685a1848532a13242803280874083408140) = box29512_13_gram19_run0 :=
  box29512_13_gram19_run0_eq

def box29512_13_gram19 : Tree 12 := .close 29 0xa1656184a672647264814280a740a14081406187618580a4a08485a3a28364727681a341a04161a5a685a1848532a13242803280874083408140
private theorem box29512_13_gram19_checked : box29512_13_gram19.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram19_run (by decide +kernel)

private def box29512_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram18_right.bind (run row29512Orientation.signs 21 0xa1656184a6726481a2836472768142803280a7408740a340834061a580a4a084a041a685a184a1328140))).map Grid.toRows)
private def box29512_13_gram20_run0 : Option (Grid 12) := box29512_13_gram20_run0Rows.map Grid.ofRows
private theorem box29512_13_gram20_run0_eq : (box29512_13_gram18_right.bind (run row29512Orientation.signs 21 0xa1656184a6726481a2836472768142803280a7408740a340834061a580a4a084a041a685a184a1328140)) = box29512_13_gram20_run0 := by decide +kernel

private theorem box29512_13_gram20_run : box29512_13_gram18_right.bind (run row29512Orientation.signs 21 0xa1656184a6726481a2836472768142803280a7408740a340834061a580a4a084a041a685a184a1328140) = box29512_13_gram20_run0 :=
  box29512_13_gram20_run0_eq

def box29512_13_gram20 : Tree 12 := .close 21 0xa1656184a6726481a2836472768142803280a7408740a340834061a580a4a084a041a685a184a1328140
private theorem box29512_13_gram20_checked : box29512_13_gram20.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram20_run (by decide +kernel)

def box29512_13_gram18 : Tree 12 := .split 5 0x2130a283328083408130 4 8 (-129650994827279) box29512_13_gram19 box29512_13_gram20
private theorem box29512_13_gram18_checked : box29512_13_gram18.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram18_run box29512_13_gram18_left_eq box29512_13_gram18_right_eq box29512_13_gram19_checked box29512_13_gram20_checked

def box29512_13_gram16 : Tree 12 := .split 1 0xa284 0 8 (142481401950508) box29512_13_gram17 box29512_13_gram18
private theorem box29512_13_gram16_checked : box29512_13_gram16.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram16_run box29512_13_gram16_left_eq box29512_13_gram16_right_eq box29512_13_gram17_checked box29512_13_gram18_checked

def box29512_13_gram12 : Tree 12 := .split 1 0x8340 4 8 (-140980850685607) box29512_13_gram13 box29512_13_gram16
private theorem box29512_13_gram12_checked : box29512_13_gram12.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram12_run box29512_13_gram12_left_eq box29512_13_gram12_right_eq box29512_13_gram13_checked box29512_13_gram16_checked

private theorem box29512_13_gram21_run : box29512_13_gram11_right.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram11_right :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram11_right

private def box29512_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram11_right 0 0 4 8 (-140980850685607) false).map Grid.toRows)
private def box29512_13_gram21_left : Option (Grid 12) := box29512_13_gram21_leftRows.map Grid.ofRows
private theorem box29512_13_gram21_left_eq : splitChild? row29512Orientation.signs box29512_13_gram11_right 0 0 4 8 (-140980850685607) false = box29512_13_gram21_left := by decide +kernel

private def box29512_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram11_right 0 0 4 8 (-140980850685607) true).map Grid.toRows)
private def box29512_13_gram21_right : Option (Grid 12) := box29512_13_gram21_rightRows.map Grid.ofRows
private theorem box29512_13_gram21_right_eq : splitChild? row29512Orientation.signs box29512_13_gram11_right 0 0 4 8 (-140980850685607) true = box29512_13_gram21_right := by decide +kernel

private def box29512_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram21_left.bind (run row29512Orientation.signs 8 0x819494309130a2849084948187408140))).map Grid.toRows)
private def box29512_13_gram22_run0 : Option (Grid 12) := box29512_13_gram22_run0Rows.map Grid.ofRows
private theorem box29512_13_gram22_run0_eq : (box29512_13_gram21_left.bind (run row29512Orientation.signs 8 0x819494309130a2849084948187408140)) = box29512_13_gram22_run0 := by decide +kernel

private theorem box29512_13_gram22_run : box29512_13_gram21_left.bind (run row29512Orientation.signs 8 0x819494309130a2849084948187408140) = box29512_13_gram22_run0 :=
  box29512_13_gram22_run0_eq

private def box29512_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram22_run0 0 0 0 8 (186800457873884) false).map Grid.toRows)
private def box29512_13_gram22_left : Option (Grid 12) := box29512_13_gram22_leftRows.map Grid.ofRows
private theorem box29512_13_gram22_left_eq : splitChild? row29512Orientation.signs box29512_13_gram22_run0 0 0 0 8 (186800457873884) false = box29512_13_gram22_left := by decide +kernel

private def box29512_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram22_run0 0 0 0 8 (186800457873884) true).map Grid.toRows)
private def box29512_13_gram22_right : Option (Grid 12) := box29512_13_gram22_rightRows.map Grid.ofRows
private theorem box29512_13_gram22_right_eq : splitChild? row29512Orientation.signs box29512_13_gram22_run0 0 0 0 8 (186800457873884) true = box29512_13_gram22_right := by decide +kernel

private def box29512_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram22_left.bind (run row29512Orientation.signs 18 0x618570828791974061a5a1847082a13287917140213085a3a28370828532328083408140))).map Grid.toRows)
private def box29512_13_gram23_run0 : Option (Grid 12) := box29512_13_gram23_run0Rows.map Grid.ofRows
private theorem box29512_13_gram23_run0_eq : (box29512_13_gram22_left.bind (run row29512Orientation.signs 18 0x618570828791974061a5a1847082a13287917140213085a3a28370828532328083408140)) = box29512_13_gram23_run0 := by decide +kernel

private theorem box29512_13_gram23_run : box29512_13_gram22_left.bind (run row29512Orientation.signs 18 0x618570828791974061a5a1847082a13287917140213085a3a28370828532328083408140) = box29512_13_gram23_run0 :=
  box29512_13_gram23_run0_eq

private def box29512_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram23_run0 0 0 4 8 (-152310706543935) false).map Grid.toRows)
private def box29512_13_gram23_left : Option (Grid 12) := box29512_13_gram23_leftRows.map Grid.ofRows
private theorem box29512_13_gram23_left_eq : splitChild? row29512Orientation.signs box29512_13_gram23_run0 0 0 4 8 (-152310706543935) false = box29512_13_gram23_left := by decide +kernel

private def box29512_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram23_run0 0 0 4 8 (-152310706543935) true).map Grid.toRows)
private def box29512_13_gram23_right : Option (Grid 12) := box29512_13_gram23_rightRows.map Grid.ofRows
private theorem box29512_13_gram23_right_eq : splitChild? row29512Orientation.signs box29512_13_gram23_run0 0 0 4 8 (-152310706543935) true = box29512_13_gram23_right := by decide +kernel

private def box29512_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram23_left.bind (run row29512Orientation.signs 29 0x906296719761962176212190928097407140923091306187618587948194908485a3708286728032879176819481328097408740834081407140))).map Grid.toRows)
private def box29512_13_gram24_run0 : Option (Grid 12) := box29512_13_gram24_run0Rows.map Grid.ofRows
private theorem box29512_13_gram24_run0_eq : (box29512_13_gram23_left.bind (run row29512Orientation.signs 29 0x906296719761962176212190928097407140923091306187618587948194908485a3708286728032879176819481328097408740834081407140)) = box29512_13_gram24_run0 := by decide +kernel

private theorem box29512_13_gram24_run : box29512_13_gram23_left.bind (run row29512Orientation.signs 29 0x906296719761962176212190928097407140923091306187618587948194908485a3708286728032879176819481328097408740834081407140) = box29512_13_gram24_run0 :=
  box29512_13_gram24_run0_eq

def box29512_13_gram24 : Tree 12 := .close 29 0x906296719761962176212190928097407140923091306187618587948194908485a3708286728032879176819481328097408740834081407140
private theorem box29512_13_gram24_checked : box29512_13_gram24.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram24_run (by decide +kernel)

private def box29512_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram23_right.bind (run row29512Orientation.signs 7 0x70828791a04197407140a1848194))).map Grid.toRows)
private def box29512_13_gram25_run0 : Option (Grid 12) := box29512_13_gram25_run0Rows.map Grid.ofRows
private theorem box29512_13_gram25_run0_eq : (box29512_13_gram23_right.bind (run row29512Orientation.signs 7 0x70828791a04197407140a1848194)) = box29512_13_gram25_run0 := by decide +kernel

private theorem box29512_13_gram25_run : box29512_13_gram23_right.bind (run row29512Orientation.signs 7 0x70828791a04197407140a1848194) = box29512_13_gram25_run0 :=
  box29512_13_gram25_run0_eq

private def box29512_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram25_run0 0 0 0 8 (175720693893040) false).map Grid.toRows)
private def box29512_13_gram25_left : Option (Grid 12) := box29512_13_gram25_leftRows.map Grid.ofRows
private theorem box29512_13_gram25_left_eq : splitChild? row29512Orientation.signs box29512_13_gram25_run0 0 0 0 8 (175720693893040) false = box29512_13_gram25_left := by decide +kernel

private def box29512_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram25_run0 0 0 0 8 (175720693893040) true).map Grid.toRows)
private def box29512_13_gram25_right : Option (Grid 12) := box29512_13_gram25_rightRows.map Grid.ofRows
private theorem box29512_13_gram25_right_eq : splitChild? row29512Orientation.signs box29512_13_gram25_run0 0 0 0 8 (175720693893040) true = box29512_13_gram25_right := by decide +kernel

private def box29512_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram25_left.bind (run row29512Orientation.signs 16 0xa165a67261727681a740a14071402130a084a283218370823280874083408140))).map Grid.toRows)
private def box29512_13_gram26_run0 : Option (Grid 12) := box29512_13_gram26_run0Rows.map Grid.ofRows
private theorem box29512_13_gram26_run0_eq : (box29512_13_gram25_left.bind (run row29512Orientation.signs 16 0xa165a67261727681a740a14071402130a084a283218370823280874083408140)) = box29512_13_gram26_run0 := by decide +kernel

private theorem box29512_13_gram26_run : box29512_13_gram25_left.bind (run row29512Orientation.signs 16 0xa165a67261727681a740a14071402130a084a283218370823280874083408140) = box29512_13_gram26_run0 :=
  box29512_13_gram26_run0_eq

def box29512_13_gram26 : Tree 12 := .close 16 0xa165a67261727681a740a14071402130a084a283218370823280874083408140
private theorem box29512_13_gram26_checked : box29512_13_gram26.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram26_run (by decide +kernel)

private def box29512_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram25_right.bind (run row29512Orientation.signs 32 0x41a8817661a5a685a1658194a184a6726172768186718721a740714094309130213061858194908485a3a2832183708286728791768194815381328097408740834081408320))).map Grid.toRows)
private def box29512_13_gram27_run0 : Option (Grid 12) := box29512_13_gram27_run0Rows.map Grid.ofRows
private theorem box29512_13_gram27_run0_eq : (box29512_13_gram25_right.bind (run row29512Orientation.signs 32 0x41a8817661a5a685a1658194a184a6726172768186718721a740714094309130213061858194908485a3a2832183708286728791768194815381328097408740834081408320)) = box29512_13_gram27_run0 := by decide +kernel

private def box29512_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram27_run0.bind (run row29512Orientation.signs 3 0x41a8817661a5))).map Grid.toRows)
private def box29512_13_gram27_run32 : Option (Grid 12) := box29512_13_gram27_run32Rows.map Grid.ofRows
private theorem box29512_13_gram27_run32_eq : (box29512_13_gram27_run0.bind (run row29512Orientation.signs 3 0x41a8817661a5)) = box29512_13_gram27_run32 := by decide +kernel

private theorem box29512_13_gram27_run : box29512_13_gram25_right.bind (run row29512Orientation.signs 35 0x41a8817661a5a685a1658194a184a6726172768186718721a740714094309130213061858194908485a3a2832183708286728791768194815381328097408740834081408320) = box29512_13_gram27_run32 :=
  run_from_eq row29512Orientation.signs 32 3 0x41a8817661a5a685a1658194a184a6726172768186718721a740714094309130213061858194908485a3a2832183708286728791768194815381328097408740834081408320 box29512_13_gram27_run0_eq (box29512_13_gram27_run32_eq)

def box29512_13_gram27 : Tree 12 := .close 35 0x41a8817661a5a685a1658194a184a6726172768186718721a740714094309130213061858194908485a3a2832183708286728791768194815381328097408740834081408320
private theorem box29512_13_gram27_checked : box29512_13_gram27.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram27_run (by decide +kernel)

def box29512_13_gram25 : Tree 12 := .split 7 0x70828791a04197407140a1848194 0 8 (175720693893040) box29512_13_gram26 box29512_13_gram27
private theorem box29512_13_gram25_checked : box29512_13_gram25.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram25_run box29512_13_gram25_left_eq box29512_13_gram25_right_eq box29512_13_gram26_checked box29512_13_gram27_checked

def box29512_13_gram23 : Tree 12 := .split 18 0x618570828791974061a5a1847082a13287917140213085a3a28370828532328083408140 4 8 (-152310706543935) box29512_13_gram24 box29512_13_gram25
private theorem box29512_13_gram23_checked : box29512_13_gram23.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram23_run box29512_13_gram23_left_eq box29512_13_gram23_right_eq box29512_13_gram24_checked box29512_13_gram25_checked

private def box29512_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram22_right.bind (run row29512Orientation.signs 2 0x80438320))).map Grid.toRows)
private def box29512_13_gram28_run0 : Option (Grid 12) := box29512_13_gram28_run0Rows.map Grid.ofRows
private theorem box29512_13_gram28_run0_eq : (box29512_13_gram22_right.bind (run row29512Orientation.signs 2 0x80438320)) = box29512_13_gram28_run0 := by decide +kernel

private theorem box29512_13_gram28_run : box29512_13_gram22_right.bind (run row29512Orientation.signs 2 0x80438320) = box29512_13_gram28_run0 :=
  box29512_13_gram28_run0_eq

def box29512_13_gram28 : Tree 12 := .close 2 0x80438320
private theorem box29512_13_gram28_checked : box29512_13_gram28.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram28_run (by decide +kernel)

def box29512_13_gram22 : Tree 12 := .split 8 0x819494309130a2849084948187408140 0 8 (186800457873884) box29512_13_gram23 box29512_13_gram28
private theorem box29512_13_gram22_checked : box29512_13_gram22.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram22_run box29512_13_gram22_left_eq box29512_13_gram22_right_eq box29512_13_gram23_checked box29512_13_gram28_checked

private def box29512_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram21_right.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_13_gram29_run0 : Option (Grid 12) := box29512_13_gram29_run0Rows.map Grid.ofRows
private theorem box29512_13_gram29_run0_eq : (box29512_13_gram21_right.bind (run row29512Orientation.signs 1 0xa284)) = box29512_13_gram29_run0 := by decide +kernel

private theorem box29512_13_gram29_run : box29512_13_gram21_right.bind (run row29512Orientation.signs 1 0xa284) = box29512_13_gram29_run0 :=
  box29512_13_gram29_run0_eq

private def box29512_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram29_run0 0 0 0 8 (186800457873884) false).map Grid.toRows)
private def box29512_13_gram29_left : Option (Grid 12) := box29512_13_gram29_leftRows.map Grid.ofRows
private theorem box29512_13_gram29_left_eq : splitChild? row29512Orientation.signs box29512_13_gram29_run0 0 0 0 8 (186800457873884) false = box29512_13_gram29_left := by decide +kernel

private def box29512_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram29_run0 0 0 0 8 (186800457873884) true).map Grid.toRows)
private def box29512_13_gram29_right : Option (Grid 12) := box29512_13_gram29_rightRows.map Grid.ofRows
private theorem box29512_13_gram29_right_eq : splitChild? row29512Orientation.signs box29512_13_gram29_run0 0 0 0 8 (186800457873884) true = box29512_13_gram29_right := by decide +kernel

private def box29512_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram29_left.bind (run row29512Orientation.signs 2 0x81308340))).map Grid.toRows)
private def box29512_13_gram30_run0 : Option (Grid 12) := box29512_13_gram30_run0Rows.map Grid.ofRows
private theorem box29512_13_gram30_run0_eq : (box29512_13_gram29_left.bind (run row29512Orientation.signs 2 0x81308340)) = box29512_13_gram30_run0 := by decide +kernel

private theorem box29512_13_gram30_run : box29512_13_gram29_left.bind (run row29512Orientation.signs 2 0x81308340) = box29512_13_gram30_run0 :=
  box29512_13_gram30_run0_eq

private def box29512_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram30_run0 0 0 4 8 (-129650994827279) false).map Grid.toRows)
private def box29512_13_gram30_left : Option (Grid 12) := box29512_13_gram30_leftRows.map Grid.ofRows
private theorem box29512_13_gram30_left_eq : splitChild? row29512Orientation.signs box29512_13_gram30_run0 0 0 4 8 (-129650994827279) false = box29512_13_gram30_left := by decide +kernel

private def box29512_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram30_run0 0 0 4 8 (-129650994827279) true).map Grid.toRows)
private def box29512_13_gram30_right : Option (Grid 12) := box29512_13_gram30_rightRows.map Grid.ofRows
private theorem box29512_13_gram30_right_eq : splitChild? row29512Orientation.signs box29512_13_gram30_run0 0 0 4 8 (-129650994827279) true = box29512_13_gram30_right := by decide +kernel

private def box29512_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram30_left.bind (run row29512Orientation.signs 7 0x2130a28385328791328083408140))).map Grid.toRows)
private def box29512_13_gram31_run0 : Option (Grid 12) := box29512_13_gram31_run0Rows.map Grid.ofRows
private theorem box29512_13_gram31_run0_eq : (box29512_13_gram30_left.bind (run row29512Orientation.signs 7 0x2130a28385328791328083408140)) = box29512_13_gram31_run0 := by decide +kernel

private theorem box29512_13_gram31_run : box29512_13_gram30_left.bind (run row29512Orientation.signs 7 0x2130a28385328791328083408140) = box29512_13_gram31_run0 :=
  box29512_13_gram31_run0_eq

private def box29512_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram31_run0 0 0 0 8 (175720693893040) false).map Grid.toRows)
private def box29512_13_gram31_left : Option (Grid 12) := box29512_13_gram31_leftRows.map Grid.ofRows
private theorem box29512_13_gram31_left_eq : splitChild? row29512Orientation.signs box29512_13_gram31_run0 0 0 0 8 (175720693893040) false = box29512_13_gram31_left := by decide +kernel

private def box29512_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram31_run0 0 0 0 8 (175720693893040) true).map Grid.toRows)
private def box29512_13_gram31_right : Option (Grid 12) := box29512_13_gram31_rightRows.map Grid.ofRows
private theorem box29512_13_gram31_right_eq : splitChild? row29512Orientation.signs box29512_13_gram31_run0 0 0 0 8 (175720693893040) true = box29512_13_gram31_right := by decide +kernel

private def box29512_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram31_left.bind (run row29512Orientation.signs 32 0xa1656184a67264818671a7408740a140714061a5a685a08485a3a283a67264727681a341a041a74061a5a685a784a184a2837082a13242803280874083408140))).map Grid.toRows)
private def box29512_13_gram32_run0 : Option (Grid 12) := box29512_13_gram32_run0Rows.map Grid.ofRows
private theorem box29512_13_gram32_run0_eq : (box29512_13_gram31_left.bind (run row29512Orientation.signs 32 0xa1656184a67264818671a7408740a140714061a5a685a08485a3a283a67264727681a341a041a74061a5a685a784a184a2837082a13242803280874083408140)) = box29512_13_gram32_run0 := by decide +kernel

private theorem box29512_13_gram32_run : box29512_13_gram31_left.bind (run row29512Orientation.signs 32 0xa1656184a67264818671a7408740a140714061a5a685a08485a3a283a67264727681a341a041a74061a5a685a784a184a2837082a13242803280874083408140) = box29512_13_gram32_run0 :=
  box29512_13_gram32_run0_eq

def box29512_13_gram32 : Tree 12 := .close 32 0xa1656184a67264818671a7408740a140714061a5a685a08485a3a283a67264727681a341a041a74061a5a685a784a184a2837082a13242803280874083408140
private theorem box29512_13_gram32_checked : box29512_13_gram32.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram32_run (by decide +kernel)

private def box29512_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram31_right.bind (run row29512Orientation.signs 32 0x7061604164316031714063b996b76487b38661a5b385a165837485a3b5837082a6728672617297817681648163815381b871967186718761a6517621a740974087407340714063b7b397b18661a5b165a1657082a6728672617297817681a740874073407140b5866185a084708286727681a04187217140213061a5a685a18485a3a283218390837082a1328791948132808740834081408320))).map Grid.toRows)
private def box29512_13_gram33_run0 : Option (Grid 12) := box29512_13_gram33_run0Rows.map Grid.ofRows
private theorem box29512_13_gram33_run0_eq : (box29512_13_gram31_right.bind (run row29512Orientation.signs 32 0x7061604164316031714063b996b76487b38661a5b385a165837485a3b5837082a6728672617297817681648163815381b871967186718761a6517621a740974087407340714063b7b397b18661a5b165a1657082a6728672617297817681a740874073407140b5866185a084708286727681a04187217140213061a5a685a18485a3a283218390837082a1328791948132808740834081408320)) = box29512_13_gram33_run0 := by decide +kernel

private def box29512_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram33_run0.bind (run row29512Orientation.signs 32 0x7061604164316031714063b996b76487b38661a5b385a165837485a3b5837082a6728672617297817681648163815381b871967186718761a6517621a740974087407340714063b7b397b18661a5b165a1657082a67286726172))).map Grid.toRows)
private def box29512_13_gram33_run32 : Option (Grid 12) := box29512_13_gram33_run32Rows.map Grid.ofRows
private theorem box29512_13_gram33_run32_eq : (box29512_13_gram33_run0.bind (run row29512Orientation.signs 32 0x7061604164316031714063b996b76487b38661a5b385a165837485a3b5837082a6728672617297817681648163815381b871967186718761a6517621a740974087407340714063b7b397b18661a5b165a1657082a67286726172)) = box29512_13_gram33_run32 := by decide +kernel

private def box29512_13_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram33_run32.bind (run row29512Orientation.signs 13 0x7061604164316031714063b996b76487b38661a5b385a1658374))).map Grid.toRows)
private def box29512_13_gram33_run64 : Option (Grid 12) := box29512_13_gram33_run64Rows.map Grid.ofRows
private theorem box29512_13_gram33_run64_eq : (box29512_13_gram33_run32.bind (run row29512Orientation.signs 13 0x7061604164316031714063b996b76487b38661a5b385a1658374)) = box29512_13_gram33_run64 := by decide +kernel

private theorem box29512_13_gram33_run : box29512_13_gram31_right.bind (run row29512Orientation.signs 77 0x7061604164316031714063b996b76487b38661a5b385a165837485a3b5837082a6728672617297817681648163815381b871967186718761a6517621a740974087407340714063b7b397b18661a5b165a1657082a6728672617297817681a740874073407140b5866185a084708286727681a04187217140213061a5a685a18485a3a283218390837082a1328791948132808740834081408320) = box29512_13_gram33_run64 :=
  run_from_eq row29512Orientation.signs 32 45 0x7061604164316031714063b996b76487b38661a5b385a165837485a3b5837082a6728672617297817681648163815381b871967186718761a6517621a740974087407340714063b7b397b18661a5b165a1657082a6728672617297817681a740874073407140b5866185a084708286727681a04187217140213061a5a685a18485a3a283218390837082a1328791948132808740834081408320 box29512_13_gram33_run0_eq (run_from_eq row29512Orientation.signs 32 13 0x7061604164316031714063b996b76487b38661a5b385a165837485a3b5837082a6728672617297817681648163815381b871967186718761a6517621a740974087407340714063b7b397b18661a5b165a1657082a67286726172 box29512_13_gram33_run32_eq (box29512_13_gram33_run64_eq))

def box29512_13_gram33 : Tree 12 := .close 77 0x7061604164316031714063b996b76487b38661a5b385a165837485a3b5837082a6728672617297817681648163815381b871967186718761a6517621a740974087407340714063b7b397b18661a5b165a1657082a6728672617297817681a740874073407140b5866185a084708286727681a04187217140213061a5a685a18485a3a283218390837082a1328791948132808740834081408320
private theorem box29512_13_gram33_checked : box29512_13_gram33.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram33_run (by decide +kernel)

def box29512_13_gram31 : Tree 12 := .split 7 0x2130a28385328791328083408140 0 8 (175720693893040) box29512_13_gram32 box29512_13_gram33
private theorem box29512_13_gram31_checked : box29512_13_gram31.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram31_run box29512_13_gram31_left_eq box29512_13_gram31_right_eq box29512_13_gram32_checked box29512_13_gram33_checked

private def box29512_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram30_right.bind (run row29512Orientation.signs 13 0x61a5a68587a4a740a041a1848532a1322130a283328083408140))).map Grid.toRows)
private def box29512_13_gram34_run0 : Option (Grid 12) := box29512_13_gram34_run0Rows.map Grid.ofRows
private theorem box29512_13_gram34_run0_eq : (box29512_13_gram30_right.bind (run row29512Orientation.signs 13 0x61a5a68587a4a740a041a1848532a1322130a283328083408140)) = box29512_13_gram34_run0 := by decide +kernel

private theorem box29512_13_gram34_run : box29512_13_gram30_right.bind (run row29512Orientation.signs 13 0x61a5a68587a4a740a041a1848532a1322130a283328083408140) = box29512_13_gram34_run0 :=
  box29512_13_gram34_run0_eq

private def box29512_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram34_run0 0 0 0 8 (175720693893040) false).map Grid.toRows)
private def box29512_13_gram34_left : Option (Grid 12) := box29512_13_gram34_leftRows.map Grid.ofRows
private theorem box29512_13_gram34_left_eq : splitChild? row29512Orientation.signs box29512_13_gram34_run0 0 0 0 8 (175720693893040) false = box29512_13_gram34_left := by decide +kernel

private def box29512_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram34_run0 0 0 0 8 (175720693893040) true).map Grid.toRows)
private def box29512_13_gram34_right : Option (Grid 12) := box29512_13_gram34_rightRows.map Grid.ofRows
private theorem box29512_13_gram34_right_eq : splitChild? row29512Orientation.signs box29512_13_gram34_run0 0 0 0 8 (175720693893040) true = box29512_13_gram34_right := by decide +kernel

private def box29512_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram34_left.bind (run row29512Orientation.signs 10 0x618585a3a340a084647276814280874083408140))).map Grid.toRows)
private def box29512_13_gram35_run0 : Option (Grid 12) := box29512_13_gram35_run0Rows.map Grid.ofRows
private theorem box29512_13_gram35_run0_eq : (box29512_13_gram34_left.bind (run row29512Orientation.signs 10 0x618585a3a340a084647276814280874083408140)) = box29512_13_gram35_run0 := by decide +kernel

private theorem box29512_13_gram35_run : box29512_13_gram34_left.bind (run row29512Orientation.signs 10 0x618585a3a340a084647276814280874083408140) = box29512_13_gram35_run0 :=
  box29512_13_gram35_run0_eq

private def box29512_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram35_run0 0 0 4 8 (-123986066898115) false).map Grid.toRows)
private def box29512_13_gram35_left : Option (Grid 12) := box29512_13_gram35_leftRows.map Grid.ofRows
private theorem box29512_13_gram35_left_eq : splitChild? row29512Orientation.signs box29512_13_gram35_run0 0 0 4 8 (-123986066898115) false = box29512_13_gram35_left := by decide +kernel

private def box29512_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram35_run0 0 0 4 8 (-123986066898115) true).map Grid.toRows)
private def box29512_13_gram35_right : Option (Grid 12) := box29512_13_gram35_rightRows.map Grid.ofRows
private theorem box29512_13_gram35_right_eq : splitChild? row29512Orientation.signs box29512_13_gram35_run0 0 0 4 8 (-123986066898115) true = box29512_13_gram35_right := by decide +kernel

private def box29512_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram35_left.bind (run row29512Orientation.signs 7 0xa165a684a1846184647264814280))).map Grid.toRows)
private def box29512_13_gram36_run0 : Option (Grid 12) := box29512_13_gram36_run0Rows.map Grid.ofRows
private theorem box29512_13_gram36_run0_eq : (box29512_13_gram35_left.bind (run row29512Orientation.signs 7 0xa165a684a1846184647264814280)) = box29512_13_gram36_run0 := by decide +kernel

private theorem box29512_13_gram36_run : box29512_13_gram35_left.bind (run row29512Orientation.signs 7 0xa165a684a1846184647264814280) = box29512_13_gram36_run0 :=
  box29512_13_gram36_run0_eq

def box29512_13_gram36 : Tree 12 := .close 7 0xa165a684a1846184647264814280
private theorem box29512_13_gram36_checked : box29512_13_gram36.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram36_run (by decide +kernel)

private def box29512_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram35_right.bind (run row29512Orientation.signs 7 0xa165a684a1846184647264814280))).map Grid.toRows)
private def box29512_13_gram37_run0 : Option (Grid 12) := box29512_13_gram37_run0Rows.map Grid.ofRows
private theorem box29512_13_gram37_run0_eq : (box29512_13_gram35_right.bind (run row29512Orientation.signs 7 0xa165a684a1846184647264814280)) = box29512_13_gram37_run0 := by decide +kernel

private theorem box29512_13_gram37_run : box29512_13_gram35_right.bind (run row29512Orientation.signs 7 0xa165a684a1846184647264814280) = box29512_13_gram37_run0 :=
  box29512_13_gram37_run0_eq

def box29512_13_gram37 : Tree 12 := .close 7 0xa165a684a1846184647264814280
private theorem box29512_13_gram37_checked : box29512_13_gram37.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram37_run (by decide +kernel)

def box29512_13_gram35 : Tree 12 := .split 10 0x618585a3a340a084647276814280874083408140 4 8 (-123986066898115) box29512_13_gram36 box29512_13_gram37
private theorem box29512_13_gram35_checked : box29512_13_gram35.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram35_run box29512_13_gram35_left_eq box29512_13_gram35_right_eq box29512_13_gram36_checked box29512_13_gram37_checked

private def box29512_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram34_right.bind (run row29512Orientation.signs 10 0x618470828740a340a08470826472768142808740))).map Grid.toRows)
private def box29512_13_gram38_run0 : Option (Grid 12) := box29512_13_gram38_run0Rows.map Grid.ofRows
private theorem box29512_13_gram38_run0_eq : (box29512_13_gram34_right.bind (run row29512Orientation.signs 10 0x618470828740a340a08470826472768142808740)) = box29512_13_gram38_run0 := by decide +kernel

private theorem box29512_13_gram38_run : box29512_13_gram34_right.bind (run row29512Orientation.signs 10 0x618470828740a340a08470826472768142808740) = box29512_13_gram38_run0 :=
  box29512_13_gram38_run0_eq

private def box29512_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram38_run0 0 0 4 8 (-123986066898115) false).map Grid.toRows)
private def box29512_13_gram38_left : Option (Grid 12) := box29512_13_gram38_leftRows.map Grid.ofRows
private theorem box29512_13_gram38_left_eq : splitChild? row29512Orientation.signs box29512_13_gram38_run0 0 0 4 8 (-123986066898115) false = box29512_13_gram38_left := by decide +kernel

private def box29512_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram38_run0 0 0 4 8 (-123986066898115) true).map Grid.toRows)
private def box29512_13_gram38_right : Option (Grid 12) := box29512_13_gram38_rightRows.map Grid.ofRows
private theorem box29512_13_gram38_right_eq : splitChild? row29512Orientation.signs box29512_13_gram38_run0 0 0 4 8 (-123986066898115) true = box29512_13_gram38_right := by decide +kernel

private def box29512_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram38_left.bind (run row29512Orientation.signs 22 0x817661a5a1656184a672867276816481a74087407140a6856185a1846184a08485a3a2837082874083408140))).map Grid.toRows)
private def box29512_13_gram39_run0 : Option (Grid 12) := box29512_13_gram39_run0Rows.map Grid.ofRows
private theorem box29512_13_gram39_run0_eq : (box29512_13_gram38_left.bind (run row29512Orientation.signs 22 0x817661a5a1656184a672867276816481a74087407140a6856185a1846184a08485a3a2837082874083408140)) = box29512_13_gram39_run0 := by decide +kernel

private theorem box29512_13_gram39_run : box29512_13_gram38_left.bind (run row29512Orientation.signs 22 0x817661a5a1656184a672867276816481a74087407140a6856185a1846184a08485a3a2837082874083408140) = box29512_13_gram39_run0 :=
  box29512_13_gram39_run0_eq

def box29512_13_gram39 : Tree 12 := .close 22 0x817661a5a1656184a672867276816481a74087407140a6856185a1846184a08485a3a2837082874083408140
private theorem box29512_13_gram39_checked : box29512_13_gram39.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram39_run (by decide +kernel)

private def box29512_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram38_right.bind (run row29512Orientation.signs 22 0x8674648186718740714061a5a165a672a651a740a284a1846184a084a2837082647264814280874083408140))).map Grid.toRows)
private def box29512_13_gram40_run0 : Option (Grid 12) := box29512_13_gram40_run0Rows.map Grid.ofRows
private theorem box29512_13_gram40_run0_eq : (box29512_13_gram38_right.bind (run row29512Orientation.signs 22 0x8674648186718740714061a5a165a672a651a740a284a1846184a084a2837082647264814280874083408140)) = box29512_13_gram40_run0 := by decide +kernel

private theorem box29512_13_gram40_run : box29512_13_gram38_right.bind (run row29512Orientation.signs 22 0x8674648186718740714061a5a165a672a651a740a284a1846184a084a2837082647264814280874083408140) = box29512_13_gram40_run0 :=
  box29512_13_gram40_run0_eq

def box29512_13_gram40 : Tree 12 := .close 22 0x8674648186718740714061a5a165a672a651a740a284a1846184a084a2837082647264814280874083408140
private theorem box29512_13_gram40_checked : box29512_13_gram40.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram40_run (by decide +kernel)

def box29512_13_gram38 : Tree 12 := .split 10 0x618470828740a340a08470826472768142808740 4 8 (-123986066898115) box29512_13_gram39 box29512_13_gram40
private theorem box29512_13_gram38_checked : box29512_13_gram38.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram38_run box29512_13_gram38_left_eq box29512_13_gram38_right_eq box29512_13_gram39_checked box29512_13_gram40_checked

def box29512_13_gram34 : Tree 12 := .split 13 0x61a5a68587a4a740a041a1848532a1322130a283328083408140 0 8 (175720693893040) box29512_13_gram35 box29512_13_gram38
private theorem box29512_13_gram34_checked : box29512_13_gram34.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram34_run box29512_13_gram34_left_eq box29512_13_gram34_right_eq box29512_13_gram35_checked box29512_13_gram38_checked

def box29512_13_gram30 : Tree 12 := .split 2 0x81308340 4 8 (-129650994827279) box29512_13_gram31 box29512_13_gram34
private theorem box29512_13_gram30_checked : box29512_13_gram30.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram30_run box29512_13_gram30_left_eq box29512_13_gram30_right_eq box29512_13_gram31_checked box29512_13_gram34_checked

private def box29512_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram29_right.bind (run row29512Orientation.signs 5 0x2130a283328083408320))).map Grid.toRows)
private def box29512_13_gram41_run0 : Option (Grid 12) := box29512_13_gram41_run0Rows.map Grid.ofRows
private theorem box29512_13_gram41_run0_eq : (box29512_13_gram29_right.bind (run row29512Orientation.signs 5 0x2130a283328083408320)) = box29512_13_gram41_run0 := by decide +kernel

private theorem box29512_13_gram41_run : box29512_13_gram29_right.bind (run row29512Orientation.signs 5 0x2130a283328083408320) = box29512_13_gram41_run0 :=
  box29512_13_gram41_run0_eq

private def box29512_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram41_run0 0 0 4 8 (-129650994827279) false).map Grid.toRows)
private def box29512_13_gram41_left : Option (Grid 12) := box29512_13_gram41_leftRows.map Grid.ofRows
private theorem box29512_13_gram41_left_eq : splitChild? row29512Orientation.signs box29512_13_gram41_run0 0 0 4 8 (-129650994827279) false = box29512_13_gram41_left := by decide +kernel

private def box29512_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram41_run0 0 0 4 8 (-129650994827279) true).map Grid.toRows)
private def box29512_13_gram41_right : Option (Grid 12) := box29512_13_gram41_rightRows.map Grid.ofRows
private theorem box29512_13_gram41_right_eq : splitChild? row29512Orientation.signs box29512_13_gram41_run0 0 0 4 8 (-129650994827279) true = box29512_13_gram41_right := by decide +kernel

private def box29512_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram41_left.bind (run row29512Orientation.signs 32 0xa165a684a18481438672617276816481872171402130321064876185837485a321838143708286726472768187218340734081407140213042103210618585a3218381437082803287218340814071402130321061a5a1832183814370828532a132803287913280874083408140))).map Grid.toRows)
private def box29512_13_gram42_run0 : Option (Grid 12) := box29512_13_gram42_run0Rows.map Grid.ofRows
private theorem box29512_13_gram42_run0_eq : (box29512_13_gram41_left.bind (run row29512Orientation.signs 32 0xa165a684a18481438672617276816481872171402130321064876185837485a321838143708286726472768187218340734081407140213042103210618585a3218381437082803287218340814071402130321061a5a1832183814370828532a132803287913280874083408140)) = box29512_13_gram42_run0 := by decide +kernel

private def box29512_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram42_run0.bind (run row29512Orientation.signs 23 0xa165a684a18481438672617276816481872171402130321064876185837485a32183814370828672647276818721))).map Grid.toRows)
private def box29512_13_gram42_run32 : Option (Grid 12) := box29512_13_gram42_run32Rows.map Grid.ofRows
private theorem box29512_13_gram42_run32_eq : (box29512_13_gram42_run0.bind (run row29512Orientation.signs 23 0xa165a684a18481438672617276816481872171402130321064876185837485a32183814370828672647276818721)) = box29512_13_gram42_run32 := by decide +kernel

private theorem box29512_13_gram42_run : box29512_13_gram41_left.bind (run row29512Orientation.signs 55 0xa165a684a18481438672617276816481872171402130321064876185837485a321838143708286726472768187218340734081407140213042103210618585a3218381437082803287218340814071402130321061a5a1832183814370828532a132803287913280874083408140) = box29512_13_gram42_run32 :=
  run_from_eq row29512Orientation.signs 32 23 0xa165a684a18481438672617276816481872171402130321064876185837485a321838143708286726472768187218340734081407140213042103210618585a3218381437082803287218340814071402130321061a5a1832183814370828532a132803287913280874083408140 box29512_13_gram42_run0_eq (box29512_13_gram42_run32_eq)

def box29512_13_gram42 : Tree 12 := .close 55 0xa165a684a18481438672617276816481872171402130321064876185837485a321838143708286726472768187218340734081407140213042103210618585a3218381437082803287218340814071402130321061a5a1832183814370828532a132803287913280874083408140
private theorem box29512_13_gram42_checked : box29512_13_gram42.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram42_run (by decide +kernel)

private theorem box29512_13_gram43_run : box29512_13_gram41_right.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram41_right :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram41_right

private def box29512_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram41_right 0 0 0 8 (197880221854728) false).map Grid.toRows)
private def box29512_13_gram43_left : Option (Grid 12) := box29512_13_gram43_leftRows.map Grid.ofRows
private theorem box29512_13_gram43_left_eq : splitChild? row29512Orientation.signs box29512_13_gram41_right 0 0 0 8 (197880221854728) false = box29512_13_gram43_left := by decide +kernel

private def box29512_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram41_right 0 0 0 8 (197880221854728) true).map Grid.toRows)
private def box29512_13_gram43_right : Option (Grid 12) := box29512_13_gram43_rightRows.map Grid.ofRows
private theorem box29512_13_gram43_right_eq : splitChild? row29512Orientation.signs box29512_13_gram41_right 0 0 0 8 (197880221854728) true = box29512_13_gram43_right := by decide +kernel

private def box29512_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram43_left.bind (run row29512Orientation.signs 23 0x7082867276818721714070828721714070828740a041213061a5a685a18421838532a13287913280834081408130))).map Grid.toRows)
private def box29512_13_gram44_run0 : Option (Grid 12) := box29512_13_gram44_run0Rows.map Grid.ofRows
private theorem box29512_13_gram44_run0_eq : (box29512_13_gram43_left.bind (run row29512Orientation.signs 23 0x7082867276818721714070828721714070828740a041213061a5a685a18421838532a13287913280834081408130)) = box29512_13_gram44_run0 := by decide +kernel

private theorem box29512_13_gram44_run : box29512_13_gram43_left.bind (run row29512Orientation.signs 23 0x7082867276818721714070828721714070828740a041213061a5a685a18421838532a13287913280834081408130) = box29512_13_gram44_run0 :=
  box29512_13_gram44_run0_eq

private def box29512_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram44_run0 0 0 4 8 (-123986066898115) false).map Grid.toRows)
private def box29512_13_gram44_left : Option (Grid 12) := box29512_13_gram44_leftRows.map Grid.ofRows
private theorem box29512_13_gram44_left_eq : splitChild? row29512Orientation.signs box29512_13_gram44_run0 0 0 4 8 (-123986066898115) false = box29512_13_gram44_left := by decide +kernel

private def box29512_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram44_run0 0 0 4 8 (-123986066898115) true).map Grid.toRows)
private def box29512_13_gram44_right : Option (Grid 12) := box29512_13_gram44_rightRows.map Grid.ofRows
private theorem box29512_13_gram44_right_eq : splitChild? row29512Orientation.signs box29512_13_gram44_run0 0 0 4 8 (-123986066898115) true = box29512_13_gram44_right := by decide +kernel

private def box29512_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram44_left.bind (run row29512Orientation.signs 32 0xa165a68486726172768164818761714021303210648761a57082a67286726172768164818721a740714021303210a184a084a283218370828672874083408140))).map Grid.toRows)
private def box29512_13_gram45_run0 : Option (Grid 12) := box29512_13_gram45_run0Rows.map Grid.ofRows
private theorem box29512_13_gram45_run0_eq : (box29512_13_gram44_left.bind (run row29512Orientation.signs 32 0xa165a68486726172768164818761714021303210648761a57082a67286726172768164818721a740714021303210a184a084a283218370828672874083408140)) = box29512_13_gram45_run0 := by decide +kernel

private theorem box29512_13_gram45_run : box29512_13_gram44_left.bind (run row29512Orientation.signs 32 0xa165a68486726172768164818761714021303210648761a57082a67286726172768164818721a740714021303210a184a084a283218370828672874083408140) = box29512_13_gram45_run0 :=
  box29512_13_gram45_run0_eq

def box29512_13_gram45 : Tree 12 := .close 32 0xa165a68486726172768164818761714021303210648761a57082a67286726172768164818721a740714021303210a184a084a283218370828672874083408140
private theorem box29512_13_gram45_checked : box29512_13_gram45.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram45_run (by decide +kernel)

private def box29512_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram44_right.bind (run row29512Orientation.signs 32 0x817661a5a165a6847684867261727681648186718761a6518740648761a5a6847684218370828672617276816481a6518740648761a5a6848374218370828672617276816481a65187407340714021303210648761a5a684837470828672617276816481a6518740734071406487618585a37082867261727681648153818740a34071402130321061a5a685a184a08485a3218370828672768187408140))).map Grid.toRows)
private def box29512_13_gram46_run0 : Option (Grid 12) := box29512_13_gram46_run0Rows.map Grid.ofRows
private theorem box29512_13_gram46_run0_eq : (box29512_13_gram44_right.bind (run row29512Orientation.signs 32 0x817661a5a165a6847684867261727681648186718761a6518740648761a5a6847684218370828672617276816481a6518740648761a5a6848374218370828672617276816481a65187407340714021303210648761a5a684837470828672617276816481a6518740734071406487618585a37082867261727681648153818740a34071402130321061a5a685a184a08485a3218370828672768187408140)) = box29512_13_gram46_run0 := by decide +kernel

private def box29512_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram46_run0.bind (run row29512Orientation.signs 32 0x817661a5a165a6847684867261727681648186718761a6518740648761a5a6847684218370828672617276816481a6518740648761a5a6848374218370828672617276816481a65187407340714021303210648761a5a684837470828672))).map Grid.toRows)
private def box29512_13_gram46_run32 : Option (Grid 12) := box29512_13_gram46_run32Rows.map Grid.ofRows
private theorem box29512_13_gram46_run32_eq : (box29512_13_gram46_run0.bind (run row29512Orientation.signs 32 0x817661a5a165a6847684867261727681648186718761a6518740648761a5a6847684218370828672617276816481a6518740648761a5a6848374218370828672617276816481a65187407340714021303210648761a5a684837470828672)) = box29512_13_gram46_run32 := by decide +kernel

private def box29512_13_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram46_run32.bind (run row29512Orientation.signs 15 0x817661a5a165a6847684867261727681648186718761a6518740648761a5))).map Grid.toRows)
private def box29512_13_gram46_run64 : Option (Grid 12) := box29512_13_gram46_run64Rows.map Grid.ofRows
private theorem box29512_13_gram46_run64_eq : (box29512_13_gram46_run32.bind (run row29512Orientation.signs 15 0x817661a5a165a6847684867261727681648186718761a6518740648761a5)) = box29512_13_gram46_run64 := by decide +kernel

private theorem box29512_13_gram46_run : box29512_13_gram44_right.bind (run row29512Orientation.signs 79 0x817661a5a165a6847684867261727681648186718761a6518740648761a5a6847684218370828672617276816481a6518740648761a5a6848374218370828672617276816481a65187407340714021303210648761a5a684837470828672617276816481a6518740734071406487618585a37082867261727681648153818740a34071402130321061a5a685a184a08485a3218370828672768187408140) = box29512_13_gram46_run64 :=
  run_from_eq row29512Orientation.signs 32 47 0x817661a5a165a6847684867261727681648186718761a6518740648761a5a6847684218370828672617276816481a6518740648761a5a6848374218370828672617276816481a65187407340714021303210648761a5a684837470828672617276816481a6518740734071406487618585a37082867261727681648153818740a34071402130321061a5a685a184a08485a3218370828672768187408140 box29512_13_gram46_run0_eq (run_from_eq row29512Orientation.signs 32 15 0x817661a5a165a6847684867261727681648186718761a6518740648761a5a6847684218370828672617276816481a6518740648761a5a6848374218370828672617276816481a65187407340714021303210648761a5a684837470828672 box29512_13_gram46_run32_eq (box29512_13_gram46_run64_eq))

def box29512_13_gram46 : Tree 12 := .close 79 0x817661a5a165a6847684867261727681648186718761a6518740648761a5a6847684218370828672617276816481a6518740648761a5a6848374218370828672617276816481a65187407340714021303210648761a5a684837470828672617276816481a6518740734071406487618585a37082867261727681648153818740a34071402130321061a5a685a184a08485a3218370828672768187408140
private theorem box29512_13_gram46_checked : box29512_13_gram46.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram46_run (by decide +kernel)

def box29512_13_gram44 : Tree 12 := .split 23 0x7082867276818721714070828721714070828740a041213061a5a685a18421838532a13287913280834081408130 4 8 (-123986066898115) box29512_13_gram45 box29512_13_gram46
private theorem box29512_13_gram44_checked : box29512_13_gram44.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram44_run box29512_13_gram44_left_eq box29512_13_gram44_right_eq box29512_13_gram45_checked box29512_13_gram46_checked

private def box29512_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram43_right.bind (run row29512Orientation.signs 3 0x804383408320))).map Grid.toRows)
private def box29512_13_gram47_run0 : Option (Grid 12) := box29512_13_gram47_run0Rows.map Grid.ofRows
private theorem box29512_13_gram47_run0_eq : (box29512_13_gram43_right.bind (run row29512Orientation.signs 3 0x804383408320)) = box29512_13_gram47_run0 := by decide +kernel

private theorem box29512_13_gram47_run : box29512_13_gram43_right.bind (run row29512Orientation.signs 3 0x804383408320) = box29512_13_gram47_run0 :=
  box29512_13_gram47_run0_eq

def box29512_13_gram47 : Tree 12 := .close 3 0x804383408320
private theorem box29512_13_gram47_checked : box29512_13_gram47.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram47_run (by decide +kernel)

def box29512_13_gram43 : Tree 12 := .split 0 0x0 0 8 (197880221854728) box29512_13_gram44 box29512_13_gram47
private theorem box29512_13_gram43_checked : box29512_13_gram43.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram41_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram43_run box29512_13_gram43_left_eq box29512_13_gram43_right_eq box29512_13_gram44_checked box29512_13_gram47_checked

def box29512_13_gram41 : Tree 12 := .split 5 0x2130a283328083408320 4 8 (-129650994827279) box29512_13_gram42 box29512_13_gram43
private theorem box29512_13_gram41_checked : box29512_13_gram41.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram41_run box29512_13_gram41_left_eq box29512_13_gram41_right_eq box29512_13_gram42_checked box29512_13_gram43_checked

def box29512_13_gram29 : Tree 12 := .split 1 0xa284 0 8 (186800457873884) box29512_13_gram30 box29512_13_gram41
private theorem box29512_13_gram29_checked : box29512_13_gram29.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram29_run box29512_13_gram29_left_eq box29512_13_gram29_right_eq box29512_13_gram30_checked box29512_13_gram41_checked

def box29512_13_gram21 : Tree 12 := .split 0 0x0 4 8 (-140980850685607) box29512_13_gram22 box29512_13_gram29
private theorem box29512_13_gram21_checked : box29512_13_gram21.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram21_run box29512_13_gram21_left_eq box29512_13_gram21_right_eq box29512_13_gram22_checked box29512_13_gram29_checked

def box29512_13_gram11 : Tree 12 := .split 0 0x0 0 8 (164640929912196) box29512_13_gram12 box29512_13_gram21
private theorem box29512_13_gram11_checked : box29512_13_gram11.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram11_run box29512_13_gram11_left_eq box29512_13_gram11_right_eq box29512_13_gram12_checked box29512_13_gram21_checked

def box29512_13_gram9 : Tree 12 := .split 0 0x0 4 8 (-163640562402262) box29512_13_gram10 box29512_13_gram11
private theorem box29512_13_gram9_checked : box29512_13_gram9.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram9_run box29512_13_gram9_left_eq box29512_13_gram9_right_eq box29512_13_gram10_checked box29512_13_gram11_checked

def box29512_13_gram1 : Tree 12 := .split 0 0x0 0 8 (120321873988820) box29512_13_gram2 box29512_13_gram9
theorem box29512_13_gram1_checked : box29512_13_gram1.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram1_run box29512_13_gram1_left_eq box29512_13_gram1_right_eq box29512_13_gram2_checked box29512_13_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
