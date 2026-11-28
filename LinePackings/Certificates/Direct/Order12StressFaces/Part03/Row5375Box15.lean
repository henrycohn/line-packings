module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5375 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5375_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5375Pattern row5375Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box5375_15_start : Option (Grid 12) := box5375_15_startRows.map Grid.ofRows
private theorem box5375_15_start_eq : (some (angleStart row5375Pattern row5375Cuts (209329421742506, 209698857649439))) = box5375_15_start := by decide +kernel

private def box5375_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_start.bind (run row5375Orientation.signs 8 0xb37676b332612130321074a8ba87b0735163326140315120))).map Grid.toRows)
private def box5375_15_gram0_run0 : Option (Grid 12) := box5375_15_gram0_run0Rows.map Grid.ofRows
private theorem box5375_15_gram0_run0_eq : (box5375_15_start.bind (run row5375Orientation.signs 8 0xb37676b332612130321074a8ba87b0735163326140315120)) = box5375_15_gram0_run0 := by decide +kernel

private def box5375_15_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram0_run0.bind (run row5375Orientation.signs 4 0xb37676b332612130))).map Grid.toRows)
private def box5375_15_gram0_run8 : Option (Grid 12) := box5375_15_gram0_run8Rows.map Grid.ofRows
private theorem box5375_15_gram0_run8_eq : (box5375_15_gram0_run0.bind (run row5375Orientation.signs 4 0xb37676b332612130)) = box5375_15_gram0_run8 := by decide +kernel

private theorem box5375_15_gram0_run : box5375_15_start.bind (run row5375Orientation.signs 12 0xb37676b332612130321074a8ba87b0735163326140315120) = box5375_15_gram0_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0xb37676b332612130321074a8ba87b0735163326140315120 box5375_15_gram0_run0_eq (box5375_15_gram0_run8_eq)

private def box5375_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram0_run8 0 0 6 8 (-119787614801521) false).map Grid.toRows)
private def box5375_15_gram0_left : Option (Grid 12) := box5375_15_gram0_leftRows.map Grid.ofRows
private theorem box5375_15_gram0_left_eq : splitChild? row5375Orientation.signs box5375_15_gram0_run8 0 0 6 8 (-119787614801521) false = box5375_15_gram0_left := by decide +kernel

private def box5375_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram0_run8 0 0 6 8 (-119787614801521) true).map Grid.toRows)
private def box5375_15_gram0_right : Option (Grid 12) := box5375_15_gram0_rightRows.map Grid.ofRows
private theorem box5375_15_gram0_right_eq : splitChild? row5375Orientation.signs box5375_15_gram0_run8 0 0 6 8 (-119787614801521) true = box5375_15_gram0_right := by decide +kernel

private def box5375_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram0_left.bind (run row5375Orientation.signs 8 0x603221303210326121303210326121303210326121303210326121303210326121303210a687))).map Grid.toRows)
private def box5375_15_gram1_run0 : Option (Grid 12) := box5375_15_gram1_run0Rows.map Grid.ofRows
private theorem box5375_15_gram1_run0_eq : (box5375_15_gram0_left.bind (run row5375Orientation.signs 8 0x603221303210326121303210326121303210326121303210326121303210326121303210a687)) = box5375_15_gram1_run0 := by decide +kernel

private def box5375_15_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram1_run0.bind (run row5375Orientation.signs 8 0x60322130321032612130321032612130321032612130))).map Grid.toRows)
private def box5375_15_gram1_run8 : Option (Grid 12) := box5375_15_gram1_run8Rows.map Grid.ofRows
private theorem box5375_15_gram1_run8_eq : (box5375_15_gram1_run0.bind (run row5375Orientation.signs 8 0x60322130321032612130321032612130321032612130)) = box5375_15_gram1_run8 := by decide +kernel

private def box5375_15_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram1_run8.bind (run row5375Orientation.signs 3 0x603221303210))).map Grid.toRows)
private def box5375_15_gram1_run16 : Option (Grid 12) := box5375_15_gram1_run16Rows.map Grid.ofRows
private theorem box5375_15_gram1_run16_eq : (box5375_15_gram1_run8.bind (run row5375Orientation.signs 3 0x603221303210)) = box5375_15_gram1_run16 := by decide +kernel

private theorem box5375_15_gram1_run : box5375_15_gram0_left.bind (run row5375Orientation.signs 19 0x603221303210326121303210326121303210326121303210326121303210326121303210a687) = box5375_15_gram1_run16 :=
  run_from_eq row5375Orientation.signs 8 11 0x603221303210326121303210326121303210326121303210326121303210326121303210a687 box5375_15_gram1_run0_eq (run_from_eq row5375Orientation.signs 8 3 0x60322130321032612130321032612130321032612130 box5375_15_gram1_run8_eq (box5375_15_gram1_run16_eq))

private def box5375_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram1_run16 0 0 10 11 (-102375036665703) false).map Grid.toRows)
private def box5375_15_gram1_left : Option (Grid 12) := box5375_15_gram1_leftRows.map Grid.ofRows
private theorem box5375_15_gram1_left_eq : splitChild? row5375Orientation.signs box5375_15_gram1_run16 0 0 10 11 (-102375036665703) false = box5375_15_gram1_left := by decide +kernel

private def box5375_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram1_run16 0 0 10 11 (-102375036665703) true).map Grid.toRows)
private def box5375_15_gram1_right : Option (Grid 12) := box5375_15_gram1_rightRows.map Grid.ofRows
private theorem box5375_15_gram1_right_eq : splitChild? row5375Orientation.signs box5375_15_gram1_run16 0 0 10 11 (-102375036665703) true = box5375_15_gram1_right := by decide +kernel

private def box5375_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram1_left.bind (run row5375Orientation.signs 8 0x518781b651b6b17671b57685b165b1845164815461545162654265b164514251654151b742758174b1545142425174a854a84275b18451848174a4b964b874a854a886b765b7ba9797a47163a4b976b874a8ba8774b5a4b9b7a9b5a8b4a8))).map Grid.toRows)
private def box5375_15_gram2_run0 : Option (Grid 12) := box5375_15_gram2_run0Rows.map Grid.ofRows
private theorem box5375_15_gram2_run0_eq : (box5375_15_gram1_left.bind (run row5375Orientation.signs 8 0x518781b651b6b17671b57685b165b1845164815461545162654265b164514251654151b742758174b1545142425174a854a84275b18451848174a4b964b874a854a886b765b7ba9797a47163a4b976b874a8ba8774b5a4b9b7a9b5a8b4a8)) = box5375_15_gram2_run0 := by decide +kernel

private def box5375_15_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram2_run0.bind (run row5375Orientation.signs 8 0x518781b651b6b17671b57685b165b1845164815461545162654265b164514251654151b742758174b1545142425174a854a84275b18451848174a4b964b874a854a886b765b7ba9797a47163a4b9))).map Grid.toRows)
private def box5375_15_gram2_run8 : Option (Grid 12) := box5375_15_gram2_run8Rows.map Grid.ofRows
private theorem box5375_15_gram2_run8_eq : (box5375_15_gram2_run0.bind (run row5375Orientation.signs 8 0x518781b651b6b17671b57685b165b1845164815461545162654265b164514251654151b742758174b1545142425174a854a84275b18451848174a4b964b874a854a886b765b7ba9797a47163a4b9)) = box5375_15_gram2_run8 := by decide +kernel

private def box5375_15_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram2_run8.bind (run row5375Orientation.signs 8 0x518781b651b6b17671b57685b165b1845164815461545162654265b164514251654151b742758174b1545142425174a854a84275b18451848174a4b964b8))).map Grid.toRows)
private def box5375_15_gram2_run16 : Option (Grid 12) := box5375_15_gram2_run16Rows.map Grid.ofRows
private theorem box5375_15_gram2_run16_eq : (box5375_15_gram2_run8.bind (run row5375Orientation.signs 8 0x518781b651b6b17671b57685b165b1845164815461545162654265b164514251654151b742758174b1545142425174a854a84275b18451848174a4b964b8)) = box5375_15_gram2_run16 := by decide +kernel

private def box5375_15_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram2_run16.bind (run row5375Orientation.signs 8 0x518781b651b6b17671b57685b165b1845164815461545162654265b164514251654151b742758174b15451424251))).map Grid.toRows)
private def box5375_15_gram2_run24 : Option (Grid 12) := box5375_15_gram2_run24Rows.map Grid.ofRows
private theorem box5375_15_gram2_run24_eq : (box5375_15_gram2_run16.bind (run row5375Orientation.signs 8 0x518781b651b6b17671b57685b165b1845164815461545162654265b164514251654151b742758174b15451424251)) = box5375_15_gram2_run24 := by decide +kernel

private def box5375_15_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram2_run24.bind (run row5375Orientation.signs 8 0x518781b651b6b17671b57685b165b1845164815461545162654265b16451))).map Grid.toRows)
private def box5375_15_gram2_run32 : Option (Grid 12) := box5375_15_gram2_run32Rows.map Grid.ofRows
private theorem box5375_15_gram2_run32_eq : (box5375_15_gram2_run24.bind (run row5375Orientation.signs 8 0x518781b651b6b17671b57685b165b1845164815461545162654265b16451)) = box5375_15_gram2_run32 := by decide +kernel

private def box5375_15_gram2_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram2_run32.bind (run row5375Orientation.signs 7 0x518781b651b6b17671b57685b165))).map Grid.toRows)
private def box5375_15_gram2_run40 : Option (Grid 12) := box5375_15_gram2_run40Rows.map Grid.ofRows
private theorem box5375_15_gram2_run40_eq : (box5375_15_gram2_run32.bind (run row5375Orientation.signs 7 0x518781b651b6b17671b57685b165)) = box5375_15_gram2_run40 := by decide +kernel

private theorem box5375_15_gram2_run : box5375_15_gram1_left.bind (run row5375Orientation.signs 47 0x518781b651b6b17671b57685b165b1845164815461545162654265b164514251654151b742758174b1545142425174a854a84275b18451848174a4b964b874a854a886b765b7ba9797a47163a4b976b874a8ba8774b5a4b9b7a9b5a8b4a8) = box5375_15_gram2_run40 :=
  run_from_eq row5375Orientation.signs 8 39 0x518781b651b6b17671b57685b165b1845164815461545162654265b164514251654151b742758174b1545142425174a854a84275b18451848174a4b964b874a854a886b765b7ba9797a47163a4b976b874a8ba8774b5a4b9b7a9b5a8b4a8 box5375_15_gram2_run0_eq (run_from_eq row5375Orientation.signs 8 31 0x518781b651b6b17671b57685b165b1845164815461545162654265b164514251654151b742758174b1545142425174a854a84275b18451848174a4b964b874a854a886b765b7ba9797a47163a4b9 box5375_15_gram2_run8_eq (run_from_eq row5375Orientation.signs 8 23 0x518781b651b6b17671b57685b165b1845164815461545162654265b164514251654151b742758174b1545142425174a854a84275b18451848174a4b964b8 box5375_15_gram2_run16_eq (run_from_eq row5375Orientation.signs 8 15 0x518781b651b6b17671b57685b165b1845164815461545162654265b164514251654151b742758174b15451424251 box5375_15_gram2_run24_eq (run_from_eq row5375Orientation.signs 8 7 0x518781b651b6b17671b57685b165b1845164815461545162654265b16451 box5375_15_gram2_run32_eq (box5375_15_gram2_run40_eq)))))

def box5375_15_gram2 : Tree 12 := .close 47 0x518781b651b6b17671b57685b165b1845164815461545162654265b164514251654151b742758174b1545142425174a854a84275b18451848174a4b964b874a854a886b765b7ba9797a47163a4b976b874a8ba8774b5a4b9b7a9b5a8b4a8
private theorem box5375_15_gram2_checked : box5375_15_gram2.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box5375_15_gram2_run (by decide +kernel)

private def box5375_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram1_right.bind (run row5375Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box5375_15_gram3_run0 : Option (Grid 12) := box5375_15_gram3_run0Rows.map Grid.ofRows
private theorem box5375_15_gram3_run0_eq : (box5375_15_gram1_right.bind (run row5375Orientation.signs 1 0x65a7)) = box5375_15_gram3_run0 := by decide +kernel

private theorem box5375_15_gram3_run : box5375_15_gram1_right.bind (run row5375Orientation.signs 1 0x65a7) = box5375_15_gram3_run0 :=
  box5375_15_gram3_run0_eq

private def box5375_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram3_run0 0 0 6 8 (-164743236225480) false).map Grid.toRows)
private def box5375_15_gram3_left : Option (Grid 12) := box5375_15_gram3_leftRows.map Grid.ofRows
private theorem box5375_15_gram3_left_eq : splitChild? row5375Orientation.signs box5375_15_gram3_run0 0 0 6 8 (-164743236225480) false = box5375_15_gram3_left := by decide +kernel

private def box5375_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram3_run0 0 0 6 8 (-164743236225480) true).map Grid.toRows)
private def box5375_15_gram3_right : Option (Grid 12) := box5375_15_gram3_rightRows.map Grid.ofRows
private theorem box5375_15_gram3_right_eq : splitChild? row5375Orientation.signs box5375_15_gram3_run0 0 0 6 8 (-164743236225480) true = box5375_15_gram3_right := by decide +kernel

private def box5375_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram3_left.bind (run row5375Orientation.signs 1 0x8063))).map Grid.toRows)
private def box5375_15_gram4_run0 : Option (Grid 12) := box5375_15_gram4_run0Rows.map Grid.ofRows
private theorem box5375_15_gram4_run0_eq : (box5375_15_gram3_left.bind (run row5375Orientation.signs 1 0x8063)) = box5375_15_gram4_run0 := by decide +kernel

private theorem box5375_15_gram4_run : box5375_15_gram3_left.bind (run row5375Orientation.signs 1 0x8063) = box5375_15_gram4_run0 :=
  box5375_15_gram4_run0_eq

def box5375_15_gram4 : Tree 12 := .close 1 0x8063
private theorem box5375_15_gram4_checked : box5375_15_gram4.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box5375_15_gram4_run (by decide +kernel)

private theorem box5375_15_gram5_run : box5375_15_gram3_right.bind (run row5375Orientation.signs 0 0x0) = box5375_15_gram3_right :=
  run_from_zero row5375Orientation.signs 0 box5375_15_gram3_right

private def box5375_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram3_right 0 0 10 11 (-66125704309653) false).map Grid.toRows)
private def box5375_15_gram5_left : Option (Grid 12) := box5375_15_gram5_leftRows.map Grid.ofRows
private theorem box5375_15_gram5_left_eq : splitChild? row5375Orientation.signs box5375_15_gram3_right 0 0 10 11 (-66125704309653) false = box5375_15_gram5_left := by decide +kernel

private def box5375_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram3_right 0 0 10 11 (-66125704309653) true).map Grid.toRows)
private def box5375_15_gram5_right : Option (Grid 12) := box5375_15_gram5_rightRows.map Grid.ofRows
private theorem box5375_15_gram5_right_eq : splitChild? row5375Orientation.signs box5375_15_gram3_right 0 0 10 11 (-66125704309653) true = box5375_15_gram5_right := by decide +kernel

private def box5375_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram5_left.bind (run row5375Orientation.signs 8 0xb075b0635062605265b8b5a8b5a7b7a8))).map Grid.toRows)
private def box5375_15_gram6_run0 : Option (Grid 12) := box5375_15_gram6_run0Rows.map Grid.ofRows
private theorem box5375_15_gram6_run0_eq : (box5375_15_gram5_left.bind (run row5375Orientation.signs 8 0xb075b0635062605265b8b5a8b5a7b7a8)) = box5375_15_gram6_run0 := by decide +kernel

private theorem box5375_15_gram6_run : box5375_15_gram5_left.bind (run row5375Orientation.signs 8 0xb075b0635062605265b8b5a8b5a7b7a8) = box5375_15_gram6_run0 :=
  box5375_15_gram6_run0_eq

def box5375_15_gram6 : Tree 12 := .close 8 0xb075b0635062605265b8b5a8b5a7b7a8
private theorem box5375_15_gram6_checked : box5375_15_gram6.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box5375_15_gram6_run (by decide +kernel)

private def box5375_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7))).map Grid.toRows)
private def box5375_15_gram7_run0 : Option (Grid 12) := box5375_15_gram7_run0Rows.map Grid.ofRows
private theorem box5375_15_gram7_run0_eq : (box5375_15_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7)) = box5375_15_gram7_run0 := by decide +kernel

private theorem box5375_15_gram7_run : box5375_15_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7) = box5375_15_gram7_run0 :=
  box5375_15_gram7_run0_eq

def box5375_15_gram7 : Tree 12 := .close 3 0x65b8b5a8b5a7
private theorem box5375_15_gram7_checked : box5375_15_gram7.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box5375_15_gram7_run (by decide +kernel)

def box5375_15_gram5 : Tree 12 := .split 0 0x0 10 11 (-66125704309653) box5375_15_gram6 box5375_15_gram7
private theorem box5375_15_gram5_checked : box5375_15_gram5.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box5375_15_gram5_run box5375_15_gram5_left_eq box5375_15_gram5_right_eq box5375_15_gram6_checked box5375_15_gram7_checked

def box5375_15_gram3 : Tree 12 := .split 1 0x65a7 6 8 (-164743236225480) box5375_15_gram4 box5375_15_gram5
private theorem box5375_15_gram3_checked : box5375_15_gram3.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box5375_15_gram3_run box5375_15_gram3_left_eq box5375_15_gram3_right_eq box5375_15_gram4_checked box5375_15_gram5_checked

def box5375_15_gram1 : Tree 12 := .split 19 0x603221303210326121303210326121303210326121303210326121303210326121303210a687 10 11 (-102375036665703) box5375_15_gram2 box5375_15_gram3
private theorem box5375_15_gram1_checked : box5375_15_gram1.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box5375_15_gram1_run box5375_15_gram1_left_eq box5375_15_gram1_right_eq box5375_15_gram2_checked box5375_15_gram3_checked

private def box5375_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram0_right.bind (run row5375Orientation.signs 8 0x3210603221303210326121303210326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5375_15_gram8_run0 : Option (Grid 12) := box5375_15_gram8_run0Rows.map Grid.ofRows
private theorem box5375_15_gram8_run0_eq : (box5375_15_gram0_right.bind (run row5375Orientation.signs 8 0x3210603221303210326121303210326121303210326121303210326121303210326121303210326121303210)) = box5375_15_gram8_run0 := by decide +kernel

private def box5375_15_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram8_run0.bind (run row5375Orientation.signs 8 0x32106032213032103261213032103261213032103261213032103261))).map Grid.toRows)
private def box5375_15_gram8_run8 : Option (Grid 12) := box5375_15_gram8_run8Rows.map Grid.ofRows
private theorem box5375_15_gram8_run8_eq : (box5375_15_gram8_run0.bind (run row5375Orientation.signs 8 0x32106032213032103261213032103261213032103261213032103261)) = box5375_15_gram8_run8 := by decide +kernel

private def box5375_15_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram8_run8.bind (run row5375Orientation.signs 6 0x321060322130321032612130))).map Grid.toRows)
private def box5375_15_gram8_run16 : Option (Grid 12) := box5375_15_gram8_run16Rows.map Grid.ofRows
private theorem box5375_15_gram8_run16_eq : (box5375_15_gram8_run8.bind (run row5375Orientation.signs 6 0x321060322130321032612130)) = box5375_15_gram8_run16 := by decide +kernel

private theorem box5375_15_gram8_run : box5375_15_gram0_right.bind (run row5375Orientation.signs 22 0x3210603221303210326121303210326121303210326121303210326121303210326121303210326121303210) = box5375_15_gram8_run16 :=
  run_from_eq row5375Orientation.signs 8 14 0x3210603221303210326121303210326121303210326121303210326121303210326121303210326121303210 box5375_15_gram8_run0_eq (run_from_eq row5375Orientation.signs 8 6 0x32106032213032103261213032103261213032103261213032103261 box5375_15_gram8_run8_eq (box5375_15_gram8_run16_eq))

private def box5375_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram8_run16 0 0 10 11 (-102375036665703) false).map Grid.toRows)
private def box5375_15_gram8_left : Option (Grid 12) := box5375_15_gram8_leftRows.map Grid.ofRows
private theorem box5375_15_gram8_left_eq : splitChild? row5375Orientation.signs box5375_15_gram8_run16 0 0 10 11 (-102375036665703) false = box5375_15_gram8_left := by decide +kernel

private def box5375_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram8_run16 0 0 10 11 (-102375036665703) true).map Grid.toRows)
private def box5375_15_gram8_right : Option (Grid 12) := box5375_15_gram8_rightRows.map Grid.ofRows
private theorem box5375_15_gram8_right_eq : splitChild? row5375Orientation.signs box5375_15_gram8_run16 0 0 10 11 (-102375036665703) true = box5375_15_gram8_right := by decide +kernel

private def box5375_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram8_left.bind (run row5375Orientation.signs 8 0xb165b18481535162615265b1652151b771b5b16581a4b154a154b15351424251427551848174b1545142425174a854a84275b18451848174a4b974a854a883a7ba9797a4a4b974a8a3b7ba8774b583b5a4b9b7a965b8b5a8b4a8))).map Grid.toRows)
private def box5375_15_gram9_run0 : Option (Grid 12) := box5375_15_gram9_run0Rows.map Grid.ofRows
private theorem box5375_15_gram9_run0_eq : (box5375_15_gram8_left.bind (run row5375Orientation.signs 8 0xb165b18481535162615265b1652151b771b5b16581a4b154a154b15351424251427551848174b1545142425174a854a84275b18451848174a4b974a854a883a7ba9797a4a4b974a8a3b7ba8774b583b5a4b9b7a965b8b5a8b4a8)) = box5375_15_gram9_run0 := by decide +kernel

private def box5375_15_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram9_run0.bind (run row5375Orientation.signs 8 0xb165b18481535162615265b1652151b771b5b16581a4b154a154b15351424251427551848174b1545142425174a854a84275b18451848174a4b974a854a883a7ba9797a4a4b974a8a3b7))).map Grid.toRows)
private def box5375_15_gram9_run8 : Option (Grid 12) := box5375_15_gram9_run8Rows.map Grid.ofRows
private theorem box5375_15_gram9_run8_eq : (box5375_15_gram9_run0.bind (run row5375Orientation.signs 8 0xb165b18481535162615265b1652151b771b5b16581a4b154a154b15351424251427551848174b1545142425174a854a84275b18451848174a4b974a854a883a7ba9797a4a4b974a8a3b7)) = box5375_15_gram9_run8 := by decide +kernel

private def box5375_15_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram9_run8.bind (run row5375Orientation.signs 8 0xb165b18481535162615265b1652151b771b5b16581a4b154a154b15351424251427551848174b1545142425174a854a84275b18451848174a4b9))).map Grid.toRows)
private def box5375_15_gram9_run16 : Option (Grid 12) := box5375_15_gram9_run16Rows.map Grid.ofRows
private theorem box5375_15_gram9_run16_eq : (box5375_15_gram9_run8.bind (run row5375Orientation.signs 8 0xb165b18481535162615265b1652151b771b5b16581a4b154a154b15351424251427551848174b1545142425174a854a84275b18451848174a4b9)) = box5375_15_gram9_run16 := by decide +kernel

private def box5375_15_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram9_run16.bind (run row5375Orientation.signs 8 0xb165b18481535162615265b1652151b771b5b16581a4b154a154b15351424251427551848174b1545142))).map Grid.toRows)
private def box5375_15_gram9_run24 : Option (Grid 12) := box5375_15_gram9_run24Rows.map Grid.ofRows
private theorem box5375_15_gram9_run24_eq : (box5375_15_gram9_run16.bind (run row5375Orientation.signs 8 0xb165b18481535162615265b1652151b771b5b16581a4b154a154b15351424251427551848174b1545142)) = box5375_15_gram9_run24 := by decide +kernel

private def box5375_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram9_run24.bind (run row5375Orientation.signs 8 0xb165b18481535162615265b1652151b771b5b16581a4b154a154))).map Grid.toRows)
private def box5375_15_gram9_run32 : Option (Grid 12) := box5375_15_gram9_run32Rows.map Grid.ofRows
private theorem box5375_15_gram9_run32_eq : (box5375_15_gram9_run24.bind (run row5375Orientation.signs 8 0xb165b18481535162615265b1652151b771b5b16581a4b154a154)) = box5375_15_gram9_run32 := by decide +kernel

private def box5375_15_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram9_run32.bind (run row5375Orientation.signs 5 0xb165b184815351626152))).map Grid.toRows)
private def box5375_15_gram9_run40 : Option (Grid 12) := box5375_15_gram9_run40Rows.map Grid.ofRows
private theorem box5375_15_gram9_run40_eq : (box5375_15_gram9_run32.bind (run row5375Orientation.signs 5 0xb165b184815351626152)) = box5375_15_gram9_run40 := by decide +kernel

private theorem box5375_15_gram9_run : box5375_15_gram8_left.bind (run row5375Orientation.signs 45 0xb165b18481535162615265b1652151b771b5b16581a4b154a154b15351424251427551848174b1545142425174a854a84275b18451848174a4b974a854a883a7ba9797a4a4b974a8a3b7ba8774b583b5a4b9b7a965b8b5a8b4a8) = box5375_15_gram9_run40 :=
  run_from_eq row5375Orientation.signs 8 37 0xb165b18481535162615265b1652151b771b5b16581a4b154a154b15351424251427551848174b1545142425174a854a84275b18451848174a4b974a854a883a7ba9797a4a4b974a8a3b7ba8774b583b5a4b9b7a965b8b5a8b4a8 box5375_15_gram9_run0_eq (run_from_eq row5375Orientation.signs 8 29 0xb165b18481535162615265b1652151b771b5b16581a4b154a154b15351424251427551848174b1545142425174a854a84275b18451848174a4b974a854a883a7ba9797a4a4b974a8a3b7 box5375_15_gram9_run8_eq (run_from_eq row5375Orientation.signs 8 21 0xb165b18481535162615265b1652151b771b5b16581a4b154a154b15351424251427551848174b1545142425174a854a84275b18451848174a4b9 box5375_15_gram9_run16_eq (run_from_eq row5375Orientation.signs 8 13 0xb165b18481535162615265b1652151b771b5b16581a4b154a154b15351424251427551848174b1545142 box5375_15_gram9_run24_eq (run_from_eq row5375Orientation.signs 8 5 0xb165b18481535162615265b1652151b771b5b16581a4b154a154 box5375_15_gram9_run32_eq (box5375_15_gram9_run40_eq)))))

def box5375_15_gram9 : Tree 12 := .close 45 0xb165b18481535162615265b1652151b771b5b16581a4b154a154b15351424251427551848174b1545142425174a854a84275b18451848174a4b974a854a883a7ba9797a4a4b974a8a3b7ba8774b583b5a4b9b7a965b8b5a8b4a8
private theorem box5375_15_gram9_checked : box5375_15_gram9.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box5375_15_gram9_run (by decide +kernel)

private theorem box5375_15_gram10_run : box5375_15_gram8_right.bind (run row5375Orientation.signs 0 0x0) = box5375_15_gram8_right :=
  run_from_zero row5375Orientation.signs 0 box5375_15_gram8_right

private def box5375_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram8_right 0 0 6 8 (-74831993377562) false).map Grid.toRows)
private def box5375_15_gram10_left : Option (Grid 12) := box5375_15_gram10_leftRows.map Grid.ofRows
private theorem box5375_15_gram10_left_eq : splitChild? row5375Orientation.signs box5375_15_gram8_right 0 0 6 8 (-74831993377562) false = box5375_15_gram10_left := by decide +kernel

private def box5375_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram8_right 0 0 6 8 (-74831993377562) true).map Grid.toRows)
private def box5375_15_gram10_right : Option (Grid 12) := box5375_15_gram10_rightRows.map Grid.ofRows
private theorem box5375_15_gram10_right_eq : splitChild? row5375Orientation.signs box5375_15_gram8_right 0 0 6 8 (-74831993377562) true = box5375_15_gram10_right := by decide +kernel

private def box5375_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram10_left.bind (run row5375Orientation.signs 2 0x65a8a687))).map Grid.toRows)
private def box5375_15_gram11_run0 : Option (Grid 12) := box5375_15_gram11_run0Rows.map Grid.ofRows
private theorem box5375_15_gram11_run0_eq : (box5375_15_gram10_left.bind (run row5375Orientation.signs 2 0x65a8a687)) = box5375_15_gram11_run0 := by decide +kernel

private theorem box5375_15_gram11_run : box5375_15_gram10_left.bind (run row5375Orientation.signs 2 0x65a8a687) = box5375_15_gram11_run0 :=
  box5375_15_gram11_run0_eq

private def box5375_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram11_run0 0 0 10 11 (-66125704309653) false).map Grid.toRows)
private def box5375_15_gram11_left : Option (Grid 12) := box5375_15_gram11_leftRows.map Grid.ofRows
private theorem box5375_15_gram11_left_eq : splitChild? row5375Orientation.signs box5375_15_gram11_run0 0 0 10 11 (-66125704309653) false = box5375_15_gram11_left := by decide +kernel

private def box5375_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram11_run0 0 0 10 11 (-66125704309653) true).map Grid.toRows)
private def box5375_15_gram11_right : Option (Grid 12) := box5375_15_gram11_rightRows.map Grid.ofRows
private theorem box5375_15_gram11_right_eq : splitChild? row5375Orientation.signs box5375_15_gram11_run0 0 0 10 11 (-66125704309653) true = box5375_15_gram11_right := by decide +kernel

private def box5375_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram11_left.bind (run row5375Orientation.signs 8 0x74b5a6855162506265b8b5a8b5a7a4b9b7a8b4a8))).map Grid.toRows)
private def box5375_15_gram12_run0 : Option (Grid 12) := box5375_15_gram12_run0Rows.map Grid.ofRows
private theorem box5375_15_gram12_run0_eq : (box5375_15_gram11_left.bind (run row5375Orientation.signs 8 0x74b5a6855162506265b8b5a8b5a7a4b9b7a8b4a8)) = box5375_15_gram12_run0 := by decide +kernel

private def box5375_15_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram12_run0.bind (run row5375Orientation.signs 2 0x74b5a685))).map Grid.toRows)
private def box5375_15_gram12_run8 : Option (Grid 12) := box5375_15_gram12_run8Rows.map Grid.ofRows
private theorem box5375_15_gram12_run8_eq : (box5375_15_gram12_run0.bind (run row5375Orientation.signs 2 0x74b5a685)) = box5375_15_gram12_run8 := by decide +kernel

private theorem box5375_15_gram12_run : box5375_15_gram11_left.bind (run row5375Orientation.signs 10 0x74b5a6855162506265b8b5a8b5a7a4b9b7a8b4a8) = box5375_15_gram12_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0x74b5a6855162506265b8b5a8b5a7a4b9b7a8b4a8 box5375_15_gram12_run0_eq (box5375_15_gram12_run8_eq)

private def box5375_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram12_run8 0 0 6 8 (-97309804089542) false).map Grid.toRows)
private def box5375_15_gram12_left : Option (Grid 12) := box5375_15_gram12_leftRows.map Grid.ofRows
private theorem box5375_15_gram12_left_eq : splitChild? row5375Orientation.signs box5375_15_gram12_run8 0 0 6 8 (-97309804089542) false = box5375_15_gram12_left := by decide +kernel

private def box5375_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram12_run8 0 0 6 8 (-97309804089542) true).map Grid.toRows)
private def box5375_15_gram12_right : Option (Grid 12) := box5375_15_gram12_rightRows.map Grid.ofRows
private theorem box5375_15_gram12_right_eq : splitChild? row5375Orientation.signs box5375_15_gram12_run8 0 0 6 8 (-97309804089542) true = box5375_15_gram12_right := by decide +kernel

private def box5375_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram12_left.bind (run row5375Orientation.signs 8 0x50646473504360724031431076a840755062a6b865b864b865a8a687))).map Grid.toRows)
private def box5375_15_gram13_run0 : Option (Grid 12) := box5375_15_gram13_run0Rows.map Grid.ofRows
private theorem box5375_15_gram13_run0_eq : (box5375_15_gram12_left.bind (run row5375Orientation.signs 8 0x50646473504360724031431076a840755062a6b865b864b865a8a687)) = box5375_15_gram13_run0 := by decide +kernel

private def box5375_15_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram13_run0.bind (run row5375Orientation.signs 6 0x506464735043607240314310))).map Grid.toRows)
private def box5375_15_gram13_run8 : Option (Grid 12) := box5375_15_gram13_run8Rows.map Grid.ofRows
private theorem box5375_15_gram13_run8_eq : (box5375_15_gram13_run0.bind (run row5375Orientation.signs 6 0x506464735043607240314310)) = box5375_15_gram13_run8 := by decide +kernel

private theorem box5375_15_gram13_run : box5375_15_gram12_left.bind (run row5375Orientation.signs 14 0x50646473504360724031431076a840755062a6b865b864b865a8a687) = box5375_15_gram13_run8 :=
  run_from_eq row5375Orientation.signs 8 6 0x50646473504360724031431076a840755062a6b865b864b865a8a687 box5375_15_gram13_run0_eq (box5375_15_gram13_run8_eq)

def box5375_15_gram13 : Tree 12 := .close 14 0x50646473504360724031431076a840755062a6b865b864b865a8a687
private theorem box5375_15_gram13_checked : box5375_15_gram13.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box5375_15_gram13_run (by decide +kernel)

private def box5375_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram12_right.bind (run row5375Orientation.signs 3 0x64a8a6b864b8))).map Grid.toRows)
private def box5375_15_gram14_run0 : Option (Grid 12) := box5375_15_gram14_run0Rows.map Grid.ofRows
private theorem box5375_15_gram14_run0_eq : (box5375_15_gram12_right.bind (run row5375Orientation.signs 3 0x64a8a6b864b8)) = box5375_15_gram14_run0 := by decide +kernel

private theorem box5375_15_gram14_run : box5375_15_gram12_right.bind (run row5375Orientation.signs 3 0x64a8a6b864b8) = box5375_15_gram14_run0 :=
  box5375_15_gram14_run0_eq

private def box5375_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram14_run0 0 0 10 11 (-84250370487678) false).map Grid.toRows)
private def box5375_15_gram14_left : Option (Grid 12) := box5375_15_gram14_leftRows.map Grid.ofRows
private theorem box5375_15_gram14_left_eq : splitChild? row5375Orientation.signs box5375_15_gram14_run0 0 0 10 11 (-84250370487678) false = box5375_15_gram14_left := by decide +kernel

private def box5375_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram14_run0 0 0 10 11 (-84250370487678) true).map Grid.toRows)
private def box5375_15_gram14_right : Option (Grid 12) := box5375_15_gram14_rightRows.map Grid.ofRows
private theorem box5375_15_gram14_right_eq : splitChild? row5375Orientation.signs box5375_15_gram14_run0 0 0 10 11 (-84250370487678) true = box5375_15_gram14_right := by decide +kernel

private def box5375_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram14_left.bind (run row5375Orientation.signs 8 0x81748164647343517641431064b8b4a874a881a671a64065a164a154a173716374baa4b9a6b865b864b8b7a876a8b5a8b4a8a3b7))).map Grid.toRows)
private def box5375_15_gram15_run0 : Option (Grid 12) := box5375_15_gram15_run0Rows.map Grid.ofRows
private theorem box5375_15_gram15_run0_eq : (box5375_15_gram14_left.bind (run row5375Orientation.signs 8 0x81748164647343517641431064b8b4a874a881a671a64065a164a154a173716374baa4b9a6b865b864b8b7a876a8b5a8b4a8a3b7)) = box5375_15_gram15_run0 := by decide +kernel

private def box5375_15_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram15_run0.bind (run row5375Orientation.signs 8 0x81748164647343517641431064b8b4a874a881a671a64065a164a154a173716374baa4b9))).map Grid.toRows)
private def box5375_15_gram15_run8 : Option (Grid 12) := box5375_15_gram15_run8Rows.map Grid.ofRows
private theorem box5375_15_gram15_run8_eq : (box5375_15_gram15_run0.bind (run row5375Orientation.signs 8 0x81748164647343517641431064b8b4a874a881a671a64065a164a154a173716374baa4b9)) = box5375_15_gram15_run8 := by decide +kernel

private def box5375_15_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram15_run8.bind (run row5375Orientation.signs 8 0x81748164647343517641431064b8b4a874a881a6))).map Grid.toRows)
private def box5375_15_gram15_run16 : Option (Grid 12) := box5375_15_gram15_run16Rows.map Grid.ofRows
private theorem box5375_15_gram15_run16_eq : (box5375_15_gram15_run8.bind (run row5375Orientation.signs 8 0x81748164647343517641431064b8b4a874a881a6)) = box5375_15_gram15_run16 := by decide +kernel

private def box5375_15_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram15_run16.bind (run row5375Orientation.signs 2 0x81748164))).map Grid.toRows)
private def box5375_15_gram15_run24 : Option (Grid 12) := box5375_15_gram15_run24Rows.map Grid.ofRows
private theorem box5375_15_gram15_run24_eq : (box5375_15_gram15_run16.bind (run row5375Orientation.signs 2 0x81748164)) = box5375_15_gram15_run24 := by decide +kernel

private theorem box5375_15_gram15_run : box5375_15_gram14_left.bind (run row5375Orientation.signs 26 0x81748164647343517641431064b8b4a874a881a671a64065a164a154a173716374baa4b9a6b865b864b8b7a876a8b5a8b4a8a3b7) = box5375_15_gram15_run24 :=
  run_from_eq row5375Orientation.signs 8 18 0x81748164647343517641431064b8b4a874a881a671a64065a164a154a173716374baa4b9a6b865b864b8b7a876a8b5a8b4a8a3b7 box5375_15_gram15_run0_eq (run_from_eq row5375Orientation.signs 8 10 0x81748164647343517641431064b8b4a874a881a671a64065a164a154a173716374baa4b9 box5375_15_gram15_run8_eq (run_from_eq row5375Orientation.signs 8 2 0x81748164647343517641431064b8b4a874a881a6 box5375_15_gram15_run16_eq (box5375_15_gram15_run24_eq)))

def box5375_15_gram15 : Tree 12 := .close 26 0x81748164647343517641431064b8b4a874a881a671a64065a164a154a173716374baa4b9a6b865b864b8b7a876a8b5a8b4a8a3b7
private theorem box5375_15_gram15_checked : box5375_15_gram15.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box5375_15_gram15_run (by decide +kernel)

private def box5375_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram14_right.bind (run row5375Orientation.signs 8 0x405242616451425150314031431042b861a851b75187b1a681a67196b286407582654065b184a164a15491548154a17371635162506297ba96ba76ba95baa6b865b854b8b7a8b5a8a3b7))).map Grid.toRows)
private def box5375_15_gram16_run0 : Option (Grid 12) := box5375_15_gram16_run0Rows.map Grid.ofRows
private theorem box5375_15_gram16_run0_eq : (box5375_15_gram14_right.bind (run row5375Orientation.signs 8 0x405242616451425150314031431042b861a851b75187b1a681a67196b286407582654065b184a164a15491548154a17371635162506297ba96ba76ba95baa6b865b854b8b7a8b5a8a3b7)) = box5375_15_gram16_run0 := by decide +kernel

private def box5375_15_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram16_run0.bind (run row5375Orientation.signs 8 0x405242616451425150314031431042b861a851b75187b1a681a67196b286407582654065b184a164a15491548154a17371635162506297ba96ba))).map Grid.toRows)
private def box5375_15_gram16_run8 : Option (Grid 12) := box5375_15_gram16_run8Rows.map Grid.ofRows
private theorem box5375_15_gram16_run8_eq : (box5375_15_gram16_run0.bind (run row5375Orientation.signs 8 0x405242616451425150314031431042b861a851b75187b1a681a67196b286407582654065b184a164a15491548154a17371635162506297ba96ba)) = box5375_15_gram16_run8 := by decide +kernel

private def box5375_15_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram16_run8.bind (run row5375Orientation.signs 8 0x405242616451425150314031431042b861a851b75187b1a681a67196b286407582654065b184a164a154))).map Grid.toRows)
private def box5375_15_gram16_run16 : Option (Grid 12) := box5375_15_gram16_run16Rows.map Grid.ofRows
private theorem box5375_15_gram16_run16_eq : (box5375_15_gram16_run8.bind (run row5375Orientation.signs 8 0x405242616451425150314031431042b861a851b75187b1a681a67196b286407582654065b184a164a154)) = box5375_15_gram16_run16 := by decide +kernel

private def box5375_15_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram16_run16.bind (run row5375Orientation.signs 8 0x405242616451425150314031431042b861a851b75187b1a681a6))).map Grid.toRows)
private def box5375_15_gram16_run24 : Option (Grid 12) := box5375_15_gram16_run24Rows.map Grid.ofRows
private theorem box5375_15_gram16_run24_eq : (box5375_15_gram16_run16.bind (run row5375Orientation.signs 8 0x405242616451425150314031431042b861a851b75187b1a681a6)) = box5375_15_gram16_run24 := by decide +kernel

private def box5375_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram16_run24.bind (run row5375Orientation.signs 5 0x40524261645142515031))).map Grid.toRows)
private def box5375_15_gram16_run32 : Option (Grid 12) := box5375_15_gram16_run32Rows.map Grid.ofRows
private theorem box5375_15_gram16_run32_eq : (box5375_15_gram16_run24.bind (run row5375Orientation.signs 5 0x40524261645142515031)) = box5375_15_gram16_run32 := by decide +kernel

private theorem box5375_15_gram16_run : box5375_15_gram14_right.bind (run row5375Orientation.signs 37 0x405242616451425150314031431042b861a851b75187b1a681a67196b286407582654065b184a164a15491548154a17371635162506297ba96ba76ba95baa6b865b854b8b7a8b5a8a3b7) = box5375_15_gram16_run32 :=
  run_from_eq row5375Orientation.signs 8 29 0x405242616451425150314031431042b861a851b75187b1a681a67196b286407582654065b184a164a15491548154a17371635162506297ba96ba76ba95baa6b865b854b8b7a8b5a8a3b7 box5375_15_gram16_run0_eq (run_from_eq row5375Orientation.signs 8 21 0x405242616451425150314031431042b861a851b75187b1a681a67196b286407582654065b184a164a15491548154a17371635162506297ba96ba box5375_15_gram16_run8_eq (run_from_eq row5375Orientation.signs 8 13 0x405242616451425150314031431042b861a851b75187b1a681a67196b286407582654065b184a164a154 box5375_15_gram16_run16_eq (run_from_eq row5375Orientation.signs 8 5 0x405242616451425150314031431042b861a851b75187b1a681a6 box5375_15_gram16_run24_eq (box5375_15_gram16_run32_eq))))

def box5375_15_gram16 : Tree 12 := .close 37 0x405242616451425150314031431042b861a851b75187b1a681a67196b286407582654065b184a164a15491548154a17371635162506297ba96ba76ba95baa6b865b854b8b7a8b5a8a3b7
private theorem box5375_15_gram16_checked : box5375_15_gram16.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box5375_15_gram16_run (by decide +kernel)

def box5375_15_gram14 : Tree 12 := .split 3 0x64a8a6b864b8 10 11 (-84250370487678) box5375_15_gram15 box5375_15_gram16
private theorem box5375_15_gram14_checked : box5375_15_gram14.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box5375_15_gram14_run box5375_15_gram14_left_eq box5375_15_gram14_right_eq box5375_15_gram15_checked box5375_15_gram16_checked

def box5375_15_gram12 : Tree 12 := .split 10 0x74b5a6855162506265b8b5a8b5a7a4b9b7a8b4a8 6 8 (-97309804089542) box5375_15_gram13 box5375_15_gram14
private theorem box5375_15_gram12_checked : box5375_15_gram12.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box5375_15_gram12_run box5375_15_gram12_left_eq box5375_15_gram12_right_eq box5375_15_gram13_checked box5375_15_gram14_checked

private def box5375_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram11_right.bind (run row5375Orientation.signs 8 0x53415130431040755062605265b8b5a8b5a7))).map Grid.toRows)
private def box5375_15_gram17_run0 : Option (Grid 12) := box5375_15_gram17_run0Rows.map Grid.ofRows
private theorem box5375_15_gram17_run0_eq : (box5375_15_gram11_right.bind (run row5375Orientation.signs 8 0x53415130431040755062605265b8b5a8b5a7)) = box5375_15_gram17_run0 := by decide +kernel

private def box5375_15_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram17_run0.bind (run row5375Orientation.signs 1 0x5341))).map Grid.toRows)
private def box5375_15_gram17_run8 : Option (Grid 12) := box5375_15_gram17_run8Rows.map Grid.ofRows
private theorem box5375_15_gram17_run8_eq : (box5375_15_gram17_run0.bind (run row5375Orientation.signs 1 0x5341)) = box5375_15_gram17_run8 := by decide +kernel

private theorem box5375_15_gram17_run : box5375_15_gram11_right.bind (run row5375Orientation.signs 9 0x53415130431040755062605265b8b5a8b5a7) = box5375_15_gram17_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0x53415130431040755062605265b8b5a8b5a7 box5375_15_gram17_run0_eq (box5375_15_gram17_run8_eq)

def box5375_15_gram17 : Tree 12 := .close 9 0x53415130431040755062605265b8b5a8b5a7
private theorem box5375_15_gram17_checked : box5375_15_gram17.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box5375_15_gram17_run (by decide +kernel)

def box5375_15_gram11 : Tree 12 := .split 2 0x65a8a687 10 11 (-66125704309653) box5375_15_gram12 box5375_15_gram17
private theorem box5375_15_gram11_checked : box5375_15_gram11.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box5375_15_gram11_run box5375_15_gram11_left_eq box5375_15_gram11_right_eq box5375_15_gram12_checked box5375_15_gram17_checked

private theorem box5375_15_gram18_run : box5375_15_gram10_right.bind (run row5375Orientation.signs 0 0x0) = box5375_15_gram10_right :=
  run_from_zero row5375Orientation.signs 0 box5375_15_gram10_right

private def box5375_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram10_right 0 0 10 11 (-66125704309653) false).map Grid.toRows)
private def box5375_15_gram18_left : Option (Grid 12) := box5375_15_gram18_leftRows.map Grid.ofRows
private theorem box5375_15_gram18_left_eq : splitChild? row5375Orientation.signs box5375_15_gram10_right 0 0 10 11 (-66125704309653) false = box5375_15_gram18_left := by decide +kernel

private def box5375_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram10_right 0 0 10 11 (-66125704309653) true).map Grid.toRows)
private def box5375_15_gram18_right : Option (Grid 12) := box5375_15_gram18_rightRows.map Grid.ofRows
private theorem box5375_15_gram18_right_eq : splitChild? row5375Orientation.signs box5375_15_gram10_right 0 0 10 11 (-66125704309653) true = box5375_15_gram18_right := by decide +kernel

private def box5375_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram18_left.bind (run row5375Orientation.signs 8 0x716376b383a7b5a8a3b783b7b5a7a4b9b7a8b4a8))).map Grid.toRows)
private def box5375_15_gram19_run0 : Option (Grid 12) := box5375_15_gram19_run0Rows.map Grid.ofRows
private theorem box5375_15_gram19_run0_eq : (box5375_15_gram18_left.bind (run row5375Orientation.signs 8 0x716376b383a7b5a8a3b783b7b5a7a4b9b7a8b4a8)) = box5375_15_gram19_run0 := by decide +kernel

private def box5375_15_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram19_run0.bind (run row5375Orientation.signs 2 0x716376b3))).map Grid.toRows)
private def box5375_15_gram19_run8 : Option (Grid 12) := box5375_15_gram19_run8Rows.map Grid.ofRows
private theorem box5375_15_gram19_run8_eq : (box5375_15_gram19_run0.bind (run row5375Orientation.signs 2 0x716376b3)) = box5375_15_gram19_run8 := by decide +kernel

private theorem box5375_15_gram19_run : box5375_15_gram18_left.bind (run row5375Orientation.signs 10 0x716376b383a7b5a8a3b783b7b5a7a4b9b7a8b4a8) = box5375_15_gram19_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0x716376b383a7b5a8a3b783b7b5a7a4b9b7a8b4a8 box5375_15_gram19_run0_eq (box5375_15_gram19_run8_eq)

private def box5375_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram19_run8 0 0 6 8 (-52354182665582) false).map Grid.toRows)
private def box5375_15_gram19_left : Option (Grid 12) := box5375_15_gram19_leftRows.map Grid.ofRows
private theorem box5375_15_gram19_left_eq : splitChild? row5375Orientation.signs box5375_15_gram19_run8 0 0 6 8 (-52354182665582) false = box5375_15_gram19_left := by decide +kernel

private def box5375_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram19_run8 0 0 6 8 (-52354182665582) true).map Grid.toRows)
private def box5375_15_gram19_right : Option (Grid 12) := box5375_15_gram19_rightRows.map Grid.ofRows
private theorem box5375_15_gram19_right_eq : splitChild? row5375Orientation.signs box5375_15_gram19_run8 0 0 6 8 (-52354182665582) true = box5375_15_gram19_right := by decide +kernel

private def box5375_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram19_left.bind (run row5375Orientation.signs 8 0x716376b3b37676b3b06276a896b7b286b3768261a6b8a685))).map Grid.toRows)
private def box5375_15_gram20_run0 : Option (Grid 12) := box5375_15_gram20_run0Rows.map Grid.ofRows
private theorem box5375_15_gram20_run0_eq : (box5375_15_gram19_left.bind (run row5375Orientation.signs 8 0x716376b3b37676b3b06276a896b7b286b3768261a6b8a685)) = box5375_15_gram20_run0 := by decide +kernel

private def box5375_15_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram20_run0.bind (run row5375Orientation.signs 4 0x716376b3b37676b3))).map Grid.toRows)
private def box5375_15_gram20_run8 : Option (Grid 12) := box5375_15_gram20_run8Rows.map Grid.ofRows
private theorem box5375_15_gram20_run8_eq : (box5375_15_gram20_run0.bind (run row5375Orientation.signs 4 0x716376b3b37676b3)) = box5375_15_gram20_run8 := by decide +kernel

private theorem box5375_15_gram20_run : box5375_15_gram19_left.bind (run row5375Orientation.signs 12 0x716376b3b37676b3b06276a896b7b286b3768261a6b8a685) = box5375_15_gram20_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0x716376b3b37676b3b06276a896b7b286b3768261a6b8a685 box5375_15_gram20_run0_eq (box5375_15_gram20_run8_eq)

private def box5375_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram20_run8 0 0 10 11 (-84250370487678) false).map Grid.toRows)
private def box5375_15_gram20_left : Option (Grid 12) := box5375_15_gram20_leftRows.map Grid.ofRows
private theorem box5375_15_gram20_left_eq : splitChild? row5375Orientation.signs box5375_15_gram20_run8 0 0 10 11 (-84250370487678) false = box5375_15_gram20_left := by decide +kernel

private def box5375_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram20_run8 0 0 10 11 (-84250370487678) true).map Grid.toRows)
private def box5375_15_gram20_right : Option (Grid 12) := box5375_15_gram20_rightRows.map Grid.ofRows
private theorem box5375_15_gram20_right_eq : splitChild? row5375Orientation.signs box5375_15_gram20_run8 0 0 10 11 (-84250370487678) true = box5375_15_gram20_right := by decide +kernel

private def box5375_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram20_left.bind (run row5375Orientation.signs 8 0xa164a1545162654164a8a186a6858174a1735163816265415120a4b964b8b4a874a854a8a3b750b7b37674b576858265a4b9a6b865b8b7a8b5a8b4a8))).map Grid.toRows)
private def box5375_15_gram21_run0 : Option (Grid 12) := box5375_15_gram21_run0Rows.map Grid.ofRows
private theorem box5375_15_gram21_run0_eq : (box5375_15_gram20_left.bind (run row5375Orientation.signs 8 0xa164a1545162654164a8a186a6858174a1735163816265415120a4b964b8b4a874a854a8a3b750b7b37674b576858265a4b9a6b865b8b7a8b5a8b4a8)) = box5375_15_gram21_run0 := by decide +kernel

private def box5375_15_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram21_run0.bind (run row5375Orientation.signs 8 0xa164a1545162654164a8a186a6858174a1735163816265415120a4b964b8b4a874a854a8a3b750b7b37674b5))).map Grid.toRows)
private def box5375_15_gram21_run8 : Option (Grid 12) := box5375_15_gram21_run8Rows.map Grid.ofRows
private theorem box5375_15_gram21_run8_eq : (box5375_15_gram21_run0.bind (run row5375Orientation.signs 8 0xa164a1545162654164a8a186a6858174a1735163816265415120a4b964b8b4a874a854a8a3b750b7b37674b5)) = box5375_15_gram21_run8 := by decide +kernel

private def box5375_15_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram21_run8.bind (run row5375Orientation.signs 8 0xa164a1545162654164a8a186a6858174a1735163816265415120a4b9))).map Grid.toRows)
private def box5375_15_gram21_run16 : Option (Grid 12) := box5375_15_gram21_run16Rows.map Grid.ofRows
private theorem box5375_15_gram21_run16_eq : (box5375_15_gram21_run8.bind (run row5375Orientation.signs 8 0xa164a1545162654164a8a186a6858174a1735163816265415120a4b9)) = box5375_15_gram21_run16 := by decide +kernel

private def box5375_15_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram21_run16.bind (run row5375Orientation.signs 6 0xa164a1545162654164a8a186))).map Grid.toRows)
private def box5375_15_gram21_run24 : Option (Grid 12) := box5375_15_gram21_run24Rows.map Grid.ofRows
private theorem box5375_15_gram21_run24_eq : (box5375_15_gram21_run16.bind (run row5375Orientation.signs 6 0xa164a1545162654164a8a186)) = box5375_15_gram21_run24 := by decide +kernel

private theorem box5375_15_gram21_run : box5375_15_gram20_left.bind (run row5375Orientation.signs 30 0xa164a1545162654164a8a186a6858174a1735163816265415120a4b964b8b4a874a854a8a3b750b7b37674b576858265a4b9a6b865b8b7a8b5a8b4a8) = box5375_15_gram21_run24 :=
  run_from_eq row5375Orientation.signs 8 22 0xa164a1545162654164a8a186a6858174a1735163816265415120a4b964b8b4a874a854a8a3b750b7b37674b576858265a4b9a6b865b8b7a8b5a8b4a8 box5375_15_gram21_run0_eq (run_from_eq row5375Orientation.signs 8 14 0xa164a1545162654164a8a186a6858174a1735163816265415120a4b964b8b4a874a854a8a3b750b7b37674b5 box5375_15_gram21_run8_eq (run_from_eq row5375Orientation.signs 8 6 0xa164a1545162654164a8a186a6858174a1735163816265415120a4b9 box5375_15_gram21_run16_eq (box5375_15_gram21_run24_eq)))

def box5375_15_gram21 : Tree 12 := .close 30 0xa164a1545162654164a8a186a6858174a1735163816265415120a4b964b8b4a874a854a8a3b750b7b37674b576858265a4b9a6b865b8b7a8b5a8b4a8
private theorem box5375_15_gram21_checked : box5375_15_gram21.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box5375_15_gram21_run (by decide +kernel)

private def box5375_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram20_right.bind (run row5375Orientation.signs 8 0x61baa1b9a1b7b197b1a67196a194b1849184a173816298ba76a8a3b782b5987597ba96ba95baa6b8b7a8b5a8))).map Grid.toRows)
private def box5375_15_gram22_run0 : Option (Grid 12) := box5375_15_gram22_run0Rows.map Grid.ofRows
private theorem box5375_15_gram22_run0_eq : (box5375_15_gram20_right.bind (run row5375Orientation.signs 8 0x61baa1b9a1b7b197b1a67196a194b1849184a173816298ba76a8a3b782b5987597ba96ba95baa6b8b7a8b5a8)) = box5375_15_gram22_run0 := by decide +kernel

private def box5375_15_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram22_run0.bind (run row5375Orientation.signs 8 0x61baa1b9a1b7b197b1a67196a194b1849184a173816298ba76a8a3b7))).map Grid.toRows)
private def box5375_15_gram22_run8 : Option (Grid 12) := box5375_15_gram22_run8Rows.map Grid.ofRows
private theorem box5375_15_gram22_run8_eq : (box5375_15_gram22_run0.bind (run row5375Orientation.signs 8 0x61baa1b9a1b7b197b1a67196a194b1849184a173816298ba76a8a3b7)) = box5375_15_gram22_run8 := by decide +kernel

private def box5375_15_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram22_run8.bind (run row5375Orientation.signs 6 0x61baa1b9a1b7b197b1a67196))).map Grid.toRows)
private def box5375_15_gram22_run16 : Option (Grid 12) := box5375_15_gram22_run16Rows.map Grid.ofRows
private theorem box5375_15_gram22_run16_eq : (box5375_15_gram22_run8.bind (run row5375Orientation.signs 6 0x61baa1b9a1b7b197b1a67196)) = box5375_15_gram22_run16 := by decide +kernel

private theorem box5375_15_gram22_run : box5375_15_gram20_right.bind (run row5375Orientation.signs 22 0x61baa1b9a1b7b197b1a67196a194b1849184a173816298ba76a8a3b782b5987597ba96ba95baa6b8b7a8b5a8) = box5375_15_gram22_run16 :=
  run_from_eq row5375Orientation.signs 8 14 0x61baa1b9a1b7b197b1a67196a194b1849184a173816298ba76a8a3b782b5987597ba96ba95baa6b8b7a8b5a8 box5375_15_gram22_run0_eq (run_from_eq row5375Orientation.signs 8 6 0x61baa1b9a1b7b197b1a67196a194b1849184a173816298ba76a8a3b7 box5375_15_gram22_run8_eq (box5375_15_gram22_run16_eq))

def box5375_15_gram22 : Tree 12 := .close 22 0x61baa1b9a1b7b197b1a67196a194b1849184a173816298ba76a8a3b782b5987597ba96ba95baa6b8b7a8b5a8
private theorem box5375_15_gram22_checked : box5375_15_gram22.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box5375_15_gram22_run (by decide +kernel)

def box5375_15_gram20 : Tree 12 := .split 12 0x716376b3b37676b3b06276a896b7b286b3768261a6b8a685 10 11 (-84250370487678) box5375_15_gram21 box5375_15_gram22
private theorem box5375_15_gram20_checked : box5375_15_gram20.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box5375_15_gram20_run box5375_15_gram20_left_eq box5375_15_gram20_right_eq box5375_15_gram21_checked box5375_15_gram22_checked

private def box5375_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram19_right.bind (run row5375Orientation.signs 8 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8a687b3a6a186a17640314310436576b37163403176a864a8a687a3875387b3a68365436576b3b072b06264a8a687a3875387b3a6b286836576b3a173a3875387b37664b576858365a6b865b864b8a685))).map Grid.toRows)
private def box5375_15_gram23_run0 : Option (Grid 12) := box5375_15_gram23_run0Rows.map Grid.ofRows
private theorem box5375_15_gram23_run0_eq : (box5375_15_gram19_right.bind (run row5375Orientation.signs 8 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8a687b3a6a186a17640314310436576b37163403176a864a8a687a3875387b3a68365436576b3b072b06264a8a687a3875387b3a6b286836576b3a173a3875387b37664b576858365a6b865b864b8a685)) = box5375_15_gram23_run0 := by decide +kernel

private def box5375_15_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram23_run0.bind (run row5375Orientation.signs 8 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8a687b3a6a186a17640314310436576b37163403176a864a8a687a3875387b3a68365436576b3b072b06264a8a687a3875387b3a6b286836576b3a173a3875387))).map Grid.toRows)
private def box5375_15_gram23_run8 : Option (Grid 12) := box5375_15_gram23_run8Rows.map Grid.ofRows
private theorem box5375_15_gram23_run8_eq : (box5375_15_gram23_run0.bind (run row5375Orientation.signs 8 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8a687b3a6a186a17640314310436576b37163403176a864a8a687a3875387b3a68365436576b3b072b06264a8a687a3875387b3a6b286836576b3a173a3875387)) = box5375_15_gram23_run8 := by decide +kernel

private def box5375_15_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram23_run8.bind (run row5375Orientation.signs 8 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8a687b3a6a186a17640314310436576b37163403176a864a8a687a3875387b3a68365436576b3b072b06264a8a687a387))).map Grid.toRows)
private def box5375_15_gram23_run16 : Option (Grid 12) := box5375_15_gram23_run16Rows.map Grid.ofRows
private theorem box5375_15_gram23_run16_eq : (box5375_15_gram23_run8.bind (run row5375Orientation.signs 8 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8a687b3a6a186a17640314310436576b37163403176a864a8a687a3875387b3a68365436576b3b072b06264a8a687a387)) = box5375_15_gram23_run16 := by decide +kernel

private def box5375_15_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram23_run16.bind (run row5375Orientation.signs 8 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8a687b3a6a186a17640314310436576b37163403176a864a8a687a3875387b3a6))).map Grid.toRows)
private def box5375_15_gram23_run24 : Option (Grid 12) := box5375_15_gram23_run24Rows.map Grid.ofRows
private theorem box5375_15_gram23_run24_eq : (box5375_15_gram23_run16.bind (run row5375Orientation.signs 8 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8a687b3a6a186a17640314310436576b37163403176a864a8a687a3875387b3a6)) = box5375_15_gram23_run24 := by decide +kernel

private def box5375_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram23_run24.bind (run row5375Orientation.signs 8 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8a687b3a6a186a17640314310436576b3))).map Grid.toRows)
private def box5375_15_gram23_run32 : Option (Grid 12) := box5375_15_gram23_run32Rows.map Grid.ofRows
private theorem box5375_15_gram23_run32_eq : (box5375_15_gram23_run24.bind (run row5375Orientation.signs 8 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8a687b3a6a186a17640314310436576b3)) = box5375_15_gram23_run32 := by decide +kernel

private def box5375_15_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram23_run32.bind (run row5375Orientation.signs 8 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8))).map Grid.toRows)
private def box5375_15_gram23_run40 : Option (Grid 12) := box5375_15_gram23_run40Rows.map Grid.ofRows
private theorem box5375_15_gram23_run40_eq : (box5375_15_gram23_run32.bind (run row5375Orientation.signs 8 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8)) = box5375_15_gram23_run40 := by decide +kernel

private def box5375_15_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram23_run40.bind (run row5375Orientation.signs 7 0x865454616451654154b864a8a687))).map Grid.toRows)
private def box5375_15_gram23_run48 : Option (Grid 12) := box5375_15_gram23_run48Rows.map Grid.ofRows
private theorem box5375_15_gram23_run48_eq : (box5375_15_gram23_run40.bind (run row5375Orientation.signs 7 0x865454616451654154b864a8a687)) = box5375_15_gram23_run48 := by decide +kernel

private theorem box5375_15_gram23_run : box5375_15_gram19_right.bind (run row5375Orientation.signs 55 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8a687b3a6a186a17640314310436576b37163403176a864a8a687a3875387b3a68365436576b3b072b06264a8a687a3875387b3a6b286836576b3a173a3875387b37664b576858365a6b865b864b8a685) = box5375_15_gram23_run48 :=
  run_from_eq row5375Orientation.signs 8 47 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8a687b3a6a186a17640314310436576b37163403176a864a8a687a3875387b3a68365436576b3b072b06264a8a687a3875387b3a6b286836576b3a173a3875387b37664b576858365a6b865b864b8a685 box5375_15_gram23_run0_eq (run_from_eq row5375Orientation.signs 8 39 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8a687b3a6a186a17640314310436576b37163403176a864a8a687a3875387b3a68365436576b3b072b06264a8a687a3875387b3a6b286836576b3a173a3875387 box5375_15_gram23_run8_eq (run_from_eq row5375Orientation.signs 8 31 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8a687b3a6a186a17640314310436576b37163403176a864a8a687a3875387b3a68365436576b3b072b06264a8a687a387 box5375_15_gram23_run16_eq (run_from_eq row5375Orientation.signs 8 23 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8a687b3a6a186a17640314310436576b37163403176a864a8a687a3875387b3a6 box5375_15_gram23_run24_eq (run_from_eq row5375Orientation.signs 8 15 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8a687b3a6a186a17640314310436576b3 box5375_15_gram23_run32_eq (run_from_eq row5375Orientation.signs 8 7 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8 box5375_15_gram23_run40_eq (box5375_15_gram23_run48_eq))))))

def box5375_15_gram23 : Tree 12 := .close 55 0x865454616451654154b864a8a68751a4a16476b36453b4706470431064a8a687b3a6a186a17640314310436576b37163403176a864a8a687a3875387b3a68365436576b3b072b06264a8a687a3875387b3a6b286836576b3a173a3875387b37664b576858365a6b865b864b8a685
private theorem box5375_15_gram23_checked : box5375_15_gram23.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box5375_15_gram23_run (by decide +kernel)

def box5375_15_gram19 : Tree 12 := .split 10 0x716376b383a7b5a8a3b783b7b5a7a4b9b7a8b4a8 6 8 (-52354182665582) box5375_15_gram20 box5375_15_gram23
private theorem box5375_15_gram19_checked : box5375_15_gram19.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box5375_15_gram19_run box5375_15_gram19_left_eq box5375_15_gram19_right_eq box5375_15_gram20_checked box5375_15_gram23_checked

private def box5375_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram18_right.bind (run row5375Orientation.signs 8 0x92a5a285a47554b882b5b49595bab7a8b5a8b5a7))).map Grid.toRows)
private def box5375_15_gram24_run0 : Option (Grid 12) := box5375_15_gram24_run0Rows.map Grid.ofRows
private theorem box5375_15_gram24_run0_eq : (box5375_15_gram18_right.bind (run row5375Orientation.signs 8 0x92a5a285a47554b882b5b49595bab7a8b5a8b5a7)) = box5375_15_gram24_run0 := by decide +kernel

private def box5375_15_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram24_run0.bind (run row5375Orientation.signs 2 0x92a5a285))).map Grid.toRows)
private def box5375_15_gram24_run8 : Option (Grid 12) := box5375_15_gram24_run8Rows.map Grid.ofRows
private theorem box5375_15_gram24_run8_eq : (box5375_15_gram24_run0.bind (run row5375Orientation.signs 2 0x92a5a285)) = box5375_15_gram24_run8 := by decide +kernel

private theorem box5375_15_gram24_run : box5375_15_gram18_right.bind (run row5375Orientation.signs 10 0x92a5a285a47554b882b5b49595bab7a8b5a8b5a7) = box5375_15_gram24_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0x92a5a285a47554b882b5b49595bab7a8b5a8b5a7 box5375_15_gram24_run0_eq (box5375_15_gram24_run8_eq)

private def box5375_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram24_run8 0 0 6 8 (-52354182665582) false).map Grid.toRows)
private def box5375_15_gram24_left : Option (Grid 12) := box5375_15_gram24_leftRows.map Grid.ofRows
private theorem box5375_15_gram24_left_eq : splitChild? row5375Orientation.signs box5375_15_gram24_run8 0 0 6 8 (-52354182665582) false = box5375_15_gram24_left := by decide +kernel

private def box5375_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram24_run8 0 0 6 8 (-52354182665582) true).map Grid.toRows)
private def box5375_15_gram24_right : Option (Grid 12) := box5375_15_gram24_rightRows.map Grid.ofRows
private theorem box5375_15_gram24_right_eq : splitChild? row5375Orientation.signs box5375_15_gram24_run8 0 0 6 8 (-52354182665582) true = box5375_15_gram24_right := by decide +kernel

private def box5375_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram24_left.bind (run row5375Orientation.signs 8 0xa185a164816451626452a4614251654151a9a186a120a075a0b7a285a0858075a15491545162b062806250628261a6b865b864b8a287b286a68581628261))).map Grid.toRows)
private def box5375_15_gram25_run0 : Option (Grid 12) := box5375_15_gram25_run0Rows.map Grid.ofRows
private theorem box5375_15_gram25_run0_eq : (box5375_15_gram24_left.bind (run row5375Orientation.signs 8 0xa185a164816451626452a4614251654151a9a186a120a075a0b7a285a0858075a15491545162b062806250628261a6b865b864b8a287b286a68581628261)) = box5375_15_gram25_run0 := by decide +kernel

private def box5375_15_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram25_run0.bind (run row5375Orientation.signs 8 0xa185a164816451626452a4614251654151a9a186a120a075a0b7a285a0858075a15491545162b062806250628261))).map Grid.toRows)
private def box5375_15_gram25_run8 : Option (Grid 12) := box5375_15_gram25_run8Rows.map Grid.ofRows
private theorem box5375_15_gram25_run8_eq : (box5375_15_gram25_run0.bind (run row5375Orientation.signs 8 0xa185a164816451626452a4614251654151a9a186a120a075a0b7a285a0858075a15491545162b062806250628261)) = box5375_15_gram25_run8 := by decide +kernel

private def box5375_15_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram25_run8.bind (run row5375Orientation.signs 8 0xa185a164816451626452a4614251654151a9a186a120a075a0b7a285a085))).map Grid.toRows)
private def box5375_15_gram25_run16 : Option (Grid 12) := box5375_15_gram25_run16Rows.map Grid.ofRows
private theorem box5375_15_gram25_run16_eq : (box5375_15_gram25_run8.bind (run row5375Orientation.signs 8 0xa185a164816451626452a4614251654151a9a186a120a075a0b7a285a085)) = box5375_15_gram25_run16 := by decide +kernel

private def box5375_15_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram25_run16.bind (run row5375Orientation.signs 7 0xa185a164816451626452a4614251))).map Grid.toRows)
private def box5375_15_gram25_run24 : Option (Grid 12) := box5375_15_gram25_run24Rows.map Grid.ofRows
private theorem box5375_15_gram25_run24_eq : (box5375_15_gram25_run16.bind (run row5375Orientation.signs 7 0xa185a164816451626452a4614251)) = box5375_15_gram25_run24 := by decide +kernel

private theorem box5375_15_gram25_run : box5375_15_gram24_left.bind (run row5375Orientation.signs 31 0xa185a164816451626452a4614251654151a9a186a120a075a0b7a285a0858075a15491545162b062806250628261a6b865b864b8a287b286a68581628261) = box5375_15_gram25_run24 :=
  run_from_eq row5375Orientation.signs 8 23 0xa185a164816451626452a4614251654151a9a186a120a075a0b7a285a0858075a15491545162b062806250628261a6b865b864b8a287b286a68581628261 box5375_15_gram25_run0_eq (run_from_eq row5375Orientation.signs 8 15 0xa185a164816451626452a4614251654151a9a186a120a075a0b7a285a0858075a15491545162b062806250628261 box5375_15_gram25_run8_eq (run_from_eq row5375Orientation.signs 8 7 0xa185a164816451626452a4614251654151a9a186a120a075a0b7a285a085 box5375_15_gram25_run16_eq (box5375_15_gram25_run24_eq)))

def box5375_15_gram25 : Tree 12 := .close 31 0xa185a164816451626452a4614251654151a9a186a120a075a0b7a285a0858075a15491545162b062806250628261a6b865b864b8a287b286a68581628261
private theorem box5375_15_gram25_checked : box5375_15_gram25.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box5375_15_gram25_run (by decide +kernel)

private def box5375_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram24_right.bind (run row5375Orientation.signs 8 0x76b3b37676b3b06276b865b8b286a685))).map Grid.toRows)
private def box5375_15_gram26_run0 : Option (Grid 12) := box5375_15_gram26_run0Rows.map Grid.ofRows
private theorem box5375_15_gram26_run0_eq : (box5375_15_gram24_right.bind (run row5375Orientation.signs 8 0x76b3b37676b3b06276b865b8b286a685)) = box5375_15_gram26_run0 := by decide +kernel

private theorem box5375_15_gram26_run : box5375_15_gram24_right.bind (run row5375Orientation.signs 8 0x76b3b37676b3b06276b865b8b286a685) = box5375_15_gram26_run0 :=
  box5375_15_gram26_run0_eq

private def box5375_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram26_run0 0 0 10 11 (-48001038131628) false).map Grid.toRows)
private def box5375_15_gram26_left : Option (Grid 12) := box5375_15_gram26_leftRows.map Grid.ofRows
private theorem box5375_15_gram26_left_eq : splitChild? row5375Orientation.signs box5375_15_gram26_run0 0 0 10 11 (-48001038131628) false = box5375_15_gram26_left := by decide +kernel

private def box5375_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_15_gram26_run0 0 0 10 11 (-48001038131628) true).map Grid.toRows)
private def box5375_15_gram26_right : Option (Grid 12) := box5375_15_gram26_rightRows.map Grid.ofRows
private theorem box5375_15_gram26_right_eq : splitChild? row5375Orientation.signs box5375_15_gram26_run0 0 0 10 11 (-48001038131628) true = box5375_15_gram26_right := by decide +kernel

private def box5375_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram26_left.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b796b7a3b7b3a651864295519476b3b162a6b7a3b792b7b3a6b286918676b38261a6b796b7a3b7b376b184918476b38162a120a0b7b37682b59875a063b07298ba97ba95baa6b876b865b8b7a8b5a8a3b7))).map Grid.toRows)
private def box5375_15_gram27_run0 : Option (Grid 12) := box5375_15_gram27_run0Rows.map Grid.ofRows
private theorem box5375_15_gram27_run0_eq : (box5375_15_gram26_left.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b796b7a3b7b3a651864295519476b3b162a6b7a3b792b7b3a6b286918676b38261a6b796b7a3b7b376b184918476b38162a120a0b7b37682b59875a063b07298ba97ba95baa6b876b865b8b7a8b5a8a3b7)) = box5375_15_gram27_run0 := by decide +kernel

private def box5375_15_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram27_run0.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b796b7a3b7b3a651864295519476b3b162a6b7a3b792b7b3a6b286918676b38261a6b796b7a3b7b376b184918476b38162a120a0b7b37682b59875a063b07298ba))).map Grid.toRows)
private def box5375_15_gram27_run8 : Option (Grid 12) := box5375_15_gram27_run8Rows.map Grid.ofRows
private theorem box5375_15_gram27_run8_eq : (box5375_15_gram27_run0.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b796b7a3b7b3a651864295519476b3b162a6b7a3b792b7b3a6b286918676b38261a6b796b7a3b7b376b184918476b38162a120a0b7b37682b59875a063b07298ba)) = box5375_15_gram27_run8 := by decide +kernel

private def box5375_15_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram27_run8.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b796b7a3b7b3a651864295519476b3b162a6b7a3b792b7b3a6b286918676b38261a6b796b7a3b7b376b184918476b38162))).map Grid.toRows)
private def box5375_15_gram27_run16 : Option (Grid 12) := box5375_15_gram27_run16Rows.map Grid.ofRows
private theorem box5375_15_gram27_run16_eq : (box5375_15_gram27_run8.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b796b7a3b7b3a651864295519476b3b162a6b7a3b792b7b3a6b286918676b38261a6b796b7a3b7b376b184918476b38162)) = box5375_15_gram27_run16 := by decide +kernel

private def box5375_15_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram27_run16.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b796b7a3b7b3a651864295519476b3b162a6b7a3b792b7b3a6b286918676b38261))).map Grid.toRows)
private def box5375_15_gram27_run24 : Option (Grid 12) := box5375_15_gram27_run24Rows.map Grid.ofRows
private theorem box5375_15_gram27_run24_eq : (box5375_15_gram27_run16.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b796b7a3b7b3a651864295519476b3b162a6b7a3b792b7b3a6b286918676b38261)) = box5375_15_gram27_run24 := by decide +kernel

private def box5375_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram27_run24.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b796b7a3b7b3a651864295519476b3b162))).map Grid.toRows)
private def box5375_15_gram27_run32 : Option (Grid 12) := box5375_15_gram27_run32Rows.map Grid.ofRows
private theorem box5375_15_gram27_run32_eq : (box5375_15_gram27_run24.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b796b7a3b7b3a651864295519476b3b162)) = box5375_15_gram27_run32 := by decide +kernel

private def box5375_15_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram27_run32.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b7))).map Grid.toRows)
private def box5375_15_gram27_run40 : Option (Grid 12) := box5375_15_gram27_run40Rows.map Grid.ofRows
private theorem box5375_15_gram27_run40_eq : (box5375_15_gram27_run32.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b7)) = box5375_15_gram27_run40 := by decide +kernel

private def box5375_15_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram27_run40.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7))).map Grid.toRows)
private def box5375_15_gram27_run48 : Option (Grid 12) := box5375_15_gram27_run48Rows.map Grid.ofRows
private theorem box5375_15_gram27_run48_eq : (box5375_15_gram27_run40.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7)) = box5375_15_gram27_run48 := by decide +kernel

private def box5375_15_gram27_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram27_run48.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297))).map Grid.toRows)
private def box5375_15_gram27_run56 : Option (Grid 12) := box5375_15_gram27_run56Rows.map Grid.ofRows
private theorem box5375_15_gram27_run56_eq : (box5375_15_gram27_run48.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297)) = box5375_15_gram27_run56 := by decide +kernel

private def box5375_15_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram27_run56.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b261))).map Grid.toRows)
private def box5375_15_gram27_run64 : Option (Grid 12) := box5375_15_gram27_run64Rows.map Grid.ofRows
private theorem box5375_15_gram27_run64_eq : (box5375_15_gram27_run56.bind (run row5375Orientation.signs 8 0x21b6b19491546154915365b251b2b261)) = box5375_15_gram27_run64 := by decide +kernel

private theorem box5375_15_gram27_run : box5375_15_gram26_left.bind (run row5375Orientation.signs 72 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b796b7a3b7b3a651864295519476b3b162a6b7a3b792b7b3a6b286918676b38261a6b796b7a3b7b376b184918476b38162a120a0b7b37682b59875a063b07298ba97ba95baa6b876b865b8b7a8b5a8a3b7) = box5375_15_gram27_run64 :=
  run_from_eq row5375Orientation.signs 8 64 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b796b7a3b7b3a651864295519476b3b162a6b7a3b792b7b3a6b286918676b38261a6b796b7a3b7b376b184918476b38162a120a0b7b37682b59875a063b07298ba97ba95baa6b876b865b8b7a8b5a8a3b7 box5375_15_gram27_run0_eq (run_from_eq row5375Orientation.signs 8 56 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b796b7a3b7b3a651864295519476b3b162a6b7a3b792b7b3a6b286918676b38261a6b796b7a3b7b376b184918476b38162a120a0b7b37682b59875a063b07298ba box5375_15_gram27_run8_eq (run_from_eq row5375Orientation.signs 8 48 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b796b7a3b7b3a651864295519476b3b162a6b7a3b792b7b3a6b286918676b38261a6b796b7a3b7b376b184918476b38162 box5375_15_gram27_run16_eq (run_from_eq row5375Orientation.signs 8 40 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b796b7a3b7b3a651864295519476b3b162a6b7a3b792b7b3a6b286918676b38261 box5375_15_gram27_run24_eq (run_from_eq row5375Orientation.signs 8 32 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b796b7a3b7b3a651864295519476b3b162 box5375_15_gram27_run32_eq (run_from_eq row5375Orientation.signs 8 24 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b7 box5375_15_gram27_run40_eq (run_from_eq row5375Orientation.signs 8 16 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7 box5375_15_gram27_run48_eq (run_from_eq row5375Orientation.signs 8 8 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297 box5375_15_gram27_run56_eq (box5375_15_gram27_run64_eq))))))))

def box5375_15_gram27 : Tree 12 := .close 72 0x21b6b19491546154915365b251b2b2616451b251213064b9b1a996b7a1b73297a186915476b3719251929321a6b793b7b3a69186925476b3645296514251a6b796b7a3b7b3a651864295519476b3b162a6b7a3b792b7b3a6b286918676b38261a6b796b7a3b7b376b184918476b38162a120a0b7b37682b59875a063b07298ba97ba95baa6b876b865b8b7a8b5a8a3b7
private theorem box5375_15_gram27_checked : box5375_15_gram27.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box5375_15_gram27_run (by decide +kernel)

private def box5375_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram26_right.bind (run row5375Orientation.signs 8 0xb763b352b2613261b2512130321021b6b254b16251424251b286518651a48261a1864285a194b18491848162a4b8a6b782b5b495a495987597ba95ba76b854b8b7a8b5a8))).map Grid.toRows)
private def box5375_15_gram28_run0 : Option (Grid 12) := box5375_15_gram28_run0Rows.map Grid.ofRows
private theorem box5375_15_gram28_run0_eq : (box5375_15_gram26_right.bind (run row5375Orientation.signs 8 0xb763b352b2613261b2512130321021b6b254b16251424251b286518651a48261a1864285a194b18491848162a4b8a6b782b5b495a495987597ba95ba76b854b8b7a8b5a8)) = box5375_15_gram28_run0 := by decide +kernel

private def box5375_15_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram28_run0.bind (run row5375Orientation.signs 8 0xb763b352b2613261b2512130321021b6b254b16251424251b286518651a48261a1864285a194b18491848162a4b8a6b782b5b495))).map Grid.toRows)
private def box5375_15_gram28_run8 : Option (Grid 12) := box5375_15_gram28_run8Rows.map Grid.ofRows
private theorem box5375_15_gram28_run8_eq : (box5375_15_gram28_run0.bind (run row5375Orientation.signs 8 0xb763b352b2613261b2512130321021b6b254b16251424251b286518651a48261a1864285a194b18491848162a4b8a6b782b5b495)) = box5375_15_gram28_run8 := by decide +kernel

private def box5375_15_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram28_run8.bind (run row5375Orientation.signs 8 0xb763b352b2613261b2512130321021b6b254b16251424251b286518651a48261a1864285))).map Grid.toRows)
private def box5375_15_gram28_run16 : Option (Grid 12) := box5375_15_gram28_run16Rows.map Grid.ofRows
private theorem box5375_15_gram28_run16_eq : (box5375_15_gram28_run8.bind (run row5375Orientation.signs 8 0xb763b352b2613261b2512130321021b6b254b16251424251b286518651a48261a1864285)) = box5375_15_gram28_run16 := by decide +kernel

private def box5375_15_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram28_run16.bind (run row5375Orientation.signs 8 0xb763b352b2613261b2512130321021b6b254b162))).map Grid.toRows)
private def box5375_15_gram28_run24 : Option (Grid 12) := box5375_15_gram28_run24Rows.map Grid.ofRows
private theorem box5375_15_gram28_run24_eq : (box5375_15_gram28_run16.bind (run row5375Orientation.signs 8 0xb763b352b2613261b2512130321021b6b254b162)) = box5375_15_gram28_run24 := by decide +kernel

private def box5375_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_15_gram28_run24.bind (run row5375Orientation.signs 2 0xb763b352))).map Grid.toRows)
private def box5375_15_gram28_run32 : Option (Grid 12) := box5375_15_gram28_run32Rows.map Grid.ofRows
private theorem box5375_15_gram28_run32_eq : (box5375_15_gram28_run24.bind (run row5375Orientation.signs 2 0xb763b352)) = box5375_15_gram28_run32 := by decide +kernel

private theorem box5375_15_gram28_run : box5375_15_gram26_right.bind (run row5375Orientation.signs 34 0xb763b352b2613261b2512130321021b6b254b16251424251b286518651a48261a1864285a194b18491848162a4b8a6b782b5b495a495987597ba95ba76b854b8b7a8b5a8) = box5375_15_gram28_run32 :=
  run_from_eq row5375Orientation.signs 8 26 0xb763b352b2613261b2512130321021b6b254b16251424251b286518651a48261a1864285a194b18491848162a4b8a6b782b5b495a495987597ba95ba76b854b8b7a8b5a8 box5375_15_gram28_run0_eq (run_from_eq row5375Orientation.signs 8 18 0xb763b352b2613261b2512130321021b6b254b16251424251b286518651a48261a1864285a194b18491848162a4b8a6b782b5b495 box5375_15_gram28_run8_eq (run_from_eq row5375Orientation.signs 8 10 0xb763b352b2613261b2512130321021b6b254b16251424251b286518651a48261a1864285 box5375_15_gram28_run16_eq (run_from_eq row5375Orientation.signs 8 2 0xb763b352b2613261b2512130321021b6b254b162 box5375_15_gram28_run24_eq (box5375_15_gram28_run32_eq))))

def box5375_15_gram28 : Tree 12 := .close 34 0xb763b352b2613261b2512130321021b6b254b16251424251b286518651a48261a1864285a194b18491848162a4b8a6b782b5b495a495987597ba95ba76b854b8b7a8b5a8
private theorem box5375_15_gram28_checked : box5375_15_gram28.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box5375_15_gram28_run (by decide +kernel)

def box5375_15_gram26 : Tree 12 := .split 8 0x76b3b37676b3b06276b865b8b286a685 10 11 (-48001038131628) box5375_15_gram27 box5375_15_gram28
private theorem box5375_15_gram26_checked : box5375_15_gram26.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box5375_15_gram26_run box5375_15_gram26_left_eq box5375_15_gram26_right_eq box5375_15_gram27_checked box5375_15_gram28_checked

def box5375_15_gram24 : Tree 12 := .split 10 0x92a5a285a47554b882b5b49595bab7a8b5a8b5a7 6 8 (-52354182665582) box5375_15_gram25 box5375_15_gram26
private theorem box5375_15_gram24_checked : box5375_15_gram24.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box5375_15_gram24_run box5375_15_gram24_left_eq box5375_15_gram24_right_eq box5375_15_gram25_checked box5375_15_gram26_checked

def box5375_15_gram18 : Tree 12 := .split 0 0x0 10 11 (-66125704309653) box5375_15_gram19 box5375_15_gram24
private theorem box5375_15_gram18_checked : box5375_15_gram18.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box5375_15_gram18_run box5375_15_gram18_left_eq box5375_15_gram18_right_eq box5375_15_gram19_checked box5375_15_gram24_checked

def box5375_15_gram10 : Tree 12 := .split 0 0x0 6 8 (-74831993377562) box5375_15_gram11 box5375_15_gram18
private theorem box5375_15_gram10_checked : box5375_15_gram10.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box5375_15_gram10_run box5375_15_gram10_left_eq box5375_15_gram10_right_eq box5375_15_gram11_checked box5375_15_gram18_checked

def box5375_15_gram8 : Tree 12 := .split 22 0x3210603221303210326121303210326121303210326121303210326121303210326121303210326121303210 10 11 (-102375036665703) box5375_15_gram9 box5375_15_gram10
private theorem box5375_15_gram8_checked : box5375_15_gram8.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box5375_15_gram8_run box5375_15_gram8_left_eq box5375_15_gram8_right_eq box5375_15_gram9_checked box5375_15_gram10_checked

def box5375_15_gram0 : Tree 12 := .split 12 0xb37676b332612130321074a8ba87b0735163326140315120 6 8 (-119787614801521) box5375_15_gram1 box5375_15_gram8
private theorem box5375_15_gram0_checked : box5375_15_gram0.checkToFrom row5375Orientation.signs (fun _ => false) box5375_15_start = true :=
  Tree.checkToFrom_split_eq box5375_15_gram0_run box5375_15_gram0_left_eq box5375_15_gram0_right_eq box5375_15_gram1_checked box5375_15_gram8_checked

def box5375_15 : CoherenceTree 12 := .box box5375_15_gram0

theorem box5375_15_checked : box5375_15.withAngles row5375Pattern row5375Orientation.signs row5375Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5375Pattern) (s := row5375Orientation.signs) (cuts := row5375Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box5375_15_gram0)
    box5375_15_start_eq box5375_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
