module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.Bounds

/-! # Gram checks for row 21995 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_4_gram2_run : box21995_4_gram1_left.bind (run row21995Orientation.signs 0 0x0) = box21995_4_gram1_left :=
  run_from_zero row21995Orientation.signs 0 box21995_4_gram1_left

private def box21995_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram1_left 0 0 0 5 (162541575793228) false).map Grid.toRows)
private def box21995_4_gram2_left : Option (Grid 12) := box21995_4_gram2_leftRows.map Grid.ofRows
private theorem box21995_4_gram2_left_eq : splitChild? row21995Orientation.signs box21995_4_gram1_left 0 0 0 5 (162541575793228) false = box21995_4_gram2_left := by decide +kernel

private def box21995_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram1_left 0 0 0 5 (162541575793228) true).map Grid.toRows)
private def box21995_4_gram2_right : Option (Grid 12) := box21995_4_gram2_rightRows.map Grid.ofRows
private theorem box21995_4_gram2_right_eq : splitChild? row21995Orientation.signs box21995_4_gram1_left 0 0 0 5 (162541575793228) true = box21995_4_gram2_right := by decide +kernel

private def box21995_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram2_left.bind (run row21995Orientation.signs 28 0x5031502121502130532032102153325153215021215021305320321050212150213032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box21995_4_gram3_run0 : Option (Grid 12) := box21995_4_gram3_run0Rows.map Grid.ofRows
private theorem box21995_4_gram3_run0_eq : (box21995_4_gram2_left.bind (run row21995Orientation.signs 28 0x5031502121502130532032102153325153215021215021305320321050212150213032105021215021303210502121502130321050212150)) = box21995_4_gram3_run0 := by decide +kernel

private theorem box21995_4_gram3_run : box21995_4_gram2_left.bind (run row21995Orientation.signs 28 0x5031502121502130532032102153325153215021215021305320321050212150213032105021215021303210502121502130321050212150) = box21995_4_gram3_run0 :=
  box21995_4_gram3_run0_eq

def box21995_4_gram3 : Tree 12 := .close 28 0x5031502121502130532032102153325153215021215021305320321050212150213032105021215021303210502121502130321050212150
private theorem box21995_4_gram3_checked : box21995_4_gram3.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram3_run (by decide +kernel)

private theorem box21995_4_gram4_run : box21995_4_gram2_right.bind (run row21995Orientation.signs 0 0x0) = box21995_4_gram2_right :=
  run_from_zero row21995Orientation.signs 0 box21995_4_gram2_right

private def box21995_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram2_right 0 0 1 11 (41371205271068) false).map Grid.toRows)
private def box21995_4_gram4_left : Option (Grid 12) := box21995_4_gram4_leftRows.map Grid.ofRows
private theorem box21995_4_gram4_left_eq : splitChild? row21995Orientation.signs box21995_4_gram2_right 0 0 1 11 (41371205271068) false = box21995_4_gram4_left := by decide +kernel

private def box21995_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram2_right 0 0 1 11 (41371205271068) true).map Grid.toRows)
private def box21995_4_gram4_right : Option (Grid 12) := box21995_4_gram4_rightRows.map Grid.ofRows
private theorem box21995_4_gram4_right_eq : splitChild? row21995Orientation.signs box21995_4_gram2_right 0 0 1 11 (41371205271068) true = box21995_4_gram4_right := by decide +kernel

private def box21995_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram4_left.bind (run row21995Orientation.signs 32 0x90a4a09440b1b481b06161b094a0b6909460b610b6a984a761a484b174b1b4a14051a690a1b4b052b4a154818451a05184a7b285a1b48253a8b1a5b185b174b1b4a1b781a1b8a8b7a1b581b571b554b1b781b751b251b051))).map Grid.toRows)
private def box21995_4_gram5_run0 : Option (Grid 12) := box21995_4_gram5_run0Rows.map Grid.ofRows
private theorem box21995_4_gram5_run0_eq : (box21995_4_gram4_left.bind (run row21995Orientation.signs 32 0x90a4a09440b1b481b06161b094a0b6909460b610b6a984a761a484b174b1b4a14051a690a1b4b052b4a154818451a05184a7b285a1b48253a8b1a5b185b174b1b4a1b781a1b8a8b7a1b581b571b554b1b781b751b251b051)) = box21995_4_gram5_run0 := by decide +kernel

private def box21995_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram5_run0.bind (run row21995Orientation.signs 12 0x90a4a09440b1b481b06161b094a0b6909460b610b6a984a7))).map Grid.toRows)
private def box21995_4_gram5_run32 : Option (Grid 12) := box21995_4_gram5_run32Rows.map Grid.ofRows
private theorem box21995_4_gram5_run32_eq : (box21995_4_gram5_run0.bind (run row21995Orientation.signs 12 0x90a4a09440b1b481b06161b094a0b6909460b610b6a984a7)) = box21995_4_gram5_run32 := by decide +kernel

private theorem box21995_4_gram5_run : box21995_4_gram4_left.bind (run row21995Orientation.signs 44 0x90a4a09440b1b481b06161b094a0b6909460b610b6a984a761a484b174b1b4a14051a690a1b4b052b4a154818451a05184a7b285a1b48253a8b1a5b185b174b1b4a1b781a1b8a8b7a1b581b571b554b1b781b751b251b051) = box21995_4_gram5_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0x90a4a09440b1b481b06161b094a0b6909460b610b6a984a761a484b174b1b4a14051a690a1b4b052b4a154818451a05184a7b285a1b48253a8b1a5b185b174b1b4a1b781a1b8a8b7a1b581b571b554b1b781b751b251b051 box21995_4_gram5_run0_eq (box21995_4_gram5_run32_eq)

def box21995_4_gram5 : Tree 12 := .close 44 0x90a4a09440b1b481b06161b094a0b6909460b610b6a984a761a484b174b1b4a14051a690a1b4b052b4a154818451a05184a7b285a1b48253a8b1a5b185b174b1b4a1b781a1b8a8b7a1b581b571b554b1b781b751b251b051
private theorem box21995_4_gram5_checked : box21995_4_gram5.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram5_run (by decide +kernel)

private theorem box21995_4_gram6_run : box21995_4_gram4_right.bind (run row21995Orientation.signs 0 0x0) = box21995_4_gram4_right :=
  run_from_zero row21995Orientation.signs 0 box21995_4_gram4_right

private def box21995_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram4_right 0 0 0 5 (184088319233202) false).map Grid.toRows)
private def box21995_4_gram6_left : Option (Grid 12) := box21995_4_gram6_leftRows.map Grid.ofRows
private theorem box21995_4_gram6_left_eq : splitChild? row21995Orientation.signs box21995_4_gram4_right 0 0 0 5 (184088319233202) false = box21995_4_gram6_left := by decide +kernel

private def box21995_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram4_right 0 0 0 5 (184088319233202) true).map Grid.toRows)
private def box21995_4_gram6_right : Option (Grid 12) := box21995_4_gram6_rightRows.map Grid.ofRows
private theorem box21995_4_gram6_right_eq : splitChild? row21995Orientation.signs box21995_4_gram4_right 0 0 0 5 (184088319233202) true = box21995_4_gram6_right := by decide +kernel

private def box21995_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram6_left.bind (run row21995Orientation.signs 24 0xb1a4b4909460a1b8a8b7b1a4b7814051a1b8a8b7a1b4715354b1b781b751b49071207385715370537032b05121505310))).map Grid.toRows)
private def box21995_4_gram7_run0 : Option (Grid 12) := box21995_4_gram7_run0Rows.map Grid.ofRows
private theorem box21995_4_gram7_run0_eq : (box21995_4_gram6_left.bind (run row21995Orientation.signs 24 0xb1a4b4909460a1b8a8b7b1a4b7814051a1b8a8b7a1b4715354b1b781b751b49071207385715370537032b05121505310)) = box21995_4_gram7_run0 := by decide +kernel

private theorem box21995_4_gram7_run : box21995_4_gram6_left.bind (run row21995Orientation.signs 24 0xb1a4b4909460a1b8a8b7b1a4b7814051a1b8a8b7a1b4715354b1b781b751b49071207385715370537032b05121505310) = box21995_4_gram7_run0 :=
  box21995_4_gram7_run0_eq

def box21995_4_gram7 : Tree 12 := .close 24 0xb1a4b4909460a1b8a8b7b1a4b7814051a1b8a8b7a1b4715354b1b781b751b49071207385715370537032b05121505310
private theorem box21995_4_gram7_checked : box21995_4_gram7.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram7_run (by decide +kernel)

private def box21995_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram6_right.bind (run row21995Orientation.signs 3 0x715373855310))).map Grid.toRows)
private def box21995_4_gram8_run0 : Option (Grid 12) := box21995_4_gram8_run0Rows.map Grid.ofRows
private theorem box21995_4_gram8_run0_eq : (box21995_4_gram6_right.bind (run row21995Orientation.signs 3 0x715373855310)) = box21995_4_gram8_run0 := by decide +kernel

private theorem box21995_4_gram8_run : box21995_4_gram6_right.bind (run row21995Orientation.signs 3 0x715373855310) = box21995_4_gram8_run0 :=
  box21995_4_gram8_run0_eq

private def box21995_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram8_run0 0 0 1 11 (53104337942647) false).map Grid.toRows)
private def box21995_4_gram8_left : Option (Grid 12) := box21995_4_gram8_leftRows.map Grid.ofRows
private theorem box21995_4_gram8_left_eq : splitChild? row21995Orientation.signs box21995_4_gram8_run0 0 0 1 11 (53104337942647) false = box21995_4_gram8_left := by decide +kernel

private def box21995_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram8_run0 0 0 1 11 (53104337942647) true).map Grid.toRows)
private def box21995_4_gram8_right : Option (Grid 12) := box21995_4_gram8_rightRows.map Grid.ofRows
private theorem box21995_4_gram8_right_eq : splitChild? row21995Orientation.signs box21995_4_gram8_run0 0 0 1 11 (53104337942647) true = box21995_4_gram8_right := by decide +kernel

private def box21995_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram8_left.bind (run row21995Orientation.signs 7 0xb1a4b490a1b8a8b7b781b751b051))).map Grid.toRows)
private def box21995_4_gram9_run0 : Option (Grid 12) := box21995_4_gram9_run0Rows.map Grid.ofRows
private theorem box21995_4_gram9_run0_eq : (box21995_4_gram8_left.bind (run row21995Orientation.signs 7 0xb1a4b490a1b8a8b7b781b751b051)) = box21995_4_gram9_run0 := by decide +kernel

private theorem box21995_4_gram9_run : box21995_4_gram8_left.bind (run row21995Orientation.signs 7 0xb1a4b490a1b8a8b7b781b751b051) = box21995_4_gram9_run0 :=
  box21995_4_gram9_run0_eq

def box21995_4_gram9 : Tree 12 := .close 7 0xb1a4b490a1b8a8b7b781b751b051
private theorem box21995_4_gram9_checked : box21995_4_gram9.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram9_run (by decide +kernel)

private def box21995_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram8_right.bind (run row21995Orientation.signs 16 0xb1a4b46040b1b4a1a1b4b4a1b460a1b8a8b7a1b4b781b690b490b720b251b051))).map Grid.toRows)
private def box21995_4_gram10_run0 : Option (Grid 12) := box21995_4_gram10_run0Rows.map Grid.ofRows
private theorem box21995_4_gram10_run0_eq : (box21995_4_gram8_right.bind (run row21995Orientation.signs 16 0xb1a4b46040b1b4a1a1b4b4a1b460a1b8a8b7a1b4b781b690b490b720b251b051)) = box21995_4_gram10_run0 := by decide +kernel

private theorem box21995_4_gram10_run : box21995_4_gram8_right.bind (run row21995Orientation.signs 16 0xb1a4b46040b1b4a1a1b4b4a1b460a1b8a8b7a1b4b781b690b490b720b251b051) = box21995_4_gram10_run0 :=
  box21995_4_gram10_run0_eq

def box21995_4_gram10 : Tree 12 := .close 16 0xb1a4b46040b1b4a1a1b4b4a1b460a1b8a8b7a1b4b781b690b490b720b251b051
private theorem box21995_4_gram10_checked : box21995_4_gram10.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram10_run (by decide +kernel)

def box21995_4_gram8 : Tree 12 := .split 3 0x715373855310 1 11 (53104337942647) box21995_4_gram9 box21995_4_gram10
private theorem box21995_4_gram8_checked : box21995_4_gram8.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram8_run box21995_4_gram8_left_eq box21995_4_gram8_right_eq box21995_4_gram9_checked box21995_4_gram10_checked

def box21995_4_gram6 : Tree 12 := .split 0 0x0 0 5 (184088319233202) box21995_4_gram7 box21995_4_gram8
private theorem box21995_4_gram6_checked : box21995_4_gram6.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram6_run box21995_4_gram6_left_eq box21995_4_gram6_right_eq box21995_4_gram7_checked box21995_4_gram8_checked

def box21995_4_gram4 : Tree 12 := .split 0 0x0 1 11 (41371205271068) box21995_4_gram5 box21995_4_gram6
private theorem box21995_4_gram4_checked : box21995_4_gram4.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram4_run box21995_4_gram4_left_eq box21995_4_gram4_right_eq box21995_4_gram5_checked box21995_4_gram6_checked

def box21995_4_gram2 : Tree 12 := .split 0 0x0 0 5 (162541575793228) box21995_4_gram3 box21995_4_gram4
theorem box21995_4_gram2_checked : box21995_4_gram2.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box21995_4_gram2_run box21995_4_gram2_left_eq box21995_4_gram2_right_eq box21995_4_gram3_checked box21995_4_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
