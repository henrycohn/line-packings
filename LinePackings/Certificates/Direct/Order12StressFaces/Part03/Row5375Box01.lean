module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5375 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5375_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5375Pattern row5375Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box5375_1_start : Option (Grid 12) := box5375_1_startRows.map Grid.ofRows
private theorem box5375_1_start_eq : (some (angleStart row5375Pattern row5375Cuts (204157319045446, 204526754952379))) = box5375_1_start := by decide +kernel

private def box5375_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_start.bind (run row5375Orientation.signs 8 0x32612130321032612130321032612130321032612130321074a8ba87b07351633261403121305120))).map Grid.toRows)
private def box5375_1_gram0_run0 : Option (Grid 12) := box5375_1_gram0_run0Rows.map Grid.ofRows
private theorem box5375_1_gram0_run0_eq : (box5375_1_start.bind (run row5375Orientation.signs 8 0x32612130321032612130321032612130321032612130321074a8ba87b07351633261403121305120)) = box5375_1_gram0_run0 := by decide +kernel

private def box5375_1_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram0_run0.bind (run row5375Orientation.signs 8 0x326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5375_1_gram0_run8 : Option (Grid 12) := box5375_1_gram0_run8Rows.map Grid.ofRows
private theorem box5375_1_gram0_run8_eq : (box5375_1_gram0_run0.bind (run row5375Orientation.signs 8 0x326121303210326121303210326121303210326121303210)) = box5375_1_gram0_run8 := by decide +kernel

private def box5375_1_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram0_run8.bind (run row5375Orientation.signs 4 0x3261213032103261))).map Grid.toRows)
private def box5375_1_gram0_run16 : Option (Grid 12) := box5375_1_gram0_run16Rows.map Grid.ofRows
private theorem box5375_1_gram0_run16_eq : (box5375_1_gram0_run8.bind (run row5375Orientation.signs 4 0x3261213032103261)) = box5375_1_gram0_run16 := by decide +kernel

private theorem box5375_1_gram0_run : box5375_1_start.bind (run row5375Orientation.signs 20 0x32612130321032612130321032612130321032612130321074a8ba87b07351633261403121305120) = box5375_1_gram0_run16 :=
  run_from_eq row5375Orientation.signs 8 12 0x32612130321032612130321032612130321032612130321074a8ba87b07351633261403121305120 box5375_1_gram0_run0_eq (run_from_eq row5375Orientation.signs 8 4 0x326121303210326121303210326121303210326121303210 box5375_1_gram0_run8_eq (box5375_1_gram0_run16_eq))

private def box5375_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_1_gram0_run16 0 0 6 8 (-109603744591010) false).map Grid.toRows)
private def box5375_1_gram0_left : Option (Grid 12) := box5375_1_gram0_leftRows.map Grid.ofRows
private theorem box5375_1_gram0_left_eq : splitChild? row5375Orientation.signs box5375_1_gram0_run16 0 0 6 8 (-109603744591010) false = box5375_1_gram0_left := by decide +kernel

private def box5375_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_1_gram0_run16 0 0 6 8 (-109603744591010) true).map Grid.toRows)
private def box5375_1_gram0_right : Option (Grid 12) := box5375_1_gram0_rightRows.map Grid.ofRows
private theorem box5375_1_gram0_right_eq : splitChild? row5375Orientation.signs box5375_1_gram0_run16 0 0 6 8 (-109603744591010) true = box5375_1_gram0_right := by decide +kernel

private def box5375_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram0_left.bind (run row5375Orientation.signs 8 0x65a7a687b0637620b37660327620321076b3603221303210))).map Grid.toRows)
private def box5375_1_gram1_run0 : Option (Grid 12) := box5375_1_gram1_run0Rows.map Grid.ofRows
private theorem box5375_1_gram1_run0_eq : (box5375_1_gram0_left.bind (run row5375Orientation.signs 8 0x65a7a687b0637620b37660327620321076b3603221303210)) = box5375_1_gram1_run0 := by decide +kernel

private def box5375_1_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram1_run0.bind (run row5375Orientation.signs 4 0x65a7a687b0637620))).map Grid.toRows)
private def box5375_1_gram1_run8 : Option (Grid 12) := box5375_1_gram1_run8Rows.map Grid.ofRows
private theorem box5375_1_gram1_run8_eq : (box5375_1_gram1_run0.bind (run row5375Orientation.signs 4 0x65a7a687b0637620)) = box5375_1_gram1_run8 := by decide +kernel

private theorem box5375_1_gram1_run : box5375_1_gram0_left.bind (run row5375Orientation.signs 12 0x65a7a687b0637620b37660327620321076b3603221303210) = box5375_1_gram1_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0x65a7a687b0637620b37660327620321076b3603221303210 box5375_1_gram1_run0_eq (box5375_1_gram1_run8_eq)

private def box5375_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_1_gram1_run8 0 0 10 11 (-104943803665683) false).map Grid.toRows)
private def box5375_1_gram1_left : Option (Grid 12) := box5375_1_gram1_leftRows.map Grid.ofRows
private theorem box5375_1_gram1_left_eq : splitChild? row5375Orientation.signs box5375_1_gram1_run8 0 0 10 11 (-104943803665683) false = box5375_1_gram1_left := by decide +kernel

private def box5375_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_1_gram1_run8 0 0 10 11 (-104943803665683) true).map Grid.toRows)
private def box5375_1_gram1_right : Option (Grid 12) := box5375_1_gram1_rightRows.map Grid.ofRows
private theorem box5375_1_gram1_right_eq : splitChild? row5375Orientation.signs box5375_1_gram1_run8 0 0 10 11 (-104943803665683) true = box5375_1_gram1_right := by decide +kernel

private def box5375_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram1_left.bind (run row5375Orientation.signs 8 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8))).map Grid.toRows)
private def box5375_1_gram2_run0 : Option (Grid 12) := box5375_1_gram2_run0Rows.map Grid.ofRows
private theorem box5375_1_gram2_run0_eq : (box5375_1_gram1_left.bind (run row5375Orientation.signs 8 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8)) = box5375_1_gram2_run0 := by decide +kernel

private def box5375_1_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram2_run0.bind (run row5375Orientation.signs 6 0x603232414210438742a54031))).map Grid.toRows)
private def box5375_1_gram2_run8 : Option (Grid 12) := box5375_1_gram2_run8Rows.map Grid.ofRows
private theorem box5375_1_gram2_run8_eq : (box5375_1_gram2_run0.bind (run row5375Orientation.signs 6 0x603232414210438742a54031)) = box5375_1_gram2_run8 := by decide +kernel

private theorem box5375_1_gram2_run : box5375_1_gram1_left.bind (run row5375Orientation.signs 14 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8) = box5375_1_gram2_run8 :=
  run_from_eq row5375Orientation.signs 8 6 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8 box5375_1_gram2_run0_eq (box5375_1_gram2_run8_eq)

def box5375_1_gram2 : Tree 12 := .close 14 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8
private theorem box5375_1_gram2_checked : box5375_1_gram2.checkToFrom row5375Orientation.signs (fun _ => false) box5375_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box5375_1_gram2_run (by decide +kernel)

private def box5375_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram1_right.bind (run row5375Orientation.signs 8 0x50a770a5a075a065a06360725062a6b865b8a3b786a765a7b3767685b570a6b765a776855062a6b865b8b5a7))).map Grid.toRows)
private def box5375_1_gram3_run0 : Option (Grid 12) := box5375_1_gram3_run0Rows.map Grid.ofRows
private theorem box5375_1_gram3_run0_eq : (box5375_1_gram1_right.bind (run row5375Orientation.signs 8 0x50a770a5a075a065a06360725062a6b865b8a3b786a765a7b3767685b570a6b765a776855062a6b865b8b5a7)) = box5375_1_gram3_run0 := by decide +kernel

private def box5375_1_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram3_run0.bind (run row5375Orientation.signs 8 0x50a770a5a075a065a06360725062a6b865b8a3b786a765a7b3767685))).map Grid.toRows)
private def box5375_1_gram3_run8 : Option (Grid 12) := box5375_1_gram3_run8Rows.map Grid.ofRows
private theorem box5375_1_gram3_run8_eq : (box5375_1_gram3_run0.bind (run row5375Orientation.signs 8 0x50a770a5a075a065a06360725062a6b865b8a3b786a765a7b3767685)) = box5375_1_gram3_run8 := by decide +kernel

private def box5375_1_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram3_run8.bind (run row5375Orientation.signs 6 0x50a770a5a075a065a0636072))).map Grid.toRows)
private def box5375_1_gram3_run16 : Option (Grid 12) := box5375_1_gram3_run16Rows.map Grid.ofRows
private theorem box5375_1_gram3_run16_eq : (box5375_1_gram3_run8.bind (run row5375Orientation.signs 6 0x50a770a5a075a065a0636072)) = box5375_1_gram3_run16 := by decide +kernel

private theorem box5375_1_gram3_run : box5375_1_gram1_right.bind (run row5375Orientation.signs 22 0x50a770a5a075a065a06360725062a6b865b8a3b786a765a7b3767685b570a6b765a776855062a6b865b8b5a7) = box5375_1_gram3_run16 :=
  run_from_eq row5375Orientation.signs 8 14 0x50a770a5a075a065a06360725062a6b865b8a3b786a765a7b3767685b570a6b765a776855062a6b865b8b5a7 box5375_1_gram3_run0_eq (run_from_eq row5375Orientation.signs 8 6 0x50a770a5a075a065a06360725062a6b865b8a3b786a765a7b3767685 box5375_1_gram3_run8_eq (box5375_1_gram3_run16_eq))

def box5375_1_gram3 : Tree 12 := .close 22 0x50a770a5a075a065a06360725062a6b865b8a3b786a765a7b3767685b570a6b765a776855062a6b865b8b5a7
private theorem box5375_1_gram3_checked : box5375_1_gram3.checkToFrom row5375Orientation.signs (fun _ => false) box5375_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box5375_1_gram3_run (by decide +kernel)

def box5375_1_gram1 : Tree 12 := .split 12 0x65a7a687b0637620b37660327620321076b3603221303210 10 11 (-104943803665683) box5375_1_gram2 box5375_1_gram3
private theorem box5375_1_gram1_checked : box5375_1_gram1.checkToFrom row5375Orientation.signs (fun _ => false) box5375_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box5375_1_gram1_run box5375_1_gram1_left_eq box5375_1_gram1_right_eq box5375_1_gram2_checked box5375_1_gram3_checked

private def box5375_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram0_right.bind (run row5375Orientation.signs 8 0x60322130321076b3b163657221303210326121303210b37632612130762032106032326121303210))).map Grid.toRows)
private def box5375_1_gram4_run0 : Option (Grid 12) := box5375_1_gram4_run0Rows.map Grid.ofRows
private theorem box5375_1_gram4_run0_eq : (box5375_1_gram0_right.bind (run row5375Orientation.signs 8 0x60322130321076b3b163657221303210326121303210b37632612130762032106032326121303210)) = box5375_1_gram4_run0 := by decide +kernel

private def box5375_1_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram4_run0.bind (run row5375Orientation.signs 8 0x60322130321076b3b163657221303210326121303210b376))).map Grid.toRows)
private def box5375_1_gram4_run8 : Option (Grid 12) := box5375_1_gram4_run8Rows.map Grid.ofRows
private theorem box5375_1_gram4_run8_eq : (box5375_1_gram4_run0.bind (run row5375Orientation.signs 8 0x60322130321076b3b163657221303210326121303210b376)) = box5375_1_gram4_run8 := by decide +kernel

private def box5375_1_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram4_run8.bind (run row5375Orientation.signs 4 0x60322130321076b3))).map Grid.toRows)
private def box5375_1_gram4_run16 : Option (Grid 12) := box5375_1_gram4_run16Rows.map Grid.ofRows
private theorem box5375_1_gram4_run16_eq : (box5375_1_gram4_run8.bind (run row5375Orientation.signs 4 0x60322130321076b3)) = box5375_1_gram4_run16 := by decide +kernel

private theorem box5375_1_gram4_run : box5375_1_gram0_right.bind (run row5375Orientation.signs 20 0x60322130321076b3b163657221303210326121303210b37632612130762032106032326121303210) = box5375_1_gram4_run16 :=
  run_from_eq row5375Orientation.signs 8 12 0x60322130321076b3b163657221303210326121303210b37632612130762032106032326121303210 box5375_1_gram4_run0_eq (run_from_eq row5375Orientation.signs 8 4 0x60322130321076b3b163657221303210326121303210b376 box5375_1_gram4_run8_eq (box5375_1_gram4_run16_eq))

private def box5375_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_1_gram4_run16 0 0 10 11 (-104943803665683) false).map Grid.toRows)
private def box5375_1_gram4_left : Option (Grid 12) := box5375_1_gram4_leftRows.map Grid.ofRows
private theorem box5375_1_gram4_left_eq : splitChild? row5375Orientation.signs box5375_1_gram4_run16 0 0 10 11 (-104943803665683) false = box5375_1_gram4_left := by decide +kernel

private def box5375_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_1_gram4_run16 0 0 10 11 (-104943803665683) true).map Grid.toRows)
private def box5375_1_gram4_right : Option (Grid 12) := box5375_1_gram4_rightRows.map Grid.ofRows
private theorem box5375_1_gram4_right_eq : splitChild? row5375Orientation.signs box5375_1_gram4_run16 0 0 10 11 (-104943803665683) true = box5375_1_gram4_right := by decide +kernel

private def box5375_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram4_left.bind (run row5375Orientation.signs 8 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8))).map Grid.toRows)
private def box5375_1_gram5_run0 : Option (Grid 12) := box5375_1_gram5_run0Rows.map Grid.ofRows
private theorem box5375_1_gram5_run0_eq : (box5375_1_gram4_left.bind (run row5375Orientation.signs 8 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8)) = box5375_1_gram5_run0 := by decide +kernel

private def box5375_1_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram5_run0.bind (run row5375Orientation.signs 6 0x603232414210438742a54031))).map Grid.toRows)
private def box5375_1_gram5_run8 : Option (Grid 12) := box5375_1_gram5_run8Rows.map Grid.ofRows
private theorem box5375_1_gram5_run8_eq : (box5375_1_gram5_run0.bind (run row5375Orientation.signs 6 0x603232414210438742a54031)) = box5375_1_gram5_run8 := by decide +kernel

private theorem box5375_1_gram5_run : box5375_1_gram4_left.bind (run row5375Orientation.signs 14 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8) = box5375_1_gram5_run8 :=
  run_from_eq row5375Orientation.signs 8 6 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8 box5375_1_gram5_run0_eq (box5375_1_gram5_run8_eq)

def box5375_1_gram5 : Tree 12 := .close 14 0x603232414210438742a5403174a854a843b574a5a4b9b4a9b5a8b4a8
private theorem box5375_1_gram5_checked : box5375_1_gram5.checkToFrom row5375Orientation.signs (fun _ => false) box5375_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box5375_1_gram5_run (by decide +kernel)

private theorem box5375_1_gram6_run : box5375_1_gram4_right.bind (run row5375Orientation.signs 0 0x0) = box5375_1_gram4_right :=
  run_from_zero row5375Orientation.signs 0 box5375_1_gram4_right

private def box5375_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_1_gram4_right 0 0 6 8 (-62142239410325) false).map Grid.toRows)
private def box5375_1_gram6_left : Option (Grid 12) := box5375_1_gram6_leftRows.map Grid.ofRows
private theorem box5375_1_gram6_left_eq : splitChild? row5375Orientation.signs box5375_1_gram4_right 0 0 6 8 (-62142239410325) false = box5375_1_gram6_left := by decide +kernel

private def box5375_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_1_gram4_right 0 0 6 8 (-62142239410325) true).map Grid.toRows)
private def box5375_1_gram6_right : Option (Grid 12) := box5375_1_gram6_rightRows.map Grid.ofRows
private theorem box5375_1_gram6_right_eq : splitChild? row5375Orientation.signs box5375_1_gram4_right 0 0 6 8 (-62142239410325) true = box5375_1_gram6_right := by decide +kernel

private theorem box5375_1_gram7_run : box5375_1_gram6_left.bind (run row5375Orientation.signs 0 0x0) = box5375_1_gram6_left :=
  run_from_zero row5375Orientation.signs 0 box5375_1_gram6_left

private def box5375_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_1_gram6_left 0 0 10 11 (-59812268947662) false).map Grid.toRows)
private def box5375_1_gram7_left : Option (Grid 12) := box5375_1_gram7_leftRows.map Grid.ofRows
private theorem box5375_1_gram7_left_eq : splitChild? row5375Orientation.signs box5375_1_gram6_left 0 0 10 11 (-59812268947662) false = box5375_1_gram7_left := by decide +kernel

private def box5375_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_1_gram6_left 0 0 10 11 (-59812268947662) true).map Grid.toRows)
private def box5375_1_gram7_right : Option (Grid 12) := box5375_1_gram7_rightRows.map Grid.ofRows
private theorem box5375_1_gram7_right_eq : splitChild? row5375Orientation.signs box5375_1_gram6_left 0 0 10 11 (-59812268947662) true = box5375_1_gram7_right := by decide +kernel

private def box5375_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram7_left.bind (run row5375Orientation.signs 8 0x8175718481748154745051305162506265b8b5a8b5a7))).map Grid.toRows)
private def box5375_1_gram8_run0 : Option (Grid 12) := box5375_1_gram8_run0Rows.map Grid.ofRows
private theorem box5375_1_gram8_run0_eq : (box5375_1_gram7_left.bind (run row5375Orientation.signs 8 0x8175718481748154745051305162506265b8b5a8b5a7)) = box5375_1_gram8_run0 := by decide +kernel

private def box5375_1_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram8_run0.bind (run row5375Orientation.signs 3 0x817571848174))).map Grid.toRows)
private def box5375_1_gram8_run8 : Option (Grid 12) := box5375_1_gram8_run8Rows.map Grid.ofRows
private theorem box5375_1_gram8_run8_eq : (box5375_1_gram8_run0.bind (run row5375Orientation.signs 3 0x817571848174)) = box5375_1_gram8_run8 := by decide +kernel

private theorem box5375_1_gram8_run : box5375_1_gram7_left.bind (run row5375Orientation.signs 11 0x8175718481748154745051305162506265b8b5a8b5a7) = box5375_1_gram8_run8 :=
  run_from_eq row5375Orientation.signs 8 3 0x8175718481748154745051305162506265b8b5a8b5a7 box5375_1_gram8_run0_eq (box5375_1_gram8_run8_eq)

def box5375_1_gram8 : Tree 12 := .close 11 0x8175718481748154745051305162506265b8b5a8b5a7
private theorem box5375_1_gram8_checked : box5375_1_gram8.checkToFrom row5375Orientation.signs (fun _ => false) box5375_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box5375_1_gram8_run (by decide +kernel)

private def box5375_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram7_right.bind (run row5375Orientation.signs 8 0x5310518781a6a6857153a172716251625062a6527652605265b8b5a8b5a7))).map Grid.toRows)
private def box5375_1_gram9_run0 : Option (Grid 12) := box5375_1_gram9_run0Rows.map Grid.ofRows
private theorem box5375_1_gram9_run0_eq : (box5375_1_gram7_right.bind (run row5375Orientation.signs 8 0x5310518781a6a6857153a172716251625062a6527652605265b8b5a8b5a7)) = box5375_1_gram9_run0 := by decide +kernel

private def box5375_1_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram9_run0.bind (run row5375Orientation.signs 7 0x5310518781a6a6857153a1727162))).map Grid.toRows)
private def box5375_1_gram9_run8 : Option (Grid 12) := box5375_1_gram9_run8Rows.map Grid.ofRows
private theorem box5375_1_gram9_run8_eq : (box5375_1_gram9_run0.bind (run row5375Orientation.signs 7 0x5310518781a6a6857153a1727162)) = box5375_1_gram9_run8 := by decide +kernel

private theorem box5375_1_gram9_run : box5375_1_gram7_right.bind (run row5375Orientation.signs 15 0x5310518781a6a6857153a172716251625062a6527652605265b8b5a8b5a7) = box5375_1_gram9_run8 :=
  run_from_eq row5375Orientation.signs 8 7 0x5310518781a6a6857153a172716251625062a6527652605265b8b5a8b5a7 box5375_1_gram9_run0_eq (box5375_1_gram9_run8_eq)

def box5375_1_gram9 : Tree 12 := .close 15 0x5310518781a6a6857153a172716251625062a6527652605265b8b5a8b5a7
private theorem box5375_1_gram9_checked : box5375_1_gram9.checkToFrom row5375Orientation.signs (fun _ => false) box5375_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box5375_1_gram9_run (by decide +kernel)

def box5375_1_gram7 : Tree 12 := .split 0 0x0 10 11 (-59812268947662) box5375_1_gram8 box5375_1_gram9
private theorem box5375_1_gram7_checked : box5375_1_gram7.checkToFrom row5375Orientation.signs (fun _ => false) box5375_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box5375_1_gram7_run box5375_1_gram7_left_eq box5375_1_gram7_right_eq box5375_1_gram8_checked box5375_1_gram9_checked

private def box5375_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram6_right.bind (run row5375Orientation.signs 1 0x8261))).map Grid.toRows)
private def box5375_1_gram10_run0 : Option (Grid 12) := box5375_1_gram10_run0Rows.map Grid.ofRows
private theorem box5375_1_gram10_run0_eq : (box5375_1_gram6_right.bind (run row5375Orientation.signs 1 0x8261)) = box5375_1_gram10_run0 := by decide +kernel

private theorem box5375_1_gram10_run : box5375_1_gram6_right.bind (run row5375Orientation.signs 1 0x8261) = box5375_1_gram10_run0 :=
  box5375_1_gram10_run0_eq

private def box5375_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_1_gram10_run0 0 0 10 11 (-59812268947662) false).map Grid.toRows)
private def box5375_1_gram10_left : Option (Grid 12) := box5375_1_gram10_leftRows.map Grid.ofRows
private theorem box5375_1_gram10_left_eq : splitChild? row5375Orientation.signs box5375_1_gram10_run0 0 0 10 11 (-59812268947662) false = box5375_1_gram10_left := by decide +kernel

private def box5375_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_1_gram10_run0 0 0 10 11 (-59812268947662) true).map Grid.toRows)
private def box5375_1_gram10_right : Option (Grid 12) := box5375_1_gram10_rightRows.map Grid.ofRows
private theorem box5375_1_gram10_right_eq : splitChild? row5375Orientation.signs box5375_1_gram10_run0 0 0 10 11 (-59812268947662) true = box5375_1_gram10_right := by decide +kernel

private def box5375_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram10_left.bind (run row5375Orientation.signs 8 0x816296b782b597bab7a8b5a8b4a8b5a7))).map Grid.toRows)
private def box5375_1_gram11_run0 : Option (Grid 12) := box5375_1_gram11_run0Rows.map Grid.ofRows
private theorem box5375_1_gram11_run0_eq : (box5375_1_gram10_left.bind (run row5375Orientation.signs 8 0x816296b782b597bab7a8b5a8b4a8b5a7)) = box5375_1_gram11_run0 := by decide +kernel

private theorem box5375_1_gram11_run : box5375_1_gram10_left.bind (run row5375Orientation.signs 8 0x816296b782b597bab7a8b5a8b4a8b5a7) = box5375_1_gram11_run0 :=
  box5375_1_gram11_run0_eq

private def box5375_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_1_gram11_run0 0 0 6 8 (-38411486819983) false).map Grid.toRows)
private def box5375_1_gram11_left : Option (Grid 12) := box5375_1_gram11_leftRows.map Grid.ofRows
private theorem box5375_1_gram11_left_eq : splitChild? row5375Orientation.signs box5375_1_gram11_run0 0 0 6 8 (-38411486819983) false = box5375_1_gram11_left := by decide +kernel

private def box5375_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_1_gram11_run0 0 0 6 8 (-38411486819983) true).map Grid.toRows)
private def box5375_1_gram11_right : Option (Grid 12) := box5375_1_gram11_rightRows.map Grid.ofRows
private theorem box5375_1_gram11_right_eq : splitChild? row5375Orientation.signs box5375_1_gram11_run0 0 0 6 8 (-38411486819983) true = box5375_1_gram11_right := by decide +kernel

private def box5375_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram11_left.bind (run row5375Orientation.signs 8 0x632121306120321032b721b6b376b1842173816271b0b4707620728582656582b072b162b062826165b8b2857285b18481628261))).map Grid.toRows)
private def box5375_1_gram12_run0 : Option (Grid 12) := box5375_1_gram12_run0Rows.map Grid.ofRows
private theorem box5375_1_gram12_run0_eq : (box5375_1_gram11_left.bind (run row5375Orientation.signs 8 0x632121306120321032b721b6b376b1842173816271b0b4707620728582656582b072b162b062826165b8b2857285b18481628261)) = box5375_1_gram12_run0 := by decide +kernel

private def box5375_1_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram12_run0.bind (run row5375Orientation.signs 8 0x632121306120321032b721b6b376b1842173816271b0b4707620728582656582b072b162))).map Grid.toRows)
private def box5375_1_gram12_run8 : Option (Grid 12) := box5375_1_gram12_run8Rows.map Grid.ofRows
private theorem box5375_1_gram12_run8_eq : (box5375_1_gram12_run0.bind (run row5375Orientation.signs 8 0x632121306120321032b721b6b376b1842173816271b0b4707620728582656582b072b162)) = box5375_1_gram12_run8 := by decide +kernel

private def box5375_1_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram12_run8.bind (run row5375Orientation.signs 8 0x632121306120321032b721b6b376b18421738162))).map Grid.toRows)
private def box5375_1_gram12_run16 : Option (Grid 12) := box5375_1_gram12_run16Rows.map Grid.ofRows
private theorem box5375_1_gram12_run16_eq : (box5375_1_gram12_run8.bind (run row5375Orientation.signs 8 0x632121306120321032b721b6b376b18421738162)) = box5375_1_gram12_run16 := by decide +kernel

private def box5375_1_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram12_run16.bind (run row5375Orientation.signs 2 0x63212130))).map Grid.toRows)
private def box5375_1_gram12_run24 : Option (Grid 12) := box5375_1_gram12_run24Rows.map Grid.ofRows
private theorem box5375_1_gram12_run24_eq : (box5375_1_gram12_run16.bind (run row5375Orientation.signs 2 0x63212130)) = box5375_1_gram12_run24 := by decide +kernel

private theorem box5375_1_gram12_run : box5375_1_gram11_left.bind (run row5375Orientation.signs 26 0x632121306120321032b721b6b376b1842173816271b0b4707620728582656582b072b162b062826165b8b2857285b18481628261) = box5375_1_gram12_run24 :=
  run_from_eq row5375Orientation.signs 8 18 0x632121306120321032b721b6b376b1842173816271b0b4707620728582656582b072b162b062826165b8b2857285b18481628261 box5375_1_gram12_run0_eq (run_from_eq row5375Orientation.signs 8 10 0x632121306120321032b721b6b376b1842173816271b0b4707620728582656582b072b162 box5375_1_gram12_run8_eq (run_from_eq row5375Orientation.signs 8 2 0x632121306120321032b721b6b376b18421738162 box5375_1_gram12_run16_eq (box5375_1_gram12_run24_eq)))

def box5375_1_gram12 : Tree 12 := .close 26 0x632121306120321032b721b6b376b1842173816271b0b4707620728582656582b072b162b062826165b8b2857285b18481628261
private theorem box5375_1_gram12_checked : box5375_1_gram12.checkToFrom row5375Orientation.signs (fun _ => false) box5375_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box5375_1_gram12_run (by decide +kernel)

private def box5375_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram11_right.bind (run row5375Orientation.signs 8 0x321032b721b6b376b19491849172816276b892b798b692b6b286826565828261))).map Grid.toRows)
private def box5375_1_gram13_run0 : Option (Grid 12) := box5375_1_gram13_run0Rows.map Grid.ofRows
private theorem box5375_1_gram13_run0_eq : (box5375_1_gram11_right.bind (run row5375Orientation.signs 8 0x321032b721b6b376b19491849172816276b892b798b692b6b286826565828261)) = box5375_1_gram13_run0 := by decide +kernel

private def box5375_1_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram13_run0.bind (run row5375Orientation.signs 8 0x321032b721b6b376b194918491728162))).map Grid.toRows)
private def box5375_1_gram13_run8 : Option (Grid 12) := box5375_1_gram13_run8Rows.map Grid.ofRows
private theorem box5375_1_gram13_run8_eq : (box5375_1_gram13_run0.bind (run row5375Orientation.signs 8 0x321032b721b6b376b194918491728162)) = box5375_1_gram13_run8 := by decide +kernel

private theorem box5375_1_gram13_run : box5375_1_gram11_right.bind (run row5375Orientation.signs 16 0x321032b721b6b376b19491849172816276b892b798b692b6b286826565828261) = box5375_1_gram13_run8 :=
  run_from_eq row5375Orientation.signs 8 8 0x321032b721b6b376b19491849172816276b892b798b692b6b286826565828261 box5375_1_gram13_run0_eq (box5375_1_gram13_run8_eq)

def box5375_1_gram13 : Tree 12 := .close 16 0x321032b721b6b376b19491849172816276b892b798b692b6b286826565828261
private theorem box5375_1_gram13_checked : box5375_1_gram13.checkToFrom row5375Orientation.signs (fun _ => false) box5375_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box5375_1_gram13_run (by decide +kernel)

def box5375_1_gram11 : Tree 12 := .split 8 0x816296b782b597bab7a8b5a8b4a8b5a7 6 8 (-38411486819983) box5375_1_gram12 box5375_1_gram13
private theorem box5375_1_gram11_checked : box5375_1_gram11.checkToFrom row5375Orientation.signs (fun _ => false) box5375_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box5375_1_gram11_run box5375_1_gram11_left_eq box5375_1_gram11_right_eq box5375_1_gram12_checked box5375_1_gram13_checked

private def box5375_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram10_right.bind (run row5375Orientation.signs 8 0x321021b6b184816282b5b495b285b5a8b5a7))).map Grid.toRows)
private def box5375_1_gram14_run0 : Option (Grid 12) := box5375_1_gram14_run0Rows.map Grid.ofRows
private theorem box5375_1_gram14_run0_eq : (box5375_1_gram10_right.bind (run row5375Orientation.signs 8 0x321021b6b184816282b5b495b285b5a8b5a7)) = box5375_1_gram14_run0 := by decide +kernel

private def box5375_1_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_1_gram14_run0.bind (run row5375Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5375_1_gram14_run8 : Option (Grid 12) := box5375_1_gram14_run8Rows.map Grid.ofRows
private theorem box5375_1_gram14_run8_eq : (box5375_1_gram14_run0.bind (run row5375Orientation.signs 1 0x3210)) = box5375_1_gram14_run8 := by decide +kernel

private theorem box5375_1_gram14_run : box5375_1_gram10_right.bind (run row5375Orientation.signs 9 0x321021b6b184816282b5b495b285b5a8b5a7) = box5375_1_gram14_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0x321021b6b184816282b5b495b285b5a8b5a7 box5375_1_gram14_run0_eq (box5375_1_gram14_run8_eq)

def box5375_1_gram14 : Tree 12 := .close 9 0x321021b6b184816282b5b495b285b5a8b5a7
private theorem box5375_1_gram14_checked : box5375_1_gram14.checkToFrom row5375Orientation.signs (fun _ => false) box5375_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box5375_1_gram14_run (by decide +kernel)

def box5375_1_gram10 : Tree 12 := .split 1 0x8261 10 11 (-59812268947662) box5375_1_gram11 box5375_1_gram14
private theorem box5375_1_gram10_checked : box5375_1_gram10.checkToFrom row5375Orientation.signs (fun _ => false) box5375_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box5375_1_gram10_run box5375_1_gram10_left_eq box5375_1_gram10_right_eq box5375_1_gram11_checked box5375_1_gram14_checked

def box5375_1_gram6 : Tree 12 := .split 0 0x0 6 8 (-62142239410325) box5375_1_gram7 box5375_1_gram10
private theorem box5375_1_gram6_checked : box5375_1_gram6.checkToFrom row5375Orientation.signs (fun _ => false) box5375_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box5375_1_gram6_run box5375_1_gram6_left_eq box5375_1_gram6_right_eq box5375_1_gram7_checked box5375_1_gram10_checked

def box5375_1_gram4 : Tree 12 := .split 20 0x60322130321076b3b163657221303210326121303210b37632612130762032106032326121303210 10 11 (-104943803665683) box5375_1_gram5 box5375_1_gram6
private theorem box5375_1_gram4_checked : box5375_1_gram4.checkToFrom row5375Orientation.signs (fun _ => false) box5375_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box5375_1_gram4_run box5375_1_gram4_left_eq box5375_1_gram4_right_eq box5375_1_gram5_checked box5375_1_gram6_checked

def box5375_1_gram0 : Tree 12 := .split 20 0x32612130321032612130321032612130321032612130321074a8ba87b07351633261403121305120 6 8 (-109603744591010) box5375_1_gram1 box5375_1_gram4
private theorem box5375_1_gram0_checked : box5375_1_gram0.checkToFrom row5375Orientation.signs (fun _ => false) box5375_1_start = true :=
  Tree.checkToFrom_split_eq box5375_1_gram0_run box5375_1_gram0_left_eq box5375_1_gram0_right_eq box5375_1_gram1_checked box5375_1_gram4_checked

def box5375_1 : CoherenceTree 12 := .box box5375_1_gram0

theorem box5375_1_checked : box5375_1.withAngles row5375Pattern row5375Orientation.signs row5375Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5375Pattern) (s := row5375Orientation.signs) (cuts := row5375Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box5375_1_gram0)
    box5375_1_start_eq box5375_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
