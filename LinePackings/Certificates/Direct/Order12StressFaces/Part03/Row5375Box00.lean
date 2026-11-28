module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5375 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5375_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5375Pattern row5375Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box5375_0_start : Option (Grid 12) := box5375_0_startRows.map Grid.ofRows
private theorem box5375_0_start_eq : (some (angleStart row5375Pattern row5375Cuts (203787883138514, 204157319045446))) = box5375_0_start := by decide +kernel

private def box5375_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_start.bind (run row5375Orientation.signs 8 0x3261213032612130321074a8ba8751633261403121305120))).map Grid.toRows)
private def box5375_0_gram0_run0 : Option (Grid 12) := box5375_0_gram0_run0Rows.map Grid.ofRows
private theorem box5375_0_gram0_run0_eq : (box5375_0_start.bind (run row5375Orientation.signs 8 0x3261213032612130321074a8ba8751633261403121305120)) = box5375_0_gram0_run0 := by decide +kernel

private def box5375_0_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram0_run0.bind (run row5375Orientation.signs 4 0x3261213032612130))).map Grid.toRows)
private def box5375_0_gram0_run8 : Option (Grid 12) := box5375_0_gram0_run8Rows.map Grid.ofRows
private theorem box5375_0_gram0_run8_eq : (box5375_0_gram0_run0.bind (run row5375Orientation.signs 4 0x3261213032612130)) = box5375_0_gram0_run8 := by decide +kernel

private theorem box5375_0_gram0_run : box5375_0_start.bind (run row5375Orientation.signs 12 0x3261213032612130321074a8ba8751633261403121305120) = box5375_0_gram0_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0x3261213032612130321074a8ba8751633261403121305120 box5375_0_gram0_run0_eq (box5375_0_gram0_run8_eq)

private def box5375_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_0_gram0_run8 0 0 6 8 (-108883598559678) false).map Grid.toRows)
private def box5375_0_gram0_left : Option (Grid 12) := box5375_0_gram0_leftRows.map Grid.ofRows
private theorem box5375_0_gram0_left_eq : splitChild? row5375Orientation.signs box5375_0_gram0_run8 0 0 6 8 (-108883598559678) false = box5375_0_gram0_left := by decide +kernel

private def box5375_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_0_gram0_run8 0 0 6 8 (-108883598559678) true).map Grid.toRows)
private def box5375_0_gram0_right : Option (Grid 12) := box5375_0_gram0_rightRows.map Grid.ofRows
private theorem box5375_0_gram0_right_eq : splitChild? row5375Orientation.signs box5375_0_gram0_run8 0 0 6 8 (-108883598559678) true = box5375_0_gram0_right := by decide +kernel

private def box5375_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram0_left.bind (run row5375Orientation.signs 8 0x65a7a687b376603232102130762032106032326121303210326121303210326121303210))).map Grid.toRows)
private def box5375_0_gram1_run0 : Option (Grid 12) := box5375_0_gram1_run0Rows.map Grid.ofRows
private theorem box5375_0_gram1_run0_eq : (box5375_0_gram0_left.bind (run row5375Orientation.signs 8 0x65a7a687b376603232102130762032106032326121303210326121303210326121303210)) = box5375_0_gram1_run0 := by decide +kernel

private def box5375_0_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram1_run0.bind (run row5375Orientation.signs 8 0x65a7a687b3766032321021307620321060323261))).map Grid.toRows)
private def box5375_0_gram1_run8 : Option (Grid 12) := box5375_0_gram1_run8Rows.map Grid.ofRows
private theorem box5375_0_gram1_run8_eq : (box5375_0_gram1_run0.bind (run row5375Orientation.signs 8 0x65a7a687b3766032321021307620321060323261)) = box5375_0_gram1_run8 := by decide +kernel

private def box5375_0_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram1_run8.bind (run row5375Orientation.signs 2 0x65a7a687))).map Grid.toRows)
private def box5375_0_gram1_run16 : Option (Grid 12) := box5375_0_gram1_run16Rows.map Grid.ofRows
private theorem box5375_0_gram1_run16_eq : (box5375_0_gram1_run8.bind (run row5375Orientation.signs 2 0x65a7a687)) = box5375_0_gram1_run16 := by decide +kernel

private theorem box5375_0_gram1_run : box5375_0_gram0_left.bind (run row5375Orientation.signs 18 0x65a7a687b376603232102130762032106032326121303210326121303210326121303210) = box5375_0_gram1_run16 :=
  run_from_eq row5375Orientation.signs 8 10 0x65a7a687b376603232102130762032106032326121303210326121303210326121303210 box5375_0_gram1_run0_eq (run_from_eq row5375Orientation.signs 8 2 0x65a7a687b3766032321021307620321060323261 box5375_0_gram1_run8_eq (box5375_0_gram1_run16_eq))

private def box5375_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_0_gram1_run16 0 0 10 11 (-105104335923112) false).map Grid.toRows)
private def box5375_0_gram1_left : Option (Grid 12) := box5375_0_gram1_leftRows.map Grid.ofRows
private theorem box5375_0_gram1_left_eq : splitChild? row5375Orientation.signs box5375_0_gram1_run16 0 0 10 11 (-105104335923112) false = box5375_0_gram1_left := by decide +kernel

private def box5375_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_0_gram1_run16 0 0 10 11 (-105104335923112) true).map Grid.toRows)
private def box5375_0_gram1_right : Option (Grid 12) := box5375_0_gram1_rightRows.map Grid.ofRows
private theorem box5375_0_gram1_right_eq : splitChild? row5375Orientation.signs box5375_0_gram1_run16 0 0 10 11 (-105104335923112) true = box5375_0_gram1_right := by decide +kernel

private def box5375_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram1_left.bind (run row5375Orientation.signs 8 0x32414210438742a54031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8))).map Grid.toRows)
private def box5375_0_gram2_run0 : Option (Grid 12) := box5375_0_gram2_run0Rows.map Grid.ofRows
private theorem box5375_0_gram2_run0_eq : (box5375_0_gram1_left.bind (run row5375Orientation.signs 8 0x32414210438742a54031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8)) = box5375_0_gram2_run0 := by decide +kernel

private def box5375_0_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram2_run0.bind (run row5375Orientation.signs 7 0x32414210438742a54031a4b974a8))).map Grid.toRows)
private def box5375_0_gram2_run8 : Option (Grid 12) := box5375_0_gram2_run8Rows.map Grid.ofRows
private theorem box5375_0_gram2_run8_eq : (box5375_0_gram2_run0.bind (run row5375Orientation.signs 7 0x32414210438742a54031a4b974a8)) = box5375_0_gram2_run8 := by decide +kernel

private theorem box5375_0_gram2_run : box5375_0_gram1_left.bind (run row5375Orientation.signs 15 0x32414210438742a54031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8) = box5375_0_gram2_run8 :=
  run_from_eq row5375Orientation.signs 8 7 0x32414210438742a54031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8 box5375_0_gram2_run0_eq (box5375_0_gram2_run8_eq)

def box5375_0_gram2 : Tree 12 := .close 15 0x32414210438742a54031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8
private theorem box5375_0_gram2_checked : box5375_0_gram2.checkToFrom row5375Orientation.signs (fun _ => false) box5375_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box5375_0_gram2_run (by decide +kernel)

private def box5375_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram1_right.bind (run row5375Orientation.signs 8 0x718581757184817481545162745065a77685217371535162506265b8b5a7))).map Grid.toRows)
private def box5375_0_gram3_run0 : Option (Grid 12) := box5375_0_gram3_run0Rows.map Grid.ofRows
private theorem box5375_0_gram3_run0_eq : (box5375_0_gram1_right.bind (run row5375Orientation.signs 8 0x718581757184817481545162745065a77685217371535162506265b8b5a7)) = box5375_0_gram3_run0 := by decide +kernel

private def box5375_0_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram3_run0.bind (run row5375Orientation.signs 7 0x7185817571848174815451627450))).map Grid.toRows)
private def box5375_0_gram3_run8 : Option (Grid 12) := box5375_0_gram3_run8Rows.map Grid.ofRows
private theorem box5375_0_gram3_run8_eq : (box5375_0_gram3_run0.bind (run row5375Orientation.signs 7 0x7185817571848174815451627450)) = box5375_0_gram3_run8 := by decide +kernel

private theorem box5375_0_gram3_run : box5375_0_gram1_right.bind (run row5375Orientation.signs 15 0x718581757184817481545162745065a77685217371535162506265b8b5a7) = box5375_0_gram3_run8 :=
  run_from_eq row5375Orientation.signs 8 7 0x718581757184817481545162745065a77685217371535162506265b8b5a7 box5375_0_gram3_run0_eq (box5375_0_gram3_run8_eq)

def box5375_0_gram3 : Tree 12 := .close 15 0x718581757184817481545162745065a77685217371535162506265b8b5a7
private theorem box5375_0_gram3_checked : box5375_0_gram3.checkToFrom row5375Orientation.signs (fun _ => false) box5375_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box5375_0_gram3_run (by decide +kernel)

def box5375_0_gram1 : Tree 12 := .split 18 0x65a7a687b376603232102130762032106032326121303210326121303210326121303210 10 11 (-105104335923112) box5375_0_gram2 box5375_0_gram3
private theorem box5375_0_gram1_checked : box5375_0_gram1.checkToFrom row5375Orientation.signs (fun _ => false) box5375_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box5375_0_gram1_run box5375_0_gram1_left_eq box5375_0_gram1_right_eq box5375_0_gram2_checked box5375_0_gram3_checked

private def box5375_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram0_right.bind (run row5375Orientation.signs 8 0xb1637620b37676b360323210657250622130762032106032326121303210326121303210326121303210))).map Grid.toRows)
private def box5375_0_gram4_run0 : Option (Grid 12) := box5375_0_gram4_run0Rows.map Grid.ofRows
private theorem box5375_0_gram4_run0_eq : (box5375_0_gram0_right.bind (run row5375Orientation.signs 8 0xb1637620b37676b360323210657250622130762032106032326121303210326121303210326121303210)) = box5375_0_gram4_run0 := by decide +kernel

private def box5375_0_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram4_run0.bind (run row5375Orientation.signs 8 0xb1637620b37676b3603232106572506221307620321060323261))).map Grid.toRows)
private def box5375_0_gram4_run8 : Option (Grid 12) := box5375_0_gram4_run8Rows.map Grid.ofRows
private theorem box5375_0_gram4_run8_eq : (box5375_0_gram4_run0.bind (run row5375Orientation.signs 8 0xb1637620b37676b3603232106572506221307620321060323261)) = box5375_0_gram4_run8 := by decide +kernel

private def box5375_0_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram4_run8.bind (run row5375Orientation.signs 5 0xb1637620b37676b36032))).map Grid.toRows)
private def box5375_0_gram4_run16 : Option (Grid 12) := box5375_0_gram4_run16Rows.map Grid.ofRows
private theorem box5375_0_gram4_run16_eq : (box5375_0_gram4_run8.bind (run row5375Orientation.signs 5 0xb1637620b37676b36032)) = box5375_0_gram4_run16 := by decide +kernel

private theorem box5375_0_gram4_run : box5375_0_gram0_right.bind (run row5375Orientation.signs 21 0xb1637620b37676b360323210657250622130762032106032326121303210326121303210326121303210) = box5375_0_gram4_run16 :=
  run_from_eq row5375Orientation.signs 8 13 0xb1637620b37676b360323210657250622130762032106032326121303210326121303210326121303210 box5375_0_gram4_run0_eq (run_from_eq row5375Orientation.signs 8 5 0xb1637620b37676b3603232106572506221307620321060323261 box5375_0_gram4_run8_eq (box5375_0_gram4_run16_eq))

private def box5375_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_0_gram4_run16 0 0 10 11 (-105104335923112) false).map Grid.toRows)
private def box5375_0_gram4_left : Option (Grid 12) := box5375_0_gram4_leftRows.map Grid.ofRows
private theorem box5375_0_gram4_left_eq : splitChild? row5375Orientation.signs box5375_0_gram4_run16 0 0 10 11 (-105104335923112) false = box5375_0_gram4_left := by decide +kernel

private def box5375_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_0_gram4_run16 0 0 10 11 (-105104335923112) true).map Grid.toRows)
private def box5375_0_gram4_right : Option (Grid 12) := box5375_0_gram4_rightRows.map Grid.ofRows
private theorem box5375_0_gram4_right_eq : splitChild? row5375Orientation.signs box5375_0_gram4_run16 0 0 10 11 (-105104335923112) true = box5375_0_gram4_right := by decide +kernel

private def box5375_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram4_left.bind (run row5375Orientation.signs 8 0x32414210438742a54031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8))).map Grid.toRows)
private def box5375_0_gram5_run0 : Option (Grid 12) := box5375_0_gram5_run0Rows.map Grid.ofRows
private theorem box5375_0_gram5_run0_eq : (box5375_0_gram4_left.bind (run row5375Orientation.signs 8 0x32414210438742a54031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8)) = box5375_0_gram5_run0 := by decide +kernel

private def box5375_0_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram5_run0.bind (run row5375Orientation.signs 7 0x32414210438742a54031a4b974a8))).map Grid.toRows)
private def box5375_0_gram5_run8 : Option (Grid 12) := box5375_0_gram5_run8Rows.map Grid.ofRows
private theorem box5375_0_gram5_run8_eq : (box5375_0_gram5_run0.bind (run row5375Orientation.signs 7 0x32414210438742a54031a4b974a8)) = box5375_0_gram5_run8 := by decide +kernel

private theorem box5375_0_gram5_run : box5375_0_gram4_left.bind (run row5375Orientation.signs 15 0x32414210438742a54031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8) = box5375_0_gram5_run8 :=
  run_from_eq row5375Orientation.signs 8 7 0x32414210438742a54031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8 box5375_0_gram5_run0_eq (box5375_0_gram5_run8_eq)

def box5375_0_gram5 : Tree 12 := .close 15 0x32414210438742a54031a4b974a854a843b574a5ba84a4b9b4a9b5a8b4a8
private theorem box5375_0_gram5_checked : box5375_0_gram5.checkToFrom row5375Orientation.signs (fun _ => false) box5375_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box5375_0_gram5_run (by decide +kernel)

private theorem box5375_0_gram6_run : box5375_0_gram4_right.bind (run row5375Orientation.signs 0 0x0) = box5375_0_gram4_right :=
  run_from_zero row5375Orientation.signs 0 box5375_0_gram4_right

private def box5375_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_0_gram4_right 0 0 6 8 (-61246738316794) false).map Grid.toRows)
private def box5375_0_gram6_left : Option (Grid 12) := box5375_0_gram6_leftRows.map Grid.ofRows
private theorem box5375_0_gram6_left_eq : splitChild? row5375Orientation.signs box5375_0_gram4_right 0 0 6 8 (-61246738316794) false = box5375_0_gram6_left := by decide +kernel

private def box5375_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_0_gram4_right 0 0 6 8 (-61246738316794) true).map Grid.toRows)
private def box5375_0_gram6_right : Option (Grid 12) := box5375_0_gram6_rightRows.map Grid.ofRows
private theorem box5375_0_gram6_right_eq : splitChild? row5375Orientation.signs box5375_0_gram4_right 0 0 6 8 (-61246738316794) true = box5375_0_gram6_right := by decide +kernel

private def box5375_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram6_left.bind (run row5375Orientation.signs 1 0xa687))).map Grid.toRows)
private def box5375_0_gram7_run0 : Option (Grid 12) := box5375_0_gram7_run0Rows.map Grid.ofRows
private theorem box5375_0_gram7_run0_eq : (box5375_0_gram6_left.bind (run row5375Orientation.signs 1 0xa687)) = box5375_0_gram7_run0 := by decide +kernel

private theorem box5375_0_gram7_run : box5375_0_gram6_left.bind (run row5375Orientation.signs 1 0xa687) = box5375_0_gram7_run0 :=
  box5375_0_gram7_run0_eq

private def box5375_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_0_gram7_run0 0 0 10 11 (-59357106998511) false).map Grid.toRows)
private def box5375_0_gram7_left : Option (Grid 12) := box5375_0_gram7_leftRows.map Grid.ofRows
private theorem box5375_0_gram7_left_eq : splitChild? row5375Orientation.signs box5375_0_gram7_run0 0 0 10 11 (-59357106998511) false = box5375_0_gram7_left := by decide +kernel

private def box5375_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_0_gram7_run0 0 0 10 11 (-59357106998511) true).map Grid.toRows)
private def box5375_0_gram7_right : Option (Grid 12) := box5375_0_gram7_rightRows.map Grid.ofRows
private theorem box5375_0_gram7_right_eq : splitChild? row5375Orientation.signs box5375_0_gram7_run0 0 0 10 11 (-59357106998511) true = box5375_0_gram7_right := by decide +kernel

private def box5375_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram7_left.bind (run row5375Orientation.signs 8 0xb172713272313210b184815421737153516265b8b7a8b5a8b4a8b5a7))).map Grid.toRows)
private def box5375_0_gram8_run0 : Option (Grid 12) := box5375_0_gram8_run0Rows.map Grid.ofRows
private theorem box5375_0_gram8_run0_eq : (box5375_0_gram7_left.bind (run row5375Orientation.signs 8 0xb172713272313210b184815421737153516265b8b7a8b5a8b4a8b5a7)) = box5375_0_gram8_run0 := by decide +kernel

private def box5375_0_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram8_run0.bind (run row5375Orientation.signs 6 0xb172713272313210b1848154))).map Grid.toRows)
private def box5375_0_gram8_run8 : Option (Grid 12) := box5375_0_gram8_run8Rows.map Grid.ofRows
private theorem box5375_0_gram8_run8_eq : (box5375_0_gram8_run0.bind (run row5375Orientation.signs 6 0xb172713272313210b1848154)) = box5375_0_gram8_run8 := by decide +kernel

private theorem box5375_0_gram8_run : box5375_0_gram7_left.bind (run row5375Orientation.signs 14 0xb172713272313210b184815421737153516265b8b7a8b5a8b4a8b5a7) = box5375_0_gram8_run8 :=
  run_from_eq row5375Orientation.signs 8 6 0xb172713272313210b184815421737153516265b8b7a8b5a8b4a8b5a7 box5375_0_gram8_run0_eq (box5375_0_gram8_run8_eq)

def box5375_0_gram8 : Tree 12 := .close 14 0xb172713272313210b184815421737153516265b8b7a8b5a8b4a8b5a7
private theorem box5375_0_gram8_checked : box5375_0_gram8.checkToFrom row5375Orientation.signs (fun _ => false) box5375_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box5375_0_gram8_run (by decide +kernel)

private def box5375_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram7_right.bind (run row5375Orientation.signs 8 0x40b8b0a88076b4957685a07580754075b063a063806270625062a6527652605265b8b5a8a3b7b5a7))).map Grid.toRows)
private def box5375_0_gram9_run0 : Option (Grid 12) := box5375_0_gram9_run0Rows.map Grid.ofRows
private theorem box5375_0_gram9_run0_eq : (box5375_0_gram7_right.bind (run row5375Orientation.signs 8 0x40b8b0a88076b4957685a07580754075b063a063806270625062a6527652605265b8b5a8a3b7b5a7)) = box5375_0_gram9_run0 := by decide +kernel

private def box5375_0_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram9_run0.bind (run row5375Orientation.signs 8 0x40b8b0a88076b4957685a07580754075b063a06380627062))).map Grid.toRows)
private def box5375_0_gram9_run8 : Option (Grid 12) := box5375_0_gram9_run8Rows.map Grid.ofRows
private theorem box5375_0_gram9_run8_eq : (box5375_0_gram9_run0.bind (run row5375Orientation.signs 8 0x40b8b0a88076b4957685a07580754075b063a06380627062)) = box5375_0_gram9_run8 := by decide +kernel

private def box5375_0_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram9_run8.bind (run row5375Orientation.signs 4 0x40b8b0a88076b495))).map Grid.toRows)
private def box5375_0_gram9_run16 : Option (Grid 12) := box5375_0_gram9_run16Rows.map Grid.ofRows
private theorem box5375_0_gram9_run16_eq : (box5375_0_gram9_run8.bind (run row5375Orientation.signs 4 0x40b8b0a88076b495)) = box5375_0_gram9_run16 := by decide +kernel

private theorem box5375_0_gram9_run : box5375_0_gram7_right.bind (run row5375Orientation.signs 20 0x40b8b0a88076b4957685a07580754075b063a063806270625062a6527652605265b8b5a8a3b7b5a7) = box5375_0_gram9_run16 :=
  run_from_eq row5375Orientation.signs 8 12 0x40b8b0a88076b4957685a07580754075b063a063806270625062a6527652605265b8b5a8a3b7b5a7 box5375_0_gram9_run0_eq (run_from_eq row5375Orientation.signs 8 4 0x40b8b0a88076b4957685a07580754075b063a06380627062 box5375_0_gram9_run8_eq (box5375_0_gram9_run16_eq))

def box5375_0_gram9 : Tree 12 := .close 20 0x40b8b0a88076b4957685a07580754075b063a063806270625062a6527652605265b8b5a8a3b7b5a7
private theorem box5375_0_gram9_checked : box5375_0_gram9.checkToFrom row5375Orientation.signs (fun _ => false) box5375_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box5375_0_gram9_run (by decide +kernel)

def box5375_0_gram7 : Tree 12 := .split 1 0xa687 10 11 (-59357106998511) box5375_0_gram8 box5375_0_gram9
private theorem box5375_0_gram7_checked : box5375_0_gram7.checkToFrom row5375Orientation.signs (fun _ => false) box5375_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box5375_0_gram7_run box5375_0_gram7_left_eq box5375_0_gram7_right_eq box5375_0_gram8_checked box5375_0_gram9_checked

private def box5375_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram6_right.bind (run row5375Orientation.signs 1 0x8261))).map Grid.toRows)
private def box5375_0_gram10_run0 : Option (Grid 12) := box5375_0_gram10_run0Rows.map Grid.ofRows
private theorem box5375_0_gram10_run0_eq : (box5375_0_gram6_right.bind (run row5375Orientation.signs 1 0x8261)) = box5375_0_gram10_run0 := by decide +kernel

private theorem box5375_0_gram10_run : box5375_0_gram6_right.bind (run row5375Orientation.signs 1 0x8261) = box5375_0_gram10_run0 :=
  box5375_0_gram10_run0_eq

private def box5375_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_0_gram10_run0 0 0 10 11 (-59357106998511) false).map Grid.toRows)
private def box5375_0_gram10_left : Option (Grid 12) := box5375_0_gram10_leftRows.map Grid.ofRows
private theorem box5375_0_gram10_left_eq : splitChild? row5375Orientation.signs box5375_0_gram10_run0 0 0 10 11 (-59357106998511) false = box5375_0_gram10_left := by decide +kernel

private def box5375_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_0_gram10_run0 0 0 10 11 (-59357106998511) true).map Grid.toRows)
private def box5375_0_gram10_right : Option (Grid 12) := box5375_0_gram10_rightRows.map Grid.ofRows
private theorem box5375_0_gram10_right_eq : splitChild? row5375Orientation.signs box5375_0_gram10_run0 0 0 10 11 (-59357106998511) true = box5375_0_gram10_right := by decide +kernel

private def box5375_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram10_left.bind (run row5375Orientation.signs 8 0x92b6b37676b3b47096b7b37676b3b072b162b062b376b28576b38261816282b597bab7a8b5a8b5a7))).map Grid.toRows)
private def box5375_0_gram11_run0 : Option (Grid 12) := box5375_0_gram11_run0Rows.map Grid.ofRows
private theorem box5375_0_gram11_run0_eq : (box5375_0_gram10_left.bind (run row5375Orientation.signs 8 0x92b6b37676b3b47096b7b37676b3b072b162b062b376b28576b38261816282b597bab7a8b5a8b5a7)) = box5375_0_gram11_run0 := by decide +kernel

private def box5375_0_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram11_run0.bind (run row5375Orientation.signs 8 0x92b6b37676b3b47096b7b37676b3b072b162b062b376b285))).map Grid.toRows)
private def box5375_0_gram11_run8 : Option (Grid 12) := box5375_0_gram11_run8Rows.map Grid.ofRows
private theorem box5375_0_gram11_run8_eq : (box5375_0_gram11_run0.bind (run row5375Orientation.signs 8 0x92b6b37676b3b47096b7b37676b3b072b162b062b376b285)) = box5375_0_gram11_run8 := by decide +kernel

private def box5375_0_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram11_run8.bind (run row5375Orientation.signs 4 0x92b6b37676b3b470))).map Grid.toRows)
private def box5375_0_gram11_run16 : Option (Grid 12) := box5375_0_gram11_run16Rows.map Grid.ofRows
private theorem box5375_0_gram11_run16_eq : (box5375_0_gram11_run8.bind (run row5375Orientation.signs 4 0x92b6b37676b3b470)) = box5375_0_gram11_run16 := by decide +kernel

private theorem box5375_0_gram11_run : box5375_0_gram10_left.bind (run row5375Orientation.signs 20 0x92b6b37676b3b47096b7b37676b3b072b162b062b376b28576b38261816282b597bab7a8b5a8b5a7) = box5375_0_gram11_run16 :=
  run_from_eq row5375Orientation.signs 8 12 0x92b6b37676b3b47096b7b37676b3b072b162b062b376b28576b38261816282b597bab7a8b5a8b5a7 box5375_0_gram11_run0_eq (run_from_eq row5375Orientation.signs 8 4 0x92b6b37676b3b47096b7b37676b3b072b162b062b376b285 box5375_0_gram11_run8_eq (box5375_0_gram11_run16_eq))

private def box5375_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_0_gram11_run16 0 0 6 8 (-37428308195352) false).map Grid.toRows)
private def box5375_0_gram11_left : Option (Grid 12) := box5375_0_gram11_leftRows.map Grid.ofRows
private theorem box5375_0_gram11_left_eq : splitChild? row5375Orientation.signs box5375_0_gram11_run16 0 0 6 8 (-37428308195352) false = box5375_0_gram11_left := by decide +kernel

private def box5375_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_0_gram11_run16 0 0 6 8 (-37428308195352) true).map Grid.toRows)
private def box5375_0_gram11_right : Option (Grid 12) := box5375_0_gram11_rightRows.map Grid.ofRows
private theorem box5375_0_gram11_right_eq : splitChild? row5375Orientation.signs box5375_0_gram11_run16 0 0 6 8 (-37428308195352) true = box5375_0_gram11_right := by decide +kernel

private def box5375_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram11_left.bind (run row5375Orientation.signs 8 0x723171b02130321021b6b285b18481628261))).map Grid.toRows)
private def box5375_0_gram12_run0 : Option (Grid 12) := box5375_0_gram12_run0Rows.map Grid.ofRows
private theorem box5375_0_gram12_run0_eq : (box5375_0_gram11_left.bind (run row5375Orientation.signs 8 0x723171b02130321021b6b285b18481628261)) = box5375_0_gram12_run0 := by decide +kernel

private def box5375_0_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram12_run0.bind (run row5375Orientation.signs 1 0x7231))).map Grid.toRows)
private def box5375_0_gram12_run8 : Option (Grid 12) := box5375_0_gram12_run8Rows.map Grid.ofRows
private theorem box5375_0_gram12_run8_eq : (box5375_0_gram12_run0.bind (run row5375Orientation.signs 1 0x7231)) = box5375_0_gram12_run8 := by decide +kernel

private theorem box5375_0_gram12_run : box5375_0_gram11_left.bind (run row5375Orientation.signs 9 0x723171b02130321021b6b285b18481628261) = box5375_0_gram12_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0x723171b02130321021b6b285b18481628261 box5375_0_gram12_run0_eq (box5375_0_gram12_run8_eq)

def box5375_0_gram12 : Tree 12 := .close 9 0x723171b02130321021b6b285b18481628261
private theorem box5375_0_gram12_checked : box5375_0_gram12.checkToFrom row5375Orientation.signs (fun _ => false) box5375_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box5375_0_gram12_run (by decide +kernel)

private def box5375_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram11_right.bind (run row5375Orientation.signs 8 0xb19491849172b1628162213092b732b798b6b2867285826565828261))).map Grid.toRows)
private def box5375_0_gram13_run0 : Option (Grid 12) := box5375_0_gram13_run0Rows.map Grid.ofRows
private theorem box5375_0_gram13_run0_eq : (box5375_0_gram11_right.bind (run row5375Orientation.signs 8 0xb19491849172b1628162213092b732b798b6b2867285826565828261)) = box5375_0_gram13_run0 := by decide +kernel

private def box5375_0_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram13_run0.bind (run row5375Orientation.signs 6 0xb19491849172b16281622130))).map Grid.toRows)
private def box5375_0_gram13_run8 : Option (Grid 12) := box5375_0_gram13_run8Rows.map Grid.ofRows
private theorem box5375_0_gram13_run8_eq : (box5375_0_gram13_run0.bind (run row5375Orientation.signs 6 0xb19491849172b16281622130)) = box5375_0_gram13_run8 := by decide +kernel

private theorem box5375_0_gram13_run : box5375_0_gram11_right.bind (run row5375Orientation.signs 14 0xb19491849172b1628162213092b732b798b6b2867285826565828261) = box5375_0_gram13_run8 :=
  run_from_eq row5375Orientation.signs 8 6 0xb19491849172b1628162213092b732b798b6b2867285826565828261 box5375_0_gram13_run0_eq (box5375_0_gram13_run8_eq)

def box5375_0_gram13 : Tree 12 := .close 14 0xb19491849172b1628162213092b732b798b6b2867285826565828261
private theorem box5375_0_gram13_checked : box5375_0_gram13.checkToFrom row5375Orientation.signs (fun _ => false) box5375_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box5375_0_gram13_run (by decide +kernel)

def box5375_0_gram11 : Tree 12 := .split 20 0x92b6b37676b3b47096b7b37676b3b072b162b062b376b28576b38261816282b597bab7a8b5a8b5a7 6 8 (-37428308195352) box5375_0_gram12 box5375_0_gram13
private theorem box5375_0_gram11_checked : box5375_0_gram11.checkToFrom row5375Orientation.signs (fun _ => false) box5375_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box5375_0_gram11_run box5375_0_gram11_left_eq box5375_0_gram11_right_eq box5375_0_gram12_checked box5375_0_gram13_checked

private def box5375_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram10_right.bind (run row5375Orientation.signs 8 0x321021b6b184816282b5b495b285b5a8b5a7))).map Grid.toRows)
private def box5375_0_gram14_run0 : Option (Grid 12) := box5375_0_gram14_run0Rows.map Grid.ofRows
private theorem box5375_0_gram14_run0_eq : (box5375_0_gram10_right.bind (run row5375Orientation.signs 8 0x321021b6b184816282b5b495b285b5a8b5a7)) = box5375_0_gram14_run0 := by decide +kernel

private def box5375_0_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_0_gram14_run0.bind (run row5375Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5375_0_gram14_run8 : Option (Grid 12) := box5375_0_gram14_run8Rows.map Grid.ofRows
private theorem box5375_0_gram14_run8_eq : (box5375_0_gram14_run0.bind (run row5375Orientation.signs 1 0x3210)) = box5375_0_gram14_run8 := by decide +kernel

private theorem box5375_0_gram14_run : box5375_0_gram10_right.bind (run row5375Orientation.signs 9 0x321021b6b184816282b5b495b285b5a8b5a7) = box5375_0_gram14_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0x321021b6b184816282b5b495b285b5a8b5a7 box5375_0_gram14_run0_eq (box5375_0_gram14_run8_eq)

def box5375_0_gram14 : Tree 12 := .close 9 0x321021b6b184816282b5b495b285b5a8b5a7
private theorem box5375_0_gram14_checked : box5375_0_gram14.checkToFrom row5375Orientation.signs (fun _ => false) box5375_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box5375_0_gram14_run (by decide +kernel)

def box5375_0_gram10 : Tree 12 := .split 1 0x8261 10 11 (-59357106998511) box5375_0_gram11 box5375_0_gram14
private theorem box5375_0_gram10_checked : box5375_0_gram10.checkToFrom row5375Orientation.signs (fun _ => false) box5375_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box5375_0_gram10_run box5375_0_gram10_left_eq box5375_0_gram10_right_eq box5375_0_gram11_checked box5375_0_gram14_checked

def box5375_0_gram6 : Tree 12 := .split 0 0x0 6 8 (-61246738316794) box5375_0_gram7 box5375_0_gram10
private theorem box5375_0_gram6_checked : box5375_0_gram6.checkToFrom row5375Orientation.signs (fun _ => false) box5375_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box5375_0_gram6_run box5375_0_gram6_left_eq box5375_0_gram6_right_eq box5375_0_gram7_checked box5375_0_gram10_checked

def box5375_0_gram4 : Tree 12 := .split 21 0xb1637620b37676b360323210657250622130762032106032326121303210326121303210326121303210 10 11 (-105104335923112) box5375_0_gram5 box5375_0_gram6
private theorem box5375_0_gram4_checked : box5375_0_gram4.checkToFrom row5375Orientation.signs (fun _ => false) box5375_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box5375_0_gram4_run box5375_0_gram4_left_eq box5375_0_gram4_right_eq box5375_0_gram5_checked box5375_0_gram6_checked

def box5375_0_gram0 : Tree 12 := .split 12 0x3261213032612130321074a8ba8751633261403121305120 6 8 (-108883598559678) box5375_0_gram1 box5375_0_gram4
private theorem box5375_0_gram0_checked : box5375_0_gram0.checkToFrom row5375Orientation.signs (fun _ => false) box5375_0_start = true :=
  Tree.checkToFrom_split_eq box5375_0_gram0_run box5375_0_gram0_left_eq box5375_0_gram0_right_eq box5375_0_gram1_checked box5375_0_gram4_checked

def box5375_0 : CoherenceTree 12 := .box box5375_0_gram0

theorem box5375_0_checked : box5375_0.withAngles row5375Pattern row5375Orientation.signs row5375Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5375Pattern) (s := row5375Orientation.signs) (cuts := row5375Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box5375_0_gram0)
    box5375_0_start_eq box5375_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
