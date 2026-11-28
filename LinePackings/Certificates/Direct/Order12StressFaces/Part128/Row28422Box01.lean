module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28422 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28422_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28422Pattern row28422Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box28422_1_start : Option (Grid 12) := box28422_1_startRows.map Grid.ofRows
private theorem box28422_1_start_eq : (some (angleStart row28422Pattern row28422Cuts (204157319045446, 204526754952379))) = box28422_1_start := by decide +kernel

private def box28422_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_start.bind (run row28422Orientation.signs 12 0x2130321085412130321054a3a153a0439043953121303210))).map Grid.toRows)
private def box28422_1_gram0_run0 : Option (Grid 12) := box28422_1_gram0_run0Rows.map Grid.ofRows
private theorem box28422_1_gram0_run0_eq : (box28422_1_start.bind (run row28422Orientation.signs 12 0x2130321085412130321054a3a153a0439043953121303210)) = box28422_1_gram0_run0 := by decide +kernel

private theorem box28422_1_gram0_run : box28422_1_start.bind (run row28422Orientation.signs 12 0x2130321085412130321054a3a153a0439043953121303210) = box28422_1_gram0_run0 :=
  box28422_1_gram0_run0_eq

private def box28422_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram0_run0 0 0 0 7 (109603744591009) false).map Grid.toRows)
private def box28422_1_gram0_left : Option (Grid 12) := box28422_1_gram0_leftRows.map Grid.ofRows
private theorem box28422_1_gram0_left_eq : splitChild? row28422Orientation.signs box28422_1_gram0_run0 0 0 0 7 (109603744591009) false = box28422_1_gram0_left := by decide +kernel

private def box28422_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram0_run0 0 0 0 7 (109603744591009) true).map Grid.toRows)
private def box28422_1_gram0_right : Option (Grid 12) := box28422_1_gram0_rightRows.map Grid.ofRows
private theorem box28422_1_gram0_right_eq : splitChild? row28422Orientation.signs box28422_1_gram0_run0 0 0 0 7 (109603744591009) true = box28422_1_gram0_right := by decide +kernel

private def box28422_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram0_left.bind (run row28422Orientation.signs 3 0xa07297817120))).map Grid.toRows)
private def box28422_1_gram1_run0 : Option (Grid 12) := box28422_1_gram1_run0Rows.map Grid.ofRows
private theorem box28422_1_gram1_run0_eq : (box28422_1_gram0_left.bind (run row28422Orientation.signs 3 0xa07297817120)) = box28422_1_gram1_run0 := by decide +kernel

private theorem box28422_1_gram1_run : box28422_1_gram0_left.bind (run row28422Orientation.signs 3 0xa07297817120) = box28422_1_gram1_run0 :=
  box28422_1_gram1_run0_eq

private def box28422_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram1_run0 0 0 4 7 (-109603744591010) false).map Grid.toRows)
private def box28422_1_gram1_left : Option (Grid 12) := box28422_1_gram1_leftRows.map Grid.ofRows
private theorem box28422_1_gram1_left_eq : splitChild? row28422Orientation.signs box28422_1_gram1_run0 0 0 4 7 (-109603744591010) false = box28422_1_gram1_left := by decide +kernel

private def box28422_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram1_run0 0 0 4 7 (-109603744591010) true).map Grid.toRows)
private def box28422_1_gram1_right : Option (Grid 12) := box28422_1_gram1_rightRows.map Grid.ofRows
private theorem box28422_1_gram1_right_eq : splitChild? row28422Orientation.signs box28422_1_gram1_run0 0 0 4 7 (-109603744591010) true = box28422_1_gram1_right := by decide +kernel

private def box28422_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram1_left.bind (run row28422Orientation.signs 15 0xa97497a37493a973739197a07190a970a94097a471a4a094a974a9709740))).map Grid.toRows)
private def box28422_1_gram2_run0 : Option (Grid 12) := box28422_1_gram2_run0Rows.map Grid.ofRows
private theorem box28422_1_gram2_run0_eq : (box28422_1_gram1_left.bind (run row28422Orientation.signs 15 0xa97497a37493a973739197a07190a970a94097a471a4a094a974a9709740)) = box28422_1_gram2_run0 := by decide +kernel

private theorem box28422_1_gram2_run : box28422_1_gram1_left.bind (run row28422Orientation.signs 15 0xa97497a37493a973739197a07190a970a94097a471a4a094a974a9709740) = box28422_1_gram2_run0 :=
  box28422_1_gram2_run0_eq

def box28422_1_gram2 : Tree 12 := .close 15 0xa97497a37493a973739197a07190a970a94097a471a4a094a974a9709740
private theorem box28422_1_gram2_checked : box28422_1_gram2.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box28422_1_gram2_run (by decide +kernel)

private def box28422_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram1_right.bind (run row28422Orientation.signs 13 0xa920a287a974a893a072a29182912190927097407084a9749740))).map Grid.toRows)
private def box28422_1_gram3_run0 : Option (Grid 12) := box28422_1_gram3_run0Rows.map Grid.ofRows
private theorem box28422_1_gram3_run0_eq : (box28422_1_gram1_right.bind (run row28422Orientation.signs 13 0xa920a287a974a893a072a29182912190927097407084a9749740)) = box28422_1_gram3_run0 := by decide +kernel

private theorem box28422_1_gram3_run : box28422_1_gram1_right.bind (run row28422Orientation.signs 13 0xa920a287a974a893a072a29182912190927097407084a9749740) = box28422_1_gram3_run0 :=
  box28422_1_gram3_run0_eq

def box28422_1_gram3 : Tree 12 := .close 13 0xa920a287a974a893a072a29182912190927097407084a9749740
private theorem box28422_1_gram3_checked : box28422_1_gram3.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box28422_1_gram3_run (by decide +kernel)

def box28422_1_gram1 : Tree 12 := .split 3 0xa07297817120 4 7 (-109603744591010) box28422_1_gram2 box28422_1_gram3
private theorem box28422_1_gram1_checked : box28422_1_gram1.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box28422_1_gram1_run box28422_1_gram1_left_eq box28422_1_gram1_right_eq box28422_1_gram2_checked box28422_1_gram3_checked

private theorem box28422_1_gram4_run : box28422_1_gram0_right.bind (run row28422Orientation.signs 0 0x0) = box28422_1_gram0_right :=
  run_from_zero row28422Orientation.signs 0 box28422_1_gram0_right

private def box28422_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram0_right 0 0 4 7 (-109603744591010) false).map Grid.toRows)
private def box28422_1_gram4_left : Option (Grid 12) := box28422_1_gram4_leftRows.map Grid.ofRows
private theorem box28422_1_gram4_left_eq : splitChild? row28422Orientation.signs box28422_1_gram0_right 0 0 4 7 (-109603744591010) false = box28422_1_gram4_left := by decide +kernel

private def box28422_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram0_right 0 0 4 7 (-109603744591010) true).map Grid.toRows)
private def box28422_1_gram4_right : Option (Grid 12) := box28422_1_gram4_rightRows.map Grid.ofRows
private theorem box28422_1_gram4_right_eq : splitChild? row28422Orientation.signs box28422_1_gram0_right 0 0 4 7 (-109603744591010) true = box28422_1_gram4_right := by decide +kernel

private def box28422_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram4_left.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_1_gram5_run0 : Option (Grid 12) := box28422_1_gram5_run0Rows.map Grid.ofRows
private theorem box28422_1_gram5_run0_eq : (box28422_1_gram4_left.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_1_gram5_run0 := by decide +kernel

private theorem box28422_1_gram5_run : box28422_1_gram4_left.bind (run row28422Orientation.signs 1 0x97a4) = box28422_1_gram5_run0 :=
  box28422_1_gram5_run0_eq

private def box28422_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram5_run0 0 0 0 7 (157065249771694) false).map Grid.toRows)
private def box28422_1_gram5_left : Option (Grid 12) := box28422_1_gram5_leftRows.map Grid.ofRows
private theorem box28422_1_gram5_left_eq : splitChild? row28422Orientation.signs box28422_1_gram5_run0 0 0 0 7 (157065249771694) false = box28422_1_gram5_left := by decide +kernel

private def box28422_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram5_run0 0 0 0 7 (157065249771694) true).map Grid.toRows)
private def box28422_1_gram5_right : Option (Grid 12) := box28422_1_gram5_rightRows.map Grid.ofRows
private theorem box28422_1_gram5_right_eq : splitChild? row28422Orientation.signs box28422_1_gram5_run0 0 0 0 7 (157065249771694) true = box28422_1_gram5_right := by decide +kernel

private def box28422_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram5_left.bind (run row28422Orientation.signs 2 0x97817130))).map Grid.toRows)
private def box28422_1_gram6_run0 : Option (Grid 12) := box28422_1_gram6_run0Rows.map Grid.ofRows
private theorem box28422_1_gram6_run0_eq : (box28422_1_gram5_left.bind (run row28422Orientation.signs 2 0x97817130)) = box28422_1_gram6_run0 := by decide +kernel

private theorem box28422_1_gram6_run : box28422_1_gram5_left.bind (run row28422Orientation.signs 2 0x97817130) = box28422_1_gram6_run0 :=
  box28422_1_gram6_run0_eq

private def box28422_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram6_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box28422_1_gram6_left : Option (Grid 12) := box28422_1_gram6_leftRows.map Grid.ofRows
private theorem box28422_1_gram6_left_eq : splitChild? row28422Orientation.signs box28422_1_gram6_run0 0 0 4 7 (-157065249771695) false = box28422_1_gram6_left := by decide +kernel

private def box28422_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram6_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box28422_1_gram6_right : Option (Grid 12) := box28422_1_gram6_rightRows.map Grid.ofRows
private theorem box28422_1_gram6_right_eq : splitChild? row28422Orientation.signs box28422_1_gram6_run0 0 0 4 7 (-157065249771695) true = box28422_1_gram6_right := by decide +kernel

private def box28422_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram6_left.bind (run row28422Orientation.signs 24 0xb091b981b081b051b19898a7b1a5ba7575a35073739197a0a1907190a940a097a087a87597a4a97475a3978171907340))).map Grid.toRows)
private def box28422_1_gram7_run0 : Option (Grid 12) := box28422_1_gram7_run0Rows.map Grid.ofRows
private theorem box28422_1_gram7_run0_eq : (box28422_1_gram6_left.bind (run row28422Orientation.signs 24 0xb091b981b081b051b19898a7b1a5ba7575a35073739197a0a1907190a940a097a087a87597a4a97475a3978171907340)) = box28422_1_gram7_run0 := by decide +kernel

private theorem box28422_1_gram7_run : box28422_1_gram6_left.bind (run row28422Orientation.signs 24 0xb091b981b081b051b19898a7b1a5ba7575a35073739197a0a1907190a940a097a087a87597a4a97475a3978171907340) = box28422_1_gram7_run0 :=
  box28422_1_gram7_run0_eq

def box28422_1_gram7 : Tree 12 := .close 24 0xb091b981b081b051b19898a7b1a5ba7575a35073739197a0a1907190a940a097a087a87597a4a97475a3978171907340
private theorem box28422_1_gram7_checked : box28422_1_gram7.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box28422_1_gram7_run (by decide +kernel)

private def box28422_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram6_right.bind (run row28422Orientation.signs 6 0x71a4a194a9747190a9709740))).map Grid.toRows)
private def box28422_1_gram8_run0 : Option (Grid 12) := box28422_1_gram8_run0Rows.map Grid.ofRows
private theorem box28422_1_gram8_run0_eq : (box28422_1_gram6_right.bind (run row28422Orientation.signs 6 0x71a4a194a9747190a9709740)) = box28422_1_gram8_run0 := by decide +kernel

private theorem box28422_1_gram8_run : box28422_1_gram6_right.bind (run row28422Orientation.signs 6 0x71a4a194a9747190a9709740) = box28422_1_gram8_run0 :=
  box28422_1_gram8_run0_eq

def box28422_1_gram8 : Tree 12 := .close 6 0x71a4a194a9747190a9709740
private theorem box28422_1_gram8_checked : box28422_1_gram8.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box28422_1_gram8_run (by decide +kernel)

def box28422_1_gram6 : Tree 12 := .split 2 0x97817130 4 7 (-157065249771695) box28422_1_gram7 box28422_1_gram8
private theorem box28422_1_gram6_checked : box28422_1_gram6.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box28422_1_gram6_run box28422_1_gram6_left_eq box28422_1_gram6_right_eq box28422_1_gram7_checked box28422_1_gram8_checked

private def box28422_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram5_right.bind (run row28422Orientation.signs 3 0x978173207120))).map Grid.toRows)
private def box28422_1_gram9_run0 : Option (Grid 12) := box28422_1_gram9_run0Rows.map Grid.ofRows
private theorem box28422_1_gram9_run0_eq : (box28422_1_gram5_right.bind (run row28422Orientation.signs 3 0x978173207120)) = box28422_1_gram9_run0 := by decide +kernel

private theorem box28422_1_gram9_run : box28422_1_gram5_right.bind (run row28422Orientation.signs 3 0x978173207120) = box28422_1_gram9_run0 :=
  box28422_1_gram9_run0_eq

private def box28422_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram9_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box28422_1_gram9_left : Option (Grid 12) := box28422_1_gram9_leftRows.map Grid.ofRows
private theorem box28422_1_gram9_left_eq : splitChild? row28422Orientation.signs box28422_1_gram9_run0 0 0 4 7 (-157065249771695) false = box28422_1_gram9_left := by decide +kernel

private def box28422_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram9_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box28422_1_gram9_right : Option (Grid 12) := box28422_1_gram9_rightRows.map Grid.ofRows
private theorem box28422_1_gram9_right_eq : splitChild? row28422Orientation.signs box28422_1_gram9_run0 0 0 4 7 (-157065249771695) true = box28422_1_gram9_right := by decide +kernel

private def box28422_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram9_left.bind (run row28422Orientation.signs 32 0x71b5718475a3b7817190b19898a784a7b1a5ba7597a47394718475a3a89384938193b7819781748198717190a9407340a197a09797a4a09470947184a97484939781987171909740))).map Grid.toRows)
private def box28422_1_gram10_run0 : Option (Grid 12) := box28422_1_gram10_run0Rows.map Grid.ofRows
private theorem box28422_1_gram10_run0_eq : (box28422_1_gram9_left.bind (run row28422Orientation.signs 32 0x71b5718475a3b7817190b19898a784a7b1a5ba7597a47394718475a3a89384938193b7819781748198717190a9407340a197a09797a4a09470947184a97484939781987171909740)) = box28422_1_gram10_run0 := by decide +kernel

private def box28422_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram10_run0.bind (run row28422Orientation.signs 4 0x71b5718475a3b781))).map Grid.toRows)
private def box28422_1_gram10_run32 : Option (Grid 12) := box28422_1_gram10_run32Rows.map Grid.ofRows
private theorem box28422_1_gram10_run32_eq : (box28422_1_gram10_run0.bind (run row28422Orientation.signs 4 0x71b5718475a3b781)) = box28422_1_gram10_run32 := by decide +kernel

private theorem box28422_1_gram10_run : box28422_1_gram9_left.bind (run row28422Orientation.signs 36 0x71b5718475a3b7817190b19898a784a7b1a5ba7597a47394718475a3a89384938193b7819781748198717190a9407340a197a09797a4a09470947184a97484939781987171909740) = box28422_1_gram10_run32 :=
  run_from_eq row28422Orientation.signs 32 4 0x71b5718475a3b7817190b19898a784a7b1a5ba7597a47394718475a3a89384938193b7819781748198717190a9407340a197a09797a4a09470947184a97484939781987171909740 box28422_1_gram10_run0_eq (box28422_1_gram10_run32_eq)

def box28422_1_gram10 : Tree 12 := .close 36 0x71b5718475a3b7817190b19898a784a7b1a5ba7597a47394718475a3a89384938193b7819781748198717190a9407340a197a09797a4a09470947184a97484939781987171909740
private theorem box28422_1_gram10_checked : box28422_1_gram10.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box28422_1_gram10_run (by decide +kernel)

private def box28422_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram9_right.bind (run row28422Orientation.signs 28 0xa097b1a5a19454915091a940a09795a3a940a097978171a4a194a940a097a940a097a087a8939781a940a087a8937190a9749781719097a4))).map Grid.toRows)
private def box28422_1_gram11_run0 : Option (Grid 12) := box28422_1_gram11_run0Rows.map Grid.ofRows
private theorem box28422_1_gram11_run0_eq : (box28422_1_gram9_right.bind (run row28422Orientation.signs 28 0xa097b1a5a19454915091a940a09795a3a940a097978171a4a194a940a097a940a097a087a8939781a940a087a8937190a9749781719097a4)) = box28422_1_gram11_run0 := by decide +kernel

private theorem box28422_1_gram11_run : box28422_1_gram9_right.bind (run row28422Orientation.signs 28 0xa097b1a5a19454915091a940a09795a3a940a097978171a4a194a940a097a940a097a087a8939781a940a087a8937190a9749781719097a4) = box28422_1_gram11_run0 :=
  box28422_1_gram11_run0_eq

private def box28422_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram11_run0 0 0 0 7 (180796002362036) false).map Grid.toRows)
private def box28422_1_gram11_left : Option (Grid 12) := box28422_1_gram11_leftRows.map Grid.ofRows
private theorem box28422_1_gram11_left_eq : splitChild? row28422Orientation.signs box28422_1_gram11_run0 0 0 0 7 (180796002362036) false = box28422_1_gram11_left := by decide +kernel

private def box28422_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram11_run0 0 0 0 7 (180796002362036) true).map Grid.toRows)
private def box28422_1_gram11_right : Option (Grid 12) := box28422_1_gram11_rightRows.map Grid.ofRows
private theorem box28422_1_gram11_right_eq : splitChild? row28422Orientation.signs box28422_1_gram11_run0 0 0 0 7 (180796002362036) true = box28422_1_gram11_right := by decide +kernel

private def box28422_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram11_left.bind (run row28422Orientation.signs 22 0x98b1b981b971b1a5ba91ba51ba90a190a940a097b1a5ba90a190a940a097b084b481b451b0517190a9409740))).map Grid.toRows)
private def box28422_1_gram12_run0 : Option (Grid 12) := box28422_1_gram12_run0Rows.map Grid.ofRows
private theorem box28422_1_gram12_run0_eq : (box28422_1_gram11_left.bind (run row28422Orientation.signs 22 0x98b1b981b971b1a5ba91ba51ba90a190a940a097b1a5ba90a190a940a097b084b481b451b0517190a9409740)) = box28422_1_gram12_run0 := by decide +kernel

private theorem box28422_1_gram12_run : box28422_1_gram11_left.bind (run row28422Orientation.signs 22 0x98b1b981b971b1a5ba91ba51ba90a190a940a097b1a5ba90a190a940a097b084b481b451b0517190a9409740) = box28422_1_gram12_run0 :=
  box28422_1_gram12_run0_eq

def box28422_1_gram12 : Tree 12 := .close 22 0x98b1b981b971b1a5ba91ba51ba90a190a940a097b1a5ba90a190a940a097b084b481b451b0517190a9409740
private theorem box28422_1_gram12_checked : box28422_1_gram12.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box28422_1_gram12_run (by decide +kernel)

private def box28422_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram11_right.bind (run row28422Orientation.signs 16 0xb451b05154915091a087b1a595a3a893a940a1402130a087a893327073407320))).map Grid.toRows)
private def box28422_1_gram13_run0 : Option (Grid 12) := box28422_1_gram13_run0Rows.map Grid.ofRows
private theorem box28422_1_gram13_run0_eq : (box28422_1_gram11_right.bind (run row28422Orientation.signs 16 0xb451b05154915091a087b1a595a3a893a940a1402130a087a893327073407320)) = box28422_1_gram13_run0 := by decide +kernel

private theorem box28422_1_gram13_run : box28422_1_gram11_right.bind (run row28422Orientation.signs 16 0xb451b05154915091a087b1a595a3a893a940a1402130a087a893327073407320) = box28422_1_gram13_run0 :=
  box28422_1_gram13_run0_eq

private def box28422_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram13_run0 0 0 4 7 (-133334497181353) false).map Grid.toRows)
private def box28422_1_gram13_left : Option (Grid 12) := box28422_1_gram13_leftRows.map Grid.ofRows
private theorem box28422_1_gram13_left_eq : splitChild? row28422Orientation.signs box28422_1_gram13_run0 0 0 4 7 (-133334497181353) false = box28422_1_gram13_left := by decide +kernel

private def box28422_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram13_run0 0 0 4 7 (-133334497181353) true).map Grid.toRows)
private def box28422_1_gram13_right : Option (Grid 12) := box28422_1_gram13_rightRows.map Grid.ofRows
private theorem box28422_1_gram13_right_eq : splitChild? row28422Orientation.signs box28422_1_gram13_run0 0 0 4 7 (-133334497181353) true = box28422_1_gram13_right := by decide +kernel

private def box28422_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram13_left.bind (run row28422Orientation.signs 32 0xb983b372b962b732b781b281b398b296b1a5b98392832173ba91b3a5b1a592a0ba90a1907190a940a087b084a89384938271b451b051a940a087b1a55491a0915091978198719571b471a1907190a9402130ba757184807475a3a8938493a2739781987175907190327097407340))).map Grid.toRows)
private def box28422_1_gram14_run0 : Option (Grid 12) := box28422_1_gram14_run0Rows.map Grid.ofRows
private theorem box28422_1_gram14_run0_eq : (box28422_1_gram13_left.bind (run row28422Orientation.signs 32 0xb983b372b962b732b781b281b398b296b1a5b98392832173ba91b3a5b1a592a0ba90a1907190a940a087b084a89384938271b451b051a940a087b1a55491a0915091978198719571b471a1907190a9402130ba757184807475a3a8938493a2739781987175907190327097407340)) = box28422_1_gram14_run0 := by decide +kernel

private def box28422_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram14_run0.bind (run row28422Orientation.signs 23 0xb983b372b962b732b781b281b398b296b1a5b98392832173ba91b3a5b1a592a0ba90a1907190a940a087b084a893))).map Grid.toRows)
private def box28422_1_gram14_run32 : Option (Grid 12) := box28422_1_gram14_run32Rows.map Grid.ofRows
private theorem box28422_1_gram14_run32_eq : (box28422_1_gram14_run0.bind (run row28422Orientation.signs 23 0xb983b372b962b732b781b281b398b296b1a5b98392832173ba91b3a5b1a592a0ba90a1907190a940a087b084a893)) = box28422_1_gram14_run32 := by decide +kernel

private theorem box28422_1_gram14_run : box28422_1_gram13_left.bind (run row28422Orientation.signs 55 0xb983b372b962b732b781b281b398b296b1a5b98392832173ba91b3a5b1a592a0ba90a1907190a940a087b084a89384938271b451b051a940a087b1a55491a0915091978198719571b471a1907190a9402130ba757184807475a3a8938493a2739781987175907190327097407340) = box28422_1_gram14_run32 :=
  run_from_eq row28422Orientation.signs 32 23 0xb983b372b962b732b781b281b398b296b1a5b98392832173ba91b3a5b1a592a0ba90a1907190a940a087b084a89384938271b451b051a940a087b1a55491a0915091978198719571b471a1907190a9402130ba757184807475a3a8938493a2739781987175907190327097407340 box28422_1_gram14_run0_eq (box28422_1_gram14_run32_eq)

def box28422_1_gram14 : Tree 12 := .close 55 0xb983b372b962b732b781b281b398b296b1a5b98392832173ba91b3a5b1a592a0ba90a1907190a940a087b084a89384938271b451b051a940a087b1a55491a0915091978198719571b471a1907190a9402130ba757184807475a3a8938493a2739781987175907190327097407340
private theorem box28422_1_gram14_checked : box28422_1_gram14.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box28422_1_gram14_run (by decide +kernel)

private def box28422_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram13_right.bind (run row28422Orientation.signs 32 0x21b821b7b296b1a5b983ba91b781b3a5b1a5ba91ba90b1a5b084b471b451b0515041ba90a940b1a5b0845491b451ba90a097b1a595a3ba90a190a940b084a0749283b4718271719092709740))).map Grid.toRows)
private def box28422_1_gram15_run0 : Option (Grid 12) := box28422_1_gram15_run0Rows.map Grid.ofRows
private theorem box28422_1_gram15_run0_eq : (box28422_1_gram13_right.bind (run row28422Orientation.signs 32 0x21b821b7b296b1a5b983ba91b781b3a5b1a5ba91ba90b1a5b084b471b451b0515041ba90a940b1a5b0845491b451ba90a097b1a595a3ba90a190a940b084a0749283b4718271719092709740)) = box28422_1_gram15_run0 := by decide +kernel

private def box28422_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram15_run0.bind (run row28422Orientation.signs 6 0x21b821b7b296b1a5b983ba91))).map Grid.toRows)
private def box28422_1_gram15_run32 : Option (Grid 12) := box28422_1_gram15_run32Rows.map Grid.ofRows
private theorem box28422_1_gram15_run32_eq : (box28422_1_gram15_run0.bind (run row28422Orientation.signs 6 0x21b821b7b296b1a5b983ba91)) = box28422_1_gram15_run32 := by decide +kernel

private theorem box28422_1_gram15_run : box28422_1_gram13_right.bind (run row28422Orientation.signs 38 0x21b821b7b296b1a5b983ba91b781b3a5b1a5ba91ba90b1a5b084b471b451b0515041ba90a940b1a5b0845491b451ba90a097b1a595a3ba90a190a940b084a0749283b4718271719092709740) = box28422_1_gram15_run32 :=
  run_from_eq row28422Orientation.signs 32 6 0x21b821b7b296b1a5b983ba91b781b3a5b1a5ba91ba90b1a5b084b471b451b0515041ba90a940b1a5b0845491b451ba90a097b1a595a3ba90a190a940b084a0749283b4718271719092709740 box28422_1_gram15_run0_eq (box28422_1_gram15_run32_eq)

def box28422_1_gram15 : Tree 12 := .close 38 0x21b821b7b296b1a5b983ba91b781b3a5b1a5ba91ba90b1a5b084b471b451b0515041ba90a940b1a5b0845491b451ba90a097b1a595a3ba90a190a940b084a0749283b4718271719092709740
private theorem box28422_1_gram15_checked : box28422_1_gram15.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box28422_1_gram15_run (by decide +kernel)

def box28422_1_gram13 : Tree 12 := .split 16 0xb451b05154915091a087b1a595a3a893a940a1402130a087a893327073407320 4 7 (-133334497181353) box28422_1_gram14 box28422_1_gram15
private theorem box28422_1_gram13_checked : box28422_1_gram13.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box28422_1_gram13_run box28422_1_gram13_left_eq box28422_1_gram13_right_eq box28422_1_gram14_checked box28422_1_gram15_checked

def box28422_1_gram11 : Tree 12 := .split 28 0xa097b1a5a19454915091a940a09795a3a940a097978171a4a194a940a097a940a097a087a8939781a940a087a8937190a9749781719097a4 0 7 (180796002362036) box28422_1_gram12 box28422_1_gram13
private theorem box28422_1_gram11_checked : box28422_1_gram11.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box28422_1_gram11_run box28422_1_gram11_left_eq box28422_1_gram11_right_eq box28422_1_gram12_checked box28422_1_gram13_checked

def box28422_1_gram9 : Tree 12 := .split 3 0x978173207120 4 7 (-157065249771695) box28422_1_gram10 box28422_1_gram11
private theorem box28422_1_gram9_checked : box28422_1_gram9.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box28422_1_gram9_run box28422_1_gram9_left_eq box28422_1_gram9_right_eq box28422_1_gram10_checked box28422_1_gram11_checked

def box28422_1_gram5 : Tree 12 := .split 1 0x97a4 0 7 (157065249771694) box28422_1_gram6 box28422_1_gram9
private theorem box28422_1_gram5_checked : box28422_1_gram5.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box28422_1_gram5_run box28422_1_gram5_left_eq box28422_1_gram5_right_eq box28422_1_gram6_checked box28422_1_gram9_checked

private def box28422_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram4_right.bind (run row28422Orientation.signs 7 0x9781719097819740714071207084))).map Grid.toRows)
private def box28422_1_gram16_run0 : Option (Grid 12) := box28422_1_gram16_run0Rows.map Grid.ofRows
private theorem box28422_1_gram16_run0_eq : (box28422_1_gram4_right.bind (run row28422Orientation.signs 7 0x9781719097819740714071207084)) = box28422_1_gram16_run0 := by decide +kernel

private theorem box28422_1_gram16_run : box28422_1_gram4_right.bind (run row28422Orientation.signs 7 0x9781719097819740714071207084) = box28422_1_gram16_run0 :=
  box28422_1_gram16_run0_eq

private def box28422_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram16_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box28422_1_gram16_left : Option (Grid 12) := box28422_1_gram16_leftRows.map Grid.ofRows
private theorem box28422_1_gram16_left_eq : splitChild? row28422Orientation.signs box28422_1_gram16_run0 0 0 4 7 (-62142239410325) false = box28422_1_gram16_left := by decide +kernel

private def box28422_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_1_gram16_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box28422_1_gram16_right : Option (Grid 12) := box28422_1_gram16_rightRows.map Grid.ofRows
private theorem box28422_1_gram16_right_eq : splitChild? row28422Orientation.signs box28422_1_gram16_run0 0 0 4 7 (-62142239410325) true = box28422_1_gram16_right := by decide +kernel

private def box28422_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram16_left.bind (run row28422Orientation.signs 32 0xb1a5b162ba91b2818271ba51a19061902190a94060a96197a097b2969276b1a59271b9a0ba902190a9409740762060a9a697a0979276b084619376926072b06270919781b48198719271b4512190a94063a960a9a697a0979276b1a5769254a1a19071909270a940a0979276a9409740a097a087a974a893709197819871639071907184978171a4a194a974978171909740))).map Grid.toRows)
private def box28422_1_gram17_run0 : Option (Grid 12) := box28422_1_gram17_run0Rows.map Grid.ofRows
private theorem box28422_1_gram17_run0_eq : (box28422_1_gram16_left.bind (run row28422Orientation.signs 32 0xb1a5b162ba91b2818271ba51a19061902190a94060a96197a097b2969276b1a59271b9a0ba902190a9409740762060a9a697a0979276b084619376926072b06270919781b48198719271b4512190a94063a960a9a697a0979276b1a5769254a1a19071909270a940a0979276a9409740a097a087a974a893709197819871639071907184978171a4a194a974978171909740)) = box28422_1_gram17_run0 := by decide +kernel

private def box28422_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram17_run0.bind (run row28422Orientation.signs 32 0xb1a5b162ba91b2818271ba51a19061902190a94060a96197a097b2969276b1a59271b9a0ba902190a9409740762060a9a697a0979276b084619376926072b06270919781b48198719271b4512190a94063a9))).map Grid.toRows)
private def box28422_1_gram17_run32 : Option (Grid 12) := box28422_1_gram17_run32Rows.map Grid.ofRows
private theorem box28422_1_gram17_run32_eq : (box28422_1_gram17_run0.bind (run row28422Orientation.signs 32 0xb1a5b162ba91b2818271ba51a19061902190a94060a96197a097b2969276b1a59271b9a0ba902190a9409740762060a9a697a0979276b084619376926072b06270919781b48198719271b4512190a94063a9)) = box28422_1_gram17_run32 := by decide +kernel

private def box28422_1_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram17_run32.bind (run row28422Orientation.signs 9 0xb1a5b162ba91b2818271ba51a19061902190))).map Grid.toRows)
private def box28422_1_gram17_run64 : Option (Grid 12) := box28422_1_gram17_run64Rows.map Grid.ofRows
private theorem box28422_1_gram17_run64_eq : (box28422_1_gram17_run32.bind (run row28422Orientation.signs 9 0xb1a5b162ba91b2818271ba51a19061902190)) = box28422_1_gram17_run64 := by decide +kernel

private theorem box28422_1_gram17_run : box28422_1_gram16_left.bind (run row28422Orientation.signs 73 0xb1a5b162ba91b2818271ba51a19061902190a94060a96197a097b2969276b1a59271b9a0ba902190a9409740762060a9a697a0979276b084619376926072b06270919781b48198719271b4512190a94063a960a9a697a0979276b1a5769254a1a19071909270a940a0979276a9409740a097a087a974a893709197819871639071907184978171a4a194a974978171909740) = box28422_1_gram17_run64 :=
  run_from_eq row28422Orientation.signs 32 41 0xb1a5b162ba91b2818271ba51a19061902190a94060a96197a097b2969276b1a59271b9a0ba902190a9409740762060a9a697a0979276b084619376926072b06270919781b48198719271b4512190a94063a960a9a697a0979276b1a5769254a1a19071909270a940a0979276a9409740a097a087a974a893709197819871639071907184978171a4a194a974978171909740 box28422_1_gram17_run0_eq (run_from_eq row28422Orientation.signs 32 9 0xb1a5b162ba91b2818271ba51a19061902190a94060a96197a097b2969276b1a59271b9a0ba902190a9409740762060a9a697a0979276b084619376926072b06270919781b48198719271b4512190a94063a9 box28422_1_gram17_run32_eq (box28422_1_gram17_run64_eq))

def box28422_1_gram17 : Tree 12 := .close 73 0xb1a5b162ba91b2818271ba51a19061902190a94060a96197a097b2969276b1a59271b9a0ba902190a9409740762060a9a697a0979276b084619376926072b06270919781b48198719271b4512190a94063a960a9a697a0979276b1a5769254a1a19071909270a940a0979276a9409740a097a087a974a893709197819871639071907184978171a4a194a974978171909740
private theorem box28422_1_gram17_checked : box28422_1_gram17.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box28422_1_gram17_run (by decide +kernel)

private def box28422_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_1_gram16_right.bind (run row28422Orientation.signs 2 0x70848074))).map Grid.toRows)
private def box28422_1_gram18_run0 : Option (Grid 12) := box28422_1_gram18_run0Rows.map Grid.ofRows
private theorem box28422_1_gram18_run0_eq : (box28422_1_gram16_right.bind (run row28422Orientation.signs 2 0x70848074)) = box28422_1_gram18_run0 := by decide +kernel

private theorem box28422_1_gram18_run : box28422_1_gram16_right.bind (run row28422Orientation.signs 2 0x70848074) = box28422_1_gram18_run0 :=
  box28422_1_gram18_run0_eq

def box28422_1_gram18 : Tree 12 := .close 2 0x70848074
private theorem box28422_1_gram18_checked : box28422_1_gram18.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box28422_1_gram18_run (by decide +kernel)

def box28422_1_gram16 : Tree 12 := .split 7 0x9781719097819740714071207084 4 7 (-62142239410325) box28422_1_gram17 box28422_1_gram18
private theorem box28422_1_gram16_checked : box28422_1_gram16.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box28422_1_gram16_run box28422_1_gram16_left_eq box28422_1_gram16_right_eq box28422_1_gram17_checked box28422_1_gram18_checked

def box28422_1_gram4 : Tree 12 := .split 0 0x0 4 7 (-109603744591010) box28422_1_gram5 box28422_1_gram16
private theorem box28422_1_gram4_checked : box28422_1_gram4.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box28422_1_gram4_run box28422_1_gram4_left_eq box28422_1_gram4_right_eq box28422_1_gram5_checked box28422_1_gram16_checked

def box28422_1_gram0 : Tree 12 := .split 12 0x2130321085412130321054a3a153a0439043953121303210 0 7 (109603744591009) box28422_1_gram1 box28422_1_gram4
private theorem box28422_1_gram0_checked : box28422_1_gram0.checkToFrom row28422Orientation.signs (fun _ => false) box28422_1_start = true :=
  Tree.checkToFrom_split_eq box28422_1_gram0_run box28422_1_gram0_left_eq box28422_1_gram0_right_eq box28422_1_gram1_checked box28422_1_gram4_checked

def box28422_1 : CoherenceTree 12 := .box box28422_1_gram0

theorem box28422_1_checked : box28422_1.withAngles row28422Pattern row28422Orientation.signs row28422Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28422Pattern) (s := row28422Orientation.signs) (cuts := row28422Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box28422_1_gram0)
    box28422_1_start_eq box28422_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
