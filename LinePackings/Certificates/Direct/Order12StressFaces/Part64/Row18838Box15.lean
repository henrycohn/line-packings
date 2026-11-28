module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18838 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18838_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18838Pattern row18838Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box18838_15_start : Option (Grid 12) := box18838_15_startRows.map Grid.ofRows
private theorem box18838_15_start_eq : (some (angleStart row18838Pattern row18838Cuts (209329421742506, 209698857649439))) = box18838_15_start := by decide +kernel

private def box18838_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_start.bind (run row18838Orientation.signs 14 0x213032102153321021532130321082a6956392632153326021303210))).map Grid.toRows)
private def box18838_15_gram0_run0 : Option (Grid 12) := box18838_15_gram0_run0Rows.map Grid.ofRows
private theorem box18838_15_gram0_run0_eq : (box18838_15_start.bind (run row18838Orientation.signs 14 0x213032102153321021532130321082a6956392632153326021303210)) = box18838_15_gram0_run0 := by decide +kernel

private theorem box18838_15_gram0_run : box18838_15_start.bind (run row18838Orientation.signs 14 0x213032102153321021532130321082a6956392632153326021303210) = box18838_15_gram0_run0 :=
  box18838_15_gram0_run0_eq

private def box18838_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram0_run0 0 0 8 9 (113967486704656) false).map Grid.toRows)
private def box18838_15_gram0_left : Option (Grid 12) := box18838_15_gram0_leftRows.map Grid.ofRows
private theorem box18838_15_gram0_left_eq : splitChild? row18838Orientation.signs box18838_15_gram0_run0 0 0 8 9 (113967486704656) false = box18838_15_gram0_left := by decide +kernel

private def box18838_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram0_run0 0 0 8 9 (113967486704656) true).map Grid.toRows)
private def box18838_15_gram0_right : Option (Grid 12) := box18838_15_gram0_rightRows.map Grid.ofRows
private theorem box18838_15_gram0_right_eq : splitChild? row18838Orientation.signs box18838_15_gram0_run0 0 0 8 9 (113967486704656) true = box18838_15_gram0_right := by decide +kernel

private def box18838_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram0_left.bind (run row18838Orientation.signs 24 0x2130321021536032321021303210a2652153213032102153213032109063215321303210215321303210215321303210))).map Grid.toRows)
private def box18838_15_gram1_run0 : Option (Grid 12) := box18838_15_gram1_run0Rows.map Grid.ofRows
private theorem box18838_15_gram1_run0_eq : (box18838_15_gram0_left.bind (run row18838Orientation.signs 24 0x2130321021536032321021303210a2652153213032102153213032109063215321303210215321303210215321303210)) = box18838_15_gram1_run0 := by decide +kernel

private theorem box18838_15_gram1_run : box18838_15_gram0_left.bind (run row18838Orientation.signs 24 0x2130321021536032321021303210a2652153213032102153213032109063215321303210215321303210215321303210) = box18838_15_gram1_run0 :=
  box18838_15_gram1_run0_eq

private def box18838_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram1_run0 0 0 7 8 (115906242516301) false).map Grid.toRows)
private def box18838_15_gram1_left : Option (Grid 12) := box18838_15_gram1_leftRows.map Grid.ofRows
private theorem box18838_15_gram1_left_eq : splitChild? row18838Orientation.signs box18838_15_gram1_run0 0 0 7 8 (115906242516301) false = box18838_15_gram1_left := by decide +kernel

private def box18838_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram1_run0 0 0 7 8 (115906242516301) true).map Grid.toRows)
private def box18838_15_gram1_right : Option (Grid 12) := box18838_15_gram1_rightRows.map Grid.ofRows
private theorem box18838_15_gram1_right_eq : splitChild? row18838Orientation.signs box18838_15_gram1_run0 0 0 7 8 (115906242516301) true = box18838_15_gram1_right := by decide +kernel

private theorem box18838_15_gram2_run : box18838_15_gram1_left.bind (run row18838Orientation.signs 0 0x0) = box18838_15_gram1_left :=
  run_from_zero row18838Orientation.signs 0 box18838_15_gram1_left

private def box18838_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram1_left 0 0 8 9 (71921929329129) false).map Grid.toRows)
private def box18838_15_gram2_left : Option (Grid 12) := box18838_15_gram2_leftRows.map Grid.ofRows
private theorem box18838_15_gram2_left_eq : splitChild? row18838Orientation.signs box18838_15_gram1_left 0 0 8 9 (71921929329129) false = box18838_15_gram2_left := by decide +kernel

private def box18838_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram1_left 0 0 8 9 (71921929329129) true).map Grid.toRows)
private def box18838_15_gram2_right : Option (Grid 12) := box18838_15_gram2_rightRows.map Grid.ofRows
private theorem box18838_15_gram2_right_eq : splitChild? row18838Orientation.signs box18838_15_gram1_left 0 0 8 9 (71921929329129) true = box18838_15_gram2_right := by decide +kernel

private def box18838_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram2_left.bind (run row18838Orientation.signs 2 0x96846498))).map Grid.toRows)
private def box18838_15_gram3_run0 : Option (Grid 12) := box18838_15_gram3_run0Rows.map Grid.ofRows
private theorem box18838_15_gram3_run0_eq : (box18838_15_gram2_left.bind (run row18838Orientation.signs 2 0x96846498)) = box18838_15_gram3_run0 := by decide +kernel

private theorem box18838_15_gram3_run : box18838_15_gram2_left.bind (run row18838Orientation.signs 2 0x96846498) = box18838_15_gram3_run0 :=
  box18838_15_gram3_run0_eq

def box18838_15_gram3 : Tree 12 := .close 2 0x96846498
private theorem box18838_15_gram3_checked : box18838_15_gram3.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box18838_15_gram3_run (by decide +kernel)

private theorem box18838_15_gram4_run : box18838_15_gram2_right.bind (run row18838Orientation.signs 0 0x0) = box18838_15_gram2_right :=
  run_from_zero row18838Orientation.signs 0 box18838_15_gram2_right

private def box18838_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram2_right 0 0 7 8 (74830063046596) false).map Grid.toRows)
private def box18838_15_gram4_left : Option (Grid 12) := box18838_15_gram4_leftRows.map Grid.ofRows
private theorem box18838_15_gram4_left_eq : splitChild? row18838Orientation.signs box18838_15_gram2_right 0 0 7 8 (74830063046596) false = box18838_15_gram4_left := by decide +kernel

private def box18838_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram2_right 0 0 7 8 (74830063046596) true).map Grid.toRows)
private def box18838_15_gram4_right : Option (Grid 12) := box18838_15_gram4_rightRows.map Grid.ofRows
private theorem box18838_15_gram4_right_eq : splitChild? row18838Orientation.signs box18838_15_gram2_right 0 0 7 8 (74830063046596) true = box18838_15_gram4_right := by decide +kernel

private def box18838_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram4_left.bind (run row18838Orientation.signs 9 0xb38787b3b38787b3b38787b3b38787b3b387))).map Grid.toRows)
private def box18838_15_gram5_run0 : Option (Grid 12) := box18838_15_gram5_run0Rows.map Grid.ofRows
private theorem box18838_15_gram5_run0_eq : (box18838_15_gram4_left.bind (run row18838Orientation.signs 9 0xb38787b3b38787b3b38787b3b38787b3b387)) = box18838_15_gram5_run0 := by decide +kernel

private theorem box18838_15_gram5_run : box18838_15_gram4_left.bind (run row18838Orientation.signs 9 0xb38787b3b38787b3b38787b3b38787b3b387) = box18838_15_gram5_run0 :=
  box18838_15_gram5_run0_eq

def box18838_15_gram5 : Tree 12 := .close 9 0xb38787b3b38787b3b38787b3b38787b3b387
private theorem box18838_15_gram5_checked : box18838_15_gram5.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box18838_15_gram5_run (by decide +kernel)

private theorem box18838_15_gram6_run : box18838_15_gram4_right.bind (run row18838Orientation.signs 0 0x0) = box18838_15_gram4_right :=
  run_from_zero row18838Orientation.signs 0 box18838_15_gram4_right

private def box18838_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram4_right 0 0 8 9 (92944708016892) false).map Grid.toRows)
private def box18838_15_gram6_left : Option (Grid 12) := box18838_15_gram6_leftRows.map Grid.ofRows
private theorem box18838_15_gram6_left_eq : splitChild? row18838Orientation.signs box18838_15_gram4_right 0 0 8 9 (92944708016892) false = box18838_15_gram6_left := by decide +kernel

private def box18838_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram4_right 0 0 8 9 (92944708016892) true).map Grid.toRows)
private def box18838_15_gram6_right : Option (Grid 12) := box18838_15_gram6_rightRows.map Grid.ofRows
private theorem box18838_15_gram6_right_eq : splitChild? row18838Orientation.signs box18838_15_gram4_right 0 0 8 9 (92944708016892) true = box18838_15_gram6_right := by decide +kernel

private theorem box18838_15_gram7_run : box18838_15_gram6_left.bind (run row18838Orientation.signs 0 0x0) = box18838_15_gram6_left :=
  run_from_zero row18838Orientation.signs 0 box18838_15_gram6_left

private def box18838_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram6_left 0 0 7 8 (95368152781448) false).map Grid.toRows)
private def box18838_15_gram7_left : Option (Grid 12) := box18838_15_gram7_leftRows.map Grid.ofRows
private theorem box18838_15_gram7_left_eq : splitChild? row18838Orientation.signs box18838_15_gram6_left 0 0 7 8 (95368152781448) false = box18838_15_gram7_left := by decide +kernel

private def box18838_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram6_left 0 0 7 8 (95368152781448) true).map Grid.toRows)
private def box18838_15_gram7_right : Option (Grid 12) := box18838_15_gram7_rightRows.map Grid.ofRows
private theorem box18838_15_gram7_right_eq : splitChild? row18838Orientation.signs box18838_15_gram6_left 0 0 7 8 (95368152781448) true = box18838_15_gram7_right := by decide +kernel

private def box18838_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram7_left.bind (run row18838Orientation.signs 2 0xb3878173))).map Grid.toRows)
private def box18838_15_gram8_run0 : Option (Grid 12) := box18838_15_gram8_run0Rows.map Grid.ofRows
private theorem box18838_15_gram8_run0_eq : (box18838_15_gram7_left.bind (run row18838Orientation.signs 2 0xb3878173)) = box18838_15_gram8_run0 := by decide +kernel

private theorem box18838_15_gram8_run : box18838_15_gram7_left.bind (run row18838Orientation.signs 2 0xb3878173) = box18838_15_gram8_run0 :=
  box18838_15_gram8_run0_eq

private def box18838_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram8_run0 0 0 8 9 (82433318673010) false).map Grid.toRows)
private def box18838_15_gram8_left : Option (Grid 12) := box18838_15_gram8_leftRows.map Grid.ofRows
private theorem box18838_15_gram8_left_eq : splitChild? row18838Orientation.signs box18838_15_gram8_run0 0 0 8 9 (82433318673010) false = box18838_15_gram8_left := by decide +kernel

private def box18838_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram8_run0 0 0 8 9 (82433318673010) true).map Grid.toRows)
private def box18838_15_gram8_right : Option (Grid 12) := box18838_15_gram8_rightRows.map Grid.ofRows
private theorem box18838_15_gram8_right_eq : splitChild? row18838Orientation.signs box18838_15_gram8_run0 0 0 8 9 (82433318673010) true = box18838_15_gram8_right := by decide +kernel

private def box18838_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram8_left.bind (run row18838Orientation.signs 11 0x63212130321021636132321021636184817474986498))).map Grid.toRows)
private def box18838_15_gram9_run0 : Option (Grid 12) := box18838_15_gram9_run0Rows.map Grid.ofRows
private theorem box18838_15_gram9_run0_eq : (box18838_15_gram8_left.bind (run row18838Orientation.signs 11 0x63212130321021636132321021636184817474986498)) = box18838_15_gram9_run0 := by decide +kernel

private theorem box18838_15_gram9_run : box18838_15_gram8_left.bind (run row18838Orientation.signs 11 0x63212130321021636132321021636184817474986498) = box18838_15_gram9_run0 :=
  box18838_15_gram9_run0_eq

def box18838_15_gram9 : Tree 12 := .close 11 0x63212130321021636132321021636184817474986498
private theorem box18838_15_gram9_checked : box18838_15_gram9.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box18838_15_gram9_run (by decide +kernel)

private def box18838_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram8_right.bind (run row18838Orientation.signs 17 0x6321213032102163613232102163612060844031438743b761848174749864984398))).map Grid.toRows)
private def box18838_15_gram10_run0 : Option (Grid 12) := box18838_15_gram10_run0Rows.map Grid.ofRows
private theorem box18838_15_gram10_run0_eq : (box18838_15_gram8_right.bind (run row18838Orientation.signs 17 0x6321213032102163613232102163612060844031438743b761848174749864984398)) = box18838_15_gram10_run0 := by decide +kernel

private theorem box18838_15_gram10_run : box18838_15_gram8_right.bind (run row18838Orientation.signs 17 0x6321213032102163613232102163612060844031438743b761848174749864984398) = box18838_15_gram10_run0 :=
  box18838_15_gram10_run0_eq

def box18838_15_gram10 : Tree 12 := .close 17 0x6321213032102163613232102163612060844031438743b761848174749864984398
private theorem box18838_15_gram10_checked : box18838_15_gram10.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box18838_15_gram10_run (by decide +kernel)

def box18838_15_gram8 : Tree 12 := .split 2 0xb3878173 8 9 (82433318673010) box18838_15_gram9 box18838_15_gram10
private theorem box18838_15_gram8_checked : box18838_15_gram8.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box18838_15_gram8_run box18838_15_gram8_left_eq box18838_15_gram8_right_eq box18838_15_gram9_checked box18838_15_gram10_checked

private def box18838_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram7_right.bind (run row18838Orientation.signs 1 0xa798))).map Grid.toRows)
private def box18838_15_gram11_run0 : Option (Grid 12) := box18838_15_gram11_run0Rows.map Grid.ofRows
private theorem box18838_15_gram11_run0_eq : (box18838_15_gram7_right.bind (run row18838Orientation.signs 1 0xa798)) = box18838_15_gram11_run0 := by decide +kernel

private theorem box18838_15_gram11_run : box18838_15_gram7_right.bind (run row18838Orientation.signs 1 0xa798) = box18838_15_gram11_run0 :=
  box18838_15_gram11_run0_eq

private def box18838_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram11_run0 0 0 8 9 (82433318673010) false).map Grid.toRows)
private def box18838_15_gram11_left : Option (Grid 12) := box18838_15_gram11_leftRows.map Grid.ofRows
private theorem box18838_15_gram11_left_eq : splitChild? row18838Orientation.signs box18838_15_gram11_run0 0 0 8 9 (82433318673010) false = box18838_15_gram11_left := by decide +kernel

private def box18838_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram11_run0 0 0 8 9 (82433318673010) true).map Grid.toRows)
private def box18838_15_gram11_right : Option (Grid 12) := box18838_15_gram11_rightRows.map Grid.ofRows
private theorem box18838_15_gram11_right_eq : splitChild? row18838Orientation.signs box18838_15_gram11_run0 0 0 8 9 (82433318673010) true = box18838_15_gram11_right := by decide +kernel

private def box18838_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram11_left.bind (run row18838Orientation.signs 1 0x6498))).map Grid.toRows)
private def box18838_15_gram12_run0 : Option (Grid 12) := box18838_15_gram12_run0Rows.map Grid.ofRows
private theorem box18838_15_gram12_run0_eq : (box18838_15_gram11_left.bind (run row18838Orientation.signs 1 0x6498)) = box18838_15_gram12_run0 := by decide +kernel

private theorem box18838_15_gram12_run : box18838_15_gram11_left.bind (run row18838Orientation.signs 1 0x6498) = box18838_15_gram12_run0 :=
  box18838_15_gram12_run0_eq

private def box18838_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram12_run0 0 0 7 8 (105637197648874) false).map Grid.toRows)
private def box18838_15_gram12_left : Option (Grid 12) := box18838_15_gram12_leftRows.map Grid.ofRows
private theorem box18838_15_gram12_left_eq : splitChild? row18838Orientation.signs box18838_15_gram12_run0 0 0 7 8 (105637197648874) false = box18838_15_gram12_left := by decide +kernel

private def box18838_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram12_run0 0 0 7 8 (105637197648874) true).map Grid.toRows)
private def box18838_15_gram12_right : Option (Grid 12) := box18838_15_gram12_rightRows.map Grid.ofRows
private theorem box18838_15_gram12_right_eq : splitChild? row18838Orientation.signs box18838_15_gram12_run0 0 0 7 8 (105637197648874) true = box18838_15_gram12_right := by decide +kernel

private def box18838_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram12_left.bind (run row18838Orientation.signs 4 0xb6a8a8b7b3878173))).map Grid.toRows)
private def box18838_15_gram13_run0 : Option (Grid 12) := box18838_15_gram13_run0Rows.map Grid.ofRows
private theorem box18838_15_gram13_run0_eq : (box18838_15_gram12_left.bind (run row18838Orientation.signs 4 0xb6a8a8b7b3878173)) = box18838_15_gram13_run0 := by decide +kernel

private theorem box18838_15_gram13_run : box18838_15_gram12_left.bind (run row18838Orientation.signs 4 0xb6a8a8b7b3878173) = box18838_15_gram13_run0 :=
  box18838_15_gram13_run0_eq

private def box18838_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram13_run0 0 0 8 9 (77177624001069) false).map Grid.toRows)
private def box18838_15_gram13_left : Option (Grid 12) := box18838_15_gram13_leftRows.map Grid.ofRows
private theorem box18838_15_gram13_left_eq : splitChild? row18838Orientation.signs box18838_15_gram13_run0 0 0 8 9 (77177624001069) false = box18838_15_gram13_left := by decide +kernel

private def box18838_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram13_run0 0 0 8 9 (77177624001069) true).map Grid.toRows)
private def box18838_15_gram13_right : Option (Grid 12) := box18838_15_gram13_rightRows.map Grid.ofRows
private theorem box18838_15_gram13_right_eq : splitChild? row18838Orientation.signs box18838_15_gram13_run0 0 0 8 9 (77177624001069) true = box18838_15_gram13_right := by decide +kernel

private def box18838_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram13_left.bind (run row18838Orientation.signs 19 0x6321213061203210639893b7b9876084b974216380314031b487438743b66184817474986498))).map Grid.toRows)
private def box18838_15_gram14_run0 : Option (Grid 12) := box18838_15_gram14_run0Rows.map Grid.ofRows
private theorem box18838_15_gram14_run0_eq : (box18838_15_gram13_left.bind (run row18838Orientation.signs 19 0x6321213061203210639893b7b9876084b974216380314031b487438743b66184817474986498)) = box18838_15_gram14_run0 := by decide +kernel

private theorem box18838_15_gram14_run : box18838_15_gram13_left.bind (run row18838Orientation.signs 19 0x6321213061203210639893b7b9876084b974216380314031b487438743b66184817474986498) = box18838_15_gram14_run0 :=
  box18838_15_gram14_run0_eq

def box18838_15_gram14 : Tree 12 := .close 19 0x6321213061203210639893b7b9876084b974216380314031b487438743b66184817474986498
private theorem box18838_15_gram14_checked : box18838_15_gram14.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box18838_15_gram14_run (by decide +kernel)

private def box18838_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram13_right.bind (run row18838Orientation.signs 27 0x9362634232614231923061302130321063984398938742769384908472632163603140317698438743b6428676846184817474984398))).map Grid.toRows)
private def box18838_15_gram15_run0 : Option (Grid 12) := box18838_15_gram15_run0Rows.map Grid.ofRows
private theorem box18838_15_gram15_run0_eq : (box18838_15_gram13_right.bind (run row18838Orientation.signs 27 0x9362634232614231923061302130321063984398938742769384908472632163603140317698438743b6428676846184817474984398)) = box18838_15_gram15_run0 := by decide +kernel

private theorem box18838_15_gram15_run : box18838_15_gram13_right.bind (run row18838Orientation.signs 27 0x9362634232614231923061302130321063984398938742769384908472632163603140317698438743b6428676846184817474984398) = box18838_15_gram15_run0 :=
  box18838_15_gram15_run0_eq

def box18838_15_gram15 : Tree 12 := .close 27 0x9362634232614231923061302130321063984398938742769384908472632163603140317698438743b6428676846184817474984398
private theorem box18838_15_gram15_checked : box18838_15_gram15.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box18838_15_gram15_run (by decide +kernel)

def box18838_15_gram13 : Tree 12 := .split 4 0xb6a8a8b7b3878173 8 9 (77177624001069) box18838_15_gram14 box18838_15_gram15
private theorem box18838_15_gram13_checked : box18838_15_gram13.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box18838_15_gram13_run box18838_15_gram13_left_eq box18838_15_gram13_right_eq box18838_15_gram14_checked box18838_15_gram15_checked

private def box18838_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram12_right.bind (run row18838Orientation.signs 8 0xa8b7a3b743b6a476b6a8a7987698b387))).map Grid.toRows)
private def box18838_15_gram16_run0 : Option (Grid 12) := box18838_15_gram16_run0Rows.map Grid.ofRows
private theorem box18838_15_gram16_run0_eq : (box18838_15_gram12_right.bind (run row18838Orientation.signs 8 0xa8b7a3b743b6a476b6a8a7987698b387)) = box18838_15_gram16_run0 := by decide +kernel

private theorem box18838_15_gram16_run : box18838_15_gram12_right.bind (run row18838Orientation.signs 8 0xa8b7a3b743b6a476b6a8a7987698b387) = box18838_15_gram16_run0 :=
  box18838_15_gram16_run0_eq

private def box18838_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram16_run0 0 0 8 9 (77177624001069) false).map Grid.toRows)
private def box18838_15_gram16_left : Option (Grid 12) := box18838_15_gram16_leftRows.map Grid.ofRows
private theorem box18838_15_gram16_left_eq : splitChild? row18838Orientation.signs box18838_15_gram16_run0 0 0 8 9 (77177624001069) false = box18838_15_gram16_left := by decide +kernel

private def box18838_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram16_run0 0 0 8 9 (77177624001069) true).map Grid.toRows)
private def box18838_15_gram16_right : Option (Grid 12) := box18838_15_gram16_rightRows.map Grid.ofRows
private theorem box18838_15_gram16_right_eq : splitChild? row18838Orientation.signs box18838_15_gram16_run0 0 0 8 9 (77177624001069) true = box18838_15_gram16_right := by decide +kernel

private def box18838_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram16_left.bind (run row18838Orientation.signs 21 0x3295926495a3423121303210439893879384216343876184817474989286428682a3a25374a9a4986498))).map Grid.toRows)
private def box18838_15_gram17_run0 : Option (Grid 12) := box18838_15_gram17_run0Rows.map Grid.ofRows
private theorem box18838_15_gram17_run0_eq : (box18838_15_gram16_left.bind (run row18838Orientation.signs 21 0x3295926495a3423121303210439893879384216343876184817474989286428682a3a25374a9a4986498)) = box18838_15_gram17_run0 := by decide +kernel

private theorem box18838_15_gram17_run : box18838_15_gram16_left.bind (run row18838Orientation.signs 21 0x3295926495a3423121303210439893879384216343876184817474989286428682a3a25374a9a4986498) = box18838_15_gram17_run0 :=
  box18838_15_gram17_run0_eq

def box18838_15_gram17 : Tree 12 := .close 21 0x3295926495a3423121303210439893879384216343876184817474989286428682a3a25374a9a4986498
private theorem box18838_15_gram17_checked : box18838_15_gram17.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box18838_15_gram17_run (by decide +kernel)

private def box18838_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram16_right.bind (run row18838Orientation.signs 15 0x428672636398829692a382a3a25374a993a8a498a8b7a3b7a7987698a398))).map Grid.toRows)
private def box18838_15_gram18_run0 : Option (Grid 12) := box18838_15_gram18_run0Rows.map Grid.ofRows
private theorem box18838_15_gram18_run0_eq : (box18838_15_gram16_right.bind (run row18838Orientation.signs 15 0x428672636398829692a382a3a25374a993a8a498a8b7a3b7a7987698a398)) = box18838_15_gram18_run0 := by decide +kernel

private theorem box18838_15_gram18_run : box18838_15_gram16_right.bind (run row18838Orientation.signs 15 0x428672636398829692a382a3a25374a993a8a498a8b7a3b7a7987698a398) = box18838_15_gram18_run0 :=
  box18838_15_gram18_run0_eq

private def box18838_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram18_run0 0 0 7 8 (110771720082587) false).map Grid.toRows)
private def box18838_15_gram18_left : Option (Grid 12) := box18838_15_gram18_leftRows.map Grid.ofRows
private theorem box18838_15_gram18_left_eq : splitChild? row18838Orientation.signs box18838_15_gram18_run0 0 0 7 8 (110771720082587) false = box18838_15_gram18_left := by decide +kernel

private def box18838_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram18_run0 0 0 7 8 (110771720082587) true).map Grid.toRows)
private def box18838_15_gram18_right : Option (Grid 12) := box18838_15_gram18_rightRows.map Grid.ofRows
private theorem box18838_15_gram18_right_eq : splitChild? row18838Orientation.signs box18838_15_gram18_run0 0 0 7 8 (110771720082587) true = box18838_15_gram18_right := by decide +kernel

private def box18838_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram18_left.bind (run row18838Orientation.signs 17 0x6042423160314031213032104398938761848174217493a872a87498a8b7a3b7b387))).map Grid.toRows)
private def box18838_15_gram19_run0 : Option (Grid 12) := box18838_15_gram19_run0Rows.map Grid.ofRows
private theorem box18838_15_gram19_run0_eq : (box18838_15_gram18_left.bind (run row18838Orientation.signs 17 0x6042423160314031213032104398938761848174217493a872a87498a8b7a3b7b387)) = box18838_15_gram19_run0 := by decide +kernel

private theorem box18838_15_gram19_run : box18838_15_gram18_left.bind (run row18838Orientation.signs 17 0x6042423160314031213032104398938761848174217493a872a87498a8b7a3b7b387) = box18838_15_gram19_run0 :=
  box18838_15_gram19_run0_eq

def box18838_15_gram19 : Tree 12 := .close 17 0x6042423160314031213032104398938761848174217493a872a87498a8b7a3b7b387
private theorem box18838_15_gram19_checked : box18838_15_gram19.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box18838_15_gram19_run (by decide +kernel)

private def box18838_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram18_right.bind (run row18838Orientation.signs 28 0x312032a88296217492a3a253321093a872a87498a8b7a3b782964296928692a382a32163a25374a993a8a798a498a8b7a3b7b38761848174))).map Grid.toRows)
private def box18838_15_gram20_run0 : Option (Grid 12) := box18838_15_gram20_run0Rows.map Grid.ofRows
private theorem box18838_15_gram20_run0_eq : (box18838_15_gram18_right.bind (run row18838Orientation.signs 28 0x312032a88296217492a3a253321093a872a87498a8b7a3b782964296928692a382a32163a25374a993a8a798a498a8b7a3b7b38761848174)) = box18838_15_gram20_run0 := by decide +kernel

private theorem box18838_15_gram20_run : box18838_15_gram18_right.bind (run row18838Orientation.signs 28 0x312032a88296217492a3a253321093a872a87498a8b7a3b782964296928692a382a32163a25374a993a8a798a498a8b7a3b7b38761848174) = box18838_15_gram20_run0 :=
  box18838_15_gram20_run0_eq

def box18838_15_gram20 : Tree 12 := .close 28 0x312032a88296217492a3a253321093a872a87498a8b7a3b782964296928692a382a32163a25374a993a8a798a498a8b7a3b7b38761848174
private theorem box18838_15_gram20_checked : box18838_15_gram20.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box18838_15_gram20_run (by decide +kernel)

def box18838_15_gram18 : Tree 12 := .split 15 0x428672636398829692a382a3a25374a993a8a498a8b7a3b7a7987698a398 7 8 (110771720082587) box18838_15_gram19 box18838_15_gram20
private theorem box18838_15_gram18_checked : box18838_15_gram18.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box18838_15_gram18_run box18838_15_gram18_left_eq box18838_15_gram18_right_eq box18838_15_gram19_checked box18838_15_gram20_checked

def box18838_15_gram16 : Tree 12 := .split 8 0xa8b7a3b743b6a476b6a8a7987698b387 8 9 (77177624001069) box18838_15_gram17 box18838_15_gram18
private theorem box18838_15_gram16_checked : box18838_15_gram16.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box18838_15_gram16_run box18838_15_gram16_left_eq box18838_15_gram16_right_eq box18838_15_gram17_checked box18838_15_gram18_checked

def box18838_15_gram12 : Tree 12 := .split 1 0x6498 7 8 (105637197648874) box18838_15_gram13 box18838_15_gram16
private theorem box18838_15_gram12_checked : box18838_15_gram12.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box18838_15_gram12_run box18838_15_gram12_left_eq box18838_15_gram12_right_eq box18838_15_gram13_checked box18838_15_gram16_checked

private def box18838_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram11_right.bind (run row18838Orientation.signs 4 0xa7986498a3988296))).map Grid.toRows)
private def box18838_15_gram21_run0 : Option (Grid 12) := box18838_15_gram21_run0Rows.map Grid.ofRows
private theorem box18838_15_gram21_run0_eq : (box18838_15_gram11_right.bind (run row18838Orientation.signs 4 0xa7986498a3988296)) = box18838_15_gram21_run0 := by decide +kernel

private theorem box18838_15_gram21_run : box18838_15_gram11_right.bind (run row18838Orientation.signs 4 0xa7986498a3988296) = box18838_15_gram21_run0 :=
  box18838_15_gram21_run0_eq

private def box18838_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram21_run0 0 0 7 8 (105637197648874) false).map Grid.toRows)
private def box18838_15_gram21_left : Option (Grid 12) := box18838_15_gram21_leftRows.map Grid.ofRows
private theorem box18838_15_gram21_left_eq : splitChild? row18838Orientation.signs box18838_15_gram21_run0 0 0 7 8 (105637197648874) false = box18838_15_gram21_left := by decide +kernel

private def box18838_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram21_run0 0 0 7 8 (105637197648874) true).map Grid.toRows)
private def box18838_15_gram21_right : Option (Grid 12) := box18838_15_gram21_rightRows.map Grid.ofRows
private theorem box18838_15_gram21_right_eq : splitChild? row18838Orientation.signs box18838_15_gram21_run0 0 0 7 8 (105637197648874) true = box18838_15_gram21_right := by decide +kernel

private def box18838_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram21_left.bind (run row18838Orientation.signs 8 0xa476b6a87698a8b7a3b7b38781748173))).map Grid.toRows)
private def box18838_15_gram22_run0 : Option (Grid 12) := box18838_15_gram22_run0Rows.map Grid.ofRows
private theorem box18838_15_gram22_run0_eq : (box18838_15_gram21_left.bind (run row18838Orientation.signs 8 0xa476b6a87698a8b7a3b7b38781748173)) = box18838_15_gram22_run0 := by decide +kernel

private theorem box18838_15_gram22_run : box18838_15_gram21_left.bind (run row18838Orientation.signs 8 0xa476b6a87698a8b7a3b7b38781748173) = box18838_15_gram22_run0 :=
  box18838_15_gram22_run0_eq

private def box18838_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram22_run0 0 0 8 9 (87689013344951) false).map Grid.toRows)
private def box18838_15_gram22_left : Option (Grid 12) := box18838_15_gram22_leftRows.map Grid.ofRows
private theorem box18838_15_gram22_left_eq : splitChild? row18838Orientation.signs box18838_15_gram22_run0 0 0 8 9 (87689013344951) false = box18838_15_gram22_left := by decide +kernel

private def box18838_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram22_run0 0 0 8 9 (87689013344951) true).map Grid.toRows)
private def box18838_15_gram22_right : Option (Grid 12) := box18838_15_gram22_rightRows.map Grid.ofRows
private theorem box18838_15_gram22_right_eq : splitChild? row18838Orientation.signs box18838_15_gram22_run0 0 0 8 9 (87689013344951) true = box18838_15_gram22_right := by decide +kernel

private def box18838_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram22_left.bind (run row18838Orientation.signs 28 0x4286829492649261423121306120321043879184618460848174216340317498438743b6928642866184817482a3a25374a9a49864984398))).map Grid.toRows)
private def box18838_15_gram23_run0 : Option (Grid 12) := box18838_15_gram23_run0Rows.map Grid.ofRows
private theorem box18838_15_gram23_run0_eq : (box18838_15_gram22_left.bind (run row18838Orientation.signs 28 0x4286829492649261423121306120321043879184618460848174216340317498438743b6928642866184817482a3a25374a9a49864984398)) = box18838_15_gram23_run0 := by decide +kernel

private theorem box18838_15_gram23_run : box18838_15_gram22_left.bind (run row18838Orientation.signs 28 0x4286829492649261423121306120321043879184618460848174216340317498438743b6928642866184817482a3a25374a9a49864984398) = box18838_15_gram23_run0 :=
  box18838_15_gram23_run0_eq

def box18838_15_gram23 : Tree 12 := .close 28 0x4286829492649261423121306120321043879184618460848174216340317498438743b6928642866184817482a3a25374a9a49864984398
private theorem box18838_15_gram23_checked : box18838_15_gram23.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box18838_15_gram23_run (by decide +kernel)

private def box18838_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram22_right.bind (run row18838Orientation.signs 30 0x42969286829492849264423121303210438782969286428692a382a32163a253612074a993a8a4986398a8b7a3b743b66184608493a8a7986498a398))).map Grid.toRows)
private def box18838_15_gram24_run0 : Option (Grid 12) := box18838_15_gram24_run0Rows.map Grid.ofRows
private theorem box18838_15_gram24_run0_eq : (box18838_15_gram22_right.bind (run row18838Orientation.signs 30 0x42969286829492849264423121303210438782969286428692a382a32163a253612074a993a8a4986398a8b7a3b743b66184608493a8a7986498a398)) = box18838_15_gram24_run0 := by decide +kernel

private theorem box18838_15_gram24_run : box18838_15_gram22_right.bind (run row18838Orientation.signs 30 0x42969286829492849264423121303210438782969286428692a382a32163a253612074a993a8a4986398a8b7a3b743b66184608493a8a7986498a398) = box18838_15_gram24_run0 :=
  box18838_15_gram24_run0_eq

def box18838_15_gram24 : Tree 12 := .close 30 0x42969286829492849264423121303210438782969286428692a382a32163a253612074a993a8a4986398a8b7a3b743b66184608493a8a7986498a398
private theorem box18838_15_gram24_checked : box18838_15_gram24.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box18838_15_gram24_run (by decide +kernel)

def box18838_15_gram22 : Tree 12 := .split 8 0xa476b6a87698a8b7a3b7b38781748173 8 9 (87689013344951) box18838_15_gram23 box18838_15_gram24
private theorem box18838_15_gram22_checked : box18838_15_gram22.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box18838_15_gram22_run box18838_15_gram22_left_eq box18838_15_gram22_right_eq box18838_15_gram23_checked box18838_15_gram24_checked

private def box18838_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram21_right.bind (run row18838Orientation.signs 32 0x632032a8a39882969384608492a382a38073a2537042403143212130321072a832a843987298829642969286217492a382a3a253423174a993a872a8a4987298a8b7a3b743b6829642969286a47692a382a3a253b6a893a8a7987698a8b7a3b7b387))).map Grid.toRows)
private def box18838_15_gram25_run0 : Option (Grid 12) := box18838_15_gram25_run0Rows.map Grid.ofRows
private theorem box18838_15_gram25_run0_eq : (box18838_15_gram21_right.bind (run row18838Orientation.signs 32 0x632032a8a39882969384608492a382a38073a2537042403143212130321072a832a843987298829642969286217492a382a3a253423174a993a872a8a4987298a8b7a3b743b6829642969286a47692a382a3a253b6a893a8a7987698a8b7a3b7b387)) = box18838_15_gram25_run0 := by decide +kernel

private def box18838_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram25_run0.bind (run row18838Orientation.signs 17 0x632032a8a39882969384608492a382a38073a2537042403143212130321072a832a8))).map Grid.toRows)
private def box18838_15_gram25_run32 : Option (Grid 12) := box18838_15_gram25_run32Rows.map Grid.ofRows
private theorem box18838_15_gram25_run32_eq : (box18838_15_gram25_run0.bind (run row18838Orientation.signs 17 0x632032a8a39882969384608492a382a38073a2537042403143212130321072a832a8)) = box18838_15_gram25_run32 := by decide +kernel

private theorem box18838_15_gram25_run : box18838_15_gram21_right.bind (run row18838Orientation.signs 49 0x632032a8a39882969384608492a382a38073a2537042403143212130321072a832a843987298829642969286217492a382a3a253423174a993a872a8a4987298a8b7a3b743b6829642969286a47692a382a3a253b6a893a8a7987698a8b7a3b7b387) = box18838_15_gram25_run32 :=
  run_from_eq row18838Orientation.signs 32 17 0x632032a8a39882969384608492a382a38073a2537042403143212130321072a832a843987298829642969286217492a382a3a253423174a993a872a8a4987298a8b7a3b743b6829642969286a47692a382a3a253b6a893a8a7987698a8b7a3b7b387 box18838_15_gram25_run0_eq (box18838_15_gram25_run32_eq)

def box18838_15_gram25 : Tree 12 := .close 49 0x632032a8a39882969384608492a382a38073a2537042403143212130321072a832a843987298829642969286217492a382a3a253423174a993a872a8a4987298a8b7a3b743b6829642969286a47692a382a3a253b6a893a8a7987698a8b7a3b7b387
private theorem box18838_15_gram25_checked : box18838_15_gram25.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box18838_15_gram25_run (by decide +kernel)

def box18838_15_gram21 : Tree 12 := .split 4 0xa7986498a3988296 7 8 (105637197648874) box18838_15_gram22 box18838_15_gram25
private theorem box18838_15_gram21_checked : box18838_15_gram21.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box18838_15_gram21_run box18838_15_gram21_left_eq box18838_15_gram21_right_eq box18838_15_gram22_checked box18838_15_gram25_checked

def box18838_15_gram11 : Tree 12 := .split 1 0xa798 8 9 (82433318673010) box18838_15_gram12 box18838_15_gram21
private theorem box18838_15_gram11_checked : box18838_15_gram11.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box18838_15_gram11_run box18838_15_gram11_left_eq box18838_15_gram11_right_eq box18838_15_gram12_checked box18838_15_gram21_checked

def box18838_15_gram7 : Tree 12 := .split 0 0x0 7 8 (95368152781448) box18838_15_gram8 box18838_15_gram11
private theorem box18838_15_gram7_checked : box18838_15_gram7.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box18838_15_gram7_run box18838_15_gram7_left_eq box18838_15_gram7_right_eq box18838_15_gram8_checked box18838_15_gram11_checked

private def box18838_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram6_right.bind (run row18838Orientation.signs 5 0x612060846498a3989286))).map Grid.toRows)
private def box18838_15_gram26_run0 : Option (Grid 12) := box18838_15_gram26_run0Rows.map Grid.ofRows
private theorem box18838_15_gram26_run0_eq : (box18838_15_gram6_right.bind (run row18838Orientation.signs 5 0x612060846498a3989286)) = box18838_15_gram26_run0 := by decide +kernel

private theorem box18838_15_gram26_run : box18838_15_gram6_right.bind (run row18838Orientation.signs 5 0x612060846498a3989286) = box18838_15_gram26_run0 :=
  box18838_15_gram26_run0_eq

private def box18838_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram26_run0 0 0 7 8 (95368152781448) false).map Grid.toRows)
private def box18838_15_gram26_left : Option (Grid 12) := box18838_15_gram26_leftRows.map Grid.ofRows
private theorem box18838_15_gram26_left_eq : splitChild? row18838Orientation.signs box18838_15_gram26_run0 0 0 7 8 (95368152781448) false = box18838_15_gram26_left := by decide +kernel

private def box18838_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram26_run0 0 0 7 8 (95368152781448) true).map Grid.toRows)
private def box18838_15_gram26_right : Option (Grid 12) := box18838_15_gram26_rightRows.map Grid.ofRows
private theorem box18838_15_gram26_right_eq : splitChild? row18838Orientation.signs box18838_15_gram26_run0 0 0 7 8 (95368152781448) true = box18838_15_gram26_right := by decide +kernel

private def box18838_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram26_left.bind (run row18838Orientation.signs 5 0x76989184618481748173))).map Grid.toRows)
private def box18838_15_gram27_run0 : Option (Grid 12) := box18838_15_gram27_run0Rows.map Grid.ofRows
private theorem box18838_15_gram27_run0_eq : (box18838_15_gram26_left.bind (run row18838Orientation.signs 5 0x76989184618481748173)) = box18838_15_gram27_run0 := by decide +kernel

private theorem box18838_15_gram27_run : box18838_15_gram26_left.bind (run row18838Orientation.signs 5 0x76989184618481748173) = box18838_15_gram27_run0 :=
  box18838_15_gram27_run0_eq

private def box18838_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram27_run0 0 0 8 9 (103456097360774) false).map Grid.toRows)
private def box18838_15_gram27_left : Option (Grid 12) := box18838_15_gram27_leftRows.map Grid.ofRows
private theorem box18838_15_gram27_left_eq : splitChild? row18838Orientation.signs box18838_15_gram27_run0 0 0 8 9 (103456097360774) false = box18838_15_gram27_left := by decide +kernel

private def box18838_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram27_run0 0 0 8 9 (103456097360774) true).map Grid.toRows)
private def box18838_15_gram27_right : Option (Grid 12) := box18838_15_gram27_rightRows.map Grid.ofRows
private theorem box18838_15_gram27_right_eq : splitChild? row18838Orientation.signs box18838_15_gram27_run0 0 0 8 9 (103456097360774) true = box18838_15_gram27_right := by decide +kernel

private def box18838_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram27_left.bind (run row18838Orientation.signs 4 0x6120618460846498))).map Grid.toRows)
private def box18838_15_gram28_run0 : Option (Grid 12) := box18838_15_gram28_run0Rows.map Grid.ofRows
private theorem box18838_15_gram28_run0_eq : (box18838_15_gram27_left.bind (run row18838Orientation.signs 4 0x6120618460846498)) = box18838_15_gram28_run0 := by decide +kernel

private theorem box18838_15_gram28_run : box18838_15_gram27_left.bind (run row18838Orientation.signs 4 0x6120618460846498) = box18838_15_gram28_run0 :=
  box18838_15_gram28_run0_eq

private def box18838_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram28_run0 0 0 7 8 (85099107914022) false).map Grid.toRows)
private def box18838_15_gram28_left : Option (Grid 12) := box18838_15_gram28_leftRows.map Grid.ofRows
private theorem box18838_15_gram28_left_eq : splitChild? row18838Orientation.signs box18838_15_gram28_run0 0 0 7 8 (85099107914022) false = box18838_15_gram28_left := by decide +kernel

private def box18838_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram28_run0 0 0 7 8 (85099107914022) true).map Grid.toRows)
private def box18838_15_gram28_right : Option (Grid 12) := box18838_15_gram28_rightRows.map Grid.ofRows
private theorem box18838_15_gram28_right_eq : splitChild? row18838Orientation.signs box18838_15_gram28_run0 0 0 7 8 (85099107914022) true = box18838_15_gram28_right := by decide +kernel

private def box18838_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram28_left.bind (run row18838Orientation.signs 17 0x72617231723021303210769871982196768461847084817472637691749891848173))).map Grid.toRows)
private def box18838_15_gram29_run0 : Option (Grid 12) := box18838_15_gram29_run0Rows.map Grid.ofRows
private theorem box18838_15_gram29_run0_eq : (box18838_15_gram28_left.bind (run row18838Orientation.signs 17 0x72617231723021303210769871982196768461847084817472637691749891848173)) = box18838_15_gram29_run0 := by decide +kernel

private theorem box18838_15_gram29_run : box18838_15_gram28_left.bind (run row18838Orientation.signs 17 0x72617231723021303210769871982196768461847084817472637691749891848173) = box18838_15_gram29_run0 :=
  box18838_15_gram29_run0_eq

def box18838_15_gram29 : Tree 12 := .close 17 0x72617231723021303210769871982196768461847084817472637691749891848173
private theorem box18838_15_gram29_checked : box18838_15_gram29.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box18838_15_gram29_run (by decide +kernel)

private def box18838_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram28_right.bind (run row18838Orientation.signs 11 0x9261928682a3a253b6a8a8b7a3b7a476a7987698b387))).map Grid.toRows)
private def box18838_15_gram30_run0 : Option (Grid 12) := box18838_15_gram30_run0Rows.map Grid.ofRows
private theorem box18838_15_gram30_run0_eq : (box18838_15_gram28_right.bind (run row18838Orientation.signs 11 0x9261928682a3a253b6a8a8b7a3b7a476a7987698b387)) = box18838_15_gram30_run0 := by decide +kernel

private theorem box18838_15_gram30_run : box18838_15_gram28_right.bind (run row18838Orientation.signs 11 0x9261928682a3a253b6a8a8b7a3b7a476a7987698b387) = box18838_15_gram30_run0 :=
  box18838_15_gram30_run0_eq

private def box18838_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram30_run0 0 0 8 9 (98200402688833) false).map Grid.toRows)
private def box18838_15_gram30_left : Option (Grid 12) := box18838_15_gram30_leftRows.map Grid.ofRows
private theorem box18838_15_gram30_left_eq : splitChild? row18838Orientation.signs box18838_15_gram30_run0 0 0 8 9 (98200402688833) false = box18838_15_gram30_left := by decide +kernel

private def box18838_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram30_run0 0 0 8 9 (98200402688833) true).map Grid.toRows)
private def box18838_15_gram30_right : Option (Grid 12) := box18838_15_gram30_rightRows.map Grid.ofRows
private theorem box18838_15_gram30_right_eq : splitChild? row18838Orientation.signs box18838_15_gram30_run0 0 0 8 9 (98200402688833) true = box18838_15_gram30_right := by decide +kernel

private def box18838_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram30_left.bind (run row18838Orientation.signs 10 0x3261213061203210219691846184817474986498))).map Grid.toRows)
private def box18838_15_gram31_run0 : Option (Grid 12) := box18838_15_gram31_run0Rows.map Grid.ofRows
private theorem box18838_15_gram31_run0_eq : (box18838_15_gram30_left.bind (run row18838Orientation.signs 10 0x3261213061203210219691846184817474986498)) = box18838_15_gram31_run0 := by decide +kernel

private theorem box18838_15_gram31_run : box18838_15_gram30_left.bind (run row18838Orientation.signs 10 0x3261213061203210219691846184817474986498) = box18838_15_gram31_run0 :=
  box18838_15_gram31_run0_eq

def box18838_15_gram31 : Tree 12 := .close 10 0x3261213061203210219691846184817474986498
private theorem box18838_15_gram31_checked : box18838_15_gram31.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box18838_15_gram31_run (by decide +kernel)

private def box18838_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram30_right.bind (run row18838Orientation.signs 23 0x60424231603140314321213061203210438743b621964286918461846084817482a374a9a4986498a39843988296))).map Grid.toRows)
private def box18838_15_gram32_run0 : Option (Grid 12) := box18838_15_gram32_run0Rows.map Grid.ofRows
private theorem box18838_15_gram32_run0_eq : (box18838_15_gram30_right.bind (run row18838Orientation.signs 23 0x60424231603140314321213061203210438743b621964286918461846084817482a374a9a4986498a39843988296)) = box18838_15_gram32_run0 := by decide +kernel

private theorem box18838_15_gram32_run : box18838_15_gram30_right.bind (run row18838Orientation.signs 23 0x60424231603140314321213061203210438743b621964286918461846084817482a374a9a4986498a39843988296) = box18838_15_gram32_run0 :=
  box18838_15_gram32_run0_eq

def box18838_15_gram32 : Tree 12 := .close 23 0x60424231603140314321213061203210438743b621964286918461846084817482a374a9a4986498a39843988296
private theorem box18838_15_gram32_checked : box18838_15_gram32.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box18838_15_gram32_run (by decide +kernel)

def box18838_15_gram30 : Tree 12 := .split 11 0x9261928682a3a253b6a8a8b7a3b7a476a7987698b387 8 9 (98200402688833) box18838_15_gram31 box18838_15_gram32
private theorem box18838_15_gram30_checked : box18838_15_gram30.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box18838_15_gram30_run box18838_15_gram30_left_eq box18838_15_gram30_right_eq box18838_15_gram31_checked box18838_15_gram32_checked

def box18838_15_gram28 : Tree 12 := .split 4 0x6120618460846498 7 8 (85099107914022) box18838_15_gram29 box18838_15_gram30
private theorem box18838_15_gram28_checked : box18838_15_gram28.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box18838_15_gram28_run box18838_15_gram28_left_eq box18838_15_gram28_right_eq box18838_15_gram29_checked box18838_15_gram30_checked

private def box18838_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram27_right.bind (run row18838Orientation.signs 18 0x3261213061203210618481742163612074a9a498a8b7a476618460847691a79864989184))).map Grid.toRows)
private def box18838_15_gram33_run0 : Option (Grid 12) := box18838_15_gram33_run0Rows.map Grid.ofRows
private theorem box18838_15_gram33_run0_eq : (box18838_15_gram27_right.bind (run row18838Orientation.signs 18 0x3261213061203210618481742163612074a9a498a8b7a476618460847691a79864989184)) = box18838_15_gram33_run0 := by decide +kernel

private theorem box18838_15_gram33_run : box18838_15_gram27_right.bind (run row18838Orientation.signs 18 0x3261213061203210618481742163612074a9a498a8b7a476618460847691a79864989184) = box18838_15_gram33_run0 :=
  box18838_15_gram33_run0_eq

def box18838_15_gram33 : Tree 12 := .close 18 0x3261213061203210618481742163612074a9a498a8b7a476618460847691a79864989184
private theorem box18838_15_gram33_checked : box18838_15_gram33.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box18838_15_gram33_run (by decide +kernel)

def box18838_15_gram27 : Tree 12 := .split 5 0x76989184618481748173 8 9 (103456097360774) box18838_15_gram28 box18838_15_gram33
private theorem box18838_15_gram27_checked : box18838_15_gram27.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box18838_15_gram27_run box18838_15_gram27_left_eq box18838_15_gram27_right_eq box18838_15_gram28_checked box18838_15_gram33_checked

private def box18838_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram26_right.bind (run row18838Orientation.signs 19 0x428672a8829692537296928695a382a3a25393a8a8b7a3b743b6a476b6a8a7987698a897b387))).map Grid.toRows)
private def box18838_15_gram34_run0 : Option (Grid 12) := box18838_15_gram34_run0Rows.map Grid.ofRows
private theorem box18838_15_gram34_run0_eq : (box18838_15_gram26_right.bind (run row18838Orientation.signs 19 0x428672a8829692537296928695a382a3a25393a8a8b7a3b743b6a476b6a8a7987698a897b387)) = box18838_15_gram34_run0 := by decide +kernel

private theorem box18838_15_gram34_run : box18838_15_gram26_right.bind (run row18838Orientation.signs 19 0x428672a8829692537296928695a382a3a25393a8a8b7a3b743b6a476b6a8a7987698a897b387) = box18838_15_gram34_run0 :=
  box18838_15_gram34_run0_eq

private def box18838_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram34_run0 0 0 8 9 (103456097360774) false).map Grid.toRows)
private def box18838_15_gram34_left : Option (Grid 12) := box18838_15_gram34_leftRows.map Grid.ofRows
private theorem box18838_15_gram34_left_eq : splitChild? row18838Orientation.signs box18838_15_gram34_run0 0 0 8 9 (103456097360774) false = box18838_15_gram34_left := by decide +kernel

private def box18838_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram34_run0 0 0 8 9 (103456097360774) true).map Grid.toRows)
private def box18838_15_gram34_right : Option (Grid 12) := box18838_15_gram34_rightRows.map Grid.ofRows
private theorem box18838_15_gram34_right_eq : splitChild? row18838Orientation.signs box18838_15_gram34_run0 0 0 8 9 (103456097360774) true = box18838_15_gram34_right := by decide +kernel

private def box18838_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram34_left.bind (run row18838Orientation.signs 25 0xb064b0434062604260323241423140314321213032104398428682946084217442314031432174a993a8a498649843987298))).map Grid.toRows)
private def box18838_15_gram35_run0 : Option (Grid 12) := box18838_15_gram35_run0Rows.map Grid.ofRows
private theorem box18838_15_gram35_run0_eq : (box18838_15_gram34_left.bind (run row18838Orientation.signs 25 0xb064b0434062604260323241423140314321213032104398428682946084217442314031432174a993a8a498649843987298)) = box18838_15_gram35_run0 := by decide +kernel

private theorem box18838_15_gram35_run : box18838_15_gram34_left.bind (run row18838Orientation.signs 25 0xb064b0434062604260323241423140314321213032104398428682946084217442314031432174a993a8a498649843987298) = box18838_15_gram35_run0 :=
  box18838_15_gram35_run0_eq

def box18838_15_gram35 : Tree 12 := .close 25 0xb064b0434062604260323241423140314321213032104398428682946084217442314031432174a993a8a498649843987298
private theorem box18838_15_gram35_checked : box18838_15_gram35.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box18838_15_gram35_run (by decide +kernel)

private def box18838_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram34_right.bind (run row18838Orientation.signs 1 0xa798))).map Grid.toRows)
private def box18838_15_gram36_run0 : Option (Grid 12) := box18838_15_gram36_run0Rows.map Grid.ofRows
private theorem box18838_15_gram36_run0_eq : (box18838_15_gram34_right.bind (run row18838Orientation.signs 1 0xa798)) = box18838_15_gram36_run0 := by decide +kernel

private theorem box18838_15_gram36_run : box18838_15_gram34_right.bind (run row18838Orientation.signs 1 0xa798) = box18838_15_gram36_run0 :=
  box18838_15_gram36_run0_eq

def box18838_15_gram36 : Tree 12 := .close 1 0xa798
private theorem box18838_15_gram36_checked : box18838_15_gram36.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box18838_15_gram36_run (by decide +kernel)

def box18838_15_gram34 : Tree 12 := .split 19 0x428672a8829692537296928695a382a3a25393a8a8b7a3b743b6a476b6a8a7987698a897b387 8 9 (103456097360774) box18838_15_gram35 box18838_15_gram36
private theorem box18838_15_gram34_checked : box18838_15_gram34.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box18838_15_gram34_run box18838_15_gram34_left_eq box18838_15_gram34_right_eq box18838_15_gram35_checked box18838_15_gram36_checked

def box18838_15_gram26 : Tree 12 := .split 5 0x612060846498a3989286 7 8 (95368152781448) box18838_15_gram27 box18838_15_gram34
private theorem box18838_15_gram26_checked : box18838_15_gram26.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box18838_15_gram26_run box18838_15_gram26_left_eq box18838_15_gram26_right_eq box18838_15_gram27_checked box18838_15_gram34_checked

def box18838_15_gram6 : Tree 12 := .split 0 0x0 8 9 (92944708016892) box18838_15_gram7 box18838_15_gram26
private theorem box18838_15_gram6_checked : box18838_15_gram6.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box18838_15_gram6_run box18838_15_gram6_left_eq box18838_15_gram6_right_eq box18838_15_gram7_checked box18838_15_gram26_checked

def box18838_15_gram4 : Tree 12 := .split 0 0x0 7 8 (74830063046596) box18838_15_gram5 box18838_15_gram6
private theorem box18838_15_gram4_checked : box18838_15_gram4.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box18838_15_gram4_run box18838_15_gram4_left_eq box18838_15_gram4_right_eq box18838_15_gram5_checked box18838_15_gram6_checked

def box18838_15_gram2 : Tree 12 := .split 0 0x0 8 9 (71921929329129) box18838_15_gram3 box18838_15_gram4
private theorem box18838_15_gram2_checked : box18838_15_gram2.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box18838_15_gram2_run box18838_15_gram2_left_eq box18838_15_gram2_right_eq box18838_15_gram3_checked box18838_15_gram4_checked

private theorem box18838_15_gram37_run : box18838_15_gram1_right.bind (run row18838Orientation.signs 0 0x0) = box18838_15_gram1_right :=
  run_from_zero row18838Orientation.signs 0 box18838_15_gram1_right

private def box18838_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram1_right 0 0 8 9 (71921929329129) false).map Grid.toRows)
private def box18838_15_gram37_left : Option (Grid 12) := box18838_15_gram37_leftRows.map Grid.ofRows
private theorem box18838_15_gram37_left_eq : splitChild? row18838Orientation.signs box18838_15_gram1_right 0 0 8 9 (71921929329129) false = box18838_15_gram37_left := by decide +kernel

private def box18838_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram1_right 0 0 8 9 (71921929329129) true).map Grid.toRows)
private def box18838_15_gram37_right : Option (Grid 12) := box18838_15_gram37_rightRows.map Grid.ofRows
private theorem box18838_15_gram37_right_eq : splitChild? row18838Orientation.signs box18838_15_gram1_right 0 0 8 9 (71921929329129) true = box18838_15_gram37_right := by decide +kernel

private def box18838_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram37_left.bind (run row18838Orientation.signs 2 0x96846498))).map Grid.toRows)
private def box18838_15_gram38_run0 : Option (Grid 12) := box18838_15_gram38_run0Rows.map Grid.ofRows
private theorem box18838_15_gram38_run0_eq : (box18838_15_gram37_left.bind (run row18838Orientation.signs 2 0x96846498)) = box18838_15_gram38_run0 := by decide +kernel

private theorem box18838_15_gram38_run : box18838_15_gram37_left.bind (run row18838Orientation.signs 2 0x96846498) = box18838_15_gram38_run0 :=
  box18838_15_gram38_run0_eq

def box18838_15_gram38 : Tree 12 := .close 2 0x96846498
private theorem box18838_15_gram38_checked : box18838_15_gram38.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box18838_15_gram38_run (by decide +kernel)

private def box18838_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram37_right.bind (run row18838Orientation.signs 1 0xa798))).map Grid.toRows)
private def box18838_15_gram39_run0 : Option (Grid 12) := box18838_15_gram39_run0Rows.map Grid.ofRows
private theorem box18838_15_gram39_run0_eq : (box18838_15_gram37_right.bind (run row18838Orientation.signs 1 0xa798)) = box18838_15_gram39_run0 := by decide +kernel

private theorem box18838_15_gram39_run : box18838_15_gram37_right.bind (run row18838Orientation.signs 1 0xa798) = box18838_15_gram39_run0 :=
  box18838_15_gram39_run0_eq

private def box18838_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram39_run0 0 0 7 8 (156307891858616) false).map Grid.toRows)
private def box18838_15_gram39_left : Option (Grid 12) := box18838_15_gram39_leftRows.map Grid.ofRows
private theorem box18838_15_gram39_left_eq : splitChild? row18838Orientation.signs box18838_15_gram39_run0 0 0 7 8 (156307891858616) false = box18838_15_gram39_left := by decide +kernel

private def box18838_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram39_run0 0 0 7 8 (156307891858616) true).map Grid.toRows)
private def box18838_15_gram39_right : Option (Grid 12) := box18838_15_gram39_rightRows.map Grid.ofRows
private theorem box18838_15_gram39_right_eq : splitChild? row18838Orientation.signs box18838_15_gram39_run0 0 0 7 8 (156307891858616) true = box18838_15_gram39_right := by decide +kernel

private theorem box18838_15_gram40_run : box18838_15_gram39_left.bind (run row18838Orientation.signs 0 0x0) = box18838_15_gram39_left :=
  run_from_zero row18838Orientation.signs 0 box18838_15_gram39_left

private def box18838_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram39_left 0 0 8 9 (92944708016892) false).map Grid.toRows)
private def box18838_15_gram40_left : Option (Grid 12) := box18838_15_gram40_leftRows.map Grid.ofRows
private theorem box18838_15_gram40_left_eq : splitChild? row18838Orientation.signs box18838_15_gram39_left 0 0 8 9 (92944708016892) false = box18838_15_gram40_left := by decide +kernel

private def box18838_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram39_left 0 0 8 9 (92944708016892) true).map Grid.toRows)
private def box18838_15_gram40_right : Option (Grid 12) := box18838_15_gram40_rightRows.map Grid.ofRows
private theorem box18838_15_gram40_right_eq : splitChild? row18838Orientation.signs box18838_15_gram39_left 0 0 8 9 (92944708016892) true = box18838_15_gram40_right := by decide +kernel

private def box18838_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram40_left.bind (run row18838Orientation.signs 1 0x6498))).map Grid.toRows)
private def box18838_15_gram41_run0 : Option (Grid 12) := box18838_15_gram41_run0Rows.map Grid.ofRows
private theorem box18838_15_gram41_run0_eq : (box18838_15_gram40_left.bind (run row18838Orientation.signs 1 0x6498)) = box18838_15_gram41_run0 := by decide +kernel

private theorem box18838_15_gram41_run : box18838_15_gram40_left.bind (run row18838Orientation.signs 1 0x6498) = box18838_15_gram41_run0 :=
  box18838_15_gram41_run0_eq

private def box18838_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram41_run0 0 0 7 8 (136107067187458) false).map Grid.toRows)
private def box18838_15_gram41_left : Option (Grid 12) := box18838_15_gram41_leftRows.map Grid.ofRows
private theorem box18838_15_gram41_left_eq : splitChild? row18838Orientation.signs box18838_15_gram41_run0 0 0 7 8 (136107067187458) false = box18838_15_gram41_left := by decide +kernel

private def box18838_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram41_run0 0 0 7 8 (136107067187458) true).map Grid.toRows)
private def box18838_15_gram41_right : Option (Grid 12) := box18838_15_gram41_rightRows.map Grid.ofRows
private theorem box18838_15_gram41_right_eq : splitChild? row18838Orientation.signs box18838_15_gram41_run0 0 0 7 8 (136107067187458) true = box18838_15_gram41_right := by decide +kernel

private def box18838_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram41_left.bind (run row18838Orientation.signs 4 0xa4767698a3b7b387))).map Grid.toRows)
private def box18838_15_gram42_run0 : Option (Grid 12) := box18838_15_gram42_run0Rows.map Grid.ofRows
private theorem box18838_15_gram42_run0_eq : (box18838_15_gram41_left.bind (run row18838Orientation.signs 4 0xa4767698a3b7b387)) = box18838_15_gram42_run0 := by decide +kernel

private theorem box18838_15_gram42_run : box18838_15_gram41_left.bind (run row18838Orientation.signs 4 0xa4767698a3b7b387) = box18838_15_gram42_run0 :=
  box18838_15_gram42_run0_eq

private def box18838_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram42_run0 0 0 8 9 (82433318673010) false).map Grid.toRows)
private def box18838_15_gram42_left : Option (Grid 12) := box18838_15_gram42_leftRows.map Grid.ofRows
private theorem box18838_15_gram42_left_eq : splitChild? row18838Orientation.signs box18838_15_gram42_run0 0 0 8 9 (82433318673010) false = box18838_15_gram42_left := by decide +kernel

private def box18838_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram42_run0 0 0 8 9 (82433318673010) true).map Grid.toRows)
private def box18838_15_gram42_right : Option (Grid 12) := box18838_15_gram42_rightRows.map Grid.ofRows
private theorem box18838_15_gram42_right_eq : splitChild? row18838Orientation.signs box18838_15_gram42_run0 0 0 8 9 (82433318673010) true = box18838_15_gram42_right := by decide +kernel

private def box18838_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram42_left.bind (run row18838Orientation.signs 1 0x6498))).map Grid.toRows)
private def box18838_15_gram43_run0 : Option (Grid 12) := box18838_15_gram43_run0Rows.map Grid.ofRows
private theorem box18838_15_gram43_run0_eq : (box18838_15_gram42_left.bind (run row18838Orientation.signs 1 0x6498)) = box18838_15_gram43_run0 := by decide +kernel

private theorem box18838_15_gram43_run : box18838_15_gram42_left.bind (run row18838Orientation.signs 1 0x6498) = box18838_15_gram43_run0 :=
  box18838_15_gram43_run0_eq

private def box18838_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram43_run0 0 0 7 8 (126006654851879) false).map Grid.toRows)
private def box18838_15_gram43_left : Option (Grid 12) := box18838_15_gram43_leftRows.map Grid.ofRows
private theorem box18838_15_gram43_left_eq : splitChild? row18838Orientation.signs box18838_15_gram43_run0 0 0 7 8 (126006654851879) false = box18838_15_gram43_left := by decide +kernel

private def box18838_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_15_gram43_run0 0 0 7 8 (126006654851879) true).map Grid.toRows)
private def box18838_15_gram43_right : Option (Grid 12) := box18838_15_gram43_rightRows.map Grid.ofRows
private theorem box18838_15_gram43_right_eq : splitChild? row18838Orientation.signs box18838_15_gram43_run0 0 0 7 8 (126006654851879) true = box18838_15_gram43_right := by decide +kernel

private def box18838_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram43_left.bind (run row18838Orientation.signs 32 0x6042603242717241403143212130321074a972a88296429692866084217492a382a371838073a25381437042a4327241423140314321213032104286217482a372402130321042868174217471834231403172a84398729843b743b6829642969286817492a382a3a25374a9b6a893a8a498a8b7a3b7b3877083))).map Grid.toRows)
private def box18838_15_gram44_run0 : Option (Grid 12) := box18838_15_gram44_run0Rows.map Grid.ofRows
private theorem box18838_15_gram44_run0_eq : (box18838_15_gram43_left.bind (run row18838Orientation.signs 32 0x6042603242717241403143212130321074a972a88296429692866084217492a382a371838073a25381437042a4327241423140314321213032104286217482a372402130321042868174217471834231403172a84398729843b743b6829642969286817492a382a3a25374a9b6a893a8a498a8b7a3b7b3877083)) = box18838_15_gram44_run0 := by decide +kernel

private def box18838_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram44_run0.bind (run row18838Orientation.signs 29 0x6042603242717241403143212130321074a972a88296429692866084217492a382a371838073a25381437042a432724142314031432121303210))).map Grid.toRows)
private def box18838_15_gram44_run32 : Option (Grid 12) := box18838_15_gram44_run32Rows.map Grid.ofRows
private theorem box18838_15_gram44_run32_eq : (box18838_15_gram44_run0.bind (run row18838Orientation.signs 29 0x6042603242717241403143212130321074a972a88296429692866084217492a382a371838073a25381437042a432724142314031432121303210)) = box18838_15_gram44_run32 := by decide +kernel

private theorem box18838_15_gram44_run : box18838_15_gram43_left.bind (run row18838Orientation.signs 61 0x6042603242717241403143212130321074a972a88296429692866084217492a382a371838073a25381437042a4327241423140314321213032104286217482a372402130321042868174217471834231403172a84398729843b743b6829642969286817492a382a3a25374a9b6a893a8a498a8b7a3b7b3877083) = box18838_15_gram44_run32 :=
  run_from_eq row18838Orientation.signs 32 29 0x6042603242717241403143212130321074a972a88296429692866084217492a382a371838073a25381437042a4327241423140314321213032104286217482a372402130321042868174217471834231403172a84398729843b743b6829642969286817492a382a3a25374a9b6a893a8a498a8b7a3b7b3877083 box18838_15_gram44_run0_eq (box18838_15_gram44_run32_eq)

def box18838_15_gram44 : Tree 12 := .close 61 0x6042603242717241403143212130321074a972a88296429692866084217492a382a371838073a25381437042a4327241423140314321213032104286217482a372402130321042868174217471834231403172a84398729843b743b6829642969286817492a382a3a25374a9b6a893a8a498a8b7a3b7b3877083
private theorem box18838_15_gram44_checked : box18838_15_gram44.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box18838_15_gram44_run (by decide +kernel)

private def box18838_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram43_right.bind (run row18838Orientation.signs 24 0x321032a993a8a3b7a8972196928691848174617492a382a3a25374a9a7b8a3b87698a498a39893b7a897b987b3879387))).map Grid.toRows)
private def box18838_15_gram45_run0 : Option (Grid 12) := box18838_15_gram45_run0Rows.map Grid.ofRows
private theorem box18838_15_gram45_run0_eq : (box18838_15_gram43_right.bind (run row18838Orientation.signs 24 0x321032a993a8a3b7a8972196928691848174617492a382a3a25374a9a7b8a3b87698a498a39893b7a897b987b3879387)) = box18838_15_gram45_run0 := by decide +kernel

private theorem box18838_15_gram45_run : box18838_15_gram43_right.bind (run row18838Orientation.signs 24 0x321032a993a8a3b7a8972196928691848174617492a382a3a25374a9a7b8a3b87698a498a39893b7a897b987b3879387) = box18838_15_gram45_run0 :=
  box18838_15_gram45_run0_eq

def box18838_15_gram45 : Tree 12 := .close 24 0x321032a993a8a3b7a8972196928691848174617492a382a3a25374a9a7b8a3b87698a498a39893b7a897b987b3879387
private theorem box18838_15_gram45_checked : box18838_15_gram45.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box18838_15_gram45_run (by decide +kernel)

def box18838_15_gram43 : Tree 12 := .split 1 0x6498 7 8 (126006654851879) box18838_15_gram44 box18838_15_gram45
private theorem box18838_15_gram43_checked : box18838_15_gram43.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box18838_15_gram43_run box18838_15_gram43_left_eq box18838_15_gram43_right_eq box18838_15_gram44_checked box18838_15_gram45_checked

private def box18838_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram42_right.bind (run row18838Orientation.signs 14 0x4321213032a843b682964296928692a382a3a253b6a893a8a398a897))).map Grid.toRows)
private def box18838_15_gram46_run0 : Option (Grid 12) := box18838_15_gram46_run0Rows.map Grid.ofRows
private theorem box18838_15_gram46_run0_eq : (box18838_15_gram42_right.bind (run row18838Orientation.signs 14 0x4321213032a843b682964296928692a382a3a253b6a893a8a398a897)) = box18838_15_gram46_run0 := by decide +kernel

private theorem box18838_15_gram46_run : box18838_15_gram42_right.bind (run row18838Orientation.signs 14 0x4321213032a843b682964296928692a382a3a253b6a893a8a398a897) = box18838_15_gram46_run0 :=
  box18838_15_gram46_run0_eq

def box18838_15_gram46 : Tree 12 := .close 14 0x4321213032a843b682964296928692a382a3a253b6a893a8a398a897
private theorem box18838_15_gram46_checked : box18838_15_gram46.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box18838_15_gram46_run (by decide +kernel)

def box18838_15_gram42 : Tree 12 := .split 4 0xa4767698a3b7b387 8 9 (82433318673010) box18838_15_gram43 box18838_15_gram46
private theorem box18838_15_gram42_checked : box18838_15_gram42.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box18838_15_gram42_run box18838_15_gram42_left_eq box18838_15_gram42_right_eq box18838_15_gram43_checked box18838_15_gram46_checked

private def box18838_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram41_right.bind (run row18838Orientation.signs 1 0x9087))).map Grid.toRows)
private def box18838_15_gram47_run0 : Option (Grid 12) := box18838_15_gram47_run0Rows.map Grid.ofRows
private theorem box18838_15_gram47_run0_eq : (box18838_15_gram41_right.bind (run row18838Orientation.signs 1 0x9087)) = box18838_15_gram47_run0 := by decide +kernel

private theorem box18838_15_gram47_run : box18838_15_gram41_right.bind (run row18838Orientation.signs 1 0x9087) = box18838_15_gram47_run0 :=
  box18838_15_gram47_run0_eq

def box18838_15_gram47 : Tree 12 := .close 1 0x9087
private theorem box18838_15_gram47_checked : box18838_15_gram47.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box18838_15_gram47_run (by decide +kernel)

def box18838_15_gram41 : Tree 12 := .split 1 0x6498 7 8 (136107067187458) box18838_15_gram42 box18838_15_gram47
private theorem box18838_15_gram41_checked : box18838_15_gram41.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box18838_15_gram41_run box18838_15_gram41_left_eq box18838_15_gram41_right_eq box18838_15_gram42_checked box18838_15_gram47_checked

private def box18838_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram40_right.bind (run row18838Orientation.signs 1 0x9087))).map Grid.toRows)
private def box18838_15_gram48_run0 : Option (Grid 12) := box18838_15_gram48_run0Rows.map Grid.ofRows
private theorem box18838_15_gram48_run0_eq : (box18838_15_gram40_right.bind (run row18838Orientation.signs 1 0x9087)) = box18838_15_gram48_run0 := by decide +kernel

private theorem box18838_15_gram48_run : box18838_15_gram40_right.bind (run row18838Orientation.signs 1 0x9087) = box18838_15_gram48_run0 :=
  box18838_15_gram48_run0_eq

def box18838_15_gram48 : Tree 12 := .close 1 0x9087
private theorem box18838_15_gram48_checked : box18838_15_gram48.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box18838_15_gram48_run (by decide +kernel)

def box18838_15_gram40 : Tree 12 := .split 0 0x0 8 9 (92944708016892) box18838_15_gram41 box18838_15_gram48
private theorem box18838_15_gram40_checked : box18838_15_gram40.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box18838_15_gram40_run box18838_15_gram40_left_eq box18838_15_gram40_right_eq box18838_15_gram41_checked box18838_15_gram48_checked

private def box18838_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram39_right.bind (run row18838Orientation.signs 2 0x84767684))).map Grid.toRows)
private def box18838_15_gram49_run0 : Option (Grid 12) := box18838_15_gram49_run0Rows.map Grid.ofRows
private theorem box18838_15_gram49_run0_eq : (box18838_15_gram39_right.bind (run row18838Orientation.signs 2 0x84767684)) = box18838_15_gram49_run0 := by decide +kernel

private theorem box18838_15_gram49_run : box18838_15_gram39_right.bind (run row18838Orientation.signs 2 0x84767684) = box18838_15_gram49_run0 :=
  box18838_15_gram49_run0_eq

def box18838_15_gram49 : Tree 12 := .close 2 0x84767684
private theorem box18838_15_gram49_checked : box18838_15_gram49.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box18838_15_gram49_run (by decide +kernel)

def box18838_15_gram39 : Tree 12 := .split 1 0xa798 7 8 (156307891858616) box18838_15_gram40 box18838_15_gram49
private theorem box18838_15_gram39_checked : box18838_15_gram39.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box18838_15_gram39_run box18838_15_gram39_left_eq box18838_15_gram39_right_eq box18838_15_gram40_checked box18838_15_gram49_checked

def box18838_15_gram37 : Tree 12 := .split 0 0x0 8 9 (71921929329129) box18838_15_gram38 box18838_15_gram39
private theorem box18838_15_gram37_checked : box18838_15_gram37.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box18838_15_gram37_run box18838_15_gram37_left_eq box18838_15_gram37_right_eq box18838_15_gram38_checked box18838_15_gram39_checked

def box18838_15_gram1 : Tree 12 := .split 24 0x2130321021536032321021303210a2652153213032102153213032109063215321303210215321303210215321303210 7 8 (115906242516301) box18838_15_gram2 box18838_15_gram37
private theorem box18838_15_gram1_checked : box18838_15_gram1.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box18838_15_gram1_run box18838_15_gram1_left_eq box18838_15_gram1_right_eq box18838_15_gram2_checked box18838_15_gram37_checked

private def box18838_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram0_right.bind (run row18838Orientation.signs 32 0x432142802130321032a843b682964296a286928482a32193a2534231b6402130321093a843b682969286928482a3a8932193b0736032423121303210b6a893a843b6829642969286918482a3a89381937093a25321539230213042103210b6a893a8a89321532130321093a86498908498a3a89321532130321093a8a3b7a265a798b398a398a8969083215321303210))).map Grid.toRows)
private def box18838_15_gram50_run0 : Option (Grid 12) := box18838_15_gram50_run0Rows.map Grid.ofRows
private theorem box18838_15_gram50_run0_eq : (box18838_15_gram0_right.bind (run row18838Orientation.signs 32 0x432142802130321032a843b682964296a286928482a32193a2534231b6402130321093a843b682969286928482a3a8932193b0736032423121303210b6a893a843b6829642969286918482a3a89381937093a25321539230213042103210b6a893a8a89321532130321093a86498908498a3a89321532130321093a8a3b7a265a798b398a398a8969083215321303210)) = box18838_15_gram50_run0 := by decide +kernel

private def box18838_15_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram50_run0.bind (run row18838Orientation.signs 32 0x432142802130321032a843b682964296a286928482a32193a2534231b6402130321093a843b682969286928482a3a8932193b0736032423121303210b6a893a843b6829642969286918482a3a8938193))).map Grid.toRows)
private def box18838_15_gram50_run32 : Option (Grid 12) := box18838_15_gram50_run32Rows.map Grid.ofRows
private theorem box18838_15_gram50_run32_eq : (box18838_15_gram50_run0.bind (run row18838Orientation.signs 32 0x432142802130321032a843b682964296a286928482a32193a2534231b6402130321093a843b682969286928482a3a8932193b0736032423121303210b6a893a843b6829642969286918482a3a8938193)) = box18838_15_gram50_run32 := by decide +kernel

private def box18838_15_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_15_gram50_run32.bind (run row18838Orientation.signs 8 0x432142802130321032a843b682964296))).map Grid.toRows)
private def box18838_15_gram50_run64 : Option (Grid 12) := box18838_15_gram50_run64Rows.map Grid.ofRows
private theorem box18838_15_gram50_run64_eq : (box18838_15_gram50_run32.bind (run row18838Orientation.signs 8 0x432142802130321032a843b682964296)) = box18838_15_gram50_run64 := by decide +kernel

private theorem box18838_15_gram50_run : box18838_15_gram0_right.bind (run row18838Orientation.signs 72 0x432142802130321032a843b682964296a286928482a32193a2534231b6402130321093a843b682969286928482a3a8932193b0736032423121303210b6a893a843b6829642969286918482a3a89381937093a25321539230213042103210b6a893a8a89321532130321093a86498908498a3a89321532130321093a8a3b7a265a798b398a398a8969083215321303210) = box18838_15_gram50_run64 :=
  run_from_eq row18838Orientation.signs 32 40 0x432142802130321032a843b682964296a286928482a32193a2534231b6402130321093a843b682969286928482a3a8932193b0736032423121303210b6a893a843b6829642969286918482a3a89381937093a25321539230213042103210b6a893a8a89321532130321093a86498908498a3a89321532130321093a8a3b7a265a798b398a398a8969083215321303210 box18838_15_gram50_run0_eq (run_from_eq row18838Orientation.signs 32 8 0x432142802130321032a843b682964296a286928482a32193a2534231b6402130321093a843b682969286928482a3a8932193b0736032423121303210b6a893a843b6829642969286918482a3a8938193 box18838_15_gram50_run32_eq (box18838_15_gram50_run64_eq))

def box18838_15_gram50 : Tree 12 := .close 72 0x432142802130321032a843b682964296a286928482a32193a2534231b6402130321093a843b682969286928482a3a8932193b0736032423121303210b6a893a843b6829642969286918482a3a89381937093a25321539230213042103210b6a893a8a89321532130321093a86498908498a3a89321532130321093a8a3b7a265a798b398a398a8969083215321303210
private theorem box18838_15_gram50_checked : box18838_15_gram50.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box18838_15_gram50_run (by decide +kernel)

def box18838_15_gram0 : Tree 12 := .split 14 0x213032102153321021532130321082a6956392632153326021303210 8 9 (113967486704656) box18838_15_gram1 box18838_15_gram50
private theorem box18838_15_gram0_checked : box18838_15_gram0.checkToFrom row18838Orientation.signs (fun _ => false) box18838_15_start = true :=
  Tree.checkToFrom_split_eq box18838_15_gram0_run box18838_15_gram0_left_eq box18838_15_gram0_right_eq box18838_15_gram1_checked box18838_15_gram50_checked

def box18838_15 : CoherenceTree 12 := .box box18838_15_gram0

theorem box18838_15_checked : box18838_15.withAngles row18838Pattern row18838Orientation.signs row18838Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18838Pattern) (s := row18838Orientation.signs) (cuts := row18838Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box18838_15_gram0)
    box18838_15_start_eq box18838_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
