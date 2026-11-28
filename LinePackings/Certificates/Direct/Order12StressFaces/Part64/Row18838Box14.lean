module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18838 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18838_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18838Pattern row18838Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box18838_14_start : Option (Grid 12) := box18838_14_startRows.map Grid.ofRows
private theorem box18838_14_start_eq : (some (angleStart row18838Pattern row18838Cuts (208959985835573, 209329421742506))) = box18838_14_start := by decide +kernel

private def box18838_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_start.bind (run row18838Orientation.signs 14 0x21532130321021532130321021303210926372632153753132602130))).map Grid.toRows)
private def box18838_14_gram0_run0 : Option (Grid 12) := box18838_14_gram0_run0Rows.map Grid.ofRows
private theorem box18838_14_gram0_run0_eq : (box18838_14_start.bind (run row18838Orientation.signs 14 0x21532130321021532130321021303210926372632153753132602130)) = box18838_14_gram0_run0 := by decide +kernel

private theorem box18838_14_gram0_run : box18838_14_start.bind (run row18838Orientation.signs 14 0x21532130321021532130321021303210926372632153753132602130) = box18838_14_gram0_run0 :=
  box18838_14_gram0_run0_eq

private def box18838_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram0_run0 0 0 8 9 (113890835932555) false).map Grid.toRows)
private def box18838_14_gram0_left : Option (Grid 12) := box18838_14_gram0_leftRows.map Grid.ofRows
private theorem box18838_14_gram0_left_eq : splitChild? row18838Orientation.signs box18838_14_gram0_run0 0 0 8 9 (113890835932555) false = box18838_14_gram0_left := by decide +kernel

private def box18838_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram0_run0 0 0 8 9 (113890835932555) true).map Grid.toRows)
private def box18838_14_gram0_right : Option (Grid 12) := box18838_14_gram0_rightRows.map Grid.ofRows
private theorem box18838_14_gram0_right_eq : splitChild? row18838Orientation.signs box18838_14_gram0_run0 0 0 8 9 (113890835932555) true = box18838_14_gram0_right := by decide +kernel

private def box18838_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram0_left.bind (run row18838Orientation.signs 20 0x21303210a26521536032213032102153213032109063215321303210215321303210215321303210))).map Grid.toRows)
private def box18838_14_gram1_run0 : Option (Grid 12) := box18838_14_gram1_run0Rows.map Grid.ofRows
private theorem box18838_14_gram1_run0_eq : (box18838_14_gram0_left.bind (run row18838Orientation.signs 20 0x21303210a26521536032213032102153213032109063215321303210215321303210215321303210)) = box18838_14_gram1_run0 := by decide +kernel

private theorem box18838_14_gram1_run : box18838_14_gram0_left.bind (run row18838Orientation.signs 20 0x21303210a26521536032213032102153213032109063215321303210215321303210215321303210) = box18838_14_gram1_run0 :=
  box18838_14_gram1_run0_eq

private def box18838_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram1_run0 0 0 7 8 (115860414218537) false).map Grid.toRows)
private def box18838_14_gram1_left : Option (Grid 12) := box18838_14_gram1_leftRows.map Grid.ofRows
private theorem box18838_14_gram1_left_eq : splitChild? row18838Orientation.signs box18838_14_gram1_run0 0 0 7 8 (115860414218537) false = box18838_14_gram1_left := by decide +kernel

private def box18838_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram1_run0 0 0 7 8 (115860414218537) true).map Grid.toRows)
private def box18838_14_gram1_right : Option (Grid 12) := box18838_14_gram1_rightRows.map Grid.ofRows
private theorem box18838_14_gram1_right_eq : splitChild? row18838Orientation.signs box18838_14_gram1_run0 0 0 7 8 (115860414218537) true = box18838_14_gram1_right := by decide +kernel

private def box18838_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram1_left.bind (run row18838Orientation.signs 1 0x8173))).map Grid.toRows)
private def box18838_14_gram2_run0 : Option (Grid 12) := box18838_14_gram2_run0Rows.map Grid.ofRows
private theorem box18838_14_gram2_run0_eq : (box18838_14_gram1_left.bind (run row18838Orientation.signs 1 0x8173)) = box18838_14_gram2_run0 := by decide +kernel

private theorem box18838_14_gram2_run : box18838_14_gram1_left.bind (run row18838Orientation.signs 1 0x8173) = box18838_14_gram2_run0 :=
  box18838_14_gram2_run0_eq

private def box18838_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram2_run0 0 0 8 9 (71334599095632) false).map Grid.toRows)
private def box18838_14_gram2_left : Option (Grid 12) := box18838_14_gram2_leftRows.map Grid.ofRows
private theorem box18838_14_gram2_left_eq : splitChild? row18838Orientation.signs box18838_14_gram2_run0 0 0 8 9 (71334599095632) false = box18838_14_gram2_left := by decide +kernel

private def box18838_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram2_run0 0 0 8 9 (71334599095632) true).map Grid.toRows)
private def box18838_14_gram2_right : Option (Grid 12) := box18838_14_gram2_rightRows.map Grid.ofRows
private theorem box18838_14_gram2_right_eq : splitChild? row18838Orientation.signs box18838_14_gram2_run0 0 0 8 9 (71334599095632) true = box18838_14_gram2_right := by decide +kernel

private def box18838_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram2_left.bind (run row18838Orientation.signs 2 0x96846498))).map Grid.toRows)
private def box18838_14_gram3_run0 : Option (Grid 12) := box18838_14_gram3_run0Rows.map Grid.ofRows
private theorem box18838_14_gram3_run0_eq : (box18838_14_gram2_left.bind (run row18838Orientation.signs 2 0x96846498)) = box18838_14_gram3_run0 := by decide +kernel

private theorem box18838_14_gram3_run : box18838_14_gram2_left.bind (run row18838Orientation.signs 2 0x96846498) = box18838_14_gram3_run0 :=
  box18838_14_gram3_run0_eq

def box18838_14_gram3 : Tree 12 := .close 2 0x96846498
private theorem box18838_14_gram3_checked : box18838_14_gram3.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box18838_14_gram3_run (by decide +kernel)

private def box18838_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram2_right.bind (run row18838Orientation.signs 2 0x64988296))).map Grid.toRows)
private def box18838_14_gram4_run0 : Option (Grid 12) := box18838_14_gram4_run0Rows.map Grid.ofRows
private theorem box18838_14_gram4_run0_eq : (box18838_14_gram2_right.bind (run row18838Orientation.signs 2 0x64988296)) = box18838_14_gram4_run0 := by decide +kernel

private theorem box18838_14_gram4_run : box18838_14_gram2_right.bind (run row18838Orientation.signs 2 0x64988296) = box18838_14_gram4_run0 :=
  box18838_14_gram4_run0_eq

private def box18838_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram4_run0 0 0 7 8 (74288966524605) false).map Grid.toRows)
private def box18838_14_gram4_left : Option (Grid 12) := box18838_14_gram4_leftRows.map Grid.ofRows
private theorem box18838_14_gram4_left_eq : splitChild? row18838Orientation.signs box18838_14_gram4_run0 0 0 7 8 (74288966524605) false = box18838_14_gram4_left := by decide +kernel

private def box18838_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram4_run0 0 0 7 8 (74288966524605) true).map Grid.toRows)
private def box18838_14_gram4_right : Option (Grid 12) := box18838_14_gram4_rightRows.map Grid.ofRows
private theorem box18838_14_gram4_right_eq : splitChild? row18838Orientation.signs box18838_14_gram4_run0 0 0 7 8 (74288966524605) true = box18838_14_gram4_right := by decide +kernel

private def box18838_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram4_left.bind (run row18838Orientation.signs 20 0x326163212130632061203210608421634031648061204387608487b343818031b387618481748173))).map Grid.toRows)
private def box18838_14_gram5_run0 : Option (Grid 12) := box18838_14_gram5_run0Rows.map Grid.ofRows
private theorem box18838_14_gram5_run0_eq : (box18838_14_gram4_left.bind (run row18838Orientation.signs 20 0x326163212130632061203210608421634031648061204387608487b343818031b387618481748173)) = box18838_14_gram5_run0 := by decide +kernel

private theorem box18838_14_gram5_run : box18838_14_gram4_left.bind (run row18838Orientation.signs 20 0x326163212130632061203210608421634031648061204387608487b343818031b387618481748173) = box18838_14_gram5_run0 :=
  box18838_14_gram5_run0_eq

def box18838_14_gram5 : Tree 12 := .close 20 0x326163212130632061203210608421634031648061204387608487b343818031b387618481748173
private theorem box18838_14_gram5_checked : box18838_14_gram5.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box18838_14_gram5_run (by decide +kernel)

private theorem box18838_14_gram6_run : box18838_14_gram4_right.bind (run row18838Orientation.signs 0 0x0) = box18838_14_gram4_right :=
  run_from_zero row18838Orientation.signs 0 box18838_14_gram4_right

private def box18838_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram4_right 0 0 8 9 (92612717514093) false).map Grid.toRows)
private def box18838_14_gram6_left : Option (Grid 12) := box18838_14_gram6_leftRows.map Grid.ofRows
private theorem box18838_14_gram6_left_eq : splitChild? row18838Orientation.signs box18838_14_gram4_right 0 0 8 9 (92612717514093) false = box18838_14_gram6_left := by decide +kernel

private def box18838_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram4_right 0 0 8 9 (92612717514093) true).map Grid.toRows)
private def box18838_14_gram6_right : Option (Grid 12) := box18838_14_gram6_rightRows.map Grid.ofRows
private theorem box18838_14_gram6_right_eq : splitChild? row18838Orientation.signs box18838_14_gram4_right 0 0 8 9 (92612717514093) true = box18838_14_gram6_right := by decide +kernel

private theorem box18838_14_gram7_run : box18838_14_gram6_left.bind (run row18838Orientation.signs 0 0x0) = box18838_14_gram6_left :=
  run_from_zero row18838Orientation.signs 0 box18838_14_gram6_left

private def box18838_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram6_left 0 0 7 8 (95074690371571) false).map Grid.toRows)
private def box18838_14_gram7_left : Option (Grid 12) := box18838_14_gram7_leftRows.map Grid.ofRows
private theorem box18838_14_gram7_left_eq : splitChild? row18838Orientation.signs box18838_14_gram6_left 0 0 7 8 (95074690371571) false = box18838_14_gram7_left := by decide +kernel

private def box18838_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram6_left 0 0 7 8 (95074690371571) true).map Grid.toRows)
private def box18838_14_gram7_right : Option (Grid 12) := box18838_14_gram7_rightRows.map Grid.ofRows
private theorem box18838_14_gram7_right_eq : splitChild? row18838Orientation.signs box18838_14_gram6_left 0 0 7 8 (95074690371571) true = box18838_14_gram7_right := by decide +kernel

private def box18838_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram7_left.bind (run row18838Orientation.signs 2 0xb3878173))).map Grid.toRows)
private def box18838_14_gram8_run0 : Option (Grid 12) := box18838_14_gram8_run0Rows.map Grid.ofRows
private theorem box18838_14_gram8_run0_eq : (box18838_14_gram7_left.bind (run row18838Orientation.signs 2 0xb3878173)) = box18838_14_gram8_run0 := by decide +kernel

private theorem box18838_14_gram8_run : box18838_14_gram7_left.bind (run row18838Orientation.signs 2 0xb3878173) = box18838_14_gram8_run0 :=
  box18838_14_gram8_run0_eq

private def box18838_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram8_run0 0 0 8 9 (81973658304862) false).map Grid.toRows)
private def box18838_14_gram8_left : Option (Grid 12) := box18838_14_gram8_leftRows.map Grid.ofRows
private theorem box18838_14_gram8_left_eq : splitChild? row18838Orientation.signs box18838_14_gram8_run0 0 0 8 9 (81973658304862) false = box18838_14_gram8_left := by decide +kernel

private def box18838_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram8_run0 0 0 8 9 (81973658304862) true).map Grid.toRows)
private def box18838_14_gram8_right : Option (Grid 12) := box18838_14_gram8_rightRows.map Grid.ofRows
private theorem box18838_14_gram8_right_eq : splitChild? row18838Orientation.signs box18838_14_gram8_run0 0 0 8 9 (81973658304862) true = box18838_14_gram8_right := by decide +kernel

private def box18838_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram8_left.bind (run row18838Orientation.signs 15 0x32616321213061203210608421638031403143b761848174749864984398))).map Grid.toRows)
private def box18838_14_gram9_run0 : Option (Grid 12) := box18838_14_gram9_run0Rows.map Grid.ofRows
private theorem box18838_14_gram9_run0_eq : (box18838_14_gram8_left.bind (run row18838Orientation.signs 15 0x32616321213061203210608421638031403143b761848174749864984398)) = box18838_14_gram9_run0 := by decide +kernel

private theorem box18838_14_gram9_run : box18838_14_gram8_left.bind (run row18838Orientation.signs 15 0x32616321213061203210608421638031403143b761848174749864984398) = box18838_14_gram9_run0 :=
  box18838_14_gram9_run0_eq

def box18838_14_gram9 : Tree 12 := .close 15 0x32616321213061203210608421638031403143b761848174749864984398
private theorem box18838_14_gram9_checked : box18838_14_gram9.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box18838_14_gram9_run (by decide +kernel)

private def box18838_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram8_right.bind (run row18838Orientation.signs 14 0x10323261213061203210608421638031612061846084817474986498))).map Grid.toRows)
private def box18838_14_gram10_run0 : Option (Grid 12) := box18838_14_gram10_run0Rows.map Grid.ofRows
private theorem box18838_14_gram10_run0_eq : (box18838_14_gram8_right.bind (run row18838Orientation.signs 14 0x10323261213061203210608421638031612061846084817474986498)) = box18838_14_gram10_run0 := by decide +kernel

private theorem box18838_14_gram10_run : box18838_14_gram8_right.bind (run row18838Orientation.signs 14 0x10323261213061203210608421638031612061846084817474986498) = box18838_14_gram10_run0 :=
  box18838_14_gram10_run0_eq

def box18838_14_gram10 : Tree 12 := .close 14 0x10323261213061203210608421638031612061846084817474986498
private theorem box18838_14_gram10_checked : box18838_14_gram10.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box18838_14_gram10_run (by decide +kernel)

def box18838_14_gram8 : Tree 12 := .split 2 0xb3878173 8 9 (81973658304862) box18838_14_gram9 box18838_14_gram10
private theorem box18838_14_gram8_checked : box18838_14_gram8.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box18838_14_gram8_run box18838_14_gram8_left_eq box18838_14_gram8_right_eq box18838_14_gram9_checked box18838_14_gram10_checked

private theorem box18838_14_gram11_run : box18838_14_gram7_right.bind (run row18838Orientation.signs 0 0x0) = box18838_14_gram7_right :=
  run_from_zero row18838Orientation.signs 0 box18838_14_gram7_right

private def box18838_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram7_right 0 0 8 9 (81973658304862) false).map Grid.toRows)
private def box18838_14_gram11_left : Option (Grid 12) := box18838_14_gram11_leftRows.map Grid.ofRows
private theorem box18838_14_gram11_left_eq : splitChild? row18838Orientation.signs box18838_14_gram7_right 0 0 8 9 (81973658304862) false = box18838_14_gram11_left := by decide +kernel

private def box18838_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram7_right 0 0 8 9 (81973658304862) true).map Grid.toRows)
private def box18838_14_gram11_right : Option (Grid 12) := box18838_14_gram11_rightRows.map Grid.ofRows
private theorem box18838_14_gram11_right_eq : splitChild? row18838Orientation.signs box18838_14_gram7_right 0 0 8 9 (81973658304862) true = box18838_14_gram11_right := by decide +kernel

private def box18838_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram11_left.bind (run row18838Orientation.signs 1 0x6498))).map Grid.toRows)
private def box18838_14_gram12_run0 : Option (Grid 12) := box18838_14_gram12_run0Rows.map Grid.ofRows
private theorem box18838_14_gram12_run0_eq : (box18838_14_gram11_left.bind (run row18838Orientation.signs 1 0x6498)) = box18838_14_gram12_run0 := by decide +kernel

private theorem box18838_14_gram12_run : box18838_14_gram11_left.bind (run row18838Orientation.signs 1 0x6498) = box18838_14_gram12_run0 :=
  box18838_14_gram12_run0_eq

private def box18838_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram12_run0 0 0 7 8 (105467552295054) false).map Grid.toRows)
private def box18838_14_gram12_left : Option (Grid 12) := box18838_14_gram12_leftRows.map Grid.ofRows
private theorem box18838_14_gram12_left_eq : splitChild? row18838Orientation.signs box18838_14_gram12_run0 0 0 7 8 (105467552295054) false = box18838_14_gram12_left := by decide +kernel

private def box18838_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram12_run0 0 0 7 8 (105467552295054) true).map Grid.toRows)
private def box18838_14_gram12_right : Option (Grid 12) := box18838_14_gram12_rightRows.map Grid.ofRows
private theorem box18838_14_gram12_right_eq : splitChild? row18838Orientation.signs box18838_14_gram12_run0 0 0 7 8 (105467552295054) true = box18838_14_gram12_right := by decide +kernel

private def box18838_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram12_left.bind (run row18838Orientation.signs 21 0x42868264829392634263423121303210639843989387938421634387429661848174749843b7b3878173))).map Grid.toRows)
private def box18838_14_gram13_run0 : Option (Grid 12) := box18838_14_gram13_run0Rows.map Grid.ofRows
private theorem box18838_14_gram13_run0_eq : (box18838_14_gram12_left.bind (run row18838Orientation.signs 21 0x42868264829392634263423121303210639843989387938421634387429661848174749843b7b3878173)) = box18838_14_gram13_run0 := by decide +kernel

private theorem box18838_14_gram13_run : box18838_14_gram12_left.bind (run row18838Orientation.signs 21 0x42868264829392634263423121303210639843989387938421634387429661848174749843b7b3878173) = box18838_14_gram13_run0 :=
  box18838_14_gram13_run0_eq

def box18838_14_gram13 : Tree 12 := .close 21 0x42868264829392634263423121303210639843989387938421634387429661848174749843b7b3878173
private theorem box18838_14_gram13_checked : box18838_14_gram13.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box18838_14_gram13_run (by decide +kernel)

private def box18838_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram12_right.bind (run row18838Orientation.signs 8 0x43b6b6a8a8b7a3b7a476a7987698b387))).map Grid.toRows)
private def box18838_14_gram14_run0 : Option (Grid 12) := box18838_14_gram14_run0Rows.map Grid.ofRows
private theorem box18838_14_gram14_run0_eq : (box18838_14_gram12_right.bind (run row18838Orientation.signs 8 0x43b6b6a8a8b7a3b7a476a7987698b387)) = box18838_14_gram14_run0 := by decide +kernel

private theorem box18838_14_gram14_run : box18838_14_gram12_right.bind (run row18838Orientation.signs 8 0x43b6b6a8a8b7a3b7a476a7987698b387) = box18838_14_gram14_run0 :=
  box18838_14_gram14_run0_eq

private def box18838_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram14_run0 0 0 8 9 (76654128700247) false).map Grid.toRows)
private def box18838_14_gram14_left : Option (Grid 12) := box18838_14_gram14_leftRows.map Grid.ofRows
private theorem box18838_14_gram14_left_eq : splitChild? row18838Orientation.signs box18838_14_gram14_run0 0 0 8 9 (76654128700247) false = box18838_14_gram14_left := by decide +kernel

private def box18838_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram14_run0 0 0 8 9 (76654128700247) true).map Grid.toRows)
private def box18838_14_gram14_right : Option (Grid 12) := box18838_14_gram14_rightRows.map Grid.ofRows
private theorem box18838_14_gram14_right_eq : splitChild? row18838Orientation.signs box18838_14_gram14_run0 0 0 8 9 (76654128700247) true = box18838_14_gram14_right := by decide +kernel

private def box18838_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram14_left.bind (run row18838Orientation.signs 32 0x60426032423140312130321043989387427693847263216372407698438776846184708460848174403174984387428682a37263a25374a97698a49864984398))).map Grid.toRows)
private def box18838_14_gram15_run0 : Option (Grid 12) := box18838_14_gram15_run0Rows.map Grid.ofRows
private theorem box18838_14_gram15_run0_eq : (box18838_14_gram14_left.bind (run row18838Orientation.signs 32 0x60426032423140312130321043989387427693847263216372407698438776846184708460848174403174984387428682a37263a25374a97698a49864984398)) = box18838_14_gram15_run0 := by decide +kernel

private theorem box18838_14_gram15_run : box18838_14_gram14_left.bind (run row18838Orientation.signs 32 0x60426032423140312130321043989387427693847263216372407698438776846184708460848174403174984387428682a37263a25374a97698a49864984398) = box18838_14_gram15_run0 :=
  box18838_14_gram15_run0_eq

def box18838_14_gram15 : Tree 12 := .close 32 0x60426032423140312130321043989387427693847263216372407698438776846184708460848174403174984387428682a37263a25374a97698a49864984398
private theorem box18838_14_gram15_checked : box18838_14_gram15.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box18838_14_gram15_run (by decide +kernel)

private def box18838_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram14_right.bind (run row18838Orientation.signs 32 0x20a8a298a098a89682968096928690869084608492a382a38073a653a253a062a34270426532743270326032724142314031432121306320321074a972a88296428693846084217492a382a371838073a25381437042a43242314031432172402130321072a882964286a36592a382a32163a25365326132213032108296217492a3a2537240213032104286708465a3726321634231403172a863984387829642866184817492a382a3a25374a993a8a698a498a8b7a3b7a79876986498a3984398))).map Grid.toRows)
private def box18838_14_gram16_run0 : Option (Grid 12) := box18838_14_gram16_run0Rows.map Grid.ofRows
private theorem box18838_14_gram16_run0_eq : (box18838_14_gram14_right.bind (run row18838Orientation.signs 32 0x20a8a298a098a89682968096928690869084608492a382a38073a653a253a062a34270426532743270326032724142314031432121306320321074a972a88296428693846084217492a382a371838073a25381437042a43242314031432172402130321072a882964286a36592a382a32163a25365326132213032108296217492a3a2537240213032104286708465a3726321634231403172a863984387829642866184817492a382a3a25374a993a8a698a498a8b7a3b7a79876986498a3984398)) = box18838_14_gram16_run0 := by decide +kernel

private def box18838_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram16_run0.bind (run row18838Orientation.signs 32 0x20a8a298a098a89682968096928690869084608492a382a38073a653a253a062a34270426532743270326032724142314031432121306320321074a972a88296428693846084217492a382a371838073a25381437042a43242314031432172402130321072a882964286a36592a382a32163a25365326132213032108296217492a3))).map Grid.toRows)
private def box18838_14_gram16_run32 : Option (Grid 12) := box18838_14_gram16_run32Rows.map Grid.ofRows
private theorem box18838_14_gram16_run32_eq : (box18838_14_gram16_run0.bind (run row18838Orientation.signs 32 0x20a8a298a098a89682968096928690869084608492a382a38073a653a253a062a34270426532743270326032724142314031432121306320321074a972a88296428693846084217492a382a371838073a25381437042a43242314031432172402130321072a882964286a36592a382a32163a25365326132213032108296217492a3)) = box18838_14_gram16_run32 := by decide +kernel

private def box18838_14_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram16_run32.bind (run row18838Orientation.signs 32 0x20a8a298a098a89682968096928690869084608492a382a38073a653a253a062a34270426532743270326032724142314031432121306320321074a972a882964286))).map Grid.toRows)
private def box18838_14_gram16_run64 : Option (Grid 12) := box18838_14_gram16_run64Rows.map Grid.ofRows
private theorem box18838_14_gram16_run64_eq : (box18838_14_gram16_run32.bind (run row18838Orientation.signs 32 0x20a8a298a098a89682968096928690869084608492a382a38073a653a253a062a34270426532743270326032724142314031432121306320321074a972a882964286)) = box18838_14_gram16_run64 := by decide +kernel

private def box18838_14_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram16_run64.bind (run row18838Orientation.signs 1 0x20a8))).map Grid.toRows)
private def box18838_14_gram16_run96 : Option (Grid 12) := box18838_14_gram16_run96Rows.map Grid.ofRows
private theorem box18838_14_gram16_run96_eq : (box18838_14_gram16_run64.bind (run row18838Orientation.signs 1 0x20a8)) = box18838_14_gram16_run96 := by decide +kernel

private theorem box18838_14_gram16_run : box18838_14_gram14_right.bind (run row18838Orientation.signs 97 0x20a8a298a098a89682968096928690869084608492a382a38073a653a253a062a34270426532743270326032724142314031432121306320321074a972a88296428693846084217492a382a371838073a25381437042a43242314031432172402130321072a882964286a36592a382a32163a25365326132213032108296217492a3a2537240213032104286708465a3726321634231403172a863984387829642866184817492a382a3a25374a993a8a698a498a8b7a3b7a79876986498a3984398) = box18838_14_gram16_run96 :=
  run_from_eq row18838Orientation.signs 32 65 0x20a8a298a098a89682968096928690869084608492a382a38073a653a253a062a34270426532743270326032724142314031432121306320321074a972a88296428693846084217492a382a371838073a25381437042a43242314031432172402130321072a882964286a36592a382a32163a25365326132213032108296217492a3a2537240213032104286708465a3726321634231403172a863984387829642866184817492a382a3a25374a993a8a698a498a8b7a3b7a79876986498a3984398 box18838_14_gram16_run0_eq (run_from_eq row18838Orientation.signs 32 33 0x20a8a298a098a89682968096928690869084608492a382a38073a653a253a062a34270426532743270326032724142314031432121306320321074a972a88296428693846084217492a382a371838073a25381437042a43242314031432172402130321072a882964286a36592a382a32163a25365326132213032108296217492a3 box18838_14_gram16_run32_eq (run_from_eq row18838Orientation.signs 32 1 0x20a8a298a098a89682968096928690869084608492a382a38073a653a253a062a34270426532743270326032724142314031432121306320321074a972a882964286 box18838_14_gram16_run64_eq (box18838_14_gram16_run96_eq)))

def box18838_14_gram16 : Tree 12 := .close 97 0x20a8a298a098a89682968096928690869084608492a382a38073a653a253a062a34270426532743270326032724142314031432121306320321074a972a88296428693846084217492a382a371838073a25381437042a43242314031432172402130321072a882964286a36592a382a32163a25365326132213032108296217492a3a2537240213032104286708465a3726321634231403172a863984387829642866184817492a382a3a25374a993a8a698a498a8b7a3b7a79876986498a3984398
private theorem box18838_14_gram16_checked : box18838_14_gram16.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box18838_14_gram16_run (by decide +kernel)

def box18838_14_gram14 : Tree 12 := .split 8 0x43b6b6a8a8b7a3b7a476a7987698b387 8 9 (76654128700247) box18838_14_gram15 box18838_14_gram16
private theorem box18838_14_gram14_checked : box18838_14_gram14.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box18838_14_gram14_run box18838_14_gram14_left_eq box18838_14_gram14_right_eq box18838_14_gram15_checked box18838_14_gram16_checked

def box18838_14_gram12 : Tree 12 := .split 1 0x6498 7 8 (105467552295054) box18838_14_gram13 box18838_14_gram14
private theorem box18838_14_gram12_checked : box18838_14_gram12.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box18838_14_gram12_run box18838_14_gram12_left_eq box18838_14_gram12_right_eq box18838_14_gram13_checked box18838_14_gram14_checked

private def box18838_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram11_right.bind (run row18838Orientation.signs 1 0xa798))).map Grid.toRows)
private def box18838_14_gram17_run0 : Option (Grid 12) := box18838_14_gram17_run0Rows.map Grid.ofRows
private theorem box18838_14_gram17_run0_eq : (box18838_14_gram11_right.bind (run row18838Orientation.signs 1 0xa798)) = box18838_14_gram17_run0 := by decide +kernel

private theorem box18838_14_gram17_run : box18838_14_gram11_right.bind (run row18838Orientation.signs 1 0xa798) = box18838_14_gram17_run0 :=
  box18838_14_gram17_run0_eq

private def box18838_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram17_run0 0 0 7 8 (105467552295054) false).map Grid.toRows)
private def box18838_14_gram17_left : Option (Grid 12) := box18838_14_gram17_leftRows.map Grid.ofRows
private theorem box18838_14_gram17_left_eq : splitChild? row18838Orientation.signs box18838_14_gram17_run0 0 0 7 8 (105467552295054) false = box18838_14_gram17_left := by decide +kernel

private def box18838_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram17_run0 0 0 7 8 (105467552295054) true).map Grid.toRows)
private def box18838_14_gram17_right : Option (Grid 12) := box18838_14_gram17_rightRows.map Grid.ofRows
private theorem box18838_14_gram17_right_eq : splitChild? row18838Orientation.signs box18838_14_gram17_run0 0 0 7 8 (105467552295054) true = box18838_14_gram17_right := by decide +kernel

private def box18838_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram17_left.bind (run row18838Orientation.signs 6 0xb6a8a8b7a3b7b38781748173))).map Grid.toRows)
private def box18838_14_gram18_run0 : Option (Grid 12) := box18838_14_gram18_run0Rows.map Grid.ofRows
private theorem box18838_14_gram18_run0_eq : (box18838_14_gram17_left.bind (run row18838Orientation.signs 6 0xb6a8a8b7a3b7b38781748173)) = box18838_14_gram18_run0 := by decide +kernel

private theorem box18838_14_gram18_run : box18838_14_gram17_left.bind (run row18838Orientation.signs 6 0xb6a8a8b7a3b7b38781748173) = box18838_14_gram18_run0 :=
  box18838_14_gram18_run0_eq

private def box18838_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram18_run0 0 0 8 9 (87293187909477) false).map Grid.toRows)
private def box18838_14_gram18_left : Option (Grid 12) := box18838_14_gram18_leftRows.map Grid.ofRows
private theorem box18838_14_gram18_left_eq : splitChild? row18838Orientation.signs box18838_14_gram18_run0 0 0 8 9 (87293187909477) false = box18838_14_gram18_left := by decide +kernel

private def box18838_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram18_run0 0 0 8 9 (87293187909477) true).map Grid.toRows)
private def box18838_14_gram18_right : Option (Grid 12) := box18838_14_gram18_rightRows.map Grid.ofRows
private theorem box18838_14_gram18_right_eq : splitChild? row18838Orientation.signs box18838_14_gram18_run0 0 0 8 9 (87293187909477) true = box18838_14_gram18_right := by decide +kernel

private def box18838_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram18_left.bind (run row18838Orientation.signs 30 0x604260323261423140316321213061203210438761846084817421634031749843876184817474a9a49843b64286a47682a3a25376986498a3984398))).map Grid.toRows)
private def box18838_14_gram19_run0 : Option (Grid 12) := box18838_14_gram19_run0Rows.map Grid.ofRows
private theorem box18838_14_gram19_run0_eq : (box18838_14_gram18_left.bind (run row18838Orientation.signs 30 0x604260323261423140316321213061203210438761846084817421634031749843876184817474a9a49843b64286a47682a3a25376986498a3984398)) = box18838_14_gram19_run0 := by decide +kernel

private theorem box18838_14_gram19_run : box18838_14_gram18_left.bind (run row18838Orientation.signs 30 0x604260323261423140316321213061203210438761846084817421634031749843876184817474a9a49843b64286a47682a3a25376986498a3984398) = box18838_14_gram19_run0 :=
  box18838_14_gram19_run0_eq

def box18838_14_gram19 : Tree 12 := .close 30 0x604260323261423140316321213061203210438761846084817421634031749843876184817474a9a49843b64286a47682a3a25376986498a3984398
private theorem box18838_14_gram19_checked : box18838_14_gram19.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box18838_14_gram19_run (by decide +kernel)

private def box18838_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram18_right.bind (run row18838Orientation.signs 31 0x60424231403143212130321043874286608482a32163a2534031612074a9a4986398a8b7a3b7438743b68296a4766184608493a8a79876986498a3984398))).map Grid.toRows)
private def box18838_14_gram20_run0 : Option (Grid 12) := box18838_14_gram20_run0Rows.map Grid.ofRows
private theorem box18838_14_gram20_run0_eq : (box18838_14_gram18_right.bind (run row18838Orientation.signs 31 0x60424231403143212130321043874286608482a32163a2534031612074a9a4986398a8b7a3b7438743b68296a4766184608493a8a79876986498a3984398)) = box18838_14_gram20_run0 := by decide +kernel

private theorem box18838_14_gram20_run : box18838_14_gram18_right.bind (run row18838Orientation.signs 31 0x60424231403143212130321043874286608482a32163a2534031612074a9a4986398a8b7a3b7438743b68296a4766184608493a8a79876986498a3984398) = box18838_14_gram20_run0 :=
  box18838_14_gram20_run0_eq

def box18838_14_gram20 : Tree 12 := .close 31 0x60424231403143212130321043874286608482a32163a2534031612074a9a4986398a8b7a3b7438743b68296a4766184608493a8a79876986498a3984398
private theorem box18838_14_gram20_checked : box18838_14_gram20.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box18838_14_gram20_run (by decide +kernel)

def box18838_14_gram18 : Tree 12 := .split 6 0xb6a8a8b7a3b7b38781748173 8 9 (87293187909477) box18838_14_gram19 box18838_14_gram20
private theorem box18838_14_gram18_checked : box18838_14_gram18.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box18838_14_gram18_run box18838_14_gram18_left_eq box18838_14_gram18_right_eq box18838_14_gram19_checked box18838_14_gram20_checked

private def box18838_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram17_right.bind (run row18838Orientation.signs 22 0x4321213032a8438782964296928692a382a3a25374a993a8a498a8b7a3b743b6a476b6a8a7987698a897b387))).map Grid.toRows)
private def box18838_14_gram21_run0 : Option (Grid 12) := box18838_14_gram21_run0Rows.map Grid.ofRows
private theorem box18838_14_gram21_run0_eq : (box18838_14_gram17_right.bind (run row18838Orientation.signs 22 0x4321213032a8438782964296928692a382a3a25374a993a8a498a8b7a3b743b6a476b6a8a7987698a897b387)) = box18838_14_gram21_run0 := by decide +kernel

private theorem box18838_14_gram21_run : box18838_14_gram17_right.bind (run row18838Orientation.signs 22 0x4321213032a8438782964296928692a382a3a25374a993a8a498a8b7a3b743b6a476b6a8a7987698a897b387) = box18838_14_gram21_run0 :=
  box18838_14_gram21_run0_eq

def box18838_14_gram21 : Tree 12 := .close 22 0x4321213032a8438782964296928692a382a3a25374a993a8a498a8b7a3b743b6a476b6a8a7987698a897b387
private theorem box18838_14_gram21_checked : box18838_14_gram21.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box18838_14_gram21_run (by decide +kernel)

def box18838_14_gram17 : Tree 12 := .split 1 0xa798 7 8 (105467552295054) box18838_14_gram18 box18838_14_gram21
private theorem box18838_14_gram17_checked : box18838_14_gram17.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box18838_14_gram17_run box18838_14_gram17_left_eq box18838_14_gram17_right_eq box18838_14_gram18_checked box18838_14_gram21_checked

def box18838_14_gram11 : Tree 12 := .split 0 0x0 8 9 (81973658304862) box18838_14_gram12 box18838_14_gram17
private theorem box18838_14_gram11_checked : box18838_14_gram11.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box18838_14_gram11_run box18838_14_gram11_left_eq box18838_14_gram11_right_eq box18838_14_gram12_checked box18838_14_gram17_checked

def box18838_14_gram7 : Tree 12 := .split 0 0x0 7 8 (95074690371571) box18838_14_gram8 box18838_14_gram11
private theorem box18838_14_gram7_checked : box18838_14_gram7.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box18838_14_gram7_run box18838_14_gram7_left_eq box18838_14_gram7_right_eq box18838_14_gram8_checked box18838_14_gram11_checked

private def box18838_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram6_right.bind (run row18838Orientation.signs 3 0x6498a3984398))).map Grid.toRows)
private def box18838_14_gram22_run0 : Option (Grid 12) := box18838_14_gram22_run0Rows.map Grid.ofRows
private theorem box18838_14_gram22_run0_eq : (box18838_14_gram6_right.bind (run row18838Orientation.signs 3 0x6498a3984398)) = box18838_14_gram22_run0 := by decide +kernel

private theorem box18838_14_gram22_run : box18838_14_gram6_right.bind (run row18838Orientation.signs 3 0x6498a3984398) = box18838_14_gram22_run0 :=
  box18838_14_gram22_run0_eq

private def box18838_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram22_run0 0 0 7 8 (95074690371571) false).map Grid.toRows)
private def box18838_14_gram22_left : Option (Grid 12) := box18838_14_gram22_leftRows.map Grid.ofRows
private theorem box18838_14_gram22_left_eq : splitChild? row18838Orientation.signs box18838_14_gram22_run0 0 0 7 8 (95074690371571) false = box18838_14_gram22_left := by decide +kernel

private def box18838_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram22_run0 0 0 7 8 (95074690371571) true).map Grid.toRows)
private def box18838_14_gram22_right : Option (Grid 12) := box18838_14_gram22_rightRows.map Grid.ofRows
private theorem box18838_14_gram22_right_eq : splitChild? row18838Orientation.signs box18838_14_gram22_run0 0 0 7 8 (95074690371571) true = box18838_14_gram22_right := by decide +kernel

private def box18838_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram22_left.bind (run row18838Orientation.signs 2 0x81748173))).map Grid.toRows)
private def box18838_14_gram23_run0 : Option (Grid 12) := box18838_14_gram23_run0Rows.map Grid.ofRows
private theorem box18838_14_gram23_run0_eq : (box18838_14_gram22_left.bind (run row18838Orientation.signs 2 0x81748173)) = box18838_14_gram23_run0 := by decide +kernel

private theorem box18838_14_gram23_run : box18838_14_gram22_left.bind (run row18838Orientation.signs 2 0x81748173) = box18838_14_gram23_run0 :=
  box18838_14_gram23_run0_eq

private def box18838_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram23_run0 0 0 8 9 (103251776723324) false).map Grid.toRows)
private def box18838_14_gram23_left : Option (Grid 12) := box18838_14_gram23_leftRows.map Grid.ofRows
private theorem box18838_14_gram23_left_eq : splitChild? row18838Orientation.signs box18838_14_gram23_run0 0 0 8 9 (103251776723324) false = box18838_14_gram23_left := by decide +kernel

private def box18838_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram23_run0 0 0 8 9 (103251776723324) true).map Grid.toRows)
private def box18838_14_gram23_right : Option (Grid 12) := box18838_14_gram23_rightRows.map Grid.ofRows
private theorem box18838_14_gram23_right_eq : splitChild? row18838Orientation.signs box18838_14_gram23_run0 0 0 8 9 (103251776723324) true = box18838_14_gram23_right := by decide +kernel

private def box18838_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram23_left.bind (run row18838Orientation.signs 10 0x6321216361322130321021636120618460846498))).map Grid.toRows)
private def box18838_14_gram24_run0 : Option (Grid 12) := box18838_14_gram24_run0Rows.map Grid.ofRows
private theorem box18838_14_gram24_run0_eq : (box18838_14_gram23_left.bind (run row18838Orientation.signs 10 0x6321216361322130321021636120618460846498)) = box18838_14_gram24_run0 := by decide +kernel

private theorem box18838_14_gram24_run : box18838_14_gram23_left.bind (run row18838Orientation.signs 10 0x6321216361322130321021636120618460846498) = box18838_14_gram24_run0 :=
  box18838_14_gram24_run0_eq

def box18838_14_gram24 : Tree 12 := .close 10 0x6321216361322130321021636120618460846498
private theorem box18838_14_gram24_checked : box18838_14_gram24.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box18838_14_gram24_run (by decide +kernel)

private def box18838_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram23_right.bind (run row18838Orientation.signs 9 0x632121306120321021636120618460846498))).map Grid.toRows)
private def box18838_14_gram25_run0 : Option (Grid 12) := box18838_14_gram25_run0Rows.map Grid.ofRows
private theorem box18838_14_gram25_run0_eq : (box18838_14_gram23_right.bind (run row18838Orientation.signs 9 0x632121306120321021636120618460846498)) = box18838_14_gram25_run0 := by decide +kernel

private theorem box18838_14_gram25_run : box18838_14_gram23_right.bind (run row18838Orientation.signs 9 0x632121306120321021636120618460846498) = box18838_14_gram25_run0 :=
  box18838_14_gram25_run0_eq

def box18838_14_gram25 : Tree 12 := .close 9 0x632121306120321021636120618460846498
private theorem box18838_14_gram25_checked : box18838_14_gram25.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box18838_14_gram25_run (by decide +kernel)

def box18838_14_gram23 : Tree 12 := .split 2 0x81748173 8 9 (103251776723324) box18838_14_gram24 box18838_14_gram25
private theorem box18838_14_gram23_checked : box18838_14_gram23.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box18838_14_gram23_run box18838_14_gram23_left_eq box18838_14_gram23_right_eq box18838_14_gram24_checked box18838_14_gram25_checked

private def box18838_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram22_right.bind (run row18838Orientation.signs 32 0x312032a88296217482a37183a253814343727241423143217240324092302130321074a972a8829642869084217492a382a3a2537042a432403143212130321042862174423172a8729843b682964296928692a382a3a253b6a893a8a498a8b7a3b7a798b387))).map Grid.toRows)
private def box18838_14_gram26_run0 : Option (Grid 12) := box18838_14_gram26_run0Rows.map Grid.ofRows
private theorem box18838_14_gram26_run0_eq : (box18838_14_gram22_right.bind (run row18838Orientation.signs 32 0x312032a88296217482a37183a253814343727241423143217240324092302130321074a972a8829642869084217492a382a3a2537042a432403143212130321042862174423172a8729843b682964296928692a382a3a253b6a893a8a498a8b7a3b7a798b387)) = box18838_14_gram26_run0 := by decide +kernel

private def box18838_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram26_run0.bind (run row18838Orientation.signs 19 0x312032a88296217482a37183a253814343727241423143217240324092302130321074a972a8))).map Grid.toRows)
private def box18838_14_gram26_run32 : Option (Grid 12) := box18838_14_gram26_run32Rows.map Grid.ofRows
private theorem box18838_14_gram26_run32_eq : (box18838_14_gram26_run0.bind (run row18838Orientation.signs 19 0x312032a88296217482a37183a253814343727241423143217240324092302130321074a972a8)) = box18838_14_gram26_run32 := by decide +kernel

private theorem box18838_14_gram26_run : box18838_14_gram22_right.bind (run row18838Orientation.signs 51 0x312032a88296217482a37183a253814343727241423143217240324092302130321074a972a8829642869084217492a382a3a2537042a432403143212130321042862174423172a8729843b682964296928692a382a3a253b6a893a8a498a8b7a3b7a798b387) = box18838_14_gram26_run32 :=
  run_from_eq row18838Orientation.signs 32 19 0x312032a88296217482a37183a253814343727241423143217240324092302130321074a972a8829642869084217492a382a3a2537042a432403143212130321042862174423172a8729843b682964296928692a382a3a253b6a893a8a498a8b7a3b7a798b387 box18838_14_gram26_run0_eq (box18838_14_gram26_run32_eq)

def box18838_14_gram26 : Tree 12 := .close 51 0x312032a88296217482a37183a253814343727241423143217240324092302130321074a972a8829642869084217492a382a3a2537042a432403143212130321042862174423172a8729843b682964296928692a382a3a253b6a893a8a498a8b7a3b7a798b387
private theorem box18838_14_gram26_checked : box18838_14_gram26.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box18838_14_gram26_run (by decide +kernel)

def box18838_14_gram22 : Tree 12 := .split 3 0x6498a3984398 7 8 (95074690371571) box18838_14_gram23 box18838_14_gram26
private theorem box18838_14_gram22_checked : box18838_14_gram22.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box18838_14_gram22_run box18838_14_gram22_left_eq box18838_14_gram22_right_eq box18838_14_gram23_checked box18838_14_gram26_checked

def box18838_14_gram6 : Tree 12 := .split 0 0x0 8 9 (92612717514093) box18838_14_gram7 box18838_14_gram22
private theorem box18838_14_gram6_checked : box18838_14_gram6.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box18838_14_gram6_run box18838_14_gram6_left_eq box18838_14_gram6_right_eq box18838_14_gram7_checked box18838_14_gram22_checked

def box18838_14_gram4 : Tree 12 := .split 2 0x64988296 7 8 (74288966524605) box18838_14_gram5 box18838_14_gram6
private theorem box18838_14_gram4_checked : box18838_14_gram4.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box18838_14_gram4_run box18838_14_gram4_left_eq box18838_14_gram4_right_eq box18838_14_gram5_checked box18838_14_gram6_checked

def box18838_14_gram2 : Tree 12 := .split 1 0x8173 8 9 (71334599095632) box18838_14_gram3 box18838_14_gram4
private theorem box18838_14_gram2_checked : box18838_14_gram2.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box18838_14_gram2_run box18838_14_gram2_left_eq box18838_14_gram2_right_eq box18838_14_gram3_checked box18838_14_gram4_checked

private theorem box18838_14_gram27_run : box18838_14_gram1_right.bind (run row18838Orientation.signs 0 0x0) = box18838_14_gram1_right :=
  run_from_zero row18838Orientation.signs 0 box18838_14_gram1_right

private def box18838_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram1_right 0 0 8 9 (71334599095632) false).map Grid.toRows)
private def box18838_14_gram27_left : Option (Grid 12) := box18838_14_gram27_leftRows.map Grid.ofRows
private theorem box18838_14_gram27_left_eq : splitChild? row18838Orientation.signs box18838_14_gram1_right 0 0 8 9 (71334599095632) false = box18838_14_gram27_left := by decide +kernel

private def box18838_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram1_right 0 0 8 9 (71334599095632) true).map Grid.toRows)
private def box18838_14_gram27_right : Option (Grid 12) := box18838_14_gram27_rightRows.map Grid.ofRows
private theorem box18838_14_gram27_right_eq : splitChild? row18838Orientation.signs box18838_14_gram1_right 0 0 8 9 (71334599095632) true = box18838_14_gram27_right := by decide +kernel

private def box18838_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram27_left.bind (run row18838Orientation.signs 2 0x96846498))).map Grid.toRows)
private def box18838_14_gram28_run0 : Option (Grid 12) := box18838_14_gram28_run0Rows.map Grid.ofRows
private theorem box18838_14_gram28_run0_eq : (box18838_14_gram27_left.bind (run row18838Orientation.signs 2 0x96846498)) = box18838_14_gram28_run0 := by decide +kernel

private theorem box18838_14_gram28_run : box18838_14_gram27_left.bind (run row18838Orientation.signs 2 0x96846498) = box18838_14_gram28_run0 :=
  box18838_14_gram28_run0_eq

def box18838_14_gram28 : Tree 12 := .close 2 0x96846498
private theorem box18838_14_gram28_checked : box18838_14_gram28.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box18838_14_gram28_run (by decide +kernel)

private def box18838_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram27_right.bind (run row18838Orientation.signs 1 0xa798))).map Grid.toRows)
private def box18838_14_gram29_run0 : Option (Grid 12) := box18838_14_gram29_run0Rows.map Grid.ofRows
private theorem box18838_14_gram29_run0_eq : (box18838_14_gram27_right.bind (run row18838Orientation.signs 1 0xa798)) = box18838_14_gram29_run0 := by decide +kernel

private theorem box18838_14_gram29_run : box18838_14_gram27_right.bind (run row18838Orientation.signs 1 0xa798) = box18838_14_gram29_run0 :=
  box18838_14_gram29_run0_eq

private def box18838_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram29_run0 0 0 7 8 (156879204967481) false).map Grid.toRows)
private def box18838_14_gram29_left : Option (Grid 12) := box18838_14_gram29_leftRows.map Grid.ofRows
private theorem box18838_14_gram29_left_eq : splitChild? row18838Orientation.signs box18838_14_gram29_run0 0 0 7 8 (156879204967481) false = box18838_14_gram29_left := by decide +kernel

private def box18838_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram29_run0 0 0 7 8 (156879204967481) true).map Grid.toRows)
private def box18838_14_gram29_right : Option (Grid 12) := box18838_14_gram29_rightRows.map Grid.ofRows
private theorem box18838_14_gram29_right_eq : splitChild? row18838Orientation.signs box18838_14_gram29_run0 0 0 7 8 (156879204967481) true = box18838_14_gram29_right := by decide +kernel

private theorem box18838_14_gram30_run : box18838_14_gram29_left.bind (run row18838Orientation.signs 0 0x0) = box18838_14_gram29_left :=
  run_from_zero row18838Orientation.signs 0 box18838_14_gram29_left

private def box18838_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram29_left 0 0 8 9 (92612717514093) false).map Grid.toRows)
private def box18838_14_gram30_left : Option (Grid 12) := box18838_14_gram30_leftRows.map Grid.ofRows
private theorem box18838_14_gram30_left_eq : splitChild? row18838Orientation.signs box18838_14_gram29_left 0 0 8 9 (92612717514093) false = box18838_14_gram30_left := by decide +kernel

private def box18838_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram29_left 0 0 8 9 (92612717514093) true).map Grid.toRows)
private def box18838_14_gram30_right : Option (Grid 12) := box18838_14_gram30_rightRows.map Grid.ofRows
private theorem box18838_14_gram30_right_eq : splitChild? row18838Orientation.signs box18838_14_gram29_left 0 0 8 9 (92612717514093) true = box18838_14_gram30_right := by decide +kernel

private def box18838_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram30_left.bind (run row18838Orientation.signs 3 0x61846498a398))).map Grid.toRows)
private def box18838_14_gram31_run0 : Option (Grid 12) := box18838_14_gram31_run0Rows.map Grid.ofRows
private theorem box18838_14_gram31_run0_eq : (box18838_14_gram30_left.bind (run row18838Orientation.signs 3 0x61846498a398)) = box18838_14_gram31_run0 := by decide +kernel

private theorem box18838_14_gram31_run : box18838_14_gram30_left.bind (run row18838Orientation.signs 3 0x61846498a398) = box18838_14_gram31_run0 :=
  box18838_14_gram31_run0_eq

private def box18838_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram31_run0 0 0 7 8 (136369809593009) false).map Grid.toRows)
private def box18838_14_gram31_left : Option (Grid 12) := box18838_14_gram31_leftRows.map Grid.ofRows
private theorem box18838_14_gram31_left_eq : splitChild? row18838Orientation.signs box18838_14_gram31_run0 0 0 7 8 (136369809593009) false = box18838_14_gram31_left := by decide +kernel

private def box18838_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram31_run0 0 0 7 8 (136369809593009) true).map Grid.toRows)
private def box18838_14_gram31_right : Option (Grid 12) := box18838_14_gram31_rightRows.map Grid.ofRows
private theorem box18838_14_gram31_right_eq : splitChild? row18838Orientation.signs box18838_14_gram31_run0 0 0 7 8 (136369809593009) true = box18838_14_gram31_right := by decide +kernel

private def box18838_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram31_left.bind (run row18838Orientation.signs 9 0xa47692a382a3a25393a87698a8b7a3b7b387))).map Grid.toRows)
private def box18838_14_gram32_run0 : Option (Grid 12) := box18838_14_gram32_run0Rows.map Grid.ofRows
private theorem box18838_14_gram32_run0_eq : (box18838_14_gram31_left.bind (run row18838Orientation.signs 9 0xa47692a382a3a25393a87698a8b7a3b7b387)) = box18838_14_gram32_run0 := by decide +kernel

private theorem box18838_14_gram32_run : box18838_14_gram31_left.bind (run row18838Orientation.signs 9 0xa47692a382a3a25393a87698a8b7a3b7b387) = box18838_14_gram32_run0 :=
  box18838_14_gram32_run0_eq

private def box18838_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram32_run0 0 0 8 9 (81973658304862) false).map Grid.toRows)
private def box18838_14_gram32_left : Option (Grid 12) := box18838_14_gram32_leftRows.map Grid.ofRows
private theorem box18838_14_gram32_left_eq : splitChild? row18838Orientation.signs box18838_14_gram32_run0 0 0 8 9 (81973658304862) false = box18838_14_gram32_left := by decide +kernel

private def box18838_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram32_run0 0 0 8 9 (81973658304862) true).map Grid.toRows)
private def box18838_14_gram32_right : Option (Grid 12) := box18838_14_gram32_rightRows.map Grid.ofRows
private theorem box18838_14_gram32_right_eq : splitChild? row18838Orientation.signs box18838_14_gram32_run0 0 0 8 9 (81973658304862) true = box18838_14_gram32_right := by decide +kernel

private def box18838_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram32_left.bind (run row18838Orientation.signs 1 0xa398))).map Grid.toRows)
private def box18838_14_gram33_run0 : Option (Grid 12) := box18838_14_gram33_run0Rows.map Grid.ofRows
private theorem box18838_14_gram33_run0_eq : (box18838_14_gram32_left.bind (run row18838Orientation.signs 1 0xa398)) = box18838_14_gram33_run0 := by decide +kernel

private theorem box18838_14_gram33_run : box18838_14_gram32_left.bind (run row18838Orientation.signs 1 0xa398) = box18838_14_gram33_run0 :=
  box18838_14_gram33_run0_eq

private def box18838_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram33_run0 0 0 7 8 (126115111905773) false).map Grid.toRows)
private def box18838_14_gram33_left : Option (Grid 12) := box18838_14_gram33_leftRows.map Grid.ofRows
private theorem box18838_14_gram33_left_eq : splitChild? row18838Orientation.signs box18838_14_gram33_run0 0 0 7 8 (126115111905773) false = box18838_14_gram33_left := by decide +kernel

private def box18838_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_14_gram33_run0 0 0 7 8 (126115111905773) true).map Grid.toRows)
private def box18838_14_gram33_right : Option (Grid 12) := box18838_14_gram33_rightRows.map Grid.ofRows
private theorem box18838_14_gram33_right_eq : splitChild? row18838Orientation.signs box18838_14_gram33_run0 0 0 7 8 (126115111905773) true = box18838_14_gram33_right := by decide +kernel

private def box18838_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram33_left.bind (run row18838Orientation.signs 32 0x74324271724143212130321074a972a8829642969286217492a382a37183a2538143a342a43272414231432172402130321042862174718370424231403172a84398729843b743b6829642969286817492a382a3a25374a9b6a893a8a498a8b7a3b7b387))).map Grid.toRows)
private def box18838_14_gram34_run0 : Option (Grid 12) := box18838_14_gram34_run0Rows.map Grid.ofRows
private theorem box18838_14_gram34_run0_eq : (box18838_14_gram33_left.bind (run row18838Orientation.signs 32 0x74324271724143212130321074a972a8829642969286217492a382a37183a2538143a342a43272414231432172402130321042862174718370424231403172a84398729843b743b6829642969286817492a382a3a25374a9b6a893a8a498a8b7a3b7b387)) = box18838_14_gram34_run0 := by decide +kernel

private def box18838_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram34_run0.bind (run row18838Orientation.signs 18 0x74324271724143212130321074a972a8829642969286217492a382a37183a2538143a342))).map Grid.toRows)
private def box18838_14_gram34_run32 : Option (Grid 12) := box18838_14_gram34_run32Rows.map Grid.ofRows
private theorem box18838_14_gram34_run32_eq : (box18838_14_gram34_run0.bind (run row18838Orientation.signs 18 0x74324271724143212130321074a972a8829642969286217492a382a37183a2538143a342)) = box18838_14_gram34_run32 := by decide +kernel

private theorem box18838_14_gram34_run : box18838_14_gram33_left.bind (run row18838Orientation.signs 50 0x74324271724143212130321074a972a8829642969286217492a382a37183a2538143a342a43272414231432172402130321042862174718370424231403172a84398729843b743b6829642969286817492a382a3a25374a9b6a893a8a498a8b7a3b7b387) = box18838_14_gram34_run32 :=
  run_from_eq row18838Orientation.signs 32 18 0x74324271724143212130321074a972a8829642969286217492a382a37183a2538143a342a43272414231432172402130321042862174718370424231403172a84398729843b743b6829642969286817492a382a3a25374a9b6a893a8a498a8b7a3b7b387 box18838_14_gram34_run0_eq (box18838_14_gram34_run32_eq)

def box18838_14_gram34 : Tree 12 := .close 50 0x74324271724143212130321074a972a8829642969286217492a382a37183a2538143a342a43272414231432172402130321042862174718370424231403172a84398729843b743b6829642969286817492a382a3a25374a9b6a893a8a498a8b7a3b7b387
private theorem box18838_14_gram34_checked : box18838_14_gram34.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box18838_14_gram34_run (by decide +kernel)

private def box18838_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram33_right.bind (run row18838Orientation.signs 16 0x32a993a892a8a3b7a8978296928682a3a253a7b8a398a3b793b7a897b987b387))).map Grid.toRows)
private def box18838_14_gram35_run0 : Option (Grid 12) := box18838_14_gram35_run0Rows.map Grid.ofRows
private theorem box18838_14_gram35_run0_eq : (box18838_14_gram33_right.bind (run row18838Orientation.signs 16 0x32a993a892a8a3b7a8978296928682a3a253a7b8a398a3b793b7a897b987b387)) = box18838_14_gram35_run0 := by decide +kernel

private theorem box18838_14_gram35_run : box18838_14_gram33_right.bind (run row18838Orientation.signs 16 0x32a993a892a8a3b7a8978296928682a3a253a7b8a398a3b793b7a897b987b387) = box18838_14_gram35_run0 :=
  box18838_14_gram35_run0_eq

def box18838_14_gram35 : Tree 12 := .close 16 0x32a993a892a8a3b7a8978296928682a3a253a7b8a398a3b793b7a897b987b387
private theorem box18838_14_gram35_checked : box18838_14_gram35.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box18838_14_gram35_run (by decide +kernel)

def box18838_14_gram33 : Tree 12 := .split 1 0xa398 7 8 (126115111905773) box18838_14_gram34 box18838_14_gram35
private theorem box18838_14_gram33_checked : box18838_14_gram33.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box18838_14_gram33_run box18838_14_gram33_left_eq box18838_14_gram33_right_eq box18838_14_gram34_checked box18838_14_gram35_checked

private def box18838_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram32_right.bind (run row18838Orientation.signs 22 0x312032a8a8b7a3b782962176617492a382a3a25374a993a872a8a7987698a4986498a3987298a89782969286))).map Grid.toRows)
private def box18838_14_gram36_run0 : Option (Grid 12) := box18838_14_gram36_run0Rows.map Grid.ofRows
private theorem box18838_14_gram36_run0_eq : (box18838_14_gram32_right.bind (run row18838Orientation.signs 22 0x312032a8a8b7a3b782962176617492a382a3a25374a993a872a8a7987698a4986498a3987298a89782969286)) = box18838_14_gram36_run0 := by decide +kernel

private theorem box18838_14_gram36_run : box18838_14_gram32_right.bind (run row18838Orientation.signs 22 0x312032a8a8b7a3b782962176617492a382a3a25374a993a872a8a7987698a4986498a3987298a89782969286) = box18838_14_gram36_run0 :=
  box18838_14_gram36_run0_eq

def box18838_14_gram36 : Tree 12 := .close 22 0x312032a8a8b7a3b782962176617492a382a3a25374a993a872a8a7987698a4986498a3987298a89782969286
private theorem box18838_14_gram36_checked : box18838_14_gram36.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box18838_14_gram36_run (by decide +kernel)

def box18838_14_gram32 : Tree 12 := .split 9 0xa47692a382a3a25393a87698a8b7a3b7b387 8 9 (81973658304862) box18838_14_gram33 box18838_14_gram36
private theorem box18838_14_gram32_checked : box18838_14_gram32.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box18838_14_gram32_run box18838_14_gram32_left_eq box18838_14_gram32_right_eq box18838_14_gram33_checked box18838_14_gram36_checked

private def box18838_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram31_right.bind (run row18838Orientation.signs 1 0x9087))).map Grid.toRows)
private def box18838_14_gram37_run0 : Option (Grid 12) := box18838_14_gram37_run0Rows.map Grid.ofRows
private theorem box18838_14_gram37_run0_eq : (box18838_14_gram31_right.bind (run row18838Orientation.signs 1 0x9087)) = box18838_14_gram37_run0 := by decide +kernel

private theorem box18838_14_gram37_run : box18838_14_gram31_right.bind (run row18838Orientation.signs 1 0x9087) = box18838_14_gram37_run0 :=
  box18838_14_gram37_run0_eq

def box18838_14_gram37 : Tree 12 := .close 1 0x9087
private theorem box18838_14_gram37_checked : box18838_14_gram37.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box18838_14_gram37_run (by decide +kernel)

def box18838_14_gram31 : Tree 12 := .split 3 0x61846498a398 7 8 (136369809593009) box18838_14_gram32 box18838_14_gram37
private theorem box18838_14_gram31_checked : box18838_14_gram31.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box18838_14_gram31_run box18838_14_gram31_left_eq box18838_14_gram31_right_eq box18838_14_gram32_checked box18838_14_gram37_checked

private def box18838_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram30_right.bind (run row18838Orientation.signs 1 0x9087))).map Grid.toRows)
private def box18838_14_gram38_run0 : Option (Grid 12) := box18838_14_gram38_run0Rows.map Grid.ofRows
private theorem box18838_14_gram38_run0_eq : (box18838_14_gram30_right.bind (run row18838Orientation.signs 1 0x9087)) = box18838_14_gram38_run0 := by decide +kernel

private theorem box18838_14_gram38_run : box18838_14_gram30_right.bind (run row18838Orientation.signs 1 0x9087) = box18838_14_gram38_run0 :=
  box18838_14_gram38_run0_eq

def box18838_14_gram38 : Tree 12 := .close 1 0x9087
private theorem box18838_14_gram38_checked : box18838_14_gram38.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box18838_14_gram38_run (by decide +kernel)

def box18838_14_gram30 : Tree 12 := .split 0 0x0 8 9 (92612717514093) box18838_14_gram31 box18838_14_gram38
private theorem box18838_14_gram30_checked : box18838_14_gram30.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box18838_14_gram30_run box18838_14_gram30_left_eq box18838_14_gram30_right_eq box18838_14_gram31_checked box18838_14_gram38_checked

private def box18838_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram29_right.bind (run row18838Orientation.signs 2 0x84767684))).map Grid.toRows)
private def box18838_14_gram39_run0 : Option (Grid 12) := box18838_14_gram39_run0Rows.map Grid.ofRows
private theorem box18838_14_gram39_run0_eq : (box18838_14_gram29_right.bind (run row18838Orientation.signs 2 0x84767684)) = box18838_14_gram39_run0 := by decide +kernel

private theorem box18838_14_gram39_run : box18838_14_gram29_right.bind (run row18838Orientation.signs 2 0x84767684) = box18838_14_gram39_run0 :=
  box18838_14_gram39_run0_eq

def box18838_14_gram39 : Tree 12 := .close 2 0x84767684
private theorem box18838_14_gram39_checked : box18838_14_gram39.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box18838_14_gram39_run (by decide +kernel)

def box18838_14_gram29 : Tree 12 := .split 1 0xa798 7 8 (156879204967481) box18838_14_gram30 box18838_14_gram39
private theorem box18838_14_gram29_checked : box18838_14_gram29.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box18838_14_gram29_run box18838_14_gram29_left_eq box18838_14_gram29_right_eq box18838_14_gram30_checked box18838_14_gram39_checked

def box18838_14_gram27 : Tree 12 := .split 0 0x0 8 9 (71334599095632) box18838_14_gram28 box18838_14_gram29
private theorem box18838_14_gram27_checked : box18838_14_gram27.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box18838_14_gram27_run box18838_14_gram27_left_eq box18838_14_gram27_right_eq box18838_14_gram28_checked box18838_14_gram29_checked

def box18838_14_gram1 : Tree 12 := .split 20 0x21303210a26521536032213032102153213032109063215321303210215321303210215321303210 7 8 (115860414218537) box18838_14_gram2 box18838_14_gram27
private theorem box18838_14_gram1_checked : box18838_14_gram1.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box18838_14_gram1_run box18838_14_gram1_left_eq box18838_14_gram1_right_eq box18838_14_gram2_checked box18838_14_gram27_checked

private def box18838_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram0_right.bind (run row18838Orientation.signs 32 0x74327291725175413241543192314231432142802130321072a832a882969284918482a3a8932193a253819242312130321043b6829642969286928482a32193a2534231b64092302130321087a9b6a893a843b682964296928660b4918482a3a89381932193b073923042103210b6a893a89286918482a3a893819370932130321093a8a893a253215360322130321093a86498b398b098908498a3a893215321303210a3b7a265215321303210a798b398a39893869083215321303210))).map Grid.toRows)
private def box18838_14_gram40_run0 : Option (Grid 12) := box18838_14_gram40_run0Rows.map Grid.ofRows
private theorem box18838_14_gram40_run0_eq : (box18838_14_gram0_right.bind (run row18838Orientation.signs 32 0x74327291725175413241543192314231432142802130321072a832a882969284918482a3a8932193a253819242312130321043b6829642969286928482a32193a2534231b64092302130321087a9b6a893a843b682964296928660b4918482a3a89381932193b073923042103210b6a893a89286918482a3a893819370932130321093a8a893a253215360322130321093a86498b398b098908498a3a893215321303210a3b7a265215321303210a798b398a39893869083215321303210)) = box18838_14_gram40_run0 := by decide +kernel

private def box18838_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram40_run0.bind (run row18838Orientation.signs 32 0x74327291725175413241543192314231432142802130321072a832a882969284918482a3a8932193a253819242312130321043b6829642969286928482a32193a2534231b64092302130321087a9b6a893a843b682964296928660b4918482a3a89381932193b073923042103210b6a893a89286918482a3a89381937093))).map Grid.toRows)
private def box18838_14_gram40_run32 : Option (Grid 12) := box18838_14_gram40_run32Rows.map Grid.ofRows
private theorem box18838_14_gram40_run32_eq : (box18838_14_gram40_run0.bind (run row18838Orientation.signs 32 0x74327291725175413241543192314231432142802130321072a832a882969284918482a3a8932193a253819242312130321043b6829642969286928482a32193a2534231b64092302130321087a9b6a893a843b682964296928660b4918482a3a89381932193b073923042103210b6a893a89286918482a3a89381937093)) = box18838_14_gram40_run32 := by decide +kernel

private def box18838_14_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_14_gram40_run32.bind (run row18838Orientation.signs 31 0x74327291725175413241543192314231432142802130321072a832a882969284918482a3a8932193a253819242312130321043b6829642969286928482a3))).map Grid.toRows)
private def box18838_14_gram40_run64 : Option (Grid 12) := box18838_14_gram40_run64Rows.map Grid.ofRows
private theorem box18838_14_gram40_run64_eq : (box18838_14_gram40_run32.bind (run row18838Orientation.signs 31 0x74327291725175413241543192314231432142802130321072a832a882969284918482a3a8932193a253819242312130321043b6829642969286928482a3)) = box18838_14_gram40_run64 := by decide +kernel

private theorem box18838_14_gram40_run : box18838_14_gram0_right.bind (run row18838Orientation.signs 95 0x74327291725175413241543192314231432142802130321072a832a882969284918482a3a8932193a253819242312130321043b6829642969286928482a32193a2534231b64092302130321087a9b6a893a843b682964296928660b4918482a3a89381932193b073923042103210b6a893a89286918482a3a893819370932130321093a8a893a253215360322130321093a86498b398b098908498a3a893215321303210a3b7a265215321303210a798b398a39893869083215321303210) = box18838_14_gram40_run64 :=
  run_from_eq row18838Orientation.signs 32 63 0x74327291725175413241543192314231432142802130321072a832a882969284918482a3a8932193a253819242312130321043b6829642969286928482a32193a2534231b64092302130321087a9b6a893a843b682964296928660b4918482a3a89381932193b073923042103210b6a893a89286918482a3a893819370932130321093a8a893a253215360322130321093a86498b398b098908498a3a893215321303210a3b7a265215321303210a798b398a39893869083215321303210 box18838_14_gram40_run0_eq (run_from_eq row18838Orientation.signs 32 31 0x74327291725175413241543192314231432142802130321072a832a882969284918482a3a8932193a253819242312130321043b6829642969286928482a32193a2534231b64092302130321087a9b6a893a843b682964296928660b4918482a3a89381932193b073923042103210b6a893a89286918482a3a89381937093 box18838_14_gram40_run32_eq (box18838_14_gram40_run64_eq))

def box18838_14_gram40 : Tree 12 := .close 95 0x74327291725175413241543192314231432142802130321072a832a882969284918482a3a8932193a253819242312130321043b6829642969286928482a32193a2534231b64092302130321087a9b6a893a843b682964296928660b4918482a3a89381932193b073923042103210b6a893a89286918482a3a893819370932130321093a8a893a253215360322130321093a86498b398b098908498a3a893215321303210a3b7a265215321303210a798b398a39893869083215321303210
private theorem box18838_14_gram40_checked : box18838_14_gram40.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box18838_14_gram40_run (by decide +kernel)

def box18838_14_gram0 : Tree 12 := .split 14 0x21532130321021532130321021303210926372632153753132602130 8 9 (113890835932555) box18838_14_gram1 box18838_14_gram40
private theorem box18838_14_gram0_checked : box18838_14_gram0.checkToFrom row18838Orientation.signs (fun _ => false) box18838_14_start = true :=
  Tree.checkToFrom_split_eq box18838_14_gram0_run box18838_14_gram0_left_eq box18838_14_gram0_right_eq box18838_14_gram1_checked box18838_14_gram40_checked

def box18838_14 : CoherenceTree 12 := .box box18838_14_gram0

theorem box18838_14_checked : box18838_14.withAngles row18838Pattern row18838Orientation.signs row18838Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18838Pattern) (s := row18838Orientation.signs) (cuts := row18838Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box18838_14_gram0)
    box18838_14_start_eq box18838_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
