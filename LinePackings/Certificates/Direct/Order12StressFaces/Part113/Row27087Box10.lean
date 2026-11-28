module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27087 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27087_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27087Pattern row27087Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27087_10_start : Option (Grid 12) := box27087_10_startRows.map Grid.ofRows
private theorem box27087_10_start_eq : (some (angleStart row27087Pattern row27087Cuts (207482242207841, 207851678114774))) = box27087_10_start := by decide +kernel

private def box27087_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_start.bind (run row27087Orientation.signs 6 0xa2533210a043615290412150))).map Grid.toRows)
private def box27087_10_gram0_run0 : Option (Grid 12) := box27087_10_gram0_run0Rows.map Grid.ofRows
private theorem box27087_10_gram0_run0_eq : (box27087_10_start.bind (run row27087Orientation.signs 6 0xa2533210a043615290412150)) = box27087_10_gram0_run0 := by decide +kernel

private theorem box27087_10_gram0_run : box27087_10_start.bind (run row27087Orientation.signs 6 0xa2533210a043615290412150) = box27087_10_gram0_run0 :=
  box27087_10_gram0_run0_eq

private def box27087_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram0_run0 0 0 3 7 (114965182942012) false).map Grid.toRows)
private def box27087_10_gram0_left : Option (Grid 12) := box27087_10_gram0_leftRows.map Grid.ofRows
private theorem box27087_10_gram0_left_eq : splitChild? row27087Orientation.signs box27087_10_gram0_run0 0 0 3 7 (114965182942012) false = box27087_10_gram0_left := by decide +kernel

private def box27087_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram0_run0 0 0 3 7 (114965182942012) true).map Grid.toRows)
private def box27087_10_gram0_right : Option (Grid 12) := box27087_10_gram0_rightRows.map Grid.ofRows
private theorem box27087_10_gram0_right_eq : splitChild? row27087Orientation.signs box27087_10_gram0_run0 0 0 3 7 (114965182942012) true = box27087_10_gram0_right := by decide +kernel

private theorem box27087_10_gram1_run : box27087_10_gram0_left.bind (run row27087Orientation.signs 0 0x0) = box27087_10_gram0_left :=
  run_from_zero row27087Orientation.signs 0 box27087_10_gram0_left

private def box27087_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram0_left 0 0 0 7 (109859170160999) false).map Grid.toRows)
private def box27087_10_gram1_left : Option (Grid 12) := box27087_10_gram1_leftRows.map Grid.ofRows
private theorem box27087_10_gram1_left_eq : splitChild? row27087Orientation.signs box27087_10_gram0_left 0 0 0 7 (109859170160999) false = box27087_10_gram1_left := by decide +kernel

private def box27087_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram0_left 0 0 0 7 (109859170160999) true).map Grid.toRows)
private def box27087_10_gram1_right : Option (Grid 12) := box27087_10_gram1_rightRows.map Grid.ofRows
private theorem box27087_10_gram1_right_eq : splitChild? row27087Orientation.signs box27087_10_gram0_left 0 0 0 7 (109859170160999) true = box27087_10_gram1_right := by decide +kernel

private theorem box27087_10_gram2_run : box27087_10_gram1_left.bind (run row27087Orientation.signs 0 0x0) = box27087_10_gram1_left :=
  run_from_zero row27087Orientation.signs 0 box27087_10_gram1_left

private def box27087_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram1_left 0 0 3 7 (69685450903131) false).map Grid.toRows)
private def box27087_10_gram2_left : Option (Grid 12) := box27087_10_gram2_leftRows.map Grid.ofRows
private theorem box27087_10_gram2_left_eq : splitChild? row27087Orientation.signs box27087_10_gram1_left 0 0 3 7 (69685450903131) false = box27087_10_gram2_left := by decide +kernel

private def box27087_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram1_left 0 0 3 7 (69685450903131) true).map Grid.toRows)
private def box27087_10_gram2_right : Option (Grid 12) := box27087_10_gram2_rightRows.map Grid.ofRows
private theorem box27087_10_gram2_right_eq : splitChild? row27087Orientation.signs box27087_10_gram1_left 0 0 3 7 (69685450903131) true = box27087_10_gram2_right := by decide +kernel

private def box27087_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram2_left.bind (run row27087Orientation.signs 16 0xa573a543a372a5325421532142302130321032a7a25342314230213032a7a573))).map Grid.toRows)
private def box27087_10_gram3_run0 : Option (Grid 12) := box27087_10_gram3_run0Rows.map Grid.ofRows
private theorem box27087_10_gram3_run0_eq : (box27087_10_gram2_left.bind (run row27087Orientation.signs 16 0xa573a543a372a5325421532142302130321032a7a25342314230213032a7a573)) = box27087_10_gram3_run0 := by decide +kernel

private theorem box27087_10_gram3_run : box27087_10_gram2_left.bind (run row27087Orientation.signs 16 0xa573a543a372a5325421532142302130321032a7a25342314230213032a7a573) = box27087_10_gram3_run0 :=
  box27087_10_gram3_run0_eq

def box27087_10_gram3 : Tree 12 := .close 16 0xa573a543a372a5325421532142302130321032a7a25342314230213032a7a573
private theorem box27087_10_gram3_checked : box27087_10_gram3.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27087_10_gram3_run (by decide +kernel)

private def box27087_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram2_right.bind (run row27087Orientation.signs 8 0xa25392414231421032102130a5733270))).map Grid.toRows)
private def box27087_10_gram4_run0 : Option (Grid 12) := box27087_10_gram4_run0Rows.map Grid.ofRows
private theorem box27087_10_gram4_run0_eq : (box27087_10_gram2_right.bind (run row27087Orientation.signs 8 0xa25392414231421032102130a5733270)) = box27087_10_gram4_run0 := by decide +kernel

private theorem box27087_10_gram4_run : box27087_10_gram2_right.bind (run row27087Orientation.signs 8 0xa25392414231421032102130a5733270) = box27087_10_gram4_run0 :=
  box27087_10_gram4_run0_eq

private def box27087_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram4_run0 0 0 0 7 (67132444512624) false).map Grid.toRows)
private def box27087_10_gram4_left : Option (Grid 12) := box27087_10_gram4_leftRows.map Grid.ofRows
private theorem box27087_10_gram4_left_eq : splitChild? row27087Orientation.signs box27087_10_gram4_run0 0 0 0 7 (67132444512624) false = box27087_10_gram4_left := by decide +kernel

private def box27087_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram4_run0 0 0 0 7 (67132444512624) true).map Grid.toRows)
private def box27087_10_gram4_right : Option (Grid 12) := box27087_10_gram4_rightRows.map Grid.ofRows
private theorem box27087_10_gram4_right_eq : splitChild? row27087Orientation.signs box27087_10_gram4_run0 0 0 0 7 (67132444512624) true = box27087_10_gram4_right := by decide +kernel

private def box27087_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270))).map Grid.toRows)
private def box27087_10_gram5_run0 : Option (Grid 12) := box27087_10_gram5_run0Rows.map Grid.ofRows
private theorem box27087_10_gram5_run0_eq : (box27087_10_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270)) = box27087_10_gram5_run0 := by decide +kernel

private theorem box27087_10_gram5_run : box27087_10_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270) = box27087_10_gram5_run0 :=
  box27087_10_gram5_run0_eq

def box27087_10_gram5 : Tree 12 := .close 9 0xa073a043a372a07270327320321021303270
private theorem box27087_10_gram5_checked : box27087_10_gram5.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27087_10_gram5_run (by decide +kernel)

private def box27087_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram4_right.bind (run row27087Orientation.signs 4 0xa140a130a0729740))).map Grid.toRows)
private def box27087_10_gram6_run0 : Option (Grid 12) := box27087_10_gram6_run0Rows.map Grid.ofRows
private theorem box27087_10_gram6_run0_eq : (box27087_10_gram4_right.bind (run row27087Orientation.signs 4 0xa140a130a0729740)) = box27087_10_gram6_run0 := by decide +kernel

private theorem box27087_10_gram6_run : box27087_10_gram4_right.bind (run row27087Orientation.signs 4 0xa140a130a0729740) = box27087_10_gram6_run0 :=
  box27087_10_gram6_run0_eq

private def box27087_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram6_run0 0 0 3 7 (92325316922571) false).map Grid.toRows)
private def box27087_10_gram6_left : Option (Grid 12) := box27087_10_gram6_leftRows.map Grid.ofRows
private theorem box27087_10_gram6_left_eq : splitChild? row27087Orientation.signs box27087_10_gram6_run0 0 0 3 7 (92325316922571) false = box27087_10_gram6_left := by decide +kernel

private def box27087_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram6_run0 0 0 3 7 (92325316922571) true).map Grid.toRows)
private def box27087_10_gram6_right : Option (Grid 12) := box27087_10_gram6_rightRows.map Grid.ofRows
private theorem box27087_10_gram6_right_eq : splitChild? row27087Orientation.signs box27087_10_gram6_run0 0 0 3 7 (92325316922571) true = box27087_10_gram6_right := by decide +kernel

private def box27087_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram6_left.bind (run row27087Orientation.signs 4 0x70a470a3a0737430))).map Grid.toRows)
private def box27087_10_gram7_run0 : Option (Grid 12) := box27087_10_gram7_run0Rows.map Grid.ofRows
private theorem box27087_10_gram7_run0_eq : (box27087_10_gram6_left.bind (run row27087Orientation.signs 4 0x70a470a3a0737430)) = box27087_10_gram7_run0 := by decide +kernel

private theorem box27087_10_gram7_run : box27087_10_gram6_left.bind (run row27087Orientation.signs 4 0x70a470a3a0737430) = box27087_10_gram7_run0 :=
  box27087_10_gram7_run0_eq

def box27087_10_gram7 : Tree 12 := .close 4 0x70a470a3a0737430
private theorem box27087_10_gram7_checked : box27087_10_gram7.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27087_10_gram7_run (by decide +kernel)

private def box27087_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram6_right.bind (run row27087Orientation.signs 8 0x32108273213032102130321021303270))).map Grid.toRows)
private def box27087_10_gram8_run0 : Option (Grid 12) := box27087_10_gram8_run0Rows.map Grid.ofRows
private theorem box27087_10_gram8_run0_eq : (box27087_10_gram6_right.bind (run row27087Orientation.signs 8 0x32108273213032102130321021303270)) = box27087_10_gram8_run0 := by decide +kernel

private theorem box27087_10_gram8_run : box27087_10_gram6_right.bind (run row27087Orientation.signs 8 0x32108273213032102130321021303270) = box27087_10_gram8_run0 :=
  box27087_10_gram8_run0_eq

private def box27087_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram8_run0 0 0 0 7 (88495807336811) false).map Grid.toRows)
private def box27087_10_gram8_left : Option (Grid 12) := box27087_10_gram8_leftRows.map Grid.ofRows
private theorem box27087_10_gram8_left_eq : splitChild? row27087Orientation.signs box27087_10_gram8_run0 0 0 0 7 (88495807336811) false = box27087_10_gram8_left := by decide +kernel

private def box27087_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram8_run0 0 0 0 7 (88495807336811) true).map Grid.toRows)
private def box27087_10_gram8_right : Option (Grid 12) := box27087_10_gram8_rightRows.map Grid.ofRows
private theorem box27087_10_gram8_right_eq : splitChild? row27087Orientation.signs box27087_10_gram8_run0 0 0 0 7 (88495807336811) true = box27087_10_gram8_right := by decide +kernel

private def box27087_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram8_left.bind (run row27087Orientation.signs 32 0x9261213061a861986197a143a37291627642813297819681928196716471423186217621324071402130321061a842a7a27382738143862174a08470a2703240a140a23042302130862061a842a78273a07380738672a07260525032827174a0327074307130))).map Grid.toRows)
private def box27087_10_gram9_run0 : Option (Grid 12) := box27087_10_gram9_run0Rows.map Grid.ofRows
private theorem box27087_10_gram9_run0_eq : (box27087_10_gram8_left.bind (run row27087Orientation.signs 32 0x9261213061a861986197a143a37291627642813297819681928196716471423186217621324071402130321061a842a7a27382738143862174a08470a2703240a140a23042302130862061a842a78273a07380738672a07260525032827174a0327074307130)) = box27087_10_gram9_run0 := by decide +kernel

private def box27087_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram9_run0.bind (run row27087Orientation.signs 19 0x9261213061a861986197a143a372916276428132978196819281967164714231862176213240))).map Grid.toRows)
private def box27087_10_gram9_run32 : Option (Grid 12) := box27087_10_gram9_run32Rows.map Grid.ofRows
private theorem box27087_10_gram9_run32_eq : (box27087_10_gram9_run0.bind (run row27087Orientation.signs 19 0x9261213061a861986197a143a372916276428132978196819281967164714231862176213240)) = box27087_10_gram9_run32 := by decide +kernel

private theorem box27087_10_gram9_run : box27087_10_gram8_left.bind (run row27087Orientation.signs 51 0x9261213061a861986197a143a37291627642813297819681928196716471423186217621324071402130321061a842a7a27382738143862174a08470a2703240a140a23042302130862061a842a78273a07380738672a07260525032827174a0327074307130) = box27087_10_gram9_run32 :=
  run_from_eq row27087Orientation.signs 32 19 0x9261213061a861986197a143a37291627642813297819681928196716471423186217621324071402130321061a842a7a27382738143862174a08470a2703240a140a23042302130862061a842a78273a07380738672a07260525032827174a0327074307130 box27087_10_gram9_run0_eq (box27087_10_gram9_run32_eq)

def box27087_10_gram9 : Tree 12 := .close 51 0x9261213061a861986197a143a37291627642813297819681928196716471423186217621324071402130321061a842a7a27382738143862174a08470a2703240a140a23042302130862061a842a78273a07380738672a07260525032827174a0327074307130
private theorem box27087_10_gram9_checked : box27087_10_gram9.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27087_10_gram9_run (by decide +kernel)

private def box27087_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram8_right.bind (run row27087Orientation.signs 4 0x742042a774a07430))).map Grid.toRows)
private def box27087_10_gram10_run0 : Option (Grid 12) := box27087_10_gram10_run0Rows.map Grid.ofRows
private theorem box27087_10_gram10_run0_eq : (box27087_10_gram8_right.bind (run row27087Orientation.signs 4 0x742042a774a07430)) = box27087_10_gram10_run0 := by decide +kernel

private theorem box27087_10_gram10_run : box27087_10_gram8_right.bind (run row27087Orientation.signs 4 0x742042a774a07430) = box27087_10_gram10_run0 :=
  box27087_10_gram10_run0_eq

def box27087_10_gram10 : Tree 12 := .close 4 0x742042a774a07430
private theorem box27087_10_gram10_checked : box27087_10_gram10.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box27087_10_gram10_run (by decide +kernel)

def box27087_10_gram8 : Tree 12 := .split 8 0x32108273213032102130321021303270 0 7 (88495807336811) box27087_10_gram9 box27087_10_gram10
private theorem box27087_10_gram8_checked : box27087_10_gram8.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box27087_10_gram8_run box27087_10_gram8_left_eq box27087_10_gram8_right_eq box27087_10_gram9_checked box27087_10_gram10_checked

def box27087_10_gram6 : Tree 12 := .split 4 0xa140a130a0729740 3 7 (92325316922571) box27087_10_gram7 box27087_10_gram8
private theorem box27087_10_gram6_checked : box27087_10_gram6.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27087_10_gram6_run box27087_10_gram6_left_eq box27087_10_gram6_right_eq box27087_10_gram7_checked box27087_10_gram8_checked

def box27087_10_gram4 : Tree 12 := .split 8 0xa25392414231421032102130a5733270 0 7 (67132444512624) box27087_10_gram5 box27087_10_gram6
private theorem box27087_10_gram4_checked : box27087_10_gram4.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27087_10_gram4_run box27087_10_gram4_left_eq box27087_10_gram4_right_eq box27087_10_gram5_checked box27087_10_gram6_checked

def box27087_10_gram2 : Tree 12 := .split 0 0x0 3 7 (69685450903131) box27087_10_gram3 box27087_10_gram4
private theorem box27087_10_gram2_checked : box27087_10_gram2.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27087_10_gram2_run box27087_10_gram2_left_eq box27087_10_gram2_right_eq box27087_10_gram3_checked box27087_10_gram4_checked

private def box27087_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram1_right.bind (run row27087Orientation.signs 1 0x9740))).map Grid.toRows)
private def box27087_10_gram11_run0 : Option (Grid 12) := box27087_10_gram11_run0Rows.map Grid.ofRows
private theorem box27087_10_gram11_run0_eq : (box27087_10_gram1_right.bind (run row27087Orientation.signs 1 0x9740)) = box27087_10_gram11_run0 := by decide +kernel

private theorem box27087_10_gram11_run : box27087_10_gram1_right.bind (run row27087Orientation.signs 1 0x9740) = box27087_10_gram11_run0 :=
  box27087_10_gram11_run0_eq

private def box27087_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram11_run0 0 0 3 7 (69685450903131) false).map Grid.toRows)
private def box27087_10_gram11_left : Option (Grid 12) := box27087_10_gram11_leftRows.map Grid.ofRows
private theorem box27087_10_gram11_left_eq : splitChild? row27087Orientation.signs box27087_10_gram11_run0 0 0 3 7 (69685450903131) false = box27087_10_gram11_left := by decide +kernel

private def box27087_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram11_run0 0 0 3 7 (69685450903131) true).map Grid.toRows)
private def box27087_10_gram11_right : Option (Grid 12) := box27087_10_gram11_rightRows.map Grid.ofRows
private theorem box27087_10_gram11_right_eq : splitChild? row27087Orientation.signs box27087_10_gram11_run0 0 0 3 7 (69685450903131) true = box27087_10_gram11_right := by decide +kernel

private def box27087_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7))).map Grid.toRows)
private def box27087_10_gram12_run0 : Option (Grid 12) := box27087_10_gram12_run0Rows.map Grid.ofRows
private theorem box27087_10_gram12_run0_eq : (box27087_10_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7)) = box27087_10_gram12_run0 := by decide +kernel

private theorem box27087_10_gram12_run : box27087_10_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7) = box27087_10_gram12_run0 :=
  box27087_10_gram12_run0_eq

def box27087_10_gram12 : Tree 12 := .close 2 0x732032a7
private theorem box27087_10_gram12_checked : box27087_10_gram12.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box27087_10_gram12_run (by decide +kernel)

private def box27087_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram11_right.bind (run row27087Orientation.signs 7 0xa25332707091978171307091a573))).map Grid.toRows)
private def box27087_10_gram13_run0 : Option (Grid 12) := box27087_10_gram13_run0Rows.map Grid.ofRows
private theorem box27087_10_gram13_run0_eq : (box27087_10_gram11_right.bind (run row27087Orientation.signs 7 0xa25332707091978171307091a573)) = box27087_10_gram13_run0 := by decide +kernel

private theorem box27087_10_gram13_run : box27087_10_gram11_right.bind (run row27087Orientation.signs 7 0xa25332707091978171307091a573) = box27087_10_gram13_run0 :=
  box27087_10_gram13_run0_eq

private def box27087_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram13_run0 0 0 0 7 (150203221808673) false).map Grid.toRows)
private def box27087_10_gram13_left : Option (Grid 12) := box27087_10_gram13_leftRows.map Grid.ofRows
private theorem box27087_10_gram13_left_eq : splitChild? row27087Orientation.signs box27087_10_gram13_run0 0 0 0 7 (150203221808673) false = box27087_10_gram13_left := by decide +kernel

private def box27087_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram13_run0 0 0 0 7 (150203221808673) true).map Grid.toRows)
private def box27087_10_gram13_right : Option (Grid 12) := box27087_10_gram13_rightRows.map Grid.ofRows
private theorem box27087_10_gram13_right_eq : splitChild? row27087Orientation.signs box27087_10_gram13_run0 0 0 0 7 (150203221808673) true = box27087_10_gram13_right := by decide +kernel

private def box27087_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram13_left.bind (run row27087Orientation.signs 14 0x721071a4a174a140741071a4a072a140a130a253a072327074307130))).map Grid.toRows)
private def box27087_10_gram14_run0 : Option (Grid 12) := box27087_10_gram14_run0Rows.map Grid.ofRows
private theorem box27087_10_gram14_run0_eq : (box27087_10_gram13_left.bind (run row27087Orientation.signs 14 0x721071a4a174a140741071a4a072a140a130a253a072327074307130)) = box27087_10_gram14_run0 := by decide +kernel

private theorem box27087_10_gram14_run : box27087_10_gram13_left.bind (run row27087Orientation.signs 14 0x721071a4a174a140741071a4a072a140a130a253a072327074307130) = box27087_10_gram14_run0 :=
  box27087_10_gram14_run0_eq

def box27087_10_gram14 : Tree 12 := .close 14 0x721071a4a174a140741071a4a072a140a130a253a072327074307130
private theorem box27087_10_gram14_checked : box27087_10_gram14.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box27087_10_gram14_run (by decide +kernel)

private def box27087_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram13_right.bind (run row27087Orientation.signs 32 0x504250414231542154902180827042708240324084307420542042a7508780a3a07285327091978142317490719021808270741080a34273a253a053a0725072a53270919781547190718071327071307410))).map Grid.toRows)
private def box27087_10_gram15_run0 : Option (Grid 12) := box27087_10_gram15_run0Rows.map Grid.ofRows
private theorem box27087_10_gram15_run0_eq : (box27087_10_gram13_right.bind (run row27087Orientation.signs 32 0x504250414231542154902180827042708240324084307420542042a7508780a3a07285327091978142317490719021808270741080a34273a253a053a0725072a53270919781547190718071327071307410)) = box27087_10_gram15_run0 := by decide +kernel

private def box27087_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram15_run0.bind (run row27087Orientation.signs 9 0x504250414231542154902180827042708240))).map Grid.toRows)
private def box27087_10_gram15_run32 : Option (Grid 12) := box27087_10_gram15_run32Rows.map Grid.ofRows
private theorem box27087_10_gram15_run32_eq : (box27087_10_gram15_run0.bind (run row27087Orientation.signs 9 0x504250414231542154902180827042708240)) = box27087_10_gram15_run32 := by decide +kernel

private theorem box27087_10_gram15_run : box27087_10_gram13_right.bind (run row27087Orientation.signs 41 0x504250414231542154902180827042708240324084307420542042a7508780a3a07285327091978142317490719021808270741080a34273a253a053a0725072a53270919781547190718071327071307410) = box27087_10_gram15_run32 :=
  run_from_eq row27087Orientation.signs 32 9 0x504250414231542154902180827042708240324084307420542042a7508780a3a07285327091978142317490719021808270741080a34273a253a053a0725072a53270919781547190718071327071307410 box27087_10_gram15_run0_eq (box27087_10_gram15_run32_eq)

def box27087_10_gram15 : Tree 12 := .close 41 0x504250414231542154902180827042708240324084307420542042a7508780a3a07285327091978142317490719021808270741080a34273a253a053a0725072a53270919781547190718071327071307410
private theorem box27087_10_gram15_checked : box27087_10_gram15.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box27087_10_gram15_run (by decide +kernel)

def box27087_10_gram13 : Tree 12 := .split 7 0xa25332707091978171307091a573 0 7 (150203221808673) box27087_10_gram14 box27087_10_gram15
private theorem box27087_10_gram13_checked : box27087_10_gram13.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box27087_10_gram13_run box27087_10_gram13_left_eq box27087_10_gram13_right_eq box27087_10_gram14_checked box27087_10_gram15_checked

def box27087_10_gram11 : Tree 12 := .split 1 0x9740 3 7 (69685450903131) box27087_10_gram12 box27087_10_gram13
private theorem box27087_10_gram11_checked : box27087_10_gram11.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27087_10_gram11_run box27087_10_gram11_left_eq box27087_10_gram11_right_eq box27087_10_gram12_checked box27087_10_gram13_checked

def box27087_10_gram1 : Tree 12 := .split 0 0x0 0 7 (109859170160999) box27087_10_gram2 box27087_10_gram11
private theorem box27087_10_gram1_checked : box27087_10_gram1.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27087_10_gram1_run box27087_10_gram1_left_eq box27087_10_gram1_right_eq box27087_10_gram2_checked box27087_10_gram11_checked

private def box27087_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram0_right.bind (run row27087Orientation.signs 8 0xa2539241423142103210213063753275))).map Grid.toRows)
private def box27087_10_gram16_run0 : Option (Grid 12) := box27087_10_gram16_run0Rows.map Grid.ofRows
private theorem box27087_10_gram16_run0_eq : (box27087_10_gram0_right.bind (run row27087Orientation.signs 8 0xa2539241423142103210213063753275)) = box27087_10_gram16_run0 := by decide +kernel

private theorem box27087_10_gram16_run : box27087_10_gram0_right.bind (run row27087Orientation.signs 8 0xa2539241423142103210213063753275) = box27087_10_gram16_run0 :=
  box27087_10_gram16_run0_eq

private def box27087_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram16_run0 0 0 0 7 (121389359292993) false).map Grid.toRows)
private def box27087_10_gram16_left : Option (Grid 12) := box27087_10_gram16_leftRows.map Grid.ofRows
private theorem box27087_10_gram16_left_eq : splitChild? row27087Orientation.signs box27087_10_gram16_run0 0 0 0 7 (121389359292993) false = box27087_10_gram16_left := by decide +kernel

private def box27087_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram16_run0 0 0 0 7 (121389359292993) true).map Grid.toRows)
private def box27087_10_gram16_right : Option (Grid 12) := box27087_10_gram16_rightRows.map Grid.ofRows
private theorem box27087_10_gram16_right_eq : splitChild? row27087Orientation.signs box27087_10_gram16_run0 0 0 0 7 (121389359292993) true = box27087_10_gram16_right := by decide +kernel

private def box27087_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram16_left.bind (run row27087Orientation.signs 3 0x321021303270))).map Grid.toRows)
private def box27087_10_gram17_run0 : Option (Grid 12) := box27087_10_gram17_run0Rows.map Grid.ofRows
private theorem box27087_10_gram17_run0_eq : (box27087_10_gram16_left.bind (run row27087Orientation.signs 3 0x321021303270)) = box27087_10_gram17_run0 := by decide +kernel

private theorem box27087_10_gram17_run : box27087_10_gram16_left.bind (run row27087Orientation.signs 3 0x321021303270) = box27087_10_gram17_run0 :=
  box27087_10_gram17_run0_eq

private def box27087_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram17_run0 0 0 0 7 (85184697769922) false).map Grid.toRows)
private def box27087_10_gram17_left : Option (Grid 12) := box27087_10_gram17_leftRows.map Grid.ofRows
private theorem box27087_10_gram17_left_eq : splitChild? row27087Orientation.signs box27087_10_gram17_run0 0 0 0 7 (85184697769922) false = box27087_10_gram17_left := by decide +kernel

private def box27087_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram17_run0 0 0 0 7 (85184697769922) true).map Grid.toRows)
private def box27087_10_gram17_right : Option (Grid 12) := box27087_10_gram17_rightRows.map Grid.ofRows
private theorem box27087_10_gram17_right_eq : splitChild? row27087Orientation.signs box27087_10_gram17_run0 0 0 0 7 (85184697769922) true = box27087_10_gram17_right := by decide +kernel

private def box27087_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram17_left.bind (run row27087Orientation.signs 4 0x3120327070323270))).map Grid.toRows)
private def box27087_10_gram18_run0 : Option (Grid 12) := box27087_10_gram18_run0Rows.map Grid.ofRows
private theorem box27087_10_gram18_run0_eq : (box27087_10_gram17_left.bind (run row27087Orientation.signs 4 0x3120327070323270)) = box27087_10_gram18_run0 := by decide +kernel

private theorem box27087_10_gram18_run : box27087_10_gram17_left.bind (run row27087Orientation.signs 4 0x3120327070323270) = box27087_10_gram18_run0 :=
  box27087_10_gram18_run0_eq

def box27087_10_gram18 : Tree 12 := .close 4 0x3120327070323270
private theorem box27087_10_gram18_checked : box27087_10_gram18.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box27087_10_gram18_run (by decide +kernel)

private def box27087_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram17_right.bind (run row27087Orientation.signs 11 0x632032106052a130213050a3a0723270974074307130))).map Grid.toRows)
private def box27087_10_gram19_run0 : Option (Grid 12) := box27087_10_gram19_run0Rows.map Grid.ofRows
private theorem box27087_10_gram19_run0_eq : (box27087_10_gram17_right.bind (run row27087Orientation.signs 11 0x632032106052a130213050a3a0723270974074307130)) = box27087_10_gram19_run0 := by decide +kernel

private theorem box27087_10_gram19_run : box27087_10_gram17_right.bind (run row27087Orientation.signs 11 0x632032106052a130213050a3a0723270974074307130) = box27087_10_gram19_run0 :=
  box27087_10_gram19_run0_eq

private def box27087_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram19_run0 0 0 3 7 (137437860392010) false).map Grid.toRows)
private def box27087_10_gram19_left : Option (Grid 12) := box27087_10_gram19_leftRows.map Grid.ofRows
private theorem box27087_10_gram19_left_eq : splitChild? row27087Orientation.signs box27087_10_gram19_run0 0 0 3 7 (137437860392010) false = box27087_10_gram19_left := by decide +kernel

private def box27087_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram19_run0 0 0 3 7 (137437860392010) true).map Grid.toRows)
private def box27087_10_gram19_right : Option (Grid 12) := box27087_10_gram19_rightRows.map Grid.ofRows
private theorem box27087_10_gram19_right_eq : splitChild? row27087Orientation.signs box27087_10_gram19_run0 0 0 3 7 (137437860392010) true = box27087_10_gram19_right := by decide +kernel

private def box27087_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram19_left.bind (run row27087Orientation.signs 7 0xa140a04184308620a17482738073))).map Grid.toRows)
private def box27087_10_gram20_run0 : Option (Grid 12) := box27087_10_gram20_run0Rows.map Grid.ofRows
private theorem box27087_10_gram20_run0_eq : (box27087_10_gram19_left.bind (run row27087Orientation.signs 7 0xa140a04184308620a17482738073)) = box27087_10_gram20_run0 := by decide +kernel

private theorem box27087_10_gram20_run : box27087_10_gram19_left.bind (run row27087Orientation.signs 7 0xa140a04184308620a17482738073) = box27087_10_gram20_run0 :=
  box27087_10_gram20_run0_eq

private def box27087_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram20_run0 0 0 0 7 (103287028531457) false).map Grid.toRows)
private def box27087_10_gram20_left : Option (Grid 12) := box27087_10_gram20_leftRows.map Grid.ofRows
private theorem box27087_10_gram20_left_eq : splitChild? row27087Orientation.signs box27087_10_gram20_run0 0 0 0 7 (103287028531457) false = box27087_10_gram20_left := by decide +kernel

private def box27087_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram20_run0 0 0 0 7 (103287028531457) true).map Grid.toRows)
private def box27087_10_gram20_right : Option (Grid 12) := box27087_10_gram20_rightRows.map Grid.ofRows
private theorem box27087_10_gram20_right_eq : splitChild? row27087Orientation.signs box27087_10_gram20_run0 0 0 0 7 (103287028531457) true = box27087_10_gram20_right := by decide +kernel

private def box27087_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram20_left.bind (run row27087Orientation.signs 18 0x9162926196212130321061a89281967186217621213061a8827376539781927132707130))).map Grid.toRows)
private def box27087_10_gram21_run0 : Option (Grid 12) := box27087_10_gram21_run0Rows.map Grid.ofRows
private theorem box27087_10_gram21_run0_eq : (box27087_10_gram20_left.bind (run row27087Orientation.signs 18 0x9162926196212130321061a89281967186217621213061a8827376539781927132707130)) = box27087_10_gram21_run0 := by decide +kernel

private theorem box27087_10_gram21_run : box27087_10_gram20_left.bind (run row27087Orientation.signs 18 0x9162926196212130321061a89281967186217621213061a8827376539781927132707130) = box27087_10_gram21_run0 :=
  box27087_10_gram21_run0_eq

def box27087_10_gram21 : Tree 12 := .close 18 0x9162926196212130321061a89281967186217621213061a8827376539781927132707130
private theorem box27087_10_gram21_checked : box27087_10_gram21.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box27087_10_gram21_run (by decide +kernel)

private def box27087_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram20_right.bind (run row27087Orientation.signs 32 0x9076906560a49674907465737653647263726072769197819671647176219521532174a042702130321061a842a781439281a041862184a074a08270a1402130862061a85087a17480738143a07274a08470a27032707130))).map Grid.toRows)
private def box27087_10_gram22_run0 : Option (Grid 12) := box27087_10_gram22_run0Rows.map Grid.ofRows
private theorem box27087_10_gram22_run0_eq : (box27087_10_gram20_right.bind (run row27087Orientation.signs 32 0x9076906560a49674907465737653647263726072769197819671647176219521532174a042702130321061a842a781439281a041862184a074a08270a1402130862061a85087a17480738143a07274a08470a27032707130)) = box27087_10_gram22_run0 := by decide +kernel

private def box27087_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram22_run0.bind (run row27087Orientation.signs 12 0x9076906560a4967490746573765364726372607276919781))).map Grid.toRows)
private def box27087_10_gram22_run32 : Option (Grid 12) := box27087_10_gram22_run32Rows.map Grid.ofRows
private theorem box27087_10_gram22_run32_eq : (box27087_10_gram22_run0.bind (run row27087Orientation.signs 12 0x9076906560a4967490746573765364726372607276919781)) = box27087_10_gram22_run32 := by decide +kernel

private theorem box27087_10_gram22_run : box27087_10_gram20_right.bind (run row27087Orientation.signs 44 0x9076906560a49674907465737653647263726072769197819671647176219521532174a042702130321061a842a781439281a041862184a074a08270a1402130862061a85087a17480738143a07274a08470a27032707130) = box27087_10_gram22_run32 :=
  run_from_eq row27087Orientation.signs 32 12 0x9076906560a49674907465737653647263726072769197819671647176219521532174a042702130321061a842a781439281a041862184a074a08270a1402130862061a85087a17480738143a07274a08470a27032707130 box27087_10_gram22_run0_eq (box27087_10_gram22_run32_eq)

def box27087_10_gram22 : Tree 12 := .close 44 0x9076906560a49674907465737653647263726072769197819671647176219521532174a042702130321061a842a781439281a041862184a074a08270a1402130862061a85087a17480738143a07274a08470a27032707130
private theorem box27087_10_gram22_checked : box27087_10_gram22.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box27087_10_gram22_run (by decide +kernel)

def box27087_10_gram20 : Tree 12 := .split 7 0xa140a04184308620a17482738073 0 7 (103287028531457) box27087_10_gram21 box27087_10_gram22
private theorem box27087_10_gram20_checked : box27087_10_gram20.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box27087_10_gram20_run box27087_10_gram20_left_eq box27087_10_gram20_right_eq box27087_10_gram21_checked box27087_10_gram22_checked

private def box27087_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram19_right.bind (run row27087Orientation.signs 2 0xa065a573))).map Grid.toRows)
private def box27087_10_gram23_run0 : Option (Grid 12) := box27087_10_gram23_run0Rows.map Grid.ofRows
private theorem box27087_10_gram23_run0_eq : (box27087_10_gram19_right.bind (run row27087Orientation.signs 2 0xa065a573)) = box27087_10_gram23_run0 := by decide +kernel

private theorem box27087_10_gram23_run : box27087_10_gram19_right.bind (run row27087Orientation.signs 2 0xa065a573) = box27087_10_gram23_run0 :=
  box27087_10_gram23_run0_eq

def box27087_10_gram23 : Tree 12 := .close 2 0xa065a573
private theorem box27087_10_gram23_checked : box27087_10_gram23.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box27087_10_gram23_run (by decide +kernel)

def box27087_10_gram19 : Tree 12 := .split 11 0x632032106052a130213050a3a0723270974074307130 3 7 (137437860392010) box27087_10_gram20 box27087_10_gram23
private theorem box27087_10_gram19_checked : box27087_10_gram19.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box27087_10_gram19_run box27087_10_gram19_left_eq box27087_10_gram19_right_eq box27087_10_gram20_checked box27087_10_gram23_checked

def box27087_10_gram17 : Tree 12 := .split 3 0x321021303270 0 7 (85184697769922) box27087_10_gram18 box27087_10_gram19
private theorem box27087_10_gram17_checked : box27087_10_gram17.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box27087_10_gram17_run box27087_10_gram17_left_eq box27087_10_gram17_right_eq box27087_10_gram18_checked box27087_10_gram19_checked

private def box27087_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram16_right.bind (run row27087Orientation.signs 6 0x607270918271807197407130))).map Grid.toRows)
private def box27087_10_gram24_run0 : Option (Grid 12) := box27087_10_gram24_run0Rows.map Grid.ofRows
private theorem box27087_10_gram24_run0_eq : (box27087_10_gram16_right.bind (run row27087Orientation.signs 6 0x607270918271807197407130)) = box27087_10_gram24_run0 := by decide +kernel

private theorem box27087_10_gram24_run : box27087_10_gram16_right.bind (run row27087Orientation.signs 6 0x607270918271807197407130) = box27087_10_gram24_run0 :=
  box27087_10_gram24_run0_eq

private def box27087_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram24_run0 0 0 0 7 (154784875623835) false).map Grid.toRows)
private def box27087_10_gram24_left : Option (Grid 12) := box27087_10_gram24_leftRows.map Grid.ofRows
private theorem box27087_10_gram24_left_eq : splitChild? row27087Orientation.signs box27087_10_gram24_run0 0 0 0 7 (154784875623835) false = box27087_10_gram24_left := by decide +kernel

private def box27087_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram24_run0 0 0 0 7 (154784875623835) true).map Grid.toRows)
private def box27087_10_gram24_right : Option (Grid 12) := box27087_10_gram24_rightRows.map Grid.ofRows
private theorem box27087_10_gram24_right_eq : splitChild? row27087Orientation.signs box27087_10_gram24_run0 0 0 0 7 (154784875623835) true = box27087_10_gram24_right := by decide +kernel

private def box27087_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram24_left.bind (run row27087Orientation.signs 32 0x327576538043534184a06350541065a38043a5715341a041504184a054a06350a14063205410a17465a38043a0726052a5715341504184a074a054a0a270a1406320541050a3a253605254a1a571a0413270a140a1305087a17480a350a3a072734174307130))).map Grid.toRows)
private def box27087_10_gram25_run0 : Option (Grid 12) := box27087_10_gram25_run0Rows.map Grid.ofRows
private theorem box27087_10_gram25_run0_eq : (box27087_10_gram24_left.bind (run row27087Orientation.signs 32 0x327576538043534184a06350541065a38043a5715341a041504184a054a06350a14063205410a17465a38043a0726052a5715341504184a074a054a0a270a1406320541050a3a253605254a1a571a0413270a140a1305087a17480a350a3a072734174307130)) = box27087_10_gram25_run0 := by decide +kernel

private def box27087_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram25_run0.bind (run row27087Orientation.signs 19 0x327576538043534184a06350541065a38043a5715341a041504184a054a06350a14063205410))).map Grid.toRows)
private def box27087_10_gram25_run32 : Option (Grid 12) := box27087_10_gram25_run32Rows.map Grid.ofRows
private theorem box27087_10_gram25_run32_eq : (box27087_10_gram25_run0.bind (run row27087Orientation.signs 19 0x327576538043534184a06350541065a38043a5715341a041504184a054a06350a14063205410)) = box27087_10_gram25_run32 := by decide +kernel

private theorem box27087_10_gram25_run : box27087_10_gram24_left.bind (run row27087Orientation.signs 51 0x327576538043534184a06350541065a38043a5715341a041504184a054a06350a14063205410a17465a38043a0726052a5715341504184a074a054a0a270a1406320541050a3a253605254a1a571a0413270a140a1305087a17480a350a3a072734174307130) = box27087_10_gram25_run32 :=
  run_from_eq row27087Orientation.signs 32 19 0x327576538043534184a06350541065a38043a5715341a041504184a054a06350a14063205410a17465a38043a0726052a5715341504184a074a054a0a270a1406320541050a3a253605254a1a571a0413270a140a1305087a17480a350a3a072734174307130 box27087_10_gram25_run0_eq (box27087_10_gram25_run32_eq)

private def box27087_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram25_run32 0 0 3 7 (140154045018737) false).map Grid.toRows)
private def box27087_10_gram25_left : Option (Grid 12) := box27087_10_gram25_leftRows.map Grid.ofRows
private theorem box27087_10_gram25_left_eq : splitChild? row27087Orientation.signs box27087_10_gram25_run32 0 0 3 7 (140154045018737) false = box27087_10_gram25_left := by decide +kernel

private def box27087_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_10_gram25_run32 0 0 3 7 (140154045018737) true).map Grid.toRows)
private def box27087_10_gram25_right : Option (Grid 12) := box27087_10_gram25_rightRows.map Grid.ofRows
private theorem box27087_10_gram25_right_eq : splitChild? row27087Orientation.signs box27087_10_gram25_run32 0 0 3 7 (140154045018737) true = box27087_10_gram25_right := by decide +kernel

private def box27087_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram25_left.bind (run row27087Orientation.signs 25 0x706276a060a46072769197816471762174a0218061a88043862184a0218061a78273807376538043867284a082703270a140))).map Grid.toRows)
private def box27087_10_gram26_run0 : Option (Grid 12) := box27087_10_gram26_run0Rows.map Grid.ofRows
private theorem box27087_10_gram26_run0_eq : (box27087_10_gram25_left.bind (run row27087Orientation.signs 25 0x706276a060a46072769197816471762174a0218061a88043862184a0218061a78273807376538043867284a082703270a140)) = box27087_10_gram26_run0 := by decide +kernel

private theorem box27087_10_gram26_run : box27087_10_gram25_left.bind (run row27087Orientation.signs 25 0x706276a060a46072769197816471762174a0218061a88043862184a0218061a78273807376538043867284a082703270a140) = box27087_10_gram26_run0 :=
  box27087_10_gram26_run0_eq

def box27087_10_gram26 : Tree 12 := .close 25 0x706276a060a46072769197816471762174a0218061a88043862184a0218061a78273807376538043867284a082703270a140
private theorem box27087_10_gram26_checked : box27087_10_gram26.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box27087_10_gram26_run (by decide +kernel)

private def box27087_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram25_right.bind (run row27087Orientation.signs 2 0xa065a573))).map Grid.toRows)
private def box27087_10_gram27_run0 : Option (Grid 12) := box27087_10_gram27_run0Rows.map Grid.ofRows
private theorem box27087_10_gram27_run0_eq : (box27087_10_gram25_right.bind (run row27087Orientation.signs 2 0xa065a573)) = box27087_10_gram27_run0 := by decide +kernel

private theorem box27087_10_gram27_run : box27087_10_gram25_right.bind (run row27087Orientation.signs 2 0xa065a573) = box27087_10_gram27_run0 :=
  box27087_10_gram27_run0_eq

def box27087_10_gram27 : Tree 12 := .close 2 0xa065a573
private theorem box27087_10_gram27_checked : box27087_10_gram27.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box27087_10_gram27_run (by decide +kernel)

def box27087_10_gram25 : Tree 12 := .split 51 0x327576538043534184a06350541065a38043a5715341a041504184a054a06350a14063205410a17465a38043a0726052a5715341504184a074a054a0a270a1406320541050a3a253605254a1a571a0413270a140a1305087a17480a350a3a072734174307130 3 7 (140154045018737) box27087_10_gram26 box27087_10_gram27
private theorem box27087_10_gram25_checked : box27087_10_gram25.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box27087_10_gram25_run box27087_10_gram25_left_eq box27087_10_gram25_right_eq box27087_10_gram26_checked box27087_10_gram27_checked

private def box27087_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_10_gram24_right.bind (run row27087Orientation.signs 9 0x40a7a074a053a07250717041743171307410))).map Grid.toRows)
private def box27087_10_gram28_run0 : Option (Grid 12) := box27087_10_gram28_run0Rows.map Grid.ofRows
private theorem box27087_10_gram28_run0_eq : (box27087_10_gram24_right.bind (run row27087Orientation.signs 9 0x40a7a074a053a07250717041743171307410)) = box27087_10_gram28_run0 := by decide +kernel

private theorem box27087_10_gram28_run : box27087_10_gram24_right.bind (run row27087Orientation.signs 9 0x40a7a074a053a07250717041743171307410) = box27087_10_gram28_run0 :=
  box27087_10_gram28_run0_eq

def box27087_10_gram28 : Tree 12 := .close 9 0x40a7a074a053a07250717041743171307410
private theorem box27087_10_gram28_checked : box27087_10_gram28.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box27087_10_gram28_run (by decide +kernel)

def box27087_10_gram24 : Tree 12 := .split 6 0x607270918271807197407130 0 7 (154784875623835) box27087_10_gram25 box27087_10_gram28
private theorem box27087_10_gram24_checked : box27087_10_gram24.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box27087_10_gram24_run box27087_10_gram24_left_eq box27087_10_gram24_right_eq box27087_10_gram25_checked box27087_10_gram28_checked

def box27087_10_gram16 : Tree 12 := .split 8 0xa2539241423142103210213063753275 0 7 (121389359292993) box27087_10_gram17 box27087_10_gram24
private theorem box27087_10_gram16_checked : box27087_10_gram16.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27087_10_gram16_run box27087_10_gram16_left_eq box27087_10_gram16_right_eq box27087_10_gram17_checked box27087_10_gram24_checked

def box27087_10_gram0 : Tree 12 := .split 6 0xa2533210a043615290412150 3 7 (114965182942012) box27087_10_gram1 box27087_10_gram16
private theorem box27087_10_gram0_checked : box27087_10_gram0.checkToFrom row27087Orientation.signs (fun _ => false) box27087_10_start = true :=
  Tree.checkToFrom_split_eq box27087_10_gram0_run box27087_10_gram0_left_eq box27087_10_gram0_right_eq box27087_10_gram1_checked box27087_10_gram16_checked

def box27087_10 : CoherenceTree 12 := .box box27087_10_gram0

theorem box27087_10_checked : box27087_10.withAngles row27087Pattern row27087Orientation.signs row27087Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27087Pattern) (s := row27087Orientation.signs) (cuts := row27087Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27087_10_gram0)
    box27087_10_start_eq box27087_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
