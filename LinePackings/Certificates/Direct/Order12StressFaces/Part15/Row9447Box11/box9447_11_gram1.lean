module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box11.Bounds

/-! # Gram checks for row 9447 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box9447_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram0_left.bind (run row9447Orientation.signs 11 0x32402140431040314310403143104031431040314310))).map Grid.toRows)
private def box9447_11_gram1_run0 : Option (Grid 12) := box9447_11_gram1_run0Rows.map Grid.ofRows
private theorem box9447_11_gram1_run0_eq : (box9447_11_gram0_left.bind (run row9447Orientation.signs 11 0x32402140431040314310403143104031431040314310)) = box9447_11_gram1_run0 := by decide +kernel

private theorem box9447_11_gram1_run : box9447_11_gram0_left.bind (run row9447Orientation.signs 11 0x32402140431040314310403143104031431040314310) = box9447_11_gram1_run0 :=
  box9447_11_gram1_run0_eq

private def box9447_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram1_run0 0 0 6 7 (106825195256423) false).map Grid.toRows)
private def box9447_11_gram1_left : Option (Grid 12) := box9447_11_gram1_leftRows.map Grid.ofRows
private theorem box9447_11_gram1_left_eq : splitChild? row9447Orientation.signs box9447_11_gram1_run0 0 0 6 7 (106825195256423) false = box9447_11_gram1_left := by decide +kernel

private def box9447_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram1_run0 0 0 6 7 (106825195256423) true).map Grid.toRows)
private def box9447_11_gram1_right : Option (Grid 12) := box9447_11_gram1_rightRows.map Grid.ofRows
private theorem box9447_11_gram1_right_eq : splitChild? row9447Orientation.signs box9447_11_gram1_run0 0 0 6 7 (106825195256423) true = box9447_11_gram1_right := by decide +kernel

private theorem box9447_11_gram2_run : box9447_11_gram1_left.bind (run row9447Orientation.signs 0 0x0) = box9447_11_gram1_left :=
  run_from_zero row9447Orientation.signs 0 box9447_11_gram1_left

private def box9447_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram1_left 0 0 7 8 (75518390487554) false).map Grid.toRows)
private def box9447_11_gram2_left : Option (Grid 12) := box9447_11_gram2_leftRows.map Grid.ofRows
private theorem box9447_11_gram2_left_eq : splitChild? row9447Orientation.signs box9447_11_gram1_left 0 0 7 8 (75518390487554) false = box9447_11_gram2_left := by decide +kernel

private def box9447_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram1_left 0 0 7 8 (75518390487554) true).map Grid.toRows)
private def box9447_11_gram2_right : Option (Grid 12) := box9447_11_gram2_rightRows.map Grid.ofRows
private theorem box9447_11_gram2_right_eq : splitChild? row9447Orientation.signs box9447_11_gram1_left 0 0 7 8 (75518390487554) true = box9447_11_gram2_right := by decide +kernel

private def box9447_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram2_left.bind (run row9447Orientation.signs 22 0x40a1a48032404310a38787a3a183a07340a1a480a38787a3a183a38787a3a073a38787a37230a38770838173))).map Grid.toRows)
private def box9447_11_gram3_run0 : Option (Grid 12) := box9447_11_gram3_run0Rows.map Grid.ofRows
private theorem box9447_11_gram3_run0_eq : (box9447_11_gram2_left.bind (run row9447Orientation.signs 22 0x40a1a48032404310a38787a3a183a07340a1a480a38787a3a183a38787a3a073a38787a37230a38770838173)) = box9447_11_gram3_run0 := by decide +kernel

private theorem box9447_11_gram3_run : box9447_11_gram2_left.bind (run row9447Orientation.signs 22 0x40a1a48032404310a38787a3a183a07340a1a480a38787a3a183a38787a3a073a38787a37230a38770838173) = box9447_11_gram3_run0 :=
  box9447_11_gram3_run0_eq

private def box9447_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram3_run0 0 0 6 7 (68350783605012) false).map Grid.toRows)
private def box9447_11_gram3_left : Option (Grid 12) := box9447_11_gram3_leftRows.map Grid.ofRows
private theorem box9447_11_gram3_left_eq : splitChild? row9447Orientation.signs box9447_11_gram3_run0 0 0 6 7 (68350783605012) false = box9447_11_gram3_left := by decide +kernel

private def box9447_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram3_run0 0 0 6 7 (68350783605012) true).map Grid.toRows)
private def box9447_11_gram3_right : Option (Grid 12) := box9447_11_gram3_rightRows.map Grid.ofRows
private theorem box9447_11_gram3_right_eq : splitChild? row9447Orientation.signs box9447_11_gram3_run0 0 0 6 7 (68350783605012) true = box9447_11_gram3_right := by decide +kernel

private def box9447_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram3_left.bind (run row9447Orientation.signs 13 0x98b79764978292b87486b2867286827674838273726374a18240))).map Grid.toRows)
private def box9447_11_gram4_run0 : Option (Grid 12) := box9447_11_gram4_run0Rows.map Grid.ofRows
private theorem box9447_11_gram4_run0_eq : (box9447_11_gram3_left.bind (run row9447Orientation.signs 13 0x98b79764978292b87486b2867286827674838273726374a18240)) = box9447_11_gram4_run0 := by decide +kernel

private theorem box9447_11_gram4_run : box9447_11_gram3_left.bind (run row9447Orientation.signs 13 0x98b79764978292b87486b2867286827674838273726374a18240) = box9447_11_gram4_run0 :=
  box9447_11_gram4_run0_eq

def box9447_11_gram4 : Tree 12 := .close 13 0x98b79764978292b87486b2867286827674838273726374a18240
private theorem box9447_11_gram4_checked : box9447_11_gram4.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box9447_11_gram4_run (by decide +kernel)

private def box9447_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram3_right.bind (run row9447Orientation.signs 17 0x74b6b4867486b87676b4b463b43263a8a687b38774b67486b37687a37483a6434310))).map Grid.toRows)
private def box9447_11_gram5_run0 : Option (Grid 12) := box9447_11_gram5_run0Rows.map Grid.ofRows
private theorem box9447_11_gram5_run0_eq : (box9447_11_gram3_right.bind (run row9447Orientation.signs 17 0x74b6b4867486b87676b4b463b43263a8a687b38774b67486b37687a37483a6434310)) = box9447_11_gram5_run0 := by decide +kernel

private theorem box9447_11_gram5_run : box9447_11_gram3_right.bind (run row9447Orientation.signs 17 0x74b6b4867486b87676b4b463b43263a8a687b38774b67486b37687a37483a6434310) = box9447_11_gram5_run0 :=
  box9447_11_gram5_run0_eq

def box9447_11_gram5 : Tree 12 := .close 17 0x74b6b4867486b87676b4b463b43263a8a687b38774b67486b37687a37483a6434310
private theorem box9447_11_gram5_checked : box9447_11_gram5.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box9447_11_gram5_run (by decide +kernel)

def box9447_11_gram3 : Tree 12 := .split 22 0x40a1a48032404310a38787a3a183a07340a1a480a38787a3a183a38787a3a073a38787a37230a38770838173 6 7 (68350783605012) box9447_11_gram4 box9447_11_gram5
private theorem box9447_11_gram3_checked : box9447_11_gram3.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box9447_11_gram3_run box9447_11_gram3_left_eq box9447_11_gram3_right_eq box9447_11_gram4_checked box9447_11_gram5_checked

private def box9447_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram2_right.bind (run row9447Orientation.signs 1 0x7483))).map Grid.toRows)
private def box9447_11_gram6_run0 : Option (Grid 12) := box9447_11_gram6_run0Rows.map Grid.ofRows
private theorem box9447_11_gram6_run0_eq : (box9447_11_gram2_right.bind (run row9447Orientation.signs 1 0x7483)) = box9447_11_gram6_run0 := by decide +kernel

private theorem box9447_11_gram6_run : box9447_11_gram2_right.bind (run row9447Orientation.signs 1 0x7483) = box9447_11_gram6_run0 :=
  box9447_11_gram6_run0_eq

private def box9447_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram6_run0 0 0 6 7 (68350783605012) false).map Grid.toRows)
private def box9447_11_gram6_left : Option (Grid 12) := box9447_11_gram6_leftRows.map Grid.ofRows
private theorem box9447_11_gram6_left_eq : splitChild? row9447Orientation.signs box9447_11_gram6_run0 0 0 6 7 (68350783605012) false = box9447_11_gram6_left := by decide +kernel

private def box9447_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram6_run0 0 0 6 7 (68350783605012) true).map Grid.toRows)
private def box9447_11_gram6_right : Option (Grid 12) := box9447_11_gram6_rightRows.map Grid.ofRows
private theorem box9447_11_gram6_right_eq : splitChild? row9447Orientation.signs box9447_11_gram6_run0 0 0 6 7 (68350783605012) true = box9447_11_gram6_right := by decide +kernel

private def box9447_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram6_left.bind (run row9447Orientation.signs 1 0x7486))).map Grid.toRows)
private def box9447_11_gram7_run0 : Option (Grid 12) := box9447_11_gram7_run0Rows.map Grid.ofRows
private theorem box9447_11_gram7_run0_eq : (box9447_11_gram6_left.bind (run row9447Orientation.signs 1 0x7486)) = box9447_11_gram7_run0 := by decide +kernel

private theorem box9447_11_gram7_run : box9447_11_gram6_left.bind (run row9447Orientation.signs 1 0x7486) = box9447_11_gram7_run0 :=
  box9447_11_gram7_run0_eq

private def box9447_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram7_run0 0 0 7 8 (96400643942885) false).map Grid.toRows)
private def box9447_11_gram7_left : Option (Grid 12) := box9447_11_gram7_leftRows.map Grid.ofRows
private theorem box9447_11_gram7_left_eq : splitChild? row9447Orientation.signs box9447_11_gram7_run0 0 0 7 8 (96400643942885) false = box9447_11_gram7_left := by decide +kernel

private def box9447_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram7_run0 0 0 7 8 (96400643942885) true).map Grid.toRows)
private def box9447_11_gram7_right : Option (Grid 12) := box9447_11_gram7_rightRows.map Grid.ofRows
private theorem box9447_11_gram7_right_eq : splitChild? row9447Orientation.signs box9447_11_gram7_run0 0 0 7 8 (96400643942885) true = box9447_11_gram7_right := by decide +kernel

private def box9447_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram7_left.bind (run row9447Orientation.signs 1 0x7486))).map Grid.toRows)
private def box9447_11_gram8_run0 : Option (Grid 12) := box9447_11_gram8_run0Rows.map Grid.ofRows
private theorem box9447_11_gram8_run0_eq : (box9447_11_gram7_left.bind (run row9447Orientation.signs 1 0x7486)) = box9447_11_gram8_run0 := by decide +kernel

private theorem box9447_11_gram8_run : box9447_11_gram7_left.bind (run row9447Orientation.signs 1 0x7486) = box9447_11_gram8_run0 :=
  box9447_11_gram8_run0_eq

private def box9447_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram8_run0 0 0 6 7 (49113577779307) false).map Grid.toRows)
private def box9447_11_gram8_left : Option (Grid 12) := box9447_11_gram8_leftRows.map Grid.ofRows
private theorem box9447_11_gram8_left_eq : splitChild? row9447Orientation.signs box9447_11_gram8_run0 0 0 6 7 (49113577779307) false = box9447_11_gram8_left := by decide +kernel

private def box9447_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram8_run0 0 0 6 7 (49113577779307) true).map Grid.toRows)
private def box9447_11_gram8_right : Option (Grid 12) := box9447_11_gram8_rightRows.map Grid.ofRows
private theorem box9447_11_gram8_right_eq : splitChild? row9447Orientation.signs box9447_11_gram8_run0 0 0 6 7 (49113577779307) true = box9447_11_gram8_right := by decide +kernel

private def box9447_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram8_left.bind (run row9447Orientation.signs 8 0x876474b997b89764978474b67486b476))).map Grid.toRows)
private def box9447_11_gram9_run0 : Option (Grid 12) := box9447_11_gram9_run0Rows.map Grid.ofRows
private theorem box9447_11_gram9_run0_eq : (box9447_11_gram8_left.bind (run row9447Orientation.signs 8 0x876474b997b89764978474b67486b476)) = box9447_11_gram9_run0 := by decide +kernel

private theorem box9447_11_gram9_run : box9447_11_gram8_left.bind (run row9447Orientation.signs 8 0x876474b997b89764978474b67486b476) = box9447_11_gram9_run0 :=
  box9447_11_gram9_run0_eq

def box9447_11_gram9 : Tree 12 := .close 8 0x876474b997b89764978474b67486b476
private theorem box9447_11_gram9_checked : box9447_11_gram9.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box9447_11_gram9_run (by decide +kernel)

private def box9447_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram8_right.bind (run row9447Orientation.signs 5 0x74b6b4867486b876b476))).map Grid.toRows)
private def box9447_11_gram10_run0 : Option (Grid 12) := box9447_11_gram10_run0Rows.map Grid.ofRows
private theorem box9447_11_gram10_run0_eq : (box9447_11_gram8_right.bind (run row9447Orientation.signs 5 0x74b6b4867486b876b476)) = box9447_11_gram10_run0 := by decide +kernel

private theorem box9447_11_gram10_run : box9447_11_gram8_right.bind (run row9447Orientation.signs 5 0x74b6b4867486b876b476) = box9447_11_gram10_run0 :=
  box9447_11_gram10_run0_eq

def box9447_11_gram10 : Tree 12 := .close 5 0x74b6b4867486b876b476
private theorem box9447_11_gram10_checked : box9447_11_gram10.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box9447_11_gram10_run (by decide +kernel)

def box9447_11_gram8 : Tree 12 := .split 1 0x7486 6 7 (49113577779307) box9447_11_gram9 box9447_11_gram10
private theorem box9447_11_gram8_checked : box9447_11_gram8.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box9447_11_gram8_run box9447_11_gram8_left_eq box9447_11_gram8_right_eq box9447_11_gram9_checked box9447_11_gram10_checked

private def box9447_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram7_right.bind (run row9447Orientation.signs 1 0xa387))).map Grid.toRows)
private def box9447_11_gram11_run0 : Option (Grid 12) := box9447_11_gram11_run0Rows.map Grid.ofRows
private theorem box9447_11_gram11_run0_eq : (box9447_11_gram7_right.bind (run row9447Orientation.signs 1 0xa387)) = box9447_11_gram11_run0 := by decide +kernel

private theorem box9447_11_gram11_run : box9447_11_gram7_right.bind (run row9447Orientation.signs 1 0xa387) = box9447_11_gram11_run0 :=
  box9447_11_gram11_run0_eq

private def box9447_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram11_run0 0 0 6 7 (49113577779307) false).map Grid.toRows)
private def box9447_11_gram11_left : Option (Grid 12) := box9447_11_gram11_leftRows.map Grid.ofRows
private theorem box9447_11_gram11_left_eq : splitChild? row9447Orientation.signs box9447_11_gram11_run0 0 0 6 7 (49113577779307) false = box9447_11_gram11_left := by decide +kernel

private def box9447_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram11_run0 0 0 6 7 (49113577779307) true).map Grid.toRows)
private def box9447_11_gram11_right : Option (Grid 12) := box9447_11_gram11_rightRows.map Grid.ofRows
private theorem box9447_11_gram11_right_eq : splitChild? row9447Orientation.signs box9447_11_gram11_run0 0 0 6 7 (49113577779307) true = box9447_11_gram11_right := by decide +kernel

private def box9447_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram11_left.bind (run row9447Orientation.signs 32 0x9732321093b792637263216397b22130321063a8b286b376b27682769364926372632163a67143212130321063a842769364716321636132a671726143212130321063a842767263716321636132a6712130321063a8716321636132a6712130321063a8716321636132a6712130321071632163613293412130321063a821639142a67121303210a183716321632130321063a8a68774b67486b17681762176a67372637163))).map Grid.toRows)
private def box9447_11_gram12_run0 : Option (Grid 12) := box9447_11_gram12_run0Rows.map Grid.ofRows
private theorem box9447_11_gram12_run0_eq : (box9447_11_gram11_left.bind (run row9447Orientation.signs 32 0x9732321093b792637263216397b22130321063a8b286b376b27682769364926372632163a67143212130321063a842769364716321636132a671726143212130321063a842767263716321636132a6712130321063a8716321636132a6712130321063a8716321636132a6712130321071632163613293412130321063a821639142a67121303210a183716321632130321063a8a68774b67486b17681762176a67372637163)) = box9447_11_gram12_run0 := by decide +kernel

private def box9447_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram12_run0.bind (run row9447Orientation.signs 32 0x9732321093b792637263216397b22130321063a8b286b376b27682769364926372632163a67143212130321063a842769364716321636132a671726143212130321063a842767263716321636132a6712130321063a8716321636132a6712130321063a87163))).map Grid.toRows)
private def box9447_11_gram12_run32 : Option (Grid 12) := box9447_11_gram12_run32Rows.map Grid.ofRows
private theorem box9447_11_gram12_run32_eq : (box9447_11_gram12_run0.bind (run row9447Orientation.signs 32 0x9732321093b792637263216397b22130321063a8b286b376b27682769364926372632163a67143212130321063a842769364716321636132a671726143212130321063a842767263716321636132a6712130321063a8716321636132a6712130321063a87163)) = box9447_11_gram12_run32 := by decide +kernel

private def box9447_11_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram12_run32.bind (run row9447Orientation.signs 19 0x9732321093b792637263216397b22130321063a8b286b376b27682769364926372632163a671))).map Grid.toRows)
private def box9447_11_gram12_run64 : Option (Grid 12) := box9447_11_gram12_run64Rows.map Grid.ofRows
private theorem box9447_11_gram12_run64_eq : (box9447_11_gram12_run32.bind (run row9447Orientation.signs 19 0x9732321093b792637263216397b22130321063a8b286b376b27682769364926372632163a671)) = box9447_11_gram12_run64 := by decide +kernel

private theorem box9447_11_gram12_run : box9447_11_gram11_left.bind (run row9447Orientation.signs 83 0x9732321093b792637263216397b22130321063a8b286b376b27682769364926372632163a67143212130321063a842769364716321636132a671726143212130321063a842767263716321636132a6712130321063a8716321636132a6712130321063a8716321636132a6712130321071632163613293412130321063a821639142a67121303210a183716321632130321063a8a68774b67486b17681762176a67372637163) = box9447_11_gram12_run64 :=
  run_from_eq row9447Orientation.signs 32 51 0x9732321093b792637263216397b22130321063a8b286b376b27682769364926372632163a67143212130321063a842769364716321636132a671726143212130321063a842767263716321636132a6712130321063a8716321636132a6712130321063a8716321636132a6712130321071632163613293412130321063a821639142a67121303210a183716321632130321063a8a68774b67486b17681762176a67372637163 box9447_11_gram12_run0_eq (run_from_eq row9447Orientation.signs 32 19 0x9732321093b792637263216397b22130321063a8b286b376b27682769364926372632163a67143212130321063a842769364716321636132a671726143212130321063a842767263716321636132a6712130321063a8716321636132a6712130321063a87163 box9447_11_gram12_run32_eq (box9447_11_gram12_run64_eq))

private def box9447_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram12_run64 0 0 7 8 (106841770670551) false).map Grid.toRows)
private def box9447_11_gram12_left : Option (Grid 12) := box9447_11_gram12_leftRows.map Grid.ofRows
private theorem box9447_11_gram12_left_eq : splitChild? row9447Orientation.signs box9447_11_gram12_run64 0 0 7 8 (106841770670551) false = box9447_11_gram12_left := by decide +kernel

private def box9447_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram12_run64 0 0 7 8 (106841770670551) true).map Grid.toRows)
private def box9447_11_gram12_right : Option (Grid 12) := box9447_11_gram12_rightRows.map Grid.ofRows
private theorem box9447_11_gram12_right_eq : splitChild? row9447Orientation.signs box9447_11_gram12_run64 0 0 7 8 (106841770670551) true = box9447_11_gram12_right := by decide +kernel

private def box9447_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram12_left.bind (run row9447Orientation.signs 32 0x3120329898b793b7b387b896829692a5a29596849864a2739632a940321063a8a486b37692a5a2959074a273a073926372632163706390426032a67140314321a94021303210b3a863a890b7ba87b087a486937643764276907692a59674726371632163706361326032ba71a671a27140314321a9402130321074b997b896b890b898b7b0879087a486b186ba76427697648164a183a07380737263716321637063b0629042b13261326032603140314321213074b963a8a687a3877486b28682764276976470839632b4324361))).map Grid.toRows)
private def box9447_11_gram13_run0 : Option (Grid 12) := box9447_11_gram13_run0Rows.map Grid.ofRows
private theorem box9447_11_gram13_run0_eq : (box9447_11_gram12_left.bind (run row9447Orientation.signs 32 0x3120329898b793b7b387b896829692a5a29596849864a2739632a940321063a8a486b37692a5a2959074a273a073926372632163706390426032a67140314321a94021303210b3a863a890b7ba87b087a486937643764276907692a59674726371632163706361326032ba71a671a27140314321a9402130321074b997b896b890b898b7b0879087a486b186ba76427697648164a183a07380737263716321637063b0629042b13261326032603140314321213074b963a8a687a3877486b28682764276976470839632b4324361)) = box9447_11_gram13_run0 := by decide +kernel

private def box9447_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram13_run0.bind (run row9447Orientation.signs 32 0x3120329898b793b7b387b896829692a5a29596849864a2739632a940321063a8a486b37692a5a2959074a273a073926372632163706390426032a67140314321a94021303210b3a863a890b7ba87b087a486937643764276907692a59674726371632163706361326032ba71a671a27140314321a9402130321074b997b896b890b898b7b0879087a486b186ba76))).map Grid.toRows)
private def box9447_11_gram13_run32 : Option (Grid 12) := box9447_11_gram13_run32Rows.map Grid.ofRows
private theorem box9447_11_gram13_run32_eq : (box9447_11_gram13_run0.bind (run row9447Orientation.signs 32 0x3120329898b793b7b387b896829692a5a29596849864a2739632a940321063a8a486b37692a5a2959074a273a073926372632163706390426032a67140314321a94021303210b3a863a890b7ba87b087a486937643764276907692a59674726371632163706361326032ba71a671a27140314321a9402130321074b997b896b890b898b7b0879087a486b186ba76)) = box9447_11_gram13_run32 := by decide +kernel

private def box9447_11_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram13_run32.bind (run row9447Orientation.signs 32 0x3120329898b793b7b387b896829692a5a29596849864a2739632a940321063a8a486b37692a5a2959074a273a073926372632163706390426032a67140314321a94021303210b3a863a890b7ba87))).map Grid.toRows)
private def box9447_11_gram13_run64 : Option (Grid 12) := box9447_11_gram13_run64Rows.map Grid.ofRows
private theorem box9447_11_gram13_run64_eq : (box9447_11_gram13_run32.bind (run row9447Orientation.signs 32 0x3120329898b793b7b387b896829692a5a29596849864a2739632a940321063a8a486b37692a5a2959074a273a073926372632163706390426032a67140314321a94021303210b3a863a890b7ba87)) = box9447_11_gram13_run64 := by decide +kernel

private def box9447_11_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram13_run64.bind (run row9447Orientation.signs 7 0x3120329898b793b7b387b8968296))).map Grid.toRows)
private def box9447_11_gram13_run96 : Option (Grid 12) := box9447_11_gram13_run96Rows.map Grid.ofRows
private theorem box9447_11_gram13_run96_eq : (box9447_11_gram13_run64.bind (run row9447Orientation.signs 7 0x3120329898b793b7b387b8968296)) = box9447_11_gram13_run96 := by decide +kernel

private theorem box9447_11_gram13_run : box9447_11_gram12_left.bind (run row9447Orientation.signs 103 0x3120329898b793b7b387b896829692a5a29596849864a2739632a940321063a8a486b37692a5a2959074a273a073926372632163706390426032a67140314321a94021303210b3a863a890b7ba87b087a486937643764276907692a59674726371632163706361326032ba71a671a27140314321a9402130321074b997b896b890b898b7b0879087a486b186ba76427697648164a183a07380737263716321637063b0629042b13261326032603140314321213074b963a8a687a3877486b28682764276976470839632b4324361) = box9447_11_gram13_run96 :=
  run_from_eq row9447Orientation.signs 32 71 0x3120329898b793b7b387b896829692a5a29596849864a2739632a940321063a8a486b37692a5a2959074a273a073926372632163706390426032a67140314321a94021303210b3a863a890b7ba87b087a486937643764276907692a59674726371632163706361326032ba71a671a27140314321a9402130321074b997b896b890b898b7b0879087a486b186ba76427697648164a183a07380737263716321637063b0629042b13261326032603140314321213074b963a8a687a3877486b28682764276976470839632b4324361 box9447_11_gram13_run0_eq (run_from_eq row9447Orientation.signs 32 39 0x3120329898b793b7b387b896829692a5a29596849864a2739632a940321063a8a486b37692a5a2959074a273a073926372632163706390426032a67140314321a94021303210b3a863a890b7ba87b087a486937643764276907692a59674726371632163706361326032ba71a671a27140314321a9402130321074b997b896b890b898b7b0879087a486b186ba76 box9447_11_gram13_run32_eq (run_from_eq row9447Orientation.signs 32 7 0x3120329898b793b7b387b896829692a5a29596849864a2739632a940321063a8a486b37692a5a2959074a273a073926372632163706390426032a67140314321a94021303210b3a863a890b7ba87 box9447_11_gram13_run64_eq (box9447_11_gram13_run96_eq)))

def box9447_11_gram13 : Tree 12 := .close 103 0x3120329898b793b7b387b896829692a5a29596849864a2739632a940321063a8a486b37692a5a2959074a273a073926372632163706390426032a67140314321a94021303210b3a863a890b7ba87b087a486937643764276907692a59674726371632163706361326032ba71a671a27140314321a9402130321074b997b896b890b898b7b0879087a486b186ba76427697648164a183a07380737263716321637063b0629042b13261326032603140314321213074b963a8a687a3877486b28682764276976470839632b4324361
private theorem box9447_11_gram13_checked : box9447_11_gram13.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box9447_11_gram13_run (by decide +kernel)

private def box9447_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram12_right.bind (run row9447Orientation.signs 32 0x32a7729692a5a295926372639643a9529342963243614321a9402130321063a893b7a486b37692a5a295a673a27392637263426321639643a04390439342a04290426132a671436140314321a94021303210b3a863a893b7a486b376a9b592a5a183a673426371632163a043a04290426132ba71a671436190414031432121303210b5a9a9b8b3a863a8a9b792a5b1648164a183a673a273a07372634263b163716321636132ba71a6714361a94121303210a9b863a891b7ba87a187b1648164a673b463b163716321636132ba712130321063a8b186b37697648164a183a673b163716321639632b432b1326132213063a8a687a3878164))).map Grid.toRows)
private def box9447_11_gram14_run0 : Option (Grid 12) := box9447_11_gram14_run0Rows.map Grid.ofRows
private theorem box9447_11_gram14_run0_eq : (box9447_11_gram12_right.bind (run row9447Orientation.signs 32 0x32a7729692a5a295926372639643a9529342963243614321a9402130321063a893b7a486b37692a5a295a673a27392637263426321639643a04390439342a04290426132a671436140314321a94021303210b3a863a893b7a486b376a9b592a5a183a673426371632163a043a04290426132ba71a671436190414031432121303210b5a9a9b8b3a863a8a9b792a5b1648164a183a673a273a07372634263b163716321636132ba71a6714361a94121303210a9b863a891b7ba87a187b1648164a673b463b163716321636132ba712130321063a8b186b37697648164a183a673b163716321639632b432b1326132213063a8a687a3878164)) = box9447_11_gram14_run0 := by decide +kernel

private def box9447_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram14_run0.bind (run row9447Orientation.signs 32 0x32a7729692a5a295926372639643a9529342963243614321a9402130321063a893b7a486b37692a5a295a673a27392637263426321639643a04390439342a04290426132a671436140314321a94021303210b3a863a893b7a486b376a9b592a5a183a673426371632163a043a04290426132ba71a671436190414031432121303210b5a9a9b8b3a863a8a9b792a5b1648164a183a673a273a07372634263b163716321636132ba71a6714361a94121303210a9b863a891b7))).map Grid.toRows)
private def box9447_11_gram14_run32 : Option (Grid 12) := box9447_11_gram14_run32Rows.map Grid.ofRows
private theorem box9447_11_gram14_run32_eq : (box9447_11_gram14_run0.bind (run row9447Orientation.signs 32 0x32a7729692a5a295926372639643a9529342963243614321a9402130321063a893b7a486b37692a5a295a673a27392637263426321639643a04390439342a04290426132a671436140314321a94021303210b3a863a893b7a486b376a9b592a5a183a673426371632163a043a04290426132ba71a671436190414031432121303210b5a9a9b8b3a863a8a9b792a5b1648164a183a673a273a07372634263b163716321636132ba71a6714361a94121303210a9b863a891b7)) = box9447_11_gram14_run32 := by decide +kernel

private def box9447_11_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram14_run32.bind (run row9447Orientation.signs 32 0x32a7729692a5a295926372639643a9529342963243614321a9402130321063a893b7a486b37692a5a295a673a27392637263426321639643a04390439342a04290426132a671436140314321a94021303210b3a863a893b7a486b376a9b592a5a183a673426371632163a043a04290426132ba71a6714361))).map Grid.toRows)
private def box9447_11_gram14_run64 : Option (Grid 12) := box9447_11_gram14_run64Rows.map Grid.ofRows
private theorem box9447_11_gram14_run64_eq : (box9447_11_gram14_run32.bind (run row9447Orientation.signs 32 0x32a7729692a5a295926372639643a9529342963243614321a9402130321063a893b7a486b37692a5a295a673a27392637263426321639643a04390439342a04290426132a671436140314321a94021303210b3a863a893b7a486b376a9b592a5a183a673426371632163a043a04290426132ba71a6714361)) = box9447_11_gram14_run64 := by decide +kernel

private def box9447_11_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram14_run64.bind (run row9447Orientation.signs 28 0x32a7729692a5a295926372639643a9529342963243614321a9402130321063a893b7a486b37692a5a295a673a27392637263426321639643))).map Grid.toRows)
private def box9447_11_gram14_run96 : Option (Grid 12) := box9447_11_gram14_run96Rows.map Grid.ofRows
private theorem box9447_11_gram14_run96_eq : (box9447_11_gram14_run64.bind (run row9447Orientation.signs 28 0x32a7729692a5a295926372639643a9529342963243614321a9402130321063a893b7a486b37692a5a295a673a27392637263426321639643)) = box9447_11_gram14_run96 := by decide +kernel

private theorem box9447_11_gram14_run : box9447_11_gram12_right.bind (run row9447Orientation.signs 124 0x32a7729692a5a295926372639643a9529342963243614321a9402130321063a893b7a486b37692a5a295a673a27392637263426321639643a04390439342a04290426132a671436140314321a94021303210b3a863a893b7a486b376a9b592a5a183a673426371632163a043a04290426132ba71a671436190414031432121303210b5a9a9b8b3a863a8a9b792a5b1648164a183a673a273a07372634263b163716321636132ba71a6714361a94121303210a9b863a891b7ba87a187b1648164a673b463b163716321636132ba712130321063a8b186b37697648164a183a673b163716321639632b432b1326132213063a8a687a3878164) = box9447_11_gram14_run96 :=
  run_from_eq row9447Orientation.signs 32 92 0x32a7729692a5a295926372639643a9529342963243614321a9402130321063a893b7a486b37692a5a295a673a27392637263426321639643a04390439342a04290426132a671436140314321a94021303210b3a863a893b7a486b376a9b592a5a183a673426371632163a043a04290426132ba71a671436190414031432121303210b5a9a9b8b3a863a8a9b792a5b1648164a183a673a273a07372634263b163716321636132ba71a6714361a94121303210a9b863a891b7ba87a187b1648164a673b463b163716321636132ba712130321063a8b186b37697648164a183a673b163716321639632b432b1326132213063a8a687a3878164 box9447_11_gram14_run0_eq (run_from_eq row9447Orientation.signs 32 60 0x32a7729692a5a295926372639643a9529342963243614321a9402130321063a893b7a486b37692a5a295a673a27392637263426321639643a04390439342a04290426132a671436140314321a94021303210b3a863a893b7a486b376a9b592a5a183a673426371632163a043a04290426132ba71a671436190414031432121303210b5a9a9b8b3a863a8a9b792a5b1648164a183a673a273a07372634263b163716321636132ba71a6714361a94121303210a9b863a891b7 box9447_11_gram14_run32_eq (run_from_eq row9447Orientation.signs 32 28 0x32a7729692a5a295926372639643a9529342963243614321a9402130321063a893b7a486b37692a5a295a673a27392637263426321639643a04390439342a04290426132a671436140314321a94021303210b3a863a893b7a486b376a9b592a5a183a673426371632163a043a04290426132ba71a6714361 box9447_11_gram14_run64_eq (box9447_11_gram14_run96_eq)))

def box9447_11_gram14 : Tree 12 := .close 124 0x32a7729692a5a295926372639643a9529342963243614321a9402130321063a893b7a486b37692a5a295a673a27392637263426321639643a04390439342a04290426132a671436140314321a94021303210b3a863a893b7a486b376a9b592a5a183a673426371632163a043a04290426132ba71a671436190414031432121303210b5a9a9b8b3a863a8a9b792a5b1648164a183a673a273a07372634263b163716321636132ba71a6714361a94121303210a9b863a891b7ba87a187b1648164a673b463b163716321636132ba712130321063a8b186b37697648164a183a673b163716321639632b432b1326132213063a8a687a3878164
private theorem box9447_11_gram14_checked : box9447_11_gram14.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box9447_11_gram14_run (by decide +kernel)

def box9447_11_gram12 : Tree 12 := .split 83 0x9732321093b792637263216397b22130321063a8b286b376b27682769364926372632163a67143212130321063a842769364716321636132a671726143212130321063a842767263716321636132a6712130321063a8716321636132a6712130321063a8716321636132a6712130321071632163613293412130321063a821639142a67121303210a183716321632130321063a8a68774b67486b17681762176a67372637163 7 8 (106841770670551) box9447_11_gram13 box9447_11_gram14
private theorem box9447_11_gram12_checked : box9447_11_gram12.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box9447_11_gram12_run box9447_11_gram12_left_eq box9447_11_gram12_right_eq box9447_11_gram13_checked box9447_11_gram14_checked

private def box9447_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram11_right.bind (run row9447Orientation.signs 32 0x106360323261632121303210217661848174718372638143213043103210437621766384618481747183814340312130431074b64376b43240313240431074b64376b27642767263b4324031321074b6b476b3764376b2764276217672633210638774b67486b47621767263))).map Grid.toRows)
private def box9447_11_gram15_run0 : Option (Grid 12) := box9447_11_gram15_run0Rows.map Grid.ofRows
private theorem box9447_11_gram15_run0_eq : (box9447_11_gram11_right.bind (run row9447Orientation.signs 32 0x106360323261632121303210217661848174718372638143213043103210437621766384618481747183814340312130431074b64376b43240313240431074b64376b27642767263b4324031321074b6b476b3764376b2764276217672633210638774b67486b47621767263)) = box9447_11_gram15_run0 := by decide +kernel

private def box9447_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram15_run0.bind (run row9447Orientation.signs 22 0x1063603232616321213032102176618481747183726381432130431032104376217663846184817471838143))).map Grid.toRows)
private def box9447_11_gram15_run32 : Option (Grid 12) := box9447_11_gram15_run32Rows.map Grid.ofRows
private theorem box9447_11_gram15_run32_eq : (box9447_11_gram15_run0.bind (run row9447Orientation.signs 22 0x1063603232616321213032102176618481747183726381432130431032104376217663846184817471838143)) = box9447_11_gram15_run32 := by decide +kernel

private theorem box9447_11_gram15_run : box9447_11_gram11_right.bind (run row9447Orientation.signs 54 0x106360323261632121303210217661848174718372638143213043103210437621766384618481747183814340312130431074b64376b43240313240431074b64376b27642767263b4324031321074b6b476b3764376b2764276217672633210638774b67486b47621767263) = box9447_11_gram15_run32 :=
  run_from_eq row9447Orientation.signs 32 22 0x106360323261632121303210217661848174718372638143213043103210437621766384618481747183814340312130431074b64376b43240313240431074b64376b27642767263b4324031321074b6b476b3764376b2764276217672633210638774b67486b47621767263 box9447_11_gram15_run0_eq (box9447_11_gram15_run32_eq)

def box9447_11_gram15 : Tree 12 := .close 54 0x106360323261632121303210217661848174718372638143213043103210437621766384618481747183814340312130431074b64376b43240313240431074b64376b27642767263b4324031321074b6b476b3764376b2764276217672633210638774b67486b47621767263
private theorem box9447_11_gram15_checked : box9447_11_gram15.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box9447_11_gram15_run (by decide +kernel)

def box9447_11_gram11 : Tree 12 := .split 1 0xa387 6 7 (49113577779307) box9447_11_gram12 box9447_11_gram15
private theorem box9447_11_gram11_checked : box9447_11_gram11.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box9447_11_gram11_run box9447_11_gram11_left_eq box9447_11_gram11_right_eq box9447_11_gram12_checked box9447_11_gram15_checked

def box9447_11_gram7 : Tree 12 := .split 1 0x7486 7 8 (96400643942885) box9447_11_gram8 box9447_11_gram11
private theorem box9447_11_gram7_checked : box9447_11_gram7.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box9447_11_gram7_run box9447_11_gram7_left_eq box9447_11_gram7_right_eq box9447_11_gram8_checked box9447_11_gram11_checked

private theorem box9447_11_gram16_run : box9447_11_gram6_right.bind (run row9447Orientation.signs 0 0x0) = box9447_11_gram6_right :=
  run_from_zero row9447Orientation.signs 0 box9447_11_gram6_right

private def box9447_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram6_right 0 0 7 8 (96400643942885) false).map Grid.toRows)
private def box9447_11_gram16_left : Option (Grid 12) := box9447_11_gram16_leftRows.map Grid.ofRows
private theorem box9447_11_gram16_left_eq : splitChild? row9447Orientation.signs box9447_11_gram6_right 0 0 7 8 (96400643942885) false = box9447_11_gram16_left := by decide +kernel

private def box9447_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram6_right 0 0 7 8 (96400643942885) true).map Grid.toRows)
private def box9447_11_gram16_right : Option (Grid 12) := box9447_11_gram16_rightRows.map Grid.ofRows
private theorem box9447_11_gram16_right_eq : splitChild? row9447Orientation.signs box9447_11_gram6_right 0 0 7 8 (96400643942885) true = box9447_11_gram16_right := by decide +kernel

private def box9447_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram16_left.bind (run row9447Orientation.signs 1 0xa387))).map Grid.toRows)
private def box9447_11_gram17_run0 : Option (Grid 12) := box9447_11_gram17_run0Rows.map Grid.ofRows
private theorem box9447_11_gram17_run0_eq : (box9447_11_gram16_left.bind (run row9447Orientation.signs 1 0xa387)) = box9447_11_gram17_run0 := by decide +kernel

private theorem box9447_11_gram17_run : box9447_11_gram16_left.bind (run row9447Orientation.signs 1 0xa387) = box9447_11_gram17_run0 :=
  box9447_11_gram17_run0_eq

private def box9447_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram17_run0 0 0 6 7 (87587989430717) false).map Grid.toRows)
private def box9447_11_gram17_left : Option (Grid 12) := box9447_11_gram17_leftRows.map Grid.ofRows
private theorem box9447_11_gram17_left_eq : splitChild? row9447Orientation.signs box9447_11_gram17_run0 0 0 6 7 (87587989430717) false = box9447_11_gram17_left := by decide +kernel

private def box9447_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram17_run0 0 0 6 7 (87587989430717) true).map Grid.toRows)
private def box9447_11_gram17_right : Option (Grid 12) := box9447_11_gram17_rightRows.map Grid.ofRows
private theorem box9447_11_gram17_right_eq : splitChild? row9447Orientation.signs box9447_11_gram17_run0 0 0 6 7 (87587989430717) true = box9447_11_gram17_right := by decide +kernel

private def box9447_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram17_left.bind (run row9447Orientation.signs 5 0x648774b6b4867486b876))).map Grid.toRows)
private def box9447_11_gram18_run0 : Option (Grid 12) := box9447_11_gram18_run0Rows.map Grid.ofRows
private theorem box9447_11_gram18_run0_eq : (box9447_11_gram17_left.bind (run row9447Orientation.signs 5 0x648774b6b4867486b876)) = box9447_11_gram18_run0 := by decide +kernel

private theorem box9447_11_gram18_run : box9447_11_gram17_left.bind (run row9447Orientation.signs 5 0x648774b6b4867486b876) = box9447_11_gram18_run0 :=
  box9447_11_gram18_run0_eq

def box9447_11_gram18 : Tree 12 := .close 5 0x648774b6b4867486b876
private theorem box9447_11_gram18_checked : box9447_11_gram18.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box9447_11_gram18_run (by decide +kernel)

private def box9447_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram17_right.bind (run row9447Orientation.signs 10 0x30414387748343a774b6b432b387b376b2767263))).map Grid.toRows)
private def box9447_11_gram19_run0 : Option (Grid 12) := box9447_11_gram19_run0Rows.map Grid.ofRows
private theorem box9447_11_gram19_run0_eq : (box9447_11_gram17_right.bind (run row9447Orientation.signs 10 0x30414387748343a774b6b432b387b376b2767263)) = box9447_11_gram19_run0 := by decide +kernel

private theorem box9447_11_gram19_run : box9447_11_gram17_right.bind (run row9447Orientation.signs 10 0x30414387748343a774b6b432b387b376b2767263) = box9447_11_gram19_run0 :=
  box9447_11_gram19_run0_eq

def box9447_11_gram19 : Tree 12 := .close 10 0x30414387748343a774b6b432b387b376b2767263
private theorem box9447_11_gram19_checked : box9447_11_gram19.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box9447_11_gram19_run (by decide +kernel)

def box9447_11_gram17 : Tree 12 := .split 1 0xa387 6 7 (87587989430717) box9447_11_gram18 box9447_11_gram19
private theorem box9447_11_gram17_checked : box9447_11_gram17.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box9447_11_gram17_run box9447_11_gram17_left_eq box9447_11_gram17_right_eq box9447_11_gram18_checked box9447_11_gram19_checked

private def box9447_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram16_right.bind (run row9447Orientation.signs 1 0xa387))).map Grid.toRows)
private def box9447_11_gram20_run0 : Option (Grid 12) := box9447_11_gram20_run0Rows.map Grid.ofRows
private theorem box9447_11_gram20_run0_eq : (box9447_11_gram16_right.bind (run row9447Orientation.signs 1 0xa387)) = box9447_11_gram20_run0 := by decide +kernel

private theorem box9447_11_gram20_run : box9447_11_gram16_right.bind (run row9447Orientation.signs 1 0xa387) = box9447_11_gram20_run0 :=
  box9447_11_gram20_run0_eq

private def box9447_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram20_run0 0 0 6 7 (87587989430717) false).map Grid.toRows)
private def box9447_11_gram20_left : Option (Grid 12) := box9447_11_gram20_leftRows.map Grid.ofRows
private theorem box9447_11_gram20_left_eq : splitChild? row9447Orientation.signs box9447_11_gram20_run0 0 0 6 7 (87587989430717) false = box9447_11_gram20_left := by decide +kernel

private def box9447_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram20_run0 0 0 6 7 (87587989430717) true).map Grid.toRows)
private def box9447_11_gram20_right : Option (Grid 12) := box9447_11_gram20_rightRows.map Grid.ofRows
private theorem box9447_11_gram20_right_eq : splitChild? row9447Orientation.signs box9447_11_gram20_run0 0 0 6 7 (87587989430717) true = box9447_11_gram20_right := by decide +kernel

private def box9447_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram20_left.bind (run row9447Orientation.signs 21 0x3041438774b6437663847483b432324043104376b276748372634031324043a774b6b432b376b2767263))).map Grid.toRows)
private def box9447_11_gram21_run0 : Option (Grid 12) := box9447_11_gram21_run0Rows.map Grid.ofRows
private theorem box9447_11_gram21_run0_eq : (box9447_11_gram20_left.bind (run row9447Orientation.signs 21 0x3041438774b6437663847483b432324043104376b276748372634031324043a774b6b432b376b2767263)) = box9447_11_gram21_run0 := by decide +kernel

private theorem box9447_11_gram21_run : box9447_11_gram20_left.bind (run row9447Orientation.signs 21 0x3041438774b6437663847483b432324043104376b276748372634031324043a774b6b432b376b2767263) = box9447_11_gram21_run0 :=
  box9447_11_gram21_run0_eq

def box9447_11_gram21 : Tree 12 := .close 21 0x3041438774b6437663847483b432324043104376b276748372634031324043a774b6b432b376b2767263
private theorem box9447_11_gram21_checked : box9447_11_gram21.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box9447_11_gram21_run (by decide +kernel)

private def box9447_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram20_right.bind (run row9447Orientation.signs 20 0x3041438774b6b4767483b4323240431043a774b6b4324031324043a6b27672a4a68774b6b3767263))).map Grid.toRows)
private def box9447_11_gram22_run0 : Option (Grid 12) := box9447_11_gram22_run0Rows.map Grid.ofRows
private theorem box9447_11_gram22_run0_eq : (box9447_11_gram20_right.bind (run row9447Orientation.signs 20 0x3041438774b6b4767483b4323240431043a774b6b4324031324043a6b27672a4a68774b6b3767263)) = box9447_11_gram22_run0 := by decide +kernel

private theorem box9447_11_gram22_run : box9447_11_gram20_right.bind (run row9447Orientation.signs 20 0x3041438774b6b4767483b4323240431043a774b6b4324031324043a6b27672a4a68774b6b3767263) = box9447_11_gram22_run0 :=
  box9447_11_gram22_run0_eq

def box9447_11_gram22 : Tree 12 := .close 20 0x3041438774b6b4767483b4323240431043a774b6b4324031324043a6b27672a4a68774b6b3767263
private theorem box9447_11_gram22_checked : box9447_11_gram22.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box9447_11_gram22_run (by decide +kernel)

def box9447_11_gram20 : Tree 12 := .split 1 0xa387 6 7 (87587989430717) box9447_11_gram21 box9447_11_gram22
private theorem box9447_11_gram20_checked : box9447_11_gram20.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box9447_11_gram20_run box9447_11_gram20_left_eq box9447_11_gram20_right_eq box9447_11_gram21_checked box9447_11_gram22_checked

def box9447_11_gram16 : Tree 12 := .split 0 0x0 7 8 (96400643942885) box9447_11_gram17 box9447_11_gram20
private theorem box9447_11_gram16_checked : box9447_11_gram16.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box9447_11_gram16_run box9447_11_gram16_left_eq box9447_11_gram16_right_eq box9447_11_gram17_checked box9447_11_gram20_checked

def box9447_11_gram6 : Tree 12 := .split 1 0x7483 6 7 (68350783605012) box9447_11_gram7 box9447_11_gram16
private theorem box9447_11_gram6_checked : box9447_11_gram6.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box9447_11_gram6_run box9447_11_gram6_left_eq box9447_11_gram6_right_eq box9447_11_gram7_checked box9447_11_gram16_checked

def box9447_11_gram2 : Tree 12 := .split 0 0x0 7 8 (75518390487554) box9447_11_gram3 box9447_11_gram6
private theorem box9447_11_gram2_checked : box9447_11_gram2.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box9447_11_gram2_run box9447_11_gram2_left_eq box9447_11_gram2_right_eq box9447_11_gram3_checked box9447_11_gram6_checked

private def box9447_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram1_right.bind (run row9447Orientation.signs 32 0x63b7b364b432432121303210b376b27676a172314263a1632163a643613243212130321043a6a376a164a18342632163a6436132213043103210a364816421636132403121304310321043a62163a643814340312130431032102163403121303210a38743a6a673216363b77263))).map Grid.toRows)
private def box9447_11_gram23_run0 : Option (Grid 12) := box9447_11_gram23_run0Rows.map Grid.ofRows
private theorem box9447_11_gram23_run0_eq : (box9447_11_gram1_right.bind (run row9447Orientation.signs 32 0x63b7b364b432432121303210b376b27676a172314263a1632163a643613243212130321043a6a376a164a18342632163a6436132213043103210a364816421636132403121304310321043a62163a643814340312130431032102163403121303210a38743a6a673216363b77263)) = box9447_11_gram23_run0 := by decide +kernel

private def box9447_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_gram23_run0.bind (run row9447Orientation.signs 23 0x63b7b364b432432121303210b376b27676a172314263a1632163a643613243212130321043a6a376a164a1834263))).map Grid.toRows)
private def box9447_11_gram23_run32 : Option (Grid 12) := box9447_11_gram23_run32Rows.map Grid.ofRows
private theorem box9447_11_gram23_run32_eq : (box9447_11_gram23_run0.bind (run row9447Orientation.signs 23 0x63b7b364b432432121303210b376b27676a172314263a1632163a643613243212130321043a6a376a164a1834263)) = box9447_11_gram23_run32 := by decide +kernel

private theorem box9447_11_gram23_run : box9447_11_gram1_right.bind (run row9447Orientation.signs 55 0x63b7b364b432432121303210b376b27676a172314263a1632163a643613243212130321043a6a376a164a18342632163a6436132213043103210a364816421636132403121304310321043a62163a643814340312130431032102163403121303210a38743a6a673216363b77263) = box9447_11_gram23_run32 :=
  run_from_eq row9447Orientation.signs 32 23 0x63b7b364b432432121303210b376b27676a172314263a1632163a643613243212130321043a6a376a164a18342632163a6436132213043103210a364816421636132403121304310321043a62163a643814340312130431032102163403121303210a38743a6a673216363b77263 box9447_11_gram23_run0_eq (box9447_11_gram23_run32_eq)

def box9447_11_gram23 : Tree 12 := .close 55 0x63b7b364b432432121303210b376b27676a172314263a1632163a643613243212130321043a6a376a164a18342632163a6436132213043103210a364816421636132403121304310321043a62163a643814340312130431032102163403121303210a38743a6a673216363b77263
private theorem box9447_11_gram23_checked : box9447_11_gram23.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box9447_11_gram23_run (by decide +kernel)

def box9447_11_gram1 : Tree 12 := .split 11 0x32402140431040314310403143104031431040314310 6 7 (106825195256423) box9447_11_gram2 box9447_11_gram23
theorem box9447_11_gram1_checked : box9447_11_gram1.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box9447_11_gram1_run box9447_11_gram1_left_eq box9447_11_gram1_right_eq box9447_11_gram2_checked box9447_11_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
