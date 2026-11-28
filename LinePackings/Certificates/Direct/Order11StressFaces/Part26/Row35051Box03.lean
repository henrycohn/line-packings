module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35051 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35051_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35051Pattern row35051Cuts (195507329128337, 195937194194333)))).map Grid.toRows)
private def box35051_3_start : Option (Grid 11) := box35051_3_startRows.map Grid.ofRows
private theorem box35051_3_start_eq : (some (angleStart row35051Pattern row35051Cuts (195507329128337, 195937194194333))) = box35051_3_start := by decide +kernel

private def box35051_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_start.bind (run row35051Orientation.signs 8 0x5263321021303210213032109184956321303210))).map Grid.toRows)
private def box35051_3_gram0_run0 : Option (Grid 11) := box35051_3_gram0_run0Rows.map Grid.ofRows
private theorem box35051_3_gram0_run0_eq : (box35051_3_start.bind (run row35051Orientation.signs 8 0x5263321021303210213032109184956321303210)) = box35051_3_gram0_run0 := by decide +kernel

private def box35051_3_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram0_run0.bind (run row35051Orientation.signs 2 0x52633210))).map Grid.toRows)
private def box35051_3_gram0_run8 : Option (Grid 11) := box35051_3_gram0_run8Rows.map Grid.ofRows
private theorem box35051_3_gram0_run8_eq : (box35051_3_gram0_run0.bind (run row35051Orientation.signs 2 0x52633210)) = box35051_3_gram0_run8 := by decide +kernel

private theorem box35051_3_gram0_run : box35051_3_start.bind (run row35051Orientation.signs 10 0x5263321021303210213032109184956321303210) = box35051_3_gram0_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x5263321021303210213032109184956321303210 box35051_3_gram0_run0_eq (box35051_3_gram0_run8_eq)

private def box35051_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram0_run8 0 0 5 9 (-100828925908279) false).map Grid.toRows)
private def box35051_3_gram0_left : Option (Grid 11) := box35051_3_gram0_leftRows.map Grid.ofRows
private theorem box35051_3_gram0_left_eq : splitChild? row35051Orientation.signs box35051_3_gram0_run8 0 0 5 9 (-100828925908279) false = box35051_3_gram0_left := by decide +kernel

private def box35051_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram0_run8 0 0 5 9 (-100828925908279) true).map Grid.toRows)
private def box35051_3_gram0_right : Option (Grid 11) := box35051_3_gram0_rightRows.map Grid.ofRows
private theorem box35051_3_gram0_right_eq : splitChild? row35051Orientation.signs box35051_3_gram0_run8 0 0 5 9 (-100828925908279) true = box35051_3_gram0_right := by decide +kernel

private theorem box35051_3_gram1_run : box35051_3_gram0_left.bind (run row35051Orientation.signs 0 0x0) = box35051_3_gram0_left :=
  run_from_zero row35051Orientation.signs 0 box35051_3_gram0_left

private def box35051_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram0_left 0 0 1 9 (88863510194348) false).map Grid.toRows)
private def box35051_3_gram1_left : Option (Grid 11) := box35051_3_gram1_leftRows.map Grid.ofRows
private theorem box35051_3_gram1_left_eq : splitChild? row35051Orientation.signs box35051_3_gram0_left 0 0 1 9 (88863510194348) false = box35051_3_gram1_left := by decide +kernel

private def box35051_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram0_left 0 0 1 9 (88863510194348) true).map Grid.toRows)
private def box35051_3_gram1_right : Option (Grid 11) := box35051_3_gram1_rightRows.map Grid.ofRows
private theorem box35051_3_gram1_right_eq : splitChild? row35051Orientation.signs box35051_3_gram0_left 0 0 1 9 (88863510194348) true = box35051_3_gram1_right := by decide +kernel

private def box35051_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram1_left.bind (run row35051Orientation.signs 4 0x8531403181934391))).map Grid.toRows)
private def box35051_3_gram2_run0 : Option (Grid 11) := box35051_3_gram2_run0Rows.map Grid.ofRows
private theorem box35051_3_gram2_run0_eq : (box35051_3_gram1_left.bind (run row35051Orientation.signs 4 0x8531403181934391)) = box35051_3_gram2_run0 := by decide +kernel

private theorem box35051_3_gram2_run : box35051_3_gram1_left.bind (run row35051Orientation.signs 4 0x8531403181934391) = box35051_3_gram2_run0 :=
  box35051_3_gram2_run0_eq

private def box35051_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram2_run0 0 0 5 9 (-148383060051306) false).map Grid.toRows)
private def box35051_3_gram2_left : Option (Grid 11) := box35051_3_gram2_leftRows.map Grid.ofRows
private theorem box35051_3_gram2_left_eq : splitChild? row35051Orientation.signs box35051_3_gram2_run0 0 0 5 9 (-148383060051306) false = box35051_3_gram2_left := by decide +kernel

private def box35051_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram2_run0 0 0 5 9 (-148383060051306) true).map Grid.toRows)
private def box35051_3_gram2_right : Option (Grid 11) := box35051_3_gram2_rightRows.map Grid.ofRows
private theorem box35051_3_gram2_right_eq : splitChild? row35051Orientation.signs box35051_3_gram2_run0 0 0 5 9 (-148383060051306) true = box35051_3_gram2_right := by decide +kernel

private def box35051_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram2_left.bind (run row35051Orientation.signs 8 0x928192418241423192402130321042a721843254a263a653a45342535490a39882a742a7a983a263a653a45350425490a39842a7a983a263a653a453425350415490a398a983a398a96550415490))).map Grid.toRows)
private def box35051_3_gram3_run0 : Option (Grid 11) := box35051_3_gram3_run0Rows.map Grid.ofRows
private theorem box35051_3_gram3_run0_eq : (box35051_3_gram2_left.bind (run row35051Orientation.signs 8 0x928192418241423192402130321042a721843254a263a653a45342535490a39882a742a7a983a263a653a45350425490a39842a7a983a263a653a453425350415490a398a983a398a96550415490)) = box35051_3_gram3_run0 := by decide +kernel

private def box35051_3_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram3_run0.bind (run row35051Orientation.signs 8 0x928192418241423192402130321042a721843254a263a653a45342535490a39882a742a7a983a263a653a45350425490a39842a7a983a263a653a4534253))).map Grid.toRows)
private def box35051_3_gram3_run8 : Option (Grid 11) := box35051_3_gram3_run8Rows.map Grid.ofRows
private theorem box35051_3_gram3_run8_eq : (box35051_3_gram3_run0.bind (run row35051Orientation.signs 8 0x928192418241423192402130321042a721843254a263a653a45342535490a39882a742a7a983a263a653a45350425490a39842a7a983a263a653a4534253)) = box35051_3_gram3_run8 := by decide +kernel

private def box35051_3_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram3_run8.bind (run row35051Orientation.signs 8 0x928192418241423192402130321042a721843254a263a653a45342535490a39882a742a7a983a263a653a4535042))).map Grid.toRows)
private def box35051_3_gram3_run16 : Option (Grid 11) := box35051_3_gram3_run16Rows.map Grid.ofRows
private theorem box35051_3_gram3_run16_eq : (box35051_3_gram3_run8.bind (run row35051Orientation.signs 8 0x928192418241423192402130321042a721843254a263a653a45342535490a39882a742a7a983a263a653a4535042)) = box35051_3_gram3_run16 := by decide +kernel

private def box35051_3_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram3_run16.bind (run row35051Orientation.signs 8 0x928192418241423192402130321042a721843254a263a653a45342535490))).map Grid.toRows)
private def box35051_3_gram3_run24 : Option (Grid 11) := box35051_3_gram3_run24Rows.map Grid.ofRows
private theorem box35051_3_gram3_run24_eq : (box35051_3_gram3_run16.bind (run row35051Orientation.signs 8 0x928192418241423192402130321042a721843254a263a653a45342535490)) = box35051_3_gram3_run24 := by decide +kernel

private def box35051_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram3_run24.bind (run row35051Orientation.signs 7 0x9281924182414231924021303210))).map Grid.toRows)
private def box35051_3_gram3_run32 : Option (Grid 11) := box35051_3_gram3_run32Rows.map Grid.ofRows
private theorem box35051_3_gram3_run32_eq : (box35051_3_gram3_run24.bind (run row35051Orientation.signs 7 0x9281924182414231924021303210)) = box35051_3_gram3_run32 := by decide +kernel

private theorem box35051_3_gram3_run : box35051_3_gram2_left.bind (run row35051Orientation.signs 39 0x928192418241423192402130321042a721843254a263a653a45342535490a39882a742a7a983a263a653a45350425490a39842a7a983a263a653a453425350415490a398a983a398a96550415490) = box35051_3_gram3_run32 :=
  run_from_eq row35051Orientation.signs 8 31 0x928192418241423192402130321042a721843254a263a653a45342535490a39882a742a7a983a263a653a45350425490a39842a7a983a263a653a453425350415490a398a983a398a96550415490 box35051_3_gram3_run0_eq (run_from_eq row35051Orientation.signs 8 23 0x928192418241423192402130321042a721843254a263a653a45342535490a39882a742a7a983a263a653a45350425490a39842a7a983a263a653a4534253 box35051_3_gram3_run8_eq (run_from_eq row35051Orientation.signs 8 15 0x928192418241423192402130321042a721843254a263a653a45342535490a39882a742a7a983a263a653a4535042 box35051_3_gram3_run16_eq (run_from_eq row35051Orientation.signs 8 7 0x928192418241423192402130321042a721843254a263a653a45342535490 box35051_3_gram3_run24_eq (box35051_3_gram3_run32_eq))))

def box35051_3_gram3 : Tree 11 := .close 39 0x928192418241423192402130321042a721843254a263a653a45342535490a39882a742a7a983a263a653a45350425490a39842a7a983a263a653a453425350415490a398a983a398a96550415490
private theorem box35051_3_gram3_checked : box35051_3_gram3.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box35051_3_gram3_run (by decide +kernel)

private def box35051_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram2_right.bind (run row35051Orientation.signs 2 0xa3988593))).map Grid.toRows)
private def box35051_3_gram4_run0 : Option (Grid 11) := box35051_3_gram4_run0Rows.map Grid.ofRows
private theorem box35051_3_gram4_run0_eq : (box35051_3_gram2_right.bind (run row35051Orientation.signs 2 0xa3988593)) = box35051_3_gram4_run0 := by decide +kernel

private theorem box35051_3_gram4_run : box35051_3_gram2_right.bind (run row35051Orientation.signs 2 0xa3988593) = box35051_3_gram4_run0 :=
  box35051_3_gram4_run0_eq

private def box35051_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram4_run0 0 0 1 9 (56640227083507) false).map Grid.toRows)
private def box35051_3_gram4_left : Option (Grid 11) := box35051_3_gram4_leftRows.map Grid.ofRows
private theorem box35051_3_gram4_left_eq : splitChild? row35051Orientation.signs box35051_3_gram4_run0 0 0 1 9 (56640227083507) false = box35051_3_gram4_left := by decide +kernel

private def box35051_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram4_run0 0 0 1 9 (56640227083507) true).map Grid.toRows)
private def box35051_3_gram4_right : Option (Grid 11) := box35051_3_gram4_rightRows.map Grid.ofRows
private theorem box35051_3_gram4_right_eq : splitChild? row35051Orientation.signs box35051_3_gram4_run0 0 0 1 9 (56640227083507) true = box35051_3_gram4_right := by decide +kernel

private def box35051_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram4_left.bind (run row35051Orientation.signs 8 0x40318230918481939083849143918091))).map Grid.toRows)
private def box35051_3_gram5_run0 : Option (Grid 11) := box35051_3_gram5_run0Rows.map Grid.ofRows
private theorem box35051_3_gram5_run0_eq : (box35051_3_gram4_left.bind (run row35051Orientation.signs 8 0x40318230918481939083849143918091)) = box35051_3_gram5_run0 := by decide +kernel

private theorem box35051_3_gram5_run : box35051_3_gram4_left.bind (run row35051Orientation.signs 8 0x40318230918481939083849143918091) = box35051_3_gram5_run0 :=
  box35051_3_gram5_run0_eq

private def box35051_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram5_run0 0 0 5 9 (-124605992979793) false).map Grid.toRows)
private def box35051_3_gram5_left : Option (Grid 11) := box35051_3_gram5_leftRows.map Grid.ofRows
private theorem box35051_3_gram5_left_eq : splitChild? row35051Orientation.signs box35051_3_gram5_run0 0 0 5 9 (-124605992979793) false = box35051_3_gram5_left := by decide +kernel

private def box35051_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram5_run0 0 0 5 9 (-124605992979793) true).map Grid.toRows)
private def box35051_3_gram5_right : Option (Grid 11) := box35051_3_gram5_rightRows.map Grid.ofRows
private theorem box35051_3_gram5_right_eq : splitChild? row35051Orientation.signs box35051_3_gram5_run0 0 0 5 9 (-124605992979793) true = box35051_3_gram5_right := by decide +kernel

private def box35051_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram5_left.bind (run row35051Orientation.signs 8 0x42a7a486a263a653a3868695a6538591a386a6958695a9858593))).map Grid.toRows)
private def box35051_3_gram6_run0 : Option (Grid 11) := box35051_3_gram6_run0Rows.map Grid.ofRows
private theorem box35051_3_gram6_run0_eq : (box35051_3_gram5_left.bind (run row35051Orientation.signs 8 0x42a7a486a263a653a3868695a6538591a386a6958695a9858593)) = box35051_3_gram6_run0 := by decide +kernel

private def box35051_3_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram6_run0.bind (run row35051Orientation.signs 5 0x42a7a486a263a653a386))).map Grid.toRows)
private def box35051_3_gram6_run8 : Option (Grid 11) := box35051_3_gram6_run8Rows.map Grid.ofRows
private theorem box35051_3_gram6_run8_eq : (box35051_3_gram6_run0.bind (run row35051Orientation.signs 5 0x42a7a486a263a653a386)) = box35051_3_gram6_run8 := by decide +kernel

private theorem box35051_3_gram6_run : box35051_3_gram5_left.bind (run row35051Orientation.signs 13 0x42a7a486a263a653a3868695a6538591a386a6958695a9858593) = box35051_3_gram6_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x42a7a486a263a653a3868695a6538591a386a6958695a9858593 box35051_3_gram6_run0_eq (box35051_3_gram6_run8_eq)

private def box35051_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram6_run8 0 0 1 9 (41463859707725) false).map Grid.toRows)
private def box35051_3_gram6_left : Option (Grid 11) := box35051_3_gram6_leftRows.map Grid.ofRows
private theorem box35051_3_gram6_left_eq : splitChild? row35051Orientation.signs box35051_3_gram6_run8 0 0 1 9 (41463859707725) false = box35051_3_gram6_left := by decide +kernel

private def box35051_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram6_run8 0 0 1 9 (41463859707725) true).map Grid.toRows)
private def box35051_3_gram6_right : Option (Grid 11) := box35051_3_gram6_rightRows.map Grid.ofRows
private theorem box35051_3_gram6_right_eq : splitChild? row35051Orientation.signs box35051_3_gram6_run8 0 0 1 9 (41463859707725) true = box35051_3_gram6_right := by decide +kernel

private def box35051_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram6_left.bind (run row35051Orientation.signs 8 0x542042a7a485549385915491539150919041))).map Grid.toRows)
private def box35051_3_gram7_run0 : Option (Grid 11) := box35051_3_gram7_run0Rows.map Grid.ofRows
private theorem box35051_3_gram7_run0_eq : (box35051_3_gram6_left.bind (run row35051Orientation.signs 8 0x542042a7a485549385915491539150919041)) = box35051_3_gram7_run0 := by decide +kernel

private def box35051_3_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram7_run0.bind (run row35051Orientation.signs 1 0x5420))).map Grid.toRows)
private def box35051_3_gram7_run8 : Option (Grid 11) := box35051_3_gram7_run8Rows.map Grid.ofRows
private theorem box35051_3_gram7_run8_eq : (box35051_3_gram7_run0.bind (run row35051Orientation.signs 1 0x5420)) = box35051_3_gram7_run8 := by decide +kernel

private theorem box35051_3_gram7_run : box35051_3_gram6_left.bind (run row35051Orientation.signs 9 0x542042a7a485549385915491539150919041) = box35051_3_gram7_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0x542042a7a485549385915491539150919041 box35051_3_gram7_run0_eq (box35051_3_gram7_run8_eq)

def box35051_3_gram7 : Tree 11 := .close 9 0x542042a7a485549385915491539150919041
private theorem box35051_3_gram7_checked : box35051_3_gram7.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box35051_3_gram7_run (by decide +kernel)

private def box35051_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram6_right.bind (run row35051Orientation.signs 8 0x928092408240842042a7a48686958254a2635263a6536453859184915491539180919031))).map Grid.toRows)
private def box35051_3_gram8_run0 : Option (Grid 11) := box35051_3_gram8_run0Rows.map Grid.ofRows
private theorem box35051_3_gram8_run0_eq : (box35051_3_gram6_right.bind (run row35051Orientation.signs 8 0x928092408240842042a7a48686958254a2635263a6536453859184915491539180919031)) = box35051_3_gram8_run0 := by decide +kernel

private def box35051_3_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram8_run0.bind (run row35051Orientation.signs 8 0x928092408240842042a7a48686958254a2635263))).map Grid.toRows)
private def box35051_3_gram8_run8 : Option (Grid 11) := box35051_3_gram8_run8Rows.map Grid.ofRows
private theorem box35051_3_gram8_run8_eq : (box35051_3_gram8_run0.bind (run row35051Orientation.signs 8 0x928092408240842042a7a48686958254a2635263)) = box35051_3_gram8_run8 := by decide +kernel

private def box35051_3_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram8_run8.bind (run row35051Orientation.signs 2 0x92809240))).map Grid.toRows)
private def box35051_3_gram8_run16 : Option (Grid 11) := box35051_3_gram8_run16Rows.map Grid.ofRows
private theorem box35051_3_gram8_run16_eq : (box35051_3_gram8_run8.bind (run row35051Orientation.signs 2 0x92809240)) = box35051_3_gram8_run16 := by decide +kernel

private theorem box35051_3_gram8_run : box35051_3_gram6_right.bind (run row35051Orientation.signs 18 0x928092408240842042a7a48686958254a2635263a6536453859184915491539180919031) = box35051_3_gram8_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x928092408240842042a7a48686958254a2635263a6536453859184915491539180919031 box35051_3_gram8_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x928092408240842042a7a48686958254a2635263 box35051_3_gram8_run8_eq (box35051_3_gram8_run16_eq))

def box35051_3_gram8 : Tree 11 := .close 18 0x928092408240842042a7a48686958254a2635263a6536453859184915491539180919031
private theorem box35051_3_gram8_checked : box35051_3_gram8.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box35051_3_gram8_run (by decide +kernel)

def box35051_3_gram6 : Tree 11 := .split 13 0x42a7a486a263a653a3868695a6538591a386a6958695a9858593 1 9 (41463859707725) box35051_3_gram7 box35051_3_gram8
private theorem box35051_3_gram6_checked : box35051_3_gram6.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box35051_3_gram6_run box35051_3_gram6_left_eq box35051_3_gram6_right_eq box35051_3_gram7_checked box35051_3_gram8_checked

private def box35051_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram5_right.bind (run row35051Orientation.signs 8 0x42a7a296a48192504250a695a195a9859083526385915391809150915490))).map Grid.toRows)
private def box35051_3_gram9_run0 : Option (Grid 11) := box35051_3_gram9_run0Rows.map Grid.ofRows
private theorem box35051_3_gram9_run0_eq : (box35051_3_gram5_right.bind (run row35051Orientation.signs 8 0x42a7a296a48192504250a695a195a9859083526385915391809150915490)) = box35051_3_gram9_run0 := by decide +kernel

private def box35051_3_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram9_run0.bind (run row35051Orientation.signs 7 0x42a7a296a48192504250a695a195))).map Grid.toRows)
private def box35051_3_gram9_run8 : Option (Grid 11) := box35051_3_gram9_run8Rows.map Grid.ofRows
private theorem box35051_3_gram9_run8_eq : (box35051_3_gram9_run0.bind (run row35051Orientation.signs 7 0x42a7a296a48192504250a695a195)) = box35051_3_gram9_run8 := by decide +kernel

private theorem box35051_3_gram9_run : box35051_3_gram5_right.bind (run row35051Orientation.signs 15 0x42a7a296a48192504250a695a195a9859083526385915391809150915490) = box35051_3_gram9_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x42a7a296a48192504250a695a195a9859083526385915391809150915490 box35051_3_gram9_run0_eq (box35051_3_gram9_run8_eq)

def box35051_3_gram9 : Tree 11 := .close 15 0x42a7a296a48192504250a695a195a9859083526385915391809150915490
private theorem box35051_3_gram9_checked : box35051_3_gram9.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box35051_3_gram9_run (by decide +kernel)

def box35051_3_gram5 : Tree 11 := .split 8 0x40318230918481939083849143918091 5 9 (-124605992979793) box35051_3_gram6 box35051_3_gram9
private theorem box35051_3_gram5_checked : box35051_3_gram5.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box35051_3_gram5_run box35051_3_gram5_left_eq box35051_3_gram5_right_eq box35051_3_gram6_checked box35051_3_gram9_checked

private def box35051_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram4_right.bind (run row35051Orientation.signs 6 0x40318193a083439180919031))).map Grid.toRows)
private def box35051_3_gram10_run0 : Option (Grid 11) := box35051_3_gram10_run0Rows.map Grid.ofRows
private theorem box35051_3_gram10_run0_eq : (box35051_3_gram4_right.bind (run row35051Orientation.signs 6 0x40318193a083439180919031)) = box35051_3_gram10_run0 := by decide +kernel

private theorem box35051_3_gram10_run : box35051_3_gram4_right.bind (run row35051Orientation.signs 6 0x40318193a083439180919031) = box35051_3_gram10_run0 :=
  box35051_3_gram10_run0_eq

private def box35051_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram10_run0 0 0 5 9 (-124605992979793) false).map Grid.toRows)
private def box35051_3_gram10_left : Option (Grid 11) := box35051_3_gram10_leftRows.map Grid.ofRows
private theorem box35051_3_gram10_left_eq : splitChild? row35051Orientation.signs box35051_3_gram10_run0 0 0 5 9 (-124605992979793) false = box35051_3_gram10_left := by decide +kernel

private def box35051_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram10_run0 0 0 5 9 (-124605992979793) true).map Grid.toRows)
private def box35051_3_gram10_right : Option (Grid 11) := box35051_3_gram10_rightRows.map Grid.ofRows
private theorem box35051_3_gram10_right_eq : splitChild? row35051Orientation.signs box35051_3_gram10_run0 0 0 5 9 (-124605992979793) true = box35051_3_gram10_right := by decide +kernel

private def box35051_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram10_left.bind (run row35051Orientation.signs 8 0xa386a263a653a386a653a386a6958695a9858593))).map Grid.toRows)
private def box35051_3_gram11_run0 : Option (Grid 11) := box35051_3_gram11_run0Rows.map Grid.ofRows
private theorem box35051_3_gram11_run0_eq : (box35051_3_gram10_left.bind (run row35051Orientation.signs 8 0xa386a263a653a386a653a386a6958695a9858593)) = box35051_3_gram11_run0 := by decide +kernel

private def box35051_3_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram11_run0.bind (run row35051Orientation.signs 2 0xa386a263))).map Grid.toRows)
private def box35051_3_gram11_run8 : Option (Grid 11) := box35051_3_gram11_run8Rows.map Grid.ofRows
private theorem box35051_3_gram11_run8_eq : (box35051_3_gram11_run0.bind (run row35051Orientation.signs 2 0xa386a263)) = box35051_3_gram11_run8 := by decide +kernel

private theorem box35051_3_gram11_run : box35051_3_gram10_left.bind (run row35051Orientation.signs 10 0xa386a263a653a386a653a386a6958695a9858593) = box35051_3_gram11_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0xa386a263a653a386a653a386a6958695a9858593 box35051_3_gram11_run0_eq (box35051_3_gram11_run8_eq)

private def box35051_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram11_run8 0 0 1 9 (72751868638927) false).map Grid.toRows)
private def box35051_3_gram11_left : Option (Grid 11) := box35051_3_gram11_leftRows.map Grid.ofRows
private theorem box35051_3_gram11_left_eq : splitChild? row35051Orientation.signs box35051_3_gram11_run8 0 0 1 9 (72751868638927) false = box35051_3_gram11_left := by decide +kernel

private def box35051_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram11_run8 0 0 1 9 (72751868638927) true).map Grid.toRows)
private def box35051_3_gram11_right : Option (Grid 11) := box35051_3_gram11_rightRows.map Grid.ofRows
private theorem box35051_3_gram11_right_eq : splitChild? row35051Orientation.signs box35051_3_gram11_run8 0 0 1 9 (72751868638927) true = box35051_3_gram11_right := by decide +kernel

private def box35051_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram11_left.bind (run row35051Orientation.signs 8 0x705475a37392709273827341924132415421719021909280974087408240823032547062764280914031642042a760948193a453645342535491439140919031))).map Grid.toRows)
private def box35051_3_gram12_run0 : Option (Grid 11) := box35051_3_gram12_run0Rows.map Grid.ofRows
private theorem box35051_3_gram12_run0_eq : (box35051_3_gram11_left.bind (run row35051Orientation.signs 8 0x705475a37392709273827341924132415421719021909280974087408240823032547062764280914031642042a760948193a453645342535491439140919031)) = box35051_3_gram12_run0 := by decide +kernel

private def box35051_3_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram12_run0.bind (run row35051Orientation.signs 8 0x705475a37392709273827341924132415421719021909280974087408240823032547062764280914031642042a76094))).map Grid.toRows)
private def box35051_3_gram12_run8 : Option (Grid 11) := box35051_3_gram12_run8Rows.map Grid.ofRows
private theorem box35051_3_gram12_run8_eq : (box35051_3_gram12_run0.bind (run row35051Orientation.signs 8 0x705475a37392709273827341924132415421719021909280974087408240823032547062764280914031642042a76094)) = box35051_3_gram12_run8 := by decide +kernel

private def box35051_3_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram12_run8.bind (run row35051Orientation.signs 8 0x705475a373927092738273419241324154217190219092809740874082408230))).map Grid.toRows)
private def box35051_3_gram12_run16 : Option (Grid 11) := box35051_3_gram12_run16Rows.map Grid.ofRows
private theorem box35051_3_gram12_run16_eq : (box35051_3_gram12_run8.bind (run row35051Orientation.signs 8 0x705475a373927092738273419241324154217190219092809740874082408230)) = box35051_3_gram12_run16 := by decide +kernel

private def box35051_3_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram12_run16.bind (run row35051Orientation.signs 8 0x705475a3739270927382734192413241))).map Grid.toRows)
private def box35051_3_gram12_run24 : Option (Grid 11) := box35051_3_gram12_run24Rows.map Grid.ofRows
private theorem box35051_3_gram12_run24_eq : (box35051_3_gram12_run16.bind (run row35051Orientation.signs 8 0x705475a3739270927382734192413241)) = box35051_3_gram12_run24 := by decide +kernel

private theorem box35051_3_gram12_run : box35051_3_gram11_left.bind (run row35051Orientation.signs 32 0x705475a37392709273827341924132415421719021909280974087408240823032547062764280914031642042a760948193a453645342535491439140919031) = box35051_3_gram12_run24 :=
  run_from_eq row35051Orientation.signs 8 24 0x705475a37392709273827341924132415421719021909280974087408240823032547062764280914031642042a760948193a453645342535491439140919031 box35051_3_gram12_run0_eq (run_from_eq row35051Orientation.signs 8 16 0x705475a37392709273827341924132415421719021909280974087408240823032547062764280914031642042a76094 box35051_3_gram12_run8_eq (run_from_eq row35051Orientation.signs 8 8 0x705475a373927092738273419241324154217190219092809740874082408230 box35051_3_gram12_run16_eq (box35051_3_gram12_run24_eq)))

def box35051_3_gram12 : Tree 11 := .close 32 0x705475a37392709273827341924132415421719021909280974087408240823032547062764280914031642042a760948193a453645342535491439140919031
private theorem box35051_3_gram12_checked : box35051_3_gram12.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box35051_3_gram12_run (by decide +kernel)

private def box35051_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram11_right.bind (run row35051Orientation.signs 8 0x5432324042a7a4535491439140919031))).map Grid.toRows)
private def box35051_3_gram13_run0 : Option (Grid 11) := box35051_3_gram13_run0Rows.map Grid.ofRows
private theorem box35051_3_gram13_run0_eq : (box35051_3_gram11_right.bind (run row35051Orientation.signs 8 0x5432324042a7a4535491439140919031)) = box35051_3_gram13_run0 := by decide +kernel

private theorem box35051_3_gram13_run : box35051_3_gram11_right.bind (run row35051Orientation.signs 8 0x5432324042a7a4535491439140919031) = box35051_3_gram13_run0 :=
  box35051_3_gram13_run0_eq

def box35051_3_gram13 : Tree 11 := .close 8 0x5432324042a7a4535491439140919031
private theorem box35051_3_gram13_checked : box35051_3_gram13.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box35051_3_gram13_run (by decide +kernel)

def box35051_3_gram11 : Tree 11 := .split 10 0xa386a263a653a386a653a386a6958695a9858593 1 9 (72751868638927) box35051_3_gram12 box35051_3_gram13
private theorem box35051_3_gram11_checked : box35051_3_gram11.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box35051_3_gram11_run box35051_3_gram11_left_eq box35051_3_gram11_right_eq box35051_3_gram12_checked box35051_3_gram13_checked

private def box35051_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram10_right.bind (run row35051Orientation.signs 7 0xa386a490a398a6958695a9858593))).map Grid.toRows)
private def box35051_3_gram14_run0 : Option (Grid 11) := box35051_3_gram14_run0Rows.map Grid.ofRows
private theorem box35051_3_gram14_run0_eq : (box35051_3_gram10_right.bind (run row35051Orientation.signs 7 0xa386a490a398a6958695a9858593)) = box35051_3_gram14_run0 := by decide +kernel

private theorem box35051_3_gram14_run : box35051_3_gram10_right.bind (run row35051Orientation.signs 7 0xa386a490a398a6958695a9858593) = box35051_3_gram14_run0 :=
  box35051_3_gram14_run0_eq

private def box35051_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram14_run0 0 0 1 9 (72751868638927) false).map Grid.toRows)
private def box35051_3_gram14_left : Option (Grid 11) := box35051_3_gram14_leftRows.map Grid.ofRows
private theorem box35051_3_gram14_left_eq : splitChild? row35051Orientation.signs box35051_3_gram14_run0 0 0 1 9 (72751868638927) false = box35051_3_gram14_left := by decide +kernel

private def box35051_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram14_run0 0 0 1 9 (72751868638927) true).map Grid.toRows)
private def box35051_3_gram14_right : Option (Grid 11) := box35051_3_gram14_rightRows.map Grid.ofRows
private theorem box35051_3_gram14_right_eq : splitChild? row35051Orientation.signs box35051_3_gram14_run0 0 0 1 9 (72751868638927) true = box35051_3_gram14_right := by decide +kernel

private def box35051_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram14_left.bind (run row35051Orientation.signs 8 0x8451542042a7a485849354938193a2635263a653859154915391439150919031))).map Grid.toRows)
private def box35051_3_gram15_run0 : Option (Grid 11) := box35051_3_gram15_run0Rows.map Grid.ofRows
private theorem box35051_3_gram15_run0_eq : (box35051_3_gram14_left.bind (run row35051Orientation.signs 8 0x8451542042a7a485849354938193a2635263a653859154915391439150919031)) = box35051_3_gram15_run0 := by decide +kernel

private def box35051_3_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram15_run0.bind (run row35051Orientation.signs 8 0x8451542042a7a485849354938193a263))).map Grid.toRows)
private def box35051_3_gram15_run8 : Option (Grid 11) := box35051_3_gram15_run8Rows.map Grid.ofRows
private theorem box35051_3_gram15_run8_eq : (box35051_3_gram15_run0.bind (run row35051Orientation.signs 8 0x8451542042a7a485849354938193a263)) = box35051_3_gram15_run8 := by decide +kernel

private theorem box35051_3_gram15_run : box35051_3_gram14_left.bind (run row35051Orientation.signs 16 0x8451542042a7a485849354938193a2635263a653859154915391439150919031) = box35051_3_gram15_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x8451542042a7a485849354938193a2635263a653859154915391439150919031 box35051_3_gram15_run0_eq (box35051_3_gram15_run8_eq)

def box35051_3_gram15 : Tree 11 := .close 16 0x8451542042a7a485849354938193a2635263a653859154915391439150919031
private theorem box35051_3_gram15_checked : box35051_3_gram15.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box35051_3_gram15_run (by decide +kernel)

private def box35051_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram14_right.bind (run row35051Orientation.signs 8 0x43212160324061406420619842a786956094a2636453425385915481403184905490a480a386a6958695a095a9858493819352638591539143918091509140919031))).map Grid.toRows)
private def box35051_3_gram16_run0 : Option (Grid 11) := box35051_3_gram16_run0Rows.map Grid.ofRows
private theorem box35051_3_gram16_run0_eq : (box35051_3_gram14_right.bind (run row35051Orientation.signs 8 0x43212160324061406420619842a786956094a2636453425385915481403184905490a480a386a6958695a095a9858493819352638591539143918091509140919031)) = box35051_3_gram16_run0 := by decide +kernel

private def box35051_3_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram16_run0.bind (run row35051Orientation.signs 8 0x43212160324061406420619842a786956094a2636453425385915481403184905490a480a386a6958695a095a98584938193))).map Grid.toRows)
private def box35051_3_gram16_run8 : Option (Grid 11) := box35051_3_gram16_run8Rows.map Grid.ofRows
private theorem box35051_3_gram16_run8_eq : (box35051_3_gram16_run0.bind (run row35051Orientation.signs 8 0x43212160324061406420619842a786956094a2636453425385915481403184905490a480a386a6958695a095a98584938193)) = box35051_3_gram16_run8 := by decide +kernel

private def box35051_3_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram16_run8.bind (run row35051Orientation.signs 8 0x43212160324061406420619842a786956094a2636453425385915481403184905490))).map Grid.toRows)
private def box35051_3_gram16_run16 : Option (Grid 11) := box35051_3_gram16_run16Rows.map Grid.ofRows
private theorem box35051_3_gram16_run16_eq : (box35051_3_gram16_run8.bind (run row35051Orientation.signs 8 0x43212160324061406420619842a786956094a2636453425385915481403184905490)) = box35051_3_gram16_run16 := by decide +kernel

private def box35051_3_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram16_run16.bind (run row35051Orientation.signs 8 0x43212160324061406420619842a786956094))).map Grid.toRows)
private def box35051_3_gram16_run24 : Option (Grid 11) := box35051_3_gram16_run24Rows.map Grid.ofRows
private theorem box35051_3_gram16_run24_eq : (box35051_3_gram16_run16.bind (run row35051Orientation.signs 8 0x43212160324061406420619842a786956094)) = box35051_3_gram16_run24 := by decide +kernel

private def box35051_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram16_run24.bind (run row35051Orientation.signs 1 0x4321))).map Grid.toRows)
private def box35051_3_gram16_run32 : Option (Grid 11) := box35051_3_gram16_run32Rows.map Grid.ofRows
private theorem box35051_3_gram16_run32_eq : (box35051_3_gram16_run24.bind (run row35051Orientation.signs 1 0x4321)) = box35051_3_gram16_run32 := by decide +kernel

private theorem box35051_3_gram16_run : box35051_3_gram14_right.bind (run row35051Orientation.signs 33 0x43212160324061406420619842a786956094a2636453425385915481403184905490a480a386a6958695a095a9858493819352638591539143918091509140919031) = box35051_3_gram16_run32 :=
  run_from_eq row35051Orientation.signs 8 25 0x43212160324061406420619842a786956094a2636453425385915481403184905490a480a386a6958695a095a9858493819352638591539143918091509140919031 box35051_3_gram16_run0_eq (run_from_eq row35051Orientation.signs 8 17 0x43212160324061406420619842a786956094a2636453425385915481403184905490a480a386a6958695a095a98584938193 box35051_3_gram16_run8_eq (run_from_eq row35051Orientation.signs 8 9 0x43212160324061406420619842a786956094a2636453425385915481403184905490 box35051_3_gram16_run16_eq (run_from_eq row35051Orientation.signs 8 1 0x43212160324061406420619842a786956094 box35051_3_gram16_run24_eq (box35051_3_gram16_run32_eq))))

def box35051_3_gram16 : Tree 11 := .close 33 0x43212160324061406420619842a786956094a2636453425385915481403184905490a480a386a6958695a095a9858493819352638591539143918091509140919031
private theorem box35051_3_gram16_checked : box35051_3_gram16.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box35051_3_gram16_run (by decide +kernel)

def box35051_3_gram14 : Tree 11 := .split 7 0xa386a490a398a6958695a9858593 1 9 (72751868638927) box35051_3_gram15 box35051_3_gram16
private theorem box35051_3_gram14_checked : box35051_3_gram14.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box35051_3_gram14_run box35051_3_gram14_left_eq box35051_3_gram14_right_eq box35051_3_gram15_checked box35051_3_gram16_checked

def box35051_3_gram10 : Tree 11 := .split 6 0x40318193a083439180919031 5 9 (-124605992979793) box35051_3_gram11 box35051_3_gram14
private theorem box35051_3_gram10_checked : box35051_3_gram10.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box35051_3_gram10_run box35051_3_gram10_left_eq box35051_3_gram10_right_eq box35051_3_gram11_checked box35051_3_gram14_checked

def box35051_3_gram4 : Tree 11 := .split 2 0xa3988593 1 9 (56640227083507) box35051_3_gram5 box35051_3_gram10
private theorem box35051_3_gram4_checked : box35051_3_gram4.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box35051_3_gram4_run box35051_3_gram4_left_eq box35051_3_gram4_right_eq box35051_3_gram5_checked box35051_3_gram10_checked

def box35051_3_gram2 : Tree 11 := .split 4 0x8531403181934391 5 9 (-148383060051306) box35051_3_gram3 box35051_3_gram4
private theorem box35051_3_gram2_checked : box35051_3_gram2.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box35051_3_gram2_run box35051_3_gram2_left_eq box35051_3_gram2_right_eq box35051_3_gram3_checked box35051_3_gram4_checked

private theorem box35051_3_gram17_run : box35051_3_gram1_right.bind (run row35051Orientation.signs 0 0x0) = box35051_3_gram1_right :=
  run_from_zero row35051Orientation.signs 0 box35051_3_gram1_right

private def box35051_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram1_right 0 0 5 9 (-136846877594074) false).map Grid.toRows)
private def box35051_3_gram17_left : Option (Grid 11) := box35051_3_gram17_leftRows.map Grid.ofRows
private theorem box35051_3_gram17_left_eq : splitChild? row35051Orientation.signs box35051_3_gram1_right 0 0 5 9 (-136846877594074) false = box35051_3_gram17_left := by decide +kernel

private def box35051_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram1_right 0 0 5 9 (-136846877594074) true).map Grid.toRows)
private def box35051_3_gram17_right : Option (Grid 11) := box35051_3_gram17_rightRows.map Grid.ofRows
private theorem box35051_3_gram17_right_eq : splitChild? row35051Orientation.signs box35051_3_gram1_right 0 0 5 9 (-136846877594074) true = box35051_3_gram17_right := by decide +kernel

private def box35051_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram17_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_3_gram18_run0 : Option (Grid 11) := box35051_3_gram18_run0Rows.map Grid.ofRows
private theorem box35051_3_gram18_run0_eq : (box35051_3_gram17_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_3_gram18_run0 := by decide +kernel

private theorem box35051_3_gram18_run : box35051_3_gram17_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_3_gram18_run0 :=
  box35051_3_gram18_run0_eq

def box35051_3_gram18 : Tree 11 := .close 1 0x9051
private theorem box35051_3_gram18_checked : box35051_3_gram18.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box35051_3_gram18_run (by decide +kernel)

private def box35051_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram17_right.bind (run row35051Orientation.signs 6 0xa398a69586956195a9858593))).map Grid.toRows)
private def box35051_3_gram19_run0 : Option (Grid 11) := box35051_3_gram19_run0Rows.map Grid.ofRows
private theorem box35051_3_gram19_run0_eq : (box35051_3_gram17_right.bind (run row35051Orientation.signs 6 0xa398a69586956195a9858593)) = box35051_3_gram19_run0 := by decide +kernel

private theorem box35051_3_gram19_run : box35051_3_gram17_right.bind (run row35051Orientation.signs 6 0xa398a69586956195a9858593) = box35051_3_gram19_run0 :=
  box35051_3_gram19_run0_eq

private def box35051_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram19_run0 0 0 1 9 (121086793305189) false).map Grid.toRows)
private def box35051_3_gram19_left : Option (Grid 11) := box35051_3_gram19_leftRows.map Grid.ofRows
private theorem box35051_3_gram19_left_eq : splitChild? row35051Orientation.signs box35051_3_gram19_run0 0 0 1 9 (121086793305189) false = box35051_3_gram19_left := by decide +kernel

private def box35051_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram19_run0 0 0 1 9 (121086793305189) true).map Grid.toRows)
private def box35051_3_gram19_right : Option (Grid 11) := box35051_3_gram19_rightRows.map Grid.ofRows
private theorem box35051_3_gram19_right_eq : splitChild? row35051Orientation.signs box35051_3_gram19_run0 0 0 1 9 (121086793305189) true = box35051_3_gram19_right := by decide +kernel

private def box35051_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram19_left.bind (run row35051Orientation.signs 8 0xa05154314031a18681935491439150919031))).map Grid.toRows)
private def box35051_3_gram20_run0 : Option (Grid 11) := box35051_3_gram20_run0Rows.map Grid.ofRows
private theorem box35051_3_gram20_run0_eq : (box35051_3_gram19_left.bind (run row35051Orientation.signs 8 0xa05154314031a18681935491439150919031)) = box35051_3_gram20_run0 := by decide +kernel

private def box35051_3_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram20_run0.bind (run row35051Orientation.signs 1 0xa051))).map Grid.toRows)
private def box35051_3_gram20_run8 : Option (Grid 11) := box35051_3_gram20_run8Rows.map Grid.ofRows
private theorem box35051_3_gram20_run8_eq : (box35051_3_gram20_run0.bind (run row35051Orientation.signs 1 0xa051)) = box35051_3_gram20_run8 := by decide +kernel

private theorem box35051_3_gram20_run : box35051_3_gram19_left.bind (run row35051Orientation.signs 9 0xa05154314031a18681935491439150919031) = box35051_3_gram20_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0xa05154314031a18681935491439150919031 box35051_3_gram20_run0_eq (box35051_3_gram20_run8_eq)

private def box35051_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram20_run8 0 0 5 9 (-118837901751177) false).map Grid.toRows)
private def box35051_3_gram20_left : Option (Grid 11) := box35051_3_gram20_leftRows.map Grid.ofRows
private theorem box35051_3_gram20_left_eq : splitChild? row35051Orientation.signs box35051_3_gram20_run8 0 0 5 9 (-118837901751177) false = box35051_3_gram20_left := by decide +kernel

private def box35051_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram20_run8 0 0 5 9 (-118837901751177) true).map Grid.toRows)
private def box35051_3_gram20_right : Option (Grid 11) := box35051_3_gram20_rightRows.map Grid.ofRows
private theorem box35051_3_gram20_right_eq : splitChild? row35051Orientation.signs box35051_3_gram20_run8 0 0 5 9 (-118837901751177) true = box35051_3_gram20_right := by decide +kernel

private def box35051_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram20_left.bind (run row35051Orientation.signs 8 0x52909240524042a7a263a653a453a386a69586958593425354915091))).map Grid.toRows)
private def box35051_3_gram21_run0 : Option (Grid 11) := box35051_3_gram21_run0Rows.map Grid.ofRows
private theorem box35051_3_gram21_run0_eq : (box35051_3_gram20_left.bind (run row35051Orientation.signs 8 0x52909240524042a7a263a653a453a386a69586958593425354915091)) = box35051_3_gram21_run0 := by decide +kernel

private def box35051_3_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram21_run0.bind (run row35051Orientation.signs 6 0x52909240524042a7a263a653))).map Grid.toRows)
private def box35051_3_gram21_run8 : Option (Grid 11) := box35051_3_gram21_run8Rows.map Grid.ofRows
private theorem box35051_3_gram21_run8_eq : (box35051_3_gram21_run0.bind (run row35051Orientation.signs 6 0x52909240524042a7a263a653)) = box35051_3_gram21_run8 := by decide +kernel

private theorem box35051_3_gram21_run : box35051_3_gram20_left.bind (run row35051Orientation.signs 14 0x52909240524042a7a263a653a453a386a69586958593425354915091) = box35051_3_gram21_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x52909240524042a7a263a653a453a386a69586958593425354915091 box35051_3_gram21_run0_eq (box35051_3_gram21_run8_eq)

def box35051_3_gram21 : Tree 11 := .close 14 0x52909240524042a7a263a653a453a386a69586958593425354915091
private theorem box35051_3_gram21_checked : box35051_3_gram21.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box35051_3_gram21_run (by decide +kernel)

private def box35051_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram20_right.bind (run row35051Orientation.signs 8 0x5432324042a7a263a490a386a6958695a095a9858593))).map Grid.toRows)
private def box35051_3_gram22_run0 : Option (Grid 11) := box35051_3_gram22_run0Rows.map Grid.ofRows
private theorem box35051_3_gram22_run0_eq : (box35051_3_gram20_right.bind (run row35051Orientation.signs 8 0x5432324042a7a263a490a386a6958695a095a9858593)) = box35051_3_gram22_run0 := by decide +kernel

private def box35051_3_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram22_run0.bind (run row35051Orientation.signs 3 0x5432324042a7))).map Grid.toRows)
private def box35051_3_gram22_run8 : Option (Grid 11) := box35051_3_gram22_run8Rows.map Grid.ofRows
private theorem box35051_3_gram22_run8_eq : (box35051_3_gram22_run0.bind (run row35051Orientation.signs 3 0x5432324042a7)) = box35051_3_gram22_run8 := by decide +kernel

private theorem box35051_3_gram22_run : box35051_3_gram20_right.bind (run row35051Orientation.signs 11 0x5432324042a7a263a490a386a6958695a095a9858593) = box35051_3_gram22_run8 :=
  run_from_eq row35051Orientation.signs 8 3 0x5432324042a7a263a490a386a6958695a095a9858593 box35051_3_gram22_run0_eq (box35051_3_gram22_run8_eq)

def box35051_3_gram22 : Tree 11 := .close 11 0x5432324042a7a263a490a386a6958695a095a9858593
private theorem box35051_3_gram22_checked : box35051_3_gram22.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box35051_3_gram22_run (by decide +kernel)

def box35051_3_gram20 : Tree 11 := .split 9 0xa05154314031a18681935491439150919031 5 9 (-118837901751177) box35051_3_gram21 box35051_3_gram22
private theorem box35051_3_gram20_checked : box35051_3_gram20.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box35051_3_gram20_run box35051_3_gram20_left_eq box35051_3_gram20_right_eq box35051_3_gram21_checked box35051_3_gram22_checked

private def box35051_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram19_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_3_gram23_run0 : Option (Grid 11) := box35051_3_gram23_run0Rows.map Grid.ofRows
private theorem box35051_3_gram23_run0_eq : (box35051_3_gram19_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_3_gram23_run0 := by decide +kernel

private theorem box35051_3_gram23_run : box35051_3_gram19_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_3_gram23_run0 :=
  box35051_3_gram23_run0_eq

def box35051_3_gram23 : Tree 11 := .close 1 0x9051
private theorem box35051_3_gram23_checked : box35051_3_gram23.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box35051_3_gram23_run (by decide +kernel)

def box35051_3_gram19 : Tree 11 := .split 6 0xa398a69586956195a9858593 1 9 (121086793305189) box35051_3_gram20 box35051_3_gram23
private theorem box35051_3_gram19_checked : box35051_3_gram19.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box35051_3_gram19_run box35051_3_gram19_left_eq box35051_3_gram19_right_eq box35051_3_gram20_checked box35051_3_gram23_checked

def box35051_3_gram17 : Tree 11 := .split 0 0x0 5 9 (-136846877594074) box35051_3_gram18 box35051_3_gram19
private theorem box35051_3_gram17_checked : box35051_3_gram17.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box35051_3_gram17_run box35051_3_gram17_left_eq box35051_3_gram17_right_eq box35051_3_gram18_checked box35051_3_gram19_checked

def box35051_3_gram1 : Tree 11 := .split 0 0x0 1 9 (88863510194348) box35051_3_gram2 box35051_3_gram17
private theorem box35051_3_gram1_checked : box35051_3_gram1.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box35051_3_gram1_run box35051_3_gram1_left_eq box35051_3_gram1_right_eq box35051_3_gram2_checked box35051_3_gram17_checked

private def box35051_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram0_right.bind (run row35051Orientation.signs 1 0x9253))).map Grid.toRows)
private def box35051_3_gram24_run0 : Option (Grid 11) := box35051_3_gram24_run0Rows.map Grid.ofRows
private theorem box35051_3_gram24_run0_eq : (box35051_3_gram0_right.bind (run row35051Orientation.signs 1 0x9253)) = box35051_3_gram24_run0 := by decide +kernel

private theorem box35051_3_gram24_run : box35051_3_gram0_right.bind (run row35051Orientation.signs 1 0x9253) = box35051_3_gram24_run0 :=
  box35051_3_gram24_run0_eq

private def box35051_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram24_run0 0 0 1 9 (110177069083500) false).map Grid.toRows)
private def box35051_3_gram24_left : Option (Grid 11) := box35051_3_gram24_leftRows.map Grid.ofRows
private theorem box35051_3_gram24_left_eq : splitChild? row35051Orientation.signs box35051_3_gram24_run0 0 0 1 9 (110177069083500) false = box35051_3_gram24_left := by decide +kernel

private def box35051_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram24_run0 0 0 1 9 (110177069083500) true).map Grid.toRows)
private def box35051_3_gram24_right : Option (Grid 11) := box35051_3_gram24_rightRows.map Grid.ofRows
private theorem box35051_3_gram24_right_eq : splitChild? row35051Orientation.signs box35051_3_gram24_run0 0 0 1 9 (110177069083500) true = box35051_3_gram24_right := by decide +kernel

private theorem box35051_3_gram25_run : box35051_3_gram24_left.bind (run row35051Orientation.signs 0 0x0) = box35051_3_gram24_left :=
  run_from_zero row35051Orientation.signs 0 box35051_3_gram24_left

private def box35051_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram24_left 0 0 5 9 (-53274791765252) false).map Grid.toRows)
private def box35051_3_gram25_left : Option (Grid 11) := box35051_3_gram25_leftRows.map Grid.ofRows
private theorem box35051_3_gram25_left_eq : splitChild? row35051Orientation.signs box35051_3_gram24_left 0 0 5 9 (-53274791765252) false = box35051_3_gram25_left := by decide +kernel

private def box35051_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram24_left 0 0 5 9 (-53274791765252) true).map Grid.toRows)
private def box35051_3_gram25_right : Option (Grid 11) := box35051_3_gram25_rightRows.map Grid.ofRows
private theorem box35051_3_gram25_right_eq : splitChild? row35051Orientation.signs box35051_3_gram24_left 0 0 5 9 (-53274791765252) true = box35051_3_gram25_right := by decide +kernel

private def box35051_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram25_left.bind (run row35051Orientation.signs 8 0xa398a983a398a983a398a395a9858593))).map Grid.toRows)
private def box35051_3_gram26_run0 : Option (Grid 11) := box35051_3_gram26_run0Rows.map Grid.ofRows
private theorem box35051_3_gram26_run0_eq : (box35051_3_gram25_left.bind (run row35051Orientation.signs 8 0xa398a983a398a983a398a395a9858593)) = box35051_3_gram26_run0 := by decide +kernel

private theorem box35051_3_gram26_run : box35051_3_gram25_left.bind (run row35051Orientation.signs 8 0xa398a983a398a983a398a395a9858593) = box35051_3_gram26_run0 :=
  box35051_3_gram26_run0_eq

private def box35051_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram26_run0 0 0 1 9 (67297006528083) false).map Grid.toRows)
private def box35051_3_gram26_left : Option (Grid 11) := box35051_3_gram26_leftRows.map Grid.ofRows
private theorem box35051_3_gram26_left_eq : splitChild? row35051Orientation.signs box35051_3_gram26_run0 0 0 1 9 (67297006528083) false = box35051_3_gram26_left := by decide +kernel

private def box35051_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram26_run0 0 0 1 9 (67297006528083) true).map Grid.toRows)
private def box35051_3_gram26_right : Option (Grid 11) := box35051_3_gram26_rightRows.map Grid.ofRows
private theorem box35051_3_gram26_right_eq : splitChild? row35051Orientation.signs box35051_3_gram26_run0 0 0 1 9 (67297006528083) true = box35051_3_gram26_right := by decide +kernel

private def box35051_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram26_left.bind (run row35051Orientation.signs 8 0xa472a4814250524042a7a1958193a2635263a65353414031a4905490a1903250a095a983a08343918091509140919031))).map Grid.toRows)
private def box35051_3_gram27_run0 : Option (Grid 11) := box35051_3_gram27_run0Rows.map Grid.ofRows
private theorem box35051_3_gram27_run0_eq : (box35051_3_gram26_left.bind (run row35051Orientation.signs 8 0xa472a4814250524042a7a1958193a2635263a65353414031a4905490a1903250a095a983a08343918091509140919031)) = box35051_3_gram27_run0 := by decide +kernel

private def box35051_3_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram27_run0.bind (run row35051Orientation.signs 8 0xa472a4814250524042a7a1958193a2635263a65353414031a4905490a1903250))).map Grid.toRows)
private def box35051_3_gram27_run8 : Option (Grid 11) := box35051_3_gram27_run8Rows.map Grid.ofRows
private theorem box35051_3_gram27_run8_eq : (box35051_3_gram27_run0.bind (run row35051Orientation.signs 8 0xa472a4814250524042a7a1958193a2635263a65353414031a4905490a1903250)) = box35051_3_gram27_run8 := by decide +kernel

private def box35051_3_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram27_run8.bind (run row35051Orientation.signs 8 0xa472a4814250524042a7a1958193a263))).map Grid.toRows)
private def box35051_3_gram27_run16 : Option (Grid 11) := box35051_3_gram27_run16Rows.map Grid.ofRows
private theorem box35051_3_gram27_run16_eq : (box35051_3_gram27_run8.bind (run row35051Orientation.signs 8 0xa472a4814250524042a7a1958193a263)) = box35051_3_gram27_run16 := by decide +kernel

private theorem box35051_3_gram27_run : box35051_3_gram26_left.bind (run row35051Orientation.signs 24 0xa472a4814250524042a7a1958193a2635263a65353414031a4905490a1903250a095a983a08343918091509140919031) = box35051_3_gram27_run16 :=
  run_from_eq row35051Orientation.signs 8 16 0xa472a4814250524042a7a1958193a2635263a65353414031a4905490a1903250a095a983a08343918091509140919031 box35051_3_gram27_run0_eq (run_from_eq row35051Orientation.signs 8 8 0xa472a4814250524042a7a1958193a2635263a65353414031a4905490a1903250 box35051_3_gram27_run8_eq (box35051_3_gram27_run16_eq))

def box35051_3_gram27 : Tree 11 := .close 24 0xa472a4814250524042a7a1958193a2635263a65353414031a4905490a1903250a095a983a08343918091509140919031
private theorem box35051_3_gram27_checked : box35051_3_gram27.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box35051_3_gram27_run (by decide +kernel)

private def box35051_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram26_right.bind (run row35051Orientation.signs 6 0x40318193a083439180919031))).map Grid.toRows)
private def box35051_3_gram28_run0 : Option (Grid 11) := box35051_3_gram28_run0Rows.map Grid.ofRows
private theorem box35051_3_gram28_run0_eq : (box35051_3_gram26_right.bind (run row35051Orientation.signs 6 0x40318193a083439180919031)) = box35051_3_gram28_run0 := by decide +kernel

private theorem box35051_3_gram28_run : box35051_3_gram26_right.bind (run row35051Orientation.signs 6 0x40318193a083439180919031) = box35051_3_gram28_run0 :=
  box35051_3_gram28_run0_eq

private def box35051_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram28_run0 0 0 5 9 (-77051858836766) false).map Grid.toRows)
private def box35051_3_gram28_left : Option (Grid 11) := box35051_3_gram28_leftRows.map Grid.ofRows
private theorem box35051_3_gram28_left_eq : splitChild? row35051Orientation.signs box35051_3_gram28_run0 0 0 5 9 (-77051858836766) false = box35051_3_gram28_left := by decide +kernel

private def box35051_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram28_run0 0 0 5 9 (-77051858836766) true).map Grid.toRows)
private def box35051_3_gram28_right : Option (Grid 11) := box35051_3_gram28_rightRows.map Grid.ofRows
private theorem box35051_3_gram28_right_eq : splitChild? row35051Orientation.signs box35051_3_gram28_run0 0 0 5 9 (-77051858836766) true = box35051_3_gram28_right := by decide +kernel

private def box35051_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram28_left.bind (run row35051Orientation.signs 8 0x943143212130321042a7a29621848291924042a7a263a490a3988296a6958695a095a9858593))).map Grid.toRows)
private def box35051_3_gram29_run0 : Option (Grid 11) := box35051_3_gram29_run0Rows.map Grid.ofRows
private theorem box35051_3_gram29_run0_eq : (box35051_3_gram28_left.bind (run row35051Orientation.signs 8 0x943143212130321042a7a29621848291924042a7a263a490a3988296a6958695a095a9858593)) = box35051_3_gram29_run0 := by decide +kernel

private def box35051_3_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram29_run0.bind (run row35051Orientation.signs 8 0x943143212130321042a7a29621848291924042a7a263))).map Grid.toRows)
private def box35051_3_gram29_run8 : Option (Grid 11) := box35051_3_gram29_run8Rows.map Grid.ofRows
private theorem box35051_3_gram29_run8_eq : (box35051_3_gram29_run0.bind (run row35051Orientation.signs 8 0x943143212130321042a7a29621848291924042a7a263)) = box35051_3_gram29_run8 := by decide +kernel

private def box35051_3_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram29_run8.bind (run row35051Orientation.signs 3 0x943143212130))).map Grid.toRows)
private def box35051_3_gram29_run16 : Option (Grid 11) := box35051_3_gram29_run16Rows.map Grid.ofRows
private theorem box35051_3_gram29_run16_eq : (box35051_3_gram29_run8.bind (run row35051Orientation.signs 3 0x943143212130)) = box35051_3_gram29_run16 := by decide +kernel

private theorem box35051_3_gram29_run : box35051_3_gram28_left.bind (run row35051Orientation.signs 19 0x943143212130321042a7a29621848291924042a7a263a490a3988296a6958695a095a9858593) = box35051_3_gram29_run16 :=
  run_from_eq row35051Orientation.signs 8 11 0x943143212130321042a7a29621848291924042a7a263a490a3988296a6958695a095a9858593 box35051_3_gram29_run0_eq (run_from_eq row35051Orientation.signs 8 3 0x943143212130321042a7a29621848291924042a7a263 box35051_3_gram29_run8_eq (box35051_3_gram29_run16_eq))

def box35051_3_gram29 : Tree 11 := .close 19 0x943143212130321042a7a29621848291924042a7a263a490a3988296a6958695a095a9858593
private theorem box35051_3_gram29_checked : box35051_3_gram29.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box35051_3_gram29_run (by decide +kernel)

private def box35051_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram28_right.bind (run row35051Orientation.signs 8 0x542042a7a2635263a6535341a49054903250a98585935091))).map Grid.toRows)
private def box35051_3_gram30_run0 : Option (Grid 11) := box35051_3_gram30_run0Rows.map Grid.ofRows
private theorem box35051_3_gram30_run0_eq : (box35051_3_gram28_right.bind (run row35051Orientation.signs 8 0x542042a7a2635263a6535341a49054903250a98585935091)) = box35051_3_gram30_run0 := by decide +kernel

private def box35051_3_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram30_run0.bind (run row35051Orientation.signs 4 0x542042a7a2635263))).map Grid.toRows)
private def box35051_3_gram30_run8 : Option (Grid 11) := box35051_3_gram30_run8Rows.map Grid.ofRows
private theorem box35051_3_gram30_run8_eq : (box35051_3_gram30_run0.bind (run row35051Orientation.signs 4 0x542042a7a2635263)) = box35051_3_gram30_run8 := by decide +kernel

private theorem box35051_3_gram30_run : box35051_3_gram28_right.bind (run row35051Orientation.signs 12 0x542042a7a2635263a6535341a49054903250a98585935091) = box35051_3_gram30_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x542042a7a2635263a6535341a49054903250a98585935091 box35051_3_gram30_run0_eq (box35051_3_gram30_run8_eq)

def box35051_3_gram30 : Tree 11 := .close 12 0x542042a7a2635263a6535341a49054903250a98585935091
private theorem box35051_3_gram30_checked : box35051_3_gram30.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box35051_3_gram30_run (by decide +kernel)

def box35051_3_gram28 : Tree 11 := .split 6 0x40318193a083439180919031 5 9 (-77051858836766) box35051_3_gram29 box35051_3_gram30
private theorem box35051_3_gram28_checked : box35051_3_gram28.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box35051_3_gram28_run box35051_3_gram28_left_eq box35051_3_gram28_right_eq box35051_3_gram29_checked box35051_3_gram30_checked

def box35051_3_gram26 : Tree 11 := .split 8 0xa398a983a398a983a398a395a9858593 1 9 (67297006528083) box35051_3_gram27 box35051_3_gram28
private theorem box35051_3_gram26_checked : box35051_3_gram26.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box35051_3_gram26_run box35051_3_gram26_left_eq box35051_3_gram26_right_eq box35051_3_gram27_checked box35051_3_gram28_checked

private def box35051_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram25_right.bind (run row35051Orientation.signs 8 0x42a7a493a983a253439142812130a3988296a395a9655263a65392533250a3988695a98585935091))).map Grid.toRows)
private def box35051_3_gram31_run0 : Option (Grid 11) := box35051_3_gram31_run0Rows.map Grid.ofRows
private theorem box35051_3_gram31_run0_eq : (box35051_3_gram25_right.bind (run row35051Orientation.signs 8 0x42a7a493a983a253439142812130a3988296a395a9655263a65392533250a3988695a98585935091)) = box35051_3_gram31_run0 := by decide +kernel

private def box35051_3_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram31_run0.bind (run row35051Orientation.signs 8 0x42a7a493a983a253439142812130a3988296a395a9655263))).map Grid.toRows)
private def box35051_3_gram31_run8 : Option (Grid 11) := box35051_3_gram31_run8Rows.map Grid.ofRows
private theorem box35051_3_gram31_run8_eq : (box35051_3_gram31_run0.bind (run row35051Orientation.signs 8 0x42a7a493a983a253439142812130a3988296a395a9655263)) = box35051_3_gram31_run8 := by decide +kernel

private def box35051_3_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram31_run8.bind (run row35051Orientation.signs 4 0x42a7a493a983a253))).map Grid.toRows)
private def box35051_3_gram31_run16 : Option (Grid 11) := box35051_3_gram31_run16Rows.map Grid.ofRows
private theorem box35051_3_gram31_run16_eq : (box35051_3_gram31_run8.bind (run row35051Orientation.signs 4 0x42a7a493a983a253)) = box35051_3_gram31_run16 := by decide +kernel

private theorem box35051_3_gram31_run : box35051_3_gram25_right.bind (run row35051Orientation.signs 20 0x42a7a493a983a253439142812130a3988296a395a9655263a65392533250a3988695a98585935091) = box35051_3_gram31_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x42a7a493a983a253439142812130a3988296a395a9655263a65392533250a3988695a98585935091 box35051_3_gram31_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x42a7a493a983a253439142812130a3988296a395a9655263 box35051_3_gram31_run8_eq (box35051_3_gram31_run16_eq))

def box35051_3_gram31 : Tree 11 := .close 20 0x42a7a493a983a253439142812130a3988296a395a9655263a65392533250a3988695a98585935091
private theorem box35051_3_gram31_checked : box35051_3_gram31.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box35051_3_gram31_run (by decide +kernel)

def box35051_3_gram25 : Tree 11 := .split 0 0x0 5 9 (-53274791765252) box35051_3_gram26 box35051_3_gram31
private theorem box35051_3_gram25_checked : box35051_3_gram25.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box35051_3_gram25_run box35051_3_gram25_left_eq box35051_3_gram25_right_eq box35051_3_gram26_checked box35051_3_gram31_checked

private theorem box35051_3_gram32_run : box35051_3_gram24_right.bind (run row35051Orientation.signs 0 0x0) = box35051_3_gram24_right :=
  run_from_zero row35051Orientation.signs 0 box35051_3_gram24_right

private def box35051_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram24_right 0 0 5 9 (-53274791765252) false).map Grid.toRows)
private def box35051_3_gram32_left : Option (Grid 11) := box35051_3_gram32_leftRows.map Grid.ofRows
private theorem box35051_3_gram32_left_eq : splitChild? row35051Orientation.signs box35051_3_gram24_right 0 0 5 9 (-53274791765252) false = box35051_3_gram32_left := by decide +kernel

private def box35051_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram24_right 0 0 5 9 (-53274791765252) true).map Grid.toRows)
private def box35051_3_gram32_right : Option (Grid 11) := box35051_3_gram32_rightRows.map Grid.ofRows
private theorem box35051_3_gram32_right_eq : splitChild? row35051Orientation.signs box35051_3_gram24_right 0 0 5 9 (-53274791765252) true = box35051_3_gram32_right := by decide +kernel

private def box35051_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram32_left.bind (run row35051Orientation.signs 7 0xa398a983a398a395a98585939153))).map Grid.toRows)
private def box35051_3_gram33_run0 : Option (Grid 11) := box35051_3_gram33_run0Rows.map Grid.ofRows
private theorem box35051_3_gram33_run0_eq : (box35051_3_gram32_left.bind (run row35051Orientation.signs 7 0xa398a983a398a395a98585939153)) = box35051_3_gram33_run0 := by decide +kernel

private theorem box35051_3_gram33_run : box35051_3_gram32_left.bind (run row35051Orientation.signs 7 0xa398a983a398a395a98585939153) = box35051_3_gram33_run0 :=
  box35051_3_gram33_run0_eq

private def box35051_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram33_run0 0 0 1 9 (149846246817029) false).map Grid.toRows)
private def box35051_3_gram33_left : Option (Grid 11) := box35051_3_gram33_leftRows.map Grid.ofRows
private theorem box35051_3_gram33_left_eq : splitChild? row35051Orientation.signs box35051_3_gram33_run0 0 0 1 9 (149846246817029) false = box35051_3_gram33_left := by decide +kernel

private def box35051_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram33_run0 0 0 1 9 (149846246817029) true).map Grid.toRows)
private def box35051_3_gram33_right : Option (Grid 11) := box35051_3_gram33_rightRows.map Grid.ofRows
private theorem box35051_3_gram33_right_eq : splitChild? row35051Orientation.signs box35051_3_gram33_run0 0 0 1 9 (149846246817029) true = box35051_3_gram33_right := by decide +kernel

private def box35051_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram33_left.bind (run row35051Orientation.signs 8 0x8490403180434381a051a1938193439150919031))).map Grid.toRows)
private def box35051_3_gram34_run0 : Option (Grid 11) := box35051_3_gram34_run0Rows.map Grid.ofRows
private theorem box35051_3_gram34_run0_eq : (box35051_3_gram33_left.bind (run row35051Orientation.signs 8 0x8490403180434381a051a1938193439150919031)) = box35051_3_gram34_run0 := by decide +kernel

private def box35051_3_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram34_run0.bind (run row35051Orientation.signs 2 0x84904031))).map Grid.toRows)
private def box35051_3_gram34_run8 : Option (Grid 11) := box35051_3_gram34_run8Rows.map Grid.ofRows
private theorem box35051_3_gram34_run8_eq : (box35051_3_gram34_run0.bind (run row35051Orientation.signs 2 0x84904031)) = box35051_3_gram34_run8 := by decide +kernel

private theorem box35051_3_gram34_run : box35051_3_gram33_left.bind (run row35051Orientation.signs 10 0x8490403180434381a051a1938193439150919031) = box35051_3_gram34_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x8490403180434381a051a1938193439150919031 box35051_3_gram34_run0_eq (box35051_3_gram34_run8_eq)

private def box35051_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram34_run8 0 0 5 9 (-77051858836766) false).map Grid.toRows)
private def box35051_3_gram34_left : Option (Grid 11) := box35051_3_gram34_leftRows.map Grid.ofRows
private theorem box35051_3_gram34_left_eq : splitChild? row35051Orientation.signs box35051_3_gram34_run8 0 0 5 9 (-77051858836766) false = box35051_3_gram34_left := by decide +kernel

private def box35051_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_3_gram34_run8 0 0 5 9 (-77051858836766) true).map Grid.toRows)
private def box35051_3_gram34_right : Option (Grid 11) := box35051_3_gram34_rightRows.map Grid.ofRows
private theorem box35051_3_gram34_right_eq : splitChild? row35051Orientation.signs box35051_3_gram34_run8 0 0 5 9 (-77051858836766) true = box35051_3_gram34_right := by decide +kernel

private def box35051_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram34_left.bind (run row35051Orientation.signs 8 0x5432324042a7a263a490a695a095a9858593425354915091))).map Grid.toRows)
private def box35051_3_gram35_run0 : Option (Grid 11) := box35051_3_gram35_run0Rows.map Grid.ofRows
private theorem box35051_3_gram35_run0_eq : (box35051_3_gram34_left.bind (run row35051Orientation.signs 8 0x5432324042a7a263a490a695a095a9858593425354915091)) = box35051_3_gram35_run0 := by decide +kernel

private def box35051_3_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram35_run0.bind (run row35051Orientation.signs 4 0x5432324042a7a263))).map Grid.toRows)
private def box35051_3_gram35_run8 : Option (Grid 11) := box35051_3_gram35_run8Rows.map Grid.ofRows
private theorem box35051_3_gram35_run8_eq : (box35051_3_gram35_run0.bind (run row35051Orientation.signs 4 0x5432324042a7a263)) = box35051_3_gram35_run8 := by decide +kernel

private theorem box35051_3_gram35_run : box35051_3_gram34_left.bind (run row35051Orientation.signs 12 0x5432324042a7a263a490a695a095a9858593425354915091) = box35051_3_gram35_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x5432324042a7a263a490a695a095a9858593425354915091 box35051_3_gram35_run0_eq (box35051_3_gram35_run8_eq)

def box35051_3_gram35 : Tree 11 := .close 12 0x5432324042a7a263a490a695a095a9858593425354915091
private theorem box35051_3_gram35_checked : box35051_3_gram35.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box35051_3_gram35_run (by decide +kernel)

private def box35051_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram34_right.bind (run row35051Orientation.signs 8 0x654264325432428182909240324042a7a483a263a653a490a39882968695a395a9858593))).map Grid.toRows)
private def box35051_3_gram36_run0 : Option (Grid 11) := box35051_3_gram36_run0Rows.map Grid.ofRows
private theorem box35051_3_gram36_run0_eq : (box35051_3_gram34_right.bind (run row35051Orientation.signs 8 0x654264325432428182909240324042a7a483a263a653a490a39882968695a395a9858593)) = box35051_3_gram36_run0 := by decide +kernel

private def box35051_3_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram36_run0.bind (run row35051Orientation.signs 8 0x654264325432428182909240324042a7a483a263))).map Grid.toRows)
private def box35051_3_gram36_run8 : Option (Grid 11) := box35051_3_gram36_run8Rows.map Grid.ofRows
private theorem box35051_3_gram36_run8_eq : (box35051_3_gram36_run0.bind (run row35051Orientation.signs 8 0x654264325432428182909240324042a7a483a263)) = box35051_3_gram36_run8 := by decide +kernel

private def box35051_3_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram36_run8.bind (run row35051Orientation.signs 2 0x65426432))).map Grid.toRows)
private def box35051_3_gram36_run16 : Option (Grid 11) := box35051_3_gram36_run16Rows.map Grid.ofRows
private theorem box35051_3_gram36_run16_eq : (box35051_3_gram36_run8.bind (run row35051Orientation.signs 2 0x65426432)) = box35051_3_gram36_run16 := by decide +kernel

private theorem box35051_3_gram36_run : box35051_3_gram34_right.bind (run row35051Orientation.signs 18 0x654264325432428182909240324042a7a483a263a653a490a39882968695a395a9858593) = box35051_3_gram36_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x654264325432428182909240324042a7a483a263a653a490a39882968695a395a9858593 box35051_3_gram36_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x654264325432428182909240324042a7a483a263 box35051_3_gram36_run8_eq (box35051_3_gram36_run16_eq))

def box35051_3_gram36 : Tree 11 := .close 18 0x654264325432428182909240324042a7a483a263a653a490a39882968695a395a9858593
private theorem box35051_3_gram36_checked : box35051_3_gram36.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box35051_3_gram36_run (by decide +kernel)

def box35051_3_gram34 : Tree 11 := .split 10 0x8490403180434381a051a1938193439150919031 5 9 (-77051858836766) box35051_3_gram35 box35051_3_gram36
private theorem box35051_3_gram34_checked : box35051_3_gram34.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram33_left = true :=
  Tree.checkToFrom_split_eq box35051_3_gram34_run box35051_3_gram34_left_eq box35051_3_gram34_right_eq box35051_3_gram35_checked box35051_3_gram36_checked

private def box35051_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram33_right.bind (run row35051Orientation.signs 8 0x502152802180824052402140823042a78296a4534253869143814081543180318490819361938093a463a263a65380435491439150919031))).map Grid.toRows)
private def box35051_3_gram37_run0 : Option (Grid 11) := box35051_3_gram37_run0Rows.map Grid.ofRows
private theorem box35051_3_gram37_run0_eq : (box35051_3_gram33_right.bind (run row35051Orientation.signs 8 0x502152802180824052402140823042a78296a4534253869143814081543180318490819361938093a463a263a65380435491439150919031)) = box35051_3_gram37_run0 := by decide +kernel

private def box35051_3_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram37_run0.bind (run row35051Orientation.signs 8 0x502152802180824052402140823042a78296a4534253869143814081543180318490819361938093))).map Grid.toRows)
private def box35051_3_gram37_run8 : Option (Grid 11) := box35051_3_gram37_run8Rows.map Grid.ofRows
private theorem box35051_3_gram37_run8_eq : (box35051_3_gram37_run0.bind (run row35051Orientation.signs 8 0x502152802180824052402140823042a78296a4534253869143814081543180318490819361938093)) = box35051_3_gram37_run8 := by decide +kernel

private def box35051_3_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram37_run8.bind (run row35051Orientation.signs 8 0x502152802180824052402140823042a78296a45342538691))).map Grid.toRows)
private def box35051_3_gram37_run16 : Option (Grid 11) := box35051_3_gram37_run16Rows.map Grid.ofRows
private theorem box35051_3_gram37_run16_eq : (box35051_3_gram37_run8.bind (run row35051Orientation.signs 8 0x502152802180824052402140823042a78296a45342538691)) = box35051_3_gram37_run16 := by decide +kernel

private def box35051_3_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram37_run16.bind (run row35051Orientation.signs 4 0x5021528021808240))).map Grid.toRows)
private def box35051_3_gram37_run24 : Option (Grid 11) := box35051_3_gram37_run24Rows.map Grid.ofRows
private theorem box35051_3_gram37_run24_eq : (box35051_3_gram37_run16.bind (run row35051Orientation.signs 4 0x5021528021808240)) = box35051_3_gram37_run24 := by decide +kernel

private theorem box35051_3_gram37_run : box35051_3_gram33_right.bind (run row35051Orientation.signs 28 0x502152802180824052402140823042a78296a4534253869143814081543180318490819361938093a463a263a65380435491439150919031) = box35051_3_gram37_run24 :=
  run_from_eq row35051Orientation.signs 8 20 0x502152802180824052402140823042a78296a4534253869143814081543180318490819361938093a463a263a65380435491439150919031 box35051_3_gram37_run0_eq (run_from_eq row35051Orientation.signs 8 12 0x502152802180824052402140823042a78296a4534253869143814081543180318490819361938093 box35051_3_gram37_run8_eq (run_from_eq row35051Orientation.signs 8 4 0x502152802180824052402140823042a78296a45342538691 box35051_3_gram37_run16_eq (box35051_3_gram37_run24_eq)))

def box35051_3_gram37 : Tree 11 := .close 28 0x502152802180824052402140823042a78296a4534253869143814081543180318490819361938093a463a263a65380435491439150919031
private theorem box35051_3_gram37_checked : box35051_3_gram37.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box35051_3_gram37_run (by decide +kernel)

def box35051_3_gram33 : Tree 11 := .split 7 0xa398a983a398a395a98585939153 1 9 (149846246817029) box35051_3_gram34 box35051_3_gram37
private theorem box35051_3_gram33_checked : box35051_3_gram33.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box35051_3_gram33_run box35051_3_gram33_left_eq box35051_3_gram33_right_eq box35051_3_gram34_checked box35051_3_gram37_checked

private def box35051_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram32_right.bind (run row35051Orientation.signs 8 0x90747062974276429240642060a942a7a296a6539253a49053a9a398a095a983a083a398a395a965a653a398a9858593))).map Grid.toRows)
private def box35051_3_gram38_run0 : Option (Grid 11) := box35051_3_gram38_run0Rows.map Grid.ofRows
private theorem box35051_3_gram38_run0_eq : (box35051_3_gram32_right.bind (run row35051Orientation.signs 8 0x90747062974276429240642060a942a7a296a6539253a49053a9a398a095a983a083a398a395a965a653a398a9858593)) = box35051_3_gram38_run0 := by decide +kernel

private def box35051_3_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram38_run0.bind (run row35051Orientation.signs 8 0x90747062974276429240642060a942a7a296a6539253a49053a9a398a095a983))).map Grid.toRows)
private def box35051_3_gram38_run8 : Option (Grid 11) := box35051_3_gram38_run8Rows.map Grid.ofRows
private theorem box35051_3_gram38_run8_eq : (box35051_3_gram38_run0.bind (run row35051Orientation.signs 8 0x90747062974276429240642060a942a7a296a6539253a49053a9a398a095a983)) = box35051_3_gram38_run8 := by decide +kernel

private def box35051_3_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_3_gram38_run8.bind (run row35051Orientation.signs 8 0x90747062974276429240642060a942a7))).map Grid.toRows)
private def box35051_3_gram38_run16 : Option (Grid 11) := box35051_3_gram38_run16Rows.map Grid.ofRows
private theorem box35051_3_gram38_run16_eq : (box35051_3_gram38_run8.bind (run row35051Orientation.signs 8 0x90747062974276429240642060a942a7)) = box35051_3_gram38_run16 := by decide +kernel

private theorem box35051_3_gram38_run : box35051_3_gram32_right.bind (run row35051Orientation.signs 24 0x90747062974276429240642060a942a7a296a6539253a49053a9a398a095a983a083a398a395a965a653a398a9858593) = box35051_3_gram38_run16 :=
  run_from_eq row35051Orientation.signs 8 16 0x90747062974276429240642060a942a7a296a6539253a49053a9a398a095a983a083a398a395a965a653a398a9858593 box35051_3_gram38_run0_eq (run_from_eq row35051Orientation.signs 8 8 0x90747062974276429240642060a942a7a296a6539253a49053a9a398a095a983 box35051_3_gram38_run8_eq (box35051_3_gram38_run16_eq))

def box35051_3_gram38 : Tree 11 := .close 24 0x90747062974276429240642060a942a7a296a6539253a49053a9a398a095a983a083a398a395a965a653a398a9858593
private theorem box35051_3_gram38_checked : box35051_3_gram38.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box35051_3_gram38_run (by decide +kernel)

def box35051_3_gram32 : Tree 11 := .split 0 0x0 5 9 (-53274791765252) box35051_3_gram33 box35051_3_gram38
private theorem box35051_3_gram32_checked : box35051_3_gram32.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box35051_3_gram32_run box35051_3_gram32_left_eq box35051_3_gram32_right_eq box35051_3_gram33_checked box35051_3_gram38_checked

def box35051_3_gram24 : Tree 11 := .split 1 0x9253 1 9 (110177069083500) box35051_3_gram25 box35051_3_gram32
private theorem box35051_3_gram24_checked : box35051_3_gram24.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box35051_3_gram24_run box35051_3_gram24_left_eq box35051_3_gram24_right_eq box35051_3_gram25_checked box35051_3_gram32_checked

def box35051_3_gram0 : Tree 11 := .split 10 0x5263321021303210213032109184956321303210 5 9 (-100828925908279) box35051_3_gram1 box35051_3_gram24
private theorem box35051_3_gram0_checked : box35051_3_gram0.checkToFrom row35051Orientation.signs (fun _ => false) box35051_3_start = true :=
  Tree.checkToFrom_split_eq box35051_3_gram0_run box35051_3_gram0_left_eq box35051_3_gram0_right_eq box35051_3_gram1_checked box35051_3_gram24_checked

def box35051_3 : CoherenceTree 11 := .box box35051_3_gram0

theorem box35051_3_checked : box35051_3.withAngles row35051Pattern row35051Orientation.signs row35051Cuts
    (fun _ _ => false) (195507329128337, 195937194194333) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35051Pattern) (s := row35051Orientation.signs) (cuts := row35051Cuts)
    (finish := (fun _ _ => false)) (b := (195507329128337, 195937194194333)) (t := box35051_3_gram0)
    box35051_3_start_eq box35051_3_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
