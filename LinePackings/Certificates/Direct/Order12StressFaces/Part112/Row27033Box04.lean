module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27033 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27033_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27033Pattern row27033Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27033_4_start : Option (Grid 12) := box27033_4_startRows.map Grid.ofRows
private theorem box27033_4_start_eq : (some (angleStart row27033Pattern row27033Cuts (205265626766245, 205635062673177))) = box27033_4_start := by decide +kernel

private def box27033_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_start.bind (run row27033Orientation.signs 11 0x21303210549193419041213092b774957195915476b2))).map Grid.toRows)
private def box27033_4_gram0_run0 : Option (Grid 12) := box27033_4_gram0_run0Rows.map Grid.ofRows
private theorem box27033_4_gram0_run0_eq : (box27033_4_start.bind (run row27033Orientation.signs 11 0x21303210549193419041213092b774957195915476b2)) = box27033_4_gram0_run0 := by decide +kernel

private theorem box27033_4_gram0_run : box27033_4_start.bind (run row27033Orientation.signs 11 0x21303210549193419041213092b774957195915476b2) = box27033_4_gram0_run0 :=
  box27033_4_gram0_run0_eq

private def box27033_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram0_run0 0 0 0 7 (111770001300543) false).map Grid.toRows)
private def box27033_4_gram0_left : Option (Grid 12) := box27033_4_gram0_leftRows.map Grid.ofRows
private theorem box27033_4_gram0_left_eq : splitChild? row27033Orientation.signs box27033_4_gram0_run0 0 0 0 7 (111770001300543) false = box27033_4_gram0_left := by decide +kernel

private def box27033_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram0_run0 0 0 0 7 (111770001300543) true).map Grid.toRows)
private def box27033_4_gram0_right : Option (Grid 12) := box27033_4_gram0_rightRows.map Grid.ofRows
private theorem box27033_4_gram0_right_eq : splitChild? row27033Orientation.signs box27033_4_gram0_run0 0 0 0 7 (111770001300543) true = box27033_4_gram0_right := by decide +kernel

private theorem box27033_4_gram1_run : box27033_4_gram0_left.bind (run row27033Orientation.signs 0 0x0) = box27033_4_gram0_left :=
  run_from_zero row27033Orientation.signs 0 box27033_4_gram0_left

private def box27033_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram0_left 0 0 4 7 (-115716335466229) false).map Grid.toRows)
private def box27033_4_gram1_left : Option (Grid 12) := box27033_4_gram1_leftRows.map Grid.ofRows
private theorem box27033_4_gram1_left_eq : splitChild? row27033Orientation.signs box27033_4_gram0_left 0 0 4 7 (-115716335466229) false = box27033_4_gram1_left := by decide +kernel

private def box27033_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram0_left 0 0 4 7 (-115716335466229) true).map Grid.toRows)
private def box27033_4_gram1_right : Option (Grid 12) := box27033_4_gram1_rightRows.map Grid.ofRows
private theorem box27033_4_gram1_right_eq : splitChild? row27033Orientation.signs box27033_4_gram0_left 0 0 4 7 (-115716335466229) true = box27033_4_gram1_right := by decide +kernel

private theorem box27033_4_gram2_run : box27033_4_gram1_left.bind (run row27033Orientation.signs 0 0x0) = box27033_4_gram1_left :=
  run_from_zero row27033Orientation.signs 0 box27033_4_gram1_left

private def box27033_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram1_left 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box27033_4_gram2_left : Option (Grid 12) := box27033_4_gram2_leftRows.map Grid.ofRows
private theorem box27033_4_gram2_left_eq : splitChild? row27033Orientation.signs box27033_4_gram1_left 0 0 0 7 (64837470614226) false = box27033_4_gram2_left := by decide +kernel

private def box27033_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram1_left 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box27033_4_gram2_right : Option (Grid 12) := box27033_4_gram2_rightRows.map Grid.ofRows
private theorem box27033_4_gram2_right_eq : splitChild? row27033Orientation.signs box27033_4_gram1_left 0 0 0 7 (64837470614226) true = box27033_4_gram2_right := by decide +kernel

private def box27033_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram2_left.bind (run row27033Orientation.signs 1 0x4270))).map Grid.toRows)
private def box27033_4_gram3_run0 : Option (Grid 12) := box27033_4_gram3_run0Rows.map Grid.ofRows
private theorem box27033_4_gram3_run0_eq : (box27033_4_gram2_left.bind (run row27033Orientation.signs 1 0x4270)) = box27033_4_gram3_run0 := by decide +kernel

private theorem box27033_4_gram3_run : box27033_4_gram2_left.bind (run row27033Orientation.signs 1 0x4270) = box27033_4_gram3_run0 :=
  box27033_4_gram3_run0_eq

private def box27033_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram3_run0 0 0 4 7 (-160675699069703) false).map Grid.toRows)
private def box27033_4_gram3_left : Option (Grid 12) := box27033_4_gram3_leftRows.map Grid.ofRows
private theorem box27033_4_gram3_left_eq : splitChild? row27033Orientation.signs box27033_4_gram3_run0 0 0 4 7 (-160675699069703) false = box27033_4_gram3_left := by decide +kernel

private def box27033_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram3_run0 0 0 4 7 (-160675699069703) true).map Grid.toRows)
private def box27033_4_gram3_right : Option (Grid 12) := box27033_4_gram3_rightRows.map Grid.ofRows
private theorem box27033_4_gram3_right_eq : splitChild? row27033Orientation.signs box27033_4_gram3_run0 0 0 4 7 (-160675699069703) true = box27033_4_gram3_right := by decide +kernel

private theorem box27033_4_gram4_run : box27033_4_gram3_left.bind (run row27033Orientation.signs 0 0x0) = box27033_4_gram3_left :=
  run_from_zero row27033Orientation.signs 0 box27033_4_gram3_left

private def box27033_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram3_left 0 0 0 7 (41371205271068) false).map Grid.toRows)
private def box27033_4_gram4_left : Option (Grid 12) := box27033_4_gram4_leftRows.map Grid.ofRows
private theorem box27033_4_gram4_left_eq : splitChild? row27033Orientation.signs box27033_4_gram3_left 0 0 0 7 (41371205271068) false = box27033_4_gram4_left := by decide +kernel

private def box27033_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram3_left 0 0 0 7 (41371205271068) true).map Grid.toRows)
private def box27033_4_gram4_right : Option (Grid 12) := box27033_4_gram4_rightRows.map Grid.ofRows
private theorem box27033_4_gram4_right_eq : splitChild? row27033Orientation.signs box27033_4_gram3_left 0 0 0 7 (41371205271068) true = box27033_4_gram4_right := by decide +kernel

private def box27033_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram4_left.bind (run row27033Orientation.signs 24 0x547075405497759676407540507460424297759692766072764060727640607276406072764060727640607242707640))).map Grid.toRows)
private def box27033_4_gram5_run0 : Option (Grid 12) := box27033_4_gram5_run0Rows.map Grid.ofRows
private theorem box27033_4_gram5_run0_eq : (box27033_4_gram4_left.bind (run row27033Orientation.signs 24 0x547075405497759676407540507460424297759692766072764060727640607276406072764060727640607242707640)) = box27033_4_gram5_run0 := by decide +kernel

private theorem box27033_4_gram5_run : box27033_4_gram4_left.bind (run row27033Orientation.signs 24 0x547075405497759676407540507460424297759692766072764060727640607276406072764060727640607242707640) = box27033_4_gram5_run0 :=
  box27033_4_gram5_run0_eq

def box27033_4_gram5 : Tree 12 := .close 24 0x547075405497759676407540507460424297759692766072764060727640607276406072764060727640607242707640
private theorem box27033_4_gram5_checked : box27033_4_gram5.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27033_4_gram5_run (by decide +kernel)

private def box27033_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram4_right.bind (run row27033Orientation.signs 12 0x914091309310907491549076607276406072764090726072))).map Grid.toRows)
private def box27033_4_gram6_run0 : Option (Grid 12) := box27033_4_gram6_run0Rows.map Grid.ofRows
private theorem box27033_4_gram6_run0_eq : (box27033_4_gram4_right.bind (run row27033Orientation.signs 12 0x914091309310907491549076607276406072764090726072)) = box27033_4_gram6_run0 := by decide +kernel

private theorem box27033_4_gram6_run : box27033_4_gram4_right.bind (run row27033Orientation.signs 12 0x914091309310907491549076607276406072764090726072) = box27033_4_gram6_run0 :=
  box27033_4_gram6_run0_eq

def box27033_4_gram6 : Tree 12 := .close 12 0x914091309310907491549076607276406072764090726072
private theorem box27033_4_gram6_checked : box27033_4_gram6.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box27033_4_gram6_run (by decide +kernel)

def box27033_4_gram4 : Tree 12 := .split 0 0x0 0 7 (41371205271068) box27033_4_gram5 box27033_4_gram6
private theorem box27033_4_gram4_checked : box27033_4_gram4.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box27033_4_gram4_run box27033_4_gram4_left_eq box27033_4_gram4_right_eq box27033_4_gram5_checked box27033_4_gram6_checked

private def box27033_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram3_right.bind (run row27033Orientation.signs 7 0x6470764064204297607460727640))).map Grid.toRows)
private def box27033_4_gram7_run0 : Option (Grid 12) := box27033_4_gram7_run0Rows.map Grid.ofRows
private theorem box27033_4_gram7_run0_eq : (box27033_4_gram3_right.bind (run row27033Orientation.signs 7 0x6470764064204297607460727640)) = box27033_4_gram7_run0 := by decide +kernel

private theorem box27033_4_gram7_run : box27033_4_gram3_right.bind (run row27033Orientation.signs 7 0x6470764064204297607460727640) = box27033_4_gram7_run0 :=
  box27033_4_gram7_run0_eq

def box27033_4_gram7 : Tree 12 := .close 7 0x6470764064204297607460727640
private theorem box27033_4_gram7_checked : box27033_4_gram7.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box27033_4_gram7_run (by decide +kernel)

def box27033_4_gram3 : Tree 12 := .split 1 0x4270 4 7 (-160675699069703) box27033_4_gram4 box27033_4_gram7
private theorem box27033_4_gram3_checked : box27033_4_gram3.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box27033_4_gram3_run box27033_4_gram3_left_eq box27033_4_gram3_right_eq box27033_4_gram4_checked box27033_4_gram7_checked

private def box27033_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram2_right.bind (run row27033Orientation.signs 3 0x607273407320))).map Grid.toRows)
private def box27033_4_gram8_run0 : Option (Grid 12) := box27033_4_gram8_run0Rows.map Grid.ofRows
private theorem box27033_4_gram8_run0_eq : (box27033_4_gram2_right.bind (run row27033Orientation.signs 3 0x607273407320)) = box27033_4_gram8_run0 := by decide +kernel

private theorem box27033_4_gram8_run : box27033_4_gram2_right.bind (run row27033Orientation.signs 3 0x607273407320) = box27033_4_gram8_run0 :=
  box27033_4_gram8_run0_eq

private def box27033_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram8_run0 0 0 4 7 (-160675699069703) false).map Grid.toRows)
private def box27033_4_gram8_left : Option (Grid 12) := box27033_4_gram8_leftRows.map Grid.ofRows
private theorem box27033_4_gram8_left_eq : splitChild? row27033Orientation.signs box27033_4_gram8_run0 0 0 4 7 (-160675699069703) false = box27033_4_gram8_left := by decide +kernel

private def box27033_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram8_run0 0 0 4 7 (-160675699069703) true).map Grid.toRows)
private def box27033_4_gram8_right : Option (Grid 12) := box27033_4_gram8_rightRows.map Grid.ofRows
private theorem box27033_4_gram8_right_eq : splitChild? row27033Orientation.signs box27033_4_gram8_run0 0 0 4 7 (-160675699069703) true = box27033_4_gram8_right := by decide +kernel

private def box27033_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram8_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_4_gram9_run0 : Option (Grid 12) := box27033_4_gram9_run0Rows.map Grid.ofRows
private theorem box27033_4_gram9_run0_eq : (box27033_4_gram8_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_4_gram9_run0 := by decide +kernel

private theorem box27033_4_gram9_run : box27033_4_gram8_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_4_gram9_run0 :=
  box27033_4_gram9_run0_eq

private def box27033_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram9_run0 0 0 0 7 (88303735957384) false).map Grid.toRows)
private def box27033_4_gram9_left : Option (Grid 12) := box27033_4_gram9_leftRows.map Grid.ofRows
private theorem box27033_4_gram9_left_eq : splitChild? row27033Orientation.signs box27033_4_gram9_run0 0 0 0 7 (88303735957384) false = box27033_4_gram9_left := by decide +kernel

private def box27033_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram9_run0 0 0 0 7 (88303735957384) true).map Grid.toRows)
private def box27033_4_gram9_right : Option (Grid 12) := box27033_4_gram9_rightRows.map Grid.ofRows
private theorem box27033_4_gram9_right_eq : splitChild? row27033Orientation.signs box27033_4_gram9_run0 0 0 0 7 (88303735957384) true = box27033_4_gram9_right := by decide +kernel

private def box27033_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram9_left.bind (run row27033Orientation.signs 26 0x1073716373b263727642423121607340614021303210429792767394936460722160764063406140213063206072327076407340))).map Grid.toRows)
private def box27033_4_gram10_run0 : Option (Grid 12) := box27033_4_gram10_run0Rows.map Grid.ofRows
private theorem box27033_4_gram10_run0_eq : (box27033_4_gram9_left.bind (run row27033Orientation.signs 26 0x1073716373b263727642423121607340614021303210429792767394936460722160764063406140213063206072327076407340)) = box27033_4_gram10_run0 := by decide +kernel

private theorem box27033_4_gram10_run : box27033_4_gram9_left.bind (run row27033Orientation.signs 26 0x1073716373b263727642423121607340614021303210429792767394936460722160764063406140213063206072327076407340) = box27033_4_gram10_run0 :=
  box27033_4_gram10_run0_eq

def box27033_4_gram10 : Tree 12 := .close 26 0x1073716373b263727642423121607340614021303210429792767394936460722160764063406140213063206072327076407340
private theorem box27033_4_gram10_checked : box27033_4_gram10.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box27033_4_gram10_run (by decide +kernel)

private def box27033_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram9_right.bind (run row27033Orientation.signs 5 0xb072b062907260727320))).map Grid.toRows)
private def box27033_4_gram11_run0 : Option (Grid 12) := box27033_4_gram11_run0Rows.map Grid.ofRows
private theorem box27033_4_gram11_run0_eq : (box27033_4_gram9_right.bind (run row27033Orientation.signs 5 0xb072b062907260727320)) = box27033_4_gram11_run0 := by decide +kernel

private theorem box27033_4_gram11_run : box27033_4_gram9_right.bind (run row27033Orientation.signs 5 0xb072b062907260727320) = box27033_4_gram11_run0 :=
  box27033_4_gram11_run0_eq

private def box27033_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram11_run0 0 0 4 7 (-183155380871440) false).map Grid.toRows)
private def box27033_4_gram11_left : Option (Grid 12) := box27033_4_gram11_leftRows.map Grid.ofRows
private theorem box27033_4_gram11_left_eq : splitChild? row27033Orientation.signs box27033_4_gram11_run0 0 0 4 7 (-183155380871440) false = box27033_4_gram11_left := by decide +kernel

private def box27033_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram11_run0 0 0 4 7 (-183155380871440) true).map Grid.toRows)
private def box27033_4_gram11_right : Option (Grid 12) := box27033_4_gram11_rightRows.map Grid.ofRows
private theorem box27033_4_gram11_right_eq : splitChild? row27033Orientation.signs box27033_4_gram11_run0 0 0 4 7 (-183155380871440) true = box27033_4_gram11_right := by decide +kernel

private def box27033_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram11_left.bind (run row27033Orientation.signs 22 0x90439372907292b19341903132707340213032b7b19491749071934173413270b17071407194917473407140))).map Grid.toRows)
private def box27033_4_gram12_run0 : Option (Grid 12) := box27033_4_gram12_run0Rows.map Grid.ofRows
private theorem box27033_4_gram12_run0_eq : (box27033_4_gram11_left.bind (run row27033Orientation.signs 22 0x90439372907292b19341903132707340213032b7b19491749071934173413270b17071407194917473407140)) = box27033_4_gram12_run0 := by decide +kernel

private theorem box27033_4_gram12_run : box27033_4_gram11_left.bind (run row27033Orientation.signs 22 0x90439372907292b19341903132707340213032b7b19491749071934173413270b17071407194917473407140) = box27033_4_gram12_run0 :=
  box27033_4_gram12_run0_eq

def box27033_4_gram12 : Tree 12 := .close 22 0x90439372907292b19341903132707340213032b7b19491749071934173413270b17071407194917473407140
private theorem box27033_4_gram12_checked : box27033_4_gram12.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box27033_4_gram12_run (by decide +kernel)

private def box27033_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram11_right.bind (run row27033Orientation.signs 4 0x1094917490747140))).map Grid.toRows)
private def box27033_4_gram13_run0 : Option (Grid 12) := box27033_4_gram13_run0Rows.map Grid.ofRows
private theorem box27033_4_gram13_run0_eq : (box27033_4_gram11_right.bind (run row27033Orientation.signs 4 0x1094917490747140)) = box27033_4_gram13_run0 := by decide +kernel

private theorem box27033_4_gram13_run : box27033_4_gram11_right.bind (run row27033Orientation.signs 4 0x1094917490747140) = box27033_4_gram13_run0 :=
  box27033_4_gram13_run0_eq

def box27033_4_gram13 : Tree 12 := .close 4 0x1094917490747140
private theorem box27033_4_gram13_checked : box27033_4_gram13.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box27033_4_gram13_run (by decide +kernel)

def box27033_4_gram11 : Tree 12 := .split 5 0xb072b062907260727320 4 7 (-183155380871440) box27033_4_gram12 box27033_4_gram13
private theorem box27033_4_gram11_checked : box27033_4_gram11.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box27033_4_gram11_run box27033_4_gram11_left_eq box27033_4_gram11_right_eq box27033_4_gram12_checked box27033_4_gram13_checked

def box27033_4_gram9 : Tree 12 := .split 1 0x7194 0 7 (88303735957384) box27033_4_gram10 box27033_4_gram11
private theorem box27033_4_gram9_checked : box27033_4_gram9.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box27033_4_gram9_run box27033_4_gram9_left_eq box27033_4_gram9_right_eq box27033_4_gram10_checked box27033_4_gram11_checked

private def box27033_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram8_right.bind (run row27033Orientation.signs 12 0x763173406340714061407130632060747354607275627640))).map Grid.toRows)
private def box27033_4_gram14_run0 : Option (Grid 12) := box27033_4_gram14_run0Rows.map Grid.ofRows
private theorem box27033_4_gram14_run0_eq : (box27033_4_gram8_right.bind (run row27033Orientation.signs 12 0x763173406340714061407130632060747354607275627640)) = box27033_4_gram14_run0 := by decide +kernel

private theorem box27033_4_gram14_run : box27033_4_gram8_right.bind (run row27033Orientation.signs 12 0x763173406340714061407130632060747354607275627640) = box27033_4_gram14_run0 :=
  box27033_4_gram14_run0_eq

def box27033_4_gram14 : Tree 12 := .close 12 0x763173406340714061407130632060747354607275627640
private theorem box27033_4_gram14_checked : box27033_4_gram14.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box27033_4_gram14_run (by decide +kernel)

def box27033_4_gram8 : Tree 12 := .split 3 0x607273407320 4 7 (-160675699069703) box27033_4_gram9 box27033_4_gram14
private theorem box27033_4_gram8_checked : box27033_4_gram8.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27033_4_gram8_run box27033_4_gram8_left_eq box27033_4_gram8_right_eq box27033_4_gram9_checked box27033_4_gram14_checked

def box27033_4_gram2 : Tree 12 := .split 0 0x0 0 7 (64837470614226) box27033_4_gram3 box27033_4_gram8
private theorem box27033_4_gram2_checked : box27033_4_gram2.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27033_4_gram2_run box27033_4_gram2_left_eq box27033_4_gram2_right_eq box27033_4_gram3_checked box27033_4_gram8_checked

private def box27033_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram1_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640))).map Grid.toRows)
private def box27033_4_gram15_run0 : Option (Grid 12) := box27033_4_gram15_run0Rows.map Grid.ofRows
private theorem box27033_4_gram15_run0_eq : (box27033_4_gram1_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640)) = box27033_4_gram15_run0 := by decide +kernel

private theorem box27033_4_gram15_run : box27033_4_gram1_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640) = box27033_4_gram15_run0 :=
  box27033_4_gram15_run0_eq

def box27033_4_gram15 : Tree 12 := .close 6 0x706460727640607460727640
private theorem box27033_4_gram15_checked : box27033_4_gram15.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27033_4_gram15_run (by decide +kernel)

def box27033_4_gram1 : Tree 12 := .split 0 0x0 4 7 (-115716335466229) box27033_4_gram2 box27033_4_gram15
private theorem box27033_4_gram1_checked : box27033_4_gram1.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27033_4_gram1_run box27033_4_gram1_left_eq box27033_4_gram1_right_eq box27033_4_gram2_checked box27033_4_gram15_checked

private def box27033_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram0_right.bind (run row27033Orientation.signs 9 0x93646340b1406310b072b062614060727320))).map Grid.toRows)
private def box27033_4_gram16_run0 : Option (Grid 12) := box27033_4_gram16_run0Rows.map Grid.ofRows
private theorem box27033_4_gram16_run0_eq : (box27033_4_gram0_right.bind (run row27033Orientation.signs 9 0x93646340b1406310b072b062614060727320)) = box27033_4_gram16_run0 := by decide +kernel

private theorem box27033_4_gram16_run : box27033_4_gram0_right.bind (run row27033Orientation.signs 9 0x93646340b1406310b072b062614060727320) = box27033_4_gram16_run0 :=
  box27033_4_gram16_run0_eq

private def box27033_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram16_run0 0 0 4 7 (-115716335466229) false).map Grid.toRows)
private def box27033_4_gram16_left : Option (Grid 12) := box27033_4_gram16_leftRows.map Grid.ofRows
private theorem box27033_4_gram16_left_eq : splitChild? row27033Orientation.signs box27033_4_gram16_run0 0 0 4 7 (-115716335466229) false = box27033_4_gram16_left := by decide +kernel

private def box27033_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram16_run0 0 0 4 7 (-115716335466229) true).map Grid.toRows)
private def box27033_4_gram16_right : Option (Grid 12) := box27033_4_gram16_rightRows.map Grid.ofRows
private theorem box27033_4_gram16_right_eq : splitChild? row27033Orientation.signs box27033_4_gram16_run0 0 0 4 7 (-115716335466229) true = box27033_4_gram16_right := by decide +kernel

private def box27033_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram16_left.bind (run row27033Orientation.signs 9 0x914393419143934191439341719473649143))).map Grid.toRows)
private def box27033_4_gram17_run0 : Option (Grid 12) := box27033_4_gram17_run0Rows.map Grid.ofRows
private theorem box27033_4_gram17_run0_eq : (box27033_4_gram16_left.bind (run row27033Orientation.signs 9 0x914393419143934191439341719473649143)) = box27033_4_gram17_run0 := by decide +kernel

private theorem box27033_4_gram17_run : box27033_4_gram16_left.bind (run row27033Orientation.signs 9 0x914393419143934191439341719473649143) = box27033_4_gram17_run0 :=
  box27033_4_gram17_run0_eq

private def box27033_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram17_run0 0 0 0 7 (158702531986860) false).map Grid.toRows)
private def box27033_4_gram17_left : Option (Grid 12) := box27033_4_gram17_leftRows.map Grid.ofRows
private theorem box27033_4_gram17_left_eq : splitChild? row27033Orientation.signs box27033_4_gram17_run0 0 0 0 7 (158702531986860) false = box27033_4_gram17_left := by decide +kernel

private def box27033_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram17_run0 0 0 0 7 (158702531986860) true).map Grid.toRows)
private def box27033_4_gram17_right : Option (Grid 12) := box27033_4_gram17_rightRows.map Grid.ofRows
private theorem box27033_4_gram17_right_eq : splitChild? row27033Orientation.signs box27033_4_gram17_run0 0 0 0 7 (158702531986860) true = box27033_4_gram17_right := by decide +kernel

private def box27033_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram17_left.bind (run row27033Orientation.signs 14 0x21303210b194914393412130321091439364216063406140b0726072))).map Grid.toRows)
private def box27033_4_gram18_run0 : Option (Grid 12) := box27033_4_gram18_run0Rows.map Grid.ofRows
private theorem box27033_4_gram18_run0_eq : (box27033_4_gram17_left.bind (run row27033Orientation.signs 14 0x21303210b194914393412130321091439364216063406140b0726072)) = box27033_4_gram18_run0 := by decide +kernel

private theorem box27033_4_gram18_run : box27033_4_gram17_left.bind (run row27033Orientation.signs 14 0x21303210b194914393412130321091439364216063406140b0726072) = box27033_4_gram18_run0 :=
  box27033_4_gram18_run0_eq

private def box27033_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram18_run0 0 0 4 7 (-160675699069703) false).map Grid.toRows)
private def box27033_4_gram18_left : Option (Grid 12) := box27033_4_gram18_leftRows.map Grid.ofRows
private theorem box27033_4_gram18_left_eq : splitChild? row27033Orientation.signs box27033_4_gram18_run0 0 0 4 7 (-160675699069703) false = box27033_4_gram18_left := by decide +kernel

private def box27033_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram18_run0 0 0 4 7 (-160675699069703) true).map Grid.toRows)
private def box27033_4_gram18_right : Option (Grid 12) := box27033_4_gram18_rightRows.map Grid.ofRows
private theorem box27033_4_gram18_right_eq : splitChild? row27033Orientation.signs box27033_4_gram18_run0 0 0 4 7 (-160675699069703) true = box27033_4_gram18_right := by decide +kernel

private def box27033_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram18_left.bind (run row27033Orientation.signs 11 0xb721b13071302130732032b7b3723270732032b77364))).map Grid.toRows)
private def box27033_4_gram19_run0 : Option (Grid 12) := box27033_4_gram19_run0Rows.map Grid.ofRows
private theorem box27033_4_gram19_run0_eq : (box27033_4_gram18_left.bind (run row27033Orientation.signs 11 0xb721b13071302130732032b7b3723270732032b77364)) = box27033_4_gram19_run0 := by decide +kernel

private theorem box27033_4_gram19_run : box27033_4_gram18_left.bind (run row27033Orientation.signs 11 0xb721b13071302130732032b7b3723270732032b77364) = box27033_4_gram19_run0 :=
  box27033_4_gram19_run0_eq

def box27033_4_gram19 : Tree 12 := .close 11 0xb721b13071302130732032b7b3723270732032b77364
private theorem box27033_4_gram19_checked : box27033_4_gram19.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box27033_4_gram19_run (by decide +kernel)

private def box27033_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram18_right.bind (run row27033Orientation.signs 17 0x70627642704242312160764061402130321042b721b7429771b260727640b1407140))).map Grid.toRows)
private def box27033_4_gram20_run0 : Option (Grid 12) := box27033_4_gram20_run0Rows.map Grid.ofRows
private theorem box27033_4_gram20_run0_eq : (box27033_4_gram18_right.bind (run row27033Orientation.signs 17 0x70627642704242312160764061402130321042b721b7429771b260727640b1407140)) = box27033_4_gram20_run0 := by decide +kernel

private theorem box27033_4_gram20_run : box27033_4_gram18_right.bind (run row27033Orientation.signs 17 0x70627642704242312160764061402130321042b721b7429771b260727640b1407140) = box27033_4_gram20_run0 :=
  box27033_4_gram20_run0_eq

def box27033_4_gram20 : Tree 12 := .close 17 0x70627642704242312160764061402130321042b721b7429771b260727640b1407140
private theorem box27033_4_gram20_checked : box27033_4_gram20.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box27033_4_gram20_run (by decide +kernel)

def box27033_4_gram18 : Tree 12 := .split 14 0x21303210b194914393412130321091439364216063406140b0726072 4 7 (-160675699069703) box27033_4_gram19 box27033_4_gram20
private theorem box27033_4_gram18_checked : box27033_4_gram18.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box27033_4_gram18_run box27033_4_gram18_left_eq box27033_4_gram18_right_eq box27033_4_gram19_checked box27033_4_gram20_checked

private def box27033_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram17_right.bind (run row27033Orientation.signs 15 0x721071b2b132b1302130321021b7b194b0839143b3729341327071307320))).map Grid.toRows)
private def box27033_4_gram21_run0 : Option (Grid 12) := box27033_4_gram21_run0Rows.map Grid.ofRows
private theorem box27033_4_gram21_run0_eq : (box27033_4_gram17_right.bind (run row27033Orientation.signs 15 0x721071b2b132b1302130321021b7b194b0839143b3729341327071307320)) = box27033_4_gram21_run0 := by decide +kernel

private theorem box27033_4_gram21_run : box27033_4_gram17_right.bind (run row27033Orientation.signs 15 0x721071b2b132b1302130321021b7b194b0839143b3729341327071307320) = box27033_4_gram21_run0 :=
  box27033_4_gram21_run0_eq

def box27033_4_gram21 : Tree 12 := .close 15 0x721071b2b132b1302130321021b7b194b0839143b3729341327071307320
private theorem box27033_4_gram21_checked : box27033_4_gram21.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box27033_4_gram21_run (by decide +kernel)

def box27033_4_gram17 : Tree 12 := .split 9 0x914393419143934191439341719473649143 0 7 (158702531986860) box27033_4_gram18 box27033_4_gram21
private theorem box27033_4_gram17_checked : box27033_4_gram17.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box27033_4_gram17_run box27033_4_gram17_left_eq box27033_4_gram17_right_eq box27033_4_gram18_checked box27033_4_gram21_checked

private def box27033_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram16_right.bind (run row27033Orientation.signs 6 0x914393419143934142979143))).map Grid.toRows)
private def box27033_4_gram22_run0 : Option (Grid 12) := box27033_4_gram22_run0Rows.map Grid.ofRows
private theorem box27033_4_gram22_run0_eq : (box27033_4_gram16_right.bind (run row27033Orientation.signs 6 0x914393419143934142979143)) = box27033_4_gram22_run0 := by decide +kernel

private theorem box27033_4_gram22_run : box27033_4_gram16_right.bind (run row27033Orientation.signs 6 0x914393419143934142979143) = box27033_4_gram22_run0 :=
  box27033_4_gram22_run0_eq

private def box27033_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram22_run0 0 0 0 7 (158702531986860) false).map Grid.toRows)
private def box27033_4_gram22_left : Option (Grid 12) := box27033_4_gram22_leftRows.map Grid.ofRows
private theorem box27033_4_gram22_left_eq : splitChild? row27033Orientation.signs box27033_4_gram22_run0 0 0 0 7 (158702531986860) false = box27033_4_gram22_left := by decide +kernel

private def box27033_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_4_gram22_run0 0 0 0 7 (158702531986860) true).map Grid.toRows)
private def box27033_4_gram22_right : Option (Grid 12) := box27033_4_gram22_rightRows.map Grid.ofRows
private theorem box27033_4_gram22_right_eq : splitChild? row27033Orientation.signs box27033_4_gram22_run0 0 0 0 7 (158702531986860) true = box27033_4_gram22_right := by decide +kernel

private def box27033_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram22_left.bind (run row27033Orientation.signs 7 0x7065607450645491504164707640))).map Grid.toRows)
private def box27033_4_gram23_run0 : Option (Grid 12) := box27033_4_gram23_run0Rows.map Grid.ofRows
private theorem box27033_4_gram23_run0_eq : (box27033_4_gram22_left.bind (run row27033Orientation.signs 7 0x7065607450645491504164707640)) = box27033_4_gram23_run0 := by decide +kernel

private theorem box27033_4_gram23_run : box27033_4_gram22_left.bind (run row27033Orientation.signs 7 0x7065607450645491504164707640) = box27033_4_gram23_run0 :=
  box27033_4_gram23_run0_eq

def box27033_4_gram23 : Tree 12 := .close 7 0x7065607450645491504164707640
private theorem box27033_4_gram23_checked : box27033_4_gram23.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box27033_4_gram23_run (by decide +kernel)

private def box27033_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_4_gram22_right.bind (run row27033Orientation.signs 16 0x76424231764042302130321021b7b19476539143607293417140213073203210))).map Grid.toRows)
private def box27033_4_gram24_run0 : Option (Grid 12) := box27033_4_gram24_run0Rows.map Grid.ofRows
private theorem box27033_4_gram24_run0_eq : (box27033_4_gram22_right.bind (run row27033Orientation.signs 16 0x76424231764042302130321021b7b19476539143607293417140213073203210)) = box27033_4_gram24_run0 := by decide +kernel

private theorem box27033_4_gram24_run : box27033_4_gram22_right.bind (run row27033Orientation.signs 16 0x76424231764042302130321021b7b19476539143607293417140213073203210) = box27033_4_gram24_run0 :=
  box27033_4_gram24_run0_eq

def box27033_4_gram24 : Tree 12 := .close 16 0x76424231764042302130321021b7b19476539143607293417140213073203210
private theorem box27033_4_gram24_checked : box27033_4_gram24.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box27033_4_gram24_run (by decide +kernel)

def box27033_4_gram22 : Tree 12 := .split 6 0x914393419143934142979143 0 7 (158702531986860) box27033_4_gram23 box27033_4_gram24
private theorem box27033_4_gram22_checked : box27033_4_gram22.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box27033_4_gram22_run box27033_4_gram22_left_eq box27033_4_gram22_right_eq box27033_4_gram23_checked box27033_4_gram24_checked

def box27033_4_gram16 : Tree 12 := .split 9 0x93646340b1406310b072b062614060727320 4 7 (-115716335466229) box27033_4_gram17 box27033_4_gram22
private theorem box27033_4_gram16_checked : box27033_4_gram16.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27033_4_gram16_run box27033_4_gram16_left_eq box27033_4_gram16_right_eq box27033_4_gram17_checked box27033_4_gram22_checked

def box27033_4_gram0 : Tree 12 := .split 11 0x21303210549193419041213092b774957195915476b2 0 7 (111770001300543) box27033_4_gram1 box27033_4_gram16
private theorem box27033_4_gram0_checked : box27033_4_gram0.checkToFrom row27033Orientation.signs (fun _ => false) box27033_4_start = true :=
  Tree.checkToFrom_split_eq box27033_4_gram0_run box27033_4_gram0_left_eq box27033_4_gram0_right_eq box27033_4_gram1_checked box27033_4_gram16_checked

def box27033_4 : CoherenceTree 12 := .box box27033_4_gram0

theorem box27033_4_checked : box27033_4.withAngles row27033Pattern row27033Orientation.signs row27033Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27033Pattern) (s := row27033Orientation.signs) (cuts := row27033Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27033_4_gram0)
    box27033_4_start_eq box27033_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
