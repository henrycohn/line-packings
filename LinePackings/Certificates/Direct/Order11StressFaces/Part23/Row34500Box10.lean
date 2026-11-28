module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34500 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34500_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34500Pattern row34500Cuts (198516384590305, 198946249656300)))).map Grid.toRows)
private def box34500_10_start : Option (Grid 11) := box34500_10_startRows.map Grid.ofRows
private theorem box34500_10_start_eq : (some (angleStart row34500Pattern row34500Cuts (198516384590305, 198946249656300))) = box34500_10_start := by decide +kernel

private def box34500_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_start.bind (run row34500Orientation.signs 8 0x321021303210a1655493509391539043))).map Grid.toRows)
private def box34500_10_gram0_run0 : Option (Grid 11) := box34500_10_gram0_run0Rows.map Grid.ofRows
private theorem box34500_10_gram0_run0_eq : (box34500_10_start.bind (run row34500Orientation.signs 8 0x321021303210a1655493509391539043)) = box34500_10_gram0_run0 := by decide +kernel

private theorem box34500_10_gram0_run : box34500_10_start.bind (run row34500Orientation.signs 8 0x321021303210a1655493509391539043) = box34500_10_gram0_run0 :=
  box34500_10_gram0_run0_eq

private def box34500_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram0_run0 0 0 0 7 (98743659251047) false).map Grid.toRows)
private def box34500_10_gram0_left : Option (Grid 11) := box34500_10_gram0_leftRows.map Grid.ofRows
private theorem box34500_10_gram0_left_eq : splitChild? row34500Orientation.signs box34500_10_gram0_run0 0 0 0 7 (98743659251047) false = box34500_10_gram0_left := by decide +kernel

private def box34500_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram0_run0 0 0 0 7 (98743659251047) true).map Grid.toRows)
private def box34500_10_gram0_right : Option (Grid 11) := box34500_10_gram0_rightRows.map Grid.ofRows
private theorem box34500_10_gram0_right_eq : splitChild? row34500Orientation.signs box34500_10_gram0_run0 0 0 0 7 (98743659251047) true = box34500_10_gram0_right := by decide +kernel

private def box34500_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram0_left.bind (run row34500Orientation.signs 1 0x9072))).map Grid.toRows)
private def box34500_10_gram1_run0 : Option (Grid 11) := box34500_10_gram1_run0Rows.map Grid.ofRows
private theorem box34500_10_gram1_run0_eq : (box34500_10_gram0_left.bind (run row34500Orientation.signs 1 0x9072)) = box34500_10_gram1_run0 := by decide +kernel

private theorem box34500_10_gram1_run : box34500_10_gram0_left.bind (run row34500Orientation.signs 1 0x9072) = box34500_10_gram1_run0 :=
  box34500_10_gram1_run0_eq

private def box34500_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram1_run0 0 0 4 7 (-98743659251047) false).map Grid.toRows)
private def box34500_10_gram1_left : Option (Grid 11) := box34500_10_gram1_leftRows.map Grid.ofRows
private theorem box34500_10_gram1_left_eq : splitChild? row34500Orientation.signs box34500_10_gram1_run0 0 0 4 7 (-98743659251047) false = box34500_10_gram1_left := by decide +kernel

private def box34500_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram1_run0 0 0 4 7 (-98743659251047) true).map Grid.toRows)
private def box34500_10_gram1_right : Option (Grid 11) := box34500_10_gram1_rightRows.map Grid.ofRows
private theorem box34500_10_gram1_right_eq : splitChild? row34500Orientation.signs box34500_10_gram1_run0 0 0 4 7 (-98743659251047) true = box34500_10_gram1_right := by decide +kernel

private def box34500_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram1_left.bind (run row34500Orientation.signs 5 0x70949053507375937340))).map Grid.toRows)
private def box34500_10_gram2_run0 : Option (Grid 11) := box34500_10_gram2_run0Rows.map Grid.ofRows
private theorem box34500_10_gram2_run0_eq : (box34500_10_gram1_left.bind (run row34500Orientation.signs 5 0x70949053507375937340)) = box34500_10_gram2_run0 := by decide +kernel

private theorem box34500_10_gram2_run : box34500_10_gram1_left.bind (run row34500Orientation.signs 5 0x70949053507375937340) = box34500_10_gram2_run0 :=
  box34500_10_gram2_run0_eq

def box34500_10_gram2 : Tree 11 := .close 5 0x70949053507375937340
private theorem box34500_10_gram2_checked : box34500_10_gram2.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box34500_10_gram2_run (by decide +kernel)

private theorem box34500_10_gram3_run : box34500_10_gram1_right.bind (run row34500Orientation.signs 0 0x0) = box34500_10_gram1_right :=
  run_from_zero row34500Orientation.signs 0 box34500_10_gram1_right

private def box34500_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram1_right 0 0 0 7 (48642364048420) false).map Grid.toRows)
private def box34500_10_gram3_left : Option (Grid 11) := box34500_10_gram3_leftRows.map Grid.ofRows
private theorem box34500_10_gram3_left_eq : splitChild? row34500Orientation.signs box34500_10_gram1_right 0 0 0 7 (48642364048420) false = box34500_10_gram3_left := by decide +kernel

private def box34500_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram1_right 0 0 0 7 (48642364048420) true).map Grid.toRows)
private def box34500_10_gram3_right : Option (Grid 11) := box34500_10_gram3_rightRows.map Grid.ofRows
private theorem box34500_10_gram3_right_eq : splitChild? row34500Orientation.signs box34500_10_gram1_right 0 0 0 7 (48642364048420) true = box34500_10_gram3_right := by decide +kernel

private def box34500_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram3_left.bind (run row34500Orientation.signs 8 0x705475935093907370323270734074307320321074902130907232707340))).map Grid.toRows)
private def box34500_10_gram4_run0 : Option (Grid 11) := box34500_10_gram4_run0Rows.map Grid.ofRows
private theorem box34500_10_gram4_run0_eq : (box34500_10_gram3_left.bind (run row34500Orientation.signs 8 0x705475935093907370323270734074307320321074902130907232707340)) = box34500_10_gram4_run0 := by decide +kernel

private def box34500_10_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram4_run0.bind (run row34500Orientation.signs 7 0x7054759350939073703232707340))).map Grid.toRows)
private def box34500_10_gram4_run8 : Option (Grid 11) := box34500_10_gram4_run8Rows.map Grid.ofRows
private theorem box34500_10_gram4_run8_eq : (box34500_10_gram4_run0.bind (run row34500Orientation.signs 7 0x7054759350939073703232707340)) = box34500_10_gram4_run8 := by decide +kernel

private theorem box34500_10_gram4_run : box34500_10_gram3_left.bind (run row34500Orientation.signs 15 0x705475935093907370323270734074307320321074902130907232707340) = box34500_10_gram4_run8 :=
  run_from_eq row34500Orientation.signs 8 7 0x705475935093907370323270734074307320321074902130907232707340 box34500_10_gram4_run0_eq (box34500_10_gram4_run8_eq)

def box34500_10_gram4 : Tree 11 := .close 15 0x705475935093907370323270734074307320321074902130907232707340
private theorem box34500_10_gram4_checked : box34500_10_gram4.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box34500_10_gram4_run (by decide +kernel)

private def box34500_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram3_right.bind (run row34500Orientation.signs 5 0x32102130327073407130))).map Grid.toRows)
private def box34500_10_gram5_run0 : Option (Grid 11) := box34500_10_gram5_run0Rows.map Grid.ofRows
private theorem box34500_10_gram5_run0_eq : (box34500_10_gram3_right.bind (run row34500Orientation.signs 5 0x32102130327073407130)) = box34500_10_gram5_run0 := by decide +kernel

private theorem box34500_10_gram5_run : box34500_10_gram3_right.bind (run row34500Orientation.signs 5 0x32102130327073407130) = box34500_10_gram5_run0 :=
  box34500_10_gram5_run0_eq

private def box34500_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram5_run0 0 0 4 7 (-48642364048421) false).map Grid.toRows)
private def box34500_10_gram5_left : Option (Grid 11) := box34500_10_gram5_leftRows.map Grid.ofRows
private theorem box34500_10_gram5_left_eq : splitChild? row34500Orientation.signs box34500_10_gram5_run0 0 0 4 7 (-48642364048421) false = box34500_10_gram5_left := by decide +kernel

private def box34500_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram5_run0 0 0 4 7 (-48642364048421) true).map Grid.toRows)
private def box34500_10_gram5_right : Option (Grid 11) := box34500_10_gram5_rightRows.map Grid.ofRows
private theorem box34500_10_gram5_right_eq : splitChild? row34500Orientation.signs box34500_10_gram5_run0 0 0 4 7 (-48642364048421) true = box34500_10_gram5_right := by decide +kernel

private def box34500_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram5_left.bind (run row34500Orientation.signs 6 0x704174107194709490747140))).map Grid.toRows)
private def box34500_10_gram6_run0 : Option (Grid 11) := box34500_10_gram6_run0Rows.map Grid.ofRows
private theorem box34500_10_gram6_run0_eq : (box34500_10_gram5_left.bind (run row34500Orientation.signs 6 0x704174107194709490747140)) = box34500_10_gram6_run0 := by decide +kernel

private theorem box34500_10_gram6_run : box34500_10_gram5_left.bind (run row34500Orientation.signs 6 0x704174107194709490747140) = box34500_10_gram6_run0 :=
  box34500_10_gram6_run0_eq

def box34500_10_gram6 : Tree 11 := .close 6 0x704174107194709490747140
private theorem box34500_10_gram6_checked : box34500_10_gram6.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box34500_10_gram6_run (by decide +kernel)

private def box34500_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram5_right.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a26121806140823032105297a1957195a98560748593529380939283814390727541762160218490749098707540934091405430923082309130213052103210509380439072827184702130927480734270327073407140))).map Grid.toRows)
private def box34500_10_gram7_run0 : Option (Grid 11) := box34500_10_gram7_run0Rows.map Grid.ofRows
private theorem box34500_10_gram7_run0_eq : (box34500_10_gram5_right.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a26121806140823032105297a1957195a98560748593529380939283814390727541762160218490749098707540934091405430923082309130213052103210509380439072827184702130927480734270327073407140)) = box34500_10_gram7_run0 := by decide +kernel

private def box34500_10_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram7_run0.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a26121806140823032105297a1957195a985607485935293809392838143907275417621602184907490987075409340914054309230823091302130521032105093804390728271))).map Grid.toRows)
private def box34500_10_gram7_run8 : Option (Grid 11) := box34500_10_gram7_run8Rows.map Grid.ofRows
private theorem box34500_10_gram7_run8_eq : (box34500_10_gram7_run0.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a26121806140823032105297a1957195a985607485935293809392838143907275417621602184907490987075409340914054309230823091302130521032105093804390728271)) = box34500_10_gram7_run8 := by decide +kernel

private def box34500_10_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram7_run8.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a26121806140823032105297a1957195a9856074859352938093928381439072754176216021849074909870754093409140543092308230))).map Grid.toRows)
private def box34500_10_gram7_run16 : Option (Grid 11) := box34500_10_gram7_run16Rows.map Grid.ofRows
private theorem box34500_10_gram7_run16_eq : (box34500_10_gram7_run8.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a26121806140823032105297a1957195a9856074859352938093928381439072754176216021849074909870754093409140543092308230)) = box34500_10_gram7_run16 := by decide +kernel

private def box34500_10_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram7_run16.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a26121806140823032105297a1957195a98560748593529380939283814390727541762160218490))).map Grid.toRows)
private def box34500_10_gram7_run24 : Option (Grid 11) := box34500_10_gram7_run24Rows.map Grid.ofRows
private theorem box34500_10_gram7_run24_eq : (box34500_10_gram7_run16.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a26121806140823032105297a1957195a98560748593529380939283814390727541762160218490)) = box34500_10_gram7_run24 := by decide +kernel

private def box34500_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram7_run24.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a26121806140823032105297a1957195a985607485935293))).map Grid.toRows)
private def box34500_10_gram7_run32 : Option (Grid 11) := box34500_10_gram7_run32Rows.map Grid.ofRows
private theorem box34500_10_gram7_run32_eq : (box34500_10_gram7_run24.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a26121806140823032105297a1957195a985607485935293)) = box34500_10_gram7_run32 := by decide +kernel

private def box34500_10_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram7_run32.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a261218061408230))).map Grid.toRows)
private def box34500_10_gram7_run40 : Option (Grid 11) := box34500_10_gram7_run40Rows.map Grid.ofRows
private theorem box34500_10_gram7_run40_eq : (box34500_10_gram7_run32.bind (run row34500Orientation.signs 8 0x218381a2a152a2818271a261218061408230)) = box34500_10_gram7_run40 := by decide +kernel

private def box34500_10_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram7_run40.bind (run row34500Orientation.signs 1 0x2183))).map Grid.toRows)
private def box34500_10_gram7_run48 : Option (Grid 11) := box34500_10_gram7_run48Rows.map Grid.ofRows
private theorem box34500_10_gram7_run48_eq : (box34500_10_gram7_run40.bind (run row34500Orientation.signs 1 0x2183)) = box34500_10_gram7_run48 := by decide +kernel

private theorem box34500_10_gram7_run : box34500_10_gram5_right.bind (run row34500Orientation.signs 49 0x218381a2a152a2818271a26121806140823032105297a1957195a98560748593529380939283814390727541762160218490749098707540934091405430923082309130213052103210509380439072827184702130927480734270327073407140) = box34500_10_gram7_run48 :=
  run_from_eq row34500Orientation.signs 8 41 0x218381a2a152a2818271a26121806140823032105297a1957195a98560748593529380939283814390727541762160218490749098707540934091405430923082309130213052103210509380439072827184702130927480734270327073407140 box34500_10_gram7_run0_eq (run_from_eq row34500Orientation.signs 8 33 0x218381a2a152a2818271a26121806140823032105297a1957195a985607485935293809392838143907275417621602184907490987075409340914054309230823091302130521032105093804390728271 box34500_10_gram7_run8_eq (run_from_eq row34500Orientation.signs 8 25 0x218381a2a152a2818271a26121806140823032105297a1957195a9856074859352938093928381439072754176216021849074909870754093409140543092308230 box34500_10_gram7_run16_eq (run_from_eq row34500Orientation.signs 8 17 0x218381a2a152a2818271a26121806140823032105297a1957195a98560748593529380939283814390727541762160218490 box34500_10_gram7_run24_eq (run_from_eq row34500Orientation.signs 8 9 0x218381a2a152a2818271a26121806140823032105297a1957195a985607485935293 box34500_10_gram7_run32_eq (run_from_eq row34500Orientation.signs 8 1 0x218381a2a152a2818271a261218061408230 box34500_10_gram7_run40_eq (box34500_10_gram7_run48_eq))))))

def box34500_10_gram7 : Tree 11 := .close 49 0x218381a2a152a2818271a26121806140823032105297a1957195a98560748593529380939283814390727541762160218490749098707540934091405430923082309130213052103210509380439072827184702130927480734270327073407140
private theorem box34500_10_gram7_checked : box34500_10_gram7.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box34500_10_gram7_run (by decide +kernel)

def box34500_10_gram5 : Tree 11 := .split 5 0x32102130327073407130 4 7 (-48642364048421) box34500_10_gram6 box34500_10_gram7
private theorem box34500_10_gram5_checked : box34500_10_gram5.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box34500_10_gram5_run box34500_10_gram5_left_eq box34500_10_gram5_right_eq box34500_10_gram6_checked box34500_10_gram7_checked

def box34500_10_gram3 : Tree 11 := .split 0 0x0 0 7 (48642364048420) box34500_10_gram4 box34500_10_gram5
private theorem box34500_10_gram3_checked : box34500_10_gram3.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box34500_10_gram3_run box34500_10_gram3_left_eq box34500_10_gram3_right_eq box34500_10_gram4_checked box34500_10_gram5_checked

def box34500_10_gram1 : Tree 11 := .split 1 0x9072 4 7 (-98743659251047) box34500_10_gram2 box34500_10_gram3
private theorem box34500_10_gram1_checked : box34500_10_gram1.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box34500_10_gram1_run box34500_10_gram1_left_eq box34500_10_gram1_right_eq box34500_10_gram2_checked box34500_10_gram3_checked

private theorem box34500_10_gram8_run : box34500_10_gram0_right.bind (run row34500Orientation.signs 0 0x0) = box34500_10_gram0_right :=
  run_from_zero row34500Orientation.signs 0 box34500_10_gram0_right

private def box34500_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram0_right 0 0 4 7 (-98743659251047) false).map Grid.toRows)
private def box34500_10_gram8_left : Option (Grid 11) := box34500_10_gram8_leftRows.map Grid.ofRows
private theorem box34500_10_gram8_left_eq : splitChild? row34500Orientation.signs box34500_10_gram0_right 0 0 4 7 (-98743659251047) false = box34500_10_gram8_left := by decide +kernel

private def box34500_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram0_right 0 0 4 7 (-98743659251047) true).map Grid.toRows)
private def box34500_10_gram8_right : Option (Grid 11) := box34500_10_gram8_rightRows.map Grid.ofRows
private theorem box34500_10_gram8_right_eq : splitChild? row34500Orientation.signs box34500_10_gram0_right 0 0 4 7 (-98743659251047) true = box34500_10_gram8_right := by decide +kernel

private theorem box34500_10_gram9_run : box34500_10_gram8_left.bind (run row34500Orientation.signs 0 0x0) = box34500_10_gram8_left :=
  run_from_zero row34500Orientation.signs 0 box34500_10_gram8_left

private def box34500_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram8_left 0 0 0 7 (148844954453673) false).map Grid.toRows)
private def box34500_10_gram9_left : Option (Grid 11) := box34500_10_gram9_leftRows.map Grid.ofRows
private theorem box34500_10_gram9_left_eq : splitChild? row34500Orientation.signs box34500_10_gram8_left 0 0 0 7 (148844954453673) false = box34500_10_gram9_left := by decide +kernel

private def box34500_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram8_left 0 0 0 7 (148844954453673) true).map Grid.toRows)
private def box34500_10_gram9_right : Option (Grid 11) := box34500_10_gram9_rightRows.map Grid.ofRows
private theorem box34500_10_gram9_right_eq : splitChild? row34500Orientation.signs box34500_10_gram8_left 0 0 0 7 (148844954453673) true = box34500_10_gram9_right := by decide +kernel

private def box34500_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram9_left.bind (run row34500Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box34500_10_gram10_run0 : Option (Grid 11) := box34500_10_gram10_run0Rows.map Grid.ofRows
private theorem box34500_10_gram10_run0_eq : (box34500_10_gram9_left.bind (run row34500Orientation.signs 2 0x71307340)) = box34500_10_gram10_run0 := by decide +kernel

private theorem box34500_10_gram10_run : box34500_10_gram9_left.bind (run row34500Orientation.signs 2 0x71307340) = box34500_10_gram10_run0 :=
  box34500_10_gram10_run0_eq

private def box34500_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram10_run0 0 0 4 7 (-148844954453674) false).map Grid.toRows)
private def box34500_10_gram10_left : Option (Grid 11) := box34500_10_gram10_leftRows.map Grid.ofRows
private theorem box34500_10_gram10_left_eq : splitChild? row34500Orientation.signs box34500_10_gram10_run0 0 0 4 7 (-148844954453674) false = box34500_10_gram10_left := by decide +kernel

private def box34500_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram10_run0 0 0 4 7 (-148844954453674) true).map Grid.toRows)
private def box34500_10_gram10_right : Option (Grid 11) := box34500_10_gram10_rightRows.map Grid.ofRows
private theorem box34500_10_gram10_right_eq : splitChild? row34500Orientation.signs box34500_10_gram10_run0 0 0 4 7 (-148844954453674) true = box34500_10_gram10_right := by decide +kernel

private def box34500_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram10_left.bind (run row34500Orientation.signs 8 0x86a18640a195a97584758064759360727681867185417690749073509640864091405410918790879875507360728471854180415041549771a58475769475937340))).map Grid.toRows)
private def box34500_10_gram11_run0 : Option (Grid 11) := box34500_10_gram11_run0Rows.map Grid.ofRows
private theorem box34500_10_gram11_run0_eq : (box34500_10_gram10_left.bind (run row34500Orientation.signs 8 0x86a18640a195a97584758064759360727681867185417690749073509640864091405410918790879875507360728471854180415041549771a58475769475937340)) = box34500_10_gram11_run0 := by decide +kernel

private def box34500_10_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram11_run0.bind (run row34500Orientation.signs 8 0x86a18640a195a975847580647593607276818671854176907490735096408640914054109187908798755073607284718541))).map Grid.toRows)
private def box34500_10_gram11_run8 : Option (Grid 11) := box34500_10_gram11_run8Rows.map Grid.ofRows
private theorem box34500_10_gram11_run8_eq : (box34500_10_gram11_run0.bind (run row34500Orientation.signs 8 0x86a18640a195a975847580647593607276818671854176907490735096408640914054109187908798755073607284718541)) = box34500_10_gram11_run8 := by decide +kernel

private def box34500_10_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram11_run8.bind (run row34500Orientation.signs 8 0x86a18640a195a9758475806475936072768186718541769074907350964086409140))).map Grid.toRows)
private def box34500_10_gram11_run16 : Option (Grid 11) := box34500_10_gram11_run16Rows.map Grid.ofRows
private theorem box34500_10_gram11_run16_eq : (box34500_10_gram11_run8.bind (run row34500Orientation.signs 8 0x86a18640a195a9758475806475936072768186718541769074907350964086409140)) = box34500_10_gram11_run16 := by decide +kernel

private def box34500_10_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram11_run16.bind (run row34500Orientation.signs 8 0x86a18640a195a97584758064759360727681))).map Grid.toRows)
private def box34500_10_gram11_run24 : Option (Grid 11) := box34500_10_gram11_run24Rows.map Grid.ofRows
private theorem box34500_10_gram11_run24_eq : (box34500_10_gram11_run16.bind (run row34500Orientation.signs 8 0x86a18640a195a97584758064759360727681)) = box34500_10_gram11_run24 := by decide +kernel

private def box34500_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram11_run24.bind (run row34500Orientation.signs 1 0x86a1))).map Grid.toRows)
private def box34500_10_gram11_run32 : Option (Grid 11) := box34500_10_gram11_run32Rows.map Grid.ofRows
private theorem box34500_10_gram11_run32_eq : (box34500_10_gram11_run24.bind (run row34500Orientation.signs 1 0x86a1)) = box34500_10_gram11_run32 := by decide +kernel

private theorem box34500_10_gram11_run : box34500_10_gram10_left.bind (run row34500Orientation.signs 33 0x86a18640a195a97584758064759360727681867185417690749073509640864091405410918790879875507360728471854180415041549771a58475769475937340) = box34500_10_gram11_run32 :=
  run_from_eq row34500Orientation.signs 8 25 0x86a18640a195a97584758064759360727681867185417690749073509640864091405410918790879875507360728471854180415041549771a58475769475937340 box34500_10_gram11_run0_eq (run_from_eq row34500Orientation.signs 8 17 0x86a18640a195a975847580647593607276818671854176907490735096408640914054109187908798755073607284718541 box34500_10_gram11_run8_eq (run_from_eq row34500Orientation.signs 8 9 0x86a18640a195a9758475806475936072768186718541769074907350964086409140 box34500_10_gram11_run16_eq (run_from_eq row34500Orientation.signs 8 1 0x86a18640a195a97584758064759360727681 box34500_10_gram11_run24_eq (box34500_10_gram11_run32_eq))))

def box34500_10_gram11 : Tree 11 := .close 33 0x86a18640a195a97584758064759360727681867185417690749073509640864091405410918790879875507360728471854180415041549771a58475769475937340
private theorem box34500_10_gram11_checked : box34500_10_gram11.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box34500_10_gram11_run (by decide +kernel)

private def box34500_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram10_right.bind (run row34500Orientation.signs 8 0x709490749054504354717593759471947140))).map Grid.toRows)
private def box34500_10_gram12_run0 : Option (Grid 11) := box34500_10_gram12_run0Rows.map Grid.ofRows
private theorem box34500_10_gram12_run0_eq : (box34500_10_gram10_right.bind (run row34500Orientation.signs 8 0x709490749054504354717593759471947140)) = box34500_10_gram12_run0 := by decide +kernel

private def box34500_10_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram12_run0.bind (run row34500Orientation.signs 1 0x7094))).map Grid.toRows)
private def box34500_10_gram12_run8 : Option (Grid 11) := box34500_10_gram12_run8Rows.map Grid.ofRows
private theorem box34500_10_gram12_run8_eq : (box34500_10_gram12_run0.bind (run row34500Orientation.signs 1 0x7094)) = box34500_10_gram12_run8 := by decide +kernel

private theorem box34500_10_gram12_run : box34500_10_gram10_right.bind (run row34500Orientation.signs 9 0x709490749054504354717593759471947140) = box34500_10_gram12_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x709490749054504354717593759471947140 box34500_10_gram12_run0_eq (box34500_10_gram12_run8_eq)

def box34500_10_gram12 : Tree 11 := .close 9 0x709490749054504354717593759471947140
private theorem box34500_10_gram12_checked : box34500_10_gram12.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box34500_10_gram12_run (by decide +kernel)

def box34500_10_gram10 : Tree 11 := .split 2 0x71307340 4 7 (-148844954453674) box34500_10_gram11 box34500_10_gram12
private theorem box34500_10_gram10_checked : box34500_10_gram10.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box34500_10_gram10_run box34500_10_gram10_left_eq box34500_10_gram10_right_eq box34500_10_gram11_checked box34500_10_gram12_checked

private def box34500_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram9_right.bind (run row34500Orientation.signs 2 0x73407320))).map Grid.toRows)
private def box34500_10_gram13_run0 : Option (Grid 11) := box34500_10_gram13_run0Rows.map Grid.ofRows
private theorem box34500_10_gram13_run0_eq : (box34500_10_gram9_right.bind (run row34500Orientation.signs 2 0x73407320)) = box34500_10_gram13_run0 := by decide +kernel

private theorem box34500_10_gram13_run : box34500_10_gram9_right.bind (run row34500Orientation.signs 2 0x73407320) = box34500_10_gram13_run0 :=
  box34500_10_gram13_run0_eq

private def box34500_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram13_run0 0 0 4 7 (-148844954453674) false).map Grid.toRows)
private def box34500_10_gram13_left : Option (Grid 11) := box34500_10_gram13_leftRows.map Grid.ofRows
private theorem box34500_10_gram13_left_eq : splitChild? row34500Orientation.signs box34500_10_gram13_run0 0 0 4 7 (-148844954453674) false = box34500_10_gram13_left := by decide +kernel

private def box34500_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram13_run0 0 0 4 7 (-148844954453674) true).map Grid.toRows)
private def box34500_10_gram13_right : Option (Grid 11) := box34500_10_gram13_rightRows.map Grid.ofRows
private theorem box34500_10_gram13_right_eq : splitChild? row34500Orientation.signs box34500_10_gram13_run0 0 0 4 7 (-148844954453674) true = box34500_10_gram13_right := by decide +kernel

private def box34500_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram13_left.bind (run row34500Orientation.signs 8 0x86a186408497a175718480646072983286a1a78176212130321084972196a195718492739832913284718271964021303210908721967194927398329132827161402130321021967194718492739132847132909640719460729062913261407620927392536072762052736072213076205287a9757593607282703270769473948074))).map Grid.toRows)
private def box34500_10_gram14_run0 : Option (Grid 11) := box34500_10_gram14_run0Rows.map Grid.ofRows
private theorem box34500_10_gram14_run0_eq : (box34500_10_gram13_left.bind (run row34500Orientation.signs 8 0x86a186408497a175718480646072983286a1a78176212130321084972196a195718492739832913284718271964021303210908721967194927398329132827161402130321021967194718492739132847132909640719460729062913261407620927392536072762052736072213076205287a9757593607282703270769473948074)) = box34500_10_gram14_run0 := by decide +kernel

private def box34500_10_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram14_run0.bind (run row34500Orientation.signs 8 0x86a186408497a175718480646072983286a1a78176212130321084972196a195718492739832913284718271964021303210908721967194927398329132827161402130321021967194718492739132847132909640719460729062913261407620927392536072762052736072213076205287))).map Grid.toRows)
private def box34500_10_gram14_run8 : Option (Grid 11) := box34500_10_gram14_run8Rows.map Grid.ofRows
private theorem box34500_10_gram14_run8_eq : (box34500_10_gram14_run0.bind (run row34500Orientation.signs 8 0x86a186408497a175718480646072983286a1a78176212130321084972196a195718492739832913284718271964021303210908721967194927398329132827161402130321021967194718492739132847132909640719460729062913261407620927392536072762052736072213076205287)) = box34500_10_gram14_run8 := by decide +kernel

private def box34500_10_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram14_run8.bind (run row34500Orientation.signs 8 0x86a186408497a175718480646072983286a1a78176212130321084972196a1957184927398329132847182719640213032109087219671949273983291328271614021303210219671947184927391328471329096407194607290629132614076209273))).map Grid.toRows)
private def box34500_10_gram14_run16 : Option (Grid 11) := box34500_10_gram14_run16Rows.map Grid.ofRows
private theorem box34500_10_gram14_run16_eq : (box34500_10_gram14_run8.bind (run row34500Orientation.signs 8 0x86a186408497a175718480646072983286a1a78176212130321084972196a1957184927398329132847182719640213032109087219671949273983291328271614021303210219671947184927391328471329096407194607290629132614076209273)) = box34500_10_gram14_run16 := by decide +kernel

private def box34500_10_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram14_run16.bind (run row34500Orientation.signs 8 0x86a186408497a175718480646072983286a1a78176212130321084972196a19571849273983291328471827196402130321090872196719492739832913282716140213032102196719471849273913284713290))).map Grid.toRows)
private def box34500_10_gram14_run24 : Option (Grid 11) := box34500_10_gram14_run24Rows.map Grid.ofRows
private theorem box34500_10_gram14_run24_eq : (box34500_10_gram14_run16.bind (run row34500Orientation.signs 8 0x86a186408497a175718480646072983286a1a78176212130321084972196a19571849273983291328471827196402130321090872196719492739832913282716140213032102196719471849273913284713290)) = box34500_10_gram14_run24 := by decide +kernel

private def box34500_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram14_run24.bind (run row34500Orientation.signs 8 0x86a186408497a175718480646072983286a1a78176212130321084972196a195718492739832913284718271964021303210908721967194927398329132827161402130))).map Grid.toRows)
private def box34500_10_gram14_run32 : Option (Grid 11) := box34500_10_gram14_run32Rows.map Grid.ofRows
private theorem box34500_10_gram14_run32_eq : (box34500_10_gram14_run24.bind (run row34500Orientation.signs 8 0x86a186408497a175718480646072983286a1a78176212130321084972196a195718492739832913284718271964021303210908721967194927398329132827161402130)) = box34500_10_gram14_run32 := by decide +kernel

private def box34500_10_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram14_run32.bind (run row34500Orientation.signs 8 0x86a186408497a175718480646072983286a1a78176212130321084972196a1957184927398329132847182719640213032109087))).map Grid.toRows)
private def box34500_10_gram14_run40 : Option (Grid 11) := box34500_10_gram14_run40Rows.map Grid.ofRows
private theorem box34500_10_gram14_run40_eq : (box34500_10_gram14_run32.bind (run row34500Orientation.signs 8 0x86a186408497a175718480646072983286a1a78176212130321084972196a1957184927398329132847182719640213032109087)) = box34500_10_gram14_run40 := by decide +kernel

private def box34500_10_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram14_run40.bind (run row34500Orientation.signs 8 0x86a186408497a175718480646072983286a1a78176212130321084972196a19571849273))).map Grid.toRows)
private def box34500_10_gram14_run48 : Option (Grid 11) := box34500_10_gram14_run48Rows.map Grid.ofRows
private theorem box34500_10_gram14_run48_eq : (box34500_10_gram14_run40.bind (run row34500Orientation.signs 8 0x86a186408497a175718480646072983286a1a78176212130321084972196a19571849273)) = box34500_10_gram14_run48 := by decide +kernel

private def box34500_10_gram14_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram14_run48.bind (run row34500Orientation.signs 8 0x86a186408497a175718480646072983286a1a781))).map Grid.toRows)
private def box34500_10_gram14_run56 : Option (Grid 11) := box34500_10_gram14_run56Rows.map Grid.ofRows
private theorem box34500_10_gram14_run56_eq : (box34500_10_gram14_run48.bind (run row34500Orientation.signs 8 0x86a186408497a175718480646072983286a1a781)) = box34500_10_gram14_run56 := by decide +kernel

private def box34500_10_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram14_run56.bind (run row34500Orientation.signs 2 0x86a18640))).map Grid.toRows)
private def box34500_10_gram14_run64 : Option (Grid 11) := box34500_10_gram14_run64Rows.map Grid.ofRows
private theorem box34500_10_gram14_run64_eq : (box34500_10_gram14_run56.bind (run row34500Orientation.signs 2 0x86a18640)) = box34500_10_gram14_run64 := by decide +kernel

private theorem box34500_10_gram14_run : box34500_10_gram13_left.bind (run row34500Orientation.signs 66 0x86a186408497a175718480646072983286a1a78176212130321084972196a195718492739832913284718271964021303210908721967194927398329132827161402130321021967194718492739132847132909640719460729062913261407620927392536072762052736072213076205287a9757593607282703270769473948074) = box34500_10_gram14_run64 :=
  run_from_eq row34500Orientation.signs 8 58 0x86a186408497a175718480646072983286a1a78176212130321084972196a195718492739832913284718271964021303210908721967194927398329132827161402130321021967194718492739132847132909640719460729062913261407620927392536072762052736072213076205287a9757593607282703270769473948074 box34500_10_gram14_run0_eq (run_from_eq row34500Orientation.signs 8 50 0x86a186408497a175718480646072983286a1a78176212130321084972196a195718492739832913284718271964021303210908721967194927398329132827161402130321021967194718492739132847132909640719460729062913261407620927392536072762052736072213076205287 box34500_10_gram14_run8_eq (run_from_eq row34500Orientation.signs 8 42 0x86a186408497a175718480646072983286a1a78176212130321084972196a1957184927398329132847182719640213032109087219671949273983291328271614021303210219671947184927391328471329096407194607290629132614076209273 box34500_10_gram14_run16_eq (run_from_eq row34500Orientation.signs 8 34 0x86a186408497a175718480646072983286a1a78176212130321084972196a19571849273983291328471827196402130321090872196719492739832913282716140213032102196719471849273913284713290 box34500_10_gram14_run24_eq (run_from_eq row34500Orientation.signs 8 26 0x86a186408497a175718480646072983286a1a78176212130321084972196a195718492739832913284718271964021303210908721967194927398329132827161402130 box34500_10_gram14_run32_eq (run_from_eq row34500Orientation.signs 8 18 0x86a186408497a175718480646072983286a1a78176212130321084972196a1957184927398329132847182719640213032109087 box34500_10_gram14_run40_eq (run_from_eq row34500Orientation.signs 8 10 0x86a186408497a175718480646072983286a1a78176212130321084972196a19571849273 box34500_10_gram14_run48_eq (run_from_eq row34500Orientation.signs 8 2 0x86a186408497a175718480646072983286a1a781 box34500_10_gram14_run56_eq (box34500_10_gram14_run64_eq))))))))

def box34500_10_gram14 : Tree 11 := .close 66 0x86a186408497a175718480646072983286a1a78176212130321084972196a195718492739832913284718271964021303210908721967194927398329132827161402130321021967194718492739132847132909640719460729062913261407620927392536072762052736072213076205287a9757593607282703270769473948074
private theorem box34500_10_gram14_checked : box34500_10_gram14.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box34500_10_gram14_run (by decide +kernel)

private def box34500_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram13_right.bind (run row34500Orientation.signs 1 0x7594))).map Grid.toRows)
private def box34500_10_gram15_run0 : Option (Grid 11) := box34500_10_gram15_run0Rows.map Grid.ofRows
private theorem box34500_10_gram15_run0_eq : (box34500_10_gram13_right.bind (run row34500Orientation.signs 1 0x7594)) = box34500_10_gram15_run0 := by decide +kernel

private theorem box34500_10_gram15_run : box34500_10_gram13_right.bind (run row34500Orientation.signs 1 0x7594) = box34500_10_gram15_run0 :=
  box34500_10_gram15_run0_eq

private def box34500_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram15_run0 0 0 0 7 (173895602054986) false).map Grid.toRows)
private def box34500_10_gram15_left : Option (Grid 11) := box34500_10_gram15_leftRows.map Grid.ofRows
private theorem box34500_10_gram15_left_eq : splitChild? row34500Orientation.signs box34500_10_gram15_run0 0 0 0 7 (173895602054986) false = box34500_10_gram15_left := by decide +kernel

private def box34500_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram15_run0 0 0 0 7 (173895602054986) true).map Grid.toRows)
private def box34500_10_gram15_right : Option (Grid 11) := box34500_10_gram15_rightRows.map Grid.ofRows
private theorem box34500_10_gram15_right_eq : splitChild? row34500Orientation.signs box34500_10_gram15_run0 0 0 0 7 (173895602054986) true = box34500_10_gram15_right := by decide +kernel

private def box34500_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram15_left.bind (run row34500Orientation.signs 8 0x746276a1a7817621a1757194a781918771949187a165983265718271719491329253527352878571827021307593764242703270734071407130))).map Grid.toRows)
private def box34500_10_gram16_run0 : Option (Grid 11) := box34500_10_gram16_run0Rows.map Grid.ofRows
private theorem box34500_10_gram16_run0_eq : (box34500_10_gram15_left.bind (run row34500Orientation.signs 8 0x746276a1a7817621a1757194a781918771949187a165983265718271719491329253527352878571827021307593764242703270734071407130)) = box34500_10_gram16_run0 := by decide +kernel

private def box34500_10_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram16_run0.bind (run row34500Orientation.signs 8 0x746276a1a7817621a1757194a781918771949187a1659832657182717194913292535273528785718270))).map Grid.toRows)
private def box34500_10_gram16_run8 : Option (Grid 11) := box34500_10_gram16_run8Rows.map Grid.ofRows
private theorem box34500_10_gram16_run8_eq : (box34500_10_gram16_run0.bind (run row34500Orientation.signs 8 0x746276a1a7817621a1757194a781918771949187a1659832657182717194913292535273528785718270)) = box34500_10_gram16_run8 := by decide +kernel

private def box34500_10_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram16_run8.bind (run row34500Orientation.signs 8 0x746276a1a7817621a1757194a781918771949187a16598326571))).map Grid.toRows)
private def box34500_10_gram16_run16 : Option (Grid 11) := box34500_10_gram16_run16Rows.map Grid.ofRows
private theorem box34500_10_gram16_run16_eq : (box34500_10_gram16_run8.bind (run row34500Orientation.signs 8 0x746276a1a7817621a1757194a781918771949187a16598326571)) = box34500_10_gram16_run16 := by decide +kernel

private def box34500_10_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram16_run16.bind (run row34500Orientation.signs 5 0x746276a1a7817621a175))).map Grid.toRows)
private def box34500_10_gram16_run24 : Option (Grid 11) := box34500_10_gram16_run24Rows.map Grid.ofRows
private theorem box34500_10_gram16_run24_eq : (box34500_10_gram16_run16.bind (run row34500Orientation.signs 5 0x746276a1a7817621a175)) = box34500_10_gram16_run24 := by decide +kernel

private theorem box34500_10_gram16_run : box34500_10_gram15_left.bind (run row34500Orientation.signs 29 0x746276a1a7817621a1757194a781918771949187a165983265718271719491329253527352878571827021307593764242703270734071407130) = box34500_10_gram16_run24 :=
  run_from_eq row34500Orientation.signs 8 21 0x746276a1a7817621a1757194a781918771949187a165983265718271719491329253527352878571827021307593764242703270734071407130 box34500_10_gram16_run0_eq (run_from_eq row34500Orientation.signs 8 13 0x746276a1a7817621a1757194a781918771949187a1659832657182717194913292535273528785718270 box34500_10_gram16_run8_eq (run_from_eq row34500Orientation.signs 8 5 0x746276a1a7817621a1757194a781918771949187a16598326571 box34500_10_gram16_run16_eq (box34500_10_gram16_run24_eq)))

def box34500_10_gram16 : Tree 11 := .close 29 0x746276a1a7817621a1757194a781918771949187a165983265718271719491329253527352878571827021307593764242703270734071407130
private theorem box34500_10_gram16_checked : box34500_10_gram16.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box34500_10_gram16_run (by decide +kernel)

private def box34500_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram15_right.bind (run row34500Orientation.signs 5 0x42317130213032707320))).map Grid.toRows)
private def box34500_10_gram17_run0 : Option (Grid 11) := box34500_10_gram17_run0Rows.map Grid.ofRows
private theorem box34500_10_gram17_run0_eq : (box34500_10_gram15_right.bind (run row34500Orientation.signs 5 0x42317130213032707320)) = box34500_10_gram17_run0 := by decide +kernel

private theorem box34500_10_gram17_run : box34500_10_gram15_right.bind (run row34500Orientation.signs 5 0x42317130213032707320) = box34500_10_gram17_run0 :=
  box34500_10_gram17_run0_eq

private def box34500_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram17_run0 0 0 4 7 (-123794306852361) false).map Grid.toRows)
private def box34500_10_gram17_left : Option (Grid 11) := box34500_10_gram17_leftRows.map Grid.ofRows
private theorem box34500_10_gram17_left_eq : splitChild? row34500Orientation.signs box34500_10_gram17_run0 0 0 4 7 (-123794306852361) false = box34500_10_gram17_left := by decide +kernel

private def box34500_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram17_run0 0 0 4 7 (-123794306852361) true).map Grid.toRows)
private def box34500_10_gram17_right : Option (Grid 11) := box34500_10_gram17_rightRows.map Grid.ofRows
private theorem box34500_10_gram17_right_eq : splitChild? row34500Orientation.signs box34500_10_gram17_run0 0 0 4 7 (-123794306852361) true = box34500_10_gram17_right := by decide +kernel

private def box34500_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram17_left.bind (run row34500Orientation.signs 8 0x51a885a681a6a18686a5a195a962a2818671857165718271a2619261762196406140213065a885a686a5a195a97575936092867185716571762132909340914021307194967490749041762132907620918790877194927360729832913282717130213076949274759380734270327073407140))).map Grid.toRows)
private def box34500_10_gram18_run0 : Option (Grid 11) := box34500_10_gram18_run0Rows.map Grid.ofRows
private theorem box34500_10_gram18_run0_eq : (box34500_10_gram17_left.bind (run row34500Orientation.signs 8 0x51a885a681a6a18686a5a195a962a2818671857165718271a2619261762196406140213065a885a686a5a195a97575936092867185716571762132909340914021307194967490749041762132907620918790877194927360729832913282717130213076949274759380734270327073407140)) = box34500_10_gram18_run0 := by decide +kernel

private def box34500_10_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram18_run0.bind (run row34500Orientation.signs 8 0x51a885a681a6a18686a5a195a962a2818671857165718271a2619261762196406140213065a885a686a5a195a975759360928671857165717621329093409140213071949674907490417621329076209187908771949273607298329132827171302130))).map Grid.toRows)
private def box34500_10_gram18_run8 : Option (Grid 11) := box34500_10_gram18_run8Rows.map Grid.ofRows
private theorem box34500_10_gram18_run8_eq : (box34500_10_gram18_run0.bind (run row34500Orientation.signs 8 0x51a885a681a6a18686a5a195a962a2818671857165718271a2619261762196406140213065a885a686a5a195a975759360928671857165717621329093409140213071949674907490417621329076209187908771949273607298329132827171302130)) = box34500_10_gram18_run8 := by decide +kernel

private def box34500_10_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram18_run8.bind (run row34500Orientation.signs 8 0x51a885a681a6a18686a5a195a962a2818671857165718271a2619261762196406140213065a885a686a5a195a9757593609286718571657176213290934091402130719496749074904176213290762091879087))).map Grid.toRows)
private def box34500_10_gram18_run16 : Option (Grid 11) := box34500_10_gram18_run16Rows.map Grid.ofRows
private theorem box34500_10_gram18_run16_eq : (box34500_10_gram18_run8.bind (run row34500Orientation.signs 8 0x51a885a681a6a18686a5a195a962a2818671857165718271a2619261762196406140213065a885a686a5a195a9757593609286718571657176213290934091402130719496749074904176213290762091879087)) = box34500_10_gram18_run16 := by decide +kernel

private def box34500_10_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram18_run16.bind (run row34500Orientation.signs 8 0x51a885a681a6a18686a5a195a962a2818671857165718271a2619261762196406140213065a885a686a5a195a97575936092867185716571762132909340914021307194))).map Grid.toRows)
private def box34500_10_gram18_run24 : Option (Grid 11) := box34500_10_gram18_run24Rows.map Grid.ofRows
private theorem box34500_10_gram18_run24_eq : (box34500_10_gram18_run16.bind (run row34500Orientation.signs 8 0x51a885a681a6a18686a5a195a962a2818671857165718271a2619261762196406140213065a885a686a5a195a97575936092867185716571762132909340914021307194)) = box34500_10_gram18_run24 := by decide +kernel

private def box34500_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram18_run24.bind (run row34500Orientation.signs 8 0x51a885a681a6a18686a5a195a962a2818671857165718271a2619261762196406140213065a885a686a5a195a975759360928671))).map Grid.toRows)
private def box34500_10_gram18_run32 : Option (Grid 11) := box34500_10_gram18_run32Rows.map Grid.ofRows
private theorem box34500_10_gram18_run32_eq : (box34500_10_gram18_run24.bind (run row34500Orientation.signs 8 0x51a885a681a6a18686a5a195a962a2818671857165718271a2619261762196406140213065a885a686a5a195a975759360928671)) = box34500_10_gram18_run32 := by decide +kernel

private def box34500_10_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram18_run32.bind (run row34500Orientation.signs 8 0x51a885a681a6a18686a5a195a962a2818671857165718271a26192617621964061402130))).map Grid.toRows)
private def box34500_10_gram18_run40 : Option (Grid 11) := box34500_10_gram18_run40Rows.map Grid.ofRows
private theorem box34500_10_gram18_run40_eq : (box34500_10_gram18_run32.bind (run row34500Orientation.signs 8 0x51a885a681a6a18686a5a195a962a2818671857165718271a26192617621964061402130)) = box34500_10_gram18_run40 := by decide +kernel

private def box34500_10_gram18_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram18_run40.bind (run row34500Orientation.signs 8 0x51a885a681a6a18686a5a195a962a28186718571))).map Grid.toRows)
private def box34500_10_gram18_run48 : Option (Grid 11) := box34500_10_gram18_run48Rows.map Grid.ofRows
private theorem box34500_10_gram18_run48_eq : (box34500_10_gram18_run40.bind (run row34500Orientation.signs 8 0x51a885a681a6a18686a5a195a962a28186718571)) = box34500_10_gram18_run48 := by decide +kernel

private def box34500_10_gram18_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram18_run48.bind (run row34500Orientation.signs 2 0x51a885a6))).map Grid.toRows)
private def box34500_10_gram18_run56 : Option (Grid 11) := box34500_10_gram18_run56Rows.map Grid.ofRows
private theorem box34500_10_gram18_run56_eq : (box34500_10_gram18_run48.bind (run row34500Orientation.signs 2 0x51a885a6)) = box34500_10_gram18_run56 := by decide +kernel

private theorem box34500_10_gram18_run : box34500_10_gram17_left.bind (run row34500Orientation.signs 58 0x51a885a681a6a18686a5a195a962a2818671857165718271a2619261762196406140213065a885a686a5a195a97575936092867185716571762132909340914021307194967490749041762132907620918790877194927360729832913282717130213076949274759380734270327073407140) = box34500_10_gram18_run56 :=
  run_from_eq row34500Orientation.signs 8 50 0x51a885a681a6a18686a5a195a962a2818671857165718271a2619261762196406140213065a885a686a5a195a97575936092867185716571762132909340914021307194967490749041762132907620918790877194927360729832913282717130213076949274759380734270327073407140 box34500_10_gram18_run0_eq (run_from_eq row34500Orientation.signs 8 42 0x51a885a681a6a18686a5a195a962a2818671857165718271a2619261762196406140213065a885a686a5a195a975759360928671857165717621329093409140213071949674907490417621329076209187908771949273607298329132827171302130 box34500_10_gram18_run8_eq (run_from_eq row34500Orientation.signs 8 34 0x51a885a681a6a18686a5a195a962a2818671857165718271a2619261762196406140213065a885a686a5a195a9757593609286718571657176213290934091402130719496749074904176213290762091879087 box34500_10_gram18_run16_eq (run_from_eq row34500Orientation.signs 8 26 0x51a885a681a6a18686a5a195a962a2818671857165718271a2619261762196406140213065a885a686a5a195a97575936092867185716571762132909340914021307194 box34500_10_gram18_run24_eq (run_from_eq row34500Orientation.signs 8 18 0x51a885a681a6a18686a5a195a962a2818671857165718271a2619261762196406140213065a885a686a5a195a975759360928671 box34500_10_gram18_run32_eq (run_from_eq row34500Orientation.signs 8 10 0x51a885a681a6a18686a5a195a962a2818671857165718271a26192617621964061402130 box34500_10_gram18_run40_eq (run_from_eq row34500Orientation.signs 8 2 0x51a885a681a6a18686a5a195a962a28186718571 box34500_10_gram18_run48_eq (box34500_10_gram18_run56_eq)))))))

def box34500_10_gram18 : Tree 11 := .close 58 0x51a885a681a6a18686a5a195a962a2818671857165718271a2619261762196406140213065a885a686a5a195a97575936092867185716571762132909340914021307194967490749041762132907620918790877194927360729832913282717130213076949274759380734270327073407140
private theorem box34500_10_gram18_checked : box34500_10_gram18.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box34500_10_gram18_run (by decide +kernel)

private def box34500_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram17_right.bind (run row34500Orientation.signs 8 0x86a58571756165a885a686a5867185716571762171949174759321309187759498328271327073407140))).map Grid.toRows)
private def box34500_10_gram19_run0 : Option (Grid 11) := box34500_10_gram19_run0Rows.map Grid.ofRows
private theorem box34500_10_gram19_run0_eq : (box34500_10_gram17_right.bind (run row34500Orientation.signs 8 0x86a58571756165a885a686a5867185716571762171949174759321309187759498328271327073407140)) = box34500_10_gram19_run0 := by decide +kernel

private def box34500_10_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram19_run0.bind (run row34500Orientation.signs 8 0x86a58571756165a885a686a58671857165717621719491747593))).map Grid.toRows)
private def box34500_10_gram19_run8 : Option (Grid 11) := box34500_10_gram19_run8Rows.map Grid.ofRows
private theorem box34500_10_gram19_run8_eq : (box34500_10_gram19_run0.bind (run row34500Orientation.signs 8 0x86a58571756165a885a686a58671857165717621719491747593)) = box34500_10_gram19_run8 := by decide +kernel

private def box34500_10_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram19_run8.bind (run row34500Orientation.signs 5 0x86a58571756165a885a6))).map Grid.toRows)
private def box34500_10_gram19_run16 : Option (Grid 11) := box34500_10_gram19_run16Rows.map Grid.ofRows
private theorem box34500_10_gram19_run16_eq : (box34500_10_gram19_run8.bind (run row34500Orientation.signs 5 0x86a58571756165a885a6)) = box34500_10_gram19_run16 := by decide +kernel

private theorem box34500_10_gram19_run : box34500_10_gram17_right.bind (run row34500Orientation.signs 21 0x86a58571756165a885a686a5867185716571762171949174759321309187759498328271327073407140) = box34500_10_gram19_run16 :=
  run_from_eq row34500Orientation.signs 8 13 0x86a58571756165a885a686a5867185716571762171949174759321309187759498328271327073407140 box34500_10_gram19_run0_eq (run_from_eq row34500Orientation.signs 8 5 0x86a58571756165a885a686a58671857165717621719491747593 box34500_10_gram19_run8_eq (box34500_10_gram19_run16_eq))

def box34500_10_gram19 : Tree 11 := .close 21 0x86a58571756165a885a686a5867185716571762171949174759321309187759498328271327073407140
private theorem box34500_10_gram19_checked : box34500_10_gram19.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box34500_10_gram19_run (by decide +kernel)

def box34500_10_gram17 : Tree 11 := .split 5 0x42317130213032707320 4 7 (-123794306852361) box34500_10_gram18 box34500_10_gram19
private theorem box34500_10_gram17_checked : box34500_10_gram17.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box34500_10_gram17_run box34500_10_gram17_left_eq box34500_10_gram17_right_eq box34500_10_gram18_checked box34500_10_gram19_checked

def box34500_10_gram15 : Tree 11 := .split 1 0x7594 0 7 (173895602054986) box34500_10_gram16 box34500_10_gram17
private theorem box34500_10_gram15_checked : box34500_10_gram15.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box34500_10_gram15_run box34500_10_gram15_left_eq box34500_10_gram15_right_eq box34500_10_gram16_checked box34500_10_gram17_checked

def box34500_10_gram13 : Tree 11 := .split 2 0x73407320 4 7 (-148844954453674) box34500_10_gram14 box34500_10_gram15
private theorem box34500_10_gram13_checked : box34500_10_gram13.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box34500_10_gram13_run box34500_10_gram13_left_eq box34500_10_gram13_right_eq box34500_10_gram14_checked box34500_10_gram15_checked

def box34500_10_gram9 : Tree 11 := .split 0 0x0 0 7 (148844954453673) box34500_10_gram10 box34500_10_gram13
private theorem box34500_10_gram9_checked : box34500_10_gram9.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box34500_10_gram9_run box34500_10_gram9_left_eq box34500_10_gram9_right_eq box34500_10_gram10_checked box34500_10_gram13_checked

private theorem box34500_10_gram20_run : box34500_10_gram8_right.bind (run row34500Orientation.signs 0 0x0) = box34500_10_gram8_right :=
  run_from_zero row34500Orientation.signs 0 box34500_10_gram8_right

private def box34500_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram8_right 0 0 0 7 (148844954453673) false).map Grid.toRows)
private def box34500_10_gram20_left : Option (Grid 11) := box34500_10_gram20_leftRows.map Grid.ofRows
private theorem box34500_10_gram20_left_eq : splitChild? row34500Orientation.signs box34500_10_gram8_right 0 0 0 7 (148844954453673) false = box34500_10_gram20_left := by decide +kernel

private def box34500_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram8_right 0 0 0 7 (148844954453673) true).map Grid.toRows)
private def box34500_10_gram20_right : Option (Grid 11) := box34500_10_gram20_rightRows.map Grid.ofRows
private theorem box34500_10_gram20_right_eq : splitChild? row34500Orientation.signs box34500_10_gram8_right 0 0 0 7 (148844954453673) true = box34500_10_gram20_right := by decide +kernel

private def box34500_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram20_left.bind (run row34500Orientation.signs 1 0x7130))).map Grid.toRows)
private def box34500_10_gram21_run0 : Option (Grid 11) := box34500_10_gram21_run0Rows.map Grid.ofRows
private theorem box34500_10_gram21_run0_eq : (box34500_10_gram20_left.bind (run row34500Orientation.signs 1 0x7130)) = box34500_10_gram21_run0 := by decide +kernel

private theorem box34500_10_gram21_run : box34500_10_gram20_left.bind (run row34500Orientation.signs 1 0x7130) = box34500_10_gram21_run0 :=
  box34500_10_gram21_run0_eq

private def box34500_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram21_run0 0 0 4 7 (-48642364048421) false).map Grid.toRows)
private def box34500_10_gram21_left : Option (Grid 11) := box34500_10_gram21_leftRows.map Grid.ofRows
private theorem box34500_10_gram21_left_eq : splitChild? row34500Orientation.signs box34500_10_gram21_run0 0 0 4 7 (-48642364048421) false = box34500_10_gram21_left := by decide +kernel

private def box34500_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram21_run0 0 0 4 7 (-48642364048421) true).map Grid.toRows)
private def box34500_10_gram21_right : Option (Grid 11) := box34500_10_gram21_rightRows.map Grid.ofRows
private theorem box34500_10_gram21_right_eq : splitChild? row34500Orientation.signs box34500_10_gram21_run0 0 0 4 7 (-48642364048421) true = box34500_10_gram21_right := by decide +kernel

private def box34500_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram21_left.bind (run row34500Orientation.signs 2 0x92744270))).map Grid.toRows)
private def box34500_10_gram22_run0 : Option (Grid 11) := box34500_10_gram22_run0Rows.map Grid.ofRows
private theorem box34500_10_gram22_run0_eq : (box34500_10_gram21_left.bind (run row34500Orientation.signs 2 0x92744270)) = box34500_10_gram22_run0 := by decide +kernel

private theorem box34500_10_gram22_run : box34500_10_gram21_left.bind (run row34500Orientation.signs 2 0x92744270) = box34500_10_gram22_run0 :=
  box34500_10_gram22_run0_eq

private def box34500_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram22_run0 0 0 4 7 (-73693011649734) false).map Grid.toRows)
private def box34500_10_gram22_left : Option (Grid 11) := box34500_10_gram22_leftRows.map Grid.ofRows
private theorem box34500_10_gram22_left_eq : splitChild? row34500Orientation.signs box34500_10_gram22_run0 0 0 4 7 (-73693011649734) false = box34500_10_gram22_left := by decide +kernel

private def box34500_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram22_run0 0 0 4 7 (-73693011649734) true).map Grid.toRows)
private def box34500_10_gram22_right : Option (Grid 11) := box34500_10_gram22_rightRows.map Grid.ofRows
private theorem box34500_10_gram22_right_eq : splitChild? row34500Orientation.signs box34500_10_gram22_run0 0 0 4 7 (-73693011649734) true = box34500_10_gram22_right := by decide +kernel

private def box34500_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram22_left.bind (run row34500Orientation.signs 3 0x709490749072))).map Grid.toRows)
private def box34500_10_gram23_run0 : Option (Grid 11) := box34500_10_gram23_run0Rows.map Grid.ofRows
private theorem box34500_10_gram23_run0_eq : (box34500_10_gram22_left.bind (run row34500Orientation.signs 3 0x709490749072)) = box34500_10_gram23_run0 := by decide +kernel

private theorem box34500_10_gram23_run : box34500_10_gram22_left.bind (run row34500Orientation.signs 3 0x709490749072) = box34500_10_gram23_run0 :=
  box34500_10_gram23_run0_eq

def box34500_10_gram23 : Tree 11 := .close 3 0x709490749072
private theorem box34500_10_gram23_checked : box34500_10_gram23.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box34500_10_gram23_run (by decide +kernel)

private def box34500_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram22_right.bind (run row34500Orientation.signs 3 0x709490749072))).map Grid.toRows)
private def box34500_10_gram24_run0 : Option (Grid 11) := box34500_10_gram24_run0Rows.map Grid.ofRows
private theorem box34500_10_gram24_run0_eq : (box34500_10_gram22_right.bind (run row34500Orientation.signs 3 0x709490749072)) = box34500_10_gram24_run0 := by decide +kernel

private theorem box34500_10_gram24_run : box34500_10_gram22_right.bind (run row34500Orientation.signs 3 0x709490749072) = box34500_10_gram24_run0 :=
  box34500_10_gram24_run0_eq

def box34500_10_gram24 : Tree 11 := .close 3 0x709490749072
private theorem box34500_10_gram24_checked : box34500_10_gram24.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box34500_10_gram24_run (by decide +kernel)

def box34500_10_gram22 : Tree 11 := .split 2 0x92744270 4 7 (-73693011649734) box34500_10_gram23 box34500_10_gram24
private theorem box34500_10_gram22_checked : box34500_10_gram22.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box34500_10_gram22_run box34500_10_gram22_left_eq box34500_10_gram22_right_eq box34500_10_gram23_checked box34500_10_gram24_checked

private def box34500_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram21_right.bind (run row34500Orientation.signs 8 0x50415093827121809340543091305093804390728271218084708270529792748043847175418041847042707140))).map Grid.toRows)
private def box34500_10_gram25_run0 : Option (Grid 11) := box34500_10_gram25_run0Rows.map Grid.ofRows
private theorem box34500_10_gram25_run0_eq : (box34500_10_gram21_right.bind (run row34500Orientation.signs 8 0x50415093827121809340543091305093804390728271218084708270529792748043847175418041847042707140)) = box34500_10_gram25_run0 := by decide +kernel

private def box34500_10_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram25_run0.bind (run row34500Orientation.signs 8 0x504150938271218093405430913050938043907282712180847082705297))).map Grid.toRows)
private def box34500_10_gram25_run8 : Option (Grid 11) := box34500_10_gram25_run8Rows.map Grid.ofRows
private theorem box34500_10_gram25_run8_eq : (box34500_10_gram25_run0.bind (run row34500Orientation.signs 8 0x504150938271218093405430913050938043907282712180847082705297)) = box34500_10_gram25_run8 := by decide +kernel

private def box34500_10_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram25_run8.bind (run row34500Orientation.signs 7 0x5041509382712180934054309130))).map Grid.toRows)
private def box34500_10_gram25_run16 : Option (Grid 11) := box34500_10_gram25_run16Rows.map Grid.ofRows
private theorem box34500_10_gram25_run16_eq : (box34500_10_gram25_run8.bind (run row34500Orientation.signs 7 0x5041509382712180934054309130)) = box34500_10_gram25_run16 := by decide +kernel

private theorem box34500_10_gram25_run : box34500_10_gram21_right.bind (run row34500Orientation.signs 23 0x50415093827121809340543091305093804390728271218084708270529792748043847175418041847042707140) = box34500_10_gram25_run16 :=
  run_from_eq row34500Orientation.signs 8 15 0x50415093827121809340543091305093804390728271218084708270529792748043847175418041847042707140 box34500_10_gram25_run0_eq (run_from_eq row34500Orientation.signs 8 7 0x504150938271218093405430913050938043907282712180847082705297 box34500_10_gram25_run8_eq (box34500_10_gram25_run16_eq))

private def box34500_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram25_run16 0 0 4 7 (-23591716447108) false).map Grid.toRows)
private def box34500_10_gram25_left : Option (Grid 11) := box34500_10_gram25_leftRows.map Grid.ofRows
private theorem box34500_10_gram25_left_eq : splitChild? row34500Orientation.signs box34500_10_gram25_run16 0 0 4 7 (-23591716447108) false = box34500_10_gram25_left := by decide +kernel

private def box34500_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram25_run16 0 0 4 7 (-23591716447108) true).map Grid.toRows)
private def box34500_10_gram25_right : Option (Grid 11) := box34500_10_gram25_rightRows.map Grid.ofRows
private theorem box34500_10_gram25_right_eq : splitChild? row34500Orientation.signs box34500_10_gram25_run16 0 0 4 7 (-23591716447108) true = box34500_10_gram25_right := by decide +kernel

private def box34500_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram25_left.bind (run row34500Orientation.signs 8 0x61a56574a18254918271a2617621217091407140719470949074))).map Grid.toRows)
private def box34500_10_gram26_run0 : Option (Grid 11) := box34500_10_gram26_run0Rows.map Grid.ofRows
private theorem box34500_10_gram26_run0_eq : (box34500_10_gram25_left.bind (run row34500Orientation.signs 8 0x61a56574a18254918271a2617621217091407140719470949074)) = box34500_10_gram26_run0 := by decide +kernel

private def box34500_10_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram26_run0.bind (run row34500Orientation.signs 5 0x61a56574a18254918271))).map Grid.toRows)
private def box34500_10_gram26_run8 : Option (Grid 11) := box34500_10_gram26_run8Rows.map Grid.ofRows
private theorem box34500_10_gram26_run8_eq : (box34500_10_gram26_run0.bind (run row34500Orientation.signs 5 0x61a56574a18254918271)) = box34500_10_gram26_run8 := by decide +kernel

private theorem box34500_10_gram26_run : box34500_10_gram25_left.bind (run row34500Orientation.signs 13 0x61a56574a18254918271a2617621217091407140719470949074) = box34500_10_gram26_run8 :=
  run_from_eq row34500Orientation.signs 8 5 0x61a56574a18254918271a2617621217091407140719470949074 box34500_10_gram26_run0_eq (box34500_10_gram26_run8_eq)

def box34500_10_gram26 : Tree 11 := .close 13 0x61a56574a18254918271a2617621217091407140719470949074
private theorem box34500_10_gram26_checked : box34500_10_gram26.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box34500_10_gram26_run (by decide +kernel)

private def box34500_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram25_right.bind (run row34500Orientation.signs 8 0x61a5a1828271a261652121805297927461745293804384718271762121807540714054103210))).map Grid.toRows)
private def box34500_10_gram27_run0 : Option (Grid 11) := box34500_10_gram27_run0Rows.map Grid.ofRows
private theorem box34500_10_gram27_run0_eq : (box34500_10_gram25_right.bind (run row34500Orientation.signs 8 0x61a5a1828271a261652121805297927461745293804384718271762121807540714054103210)) = box34500_10_gram27_run0 := by decide +kernel

private def box34500_10_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram27_run0.bind (run row34500Orientation.signs 8 0x61a5a1828271a2616521218052979274617452938043))).map Grid.toRows)
private def box34500_10_gram27_run8 : Option (Grid 11) := box34500_10_gram27_run8Rows.map Grid.ofRows
private theorem box34500_10_gram27_run8_eq : (box34500_10_gram27_run0.bind (run row34500Orientation.signs 8 0x61a5a1828271a2616521218052979274617452938043)) = box34500_10_gram27_run8 := by decide +kernel

private def box34500_10_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram27_run8.bind (run row34500Orientation.signs 3 0x61a5a1828271))).map Grid.toRows)
private def box34500_10_gram27_run16 : Option (Grid 11) := box34500_10_gram27_run16Rows.map Grid.ofRows
private theorem box34500_10_gram27_run16_eq : (box34500_10_gram27_run8.bind (run row34500Orientation.signs 3 0x61a5a1828271)) = box34500_10_gram27_run16 := by decide +kernel

private theorem box34500_10_gram27_run : box34500_10_gram25_right.bind (run row34500Orientation.signs 19 0x61a5a1828271a261652121805297927461745293804384718271762121807540714054103210) = box34500_10_gram27_run16 :=
  run_from_eq row34500Orientation.signs 8 11 0x61a5a1828271a261652121805297927461745293804384718271762121807540714054103210 box34500_10_gram27_run0_eq (run_from_eq row34500Orientation.signs 8 3 0x61a5a1828271a2616521218052979274617452938043 box34500_10_gram27_run8_eq (box34500_10_gram27_run16_eq))

def box34500_10_gram27 : Tree 11 := .close 19 0x61a5a1828271a261652121805297927461745293804384718271762121807540714054103210
private theorem box34500_10_gram27_checked : box34500_10_gram27.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box34500_10_gram27_run (by decide +kernel)

def box34500_10_gram25 : Tree 11 := .split 23 0x50415093827121809340543091305093804390728271218084708270529792748043847175418041847042707140 4 7 (-23591716447108) box34500_10_gram26 box34500_10_gram27
private theorem box34500_10_gram25_checked : box34500_10_gram25.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box34500_10_gram25_run box34500_10_gram25_left_eq box34500_10_gram25_right_eq box34500_10_gram26_checked box34500_10_gram27_checked

def box34500_10_gram21 : Tree 11 := .split 1 0x7130 4 7 (-48642364048421) box34500_10_gram22 box34500_10_gram25
private theorem box34500_10_gram21_checked : box34500_10_gram21.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box34500_10_gram21_run box34500_10_gram21_left_eq box34500_10_gram21_right_eq box34500_10_gram22_checked box34500_10_gram25_checked

private theorem box34500_10_gram28_run : box34500_10_gram20_right.bind (run row34500Orientation.signs 0 0x0) = box34500_10_gram20_right :=
  run_from_zero row34500Orientation.signs 0 box34500_10_gram20_right

private def box34500_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram20_right 0 0 4 7 (-48642364048421) false).map Grid.toRows)
private def box34500_10_gram28_left : Option (Grid 11) := box34500_10_gram28_leftRows.map Grid.ofRows
private theorem box34500_10_gram28_left_eq : splitChild? row34500Orientation.signs box34500_10_gram20_right 0 0 4 7 (-48642364048421) false = box34500_10_gram28_left := by decide +kernel

private def box34500_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram20_right 0 0 4 7 (-48642364048421) true).map Grid.toRows)
private def box34500_10_gram28_right : Option (Grid 11) := box34500_10_gram28_rightRows.map Grid.ofRows
private theorem box34500_10_gram28_right_eq : splitChild? row34500Orientation.signs box34500_10_gram20_right 0 0 4 7 (-48642364048421) true = box34500_10_gram28_right := by decide +kernel

private theorem box34500_10_gram29_run : box34500_10_gram28_left.bind (run row34500Orientation.signs 0 0x0) = box34500_10_gram28_left :=
  run_from_zero row34500Orientation.signs 0 box34500_10_gram28_left

private def box34500_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram28_left 0 0 0 7 (173895602054986) false).map Grid.toRows)
private def box34500_10_gram29_left : Option (Grid 11) := box34500_10_gram29_leftRows.map Grid.ofRows
private theorem box34500_10_gram29_left_eq : splitChild? row34500Orientation.signs box34500_10_gram28_left 0 0 0 7 (173895602054986) false = box34500_10_gram29_left := by decide +kernel

private def box34500_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram28_left 0 0 0 7 (173895602054986) true).map Grid.toRows)
private def box34500_10_gram29_right : Option (Grid 11) := box34500_10_gram29_rightRows.map Grid.ofRows
private theorem box34500_10_gram29_right_eq : splitChild? row34500Orientation.signs box34500_10_gram28_left 0 0 0 7 (173895602054986) true = box34500_10_gram29_right := by decide +kernel

private def box34500_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram29_left.bind (run row34500Orientation.signs 4 0x9072927442707130))).map Grid.toRows)
private def box34500_10_gram30_run0 : Option (Grid 11) := box34500_10_gram30_run0Rows.map Grid.ofRows
private theorem box34500_10_gram30_run0_eq : (box34500_10_gram29_left.bind (run row34500Orientation.signs 4 0x9072927442707130)) = box34500_10_gram30_run0 := by decide +kernel

private theorem box34500_10_gram30_run : box34500_10_gram29_left.bind (run row34500Orientation.signs 4 0x9072927442707130) = box34500_10_gram30_run0 :=
  box34500_10_gram30_run0_eq

private def box34500_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram30_run0 0 0 4 7 (-73693011649734) false).map Grid.toRows)
private def box34500_10_gram30_left : Option (Grid 11) := box34500_10_gram30_leftRows.map Grid.ofRows
private theorem box34500_10_gram30_left_eq : splitChild? row34500Orientation.signs box34500_10_gram30_run0 0 0 4 7 (-73693011649734) false = box34500_10_gram30_left := by decide +kernel

private def box34500_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram30_run0 0 0 4 7 (-73693011649734) true).map Grid.toRows)
private def box34500_10_gram30_right : Option (Grid 11) := box34500_10_gram30_rightRows.map Grid.ofRows
private theorem box34500_10_gram30_right_eq : splitChild? row34500Orientation.signs box34500_10_gram30_run0 0 0 4 7 (-73693011649734) true = box34500_10_gram30_right := by decide +kernel

private def box34500_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram30_left.bind (run row34500Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box34500_10_gram31_run0 : Option (Grid 11) := box34500_10_gram31_run0Rows.map Grid.ofRows
private theorem box34500_10_gram31_run0_eq : (box34500_10_gram30_left.bind (run row34500Orientation.signs 2 0x70949074)) = box34500_10_gram31_run0 := by decide +kernel

private theorem box34500_10_gram31_run : box34500_10_gram30_left.bind (run row34500Orientation.signs 2 0x70949074) = box34500_10_gram31_run0 :=
  box34500_10_gram31_run0_eq

def box34500_10_gram31 : Tree 11 := .close 2 0x70949074
private theorem box34500_10_gram31_checked : box34500_10_gram31.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box34500_10_gram31_run (by decide +kernel)

private def box34500_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram30_right.bind (run row34500Orientation.signs 8 0x61a56574a18254918271a2617621218082709140714091307094617490748043764284717140))).map Grid.toRows)
private def box34500_10_gram32_run0 : Option (Grid 11) := box34500_10_gram32_run0Rows.map Grid.ofRows
private theorem box34500_10_gram32_run0_eq : (box34500_10_gram30_right.bind (run row34500Orientation.signs 8 0x61a56574a18254918271a2617621218082709140714091307094617490748043764284717140)) = box34500_10_gram32_run0 := by decide +kernel

private def box34500_10_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram32_run0.bind (run row34500Orientation.signs 8 0x61a56574a18254918271a26176212180827091407140))).map Grid.toRows)
private def box34500_10_gram32_run8 : Option (Grid 11) := box34500_10_gram32_run8Rows.map Grid.ofRows
private theorem box34500_10_gram32_run8_eq : (box34500_10_gram32_run0.bind (run row34500Orientation.signs 8 0x61a56574a18254918271a26176212180827091407140)) = box34500_10_gram32_run8 := by decide +kernel

private def box34500_10_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram32_run8.bind (run row34500Orientation.signs 3 0x61a56574a182))).map Grid.toRows)
private def box34500_10_gram32_run16 : Option (Grid 11) := box34500_10_gram32_run16Rows.map Grid.ofRows
private theorem box34500_10_gram32_run16_eq : (box34500_10_gram32_run8.bind (run row34500Orientation.signs 3 0x61a56574a182)) = box34500_10_gram32_run16 := by decide +kernel

private theorem box34500_10_gram32_run : box34500_10_gram30_right.bind (run row34500Orientation.signs 19 0x61a56574a18254918271a2617621218082709140714091307094617490748043764284717140) = box34500_10_gram32_run16 :=
  run_from_eq row34500Orientation.signs 8 11 0x61a56574a18254918271a2617621218082709140714091307094617490748043764284717140 box34500_10_gram32_run0_eq (run_from_eq row34500Orientation.signs 8 3 0x61a56574a18254918271a26176212180827091407140 box34500_10_gram32_run8_eq (box34500_10_gram32_run16_eq))

def box34500_10_gram32 : Tree 11 := .close 19 0x61a56574a18254918271a2617621218082709140714091307094617490748043764284717140
private theorem box34500_10_gram32_checked : box34500_10_gram32.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box34500_10_gram32_run (by decide +kernel)

def box34500_10_gram30 : Tree 11 := .split 4 0x9072927442707130 4 7 (-73693011649734) box34500_10_gram31 box34500_10_gram32
private theorem box34500_10_gram30_checked : box34500_10_gram30.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box34500_10_gram30_run box34500_10_gram30_left_eq box34500_10_gram30_right_eq box34500_10_gram31_checked box34500_10_gram32_checked

private def box34500_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram29_right.bind (run row34500Orientation.signs 7 0x8273764242703270734071307320))).map Grid.toRows)
private def box34500_10_gram33_run0 : Option (Grid 11) := box34500_10_gram33_run0Rows.map Grid.ofRows
private theorem box34500_10_gram33_run0_eq : (box34500_10_gram29_right.bind (run row34500Orientation.signs 7 0x8273764242703270734071307320)) = box34500_10_gram33_run0 := by decide +kernel

private theorem box34500_10_gram33_run : box34500_10_gram29_right.bind (run row34500Orientation.signs 7 0x8273764242703270734071307320) = box34500_10_gram33_run0 :=
  box34500_10_gram33_run0_eq

private def box34500_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram33_run0 0 0 4 7 (-73693011649734) false).map Grid.toRows)
private def box34500_10_gram33_left : Option (Grid 11) := box34500_10_gram33_leftRows.map Grid.ofRows
private theorem box34500_10_gram33_left_eq : splitChild? row34500Orientation.signs box34500_10_gram33_run0 0 0 4 7 (-73693011649734) false = box34500_10_gram33_left := by decide +kernel

private def box34500_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram33_run0 0 0 4 7 (-73693011649734) true).map Grid.toRows)
private def box34500_10_gram33_right : Option (Grid 11) := box34500_10_gram33_rightRows.map Grid.ofRows
private theorem box34500_10_gram33_right_eq : splitChild? row34500Orientation.signs box34500_10_gram33_run0 0 0 4 7 (-73693011649734) true = box34500_10_gram33_right := by decide +kernel

private def box34500_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram33_left.bind (run row34500Orientation.signs 8 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a16565745493854353415041541065a885a665747593549350938543549150419340914065a87594907454938543853254918671847182715261934190417621719491742130917696744270327073407140))).map Grid.toRows)
private def box34500_10_gram34_run0 : Option (Grid 11) := box34500_10_gram34_run0Rows.map Grid.ofRows
private theorem box34500_10_gram34_run0_eq : (box34500_10_gram33_left.bind (run row34500Orientation.signs 8 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a16565745493854353415041541065a885a665747593549350938543549150419340914065a87594907454938543853254918671847182715261934190417621719491742130917696744270327073407140)) = box34500_10_gram34_run0 := by decide +kernel

private def box34500_10_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram34_run0.bind (run row34500Orientation.signs 8 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a16565745493854353415041541065a885a665747593549350938543549150419340914065a875949074549385438532549186718471827152619341904176217194))).map Grid.toRows)
private def box34500_10_gram34_run8 : Option (Grid 11) := box34500_10_gram34_run8Rows.map Grid.ofRows
private theorem box34500_10_gram34_run8_eq : (box34500_10_gram34_run0.bind (run row34500Orientation.signs 8 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a16565745493854353415041541065a885a665747593549350938543549150419340914065a875949074549385438532549186718471827152619341904176217194)) = box34500_10_gram34_run8 := by decide +kernel

private def box34500_10_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram34_run8.bind (run row34500Orientation.signs 8 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a16565745493854353415041541065a885a665747593549350938543549150419340914065a8759490745493854385325491))).map Grid.toRows)
private def box34500_10_gram34_run16 : Option (Grid 11) := box34500_10_gram34_run16Rows.map Grid.ofRows
private theorem box34500_10_gram34_run16_eq : (box34500_10_gram34_run8.bind (run row34500Orientation.signs 8 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a16565745493854353415041541065a885a665747593549350938543549150419340914065a8759490745493854385325491)) = box34500_10_gram34_run16 := by decide +kernel

private def box34500_10_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram34_run16.bind (run row34500Orientation.signs 8 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a16565745493854353415041541065a885a665747593549350938543549150419340))).map Grid.toRows)
private def box34500_10_gram34_run24 : Option (Grid 11) := box34500_10_gram34_run24Rows.map Grid.ofRows
private theorem box34500_10_gram34_run24_eq : (box34500_10_gram34_run16.bind (run row34500Orientation.signs 8 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a16565745493854353415041541065a885a665747593549350938543549150419340)) = box34500_10_gram34_run24 := by decide +kernel

private def box34500_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram34_run24.bind (run row34500Orientation.signs 8 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a16565745493854353415041541065a885a6))).map Grid.toRows)
private def box34500_10_gram34_run32 : Option (Grid 11) := box34500_10_gram34_run32Rows.map Grid.ofRows
private theorem box34500_10_gram34_run32_eq : (box34500_10_gram34_run24.bind (run row34500Orientation.signs 8 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a16565745493854353415041541065a885a6)) = box34500_10_gram34_run32 := by decide +kernel

private def box34500_10_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram34_run32.bind (run row34500Orientation.signs 8 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a165))).map Grid.toRows)
private def box34500_10_gram34_run40 : Option (Grid 11) := box34500_10_gram34_run40Rows.map Grid.ofRows
private theorem box34500_10_gram34_run40_eq : (box34500_10_gram34_run32.bind (run row34500Orientation.signs 8 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a165)) = box34500_10_gram34_run40 := by decide +kernel

private def box34500_10_gram34_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram34_run40.bind (run row34500Orientation.signs 8 0x428686a5657484538532768175615261534165a885a652a686a56574))).map Grid.toRows)
private def box34500_10_gram34_run48 : Option (Grid 11) := box34500_10_gram34_run48Rows.map Grid.ofRows
private theorem box34500_10_gram34_run48_eq : (box34500_10_gram34_run40.bind (run row34500Orientation.signs 8 0x428686a5657484538532768175615261534165a885a652a686a56574)) = box34500_10_gram34_run48 := by decide +kernel

private def box34500_10_gram34_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram34_run48.bind (run row34500Orientation.signs 6 0x428686a56574845385327681))).map Grid.toRows)
private def box34500_10_gram34_run56 : Option (Grid 11) := box34500_10_gram34_run56Rows.map Grid.ofRows
private theorem box34500_10_gram34_run56_eq : (box34500_10_gram34_run48.bind (run row34500Orientation.signs 6 0x428686a56574845385327681)) = box34500_10_gram34_run56 := by decide +kernel

private theorem box34500_10_gram34_run : box34500_10_gram33_left.bind (run row34500Orientation.signs 62 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a16565745493854353415041541065a885a665747593549350938543549150419340914065a87594907454938543853254918671847182715261934190417621719491742130917696744270327073407140) = box34500_10_gram34_run56 :=
  run_from_eq row34500Orientation.signs 8 54 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a16565745493854353415041541065a885a665747593549350938543549150419340914065a87594907454938543853254918671847182715261934190417621719491742130917696744270327073407140 box34500_10_gram34_run0_eq (run_from_eq row34500Orientation.signs 8 46 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a16565745493854353415041541065a885a665747593549350938543549150419340914065a875949074549385438532549186718471827152619341904176217194 box34500_10_gram34_run8_eq (run_from_eq row34500Orientation.signs 8 38 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a16565745493854353415041541065a885a665747593549350938543549150419340914065a8759490745493854385325491 box34500_10_gram34_run16_eq (run_from_eq row34500Orientation.signs 8 30 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a16565745493854353415041541065a885a665747593549350938543549150419340 box34500_10_gram34_run24_eq (run_from_eq row34500Orientation.signs 8 22 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a16565745493854353415041541065a885a6 box34500_10_gram34_run32_eq (run_from_eq row34500Orientation.signs 8 14 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a165 box34500_10_gram34_run40_eq (run_from_eq row34500Orientation.signs 8 6 0x428686a5657484538532768175615261534165a885a652a686a56574 box34500_10_gram34_run48_eq (box34500_10_gram34_run56_eq)))))))

def box34500_10_gram34 : Tree 11 := .close 62 0x428686a5657484538532768175615261534165a885a652a686a5657454938543a2815341541065a885a6a16565745493854353415041541065a885a665747593549350938543549150419340914065a87594907454938543853254918671847182715261934190417621719491742130917696744270327073407140
private theorem box34500_10_gram34_checked : box34500_10_gram34.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box34500_10_gram34_run (by decide +kernel)

private def box34500_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram33_right.bind (run row34500Orientation.signs 8 0x80515041546065a885a681a686a5a1656593509385328132867152615041762121809340634065a885a652a6967465938543807260725491a281867182719041762193406340914063949674617490746074907260727621218091769674927461748043807276428471827142707140))).map Grid.toRows)
private def box34500_10_gram35_run0 : Option (Grid 11) := box34500_10_gram35_run0Rows.map Grid.ofRows
private theorem box34500_10_gram35_run0_eq : (box34500_10_gram33_right.bind (run row34500Orientation.signs 8 0x80515041546065a885a681a686a5a1656593509385328132867152615041762121809340634065a885a652a6967465938543807260725491a281867182719041762193406340914063949674617490746074907260727621218091769674927461748043807276428471827142707140)) = box34500_10_gram35_run0 := by decide +kernel

private def box34500_10_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram35_run0.bind (run row34500Orientation.signs 8 0x80515041546065a885a681a686a5a1656593509385328132867152615041762121809340634065a885a652a6967465938543807260725491a2818671827190417621934063409140639496746174907460749072607276212180917696749274))).map Grid.toRows)
private def box34500_10_gram35_run8 : Option (Grid 11) := box34500_10_gram35_run8Rows.map Grid.ofRows
private theorem box34500_10_gram35_run8_eq : (box34500_10_gram35_run0.bind (run row34500Orientation.signs 8 0x80515041546065a885a681a686a5a1656593509385328132867152615041762121809340634065a885a652a6967465938543807260725491a2818671827190417621934063409140639496746174907460749072607276212180917696749274)) = box34500_10_gram35_run8 := by decide +kernel

private def box34500_10_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram35_run8.bind (run row34500Orientation.signs 8 0x80515041546065a885a681a686a5a1656593509385328132867152615041762121809340634065a885a652a6967465938543807260725491a28186718271904176219340634091406394967461749074))).map Grid.toRows)
private def box34500_10_gram35_run16 : Option (Grid 11) := box34500_10_gram35_run16Rows.map Grid.ofRows
private theorem box34500_10_gram35_run16_eq : (box34500_10_gram35_run8.bind (run row34500Orientation.signs 8 0x80515041546065a885a681a686a5a1656593509385328132867152615041762121809340634065a885a652a6967465938543807260725491a28186718271904176219340634091406394967461749074)) = box34500_10_gram35_run16 := by decide +kernel

private def box34500_10_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram35_run16.bind (run row34500Orientation.signs 8 0x80515041546065a885a681a686a5a1656593509385328132867152615041762121809340634065a885a652a6967465938543807260725491a281867182719041))).map Grid.toRows)
private def box34500_10_gram35_run24 : Option (Grid 11) := box34500_10_gram35_run24Rows.map Grid.ofRows
private theorem box34500_10_gram35_run24_eq : (box34500_10_gram35_run16.bind (run row34500Orientation.signs 8 0x80515041546065a885a681a686a5a1656593509385328132867152615041762121809340634065a885a652a6967465938543807260725491a281867182719041)) = box34500_10_gram35_run24 := by decide +kernel

private def box34500_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram35_run24.bind (run row34500Orientation.signs 8 0x80515041546065a885a681a686a5a1656593509385328132867152615041762121809340634065a885a652a696746593))).map Grid.toRows)
private def box34500_10_gram35_run32 : Option (Grid 11) := box34500_10_gram35_run32Rows.map Grid.ofRows
private theorem box34500_10_gram35_run32_eq : (box34500_10_gram35_run24.bind (run row34500Orientation.signs 8 0x80515041546065a885a681a686a5a1656593509385328132867152615041762121809340634065a885a652a696746593)) = box34500_10_gram35_run32 := by decide +kernel

private def box34500_10_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram35_run32.bind (run row34500Orientation.signs 8 0x80515041546065a885a681a686a5a16565935093853281328671526150417621))).map Grid.toRows)
private def box34500_10_gram35_run40 : Option (Grid 11) := box34500_10_gram35_run40Rows.map Grid.ofRows
private theorem box34500_10_gram35_run40_eq : (box34500_10_gram35_run32.bind (run row34500Orientation.signs 8 0x80515041546065a885a681a686a5a16565935093853281328671526150417621)) = box34500_10_gram35_run40 := by decide +kernel

private def box34500_10_gram35_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram35_run40.bind (run row34500Orientation.signs 8 0x80515041546065a885a681a686a5a165))).map Grid.toRows)
private def box34500_10_gram35_run48 : Option (Grid 11) := box34500_10_gram35_run48Rows.map Grid.ofRows
private theorem box34500_10_gram35_run48_eq : (box34500_10_gram35_run40.bind (run row34500Orientation.signs 8 0x80515041546065a885a681a686a5a165)) = box34500_10_gram35_run48 := by decide +kernel

private theorem box34500_10_gram35_run : box34500_10_gram33_right.bind (run row34500Orientation.signs 56 0x80515041546065a885a681a686a5a1656593509385328132867152615041762121809340634065a885a652a6967465938543807260725491a281867182719041762193406340914063949674617490746074907260727621218091769674927461748043807276428471827142707140) = box34500_10_gram35_run48 :=
  run_from_eq row34500Orientation.signs 8 48 0x80515041546065a885a681a686a5a1656593509385328132867152615041762121809340634065a885a652a6967465938543807260725491a281867182719041762193406340914063949674617490746074907260727621218091769674927461748043807276428471827142707140 box34500_10_gram35_run0_eq (run_from_eq row34500Orientation.signs 8 40 0x80515041546065a885a681a686a5a1656593509385328132867152615041762121809340634065a885a652a6967465938543807260725491a2818671827190417621934063409140639496746174907460749072607276212180917696749274 box34500_10_gram35_run8_eq (run_from_eq row34500Orientation.signs 8 32 0x80515041546065a885a681a686a5a1656593509385328132867152615041762121809340634065a885a652a6967465938543807260725491a28186718271904176219340634091406394967461749074 box34500_10_gram35_run16_eq (run_from_eq row34500Orientation.signs 8 24 0x80515041546065a885a681a686a5a1656593509385328132867152615041762121809340634065a885a652a6967465938543807260725491a281867182719041 box34500_10_gram35_run24_eq (run_from_eq row34500Orientation.signs 8 16 0x80515041546065a885a681a686a5a1656593509385328132867152615041762121809340634065a885a652a696746593 box34500_10_gram35_run32_eq (run_from_eq row34500Orientation.signs 8 8 0x80515041546065a885a681a686a5a16565935093853281328671526150417621 box34500_10_gram35_run40_eq (box34500_10_gram35_run48_eq))))))

def box34500_10_gram35 : Tree 11 := .close 56 0x80515041546065a885a681a686a5a1656593509385328132867152615041762121809340634065a885a652a6967465938543807260725491a281867182719041762193406340914063949674617490746074907260727621218091769674927461748043807276428471827142707140
private theorem box34500_10_gram35_checked : box34500_10_gram35.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box34500_10_gram35_run (by decide +kernel)

def box34500_10_gram33 : Tree 11 := .split 7 0x8273764242703270734071307320 4 7 (-73693011649734) box34500_10_gram34 box34500_10_gram35
private theorem box34500_10_gram33_checked : box34500_10_gram33.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box34500_10_gram33_run box34500_10_gram33_left_eq box34500_10_gram33_right_eq box34500_10_gram34_checked box34500_10_gram35_checked

def box34500_10_gram29 : Tree 11 := .split 0 0x0 0 7 (173895602054986) box34500_10_gram30 box34500_10_gram33
private theorem box34500_10_gram29_checked : box34500_10_gram29.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box34500_10_gram29_run box34500_10_gram29_left_eq box34500_10_gram29_right_eq box34500_10_gram30_checked box34500_10_gram33_checked

private theorem box34500_10_gram36_run : box34500_10_gram28_right.bind (run row34500Orientation.signs 0 0x0) = box34500_10_gram28_right :=
  run_from_zero row34500Orientation.signs 0 box34500_10_gram28_right

private def box34500_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram28_right 0 0 0 7 (173895602054986) false).map Grid.toRows)
private def box34500_10_gram36_left : Option (Grid 11) := box34500_10_gram36_leftRows.map Grid.ofRows
private theorem box34500_10_gram36_left_eq : splitChild? row34500Orientation.signs box34500_10_gram28_right 0 0 0 7 (173895602054986) false = box34500_10_gram36_left := by decide +kernel

private def box34500_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_10_gram28_right 0 0 0 7 (173895602054986) true).map Grid.toRows)
private def box34500_10_gram36_right : Option (Grid 11) := box34500_10_gram36_rightRows.map Grid.ofRows
private theorem box34500_10_gram36_right_eq : splitChild? row34500Orientation.signs box34500_10_gram28_right 0 0 0 7 (173895602054986) true = box34500_10_gram36_right := by decide +kernel

private def box34500_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram36_left.bind (run row34500Orientation.signs 8 0x61a56593a1828271a26196406340617460749072607276212180827092748043847180418470427071407130))).map Grid.toRows)
private def box34500_10_gram37_run0 : Option (Grid 11) := box34500_10_gram37_run0Rows.map Grid.ofRows
private theorem box34500_10_gram37_run0_eq : (box34500_10_gram36_left.bind (run row34500Orientation.signs 8 0x61a56593a1828271a26196406340617460749072607276212180827092748043847180418470427071407130)) = box34500_10_gram37_run0 := by decide +kernel

private def box34500_10_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram37_run0.bind (run row34500Orientation.signs 8 0x61a56593a1828271a261964063406174607490726072762121808270))).map Grid.toRows)
private def box34500_10_gram37_run8 : Option (Grid 11) := box34500_10_gram37_run8Rows.map Grid.ofRows
private theorem box34500_10_gram37_run8_eq : (box34500_10_gram37_run0.bind (run row34500Orientation.signs 8 0x61a56593a1828271a261964063406174607490726072762121808270)) = box34500_10_gram37_run8 := by decide +kernel

private def box34500_10_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram37_run8.bind (run row34500Orientation.signs 6 0x61a56593a1828271a2619640))).map Grid.toRows)
private def box34500_10_gram37_run16 : Option (Grid 11) := box34500_10_gram37_run16Rows.map Grid.ofRows
private theorem box34500_10_gram37_run16_eq : (box34500_10_gram37_run8.bind (run row34500Orientation.signs 6 0x61a56593a1828271a2619640)) = box34500_10_gram37_run16 := by decide +kernel

private theorem box34500_10_gram37_run : box34500_10_gram36_left.bind (run row34500Orientation.signs 22 0x61a56593a1828271a26196406340617460749072607276212180827092748043847180418470427071407130) = box34500_10_gram37_run16 :=
  run_from_eq row34500Orientation.signs 8 14 0x61a56593a1828271a26196406340617460749072607276212180827092748043847180418470427071407130 box34500_10_gram37_run0_eq (run_from_eq row34500Orientation.signs 8 6 0x61a56593a1828271a261964063406174607490726072762121808270 box34500_10_gram37_run8_eq (box34500_10_gram37_run16_eq))

def box34500_10_gram37 : Tree 11 := .close 22 0x61a56593a1828271a26196406340617460749072607276212180827092748043847180418470427071407130
private theorem box34500_10_gram37_checked : box34500_10_gram37.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box34500_10_gram37_run (by decide +kernel)

private def box34500_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram36_right.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430a3869274617460748143a18290728072607286718271a261a0617621218063408430631052a6427692746174607480726072a28182717621218080438271804132702140847173414270714071307320))).map Grid.toRows)
private def box34500_10_gram38_run0 : Option (Grid 11) := box34500_10_gram38_run0Rows.map Grid.ofRows
private theorem box34500_10_gram38_run0_eq : (box34500_10_gram36_right.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430a3869274617460748143a18290728072607286718271a261a0617621218063408430631052a6427692746174607480726072a28182717621218080438271804132702140847173414270714071307320)) = box34500_10_gram38_run0 := by decide +kernel

private def box34500_10_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram38_run0.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430a3869274617460748143a18290728072607286718271a261a0617621218063408430631052a6427692746174607480726072a281827176212180804382718041))).map Grid.toRows)
private def box34500_10_gram38_run8 : Option (Grid 11) := box34500_10_gram38_run8Rows.map Grid.ofRows
private theorem box34500_10_gram38_run8_eq : (box34500_10_gram38_run0.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430a3869274617460748143a18290728072607286718271a261a0617621218063408430631052a6427692746174607480726072a281827176212180804382718041)) = box34500_10_gram38_run8 := by decide +kernel

private def box34500_10_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram38_run8.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430a3869274617460748143a18290728072607286718271a261a0617621218063408430631052a642769274617460748072))).map Grid.toRows)
private def box34500_10_gram38_run16 : Option (Grid 11) := box34500_10_gram38_run16Rows.map Grid.ofRows
private theorem box34500_10_gram38_run16_eq : (box34500_10_gram38_run8.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430a3869274617460748143a18290728072607286718271a261a0617621218063408430631052a642769274617460748072)) = box34500_10_gram38_run16 := by decide +kernel

private def box34500_10_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram38_run16.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430a3869274617460748143a18290728072607286718271a261a061762121806340))).map Grid.toRows)
private def box34500_10_gram38_run24 : Option (Grid 11) := box34500_10_gram38_run24Rows.map Grid.ofRows
private theorem box34500_10_gram38_run24_eq : (box34500_10_gram38_run16.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430a3869274617460748143a18290728072607286718271a261a061762121806340)) = box34500_10_gram38_run24 := by decide +kernel

private def box34500_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram38_run24.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430a3869274617460748143a18290728072))).map Grid.toRows)
private def box34500_10_gram38_run32 : Option (Grid 11) := box34500_10_gram38_run32Rows.map Grid.ofRows
private theorem box34500_10_gram38_run32_eq : (box34500_10_gram38_run24.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430a3869274617460748143a18290728072)) = box34500_10_gram38_run32 := by decide +kernel

private def box34500_10_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram38_run32.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430))).map Grid.toRows)
private def box34500_10_gram38_run40 : Option (Grid 11) := box34500_10_gram38_run40Rows.map Grid.ofRows
private theorem box34500_10_gram38_run40_eq : (box34500_10_gram38_run32.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430)) = box34500_10_gram38_run40 := by decide +kernel

private def box34500_10_gram38_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram38_run40.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a38290726072))).map Grid.toRows)
private def box34500_10_gram38_run48 : Option (Grid 11) := box34500_10_gram38_run48Rows.map Grid.ofRows
private theorem box34500_10_gram38_run48_eq : (box34500_10_gram38_run40.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a38290726072)) = box34500_10_gram38_run48 := by decide +kernel

private def box34500_10_gram38_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram38_run48.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a36593))).map Grid.toRows)
private def box34500_10_gram38_run56 : Option (Grid 11) := box34500_10_gram38_run56Rows.map Grid.ofRows
private theorem box34500_10_gram38_run56_eq : (box34500_10_gram38_run48.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a36593)) = box34500_10_gram38_run56 := by decide +kernel

private def box34500_10_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram38_run56.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a061))).map Grid.toRows)
private def box34500_10_gram38_run64 : Option (Grid 11) := box34500_10_gram38_run64Rows.map Grid.ofRows
private theorem box34500_10_gram38_run64_eq : (box34500_10_gram38_run56.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a061)) = box34500_10_gram38_run64 := by decide +kernel

private def box34500_10_gram38_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram38_run64.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a9538143))).map Grid.toRows)
private def box34500_10_gram38_run72 : Option (Grid 11) := box34500_10_gram38_run72Rows.map Grid.ofRows
private theorem box34500_10_gram38_run72_eq : (box34500_10_gram38_run64.bind (run row34500Orientation.signs 8 0x108381a28072a15281328271a2612160614060a952a3a293a9538143)) = box34500_10_gram38_run72 := by decide +kernel

private def box34500_10_gram38_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_10_gram38_run72.bind (run row34500Orientation.signs 6 0x108381a28072a15281328271))).map Grid.toRows)
private def box34500_10_gram38_run80 : Option (Grid 11) := box34500_10_gram38_run80Rows.map Grid.ofRows
private theorem box34500_10_gram38_run80_eq : (box34500_10_gram38_run72.bind (run row34500Orientation.signs 6 0x108381a28072a15281328271)) = box34500_10_gram38_run80 := by decide +kernel

private theorem box34500_10_gram38_run : box34500_10_gram36_right.bind (run row34500Orientation.signs 86 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430a3869274617460748143a18290728072607286718271a261a0617621218063408430631052a6427692746174607480726072a28182717621218080438271804132702140847173414270714071307320) = box34500_10_gram38_run80 :=
  run_from_eq row34500Orientation.signs 8 78 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430a3869274617460748143a18290728072607286718271a261a0617621218063408430631052a6427692746174607480726072a28182717621218080438271804132702140847173414270714071307320 box34500_10_gram38_run0_eq (run_from_eq row34500Orientation.signs 8 70 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430a3869274617460748143a18290728072607286718271a261a0617621218063408430631052a6427692746174607480726072a281827176212180804382718041 box34500_10_gram38_run8_eq (run_from_eq row34500Orientation.signs 8 62 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430a3869274617460748143a18290728072607286718271a261a0617621218063408430631052a642769274617460748072 box34500_10_gram38_run16_eq (run_from_eq row34500Orientation.signs 8 54 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430a3869274617460748143a18290728072607286718271a261a061762121806340 box34500_10_gram38_run24_eq (run_from_eq row34500Orientation.signs 8 46 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430a3869274617460748143a18290728072 box34500_10_gram38_run32_eq (run_from_eq row34500Orientation.signs 8 38 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430 box34500_10_gram38_run40_eq (run_from_eq row34500Orientation.signs 8 30 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a38290726072 box34500_10_gram38_run48_eq (run_from_eq row34500Orientation.signs 8 22 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a36593 box34500_10_gram38_run56_eq (run_from_eq row34500Orientation.signs 8 14 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a061 box34500_10_gram38_run64_eq (run_from_eq row34500Orientation.signs 8 6 0x108381a28072a15281328271a2612160614060a952a3a293a9538143 box34500_10_gram38_run72_eq (box34500_10_gram38_run80_eq))))))))))

def box34500_10_gram38 : Tree 11 := .close 86 0x108381a28072a15281328271a2612160614060a952a3a293a95381438043a382907284718271a2615261a06121809640a096a1656174607492a365935293a093a95381438043a3829072607265a184718271a2617621964063408430a3869274617460748143a18290728072607286718271a261a0617621218063408430631052a6427692746174607480726072a28182717621218080438271804132702140847173414270714071307320
private theorem box34500_10_gram38_checked : box34500_10_gram38.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box34500_10_gram38_run (by decide +kernel)

def box34500_10_gram36 : Tree 11 := .split 0 0x0 0 7 (173895602054986) box34500_10_gram37 box34500_10_gram38
private theorem box34500_10_gram36_checked : box34500_10_gram36.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box34500_10_gram36_run box34500_10_gram36_left_eq box34500_10_gram36_right_eq box34500_10_gram37_checked box34500_10_gram38_checked

def box34500_10_gram28 : Tree 11 := .split 0 0x0 4 7 (-48642364048421) box34500_10_gram29 box34500_10_gram36
private theorem box34500_10_gram28_checked : box34500_10_gram28.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box34500_10_gram28_run box34500_10_gram28_left_eq box34500_10_gram28_right_eq box34500_10_gram29_checked box34500_10_gram36_checked

def box34500_10_gram20 : Tree 11 := .split 0 0x0 0 7 (148844954453673) box34500_10_gram21 box34500_10_gram28
private theorem box34500_10_gram20_checked : box34500_10_gram20.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box34500_10_gram20_run box34500_10_gram20_left_eq box34500_10_gram20_right_eq box34500_10_gram21_checked box34500_10_gram28_checked

def box34500_10_gram8 : Tree 11 := .split 0 0x0 4 7 (-98743659251047) box34500_10_gram9 box34500_10_gram20
private theorem box34500_10_gram8_checked : box34500_10_gram8.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box34500_10_gram8_run box34500_10_gram8_left_eq box34500_10_gram8_right_eq box34500_10_gram9_checked box34500_10_gram20_checked

def box34500_10_gram0 : Tree 11 := .split 8 0x321021303210a1655493509391539043 0 7 (98743659251047) box34500_10_gram1 box34500_10_gram8
private theorem box34500_10_gram0_checked : box34500_10_gram0.checkToFrom row34500Orientation.signs (fun _ => false) box34500_10_start = true :=
  Tree.checkToFrom_split_eq box34500_10_gram0_run box34500_10_gram0_left_eq box34500_10_gram0_right_eq box34500_10_gram1_checked box34500_10_gram8_checked

def box34500_10 : CoherenceTree 11 := .box box34500_10_gram0

theorem box34500_10_checked : box34500_10.withAngles row34500Pattern row34500Orientation.signs row34500Cuts
    (fun _ _ => false) (198516384590305, 198946249656300) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34500Pattern) (s := row34500Orientation.signs) (cuts := row34500Cuts)
    (finish := (fun _ _ => false)) (b := (198516384590305, 198946249656300)) (t := box34500_10_gram0)
    box34500_10_start_eq box34500_10_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
