module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11105 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11105_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11105Pattern row11105Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11105_1_start : Option (Grid 12) := box11105_1_startRows.map Grid.ofRows
private theorem box11105_1_start_eq : (some (angleStart row11105Pattern row11105Cuts (204157319045446, 204526754952379))) = box11105_1_start := by decide +kernel

private def box11105_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_1_start.bind (run row11105Orientation.signs 11 0xa3b7b3a721404310a3b7b3a74021a3b797a472a4a674))).map Grid.toRows)
private def box11105_1_gram0_run0 : Option (Grid 12) := box11105_1_gram0_run0Rows.map Grid.ofRows
private theorem box11105_1_gram0_run0_eq : (box11105_1_start.bind (run row11105Orientation.signs 11 0xa3b7b3a721404310a3b7b3a74021a3b797a472a4a674)) = box11105_1_gram0_run0 := by decide +kernel

private theorem box11105_1_gram0_run : box11105_1_start.bind (run row11105Orientation.signs 11 0xa3b7b3a721404310a3b7b3a74021a3b797a472a4a674) = box11105_1_gram0_run0 :=
  box11105_1_gram0_run0_eq

private def box11105_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_1_gram0_run0 0 0 4 5 (112005162850217) false).map Grid.toRows)
private def box11105_1_gram0_left : Option (Grid 12) := box11105_1_gram0_leftRows.map Grid.ofRows
private theorem box11105_1_gram0_left_eq : splitChild? row11105Orientation.signs box11105_1_gram0_run0 0 0 4 5 (112005162850217) false = box11105_1_gram0_left := by decide +kernel

private def box11105_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_1_gram0_run0 0 0 4 5 (112005162850217) true).map Grid.toRows)
private def box11105_1_gram0_right : Option (Grid 12) := box11105_1_gram0_rightRows.map Grid.ofRows
private theorem box11105_1_gram0_right_eq : splitChild? row11105Orientation.signs box11105_1_gram0_run0 0 0 4 5 (112005162850217) true = box11105_1_gram0_right := by decide +kernel

private def box11105_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_1_gram0_left.bind (run row11105Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box11105_1_gram1_run0 : Option (Grid 12) := box11105_1_gram1_run0Rows.map Grid.ofRows
private theorem box11105_1_gram1_run0_eq : (box11105_1_gram0_left.bind (run row11105Orientation.signs 1 0x76ba)) = box11105_1_gram1_run0 := by decide +kernel

private theorem box11105_1_gram1_run : box11105_1_gram0_left.bind (run row11105Orientation.signs 1 0x76ba) = box11105_1_gram1_run0 :=
  box11105_1_gram1_run0_eq

private def box11105_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_1_gram1_run0 0 0 6 10 (-107831846126753) false).map Grid.toRows)
private def box11105_1_gram1_left : Option (Grid 12) := box11105_1_gram1_leftRows.map Grid.ofRows
private theorem box11105_1_gram1_left_eq : splitChild? row11105Orientation.signs box11105_1_gram1_run0 0 0 6 10 (-107831846126753) false = box11105_1_gram1_left := by decide +kernel

private def box11105_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_1_gram1_run0 0 0 6 10 (-107831846126753) true).map Grid.toRows)
private def box11105_1_gram1_right : Option (Grid 12) := box11105_1_gram1_rightRows.map Grid.ofRows
private theorem box11105_1_gram1_right_eq : splitChild? row11105Orientation.signs box11105_1_gram1_run0 0 0 6 10 (-107831846126753) true = box11105_1_gram1_right := by decide +kernel

private def box11105_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_1_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7))).map Grid.toRows)
private def box11105_1_gram2_run0 : Option (Grid 12) := box11105_1_gram2_run0Rows.map Grid.ofRows
private theorem box11105_1_gram2_run0_eq : (box11105_1_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7)) = box11105_1_gram2_run0 := by decide +kernel

private theorem box11105_1_gram2_run : box11105_1_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7) = box11105_1_gram2_run0 :=
  box11105_1_gram2_run0_eq

def box11105_1_gram2 : Tree 12 := .close 5 0xa7b676baa6b776baa6b7
private theorem box11105_1_gram2_checked : box11105_1_gram2.checkToFrom row11105Orientation.signs (fun _ => false) box11105_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box11105_1_gram2_run (by decide +kernel)

private def box11105_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_1_gram1_right.bind (run row11105Orientation.signs 2 0x76bab4a6))).map Grid.toRows)
private def box11105_1_gram3_run0 : Option (Grid 12) := box11105_1_gram3_run0Rows.map Grid.ofRows
private theorem box11105_1_gram3_run0_eq : (box11105_1_gram1_right.bind (run row11105Orientation.signs 2 0x76bab4a6)) = box11105_1_gram3_run0 := by decide +kernel

private theorem box11105_1_gram3_run : box11105_1_gram1_right.bind (run row11105Orientation.signs 2 0x76bab4a6) = box11105_1_gram3_run0 :=
  box11105_1_gram3_run0_eq

private def box11105_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_1_gram3_run0 0 0 4 5 (65744366799136) false).map Grid.toRows)
private def box11105_1_gram3_left : Option (Grid 12) := box11105_1_gram3_leftRows.map Grid.ofRows
private theorem box11105_1_gram3_left_eq : splitChild? row11105Orientation.signs box11105_1_gram3_run0 0 0 4 5 (65744366799136) false = box11105_1_gram3_left := by decide +kernel

private def box11105_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_1_gram3_run0 0 0 4 5 (65744366799136) true).map Grid.toRows)
private def box11105_1_gram3_right : Option (Grid 12) := box11105_1_gram3_rightRows.map Grid.ofRows
private theorem box11105_1_gram3_right_eq : splitChild? row11105Orientation.signs box11105_1_gram3_run0 0 0 4 5 (65744366799136) true = box11105_1_gram3_right := by decide +kernel

private def box11105_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_1_gram3_left.bind (run row11105Orientation.signs 32 0x21b55174b154b463b2637163637251427432b1326321432121303210b3a7b276639421747254b154a372437275425142726172414321213032102174725472b675a4b254a254))).map Grid.toRows)
private def box11105_1_gram4_run0 : Option (Grid 12) := box11105_1_gram4_run0Rows.map Grid.ofRows
private theorem box11105_1_gram4_run0_eq : (box11105_1_gram3_left.bind (run row11105Orientation.signs 32 0x21b55174b154b463b2637163637251427432b1326321432121303210b3a7b276639421747254b154a372437275425142726172414321213032102174725472b675a4b254a254)) = box11105_1_gram4_run0 := by decide +kernel

private def box11105_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_1_gram4_run0.bind (run row11105Orientation.signs 3 0x21b55174b154))).map Grid.toRows)
private def box11105_1_gram4_run32 : Option (Grid 12) := box11105_1_gram4_run32Rows.map Grid.ofRows
private theorem box11105_1_gram4_run32_eq : (box11105_1_gram4_run0.bind (run row11105Orientation.signs 3 0x21b55174b154)) = box11105_1_gram4_run32 := by decide +kernel

private theorem box11105_1_gram4_run : box11105_1_gram3_left.bind (run row11105Orientation.signs 35 0x21b55174b154b463b2637163637251427432b1326321432121303210b3a7b276639421747254b154a372437275425142726172414321213032102174725472b675a4b254a254) = box11105_1_gram4_run32 :=
  run_from_eq row11105Orientation.signs 32 3 0x21b55174b154b463b2637163637251427432b1326321432121303210b3a7b276639421747254b154a372437275425142726172414321213032102174725472b675a4b254a254 box11105_1_gram4_run0_eq (box11105_1_gram4_run32_eq)

def box11105_1_gram4 : Tree 12 := .close 35 0x21b55174b154b463b2637163637251427432b1326321432121303210b3a7b276639421747254b154a372437275425142726172414321213032102174725472b675a4b254a254
private theorem box11105_1_gram4_checked : box11105_1_gram4.checkToFrom row11105Orientation.signs (fun _ => false) box11105_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box11105_1_gram4_run (by decide +kernel)

private def box11105_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_1_gram3_right.bind (run row11105Orientation.signs 7 0x2130321021303210217472a5a254))).map Grid.toRows)
private def box11105_1_gram5_run0 : Option (Grid 12) := box11105_1_gram5_run0Rows.map Grid.ofRows
private theorem box11105_1_gram5_run0_eq : (box11105_1_gram3_right.bind (run row11105Orientation.signs 7 0x2130321021303210217472a5a254)) = box11105_1_gram5_run0 := by decide +kernel

private theorem box11105_1_gram5_run : box11105_1_gram3_right.bind (run row11105Orientation.signs 7 0x2130321021303210217472a5a254) = box11105_1_gram5_run0 :=
  box11105_1_gram5_run0_eq

private def box11105_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_1_gram5_run0 0 0 6 10 (-76785830840030) false).map Grid.toRows)
private def box11105_1_gram5_left : Option (Grid 12) := box11105_1_gram5_leftRows.map Grid.ofRows
private theorem box11105_1_gram5_left_eq : splitChild? row11105Orientation.signs box11105_1_gram5_run0 0 0 6 10 (-76785830840030) false = box11105_1_gram5_left := by decide +kernel

private def box11105_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_1_gram5_run0 0 0 6 10 (-76785830840030) true).map Grid.toRows)
private def box11105_1_gram5_right : Option (Grid 12) := box11105_1_gram5_rightRows.map Grid.ofRows
private theorem box11105_1_gram5_right_eq : splitChild? row11105Orientation.signs box11105_1_gram5_run0 0 0 6 10 (-76785830840030) true = box11105_1_gram5_right := by decide +kernel

private def box11105_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_1_gram5_left.bind (run row11105Orientation.signs 9 0xa17675a451a4617497ba76ba74bab4a6a964))).map Grid.toRows)
private def box11105_1_gram6_run0 : Option (Grid 12) := box11105_1_gram6_run0Rows.map Grid.ofRows
private theorem box11105_1_gram6_run0_eq : (box11105_1_gram5_left.bind (run row11105Orientation.signs 9 0xa17675a451a4617497ba76ba74bab4a6a964)) = box11105_1_gram6_run0 := by decide +kernel

private theorem box11105_1_gram6_run : box11105_1_gram5_left.bind (run row11105Orientation.signs 9 0xa17675a451a4617497ba76ba74bab4a6a964) = box11105_1_gram6_run0 :=
  box11105_1_gram6_run0_eq

private def box11105_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_1_gram6_run0 0 0 4 5 (88874764824676) false).map Grid.toRows)
private def box11105_1_gram6_left : Option (Grid 12) := box11105_1_gram6_leftRows.map Grid.ofRows
private theorem box11105_1_gram6_left_eq : splitChild? row11105Orientation.signs box11105_1_gram6_run0 0 0 4 5 (88874764824676) false = box11105_1_gram6_left := by decide +kernel

private def box11105_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_1_gram6_run0 0 0 4 5 (88874764824676) true).map Grid.toRows)
private def box11105_1_gram6_right : Option (Grid 12) := box11105_1_gram6_rightRows.map Grid.ofRows
private theorem box11105_1_gram6_right_eq : splitChild? row11105Orientation.signs box11105_1_gram6_run0 0 0 4 5 (88874764824676) true = box11105_1_gram6_right := by decide +kernel

private def box11105_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_1_gram6_left.bind (run row11105Orientation.signs 19 0x9783875393a2a372754272615341724143212130321072b692a651a421a4b254a254a1545142))).map Grid.toRows)
private def box11105_1_gram7_run0 : Option (Grid 12) := box11105_1_gram7_run0Rows.map Grid.ofRows
private theorem box11105_1_gram7_run0_eq : (box11105_1_gram6_left.bind (run row11105Orientation.signs 19 0x9783875393a2a372754272615341724143212130321072b692a651a421a4b254a254a1545142)) = box11105_1_gram7_run0 := by decide +kernel

private theorem box11105_1_gram7_run : box11105_1_gram6_left.bind (run row11105Orientation.signs 19 0x9783875393a2a372754272615341724143212130321072b692a651a421a4b254a254a1545142) = box11105_1_gram7_run0 :=
  box11105_1_gram7_run0_eq

def box11105_1_gram7 : Tree 12 := .close 19 0x9783875393a2a372754272615341724143212130321072b692a651a421a4b254a254a1545142
private theorem box11105_1_gram7_checked : box11105_1_gram7.checkToFrom row11105Orientation.signs (fun _ => false) box11105_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box11105_1_gram7_run (by decide +kernel)

private def box11105_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_1_gram6_right.bind (run row11105Orientation.signs 15 0x9783875393a275427261534172412130321092a672a551a421a4a254a154))).map Grid.toRows)
private def box11105_1_gram8_run0 : Option (Grid 12) := box11105_1_gram8_run0Rows.map Grid.ofRows
private theorem box11105_1_gram8_run0_eq : (box11105_1_gram6_right.bind (run row11105Orientation.signs 15 0x9783875393a275427261534172412130321092a672a551a421a4a254a154)) = box11105_1_gram8_run0 := by decide +kernel

private theorem box11105_1_gram8_run : box11105_1_gram6_right.bind (run row11105Orientation.signs 15 0x9783875393a275427261534172412130321092a672a551a421a4a254a154) = box11105_1_gram8_run0 :=
  box11105_1_gram8_run0_eq

def box11105_1_gram8 : Tree 12 := .close 15 0x9783875393a275427261534172412130321092a672a551a421a4a254a154
private theorem box11105_1_gram8_checked : box11105_1_gram8.checkToFrom row11105Orientation.signs (fun _ => false) box11105_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box11105_1_gram8_run (by decide +kernel)

def box11105_1_gram6 : Tree 12 := .split 9 0xa17675a451a4617497ba76ba74bab4a6a964 4 5 (88874764824676) box11105_1_gram7 box11105_1_gram8
private theorem box11105_1_gram6_checked : box11105_1_gram6.checkToFrom row11105Orientation.signs (fun _ => false) box11105_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box11105_1_gram6_run box11105_1_gram6_left_eq box11105_1_gram6_right_eq box11105_1_gram7_checked box11105_1_gram8_checked

private def box11105_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_1_gram5_right.bind (run row11105Orientation.signs 27 0x976497839342876143212130321076ba74bab4a692a6217681b572a575a4b1a451a4a674a1746174b85474bab8a9b4a676a4a964a164))).map Grid.toRows)
private def box11105_1_gram9_run0 : Option (Grid 12) := box11105_1_gram9_run0Rows.map Grid.ofRows
private theorem box11105_1_gram9_run0_eq : (box11105_1_gram5_right.bind (run row11105Orientation.signs 27 0x976497839342876143212130321076ba74bab4a692a6217681b572a575a4b1a451a4a674a1746174b85474bab8a9b4a676a4a964a164)) = box11105_1_gram9_run0 := by decide +kernel

private theorem box11105_1_gram9_run : box11105_1_gram5_right.bind (run row11105Orientation.signs 27 0x976497839342876143212130321076ba74bab4a692a6217681b572a575a4b1a451a4a674a1746174b85474bab8a9b4a676a4a964a164) = box11105_1_gram9_run0 :=
  box11105_1_gram9_run0_eq

def box11105_1_gram9 : Tree 12 := .close 27 0x976497839342876143212130321076ba74bab4a692a6217681b572a575a4b1a451a4a674a1746174b85474bab8a9b4a676a4a964a164
private theorem box11105_1_gram9_checked : box11105_1_gram9.checkToFrom row11105Orientation.signs (fun _ => false) box11105_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box11105_1_gram9_run (by decide +kernel)

def box11105_1_gram5 : Tree 12 := .split 7 0x2130321021303210217472a5a254 6 10 (-76785830840030) box11105_1_gram6 box11105_1_gram9
private theorem box11105_1_gram5_checked : box11105_1_gram5.checkToFrom row11105Orientation.signs (fun _ => false) box11105_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box11105_1_gram5_run box11105_1_gram5_left_eq box11105_1_gram5_right_eq box11105_1_gram6_checked box11105_1_gram9_checked

def box11105_1_gram3 : Tree 12 := .split 2 0x76bab4a6 4 5 (65744366799136) box11105_1_gram4 box11105_1_gram5
private theorem box11105_1_gram3_checked : box11105_1_gram3.checkToFrom row11105Orientation.signs (fun _ => false) box11105_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box11105_1_gram3_run box11105_1_gram3_left_eq box11105_1_gram3_right_eq box11105_1_gram4_checked box11105_1_gram5_checked

def box11105_1_gram1 : Tree 12 := .split 1 0x76ba 6 10 (-107831846126753) box11105_1_gram2 box11105_1_gram3
private theorem box11105_1_gram1_checked : box11105_1_gram1.checkToFrom row11105Orientation.signs (fun _ => false) box11105_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11105_1_gram1_run box11105_1_gram1_left_eq box11105_1_gram1_right_eq box11105_1_gram2_checked box11105_1_gram3_checked

private def box11105_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_1_gram0_right.bind (run row11105Orientation.signs 19 0xa6b776baa6b776baa6b776baa6b7549693b586942164845265425342504276ba42a582549542))).map Grid.toRows)
private def box11105_1_gram10_run0 : Option (Grid 12) := box11105_1_gram10_run0Rows.map Grid.ofRows
private theorem box11105_1_gram10_run0_eq : (box11105_1_gram0_right.bind (run row11105Orientation.signs 19 0xa6b776baa6b776baa6b776baa6b7549693b586942164845265425342504276ba42a582549542)) = box11105_1_gram10_run0 := by decide +kernel

private theorem box11105_1_gram10_run : box11105_1_gram0_right.bind (run row11105Orientation.signs 19 0xa6b776baa6b776baa6b776baa6b7549693b586942164845265425342504276ba42a582549542) = box11105_1_gram10_run0 :=
  box11105_1_gram10_run0_eq

private def box11105_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_1_gram10_run0 0 0 6 10 (-107831846126753) false).map Grid.toRows)
private def box11105_1_gram10_left : Option (Grid 12) := box11105_1_gram10_leftRows.map Grid.ofRows
private theorem box11105_1_gram10_left_eq : splitChild? row11105Orientation.signs box11105_1_gram10_run0 0 0 6 10 (-107831846126753) false = box11105_1_gram10_left := by decide +kernel

private def box11105_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_1_gram10_run0 0 0 6 10 (-107831846126753) true).map Grid.toRows)
private def box11105_1_gram10_right : Option (Grid 12) := box11105_1_gram10_rightRows.map Grid.ofRows
private theorem box11105_1_gram10_right_eq : splitChild? row11105Orientation.signs box11105_1_gram10_run0 0 0 6 10 (-107831846126753) true = box11105_1_gram10_right := by decide +kernel

private def box11105_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_1_gram10_left.bind (run row11105Orientation.signs 16 0xa67376ba63ba63a9a6b7a3b763b7b3a776ba93bab3a9a3b793b5b39595a4a964))).map Grid.toRows)
private def box11105_1_gram11_run0 : Option (Grid 12) := box11105_1_gram11_run0Rows.map Grid.ofRows
private theorem box11105_1_gram11_run0_eq : (box11105_1_gram10_left.bind (run row11105Orientation.signs 16 0xa67376ba63ba63a9a6b7a3b763b7b3a776ba93bab3a9a3b793b5b39595a4a964)) = box11105_1_gram11_run0 := by decide +kernel

private theorem box11105_1_gram11_run : box11105_1_gram10_left.bind (run row11105Orientation.signs 16 0xa67376ba63ba63a9a6b7a3b763b7b3a776ba93bab3a9a3b793b5b39595a4a964) = box11105_1_gram11_run0 :=
  box11105_1_gram11_run0_eq

def box11105_1_gram11 : Tree 12 := .close 16 0xa67376ba63ba63a9a6b7a3b763b7b3a776ba93bab3a9a3b793b5b39595a4a964
private theorem box11105_1_gram11_checked : box11105_1_gram11.checkToFrom row11105Orientation.signs (fun _ => false) box11105_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box11105_1_gram11_run (by decide +kernel)

private def box11105_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_1_gram10_right.bind (run row11105Orientation.signs 15 0xa7b676949783876176ba93b5a6748152531074bab4a695a451a4a964a164))).map Grid.toRows)
private def box11105_1_gram12_run0 : Option (Grid 12) := box11105_1_gram12_run0Rows.map Grid.ofRows
private theorem box11105_1_gram12_run0_eq : (box11105_1_gram10_right.bind (run row11105Orientation.signs 15 0xa7b676949783876176ba93b5a6748152531074bab4a695a451a4a964a164)) = box11105_1_gram12_run0 := by decide +kernel

private theorem box11105_1_gram12_run : box11105_1_gram10_right.bind (run row11105Orientation.signs 15 0xa7b676949783876176ba93b5a6748152531074bab4a695a451a4a964a164) = box11105_1_gram12_run0 :=
  box11105_1_gram12_run0_eq

def box11105_1_gram12 : Tree 12 := .close 15 0xa7b676949783876176ba93b5a6748152531074bab4a695a451a4a964a164
private theorem box11105_1_gram12_checked : box11105_1_gram12.checkToFrom row11105Orientation.signs (fun _ => false) box11105_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box11105_1_gram12_run (by decide +kernel)

def box11105_1_gram10 : Tree 12 := .split 19 0xa6b776baa6b776baa6b776baa6b7549693b586942164845265425342504276ba42a582549542 6 10 (-107831846126753) box11105_1_gram11 box11105_1_gram12
private theorem box11105_1_gram10_checked : box11105_1_gram10.checkToFrom row11105Orientation.signs (fun _ => false) box11105_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11105_1_gram10_run box11105_1_gram10_left_eq box11105_1_gram10_right_eq box11105_1_gram11_checked box11105_1_gram12_checked

def box11105_1_gram0 : Tree 12 := .split 11 0xa3b7b3a721404310a3b7b3a74021a3b797a472a4a674 4 5 (112005162850217) box11105_1_gram1 box11105_1_gram10
private theorem box11105_1_gram0_checked : box11105_1_gram0.checkToFrom row11105Orientation.signs (fun _ => false) box11105_1_start = true :=
  Tree.checkToFrom_split_eq box11105_1_gram0_run box11105_1_gram0_left_eq box11105_1_gram0_right_eq box11105_1_gram1_checked box11105_1_gram10_checked

def box11105_1 : CoherenceTree 12 := .box box11105_1_gram0

theorem box11105_1_checked : box11105_1.withAngles row11105Pattern row11105Orientation.signs row11105Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11105Pattern) (s := row11105Orientation.signs) (cuts := row11105Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11105_1_gram0)
    box11105_1_start_eq box11105_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
