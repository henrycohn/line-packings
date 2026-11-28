module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12442 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12442_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12442Pattern row12442Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12442_0_start : Option (Grid 12) := box12442_0_startRows.map Grid.ofRows
private theorem box12442_0_start_eq : (some (angleStart row12442Pattern row12442Cuts (203787883138514, 204157319045446))) = box12442_0_start := by decide +kernel

private def box12442_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_start.bind (run row12442Orientation.signs 2 0x21303270))).map Grid.toRows)
private def box12442_0_gram0_run0 : Option (Grid 12) := box12442_0_gram0_run0Rows.map Grid.ofRows
private theorem box12442_0_gram0_run0_eq : (box12442_0_start.bind (run row12442Orientation.signs 2 0x21303270)) = box12442_0_gram0_run0 := by decide +kernel

private theorem box12442_0_gram0_run : box12442_0_start.bind (run row12442Orientation.signs 2 0x21303270) = box12442_0_gram0_run0 :=
  box12442_0_gram0_run0_eq

private def box12442_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram0_run0 0 0 4 6 (-108883598559678) false).map Grid.toRows)
private def box12442_0_gram0_left : Option (Grid 12) := box12442_0_gram0_leftRows.map Grid.ofRows
private theorem box12442_0_gram0_left_eq : splitChild? row12442Orientation.signs box12442_0_gram0_run0 0 0 4 6 (-108883598559678) false = box12442_0_gram0_left := by decide +kernel

private def box12442_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram0_run0 0 0 4 6 (-108883598559678) true).map Grid.toRows)
private def box12442_0_gram0_right : Option (Grid 12) := box12442_0_gram0_rightRows.map Grid.ofRows
private theorem box12442_0_gram0_right_eq : splitChild? row12442Orientation.signs box12442_0_gram0_run0 0 0 4 6 (-108883598559678) true = box12442_0_gram0_right := by decide +kernel

private def box12442_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram0_left.bind (run row12442Orientation.signs 2 0x86b46594))).map Grid.toRows)
private def box12442_0_gram1_run0 : Option (Grid 12) := box12442_0_gram1_run0Rows.map Grid.ofRows
private theorem box12442_0_gram1_run0_eq : (box12442_0_gram0_left.bind (run row12442Orientation.signs 2 0x86b46594)) = box12442_0_gram1_run0 := by decide +kernel

private theorem box12442_0_gram1_run : box12442_0_gram0_left.bind (run row12442Orientation.signs 2 0x86b46594) = box12442_0_gram1_run0 :=
  box12442_0_gram1_run0_eq

private def box12442_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram1_run0 0 0 5 6 (82219221017798) false).map Grid.toRows)
private def box12442_0_gram1_left : Option (Grid 12) := box12442_0_gram1_leftRows.map Grid.ofRows
private theorem box12442_0_gram1_left_eq : splitChild? row12442Orientation.signs box12442_0_gram1_run0 0 0 5 6 (82219221017798) false = box12442_0_gram1_left := by decide +kernel

private def box12442_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram1_run0 0 0 5 6 (82219221017798) true).map Grid.toRows)
private def box12442_0_gram1_right : Option (Grid 12) := box12442_0_gram1_rightRows.map Grid.ofRows
private theorem box12442_0_gram1_right_eq : splitChild? row12442Orientation.signs box12442_0_gram1_run0 0 0 5 6 (82219221017798) true = box12442_0_gram1_right := by decide +kernel

private def box12442_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram1_left.bind (run row12442Orientation.signs 3 0xa9b4b952b265))).map Grid.toRows)
private def box12442_0_gram2_run0 : Option (Grid 12) := box12442_0_gram2_run0Rows.map Grid.ofRows
private theorem box12442_0_gram2_run0_eq : (box12442_0_gram1_left.bind (run row12442Orientation.signs 3 0xa9b4b952b265)) = box12442_0_gram2_run0 := by decide +kernel

private theorem box12442_0_gram2_run : box12442_0_gram1_left.bind (run row12442Orientation.signs 3 0xa9b4b952b265) = box12442_0_gram2_run0 :=
  box12442_0_gram2_run0_eq

private def box12442_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram2_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box12442_0_gram2_left : Option (Grid 12) := box12442_0_gram2_leftRows.map Grid.ofRows
private theorem box12442_0_gram2_left_eq : splitChild? row12442Orientation.signs box12442_0_gram2_run0 0 0 4 6 (-156520458802562) false = box12442_0_gram2_left := by decide +kernel

private def box12442_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram2_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box12442_0_gram2_right : Option (Grid 12) := box12442_0_gram2_rightRows.map Grid.ofRows
private theorem box12442_0_gram2_right_eq : splitChild? row12442Orientation.signs box12442_0_gram2_run0 0 0 4 6 (-156520458802562) true = box12442_0_gram2_right := by decide +kernel

private def box12442_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram2_left.bind (run row12442Orientation.signs 19 0x82b4829482438492843243212130321021a992b682b642b68496a27686b4b9a491a4a964b264))).map Grid.toRows)
private def box12442_0_gram3_run0 : Option (Grid 12) := box12442_0_gram3_run0Rows.map Grid.ofRows
private theorem box12442_0_gram3_run0_eq : (box12442_0_gram2_left.bind (run row12442Orientation.signs 19 0x82b4829482438492843243212130321021a992b682b642b68496a27686b4b9a491a4a964b264)) = box12442_0_gram3_run0 := by decide +kernel

private theorem box12442_0_gram3_run : box12442_0_gram2_left.bind (run row12442Orientation.signs 19 0x82b4829482438492843243212130321021a992b682b642b68496a27686b4b9a491a4a964b264) = box12442_0_gram3_run0 :=
  box12442_0_gram3_run0_eq

def box12442_0_gram3 : Tree 12 := .close 19 0x82b4829482438492843243212130321021a992b682b642b68496a27686b4b9a491a4a964b264
private theorem box12442_0_gram3_checked : box12442_0_gram3.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box12442_0_gram3_run (by decide +kernel)

private def box12442_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram2_right.bind (run row12442Orientation.signs 2 0xa276a964))).map Grid.toRows)
private def box12442_0_gram4_run0 : Option (Grid 12) := box12442_0_gram4_run0Rows.map Grid.ofRows
private theorem box12442_0_gram4_run0_eq : (box12442_0_gram2_right.bind (run row12442Orientation.signs 2 0xa276a964)) = box12442_0_gram4_run0 := by decide +kernel

private theorem box12442_0_gram4_run : box12442_0_gram2_right.bind (run row12442Orientation.signs 2 0xa276a964) = box12442_0_gram4_run0 :=
  box12442_0_gram4_run0_eq

private def box12442_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram4_run0 0 0 5 6 (47914549545854) false).map Grid.toRows)
private def box12442_0_gram4_left : Option (Grid 12) := box12442_0_gram4_leftRows.map Grid.ofRows
private theorem box12442_0_gram4_left_eq : splitChild? row12442Orientation.signs box12442_0_gram4_run0 0 0 5 6 (47914549545854) false = box12442_0_gram4_left := by decide +kernel

private def box12442_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram4_run0 0 0 5 6 (47914549545854) true).map Grid.toRows)
private def box12442_0_gram4_right : Option (Grid 12) := box12442_0_gram4_rightRows.map Grid.ofRows
private theorem box12442_0_gram4_right_eq : splitChild? row12442Orientation.signs box12442_0_gram4_run0 0 0 5 6 (47914549545854) true = box12442_0_gram4_right := by decide +kernel

private def box12442_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram4_left.bind (run row12442Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12442_0_gram5_run0 : Option (Grid 12) := box12442_0_gram5_run0Rows.map Grid.ofRows
private theorem box12442_0_gram5_run0_eq : (box12442_0_gram4_left.bind (run row12442Orientation.signs 1 0xb652)) = box12442_0_gram5_run0 := by decide +kernel

private theorem box12442_0_gram5_run : box12442_0_gram4_left.bind (run row12442Orientation.signs 1 0xb652) = box12442_0_gram5_run0 :=
  box12442_0_gram5_run0_eq

def box12442_0_gram5 : Tree 12 := .close 1 0xb652
private theorem box12442_0_gram5_checked : box12442_0_gram5.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box12442_0_gram5_run (by decide +kernel)

private def box12442_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram4_right.bind (run row12442Orientation.signs 32 0x312032bab398a29721b6ba96729561b497a4b183b9a293a2b1a2a392a972a3728172b152b3429732a271a2612130321093b8b398619493729172b342432121303210219797a4b95282b697657465b2654265))).map Grid.toRows)
private def box12442_0_gram6_run0 : Option (Grid 12) := box12442_0_gram6_run0Rows.map Grid.ofRows
private theorem box12442_0_gram6_run0_eq : (box12442_0_gram4_right.bind (run row12442Orientation.signs 32 0x312032bab398a29721b6ba96729561b497a4b183b9a293a2b1a2a392a972a3728172b152b3429732a271a2612130321093b8b398619493729172b342432121303210219797a4b95282b697657465b2654265)) = box12442_0_gram6_run0 := by decide +kernel

private def box12442_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram6_run0.bind (run row12442Orientation.signs 9 0x312032bab398a29721b6ba96729561b497a4))).map Grid.toRows)
private def box12442_0_gram6_run32 : Option (Grid 12) := box12442_0_gram6_run32Rows.map Grid.ofRows
private theorem box12442_0_gram6_run32_eq : (box12442_0_gram6_run0.bind (run row12442Orientation.signs 9 0x312032bab398a29721b6ba96729561b497a4)) = box12442_0_gram6_run32 := by decide +kernel

private theorem box12442_0_gram6_run : box12442_0_gram4_right.bind (run row12442Orientation.signs 41 0x312032bab398a29721b6ba96729561b497a4b183b9a293a2b1a2a392a972a3728172b152b3429732a271a2612130321093b8b398619493729172b342432121303210219797a4b95282b697657465b2654265) = box12442_0_gram6_run32 :=
  run_from_eq row12442Orientation.signs 32 9 0x312032bab398a29721b6ba96729561b497a4b183b9a293a2b1a2a392a972a3728172b152b3429732a271a2612130321093b8b398619493729172b342432121303210219797a4b95282b697657465b2654265 box12442_0_gram6_run0_eq (box12442_0_gram6_run32_eq)

def box12442_0_gram6 : Tree 12 := .close 41 0x312032bab398a29721b6ba96729561b497a4b183b9a293a2b1a2a392a972a3728172b152b3429732a271a2612130321093b8b398619493729172b342432121303210219797a4b95282b697657465b2654265
private theorem box12442_0_gram6_checked : box12442_0_gram6.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box12442_0_gram6_run (by decide +kernel)

def box12442_0_gram4 : Tree 12 := .split 2 0xa276a964 5 6 (47914549545854) box12442_0_gram5 box12442_0_gram6
private theorem box12442_0_gram4_checked : box12442_0_gram4.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box12442_0_gram4_run box12442_0_gram4_left_eq box12442_0_gram4_right_eq box12442_0_gram5_checked box12442_0_gram6_checked

def box12442_0_gram2 : Tree 12 := .split 3 0xa9b4b952b265 4 6 (-156520458802562) box12442_0_gram3 box12442_0_gram4
private theorem box12442_0_gram2_checked : box12442_0_gram2.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box12442_0_gram2_run box12442_0_gram2_left_eq box12442_0_gram2_right_eq box12442_0_gram3_checked box12442_0_gram4_checked

private def box12442_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram1_right.bind (run row12442Orientation.signs 32 0x10535362516263212130321063b8b3982176b97597a4937263726152b34276a1a92197214321213032105176217697a49172617276a121303210a2762176a965617276a1a5715164617276a1213032106194917261522130321051a72197b7a497a451a4a5646495a96574654265))).map Grid.toRows)
private def box12442_0_gram7_run0 : Option (Grid 12) := box12442_0_gram7_run0Rows.map Grid.ofRows
private theorem box12442_0_gram7_run0_eq : (box12442_0_gram1_right.bind (run row12442Orientation.signs 32 0x10535362516263212130321063b8b3982176b97597a4937263726152b34276a1a92197214321213032105176217697a49172617276a121303210a2762176a965617276a1a5715164617276a1213032106194917261522130321051a72197b7a497a451a4a5646495a96574654265)) = box12442_0_gram7_run0 := by decide +kernel

private def box12442_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram7_run0.bind (run row12442Orientation.signs 23 0x10535362516263212130321063b8b3982176b97597a4937263726152b34276a1a921972143212130321051762176))).map Grid.toRows)
private def box12442_0_gram7_run32 : Option (Grid 12) := box12442_0_gram7_run32Rows.map Grid.ofRows
private theorem box12442_0_gram7_run32_eq : (box12442_0_gram7_run0.bind (run row12442Orientation.signs 23 0x10535362516263212130321063b8b3982176b97597a4937263726152b34276a1a921972143212130321051762176)) = box12442_0_gram7_run32 := by decide +kernel

private theorem box12442_0_gram7_run : box12442_0_gram1_right.bind (run row12442Orientation.signs 55 0x10535362516263212130321063b8b3982176b97597a4937263726152b34276a1a92197214321213032105176217697a49172617276a121303210a2762176a965617276a1a5715164617276a1213032106194917261522130321051a72197b7a497a451a4a5646495a96574654265) = box12442_0_gram7_run32 :=
  run_from_eq row12442Orientation.signs 32 23 0x10535362516263212130321063b8b3982176b97597a4937263726152b34276a1a92197214321213032105176217697a49172617276a121303210a2762176a965617276a1a5715164617276a1213032106194917261522130321051a72197b7a497a451a4a5646495a96574654265 box12442_0_gram7_run0_eq (box12442_0_gram7_run32_eq)

def box12442_0_gram7 : Tree 12 := .close 55 0x10535362516263212130321063b8b3982176b97597a4937263726152b34276a1a92197214321213032105176217697a49172617276a121303210a2762176a965617276a1a5715164617276a1213032106194917261522130321051a72197b7a497a451a4a5646495a96574654265
private theorem box12442_0_gram7_checked : box12442_0_gram7.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box12442_0_gram7_run (by decide +kernel)

def box12442_0_gram1 : Tree 12 := .split 2 0x86b46594 5 6 (82219221017798) box12442_0_gram2 box12442_0_gram7
private theorem box12442_0_gram1_checked : box12442_0_gram1.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12442_0_gram1_run box12442_0_gram1_left_eq box12442_0_gram1_right_eq box12442_0_gram2_checked box12442_0_gram7_checked

private theorem box12442_0_gram8_run : box12442_0_gram0_right.bind (run row12442Orientation.signs 0 0x0) = box12442_0_gram0_right :=
  run_from_zero row12442Orientation.signs 0 box12442_0_gram0_right

private def box12442_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram0_right 0 0 5 6 (108883598559678) false).map Grid.toRows)
private def box12442_0_gram8_left : Option (Grid 12) := box12442_0_gram8_leftRows.map Grid.ofRows
private theorem box12442_0_gram8_left_eq : splitChild? row12442Orientation.signs box12442_0_gram0_right 0 0 5 6 (108883598559678) false = box12442_0_gram8_left := by decide +kernel

private def box12442_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram0_right 0 0 5 6 (108883598559678) true).map Grid.toRows)
private def box12442_0_gram8_right : Option (Grid 12) := box12442_0_gram8_rightRows.map Grid.ofRows
private theorem box12442_0_gram8_right_eq : splitChild? row12442Orientation.signs box12442_0_gram0_right 0 0 5 6 (108883598559678) true = box12442_0_gram8_right := by decide +kernel

private def box12442_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram8_left.bind (run row12442Orientation.signs 1 0xb265))).map Grid.toRows)
private def box12442_0_gram9_run0 : Option (Grid 12) := box12442_0_gram9_run0Rows.map Grid.ofRows
private theorem box12442_0_gram9_run0_eq : (box12442_0_gram8_left.bind (run row12442Orientation.signs 1 0xb265)) = box12442_0_gram9_run0 := by decide +kernel

private theorem box12442_0_gram9_run : box12442_0_gram8_left.bind (run row12442Orientation.signs 1 0xb265) = box12442_0_gram9_run0 :=
  box12442_0_gram9_run0_eq

private def box12442_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram9_run0 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box12442_0_gram9_left : Option (Grid 12) := box12442_0_gram9_leftRows.map Grid.ofRows
private theorem box12442_0_gram9_left_eq : splitChild? row12442Orientation.signs box12442_0_gram9_run0 0 0 4 6 (-61246738316794) false = box12442_0_gram9_left := by decide +kernel

private def box12442_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram9_run0 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box12442_0_gram9_right : Option (Grid 12) := box12442_0_gram9_rightRows.map Grid.ofRows
private theorem box12442_0_gram9_right_eq : splitChild? row12442Orientation.signs box12442_0_gram9_run0 0 0 4 6 (-61246738316794) true = box12442_0_gram9_right := by decide +kernel

private def box12442_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram9_left.bind (run row12442Orientation.signs 2 0xb9a4a964))).map Grid.toRows)
private def box12442_0_gram10_run0 : Option (Grid 12) := box12442_0_gram10_run0Rows.map Grid.ofRows
private theorem box12442_0_gram10_run0_eq : (box12442_0_gram9_left.bind (run row12442Orientation.signs 2 0xb9a4a964)) = box12442_0_gram10_run0 := by decide +kernel

private theorem box12442_0_gram10_run : box12442_0_gram9_left.bind (run row12442Orientation.signs 2 0xb9a4a964) = box12442_0_gram10_run0 :=
  box12442_0_gram10_run0_eq

private def box12442_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram10_run0 0 0 5 6 (61246738316794) false).map Grid.toRows)
private def box12442_0_gram10_left : Option (Grid 12) := box12442_0_gram10_leftRows.map Grid.ofRows
private theorem box12442_0_gram10_left_eq : splitChild? row12442Orientation.signs box12442_0_gram10_run0 0 0 5 6 (61246738316794) false = box12442_0_gram10_left := by decide +kernel

private def box12442_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram10_run0 0 0 5 6 (61246738316794) true).map Grid.toRows)
private def box12442_0_gram10_right : Option (Grid 12) := box12442_0_gram10_rightRows.map Grid.ofRows
private theorem box12442_0_gram10_right_eq : splitChild? row12442Orientation.signs box12442_0_gram10_run0 0 0 5 6 (61246738316794) true = box12442_0_gram10_right := by decide +kernel

private def box12442_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram10_left.bind (run row12442Orientation.signs 32 0x921090b892b691a6b965b0626152605251425042904140314321402121304320321021549172426597a4619465b2917242b6b4657465b26565b2403151a7b26597a4a56465b2a5967465b265))).map Grid.toRows)
private def box12442_0_gram11_run0 : Option (Grid 12) := box12442_0_gram11_run0Rows.map Grid.ofRows
private theorem box12442_0_gram11_run0_eq : (box12442_0_gram10_left.bind (run row12442Orientation.signs 32 0x921090b892b691a6b965b0626152605251425042904140314321402121304320321021549172426597a4619465b2917242b6b4657465b26565b2403151a7b26597a4a56465b2a5967465b265)) = box12442_0_gram11_run0 := by decide +kernel

private def box12442_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram11_run0.bind (run row12442Orientation.signs 6 0x921090b892b691a6b965b062))).map Grid.toRows)
private def box12442_0_gram11_run32 : Option (Grid 12) := box12442_0_gram11_run32Rows.map Grid.ofRows
private theorem box12442_0_gram11_run32_eq : (box12442_0_gram11_run0.bind (run row12442Orientation.signs 6 0x921090b892b691a6b965b062)) = box12442_0_gram11_run32 := by decide +kernel

private theorem box12442_0_gram11_run : box12442_0_gram10_left.bind (run row12442Orientation.signs 38 0x921090b892b691a6b965b0626152605251425042904140314321402121304320321021549172426597a4619465b2917242b6b4657465b26565b2403151a7b26597a4a56465b2a5967465b265) = box12442_0_gram11_run32 :=
  run_from_eq row12442Orientation.signs 32 6 0x921090b892b691a6b965b0626152605251425042904140314321402121304320321021549172426597a4619465b2917242b6b4657465b26565b2403151a7b26597a4a56465b2a5967465b265 box12442_0_gram11_run0_eq (box12442_0_gram11_run32_eq)

def box12442_0_gram11 : Tree 12 := .close 38 0x921090b892b691a6b965b0626152605251425042904140314321402121304320321021549172426597a4619465b2917242b6b4657465b26565b2403151a7b26597a4a56465b2a5967465b265
private theorem box12442_0_gram11_checked : box12442_0_gram11.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box12442_0_gram11_run (by decide +kernel)

private def box12442_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram10_right.bind (run row12442Orientation.signs 5 0x6194917297a497657465))).map Grid.toRows)
private def box12442_0_gram12_run0 : Option (Grid 12) := box12442_0_gram12_run0Rows.map Grid.ofRows
private theorem box12442_0_gram12_run0_eq : (box12442_0_gram10_right.bind (run row12442Orientation.signs 5 0x6194917297a497657465)) = box12442_0_gram12_run0 := by decide +kernel

private theorem box12442_0_gram12_run : box12442_0_gram10_right.bind (run row12442Orientation.signs 5 0x6194917297a497657465) = box12442_0_gram12_run0 :=
  box12442_0_gram12_run0_eq

private def box12442_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram12_run0 0 0 4 6 (-85065168438236) false).map Grid.toRows)
private def box12442_0_gram12_left : Option (Grid 12) := box12442_0_gram12_leftRows.map Grid.ofRows
private theorem box12442_0_gram12_left_eq : splitChild? row12442Orientation.signs box12442_0_gram12_run0 0 0 4 6 (-85065168438236) false = box12442_0_gram12_left := by decide +kernel

private def box12442_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram12_run0 0 0 4 6 (-85065168438236) true).map Grid.toRows)
private def box12442_0_gram12_right : Option (Grid 12) := box12442_0_gram12_rightRows.map Grid.ofRows
private theorem box12442_0_gram12_right_eq : splitChild? row12442Orientation.signs box12442_0_gram12_run0 0 0 4 6 (-85065168438236) true = box12442_0_gram12_right := by decide +kernel

private def box12442_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram12_left.bind (run row12442Orientation.signs 29 0x321032bab39821a6a3729372617276a1a271a261213032102197a276b9a497a461522130321051a72197ba96746597a4a1946194a964a5645164))).map Grid.toRows)
private def box12442_0_gram13_run0 : Option (Grid 12) := box12442_0_gram13_run0Rows.map Grid.ofRows
private theorem box12442_0_gram13_run0_eq : (box12442_0_gram12_left.bind (run row12442Orientation.signs 29 0x321032bab39821a6a3729372617276a1a271a261213032102197a276b9a497a461522130321051a72197ba96746597a4a1946194a964a5645164)) = box12442_0_gram13_run0 := by decide +kernel

private theorem box12442_0_gram13_run : box12442_0_gram12_left.bind (run row12442Orientation.signs 29 0x321032bab39821a6a3729372617276a1a271a261213032102197a276b9a497a461522130321051a72197ba96746597a4a1946194a964a5645164) = box12442_0_gram13_run0 :=
  box12442_0_gram13_run0_eq

def box12442_0_gram13 : Tree 12 := .close 29 0x321032bab39821a6a3729372617276a1a271a261213032102197a276b9a497a461522130321051a72197ba96746597a4a1946194a964a5645164
private theorem box12442_0_gram13_checked : box12442_0_gram13.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box12442_0_gram13_run (by decide +kernel)

private def box12442_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram12_right.bind (run row12442Orientation.signs 2 0x6194a964))).map Grid.toRows)
private def box12442_0_gram14_run0 : Option (Grid 12) := box12442_0_gram14_run0Rows.map Grid.ofRows
private theorem box12442_0_gram14_run0_eq : (box12442_0_gram12_right.bind (run row12442Orientation.signs 2 0x6194a964)) = box12442_0_gram14_run0 := by decide +kernel

private theorem box12442_0_gram14_run : box12442_0_gram12_right.bind (run row12442Orientation.signs 2 0x6194a964) = box12442_0_gram14_run0 :=
  box12442_0_gram14_run0_eq

private def box12442_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram14_run0 0 0 5 6 (85065168438236) false).map Grid.toRows)
private def box12442_0_gram14_left : Option (Grid 12) := box12442_0_gram14_leftRows.map Grid.ofRows
private theorem box12442_0_gram14_left_eq : splitChild? row12442Orientation.signs box12442_0_gram14_run0 0 0 5 6 (85065168438236) false = box12442_0_gram14_left := by decide +kernel

private def box12442_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram14_run0 0 0 5 6 (85065168438236) true).map Grid.toRows)
private def box12442_0_gram14_right : Option (Grid 12) := box12442_0_gram14_rightRows.map Grid.ofRows
private theorem box12442_0_gram14_right_eq : splitChild? row12442Orientation.signs box12442_0_gram14_run0 0 0 5 6 (85065168438236) true = box12442_0_gram14_right := by decide +kernel

private def box12442_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram14_left.bind (run row12442Orientation.signs 12 0x51626152514221303210215451a74265a56442b6a596b265))).map Grid.toRows)
private def box12442_0_gram15_run0 : Option (Grid 12) := box12442_0_gram15_run0Rows.map Grid.ofRows
private theorem box12442_0_gram15_run0_eq : (box12442_0_gram14_left.bind (run row12442Orientation.signs 12 0x51626152514221303210215451a74265a56442b6a596b265)) = box12442_0_gram15_run0 := by decide +kernel

private theorem box12442_0_gram15_run : box12442_0_gram14_left.bind (run row12442Orientation.signs 12 0x51626152514221303210215451a74265a56442b6a596b265) = box12442_0_gram15_run0 :=
  box12442_0_gram15_run0_eq

def box12442_0_gram15 : Tree 12 := .close 12 0x51626152514221303210215451a74265a56442b6a596b265
private theorem box12442_0_gram15_checked : box12442_0_gram15.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box12442_0_gram15_run (by decide +kernel)

private def box12442_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram14_right.bind (run row12442Orientation.signs 14 0x215451626152213032102197426597a492b642b6b4657465b2655164))).map Grid.toRows)
private def box12442_0_gram16_run0 : Option (Grid 12) := box12442_0_gram16_run0Rows.map Grid.ofRows
private theorem box12442_0_gram16_run0_eq : (box12442_0_gram14_right.bind (run row12442Orientation.signs 14 0x215451626152213032102197426597a492b642b6b4657465b2655164)) = box12442_0_gram16_run0 := by decide +kernel

private theorem box12442_0_gram16_run : box12442_0_gram14_right.bind (run row12442Orientation.signs 14 0x215451626152213032102197426597a492b642b6b4657465b2655164) = box12442_0_gram16_run0 :=
  box12442_0_gram16_run0_eq

def box12442_0_gram16 : Tree 12 := .close 14 0x215451626152213032102197426597a492b642b6b4657465b2655164
private theorem box12442_0_gram16_checked : box12442_0_gram16.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box12442_0_gram16_run (by decide +kernel)

def box12442_0_gram14 : Tree 12 := .split 2 0x6194a964 5 6 (85065168438236) box12442_0_gram15 box12442_0_gram16
private theorem box12442_0_gram14_checked : box12442_0_gram14.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box12442_0_gram14_run box12442_0_gram14_left_eq box12442_0_gram14_right_eq box12442_0_gram15_checked box12442_0_gram16_checked

def box12442_0_gram12 : Tree 12 := .split 5 0x6194917297a497657465 4 6 (-85065168438236) box12442_0_gram13 box12442_0_gram14
private theorem box12442_0_gram12_checked : box12442_0_gram12.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box12442_0_gram12_run box12442_0_gram12_left_eq box12442_0_gram12_right_eq box12442_0_gram13_checked box12442_0_gram14_checked

def box12442_0_gram10 : Tree 12 := .split 2 0xb9a4a964 5 6 (61246738316794) box12442_0_gram11 box12442_0_gram12
private theorem box12442_0_gram10_checked : box12442_0_gram10.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box12442_0_gram10_run box12442_0_gram10_left_eq box12442_0_gram10_right_eq box12442_0_gram11_checked box12442_0_gram12_checked

private def box12442_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram9_right.bind (run row12442Orientation.signs 16 0x3241432064a9a9644031432064a9a96464a9a964403164a942b6b9a461a4a964))).map Grid.toRows)
private def box12442_0_gram17_run0 : Option (Grid 12) := box12442_0_gram17_run0Rows.map Grid.ofRows
private theorem box12442_0_gram17_run0_eq : (box12442_0_gram9_right.bind (run row12442Orientation.signs 16 0x3241432064a9a9644031432064a9a96464a9a964403164a942b6b9a461a4a964)) = box12442_0_gram17_run0 := by decide +kernel

private theorem box12442_0_gram17_run : box12442_0_gram9_right.bind (run row12442Orientation.signs 16 0x3241432064a9a9644031432064a9a96464a9a964403164a942b6b9a461a4a964) = box12442_0_gram17_run0 :=
  box12442_0_gram17_run0_eq

private def box12442_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram17_run0 0 0 5 6 (61246738316794) false).map Grid.toRows)
private def box12442_0_gram17_left : Option (Grid 12) := box12442_0_gram17_leftRows.map Grid.ofRows
private theorem box12442_0_gram17_left_eq : splitChild? row12442Orientation.signs box12442_0_gram17_run0 0 0 5 6 (61246738316794) false = box12442_0_gram17_left := by decide +kernel

private def box12442_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram17_run0 0 0 5 6 (61246738316794) true).map Grid.toRows)
private def box12442_0_gram17_right : Option (Grid 12) := box12442_0_gram17_rightRows.map Grid.ofRows
private theorem box12442_0_gram17_right_eq : splitChild? row12442Orientation.signs box12442_0_gram17_run0 0 0 5 6 (61246738316794) true = box12442_0_gram17_right := by decide +kernel

private def box12442_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram17_left.bind (run row12442Orientation.signs 6 0x3120215451a742b6a596b265))).map Grid.toRows)
private def box12442_0_gram18_run0 : Option (Grid 12) := box12442_0_gram18_run0Rows.map Grid.ofRows
private theorem box12442_0_gram18_run0_eq : (box12442_0_gram17_left.bind (run row12442Orientation.signs 6 0x3120215451a742b6a596b265)) = box12442_0_gram18_run0 := by decide +kernel

private theorem box12442_0_gram18_run : box12442_0_gram17_left.bind (run row12442Orientation.signs 6 0x3120215451a742b6a596b265) = box12442_0_gram18_run0 :=
  box12442_0_gram18_run0_eq

def box12442_0_gram18 : Tree 12 := .close 6 0x3120215451a742b6a596b265
private theorem box12442_0_gram18_checked : box12442_0_gram18.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box12442_0_gram18_run (by decide +kernel)

private def box12442_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram17_right.bind (run row12442Orientation.signs 27 0x652121303210219591645164915261522130321051a792b695a4b964a564516421546152213051a7a596426551a4a564956432412130))).map Grid.toRows)
private def box12442_0_gram19_run0 : Option (Grid 12) := box12442_0_gram19_run0Rows.map Grid.ofRows
private theorem box12442_0_gram19_run0_eq : (box12442_0_gram17_right.bind (run row12442Orientation.signs 27 0x652121303210219591645164915261522130321051a792b695a4b964a564516421546152213051a7a596426551a4a564956432412130)) = box12442_0_gram19_run0 := by decide +kernel

private theorem box12442_0_gram19_run : box12442_0_gram17_right.bind (run row12442Orientation.signs 27 0x652121303210219591645164915261522130321051a792b695a4b964a564516421546152213051a7a596426551a4a564956432412130) = box12442_0_gram19_run0 :=
  box12442_0_gram19_run0_eq

def box12442_0_gram19 : Tree 12 := .close 27 0x652121303210219591645164915261522130321051a792b695a4b964a564516421546152213051a7a596426551a4a564956432412130
private theorem box12442_0_gram19_checked : box12442_0_gram19.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box12442_0_gram19_run (by decide +kernel)

def box12442_0_gram17 : Tree 12 := .split 16 0x3241432064a9a9644031432064a9a96464a9a964403164a942b6b9a461a4a964 5 6 (61246738316794) box12442_0_gram18 box12442_0_gram19
private theorem box12442_0_gram17_checked : box12442_0_gram17.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box12442_0_gram17_run box12442_0_gram17_left_eq box12442_0_gram17_right_eq box12442_0_gram18_checked box12442_0_gram19_checked

def box12442_0_gram9 : Tree 12 := .split 1 0xb265 4 6 (-61246738316794) box12442_0_gram10 box12442_0_gram17
private theorem box12442_0_gram9_checked : box12442_0_gram9.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box12442_0_gram9_run box12442_0_gram9_left_eq box12442_0_gram9_right_eq box12442_0_gram10_checked box12442_0_gram17_checked

private theorem box12442_0_gram20_run : box12442_0_gram8_right.bind (run row12442Orientation.signs 0 0x0) = box12442_0_gram8_right :=
  run_from_zero row12442Orientation.signs 0 box12442_0_gram8_right

private def box12442_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram8_right 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box12442_0_gram20_left : Option (Grid 12) := box12442_0_gram20_leftRows.map Grid.ofRows
private theorem box12442_0_gram20_left_eq : splitChild? row12442Orientation.signs box12442_0_gram8_right 0 0 4 6 (-61246738316794) false = box12442_0_gram20_left := by decide +kernel

private def box12442_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_0_gram8_right 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box12442_0_gram20_right : Option (Grid 12) := box12442_0_gram20_rightRows.map Grid.ofRows
private theorem box12442_0_gram20_right_eq : splitChild? row12442Orientation.signs box12442_0_gram8_right 0 0 4 6 (-61246738316794) true = box12442_0_gram20_right := by decide +kernel

private def box12442_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram20_left.bind (run row12442Orientation.signs 24 0x76517621652121303210517621766172516276a1619491726152213032106597219797a451a79765746551a4a964a564))).map Grid.toRows)
private def box12442_0_gram21_run0 : Option (Grid 12) := box12442_0_gram21_run0Rows.map Grid.ofRows
private theorem box12442_0_gram21_run0_eq : (box12442_0_gram20_left.bind (run row12442Orientation.signs 24 0x76517621652121303210517621766172516276a1619491726152213032106597219797a451a79765746551a4a964a564)) = box12442_0_gram21_run0 := by decide +kernel

private theorem box12442_0_gram21_run : box12442_0_gram20_left.bind (run row12442Orientation.signs 24 0x76517621652121303210517621766172516276a1619491726152213032106597219797a451a79765746551a4a964a564) = box12442_0_gram21_run0 :=
  box12442_0_gram21_run0_eq

def box12442_0_gram21 : Tree 12 := .close 24 0x76517621652121303210517621766172516276a1619491726152213032106597219797a451a79765746551a4a964a564
private theorem box12442_0_gram21_checked : box12442_0_gram21.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box12442_0_gram21_run (by decide +kernel)

private def box12442_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_0_gram20_right.bind (run row12442Orientation.signs 23 0x312021a6a276617551626152a27176212130321065a92176a96476546152a57165a964a951a761a451a4a964a564))).map Grid.toRows)
private def box12442_0_gram22_run0 : Option (Grid 12) := box12442_0_gram22_run0Rows.map Grid.ofRows
private theorem box12442_0_gram22_run0_eq : (box12442_0_gram20_right.bind (run row12442Orientation.signs 23 0x312021a6a276617551626152a27176212130321065a92176a96476546152a57165a964a951a761a451a4a964a564)) = box12442_0_gram22_run0 := by decide +kernel

private theorem box12442_0_gram22_run : box12442_0_gram20_right.bind (run row12442Orientation.signs 23 0x312021a6a276617551626152a27176212130321065a92176a96476546152a57165a964a951a761a451a4a964a564) = box12442_0_gram22_run0 :=
  box12442_0_gram22_run0_eq

def box12442_0_gram22 : Tree 12 := .close 23 0x312021a6a276617551626152a27176212130321065a92176a96476546152a57165a964a951a761a451a4a964a564
private theorem box12442_0_gram22_checked : box12442_0_gram22.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box12442_0_gram22_run (by decide +kernel)

def box12442_0_gram20 : Tree 12 := .split 0 0x0 4 6 (-61246738316794) box12442_0_gram21 box12442_0_gram22
private theorem box12442_0_gram20_checked : box12442_0_gram20.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box12442_0_gram20_run box12442_0_gram20_left_eq box12442_0_gram20_right_eq box12442_0_gram21_checked box12442_0_gram22_checked

def box12442_0_gram8 : Tree 12 := .split 0 0x0 5 6 (108883598559678) box12442_0_gram9 box12442_0_gram20
private theorem box12442_0_gram8_checked : box12442_0_gram8.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12442_0_gram8_run box12442_0_gram8_left_eq box12442_0_gram8_right_eq box12442_0_gram9_checked box12442_0_gram20_checked

def box12442_0_gram0 : Tree 12 := .split 2 0x21303270 4 6 (-108883598559678) box12442_0_gram1 box12442_0_gram8
private theorem box12442_0_gram0_checked : box12442_0_gram0.checkToFrom row12442Orientation.signs (fun _ => false) box12442_0_start = true :=
  Tree.checkToFrom_split_eq box12442_0_gram0_run box12442_0_gram0_left_eq box12442_0_gram0_right_eq box12442_0_gram1_checked box12442_0_gram8_checked

def box12442_0 : CoherenceTree 12 := .box box12442_0_gram0

theorem box12442_0_checked : box12442_0.withAngles row12442Pattern row12442Orientation.signs row12442Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12442Pattern) (s := row12442Orientation.signs) (cuts := row12442Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12442_0_gram0)
    box12442_0_start_eq box12442_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
