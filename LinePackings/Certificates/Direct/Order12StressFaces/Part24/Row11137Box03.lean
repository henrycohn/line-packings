module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11137 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11137_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11137Pattern row11137Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11137_3_start : Option (Grid 12) := box11137_3_startRows.map Grid.ofRows
private theorem box11137_3_start_eq : (some (angleStart row11137Pattern row11137Cuts (204896190859312, 205265626766245))) = box11137_3_start := by decide +kernel

private def box11137_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_3_start.bind (run row11137Orientation.signs 18 0x40216597a187a2b5b29551a381434381b3a895b7b3a753a7ba9782a493846384b184a083))).map Grid.toRows)
private def box11137_3_gram0_run0 : Option (Grid 12) := box11137_3_gram0_run0Rows.map Grid.ofRows
private theorem box11137_3_gram0_run0_eq : (box11137_3_start.bind (run row11137Orientation.signs 18 0x40216597a187a2b5b29551a381434381b3a895b7b3a753a7ba9782a493846384b184a083)) = box11137_3_gram0_run0 := by decide +kernel

private theorem box11137_3_gram0_run : box11137_3_start.bind (run row11137Orientation.signs 18 0x40216597a187a2b5b29551a381434381b3a895b7b3a753a7ba9782a493846384b184a083) = box11137_3_gram0_run0 :=
  box11137_3_gram0_run0_eq

private def box11137_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_3_gram0_run0 0 0 1 10 (101887654526870) false).map Grid.toRows)
private def box11137_3_gram0_left : Option (Grid 12) := box11137_3_gram0_leftRows.map Grid.ofRows
private theorem box11137_3_gram0_left_eq : splitChild? row11137Orientation.signs box11137_3_gram0_run0 0 0 1 10 (101887654526870) false = box11137_3_gram0_left := by decide +kernel

private def box11137_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_3_gram0_run0 0 0 1 10 (101887654526870) true).map Grid.toRows)
private def box11137_3_gram0_right : Option (Grid 12) := box11137_3_gram0_rightRows.map Grid.ofRows
private theorem box11137_3_gram0_right_eq : splitChild? row11137Orientation.signs box11137_3_gram0_run0 0 0 1 10 (101887654526870) true = box11137_3_gram0_right := by decide +kernel

private def box11137_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_3_gram0_left.bind (run row11137Orientation.signs 32 0x32103276217672b57183b243814363a1b4814381a671a64184312140321075a9b3a895b7ba97b197b175a964a16491a381a371a3814340a1a671a641a0314021214075a993a791a781a75197438661a4a964a16471a363a1a671a641))).map Grid.toRows)
private def box11137_3_gram1_run0 : Option (Grid 12) := box11137_3_gram1_run0Rows.map Grid.ofRows
private theorem box11137_3_gram1_run0_eq : (box11137_3_gram0_left.bind (run row11137Orientation.signs 32 0x32103276217672b57183b243814363a1b4814381a671a64184312140321075a9b3a895b7ba97b197b175a964a16491a381a371a3814340a1a671a641a0314021214075a993a791a781a75197438661a4a964a16471a363a1a671a641)) = box11137_3_gram1_run0 := by decide +kernel

private def box11137_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_3_gram1_run0.bind (run row11137Orientation.signs 14 0x32103276217672b57183b243814363a1b4814381a671a64184312140))).map Grid.toRows)
private def box11137_3_gram1_run32 : Option (Grid 12) := box11137_3_gram1_run32Rows.map Grid.ofRows
private theorem box11137_3_gram1_run32_eq : (box11137_3_gram1_run0.bind (run row11137Orientation.signs 14 0x32103276217672b57183b243814363a1b4814381a671a64184312140)) = box11137_3_gram1_run32 := by decide +kernel

private theorem box11137_3_gram1_run : box11137_3_gram0_left.bind (run row11137Orientation.signs 46 0x32103276217672b57183b243814363a1b4814381a671a64184312140321075a9b3a895b7ba97b197b175a964a16491a381a371a3814340a1a671a641a0314021214075a993a791a781a75197438661a4a964a16471a363a1a671a641) = box11137_3_gram1_run32 :=
  run_from_eq row11137Orientation.signs 32 14 0x32103276217672b57183b243814363a1b4814381a671a64184312140321075a9b3a895b7ba97b197b175a964a16491a381a371a3814340a1a671a641a0314021214075a993a791a781a75197438661a4a964a16471a363a1a671a641 box11137_3_gram1_run0_eq (box11137_3_gram1_run32_eq)

def box11137_3_gram1 : Tree 12 := .close 46 0x32103276217672b57183b243814363a1b4814381a671a64184312140321075a9b3a895b7ba97b197b175a964a16491a381a371a3814340a1a671a641a0314021214075a993a791a781a75197438661a4a964a16471a363a1a671a641
private theorem box11137_3_gram1_checked : box11137_3_gram1.checkToFrom row11137Orientation.signs (fun _ => false) box11137_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box11137_3_gram1_run (by decide +kernel)

private def box11137_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_3_gram0_right.bind (run row11137Orientation.signs 1 0x81a3))).map Grid.toRows)
private def box11137_3_gram2_run0 : Option (Grid 12) := box11137_3_gram2_run0Rows.map Grid.ofRows
private theorem box11137_3_gram2_run0_eq : (box11137_3_gram0_right.bind (run row11137Orientation.signs 1 0x81a3)) = box11137_3_gram2_run0 := by decide +kernel

private theorem box11137_3_gram2_run : box11137_3_gram0_right.bind (run row11137Orientation.signs 1 0x81a3) = box11137_3_gram2_run0 :=
  box11137_3_gram2_run0_eq

private def box11137_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_3_gram2_run0 0 0 1 10 (138098607988842) false).map Grid.toRows)
private def box11137_3_gram2_left : Option (Grid 12) := box11137_3_gram2_leftRows.map Grid.ofRows
private theorem box11137_3_gram2_left_eq : splitChild? row11137Orientation.signs box11137_3_gram2_run0 0 0 1 10 (138098607988842) false = box11137_3_gram2_left := by decide +kernel

private def box11137_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_3_gram2_run0 0 0 1 10 (138098607988842) true).map Grid.toRows)
private def box11137_3_gram2_right : Option (Grid 12) := box11137_3_gram2_rightRows.map Grid.ofRows
private theorem box11137_3_gram2_right_eq : splitChild? row11137Orientation.signs box11137_3_gram2_run0 0 0 1 10 (138098607988842) true = box11137_3_gram2_right := by decide +kernel

private theorem box11137_3_gram3_run : box11137_3_gram2_left.bind (run row11137Orientation.signs 0 0x0) = box11137_3_gram2_left :=
  run_from_zero row11137Orientation.signs 0 box11137_3_gram2_left

private def box11137_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_3_gram2_left 0 0 1 10 (119993131257856) false).map Grid.toRows)
private def box11137_3_gram3_left : Option (Grid 12) := box11137_3_gram3_leftRows.map Grid.ofRows
private theorem box11137_3_gram3_left_eq : splitChild? row11137Orientation.signs box11137_3_gram2_left 0 0 1 10 (119993131257856) false = box11137_3_gram3_left := by decide +kernel

private def box11137_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_3_gram2_left 0 0 1 10 (119993131257856) true).map Grid.toRows)
private def box11137_3_gram3_right : Option (Grid 12) := box11137_3_gram3_rightRows.map Grid.ofRows
private theorem box11137_3_gram3_right_eq : splitChild? row11137Orientation.signs box11137_3_gram2_left 0 0 1 10 (119993131257856) true = box11137_3_gram3_right := by decide +kernel

private def box11137_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_3_gram3_left.bind (run row11137Orientation.signs 9 0x605250a160818671657151a0519771a3a031))).map Grid.toRows)
private def box11137_3_gram4_run0 : Option (Grid 12) := box11137_3_gram4_run0Rows.map Grid.ofRows
private theorem box11137_3_gram4_run0_eq : (box11137_3_gram3_left.bind (run row11137Orientation.signs 9 0x605250a160818671657151a0519771a3a031)) = box11137_3_gram4_run0 := by decide +kernel

private theorem box11137_3_gram4_run : box11137_3_gram3_left.bind (run row11137Orientation.signs 9 0x605250a160818671657151a0519771a3a031) = box11137_3_gram4_run0 :=
  box11137_3_gram4_run0_eq

def box11137_3_gram4 : Tree 12 := .close 9 0x605250a160818671657151a0519771a3a031
private theorem box11137_3_gram4_checked : box11137_3_gram4.checkToFrom row11137Orientation.signs (fun _ => false) box11137_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box11137_3_gram4_run (by decide +kernel)

private def box11137_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_3_gram3_right.bind (run row11137Orientation.signs 32 0xb4323210b3a8b2a8b497b496b67521a4b69474a3a25343a25362b342ba326532432121303210b496a2b5b67521a45362653221303210b2a82176a2b572b582a5b2a382a35362213032102176a2b572b521303210b2a82176a2b572b582a5b2a8a2b582a5b2a8a2b582a5b2a3a2b5b2a3a2b5b2a3b671824032402140321043814081214063a7b1a381a3a671))).map Grid.toRows)
private def box11137_3_gram5_run0 : Option (Grid 12) := box11137_3_gram5_run0Rows.map Grid.ofRows
private theorem box11137_3_gram5_run0_eq : (box11137_3_gram3_right.bind (run row11137Orientation.signs 32 0xb4323210b3a8b2a8b497b496b67521a4b69474a3a25343a25362b342ba326532432121303210b496a2b5b67521a45362653221303210b2a82176a2b572b582a5b2a382a35362213032102176a2b572b521303210b2a82176a2b572b582a5b2a8a2b582a5b2a8a2b582a5b2a3a2b5b2a3a2b5b2a3b671824032402140321043814081214063a7b1a381a3a671)) = box11137_3_gram5_run0 := by decide +kernel

private def box11137_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_3_gram5_run0.bind (run row11137Orientation.signs 32 0xb4323210b3a8b2a8b497b496b67521a4b69474a3a25343a25362b342ba326532432121303210b496a2b5b67521a45362653221303210b2a82176a2b572b582a5b2a382a35362213032102176))).map Grid.toRows)
private def box11137_3_gram5_run32 : Option (Grid 12) := box11137_3_gram5_run32Rows.map Grid.ofRows
private theorem box11137_3_gram5_run32_eq : (box11137_3_gram5_run0.bind (run row11137Orientation.signs 32 0xb4323210b3a8b2a8b497b496b67521a4b69474a3a25343a25362b342ba326532432121303210b496a2b5b67521a45362653221303210b2a82176a2b572b582a5b2a382a35362213032102176)) = box11137_3_gram5_run32 := by decide +kernel

private def box11137_3_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_3_gram5_run32.bind (run row11137Orientation.signs 6 0xb4323210b3a8b2a8b497b496))).map Grid.toRows)
private def box11137_3_gram5_run64 : Option (Grid 12) := box11137_3_gram5_run64Rows.map Grid.ofRows
private theorem box11137_3_gram5_run64_eq : (box11137_3_gram5_run32.bind (run row11137Orientation.signs 6 0xb4323210b3a8b2a8b497b496)) = box11137_3_gram5_run64 := by decide +kernel

private theorem box11137_3_gram5_run : box11137_3_gram3_right.bind (run row11137Orientation.signs 70 0xb4323210b3a8b2a8b497b496b67521a4b69474a3a25343a25362b342ba326532432121303210b496a2b5b67521a45362653221303210b2a82176a2b572b582a5b2a382a35362213032102176a2b572b521303210b2a82176a2b572b582a5b2a8a2b582a5b2a8a2b582a5b2a3a2b5b2a3a2b5b2a3b671824032402140321043814081214063a7b1a381a3a671) = box11137_3_gram5_run64 :=
  run_from_eq row11137Orientation.signs 32 38 0xb4323210b3a8b2a8b497b496b67521a4b69474a3a25343a25362b342ba326532432121303210b496a2b5b67521a45362653221303210b2a82176a2b572b582a5b2a382a35362213032102176a2b572b521303210b2a82176a2b572b582a5b2a8a2b582a5b2a8a2b582a5b2a3a2b5b2a3a2b5b2a3b671824032402140321043814081214063a7b1a381a3a671 box11137_3_gram5_run0_eq (run_from_eq row11137Orientation.signs 32 6 0xb4323210b3a8b2a8b497b496b67521a4b69474a3a25343a25362b342ba326532432121303210b496a2b5b67521a45362653221303210b2a82176a2b572b582a5b2a382a35362213032102176 box11137_3_gram5_run32_eq (box11137_3_gram5_run64_eq))

def box11137_3_gram5 : Tree 12 := .close 70 0xb4323210b3a8b2a8b497b496b67521a4b69474a3a25343a25362b342ba326532432121303210b496a2b5b67521a45362653221303210b2a82176a2b572b582a5b2a382a35362213032102176a2b572b521303210b2a82176a2b572b582a5b2a8a2b582a5b2a8a2b582a5b2a3a2b5b2a3a2b5b2a3b671824032402140321043814081214063a7b1a381a3a671
private theorem box11137_3_gram5_checked : box11137_3_gram5.checkToFrom row11137Orientation.signs (fun _ => false) box11137_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box11137_3_gram5_run (by decide +kernel)

def box11137_3_gram3 : Tree 12 := .split 0 0x0 1 10 (119993131257856) box11137_3_gram4 box11137_3_gram5
private theorem box11137_3_gram3_checked : box11137_3_gram3.checkToFrom row11137Orientation.signs (fun _ => false) box11137_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box11137_3_gram3_run box11137_3_gram3_left_eq box11137_3_gram3_right_eq box11137_3_gram4_checked box11137_3_gram5_checked

private def box11137_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_3_gram2_right.bind (run row11137Orientation.signs 10 0x64b9b6818671b17561a4b1a381a371a351a3a671))).map Grid.toRows)
private def box11137_3_gram6_run0 : Option (Grid 12) := box11137_3_gram6_run0Rows.map Grid.ofRows
private theorem box11137_3_gram6_run0_eq : (box11137_3_gram2_right.bind (run row11137Orientation.signs 10 0x64b9b6818671b17561a4b1a381a371a351a3a671)) = box11137_3_gram6_run0 := by decide +kernel

private theorem box11137_3_gram6_run : box11137_3_gram2_right.bind (run row11137Orientation.signs 10 0x64b9b6818671b17561a4b1a381a371a351a3a671) = box11137_3_gram6_run0 :=
  box11137_3_gram6_run0_eq

def box11137_3_gram6 : Tree 12 := .close 10 0x64b9b6818671b17561a4b1a381a371a351a3a671
private theorem box11137_3_gram6_checked : box11137_3_gram6.checkToFrom row11137Orientation.signs (fun _ => false) box11137_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box11137_3_gram6_run (by decide +kernel)

def box11137_3_gram2 : Tree 12 := .split 1 0x81a3 1 10 (138098607988842) box11137_3_gram3 box11137_3_gram6
private theorem box11137_3_gram2_checked : box11137_3_gram2.checkToFrom row11137Orientation.signs (fun _ => false) box11137_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11137_3_gram2_run box11137_3_gram2_left_eq box11137_3_gram2_right_eq box11137_3_gram3_checked box11137_3_gram6_checked

def box11137_3_gram0 : Tree 12 := .split 18 0x40216597a187a2b5b29551a381434381b3a895b7b3a753a7ba9782a493846384b184a083 1 10 (101887654526870) box11137_3_gram1 box11137_3_gram2
private theorem box11137_3_gram0_checked : box11137_3_gram0.checkToFrom row11137Orientation.signs (fun _ => false) box11137_3_start = true :=
  Tree.checkToFrom_split_eq box11137_3_gram0_run box11137_3_gram0_left_eq box11137_3_gram0_right_eq box11137_3_gram1_checked box11137_3_gram2_checked

def box11137_3 : CoherenceTree 12 := .box box11137_3_gram0

theorem box11137_3_checked : box11137_3.withAngles row11137Pattern row11137Orientation.signs row11137Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11137Pattern) (s := row11137Orientation.signs) (cuts := row11137Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11137_3_gram0)
    box11137_3_start_eq box11137_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
