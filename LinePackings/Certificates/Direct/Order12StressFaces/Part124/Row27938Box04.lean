module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27938 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27938_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27938Pattern row27938Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27938_4_start : Option (Grid 12) := box27938_4_startRows.map Grid.ofRows
private theorem box27938_4_start_eq : (some (angleStart row27938Pattern row27938Cuts (206004498580110, 206373934487043))) = box27938_4_start := by decide +kernel

private def box27938_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_4_start.bind (run row27938Orientation.signs 19 0x7132964092302130321021303210946096402130321094609640213032102160a06276426042))).map Grid.toRows)
private def box27938_4_gram0_run0 : Option (Grid 12) := box27938_4_gram0_run0Rows.map Grid.ofRows
private theorem box27938_4_gram0_run0_eq : (box27938_4_start.bind (run row27938Orientation.signs 19 0x7132964092302130321021303210946096402130321094609640213032102160a06276426042)) = box27938_4_gram0_run0 := by decide +kernel

private theorem box27938_4_gram0_run : box27938_4_start.bind (run row27938Orientation.signs 19 0x7132964092302130321021303210946096402130321094609640213032102160a06276426042) = box27938_4_gram0_run0 :=
  box27938_4_gram0_run0_eq

private def box27938_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_4_gram0_run0 0 0 0 7 (124739753364115) false).map Grid.toRows)
private def box27938_4_gram0_left : Option (Grid 12) := box27938_4_gram0_leftRows.map Grid.ofRows
private theorem box27938_4_gram0_left_eq : splitChild? row27938Orientation.signs box27938_4_gram0_run0 0 0 0 7 (124739753364115) false = box27938_4_gram0_left := by decide +kernel

private def box27938_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_4_gram0_run0 0 0 0 7 (124739753364115) true).map Grid.toRows)
private def box27938_4_gram0_right : Option (Grid 12) := box27938_4_gram0_rightRows.map Grid.ofRows
private theorem box27938_4_gram0_right_eq : splitChild? row27938Orientation.signs box27938_4_gram0_run0 0 0 0 7 (124739753364115) true = box27938_4_gram0_right := by decide +kernel

private def box27938_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_4_gram0_left.bind (run row27938Orientation.signs 4 0x8653631076906120))).map Grid.toRows)
private def box27938_4_gram1_run0 : Option (Grid 12) := box27938_4_gram1_run0Rows.map Grid.ofRows
private theorem box27938_4_gram1_run0_eq : (box27938_4_gram0_left.bind (run row27938Orientation.signs 4 0x8653631076906120)) = box27938_4_gram1_run0 := by decide +kernel

private theorem box27938_4_gram1_run : box27938_4_gram0_left.bind (run row27938Orientation.signs 4 0x8653631076906120) = box27938_4_gram1_run0 :=
  box27938_4_gram1_run0_eq

private def box27938_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_4_gram1_run0 0 0 1 7 (-76534257298987) false).map Grid.toRows)
private def box27938_4_gram1_left : Option (Grid 12) := box27938_4_gram1_leftRows.map Grid.ofRows
private theorem box27938_4_gram1_left_eq : splitChild? row27938Orientation.signs box27938_4_gram1_run0 0 0 1 7 (-76534257298987) false = box27938_4_gram1_left := by decide +kernel

private def box27938_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_4_gram1_run0 0 0 1 7 (-76534257298987) true).map Grid.toRows)
private def box27938_4_gram1_right : Option (Grid 12) := box27938_4_gram1_rightRows.map Grid.ofRows
private theorem box27938_4_gram1_right_eq : splitChild? row27938Orientation.signs box27938_4_gram1_run0 0 0 1 7 (-76534257298987) true = box27938_4_gram1_right := by decide +kernel

private def box27938_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_4_gram1_left.bind (run row27938Orientation.signs 9 0x617461737163765363726371736176317531))).map Grid.toRows)
private def box27938_4_gram2_run0 : Option (Grid 12) := box27938_4_gram2_run0Rows.map Grid.ofRows
private theorem box27938_4_gram2_run0_eq : (box27938_4_gram1_left.bind (run row27938Orientation.signs 9 0x617461737163765363726371736176317531)) = box27938_4_gram2_run0 := by decide +kernel

private theorem box27938_4_gram2_run : box27938_4_gram1_left.bind (run row27938Orientation.signs 9 0x617461737163765363726371736176317531) = box27938_4_gram2_run0 :=
  box27938_4_gram2_run0_eq

def box27938_4_gram2 : Tree 12 := .close 9 0x617461737163765363726371736176317531
private theorem box27938_4_gram2_checked : box27938_4_gram2.checkToFrom row27938Orientation.signs (fun _ => false) box27938_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27938_4_gram2_run (by decide +kernel)

private def box27938_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_4_gram1_right.bind (run row27938Orientation.signs 7 0x709292a6a281a174826486718471))).map Grid.toRows)
private def box27938_4_gram3_run0 : Option (Grid 12) := box27938_4_gram3_run0Rows.map Grid.ofRows
private theorem box27938_4_gram3_run0_eq : (box27938_4_gram1_right.bind (run row27938Orientation.signs 7 0x709292a6a281a174826486718471)) = box27938_4_gram3_run0 := by decide +kernel

private theorem box27938_4_gram3_run : box27938_4_gram1_right.bind (run row27938Orientation.signs 7 0x709292a6a281a174826486718471) = box27938_4_gram3_run0 :=
  box27938_4_gram3_run0_eq

private def box27938_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_4_gram3_run0 0 0 0 7 (81359849864607) false).map Grid.toRows)
private def box27938_4_gram3_left : Option (Grid 12) := box27938_4_gram3_leftRows.map Grid.ofRows
private theorem box27938_4_gram3_left_eq : splitChild? row27938Orientation.signs box27938_4_gram3_run0 0 0 0 7 (81359849864607) false = box27938_4_gram3_left := by decide +kernel

private def box27938_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_4_gram3_run0 0 0 0 7 (81359849864607) true).map Grid.toRows)
private def box27938_4_gram3_right : Option (Grid 12) := box27938_4_gram3_rightRows.map Grid.ofRows
private theorem box27938_4_gram3_right_eq : splitChild? row27938Orientation.signs box27938_4_gram3_run0 0 0 0 7 (81359849864607) true = box27938_4_gram3_right := by decide +kernel

private def box27938_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_4_gram3_left.bind (run row27938Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box27938_4_gram4_run0 : Option (Grid 12) := box27938_4_gram4_run0Rows.map Grid.ofRows
private theorem box27938_4_gram4_run0_eq : (box27938_4_gram3_left.bind (run row27938Orientation.signs 2 0x73207310)) = box27938_4_gram4_run0 := by decide +kernel

private theorem box27938_4_gram4_run : box27938_4_gram3_left.bind (run row27938Orientation.signs 2 0x73207310) = box27938_4_gram4_run0 :=
  box27938_4_gram4_run0_eq

def box27938_4_gram4 : Tree 12 := .close 2 0x73207310
private theorem box27938_4_gram4_checked : box27938_4_gram4.checkToFrom row27938Orientation.signs (fun _ => false) box27938_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box27938_4_gram4_run (by decide +kernel)

private def box27938_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_4_gram3_right.bind (run row27938Orientation.signs 9 0x10a4a094a174a0747092a072927071307320))).map Grid.toRows)
private def box27938_4_gram5_run0 : Option (Grid 12) := box27938_4_gram5_run0Rows.map Grid.ofRows
private theorem box27938_4_gram5_run0_eq : (box27938_4_gram3_right.bind (run row27938Orientation.signs 9 0x10a4a094a174a0747092a072927071307320)) = box27938_4_gram5_run0 := by decide +kernel

private theorem box27938_4_gram5_run : box27938_4_gram3_right.bind (run row27938Orientation.signs 9 0x10a4a094a174a0747092a072927071307320) = box27938_4_gram5_run0 :=
  box27938_4_gram5_run0_eq

def box27938_4_gram5 : Tree 12 := .close 9 0x10a4a094a174a0747092a072927071307320
private theorem box27938_4_gram5_checked : box27938_4_gram5.checkToFrom row27938Orientation.signs (fun _ => false) box27938_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box27938_4_gram5_run (by decide +kernel)

def box27938_4_gram3 : Tree 12 := .split 7 0x709292a6a281a174826486718471 0 7 (81359849864607) box27938_4_gram4 box27938_4_gram5
private theorem box27938_4_gram3_checked : box27938_4_gram3.checkToFrom row27938Orientation.signs (fun _ => false) box27938_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27938_4_gram3_run box27938_4_gram3_left_eq box27938_4_gram3_right_eq box27938_4_gram4_checked box27938_4_gram5_checked

def box27938_4_gram1 : Tree 12 := .split 4 0x8653631076906120 1 7 (-76534257298987) box27938_4_gram2 box27938_4_gram3
private theorem box27938_4_gram1_checked : box27938_4_gram1.checkToFrom row27938Orientation.signs (fun _ => false) box27938_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27938_4_gram1_run box27938_4_gram1_left_eq box27938_4_gram1_right_eq box27938_4_gram2_checked box27938_4_gram3_checked

private def box27938_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_4_gram0_right.bind (run row27938Orientation.signs 4 0x6310a17471606120))).map Grid.toRows)
private def box27938_4_gram6_run0 : Option (Grid 12) := box27938_4_gram6_run0Rows.map Grid.ofRows
private theorem box27938_4_gram6_run0_eq : (box27938_4_gram0_right.bind (run row27938Orientation.signs 4 0x6310a17471606120)) = box27938_4_gram6_run0 := by decide +kernel

private theorem box27938_4_gram6_run : box27938_4_gram0_right.bind (run row27938Orientation.signs 4 0x6310a17471606120) = box27938_4_gram6_run0 :=
  box27938_4_gram6_run0_eq

private def box27938_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_4_gram6_run0 0 0 1 7 (-68271764296672) false).map Grid.toRows)
private def box27938_4_gram6_left : Option (Grid 12) := box27938_4_gram6_leftRows.map Grid.ofRows
private theorem box27938_4_gram6_left_eq : splitChild? row27938Orientation.signs box27938_4_gram6_run0 0 0 1 7 (-68271764296672) false = box27938_4_gram6_left := by decide +kernel

private def box27938_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_4_gram6_run0 0 0 1 7 (-68271764296672) true).map Grid.toRows)
private def box27938_4_gram6_right : Option (Grid 12) := box27938_4_gram6_rightRows.map Grid.ofRows
private theorem box27938_4_gram6_right_eq : splitChild? row27938Orientation.signs box27938_4_gram6_run0 0 0 1 7 (-68271764296672) true = box27938_4_gram6_right := by decide +kernel

private def box27938_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_4_gram6_left.bind (run row27938Orientation.signs 26 0x90a6a093a372a072907273a132a170a1a281a3718271a071a3212160a31061a792a6a09671a4a094a284a17484718271a0717631))).map Grid.toRows)
private def box27938_4_gram7_run0 : Option (Grid 12) := box27938_4_gram7_run0Rows.map Grid.ofRows
private theorem box27938_4_gram7_run0_eq : (box27938_4_gram6_left.bind (run row27938Orientation.signs 26 0x90a6a093a372a072907273a132a170a1a281a3718271a071a3212160a31061a792a6a09671a4a094a284a17484718271a0717631)) = box27938_4_gram7_run0 := by decide +kernel

private theorem box27938_4_gram7_run : box27938_4_gram6_left.bind (run row27938Orientation.signs 26 0x90a6a093a372a072907273a132a170a1a281a3718271a071a3212160a31061a792a6a09671a4a094a284a17484718271a0717631) = box27938_4_gram7_run0 :=
  box27938_4_gram7_run0_eq

def box27938_4_gram7 : Tree 12 := .close 26 0x90a6a093a372a072907273a132a170a1a281a3718271a071a3212160a31061a792a6a09671a4a094a284a17484718271a0717631
private theorem box27938_4_gram7_checked : box27938_4_gram7.checkToFrom row27938Orientation.signs (fun _ => false) box27938_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box27938_4_gram7_run (by decide +kernel)

private def box27938_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_4_gram6_right.bind (run row27938Orientation.signs 8 0x1074709292707092907292a6a281a174))).map Grid.toRows)
private def box27938_4_gram8_run0 : Option (Grid 12) := box27938_4_gram8_run0Rows.map Grid.ofRows
private theorem box27938_4_gram8_run0_eq : (box27938_4_gram6_right.bind (run row27938Orientation.signs 8 0x1074709292707092907292a6a281a174)) = box27938_4_gram8_run0 := by decide +kernel

private theorem box27938_4_gram8_run : box27938_4_gram6_right.bind (run row27938Orientation.signs 8 0x1074709292707092907292a6a281a174) = box27938_4_gram8_run0 :=
  box27938_4_gram8_run0_eq

def box27938_4_gram8 : Tree 12 := .close 8 0x1074709292707092907292a6a281a174
private theorem box27938_4_gram8_checked : box27938_4_gram8.checkToFrom row27938Orientation.signs (fun _ => false) box27938_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box27938_4_gram8_run (by decide +kernel)

def box27938_4_gram6 : Tree 12 := .split 4 0x6310a17471606120 1 7 (-68271764296672) box27938_4_gram7 box27938_4_gram8
private theorem box27938_4_gram6_checked : box27938_4_gram6.checkToFrom row27938Orientation.signs (fun _ => false) box27938_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27938_4_gram6_run box27938_4_gram6_left_eq box27938_4_gram6_right_eq box27938_4_gram7_checked box27938_4_gram8_checked

def box27938_4_gram0 : Tree 12 := .split 19 0x7132964092302130321021303210946096402130321094609640213032102160a06276426042 0 7 (124739753364115) box27938_4_gram1 box27938_4_gram6
private theorem box27938_4_gram0_checked : box27938_4_gram0.checkToFrom row27938Orientation.signs (fun _ => false) box27938_4_start = true :=
  Tree.checkToFrom_split_eq box27938_4_gram0_run box27938_4_gram0_left_eq box27938_4_gram0_right_eq box27938_4_gram1_checked box27938_4_gram6_checked

def box27938_4 : CoherenceTree 12 := .box box27938_4_gram0

theorem box27938_4_checked : box27938_4.withAngles row27938Pattern row27938Orientation.signs row27938Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27938Pattern) (s := row27938Orientation.signs) (cuts := row27938Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27938_4_gram0)
    box27938_4_start_eq box27938_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
