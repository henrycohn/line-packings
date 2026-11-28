module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27709 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27709_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27709Pattern row27709Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27709_2_start : Option (Grid 12) := box27709_2_startRows.map Grid.ofRows
private theorem box27709_2_start_eq : (some (angleStart row27709Pattern row27709Cuts (206004498580110, 206373934487043))) = box27709_2_start := by decide +kernel

private def box27709_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_2_start.bind (run row27709Orientation.signs 21 0x21303210b296b1a52130321092b6b296a1b5b1a52130321092b6b296a1b52130321092b632a6b2969853))).map Grid.toRows)
private def box27709_2_gram0_run0 : Option (Grid 12) := box27709_2_gram0_run0Rows.map Grid.ofRows
private theorem box27709_2_gram0_run0_eq : (box27709_2_start.bind (run row27709Orientation.signs 21 0x21303210b296b1a52130321092b6b296a1b5b1a52130321092b6b296a1b52130321092b632a6b2969853)) = box27709_2_gram0_run0 := by decide +kernel

private theorem box27709_2_gram0_run : box27709_2_start.bind (run row27709Orientation.signs 21 0x21303210b296b1a52130321092b6b296a1b5b1a52130321092b6b296a1b52130321092b632a6b2969853) = box27709_2_gram0_run0 :=
  box27709_2_gram0_run0_eq

private def box27709_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_2_gram0_run0 0 0 1 9 (139278677823007) false).map Grid.toRows)
private def box27709_2_gram0_left : Option (Grid 12) := box27709_2_gram0_leftRows.map Grid.ofRows
private theorem box27709_2_gram0_left_eq : splitChild? row27709Orientation.signs box27709_2_gram0_run0 0 0 1 9 (139278677823007) false = box27709_2_gram0_left := by decide +kernel

private def box27709_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_2_gram0_run0 0 0 1 9 (139278677823007) true).map Grid.toRows)
private def box27709_2_gram0_right : Option (Grid 12) := box27709_2_gram0_rightRows.map Grid.ofRows
private theorem box27709_2_gram0_right_eq : splitChild? row27709Orientation.signs box27709_2_gram0_run0 0 0 1 9 (139278677823007) true = box27709_2_gram0_right := by decide +kernel

private def box27709_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_2_gram0_left.bind (run row27709Orientation.signs 3 0x918554818193))).map Grid.toRows)
private def box27709_2_gram1_run0 : Option (Grid 12) := box27709_2_gram1_run0Rows.map Grid.ofRows
private theorem box27709_2_gram1_run0_eq : (box27709_2_gram0_left.bind (run row27709Orientation.signs 3 0x918554818193)) = box27709_2_gram1_run0 := by decide +kernel

private theorem box27709_2_gram1_run : box27709_2_gram0_left.bind (run row27709Orientation.signs 3 0x918554818193) = box27709_2_gram1_run0 :=
  box27709_2_gram1_run0_eq

private def box27709_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_2_gram1_run0 0 0 1 11 (85889271514878) false).map Grid.toRows)
private def box27709_2_gram1_left : Option (Grid 12) := box27709_2_gram1_leftRows.map Grid.ofRows
private theorem box27709_2_gram1_left_eq : splitChild? row27709Orientation.signs box27709_2_gram1_run0 0 0 1 11 (85889271514878) false = box27709_2_gram1_left := by decide +kernel

private def box27709_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_2_gram1_run0 0 0 1 11 (85889271514878) true).map Grid.toRows)
private def box27709_2_gram1_right : Option (Grid 12) := box27709_2_gram1_rightRows.map Grid.ofRows
private theorem box27709_2_gram1_right_eq : splitChild? row27709Orientation.signs box27709_2_gram1_run0 0 0 1 11 (85889271514878) true = box27709_2_gram1_right := by decide +kernel

private def box27709_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_2_gram1_left.bind (run row27709Orientation.signs 32 0x312032a621a6a386a1b5b1a56194a1b2869164318621219092b6b2969185619461a2649261928672b2a14391829198214290219042b992b6b29691857692b2a182919821213092b632a6b2a1a321a1b5))).map Grid.toRows)
private def box27709_2_gram2_run0 : Option (Grid 12) := box27709_2_gram2_run0Rows.map Grid.ofRows
private theorem box27709_2_gram2_run0_eq : (box27709_2_gram1_left.bind (run row27709Orientation.signs 32 0x312032a621a6a386a1b5b1a56194a1b2869164318621219092b6b2969185619461a2649261928672b2a14391829198214290219042b992b6b29691857692b2a182919821213092b632a6b2a1a321a1b5)) = box27709_2_gram2_run0 := by decide +kernel

private def box27709_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_2_gram2_run0.bind (run row27709Orientation.signs 8 0x312032a621a6a386a1b5b1a56194a1b2))).map Grid.toRows)
private def box27709_2_gram2_run32 : Option (Grid 12) := box27709_2_gram2_run32Rows.map Grid.ofRows
private theorem box27709_2_gram2_run32_eq : (box27709_2_gram2_run0.bind (run row27709Orientation.signs 8 0x312032a621a6a386a1b5b1a56194a1b2)) = box27709_2_gram2_run32 := by decide +kernel

private theorem box27709_2_gram2_run : box27709_2_gram1_left.bind (run row27709Orientation.signs 40 0x312032a621a6a386a1b5b1a56194a1b2869164318621219092b6b2969185619461a2649261928672b2a14391829198214290219042b992b6b29691857692b2a182919821213092b632a6b2a1a321a1b5) = box27709_2_gram2_run32 :=
  run_from_eq row27709Orientation.signs 32 8 0x312032a621a6a386a1b5b1a56194a1b2869164318621219092b6b2969185619461a2649261928672b2a14391829198214290219042b992b6b29691857692b2a182919821213092b632a6b2a1a321a1b5 box27709_2_gram2_run0_eq (box27709_2_gram2_run32_eq)

def box27709_2_gram2 : Tree 12 := .close 40 0x312032a621a6a386a1b5b1a56194a1b2869164318621219092b6b2969185619461a2649261928672b2a14391829198214290219042b992b6b29691857692b2a182919821213092b632a6b2a1a321a1b5
private theorem box27709_2_gram2_checked : box27709_2_gram2.checkToFrom row27709Orientation.signs (fun _ => false) box27709_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27709_2_gram2_run (by decide +kernel)

private def box27709_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_2_gram1_right.bind (run row27709Orientation.signs 12 0xb871b851b751754181ba71bab1a871a8a1b5b184b851b841))).map Grid.toRows)
private def box27709_2_gram3_run0 : Option (Grid 12) := box27709_2_gram3_run0Rows.map Grid.ofRows
private theorem box27709_2_gram3_run0_eq : (box27709_2_gram1_right.bind (run row27709Orientation.signs 12 0xb871b851b751754181ba71bab1a871a8a1b5b184b851b841)) = box27709_2_gram3_run0 := by decide +kernel

private theorem box27709_2_gram3_run : box27709_2_gram1_right.bind (run row27709Orientation.signs 12 0xb871b851b751754181ba71bab1a871a8a1b5b184b851b841) = box27709_2_gram3_run0 :=
  box27709_2_gram3_run0_eq

def box27709_2_gram3 : Tree 12 := .close 12 0xb871b851b751754181ba71bab1a871a8a1b5b184b851b841
private theorem box27709_2_gram3_checked : box27709_2_gram3.checkToFrom row27709Orientation.signs (fun _ => false) box27709_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27709_2_gram3_run (by decide +kernel)

def box27709_2_gram1 : Tree 12 := .split 3 0x918554818193 1 11 (85889271514878) box27709_2_gram2 box27709_2_gram3
private theorem box27709_2_gram1_checked : box27709_2_gram1.checkToFrom row27709Orientation.signs (fun _ => false) box27709_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27709_2_gram1_run box27709_2_gram1_left_eq box27709_2_gram1_right_eq box27709_2_gram2_checked box27709_2_gram3_checked

private def box27709_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_2_gram0_right.bind (run row27709Orientation.signs 9 0xb29692b6b29692b661a2b2a1a1b5b1946193))).map Grid.toRows)
private def box27709_2_gram4_run0 : Option (Grid 12) := box27709_2_gram4_run0Rows.map Grid.ofRows
private theorem box27709_2_gram4_run0_eq : (box27709_2_gram0_right.bind (run row27709Orientation.signs 9 0xb29692b6b29692b661a2b2a1a1b5b1946193)) = box27709_2_gram4_run0 := by decide +kernel

private theorem box27709_2_gram4_run : box27709_2_gram0_right.bind (run row27709Orientation.signs 9 0xb29692b6b29692b661a2b2a1a1b5b1946193) = box27709_2_gram4_run0 :=
  box27709_2_gram4_run0_eq

private def box27709_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_2_gram4_run0 0 0 1 11 (62229361967967) false).map Grid.toRows)
private def box27709_2_gram4_left : Option (Grid 12) := box27709_2_gram4_leftRows.map Grid.ofRows
private theorem box27709_2_gram4_left_eq : splitChild? row27709Orientation.signs box27709_2_gram4_run0 0 0 1 11 (62229361967967) false = box27709_2_gram4_left := by decide +kernel

private def box27709_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_2_gram4_run0 0 0 1 11 (62229361967967) true).map Grid.toRows)
private def box27709_2_gram4_right : Option (Grid 12) := box27709_2_gram4_rightRows.map Grid.ofRows
private theorem box27709_2_gram4_right_eq : splitChild? row27709Orientation.signs box27709_2_gram4_run0 0 0 1 11 (62229361967967) true = box27709_2_gram4_right := by decide +kernel

private def box27709_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_2_gram4_left.bind (run row27709Orientation.signs 11 0x32102193213092b632a6b296b2a1a32192b6a1b5b2a1))).map Grid.toRows)
private def box27709_2_gram5_run0 : Option (Grid 12) := box27709_2_gram5_run0Rows.map Grid.ofRows
private theorem box27709_2_gram5_run0_eq : (box27709_2_gram4_left.bind (run row27709Orientation.signs 11 0x32102193213092b632a6b296b2a1a32192b6a1b5b2a1)) = box27709_2_gram5_run0 := by decide +kernel

private theorem box27709_2_gram5_run : box27709_2_gram4_left.bind (run row27709Orientation.signs 11 0x32102193213092b632a6b296b2a1a32192b6a1b5b2a1) = box27709_2_gram5_run0 :=
  box27709_2_gram5_run0_eq

def box27709_2_gram5 : Tree 12 := .close 11 0x32102193213092b632a6b296b2a1a32192b6a1b5b2a1
private theorem box27709_2_gram5_checked : box27709_2_gram5.checkToFrom row27709Orientation.signs (fun _ => false) box27709_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27709_2_gram5_run (by decide +kernel)

private def box27709_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_2_gram4_right.bind (run row27709Orientation.signs 6 0x6321321021ba21a6a1b561b5))).map Grid.toRows)
private def box27709_2_gram6_run0 : Option (Grid 12) := box27709_2_gram6_run0Rows.map Grid.ofRows
private theorem box27709_2_gram6_run0_eq : (box27709_2_gram4_right.bind (run row27709Orientation.signs 6 0x6321321021ba21a6a1b561b5)) = box27709_2_gram6_run0 := by decide +kernel

private theorem box27709_2_gram6_run : box27709_2_gram4_right.bind (run row27709Orientation.signs 6 0x6321321021ba21a6a1b561b5) = box27709_2_gram6_run0 :=
  box27709_2_gram6_run0_eq

def box27709_2_gram6 : Tree 12 := .close 6 0x6321321021ba21a6a1b561b5
private theorem box27709_2_gram6_checked : box27709_2_gram6.checkToFrom row27709Orientation.signs (fun _ => false) box27709_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box27709_2_gram6_run (by decide +kernel)

def box27709_2_gram4 : Tree 12 := .split 9 0xb29692b6b29692b661a2b2a1a1b5b1946193 1 11 (62229361967967) box27709_2_gram5 box27709_2_gram6
private theorem box27709_2_gram4_checked : box27709_2_gram4.checkToFrom row27709Orientation.signs (fun _ => false) box27709_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27709_2_gram4_run box27709_2_gram4_left_eq box27709_2_gram4_right_eq box27709_2_gram5_checked box27709_2_gram6_checked

def box27709_2_gram0 : Tree 12 := .split 21 0x21303210b296b1a52130321092b6b296a1b5b1a52130321092b6b296a1b52130321092b632a6b2969853 1 9 (139278677823007) box27709_2_gram1 box27709_2_gram4
private theorem box27709_2_gram0_checked : box27709_2_gram0.checkToFrom row27709Orientation.signs (fun _ => false) box27709_2_start = true :=
  Tree.checkToFrom_split_eq box27709_2_gram0_run box27709_2_gram0_left_eq box27709_2_gram0_right_eq box27709_2_gram1_checked box27709_2_gram4_checked

def box27709_2 : CoherenceTree 12 := .box box27709_2_gram0

theorem box27709_2_checked : box27709_2.withAngles row27709Pattern row27709Orientation.signs row27709Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27709Pattern) (s := row27709Orientation.signs) (cuts := row27709Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27709_2_gram0)
    box27709_2_start_eq box27709_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
