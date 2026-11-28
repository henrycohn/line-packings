module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23653 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23653_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23653Pattern row23653Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box23653_4_start : Option (Grid 12) := box23653_4_startRows.map Grid.ofRows
private theorem box23653_4_start_eq : (some (angleStart row23653Pattern row23653Cuts (207112806300908, 207482242207841))) = box23653_4_start := by decide +kernel

private def box23653_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_4_start.bind (run row23653Orientation.signs 32 0x94a72130321097a4215343725371321094a7738597a4215353712130321094a7738597a42153213032102130321094a797a4215363426042537173513251946021303210))).map Grid.toRows)
private def box23653_4_gram0_run0 : Option (Grid 12) := box23653_4_gram0_run0Rows.map Grid.ofRows
private theorem box23653_4_gram0_run0_eq : (box23653_4_start.bind (run row23653Orientation.signs 32 0x94a72130321097a4215343725371321094a7738597a4215353712130321094a7738597a42153213032102130321094a797a4215363426042537173513251946021303210)) = box23653_4_gram0_run0 := by decide +kernel

private def box23653_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_4_gram0_run0.bind (run row23653Orientation.signs 2 0x94a72130))).map Grid.toRows)
private def box23653_4_gram0_run32 : Option (Grid 12) := box23653_4_gram0_run32Rows.map Grid.ofRows
private theorem box23653_4_gram0_run32_eq : (box23653_4_gram0_run0.bind (run row23653Orientation.signs 2 0x94a72130)) = box23653_4_gram0_run32 := by decide +kernel

private theorem box23653_4_gram0_run : box23653_4_start.bind (run row23653Orientation.signs 34 0x94a72130321097a4215343725371321094a7738597a4215353712130321094a7738597a42153213032102130321094a797a4215363426042537173513251946021303210) = box23653_4_gram0_run32 :=
  run_from_eq row23653Orientation.signs 32 2 0x94a72130321097a4215343725371321094a7738597a4215353712130321094a7738597a42153213032102130321094a797a4215363426042537173513251946021303210 box23653_4_gram0_run0_eq (box23653_4_gram0_run32_eq)

private def box23653_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_4_gram0_run32 0 0 3 4 (88886553357604) false).map Grid.toRows)
private def box23653_4_gram0_left : Option (Grid 12) := box23653_4_gram0_leftRows.map Grid.ofRows
private theorem box23653_4_gram0_left_eq : splitChild? row23653Orientation.signs box23653_4_gram0_run32 0 0 3 4 (88886553357604) false = box23653_4_gram0_left := by decide +kernel

private def box23653_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_4_gram0_run32 0 0 3 4 (88886553357604) true).map Grid.toRows)
private def box23653_4_gram0_right : Option (Grid 12) := box23653_4_gram0_rightRows.map Grid.ofRows
private theorem box23653_4_gram0_right_eq : splitChild? row23653Orientation.signs box23653_4_gram0_run32 0 0 3 4 (88886553357604) true = box23653_4_gram0_right := by decide +kernel

private def box23653_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_4_gram0_left.bind (run row23653Orientation.signs 13 0x97a494a797a494a797a494a797a494a797a47643654394606340))).map Grid.toRows)
private def box23653_4_gram1_run0 : Option (Grid 12) := box23653_4_gram1_run0Rows.map Grid.ofRows
private theorem box23653_4_gram1_run0_eq : (box23653_4_gram0_left.bind (run row23653Orientation.signs 13 0x97a494a797a494a797a494a797a494a797a47643654394606340)) = box23653_4_gram1_run0 := by decide +kernel

private theorem box23653_4_gram1_run : box23653_4_gram0_left.bind (run row23653Orientation.signs 13 0x97a494a797a494a797a494a797a494a797a47643654394606340) = box23653_4_gram1_run0 :=
  box23653_4_gram1_run0_eq

private def box23653_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_4_gram1_run0 0 0 3 7 (69703158464750) false).map Grid.toRows)
private def box23653_4_gram1_left : Option (Grid 12) := box23653_4_gram1_leftRows.map Grid.ofRows
private theorem box23653_4_gram1_left_eq : splitChild? row23653Orientation.signs box23653_4_gram1_run0 0 0 3 7 (69703158464750) false = box23653_4_gram1_left := by decide +kernel

private def box23653_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_4_gram1_run0 0 0 3 7 (69703158464750) true).map Grid.toRows)
private def box23653_4_gram1_right : Option (Grid 12) := box23653_4_gram1_rightRows.map Grid.ofRows
private theorem box23653_4_gram1_right_eq : splitChild? row23653Orientation.signs box23653_4_gram1_run0 0 0 3 7 (69703158464750) true = box23653_4_gram1_right := by decide +kernel

private def box23653_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_4_gram1_left.bind (run row23653Orientation.signs 4 0x6397637497647693))).map Grid.toRows)
private def box23653_4_gram2_run0 : Option (Grid 12) := box23653_4_gram2_run0Rows.map Grid.ofRows
private theorem box23653_4_gram2_run0_eq : (box23653_4_gram1_left.bind (run row23653Orientation.signs 4 0x6397637497647693)) = box23653_4_gram2_run0 := by decide +kernel

private theorem box23653_4_gram2_run : box23653_4_gram1_left.bind (run row23653Orientation.signs 4 0x6397637497647693) = box23653_4_gram2_run0 :=
  box23653_4_gram2_run0_eq

def box23653_4_gram2 : Tree 12 := .close 4 0x6397637497647693
private theorem box23653_4_gram2_checked : box23653_4_gram2.checkToFrom row23653Orientation.signs (fun _ => false) box23653_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box23653_4_gram2_run (by decide +kernel)

private def box23653_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_4_gram1_right.bind (run row23653Orientation.signs 13 0x74a994a797539576659795737643954395729562537175319240))).map Grid.toRows)
private def box23653_4_gram3_run0 : Option (Grid 12) := box23653_4_gram3_run0Rows.map Grid.ofRows
private theorem box23653_4_gram3_run0_eq : (box23653_4_gram1_right.bind (run row23653Orientation.signs 13 0x74a994a797539576659795737643954395729562537175319240)) = box23653_4_gram3_run0 := by decide +kernel

private theorem box23653_4_gram3_run : box23653_4_gram1_right.bind (run row23653Orientation.signs 13 0x74a994a797539576659795737643954395729562537175319240) = box23653_4_gram3_run0 :=
  box23653_4_gram3_run0_eq

def box23653_4_gram3 : Tree 12 := .close 13 0x74a994a797539576659795737643954395729562537175319240
private theorem box23653_4_gram3_checked : box23653_4_gram3.checkToFrom row23653Orientation.signs (fun _ => false) box23653_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box23653_4_gram3_run (by decide +kernel)

def box23653_4_gram1 : Tree 12 := .split 13 0x97a494a797a494a797a494a797a494a797a47643654394606340 3 7 (69703158464750) box23653_4_gram2 box23653_4_gram3
private theorem box23653_4_gram1_checked : box23653_4_gram1.checkToFrom row23653Orientation.signs (fun _ => false) box23653_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box23653_4_gram1_run box23653_4_gram1_left_eq box23653_4_gram1_right_eq box23653_4_gram2_checked box23653_4_gram3_checked

private def box23653_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_4_gram0_right.bind (run row23653Orientation.signs 27 0x94a79753957673647643954395626352954154314321946092402130321065b794a7548797a454b32153b74391434031843021303210))).map Grid.toRows)
private def box23653_4_gram4_run0 : Option (Grid 12) := box23653_4_gram4_run0Rows.map Grid.ofRows
private theorem box23653_4_gram4_run0_eq : (box23653_4_gram0_right.bind (run row23653Orientation.signs 27 0x94a79753957673647643954395626352954154314321946092402130321065b794a7548797a454b32153b74391434031843021303210)) = box23653_4_gram4_run0 := by decide +kernel

private theorem box23653_4_gram4_run : box23653_4_gram0_right.bind (run row23653Orientation.signs 27 0x94a79753957673647643954395626352954154314321946092402130321065b794a7548797a454b32153b74391434031843021303210) = box23653_4_gram4_run0 :=
  box23653_4_gram4_run0_eq

def box23653_4_gram4 : Tree 12 := .close 27 0x94a79753957673647643954395626352954154314321946092402130321065b794a7548797a454b32153b74391434031843021303210
private theorem box23653_4_gram4_checked : box23653_4_gram4.checkToFrom row23653Orientation.signs (fun _ => false) box23653_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box23653_4_gram4_run (by decide +kernel)

def box23653_4_gram0 : Tree 12 := .split 34 0x94a72130321097a4215343725371321094a7738597a4215353712130321094a7738597a42153213032102130321094a797a4215363426042537173513251946021303210 3 4 (88886553357604) box23653_4_gram1 box23653_4_gram4
private theorem box23653_4_gram0_checked : box23653_4_gram0.checkToFrom row23653Orientation.signs (fun _ => false) box23653_4_start = true :=
  Tree.checkToFrom_split_eq box23653_4_gram0_run box23653_4_gram0_left_eq box23653_4_gram0_right_eq box23653_4_gram1_checked box23653_4_gram4_checked

def box23653_4 : CoherenceTree 12 := .box box23653_4_gram0

theorem box23653_4_checked : box23653_4.withAngles row23653Pattern row23653Orientation.signs row23653Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23653Pattern) (s := row23653Orientation.signs) (cuts := row23653Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box23653_4_gram0)
    box23653_4_start_eq box23653_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
