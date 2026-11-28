module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5390 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5390_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5390Pattern row5390Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box5390_1_start : Option (Grid 12) := box5390_1_startRows.map Grid.ofRows
private theorem box5390_1_start_eq : (some (angleStart row5390Pattern row5390Cuts (205265626766245, 206004498580110))) = box5390_1_start := by decide +kernel

private def box5390_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_1_start.bind (run row5390Orientation.signs 8 0x326121303210326121303210b163516332612130))).map Grid.toRows)
private def box5390_1_gram0_run0 : Option (Grid 12) := box5390_1_gram0_run0Rows.map Grid.ofRows
private theorem box5390_1_gram0_run0_eq : (box5390_1_start.bind (run row5390Orientation.signs 8 0x326121303210326121303210b163516332612130)) = box5390_1_gram0_run0 := by decide +kernel

private def box5390_1_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_1_gram0_run0.bind (run row5390Orientation.signs 2 0x32612130))).map Grid.toRows)
private def box5390_1_gram0_run8 : Option (Grid 12) := box5390_1_gram0_run8Rows.map Grid.ofRows
private theorem box5390_1_gram0_run8_eq : (box5390_1_gram0_run0.bind (run row5390Orientation.signs 2 0x32612130)) = box5390_1_gram0_run8 := by decide +kernel

private theorem box5390_1_gram0_run : box5390_1_start.bind (run row5390Orientation.signs 10 0x326121303210326121303210b163516332612130) = box5390_1_gram0_run8 :=
  run_from_eq row5390Orientation.signs 8 2 0x326121303210326121303210b163516332612130 box5390_1_gram0_run0_eq (box5390_1_gram0_run8_eq)

private def box5390_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_1_gram0_run8 0 0 5 6 (111387356358546) false).map Grid.toRows)
private def box5390_1_gram0_left : Option (Grid 12) := box5390_1_gram0_leftRows.map Grid.ofRows
private theorem box5390_1_gram0_left_eq : splitChild? row5390Orientation.signs box5390_1_gram0_run8 0 0 5 6 (111387356358546) false = box5390_1_gram0_left := by decide +kernel

private def box5390_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_1_gram0_run8 0 0 5 6 (111387356358546) true).map Grid.toRows)
private def box5390_1_gram0_right : Option (Grid 12) := box5390_1_gram0_rightRows.map Grid.ofRows
private theorem box5390_1_gram0_right_eq : splitChild? row5390Orientation.signs box5390_1_gram0_run8 0 0 5 6 (111387356358546) true = box5390_1_gram0_right := by decide +kernel

private def box5390_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_1_gram0_left.bind (run row5390Orientation.signs 8 0xa1755173a1537153a3b25362516271322130321032b5a295b26565b2213032b551b3b2533210b1322130321032b5b26521303210))).map Grid.toRows)
private def box5390_1_gram1_run0 : Option (Grid 12) := box5390_1_gram1_run0Rows.map Grid.ofRows
private theorem box5390_1_gram1_run0_eq : (box5390_1_gram0_left.bind (run row5390Orientation.signs 8 0xa1755173a1537153a3b25362516271322130321032b5a295b26565b2213032b551b3b2533210b1322130321032b5b26521303210)) = box5390_1_gram1_run0 := by decide +kernel

private def box5390_1_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_1_gram1_run0.bind (run row5390Orientation.signs 8 0xa1755173a1537153a3b25362516271322130321032b5a295b26565b2213032b551b3b253))).map Grid.toRows)
private def box5390_1_gram1_run8 : Option (Grid 12) := box5390_1_gram1_run8Rows.map Grid.ofRows
private theorem box5390_1_gram1_run8_eq : (box5390_1_gram1_run0.bind (run row5390Orientation.signs 8 0xa1755173a1537153a3b25362516271322130321032b5a295b26565b2213032b551b3b253)) = box5390_1_gram1_run8 := by decide +kernel

private def box5390_1_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_1_gram1_run8.bind (run row5390Orientation.signs 8 0xa1755173a1537153a3b253625162713221303210))).map Grid.toRows)
private def box5390_1_gram1_run16 : Option (Grid 12) := box5390_1_gram1_run16Rows.map Grid.ofRows
private theorem box5390_1_gram1_run16_eq : (box5390_1_gram1_run8.bind (run row5390Orientation.signs 8 0xa1755173a1537153a3b253625162713221303210)) = box5390_1_gram1_run16 := by decide +kernel

private def box5390_1_gram1_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_1_gram1_run16.bind (run row5390Orientation.signs 2 0xa1755173))).map Grid.toRows)
private def box5390_1_gram1_run24 : Option (Grid 12) := box5390_1_gram1_run24Rows.map Grid.ofRows
private theorem box5390_1_gram1_run24_eq : (box5390_1_gram1_run16.bind (run row5390Orientation.signs 2 0xa1755173)) = box5390_1_gram1_run24 := by decide +kernel

private theorem box5390_1_gram1_run : box5390_1_gram0_left.bind (run row5390Orientation.signs 26 0xa1755173a1537153a3b25362516271322130321032b5a295b26565b2213032b551b3b2533210b1322130321032b5b26521303210) = box5390_1_gram1_run24 :=
  run_from_eq row5390Orientation.signs 8 18 0xa1755173a1537153a3b25362516271322130321032b5a295b26565b2213032b551b3b2533210b1322130321032b5b26521303210 box5390_1_gram1_run0_eq (run_from_eq row5390Orientation.signs 8 10 0xa1755173a1537153a3b25362516271322130321032b5a295b26565b2213032b551b3b253 box5390_1_gram1_run8_eq (run_from_eq row5390Orientation.signs 8 2 0xa1755173a1537153a3b253625162713221303210 box5390_1_gram1_run16_eq (box5390_1_gram1_run24_eq)))

def box5390_1_gram1 : Tree 12 := .close 26 0xa1755173a1537153a3b25362516271322130321032b5a295b26565b2213032b551b3b2533210b1322130321032b5b26521303210
private theorem box5390_1_gram1_checked : box5390_1_gram1.checkToFrom row5390Orientation.signs (fun _ => false) box5390_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box5390_1_gram1_run (by decide +kernel)

private def box5390_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_1_gram0_right.bind (run row5390Orientation.signs 8 0x9075906393729352603295709750321097a59063905295615130213093625162506260526032326121303210))).map Grid.toRows)
private def box5390_1_gram2_run0 : Option (Grid 12) := box5390_1_gram2_run0Rows.map Grid.ofRows
private theorem box5390_1_gram2_run0_eq : (box5390_1_gram0_right.bind (run row5390Orientation.signs 8 0x9075906393729352603295709750321097a59063905295615130213093625162506260526032326121303210)) = box5390_1_gram2_run0 := by decide +kernel

private def box5390_1_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_1_gram2_run0.bind (run row5390Orientation.signs 8 0x9075906393729352603295709750321097a590639052956151302130))).map Grid.toRows)
private def box5390_1_gram2_run8 : Option (Grid 12) := box5390_1_gram2_run8Rows.map Grid.ofRows
private theorem box5390_1_gram2_run8_eq : (box5390_1_gram2_run0.bind (run row5390Orientation.signs 8 0x9075906393729352603295709750321097a590639052956151302130)) = box5390_1_gram2_run8 := by decide +kernel

private def box5390_1_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_1_gram2_run8.bind (run row5390Orientation.signs 6 0x907590639372935260329570))).map Grid.toRows)
private def box5390_1_gram2_run16 : Option (Grid 12) := box5390_1_gram2_run16Rows.map Grid.ofRows
private theorem box5390_1_gram2_run16_eq : (box5390_1_gram2_run8.bind (run row5390Orientation.signs 6 0x907590639372935260329570)) = box5390_1_gram2_run16 := by decide +kernel

private theorem box5390_1_gram2_run : box5390_1_gram0_right.bind (run row5390Orientation.signs 22 0x9075906393729352603295709750321097a59063905295615130213093625162506260526032326121303210) = box5390_1_gram2_run16 :=
  run_from_eq row5390Orientation.signs 8 14 0x9075906393729352603295709750321097a59063905295615130213093625162506260526032326121303210 box5390_1_gram2_run0_eq (run_from_eq row5390Orientation.signs 8 6 0x9075906393729352603295709750321097a590639052956151302130 box5390_1_gram2_run8_eq (box5390_1_gram2_run16_eq))

def box5390_1_gram2 : Tree 12 := .close 22 0x9075906393729352603295709750321097a59063905295615130213093625162506260526032326121303210
private theorem box5390_1_gram2_checked : box5390_1_gram2.checkToFrom row5390Orientation.signs (fun _ => false) box5390_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box5390_1_gram2_run (by decide +kernel)

def box5390_1_gram0 : Tree 12 := .split 10 0x326121303210326121303210b163516332612130 5 6 (111387356358546) box5390_1_gram1 box5390_1_gram2
private theorem box5390_1_gram0_checked : box5390_1_gram0.checkToFrom row5390Orientation.signs (fun _ => false) box5390_1_start = true :=
  Tree.checkToFrom_split_eq box5390_1_gram0_run box5390_1_gram0_left_eq box5390_1_gram0_right_eq box5390_1_gram1_checked box5390_1_gram2_checked

def box5390_1 : CoherenceTree 12 := .box box5390_1_gram0

theorem box5390_1_checked : box5390_1.withAngles row5390Pattern row5390Orientation.signs row5390Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5390Pattern) (s := row5390Orientation.signs) (cuts := row5390Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box5390_1_gram0)
    box5390_1_start_eq box5390_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
