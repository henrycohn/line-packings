module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21981 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21981_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21981Pattern row21981Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box21981_0_start : Option (Grid 12) := box21981_0_startRows.map Grid.ofRows
private theorem box21981_0_start_eq : (some (angleStart row21981Pattern row21981Cuts (203787883138514, 205265626766245))) = box21981_0_start := by decide +kernel

private def box21981_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_0_start.bind (run row21981Orientation.signs 12 0x2153213032102153321095b7706421537490946021303210))).map Grid.toRows)
private def box21981_0_gram0_run0 : Option (Grid 12) := box21981_0_gram0_run0Rows.map Grid.ofRows
private theorem box21981_0_gram0_run0_eq : (box21981_0_start.bind (run row21981Orientation.signs 12 0x2153213032102153321095b7706421537490946021303210)) = box21981_0_gram0_run0 := by decide +kernel

private theorem box21981_0_gram0_run : box21981_0_start.bind (run row21981Orientation.signs 12 0x2153213032102153321095b7706421537490946021303210) = box21981_0_gram0_run0 :=
  box21981_0_gram0_run0_eq

private def box21981_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_0_gram0_run0 0 0 0 7 (150212636488972) false).map Grid.toRows)
private def box21981_0_gram0_left : Option (Grid 12) := box21981_0_gram0_leftRows.map Grid.ofRows
private theorem box21981_0_gram0_left_eq : splitChild? row21981Orientation.signs box21981_0_gram0_run0 0 0 0 7 (150212636488972) false = box21981_0_gram0_left := by decide +kernel

private def box21981_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_0_gram0_run0 0 0 0 7 (150212636488972) true).map Grid.toRows)
private def box21981_0_gram0_right : Option (Grid 12) := box21981_0_gram0_rightRows.map Grid.ofRows
private theorem box21981_0_gram0_right_eq : splitChild? row21981Orientation.signs box21981_0_gram0_run0 0 0 0 7 (150212636488972) true = box21981_0_gram0_right := by decide +kernel

private def box21981_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_0_gram0_left.bind (run row21981Orientation.signs 32 0xa096a9b5a094a06495a3ba93607294a0a690a9609460a640a9b5ba85706495a3a0628571a690a94071304076a9b5ba85b37573947164706495a36072a0628571a69094607460a9407130a9b5ba85739461947164706495a343a26072a042857194607460a9407130321091b742764076a9b5ba85739461947164706443a26072a042857195709460746071302130321091b7427640767394619471647064215343a26072946074607130321091b74076739461947064215343a26072a0519460746021307120321091b7509740767064a953715321536072a132213073207120321040767395706421536072213074203210))).map Grid.toRows)
private def box21981_0_gram1_run0 : Option (Grid 12) := box21981_0_gram1_run0Rows.map Grid.ofRows
private theorem box21981_0_gram1_run0_eq : (box21981_0_gram0_left.bind (run row21981Orientation.signs 32 0xa096a9b5a094a06495a3ba93607294a0a690a9609460a640a9b5ba85706495a3a0628571a690a94071304076a9b5ba85b37573947164706495a36072a0628571a69094607460a9407130a9b5ba85739461947164706495a343a26072a042857194607460a9407130321091b742764076a9b5ba85739461947164706443a26072a042857195709460746071302130321091b7427640767394619471647064215343a26072946074607130321091b74076739461947064215343a26072a0519460746021307120321091b7509740767064a953715321536072a132213073207120321040767395706421536072213074203210)) = box21981_0_gram1_run0 := by decide +kernel

private def box21981_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_0_gram1_run0.bind (run row21981Orientation.signs 32 0xa096a9b5a094a06495a3ba93607294a0a690a9609460a640a9b5ba85706495a3a0628571a690a94071304076a9b5ba85b37573947164706495a36072a0628571a69094607460a9407130a9b5ba85739461947164706495a343a26072a042857194607460a9407130321091b742764076a9b5ba85739461947164706443a26072a042857195709460746071302130321091b7427640767394619471647064215343a26072946074607130321091b740767394))).map Grid.toRows)
private def box21981_0_gram1_run32 : Option (Grid 12) := box21981_0_gram1_run32Rows.map Grid.ofRows
private theorem box21981_0_gram1_run32_eq : (box21981_0_gram1_run0.bind (run row21981Orientation.signs 32 0xa096a9b5a094a06495a3ba93607294a0a690a9609460a640a9b5ba85706495a3a0628571a690a94071304076a9b5ba85b37573947164706495a36072a0628571a69094607460a9407130a9b5ba85739461947164706495a343a26072a042857194607460a9407130321091b742764076a9b5ba85739461947164706443a26072a042857195709460746071302130321091b7427640767394619471647064215343a26072946074607130321091b740767394)) = box21981_0_gram1_run32 := by decide +kernel

private def box21981_0_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_0_gram1_run32.bind (run row21981Orientation.signs 32 0xa096a9b5a094a06495a3ba93607294a0a690a9609460a640a9b5ba85706495a3a0628571a690a94071304076a9b5ba85b37573947164706495a36072a0628571a69094607460a9407130a9b5ba85739461947164706495a343a26072a042857194607460a9407130321091b742764076a9b5))).map Grid.toRows)
private def box21981_0_gram1_run64 : Option (Grid 12) := box21981_0_gram1_run64Rows.map Grid.ofRows
private theorem box21981_0_gram1_run64_eq : (box21981_0_gram1_run32.bind (run row21981Orientation.signs 32 0xa096a9b5a094a06495a3ba93607294a0a690a9609460a640a9b5ba85706495a3a0628571a690a94071304076a9b5ba85b37573947164706495a36072a0628571a69094607460a9407130a9b5ba85739461947164706495a343a26072a042857194607460a9407130321091b742764076a9b5)) = box21981_0_gram1_run64 := by decide +kernel

private def box21981_0_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_0_gram1_run64.bind (run row21981Orientation.signs 25 0xa096a9b5a094a06495a3ba93607294a0a690a9609460a640a9b5ba85706495a3a0628571a690a94071304076a9b5ba85b375))).map Grid.toRows)
private def box21981_0_gram1_run96 : Option (Grid 12) := box21981_0_gram1_run96Rows.map Grid.ofRows
private theorem box21981_0_gram1_run96_eq : (box21981_0_gram1_run64.bind (run row21981Orientation.signs 25 0xa096a9b5a094a06495a3ba93607294a0a690a9609460a640a9b5ba85706495a3a0628571a690a94071304076a9b5ba85b375)) = box21981_0_gram1_run96 := by decide +kernel

private theorem box21981_0_gram1_run : box21981_0_gram0_left.bind (run row21981Orientation.signs 121 0xa096a9b5a094a06495a3ba93607294a0a690a9609460a640a9b5ba85706495a3a0628571a690a94071304076a9b5ba85b37573947164706495a36072a0628571a69094607460a9407130a9b5ba85739461947164706495a343a26072a042857194607460a9407130321091b742764076a9b5ba85739461947164706443a26072a042857195709460746071302130321091b7427640767394619471647064215343a26072946074607130321091b74076739461947064215343a26072a0519460746021307120321091b7509740767064a953715321536072a132213073207120321040767395706421536072213074203210) = box21981_0_gram1_run96 :=
  run_from_eq row21981Orientation.signs 32 89 0xa096a9b5a094a06495a3ba93607294a0a690a9609460a640a9b5ba85706495a3a0628571a690a94071304076a9b5ba85b37573947164706495a36072a0628571a69094607460a9407130a9b5ba85739461947164706495a343a26072a042857194607460a9407130321091b742764076a9b5ba85739461947164706443a26072a042857195709460746071302130321091b7427640767394619471647064215343a26072946074607130321091b74076739461947064215343a26072a0519460746021307120321091b7509740767064a953715321536072a132213073207120321040767395706421536072213074203210 box21981_0_gram1_run0_eq (run_from_eq row21981Orientation.signs 32 57 0xa096a9b5a094a06495a3ba93607294a0a690a9609460a640a9b5ba85706495a3a0628571a690a94071304076a9b5ba85b37573947164706495a36072a0628571a69094607460a9407130a9b5ba85739461947164706495a343a26072a042857194607460a9407130321091b742764076a9b5ba85739461947164706443a26072a042857195709460746071302130321091b7427640767394619471647064215343a26072946074607130321091b740767394 box21981_0_gram1_run32_eq (run_from_eq row21981Orientation.signs 32 25 0xa096a9b5a094a06495a3ba93607294a0a690a9609460a640a9b5ba85706495a3a0628571a690a94071304076a9b5ba85b37573947164706495a36072a0628571a69094607460a9407130a9b5ba85739461947164706495a343a26072a042857194607460a9407130321091b742764076a9b5 box21981_0_gram1_run64_eq (box21981_0_gram1_run96_eq)))

def box21981_0_gram1 : Tree 12 := .close 121 0xa096a9b5a094a06495a3ba93607294a0a690a9609460a640a9b5ba85706495a3a0628571a690a94071304076a9b5ba85b37573947164706495a36072a0628571a69094607460a9407130a9b5ba85739461947164706495a343a26072a042857194607460a9407130321091b742764076a9b5ba85739461947164706443a26072a042857195709460746071302130321091b7427640767394619471647064215343a26072946074607130321091b74076739461947064215343a26072a0519460746021307120321091b7509740767064a953715321536072a132213073207120321040767395706421536072213074203210
private theorem box21981_0_gram1_checked : box21981_0_gram1.checkToFrom row21981Orientation.signs (fun _ => false) box21981_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box21981_0_gram1_run (by decide +kernel)

private def box21981_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_0_gram0_right.bind (run row21981Orientation.signs 5 0x43a23210215321303210))).map Grid.toRows)
private def box21981_0_gram2_run0 : Option (Grid 12) := box21981_0_gram2_run0Rows.map Grid.ofRows
private theorem box21981_0_gram2_run0_eq : (box21981_0_gram0_right.bind (run row21981Orientation.signs 5 0x43a23210215321303210)) = box21981_0_gram2_run0 := by decide +kernel

private theorem box21981_0_gram2_run : box21981_0_gram0_right.bind (run row21981Orientation.signs 5 0x43a23210215321303210) = box21981_0_gram2_run0 :=
  box21981_0_gram2_run0_eq

private def box21981_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_0_gram2_run0 0 0 1 2 (79040374257793) false).map Grid.toRows)
private def box21981_0_gram2_left : Option (Grid 12) := box21981_0_gram2_leftRows.map Grid.ofRows
private theorem box21981_0_gram2_left_eq : splitChild? row21981Orientation.signs box21981_0_gram2_run0 0 0 1 2 (79040374257793) false = box21981_0_gram2_left := by decide +kernel

private def box21981_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_0_gram2_run0 0 0 1 2 (79040374257793) true).map Grid.toRows)
private def box21981_0_gram2_right : Option (Grid 12) := box21981_0_gram2_rightRows.map Grid.ofRows
private theorem box21981_0_gram2_right_eq : splitChild? row21981Orientation.signs box21981_0_gram2_run0 0 0 1 2 (79040374257793) true = box21981_0_gram2_right := by decide +kernel

private def box21981_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_0_gram2_left.bind (run row21981Orientation.signs 13 0x10a3a143a04343a2a052a342a142a13232514031432150213210))).map Grid.toRows)
private def box21981_0_gram3_run0 : Option (Grid 12) := box21981_0_gram3_run0Rows.map Grid.ofRows
private theorem box21981_0_gram3_run0_eq : (box21981_0_gram2_left.bind (run row21981Orientation.signs 13 0x10a3a143a04343a2a052a342a142a13232514031432150213210)) = box21981_0_gram3_run0 := by decide +kernel

private theorem box21981_0_gram3_run : box21981_0_gram2_left.bind (run row21981Orientation.signs 13 0x10a3a143a04343a2a052a342a142a13232514031432150213210) = box21981_0_gram3_run0 :=
  box21981_0_gram3_run0_eq

def box21981_0_gram3 : Tree 12 := .close 13 0x10a3a143a04343a2a052a342a142a13232514031432150213210
private theorem box21981_0_gram3_checked : box21981_0_gram3.checkToFrom row21981Orientation.signs (fun _ => false) box21981_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box21981_0_gram3_run (by decide +kernel)

private def box21981_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_0_gram2_right.bind (run row21981Orientation.signs 32 0x9064904394b1439194314031432194602130321091b7b497b4a5b1a554a3b4939143904343a2a13294314031ba215421432121307120321091b7b375a25343a2a342a142543273214321213071203210))).map Grid.toRows)
private def box21981_0_gram4_run0 : Option (Grid 12) := box21981_0_gram4_run0Rows.map Grid.ofRows
private theorem box21981_0_gram4_run0_eq : (box21981_0_gram2_right.bind (run row21981Orientation.signs 32 0x9064904394b1439194314031432194602130321091b7b497b4a5b1a554a3b4939143904343a2a13294314031ba215421432121307120321091b7b375a25343a2a342a142543273214321213071203210)) = box21981_0_gram4_run0 := by decide +kernel

private def box21981_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_0_gram4_run0.bind (run row21981Orientation.signs 8 0x9064904394b143919431403143219460))).map Grid.toRows)
private def box21981_0_gram4_run32 : Option (Grid 12) := box21981_0_gram4_run32Rows.map Grid.ofRows
private theorem box21981_0_gram4_run32_eq : (box21981_0_gram4_run0.bind (run row21981Orientation.signs 8 0x9064904394b143919431403143219460)) = box21981_0_gram4_run32 := by decide +kernel

private theorem box21981_0_gram4_run : box21981_0_gram2_right.bind (run row21981Orientation.signs 40 0x9064904394b1439194314031432194602130321091b7b497b4a5b1a554a3b4939143904343a2a13294314031ba215421432121307120321091b7b375a25343a2a342a142543273214321213071203210) = box21981_0_gram4_run32 :=
  run_from_eq row21981Orientation.signs 32 8 0x9064904394b1439194314031432194602130321091b7b497b4a5b1a554a3b4939143904343a2a13294314031ba215421432121307120321091b7b375a25343a2a342a142543273214321213071203210 box21981_0_gram4_run0_eq (box21981_0_gram4_run32_eq)

def box21981_0_gram4 : Tree 12 := .close 40 0x9064904394b1439194314031432194602130321091b7b497b4a5b1a554a3b4939143904343a2a13294314031ba215421432121307120321091b7b375a25343a2a342a142543273214321213071203210
private theorem box21981_0_gram4_checked : box21981_0_gram4.checkToFrom row21981Orientation.signs (fun _ => false) box21981_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box21981_0_gram4_run (by decide +kernel)

def box21981_0_gram2 : Tree 12 := .split 5 0x43a23210215321303210 1 2 (79040374257793) box21981_0_gram3 box21981_0_gram4
private theorem box21981_0_gram2_checked : box21981_0_gram2.checkToFrom row21981Orientation.signs (fun _ => false) box21981_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box21981_0_gram2_run box21981_0_gram2_left_eq box21981_0_gram2_right_eq box21981_0_gram3_checked box21981_0_gram4_checked

def box21981_0_gram0 : Tree 12 := .split 12 0x2153213032102153321095b7706421537490946021303210 0 7 (150212636488972) box21981_0_gram1 box21981_0_gram2
private theorem box21981_0_gram0_checked : box21981_0_gram0.checkToFrom row21981Orientation.signs (fun _ => false) box21981_0_start = true :=
  Tree.checkToFrom_split_eq box21981_0_gram0_run box21981_0_gram0_left_eq box21981_0_gram0_right_eq box21981_0_gram1_checked box21981_0_gram2_checked

def box21981_0 : CoherenceTree 12 := .box box21981_0_gram0

theorem box21981_0_checked : box21981_0.withAngles row21981Pattern row21981Orientation.signs row21981Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21981Pattern) (s := row21981Orientation.signs) (cuts := row21981Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box21981_0_gram0)
    box21981_0_start_eq box21981_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
