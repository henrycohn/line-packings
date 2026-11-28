module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25296 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25296_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25296Pattern row25296Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box25296_0_start : Option (Grid 12) := box25296_0_startRows.map Grid.ofRows
private theorem box25296_0_start_eq : (some (angleStart row25296Pattern row25296Cuts (203787883138514, 204526754952379))) = box25296_0_start := by decide +kernel

private def box25296_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_0_start.bind (run row25296Orientation.signs 31 0x6174826176212180617460748261762161747621218082612130321086718271327175417621823021303210b67454935093915390433271763175312160))).map Grid.toRows)
private def box25296_0_gram0_run0 : Option (Grid 12) := box25296_0_gram0_run0Rows.map Grid.ofRows
private theorem box25296_0_gram0_run0_eq : (box25296_0_start.bind (run row25296Orientation.signs 31 0x6174826176212180617460748261762161747621218082612130321086718271327175417621823021303210b67454935093915390433271763175312160)) = box25296_0_gram0_run0 := by decide +kernel

private theorem box25296_0_gram0_run : box25296_0_start.bind (run row25296Orientation.signs 31 0x6174826176212180617460748261762161747621218082612130321086718271327175417621823021303210b67454935093915390433271763175312160) = box25296_0_gram0_run0 :=
  box25296_0_gram0_run0_eq

private def box25296_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_0_gram0_run0 0 0 3 11 (104974601431867) false).map Grid.toRows)
private def box25296_0_gram0_left : Option (Grid 12) := box25296_0_gram0_leftRows.map Grid.ofRows
private theorem box25296_0_gram0_left_eq : splitChild? row25296Orientation.signs box25296_0_gram0_run0 0 0 3 11 (104974601431867) false = box25296_0_gram0_left := by decide +kernel

private def box25296_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_0_gram0_run0 0 0 3 11 (104974601431867) true).map Grid.toRows)
private def box25296_0_gram0_right : Option (Grid 12) := box25296_0_gram0_rightRows.map Grid.ofRows
private theorem box25296_0_gram0_right_eq : splitChild? row25296Orientation.signs box25296_0_gram0_run0 0 0 3 11 (104974601431867) true = box25296_0_gram0_right := by decide +kernel

private def box25296_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_0_gram0_left.bind (run row25296Orientation.signs 32 0xb19461746074b082826176216021b4802180b176b2746174b082b6818671827182614231762121803210b274617482614231762121806174826176212180617486718261762121803210b083b1738261))).map Grid.toRows)
private def box25296_0_gram1_run0 : Option (Grid 12) := box25296_0_gram1_run0Rows.map Grid.ofRows
private theorem box25296_0_gram1_run0_eq : (box25296_0_gram0_left.bind (run row25296Orientation.signs 32 0xb19461746074b082826176216021b4802180b176b2746174b082b6818671827182614231762121803210b274617482614231762121806174826176212180617486718261762121803210b083b1738261)) = box25296_0_gram1_run0 := by decide +kernel

private def box25296_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_0_gram1_run0.bind (run row25296Orientation.signs 8 0xb19461746074b082826176216021b480))).map Grid.toRows)
private def box25296_0_gram1_run32 : Option (Grid 12) := box25296_0_gram1_run32Rows.map Grid.ofRows
private theorem box25296_0_gram1_run32_eq : (box25296_0_gram1_run0.bind (run row25296Orientation.signs 8 0xb19461746074b082826176216021b480)) = box25296_0_gram1_run32 := by decide +kernel

private theorem box25296_0_gram1_run : box25296_0_gram0_left.bind (run row25296Orientation.signs 40 0xb19461746074b082826176216021b4802180b176b2746174b082b6818671827182614231762121803210b274617482614231762121806174826176212180617486718261762121803210b083b1738261) = box25296_0_gram1_run32 :=
  run_from_eq row25296Orientation.signs 32 8 0xb19461746074b082826176216021b4802180b176b2746174b082b6818671827182614231762121803210b274617482614231762121806174826176212180617486718261762121803210b083b1738261 box25296_0_gram1_run0_eq (box25296_0_gram1_run32_eq)

private def box25296_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_0_gram1_run32 0 0 4 11 (-72846427657861) false).map Grid.toRows)
private def box25296_0_gram1_left : Option (Grid 12) := box25296_0_gram1_leftRows.map Grid.ofRows
private theorem box25296_0_gram1_left_eq : splitChild? row25296Orientation.signs box25296_0_gram1_run32 0 0 4 11 (-72846427657861) false = box25296_0_gram1_left := by decide +kernel

private def box25296_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_0_gram1_run32 0 0 4 11 (-72846427657861) true).map Grid.toRows)
private def box25296_0_gram1_right : Option (Grid 12) := box25296_0_gram1_rightRows.map Grid.ofRows
private theorem box25296_0_gram1_right_eq : splitChild? row25296Orientation.signs box25296_0_gram1_run32 0 0 4 11 (-72846427657861) true = box25296_0_gram1_right := by decide +kernel

private def box25296_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_0_gram1_left.bind (run row25296Orientation.signs 11 0xb176b694b1946174b681867187217621b48021809640))).map Grid.toRows)
private def box25296_0_gram2_run0 : Option (Grid 12) := box25296_0_gram2_run0Rows.map Grid.ofRows
private theorem box25296_0_gram2_run0_eq : (box25296_0_gram1_left.bind (run row25296Orientation.signs 11 0xb176b694b1946174b681867187217621b48021809640)) = box25296_0_gram2_run0 := by decide +kernel

private theorem box25296_0_gram2_run : box25296_0_gram1_left.bind (run row25296Orientation.signs 11 0xb176b694b1946174b681867187217621b48021809640) = box25296_0_gram2_run0 :=
  box25296_0_gram2_run0_eq

def box25296_0_gram2 : Tree 12 := .close 11 0xb176b694b1946174b681867187217621b48021809640
private theorem box25296_0_gram2_checked : box25296_0_gram2.checkToFrom row25296Orientation.signs (fun _ => false) box25296_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box25296_0_gram2_run (by decide +kernel)

private def box25296_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_0_gram1_right.bind (run row25296Orientation.signs 19 0x71b881b771b6b195b593b543547175b997418721b540b0415476917697b496b4b194b674b074))).map Grid.toRows)
private def box25296_0_gram3_run0 : Option (Grid 12) := box25296_0_gram3_run0Rows.map Grid.ofRows
private theorem box25296_0_gram3_run0_eq : (box25296_0_gram1_right.bind (run row25296Orientation.signs 19 0x71b881b771b6b195b593b543547175b997418721b540b0415476917697b496b4b194b674b074)) = box25296_0_gram3_run0 := by decide +kernel

private theorem box25296_0_gram3_run : box25296_0_gram1_right.bind (run row25296Orientation.signs 19 0x71b881b771b6b195b593b543547175b997418721b540b0415476917697b496b4b194b674b074) = box25296_0_gram3_run0 :=
  box25296_0_gram3_run0_eq

def box25296_0_gram3 : Tree 12 := .close 19 0x71b881b771b6b195b593b543547175b997418721b540b0415476917697b496b4b194b674b074
private theorem box25296_0_gram3_checked : box25296_0_gram3.checkToFrom row25296Orientation.signs (fun _ => false) box25296_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box25296_0_gram3_run (by decide +kernel)

def box25296_0_gram1 : Tree 12 := .split 40 0xb19461746074b082826176216021b4802180b176b2746174b082b6818671827182614231762121803210b274617482614231762121806174826176212180617486718261762121803210b083b1738261 4 11 (-72846427657861) box25296_0_gram2 box25296_0_gram3
private theorem box25296_0_gram1_checked : box25296_0_gram1.checkToFrom row25296Orientation.signs (fun _ => false) box25296_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box25296_0_gram1_run box25296_0_gram1_left_eq box25296_0_gram1_right_eq box25296_0_gram2_checked box25296_0_gram3_checked

private def box25296_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_0_gram0_right.bind (run row25296Orientation.signs 32 0x21b7b195b5747483b53184b0b240b140b430b13075b9547697b487b3b0739741423176212180b540b340b140b43054764276917697b496b4b674b2746174b074b483b073b0438261762121809640))).map Grid.toRows)
private def box25296_0_gram4_run0 : Option (Grid 12) := box25296_0_gram4_run0Rows.map Grid.ofRows
private theorem box25296_0_gram4_run0_eq : (box25296_0_gram0_right.bind (run row25296Orientation.signs 32 0x21b7b195b5747483b53184b0b240b140b430b13075b9547697b487b3b0739741423176212180b540b340b140b43054764276917697b496b4b674b2746174b074b483b073b0438261762121809640)) = box25296_0_gram4_run0 := by decide +kernel

private def box25296_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_0_gram4_run0.bind (run row25296Orientation.signs 7 0x21b7b195b5747483b53184b0b240))).map Grid.toRows)
private def box25296_0_gram4_run32 : Option (Grid 12) := box25296_0_gram4_run32Rows.map Grid.ofRows
private theorem box25296_0_gram4_run32_eq : (box25296_0_gram4_run0.bind (run row25296Orientation.signs 7 0x21b7b195b5747483b53184b0b240)) = box25296_0_gram4_run32 := by decide +kernel

private theorem box25296_0_gram4_run : box25296_0_gram0_right.bind (run row25296Orientation.signs 39 0x21b7b195b5747483b53184b0b240b140b430b13075b9547697b487b3b0739741423176212180b540b340b140b43054764276917697b496b4b674b2746174b074b483b073b0438261762121809640) = box25296_0_gram4_run32 :=
  run_from_eq row25296Orientation.signs 32 7 0x21b7b195b5747483b53184b0b240b140b430b13075b9547697b487b3b0739741423176212180b540b340b140b43054764276917697b496b4b674b2746174b074b483b073b0438261762121809640 box25296_0_gram4_run0_eq (box25296_0_gram4_run32_eq)

def box25296_0_gram4 : Tree 12 := .close 39 0x21b7b195b5747483b53184b0b240b140b430b13075b9547697b487b3b0739741423176212180b540b340b140b43054764276917697b496b4b674b2746174b074b483b073b0438261762121809640
private theorem box25296_0_gram4_checked : box25296_0_gram4.checkToFrom row25296Orientation.signs (fun _ => false) box25296_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box25296_0_gram4_run (by decide +kernel)

def box25296_0_gram0 : Tree 12 := .split 31 0x6174826176212180617460748261762161747621218082612130321086718271327175417621823021303210b67454935093915390433271763175312160 3 11 (104974601431867) box25296_0_gram1 box25296_0_gram4
private theorem box25296_0_gram0_checked : box25296_0_gram0.checkToFrom row25296Orientation.signs (fun _ => false) box25296_0_start = true :=
  Tree.checkToFrom_split_eq box25296_0_gram0_run box25296_0_gram0_left_eq box25296_0_gram0_right_eq box25296_0_gram1_checked box25296_0_gram4_checked

def box25296_0 : CoherenceTree 12 := .box box25296_0_gram0

theorem box25296_0_checked : box25296_0.withAngles row25296Pattern row25296Orientation.signs row25296Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25296Pattern) (s := row25296Orientation.signs) (cuts := row25296Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box25296_0_gram0)
    box25296_0_start_eq box25296_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
