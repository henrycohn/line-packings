module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19567 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19567_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19567Pattern row19567Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box19567_5_start : Option (Grid 12) := box19567_5_startRows.map Grid.ofRows
private theorem box19567_5_start_eq : (some (angleStart row19567Pattern row19567Cuts (205635062673177, 206004498580110))) = box19567_5_start := by decide +kernel

private def box19567_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_start.bind (run row19567Orientation.signs 7 0x21533210215321303210a1742153))).map Grid.toRows)
private def box19567_5_gram0_run0 : Option (Grid 12) := box19567_5_gram0_run0Rows.map Grid.ofRows
private theorem box19567_5_gram0_run0_eq : (box19567_5_start.bind (run row19567Orientation.signs 7 0x21533210215321303210a1742153)) = box19567_5_gram0_run0 := by decide +kernel

private theorem box19567_5_gram0_run : box19567_5_start.bind (run row19567Orientation.signs 7 0x21533210215321303210a1742153) = box19567_5_gram0_run0 :=
  box19567_5_gram0_run0_eq

private def box19567_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram0_run0 0 0 3 9 (112494026408898) false).map Grid.toRows)
private def box19567_5_gram0_left : Option (Grid 12) := box19567_5_gram0_leftRows.map Grid.ofRows
private theorem box19567_5_gram0_left_eq : splitChild? row19567Orientation.signs box19567_5_gram0_run0 0 0 3 9 (112494026408898) false = box19567_5_gram0_left := by decide +kernel

private def box19567_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram0_run0 0 0 3 9 (112494026408898) true).map Grid.toRows)
private def box19567_5_gram0_right : Option (Grid 12) := box19567_5_gram0_rightRows.map Grid.ofRows
private theorem box19567_5_gram0_right_eq : splitChild? row19567Orientation.signs box19567_5_gram0_run0 0 0 3 9 (112494026408898) true = box19567_5_gram0_right := by decide +kernel

private def box19567_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram0_left.bind (run row19567Orientation.signs 17 0x3210a2966531213032106394a2942153924343212130321043a9a394215321303210))).map Grid.toRows)
private def box19567_5_gram1_run0 : Option (Grid 12) := box19567_5_gram1_run0Rows.map Grid.ofRows
private theorem box19567_5_gram1_run0_eq : (box19567_5_gram0_left.bind (run row19567Orientation.signs 17 0x3210a2966531213032106394a2942153924343212130321043a9a394215321303210)) = box19567_5_gram1_run0 := by decide +kernel

private theorem box19567_5_gram1_run : box19567_5_gram0_left.bind (run row19567Orientation.signs 17 0x3210a2966531213032106394a2942153924343212130321043a9a394215321303210) = box19567_5_gram1_run0 :=
  box19567_5_gram1_run0_eq

private def box19567_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram1_run0 0 0 3 4 (80291471849190) false).map Grid.toRows)
private def box19567_5_gram1_left : Option (Grid 12) := box19567_5_gram1_leftRows.map Grid.ofRows
private theorem box19567_5_gram1_left_eq : splitChild? row19567Orientation.signs box19567_5_gram1_run0 0 0 3 4 (80291471849190) false = box19567_5_gram1_left := by decide +kernel

private def box19567_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram1_run0 0 0 3 4 (80291471849190) true).map Grid.toRows)
private def box19567_5_gram1_right : Option (Grid 12) := box19567_5_gram1_rightRows.map Grid.ofRows
private theorem box19567_5_gram1_right_eq : splitChild? row19567Orientation.signs box19567_5_gram1_run0 0 0 3 4 (80291471849190) true = box19567_5_gram1_right := by decide +kernel

private def box19567_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram1_left.bind (run row19567Orientation.signs 12 0x536265325361635132106394215393a25362a29663949243))).map Grid.toRows)
private def box19567_5_gram2_run0 : Option (Grid 12) := box19567_5_gram2_run0Rows.map Grid.ofRows
private theorem box19567_5_gram2_run0_eq : (box19567_5_gram1_left.bind (run row19567Orientation.signs 12 0x536265325361635132106394215393a25362a29663949243)) = box19567_5_gram2_run0 := by decide +kernel

private theorem box19567_5_gram2_run : box19567_5_gram1_left.bind (run row19567Orientation.signs 12 0x536265325361635132106394215393a25362a29663949243) = box19567_5_gram2_run0 :=
  box19567_5_gram2_run0_eq

def box19567_5_gram2 : Tree 12 := .close 12 0x536265325361635132106394215393a25362a29663949243
private theorem box19567_5_gram2_checked : box19567_5_gram2.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box19567_5_gram2_run (by decide +kernel)

private def box19567_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram1_right.bind (run row19567Orientation.signs 7 0x312032a9a296a394924393a2a342))).map Grid.toRows)
private def box19567_5_gram3_run0 : Option (Grid 12) := box19567_5_gram3_run0Rows.map Grid.ofRows
private theorem box19567_5_gram3_run0_eq : (box19567_5_gram1_right.bind (run row19567Orientation.signs 7 0x312032a9a296a394924393a2a342)) = box19567_5_gram3_run0 := by decide +kernel

private theorem box19567_5_gram3_run : box19567_5_gram1_right.bind (run row19567Orientation.signs 7 0x312032a9a296a394924393a2a342) = box19567_5_gram3_run0 :=
  box19567_5_gram3_run0_eq

def box19567_5_gram3 : Tree 12 := .close 7 0x312032a9a296a394924393a2a342
private theorem box19567_5_gram3_checked : box19567_5_gram3.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box19567_5_gram3_run (by decide +kernel)

def box19567_5_gram1 : Tree 12 := .split 17 0x3210a2966531213032106394a2942153924343212130321043a9a394215321303210 3 4 (80291471849190) box19567_5_gram2 box19567_5_gram3
private theorem box19567_5_gram1_checked : box19567_5_gram1.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box19567_5_gram1_run box19567_5_gram1_left_eq box19567_5_gram1_right_eq box19567_5_gram2_checked box19567_5_gram3_checked

private def box19567_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram0_right.bind (run row19567Orientation.signs 9 0x213032102153213032102153213032102130))).map Grid.toRows)
private def box19567_5_gram4_run0 : Option (Grid 12) := box19567_5_gram4_run0Rows.map Grid.ofRows
private theorem box19567_5_gram4_run0_eq : (box19567_5_gram0_right.bind (run row19567Orientation.signs 9 0x213032102153213032102153213032102130)) = box19567_5_gram4_run0 := by decide +kernel

private theorem box19567_5_gram4_run : box19567_5_gram0_right.bind (run row19567Orientation.signs 9 0x213032102153213032102153213032102130) = box19567_5_gram4_run0 :=
  box19567_5_gram4_run0_eq

private def box19567_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram4_run0 0 0 3 4 (114756288986714) false).map Grid.toRows)
private def box19567_5_gram4_left : Option (Grid 12) := box19567_5_gram4_leftRows.map Grid.ofRows
private theorem box19567_5_gram4_left_eq : splitChild? row19567Orientation.signs box19567_5_gram4_run0 0 0 3 4 (114756288986714) false = box19567_5_gram4_left := by decide +kernel

private def box19567_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram4_run0 0 0 3 4 (114756288986714) true).map Grid.toRows)
private def box19567_5_gram4_right : Option (Grid 12) := box19567_5_gram4_rightRows.map Grid.ofRows
private theorem box19567_5_gram4_right_eq : splitChild? row19567Orientation.signs box19567_5_gram4_run0 0 0 3 4 (114756288986714) true = box19567_5_gram4_right := by decide +kernel

private theorem box19567_5_gram5_run : box19567_5_gram4_left.bind (run row19567Orientation.signs 0 0x0) = box19567_5_gram4_left :=
  run_from_zero row19567Orientation.signs 0 box19567_5_gram4_left

private def box19567_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram4_left 0 0 3 9 (159249262494504) false).map Grid.toRows)
private def box19567_5_gram5_left : Option (Grid 12) := box19567_5_gram5_leftRows.map Grid.ofRows
private theorem box19567_5_gram5_left_eq : splitChild? row19567Orientation.signs box19567_5_gram4_left 0 0 3 9 (159249262494504) false = box19567_5_gram5_left := by decide +kernel

private def box19567_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram4_left 0 0 3 9 (159249262494504) true).map Grid.toRows)
private def box19567_5_gram5_right : Option (Grid 12) := box19567_5_gram5_rightRows.map Grid.ofRows
private theorem box19567_5_gram5_right_eq : splitChild? row19567Orientation.signs box19567_5_gram4_left 0 0 3 9 (159249262494504) true = box19567_5_gram5_right := by decide +kernel

private def box19567_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram5_left.bind (run row19567Orientation.signs 1 0x9031))).map Grid.toRows)
private def box19567_5_gram6_run0 : Option (Grid 12) := box19567_5_gram6_run0Rows.map Grid.ofRows
private theorem box19567_5_gram6_run0_eq : (box19567_5_gram5_left.bind (run row19567Orientation.signs 1 0x9031)) = box19567_5_gram6_run0 := by decide +kernel

private theorem box19567_5_gram6_run : box19567_5_gram5_left.bind (run row19567Orientation.signs 1 0x9031) = box19567_5_gram6_run0 :=
  box19567_5_gram6_run0_eq

private def box19567_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram6_run0 0 0 3 4 (69132184190016) false).map Grid.toRows)
private def box19567_5_gram6_left : Option (Grid 12) := box19567_5_gram6_leftRows.map Grid.ofRows
private theorem box19567_5_gram6_left_eq : splitChild? row19567Orientation.signs box19567_5_gram6_run0 0 0 3 4 (69132184190016) false = box19567_5_gram6_left := by decide +kernel

private def box19567_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram6_run0 0 0 3 4 (69132184190016) true).map Grid.toRows)
private def box19567_5_gram6_right : Option (Grid 12) := box19567_5_gram6_rightRows.map Grid.ofRows
private theorem box19567_5_gram6_right_eq : splitChild? row19567Orientation.signs box19567_5_gram6_run0 0 0 3 4 (69132184190016) true = box19567_5_gram6_right := by decide +kernel

private theorem box19567_5_gram7_run : box19567_5_gram6_left.bind (run row19567Orientation.signs 0 0x0) = box19567_5_gram6_left :=
  run_from_zero row19567Orientation.signs 0 box19567_5_gram6_left

private def box19567_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram6_left 0 0 3 9 (135871644451701) false).map Grid.toRows)
private def box19567_5_gram7_left : Option (Grid 12) := box19567_5_gram7_leftRows.map Grid.ofRows
private theorem box19567_5_gram7_left_eq : splitChild? row19567Orientation.signs box19567_5_gram6_left 0 0 3 9 (135871644451701) false = box19567_5_gram7_left := by decide +kernel

private def box19567_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram6_left 0 0 3 9 (135871644451701) true).map Grid.toRows)
private def box19567_5_gram7_right : Option (Grid 12) := box19567_5_gram7_rightRows.map Grid.ofRows
private theorem box19567_5_gram7_right_eq : splitChild? row19567Orientation.signs box19567_5_gram6_left 0 0 3 9 (135871644451701) true = box19567_5_gram7_right := by decide +kernel

private def box19567_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram7_left.bind (run row19567Orientation.signs 15 0xa197917697a4976497837483876176a176a474a18694a194849381939143))).map Grid.toRows)
private def box19567_5_gram8_run0 : Option (Grid 12) := box19567_5_gram8_run0Rows.map Grid.ofRows
private theorem box19567_5_gram8_run0_eq : (box19567_5_gram7_left.bind (run row19567Orientation.signs 15 0xa197917697a4976497837483876176a176a474a18694a194849381939143)) = box19567_5_gram8_run0 := by decide +kernel

private theorem box19567_5_gram8_run : box19567_5_gram7_left.bind (run row19567Orientation.signs 15 0xa197917697a4976497837483876176a176a474a18694a194849381939143) = box19567_5_gram8_run0 :=
  box19567_5_gram8_run0_eq

def box19567_5_gram8 : Tree 12 := .close 15 0xa197917697a4976497837483876176a176a474a18694a194849381939143
private theorem box19567_5_gram8_checked : box19567_5_gram8.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box19567_5_gram8_run (by decide +kernel)

private def box19567_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram7_right.bind (run row19567Orientation.signs 13 0x978397a187619764976376a174a186946394a194849381939143))).map Grid.toRows)
private def box19567_5_gram9_run0 : Option (Grid 12) := box19567_5_gram9_run0Rows.map Grid.ofRows
private theorem box19567_5_gram9_run0_eq : (box19567_5_gram7_right.bind (run row19567Orientation.signs 13 0x978397a187619764976376a174a186946394a194849381939143)) = box19567_5_gram9_run0 := by decide +kernel

private theorem box19567_5_gram9_run : box19567_5_gram7_right.bind (run row19567Orientation.signs 13 0x978397a187619764976376a174a186946394a194849381939143) = box19567_5_gram9_run0 :=
  box19567_5_gram9_run0_eq

def box19567_5_gram9 : Tree 12 := .close 13 0x978397a187619764976376a174a186946394a194849381939143
private theorem box19567_5_gram9_checked : box19567_5_gram9.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box19567_5_gram9_run (by decide +kernel)

def box19567_5_gram7 : Tree 12 := .split 0 0x0 3 9 (135871644451701) box19567_5_gram8 box19567_5_gram9
private theorem box19567_5_gram7_checked : box19567_5_gram7.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box19567_5_gram7_run box19567_5_gram7_left_eq box19567_5_gram7_right_eq box19567_5_gram8_checked box19567_5_gram9_checked

private def box19567_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram6_right.bind (run row19567Orientation.signs 31 0xa890814390628490a894609490628490609490626052a04250212130a296a094609421539243906260526532502132406394a294609492439043a0414031))).map Grid.toRows)
private def box19567_5_gram10_run0 : Option (Grid 12) := box19567_5_gram10_run0Rows.map Grid.ofRows
private theorem box19567_5_gram10_run0_eq : (box19567_5_gram6_right.bind (run row19567Orientation.signs 31 0xa890814390628490a894609490628490609490626052a04250212130a296a094609421539243906260526532502132406394a294609492439043a0414031)) = box19567_5_gram10_run0 := by decide +kernel

private theorem box19567_5_gram10_run : box19567_5_gram6_right.bind (run row19567Orientation.signs 31 0xa890814390628490a894609490628490609490626052a04250212130a296a094609421539243906260526532502132406394a294609492439043a0414031) = box19567_5_gram10_run0 :=
  box19567_5_gram10_run0_eq

private def box19567_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram10_run0 0 0 3 9 (135871644451701) false).map Grid.toRows)
private def box19567_5_gram10_left : Option (Grid 12) := box19567_5_gram10_leftRows.map Grid.ofRows
private theorem box19567_5_gram10_left_eq : splitChild? row19567Orientation.signs box19567_5_gram10_run0 0 0 3 9 (135871644451701) false = box19567_5_gram10_left := by decide +kernel

private def box19567_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram10_run0 0 0 3 9 (135871644451701) true).map Grid.toRows)
private def box19567_5_gram10_right : Option (Grid 12) := box19567_5_gram10_rightRows.map Grid.ofRows
private theorem box19567_5_gram10_right_eq : splitChild? row19567Orientation.signs box19567_5_gram10_run0 0 0 3 9 (135871644451701) true = box19567_5_gram10_right := by decide +kernel

private def box19567_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram10_left.bind (run row19567Orientation.signs 21 0xa870873080a970a9a09890a670a39783a873a0738731a89070a9a394a094819397839143904370818731))).map Grid.toRows)
private def box19567_5_gram11_run0 : Option (Grid 12) := box19567_5_gram11_run0Rows.map Grid.ofRows
private theorem box19567_5_gram11_run0_eq : (box19567_5_gram10_left.bind (run row19567Orientation.signs 21 0xa870873080a970a9a09890a670a39783a873a0738731a89070a9a394a094819397839143904370818731)) = box19567_5_gram11_run0 := by decide +kernel

private theorem box19567_5_gram11_run : box19567_5_gram10_left.bind (run row19567Orientation.signs 21 0xa870873080a970a9a09890a670a39783a873a0738731a89070a9a394a094819397839143904370818731) = box19567_5_gram11_run0 :=
  box19567_5_gram11_run0_eq

def box19567_5_gram11 : Tree 12 := .close 21 0xa870873080a970a9a09890a670a39783a873a0738731a89070a9a394a094819397839143904370818731
private theorem box19567_5_gram11_checked : box19567_5_gram11.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box19567_5_gram11_run (by decide +kernel)

private def box19567_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram10_right.bind (run row19567Orientation.signs 10 0xa07370a9a3989783a87370818731a39481939143))).map Grid.toRows)
private def box19567_5_gram12_run0 : Option (Grid 12) := box19567_5_gram12_run0Rows.map Grid.ofRows
private theorem box19567_5_gram12_run0_eq : (box19567_5_gram10_right.bind (run row19567Orientation.signs 10 0xa07370a9a3989783a87370818731a39481939143)) = box19567_5_gram12_run0 := by decide +kernel

private theorem box19567_5_gram12_run : box19567_5_gram10_right.bind (run row19567Orientation.signs 10 0xa07370a9a3989783a87370818731a39481939143) = box19567_5_gram12_run0 :=
  box19567_5_gram12_run0_eq

def box19567_5_gram12 : Tree 12 := .close 10 0xa07370a9a3989783a87370818731a39481939143
private theorem box19567_5_gram12_checked : box19567_5_gram12.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box19567_5_gram12_run (by decide +kernel)

def box19567_5_gram10 : Tree 12 := .split 31 0xa890814390628490a894609490628490609490626052a04250212130a296a094609421539243906260526532502132406394a294609492439043a0414031 3 9 (135871644451701) box19567_5_gram11 box19567_5_gram12
private theorem box19567_5_gram10_checked : box19567_5_gram10.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box19567_5_gram10_run box19567_5_gram10_left_eq box19567_5_gram10_right_eq box19567_5_gram11_checked box19567_5_gram12_checked

def box19567_5_gram6 : Tree 12 := .split 1 0x9031 3 4 (69132184190016) box19567_5_gram7 box19567_5_gram10
private theorem box19567_5_gram6_checked : box19567_5_gram6.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box19567_5_gram6_run box19567_5_gram6_left_eq box19567_5_gram6_right_eq box19567_5_gram7_checked box19567_5_gram10_checked

private def box19567_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram5_right.bind (run row19567Orientation.signs 2 0x81939143))).map Grid.toRows)
private def box19567_5_gram13_run0 : Option (Grid 12) := box19567_5_gram13_run0Rows.map Grid.ofRows
private theorem box19567_5_gram13_run0_eq : (box19567_5_gram5_right.bind (run row19567Orientation.signs 2 0x81939143)) = box19567_5_gram13_run0 := by decide +kernel

private theorem box19567_5_gram13_run : box19567_5_gram5_right.bind (run row19567Orientation.signs 2 0x81939143) = box19567_5_gram13_run0 :=
  box19567_5_gram13_run0_eq

private def box19567_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram13_run0 0 0 3 4 (69132184190016) false).map Grid.toRows)
private def box19567_5_gram13_left : Option (Grid 12) := box19567_5_gram13_leftRows.map Grid.ofRows
private theorem box19567_5_gram13_left_eq : splitChild? row19567Orientation.signs box19567_5_gram13_run0 0 0 3 4 (69132184190016) false = box19567_5_gram13_left := by decide +kernel

private def box19567_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram13_run0 0 0 3 4 (69132184190016) true).map Grid.toRows)
private def box19567_5_gram13_right : Option (Grid 12) := box19567_5_gram13_rightRows.map Grid.ofRows
private theorem box19567_5_gram13_right_eq : splitChild? row19567Orientation.signs box19567_5_gram13_run0 0 0 3 4 (69132184190016) true = box19567_5_gram13_right := by decide +kernel

private def box19567_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram13_left.bind (run row19567Orientation.signs 12 0xa197978397a1876186949764978376a174a1a19491438431))).map Grid.toRows)
private def box19567_5_gram14_run0 : Option (Grid 12) := box19567_5_gram14_run0Rows.map Grid.ofRows
private theorem box19567_5_gram14_run0_eq : (box19567_5_gram13_left.bind (run row19567Orientation.signs 12 0xa197978397a1876186949764978376a174a1a19491438431)) = box19567_5_gram14_run0 := by decide +kernel

private theorem box19567_5_gram14_run : box19567_5_gram13_left.bind (run row19567Orientation.signs 12 0xa197978397a1876186949764978376a174a1a19491438431) = box19567_5_gram14_run0 :=
  box19567_5_gram14_run0_eq

def box19567_5_gram14 : Tree 12 := .close 12 0xa197978397a1876186949764978376a174a1a19491438431
private theorem box19567_5_gram14_checked : box19567_5_gram14.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box19567_5_gram14_run (by decide +kernel)

private def box19567_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram13_right.bind (run row19567Orientation.signs 4 0x21303240a0414031))).map Grid.toRows)
private def box19567_5_gram15_run0 : Option (Grid 12) := box19567_5_gram15_run0Rows.map Grid.ofRows
private theorem box19567_5_gram15_run0_eq : (box19567_5_gram13_right.bind (run row19567Orientation.signs 4 0x21303240a0414031)) = box19567_5_gram15_run0 := by decide +kernel

private theorem box19567_5_gram15_run : box19567_5_gram13_right.bind (run row19567Orientation.signs 4 0x21303240a0414031) = box19567_5_gram15_run0 :=
  box19567_5_gram15_run0_eq

private def box19567_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram15_run0 0 0 3 9 (182626880537307) false).map Grid.toRows)
private def box19567_5_gram15_left : Option (Grid 12) := box19567_5_gram15_leftRows.map Grid.ofRows
private theorem box19567_5_gram15_left_eq : splitChild? row19567Orientation.signs box19567_5_gram15_run0 0 0 3 9 (182626880537307) false = box19567_5_gram15_left := by decide +kernel

private def box19567_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram15_run0 0 0 3 9 (182626880537307) true).map Grid.toRows)
private def box19567_5_gram15_right : Option (Grid 12) := box19567_5_gram15_rightRows.map Grid.ofRows
private theorem box19567_5_gram15_right_eq : splitChild? row19567Orientation.signs box19567_5_gram15_run0 0 0 3 9 (182626880537307) true = box19567_5_gram15_right := by decide +kernel

private def box19567_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram15_left.bind (run row19567Orientation.signs 14 0x978370818731a8908143a296a894a394a294a0948493924390439031))).map Grid.toRows)
private def box19567_5_gram16_run0 : Option (Grid 12) := box19567_5_gram16_run0Rows.map Grid.ofRows
private theorem box19567_5_gram16_run0_eq : (box19567_5_gram15_left.bind (run row19567Orientation.signs 14 0x978370818731a8908143a296a894a394a294a0948493924390439031)) = box19567_5_gram16_run0 := by decide +kernel

private theorem box19567_5_gram16_run : box19567_5_gram15_left.bind (run row19567Orientation.signs 14 0x978370818731a8908143a296a894a394a294a0948493924390439031) = box19567_5_gram16_run0 :=
  box19567_5_gram16_run0_eq

private def box19567_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram16_run0 0 0 3 4 (91944236588365) false).map Grid.toRows)
private def box19567_5_gram16_left : Option (Grid 12) := box19567_5_gram16_leftRows.map Grid.ofRows
private theorem box19567_5_gram16_left_eq : splitChild? row19567Orientation.signs box19567_5_gram16_run0 0 0 3 4 (91944236588365) false = box19567_5_gram16_left := by decide +kernel

private def box19567_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram16_run0 0 0 3 4 (91944236588365) true).map Grid.toRows)
private def box19567_5_gram16_right : Option (Grid 12) := box19567_5_gram16_rightRows.map Grid.ofRows
private theorem box19567_5_gram16_right_eq : splitChild? row19567Orientation.signs box19567_5_gram16_run0 0 0 3 4 (91944236588365) true = box19567_5_gram16_right := by decide +kernel

private def box19567_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram16_left.bind (run row19567Orientation.signs 26 0x817687b5876586a48694a87375638543814361526532543276a17561854184903240a3946394a194914381439043804354314031))).map Grid.toRows)
private def box19567_5_gram17_run0 : Option (Grid 12) := box19567_5_gram17_run0Rows.map Grid.ofRows
private theorem box19567_5_gram17_run0_eq : (box19567_5_gram16_left.bind (run row19567Orientation.signs 26 0x817687b5876586a48694a87375638543814361526532543276a17561854184903240a3946394a194914381439043804354314031)) = box19567_5_gram17_run0 := by decide +kernel

private theorem box19567_5_gram17_run : box19567_5_gram16_left.bind (run row19567Orientation.signs 26 0x817687b5876586a48694a87375638543814361526532543276a17561854184903240a3946394a194914381439043804354314031) = box19567_5_gram17_run0 :=
  box19567_5_gram17_run0_eq

def box19567_5_gram17 : Tree 12 := .close 26 0x817687b5876586a48694a87375638543814361526532543276a17561854184903240a3946394a194914381439043804354314031
private theorem box19567_5_gram17_checked : box19567_5_gram17.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box19567_5_gram17_run (by decide +kernel)

private def box19567_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram16_right.bind (run row19567Orientation.signs 18 0xa37272a172a0723070a9a098a296a194a0949264a8739143214390438043a34242314031))).map Grid.toRows)
private def box19567_5_gram18_run0 : Option (Grid 12) := box19567_5_gram18_run0Rows.map Grid.ofRows
private theorem box19567_5_gram18_run0_eq : (box19567_5_gram16_right.bind (run row19567Orientation.signs 18 0xa37272a172a0723070a9a098a296a194a0949264a8739143214390438043a34242314031)) = box19567_5_gram18_run0 := by decide +kernel

private theorem box19567_5_gram18_run : box19567_5_gram16_right.bind (run row19567Orientation.signs 18 0xa37272a172a0723070a9a098a296a194a0949264a8739143214390438043a34242314031) = box19567_5_gram18_run0 :=
  box19567_5_gram18_run0_eq

def box19567_5_gram18 : Tree 12 := .close 18 0xa37272a172a0723070a9a098a296a194a0949264a8739143214390438043a34242314031
private theorem box19567_5_gram18_checked : box19567_5_gram18.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box19567_5_gram18_run (by decide +kernel)

def box19567_5_gram16 : Tree 12 := .split 14 0x978370818731a8908143a296a894a394a294a0948493924390439031 3 4 (91944236588365) box19567_5_gram17 box19567_5_gram18
private theorem box19567_5_gram16_checked : box19567_5_gram16.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box19567_5_gram16_run box19567_5_gram16_left_eq box19567_5_gram16_right_eq box19567_5_gram17_checked box19567_5_gram18_checked

private def box19567_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram15_right.bind (run row19567Orientation.signs 2 0x84939031))).map Grid.toRows)
private def box19567_5_gram19_run0 : Option (Grid 12) := box19567_5_gram19_run0Rows.map Grid.ofRows
private theorem box19567_5_gram19_run0_eq : (box19567_5_gram15_right.bind (run row19567Orientation.signs 2 0x84939031)) = box19567_5_gram19_run0 := by decide +kernel

private theorem box19567_5_gram19_run : box19567_5_gram15_right.bind (run row19567Orientation.signs 2 0x84939031) = box19567_5_gram19_run0 :=
  box19567_5_gram19_run0_eq

private def box19567_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram19_run0 0 0 3 4 (91944236588365) false).map Grid.toRows)
private def box19567_5_gram19_left : Option (Grid 12) := box19567_5_gram19_leftRows.map Grid.ofRows
private theorem box19567_5_gram19_left_eq : splitChild? row19567Orientation.signs box19567_5_gram19_run0 0 0 3 4 (91944236588365) false = box19567_5_gram19_left := by decide +kernel

private def box19567_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram19_run0 0 0 3 4 (91944236588365) true).map Grid.toRows)
private def box19567_5_gram19_right : Option (Grid 12) := box19567_5_gram19_rightRows.map Grid.ofRows
private theorem box19567_5_gram19_right_eq : splitChild? row19567Orientation.signs box19567_5_gram19_run0 0 0 3 4 (91944236588365) true = box19567_5_gram19_right := by decide +kernel

private def box19567_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram19_left.bind (run row19567Orientation.signs 24 0x817687b5869475638643854381436532543276a1632184903240213085106394a1946194914381439043804340313240))).map Grid.toRows)
private def box19567_5_gram20_run0 : Option (Grid 12) := box19567_5_gram20_run0Rows.map Grid.ofRows
private theorem box19567_5_gram20_run0_eq : (box19567_5_gram19_left.bind (run row19567Orientation.signs 24 0x817687b5869475638643854381436532543276a1632184903240213085106394a1946194914381439043804340313240)) = box19567_5_gram20_run0 := by decide +kernel

private theorem box19567_5_gram20_run : box19567_5_gram19_left.bind (run row19567Orientation.signs 24 0x817687b5869475638643854381436532543276a1632184903240213085106394a1946194914381439043804340313240) = box19567_5_gram20_run0 :=
  box19567_5_gram20_run0_eq

def box19567_5_gram20 : Tree 12 := .close 24 0x817687b5869475638643854381436532543276a1632184903240213085106394a1946194914381439043804340313240
private theorem box19567_5_gram20_checked : box19567_5_gram20.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box19567_5_gram20_run (by decide +kernel)

private def box19567_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram19_right.bind (run row19567Orientation.signs 11 0x20646042603242312130321063946094214390434031))).map Grid.toRows)
private def box19567_5_gram21_run0 : Option (Grid 12) := box19567_5_gram21_run0Rows.map Grid.ofRows
private theorem box19567_5_gram21_run0_eq : (box19567_5_gram19_right.bind (run row19567Orientation.signs 11 0x20646042603242312130321063946094214390434031)) = box19567_5_gram21_run0 := by decide +kernel

private theorem box19567_5_gram21_run : box19567_5_gram19_right.bind (run row19567Orientation.signs 11 0x20646042603242312130321063946094214390434031) = box19567_5_gram21_run0 :=
  box19567_5_gram21_run0_eq

def box19567_5_gram21 : Tree 12 := .close 11 0x20646042603242312130321063946094214390434031
private theorem box19567_5_gram21_checked : box19567_5_gram21.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box19567_5_gram21_run (by decide +kernel)

def box19567_5_gram19 : Tree 12 := .split 2 0x84939031 3 4 (91944236588365) box19567_5_gram20 box19567_5_gram21
private theorem box19567_5_gram19_checked : box19567_5_gram19.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box19567_5_gram19_run box19567_5_gram19_left_eq box19567_5_gram19_right_eq box19567_5_gram20_checked box19567_5_gram21_checked

def box19567_5_gram15 : Tree 12 := .split 4 0x21303240a0414031 3 9 (182626880537307) box19567_5_gram16 box19567_5_gram19
private theorem box19567_5_gram15_checked : box19567_5_gram15.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box19567_5_gram15_run box19567_5_gram15_left_eq box19567_5_gram15_right_eq box19567_5_gram16_checked box19567_5_gram19_checked

def box19567_5_gram13 : Tree 12 := .split 2 0x81939143 3 4 (69132184190016) box19567_5_gram14 box19567_5_gram15
private theorem box19567_5_gram13_checked : box19567_5_gram13.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box19567_5_gram13_run box19567_5_gram13_left_eq box19567_5_gram13_right_eq box19567_5_gram14_checked box19567_5_gram15_checked

def box19567_5_gram5 : Tree 12 := .split 0 0x0 3 9 (159249262494504) box19567_5_gram6 box19567_5_gram13
private theorem box19567_5_gram5_checked : box19567_5_gram5.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box19567_5_gram5_run box19567_5_gram5_left_eq box19567_5_gram5_right_eq box19567_5_gram6_checked box19567_5_gram13_checked

private theorem box19567_5_gram22_run : box19567_5_gram4_right.bind (run row19567Orientation.signs 0 0x0) = box19567_5_gram4_right :=
  run_from_zero row19567Orientation.signs 0 box19567_5_gram4_right

private def box19567_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram4_right 0 0 3 9 (159249262494504) false).map Grid.toRows)
private def box19567_5_gram22_left : Option (Grid 12) := box19567_5_gram22_leftRows.map Grid.ofRows
private theorem box19567_5_gram22_left_eq : splitChild? row19567Orientation.signs box19567_5_gram4_right 0 0 3 9 (159249262494504) false = box19567_5_gram22_left := by decide +kernel

private def box19567_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram4_right 0 0 3 9 (159249262494504) true).map Grid.toRows)
private def box19567_5_gram22_right : Option (Grid 12) := box19567_5_gram22_rightRows.map Grid.ofRows
private theorem box19567_5_gram22_right_eq : splitChild? row19567Orientation.signs box19567_5_gram4_right 0 0 3 9 (159249262494504) true = box19567_5_gram22_right := by decide +kernel

private def box19567_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram22_left.bind (run row19567Orientation.signs 13 0x6052604265326032503232414231403143212130324143a96394))).map Grid.toRows)
private def box19567_5_gram23_run0 : Option (Grid 12) := box19567_5_gram23_run0Rows.map Grid.ofRows
private theorem box19567_5_gram23_run0_eq : (box19567_5_gram22_left.bind (run row19567Orientation.signs 13 0x6052604265326032503232414231403143212130324143a96394)) = box19567_5_gram23_run0 := by decide +kernel

private theorem box19567_5_gram23_run : box19567_5_gram22_left.bind (run row19567Orientation.signs 13 0x6052604265326032503232414231403143212130324143a96394) = box19567_5_gram23_run0 :=
  box19567_5_gram23_run0_eq

def box19567_5_gram23 : Tree 12 := .close 13 0x6052604265326032503232414231403143212130324143a96394
private theorem box19567_5_gram23_checked : box19567_5_gram23.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box19567_5_gram23_run (by decide +kernel)

private theorem box19567_5_gram24_run : box19567_5_gram22_right.bind (run row19567Orientation.signs 0 0x0) = box19567_5_gram22_right :=
  run_from_zero row19567Orientation.signs 0 box19567_5_gram22_right

private def box19567_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram22_right 0 0 3 4 (158022081745330) false).map Grid.toRows)
private def box19567_5_gram24_left : Option (Grid 12) := box19567_5_gram24_leftRows.map Grid.ofRows
private theorem box19567_5_gram24_left_eq : splitChild? row19567Orientation.signs box19567_5_gram22_right 0 0 3 4 (158022081745330) false = box19567_5_gram24_left := by decide +kernel

private def box19567_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_5_gram22_right 0 0 3 4 (158022081745330) true).map Grid.toRows)
private def box19567_5_gram24_right : Option (Grid 12) := box19567_5_gram24_rightRows.map Grid.ofRows
private theorem box19567_5_gram24_right_eq : splitChild? row19567Orientation.signs box19567_5_gram22_right 0 0 3 4 (158022081745330) true = box19567_5_gram24_right := by decide +kernel

private def box19567_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram24_left.bind (run row19567Orientation.signs 6 0x432121303210214332414321))).map Grid.toRows)
private def box19567_5_gram25_run0 : Option (Grid 12) := box19567_5_gram25_run0Rows.map Grid.ofRows
private theorem box19567_5_gram25_run0_eq : (box19567_5_gram24_left.bind (run row19567Orientation.signs 6 0x432121303210214332414321)) = box19567_5_gram25_run0 := by decide +kernel

private theorem box19567_5_gram25_run : box19567_5_gram24_left.bind (run row19567Orientation.signs 6 0x432121303210214332414321) = box19567_5_gram25_run0 :=
  box19567_5_gram25_run0_eq

def box19567_5_gram25 : Tree 12 := .close 6 0x432121303210214332414321
private theorem box19567_5_gram25_checked : box19567_5_gram25.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box19567_5_gram25_run (by decide +kernel)

private def box19567_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_5_gram24_right.bind (run row19567Orientation.signs 2 0x70434321))).map Grid.toRows)
private def box19567_5_gram26_run0 : Option (Grid 12) := box19567_5_gram26_run0Rows.map Grid.ofRows
private theorem box19567_5_gram26_run0_eq : (box19567_5_gram24_right.bind (run row19567Orientation.signs 2 0x70434321)) = box19567_5_gram26_run0 := by decide +kernel

private theorem box19567_5_gram26_run : box19567_5_gram24_right.bind (run row19567Orientation.signs 2 0x70434321) = box19567_5_gram26_run0 :=
  box19567_5_gram26_run0_eq

def box19567_5_gram26 : Tree 12 := .close 2 0x70434321
private theorem box19567_5_gram26_checked : box19567_5_gram26.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box19567_5_gram26_run (by decide +kernel)

def box19567_5_gram24 : Tree 12 := .split 0 0x0 3 4 (158022081745330) box19567_5_gram25 box19567_5_gram26
private theorem box19567_5_gram24_checked : box19567_5_gram24.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box19567_5_gram24_run box19567_5_gram24_left_eq box19567_5_gram24_right_eq box19567_5_gram25_checked box19567_5_gram26_checked

def box19567_5_gram22 : Tree 12 := .split 0 0x0 3 9 (159249262494504) box19567_5_gram23 box19567_5_gram24
private theorem box19567_5_gram22_checked : box19567_5_gram22.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box19567_5_gram22_run box19567_5_gram22_left_eq box19567_5_gram22_right_eq box19567_5_gram23_checked box19567_5_gram24_checked

def box19567_5_gram4 : Tree 12 := .split 9 0x213032102153213032102153213032102130 3 4 (114756288986714) box19567_5_gram5 box19567_5_gram22
private theorem box19567_5_gram4_checked : box19567_5_gram4.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box19567_5_gram4_run box19567_5_gram4_left_eq box19567_5_gram4_right_eq box19567_5_gram5_checked box19567_5_gram22_checked

def box19567_5_gram0 : Tree 12 := .split 7 0x21533210215321303210a1742153 3 9 (112494026408898) box19567_5_gram1 box19567_5_gram4
private theorem box19567_5_gram0_checked : box19567_5_gram0.checkToFrom row19567Orientation.signs (fun _ => false) box19567_5_start = true :=
  Tree.checkToFrom_split_eq box19567_5_gram0_run box19567_5_gram0_left_eq box19567_5_gram0_right_eq box19567_5_gram1_checked box19567_5_gram4_checked

def box19567_5 : CoherenceTree 12 := .box box19567_5_gram0

theorem box19567_5_checked : box19567_5.withAngles row19567Pattern row19567Orientation.signs row19567Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19567Pattern) (s := row19567Orientation.signs) (cuts := row19567Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box19567_5_gram0)
    box19567_5_start_eq box19567_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
