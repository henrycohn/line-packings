module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11134 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11134_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11134Pattern row11134Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11134_9_start : Option (Grid 12) := box11134_9_startRows.map Grid.ofRows
private theorem box11134_9_start_eq : (some (angleStart row11134Pattern row11134Cuts (207112806300908, 207482242207841))) = box11134_9_start := by decide +kernel

private def box11134_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_start.bind (run row11134Orientation.signs 4 0x93b8b39893b8b398))).map Grid.toRows)
private def box11134_9_gram0_run0 : Option (Grid 12) := box11134_9_gram0_run0Rows.map Grid.ofRows
private theorem box11134_9_gram0_run0_eq : (box11134_9_start.bind (run row11134Orientation.signs 4 0x93b8b39893b8b398)) = box11134_9_gram0_run0 := by decide +kernel

private theorem box11134_9_gram0_run : box11134_9_start.bind (run row11134Orientation.signs 4 0x93b8b39893b8b398) = box11134_9_gram0_run0 :=
  box11134_9_gram0_run0_eq

private def box11134_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_9_gram0_run0 0 0 3 6 (111930186408195) false).map Grid.toRows)
private def box11134_9_gram0_left : Option (Grid 12) := box11134_9_gram0_leftRows.map Grid.ofRows
private theorem box11134_9_gram0_left_eq : splitChild? row11134Orientation.signs box11134_9_gram0_run0 0 0 3 6 (111930186408195) false = box11134_9_gram0_left := by decide +kernel

private def box11134_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_9_gram0_run0 0 0 3 6 (111930186408195) true).map Grid.toRows)
private def box11134_9_gram0_right : Option (Grid 12) := box11134_9_gram0_rightRows.map Grid.ofRows
private theorem box11134_9_gram0_right_eq : splitChild? row11134Orientation.signs box11134_9_gram0_run0 0 0 3 6 (111930186408195) true = box11134_9_gram0_right := by decide +kernel

private theorem box11134_9_gram1_run : box11134_9_gram0_left.bind (run row11134Orientation.signs 0 0x0) = box11134_9_gram0_left :=
  run_from_zero row11134Orientation.signs 0 box11134_9_gram0_left

private def box11134_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_9_gram0_left 0 0 3 4 (103172542534525) false).map Grid.toRows)
private def box11134_9_gram1_left : Option (Grid 12) := box11134_9_gram1_leftRows.map Grid.ofRows
private theorem box11134_9_gram1_left_eq : splitChild? row11134Orientation.signs box11134_9_gram0_left 0 0 3 4 (103172542534525) false = box11134_9_gram1_left := by decide +kernel

private def box11134_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_9_gram0_left 0 0 3 4 (103172542534525) true).map Grid.toRows)
private def box11134_9_gram1_right : Option (Grid 12) := box11134_9_gram1_rightRows.map Grid.ofRows
private theorem box11134_9_gram1_right_eq : splitChild? row11134Orientation.signs box11134_9_gram0_left 0 0 3 4 (103172542534525) true = box11134_9_gram1_right := by decide +kernel

private def box11134_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram1_left.bind (run row11134Orientation.signs 2 0x32102140))).map Grid.toRows)
private def box11134_9_gram2_run0 : Option (Grid 12) := box11134_9_gram2_run0Rows.map Grid.ofRows
private theorem box11134_9_gram2_run0_eq : (box11134_9_gram1_left.bind (run row11134Orientation.signs 2 0x32102140)) = box11134_9_gram2_run0 := by decide +kernel

private theorem box11134_9_gram2_run : box11134_9_gram1_left.bind (run row11134Orientation.signs 2 0x32102140) = box11134_9_gram2_run0 :=
  box11134_9_gram2_run0_eq

private def box11134_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_9_gram2_run0 0 0 3 6 (67623796635054) false).map Grid.toRows)
private def box11134_9_gram2_left : Option (Grid 12) := box11134_9_gram2_leftRows.map Grid.ofRows
private theorem box11134_9_gram2_left_eq : splitChild? row11134Orientation.signs box11134_9_gram2_run0 0 0 3 6 (67623796635054) false = box11134_9_gram2_left := by decide +kernel

private def box11134_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_9_gram2_run0 0 0 3 6 (67623796635054) true).map Grid.toRows)
private def box11134_9_gram2_right : Option (Grid 12) := box11134_9_gram2_rightRows.map Grid.ofRows
private theorem box11134_9_gram2_right_eq : splitChild? row11134Orientation.signs box11134_9_gram2_run0 0 0 3 6 (67623796635054) true = box11134_9_gram2_right := by decide +kernel

private def box11134_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram2_left.bind (run row11134Orientation.signs 13 0xb43232613241432121306320439632b4b24393b8b39893646031))).map Grid.toRows)
private def box11134_9_gram3_run0 : Option (Grid 12) := box11134_9_gram3_run0Rows.map Grid.ofRows
private theorem box11134_9_gram3_run0_eq : (box11134_9_gram2_left.bind (run row11134Orientation.signs 13 0xb43232613241432121306320439632b4b24393b8b39893646031)) = box11134_9_gram3_run0 := by decide +kernel

private theorem box11134_9_gram3_run : box11134_9_gram2_left.bind (run row11134Orientation.signs 13 0xb43232613241432121306320439632b4b24393b8b39893646031) = box11134_9_gram3_run0 :=
  box11134_9_gram3_run0_eq

def box11134_9_gram3 : Tree 12 := .close 13 0xb43232613241432121306320439632b4b24393b8b39893646031
private theorem box11134_9_gram3_checked : box11134_9_gram3.checkToFrom row11134Orientation.signs (fun _ => false) box11134_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box11134_9_gram3_run (by decide +kernel)

private theorem box11134_9_gram4_run : box11134_9_gram2_right.bind (run row11134Orientation.signs 0 0x0) = box11134_9_gram2_right :=
  run_from_zero row11134Orientation.signs 0 box11134_9_gram2_right

private def box11134_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_9_gram2_right 0 0 3 4 (63244974698219) false).map Grid.toRows)
private def box11134_9_gram4_left : Option (Grid 12) := box11134_9_gram4_leftRows.map Grid.ofRows
private theorem box11134_9_gram4_left_eq : splitChild? row11134Orientation.signs box11134_9_gram2_right 0 0 3 4 (63244974698219) false = box11134_9_gram4_left := by decide +kernel

private def box11134_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_9_gram2_right 0 0 3 4 (63244974698219) true).map Grid.toRows)
private def box11134_9_gram4_right : Option (Grid 12) := box11134_9_gram4_rightRows.map Grid.ofRows
private theorem box11134_9_gram4_right_eq : splitChild? row11134Orientation.signs box11134_9_gram2_right 0 0 3 4 (63244974698219) true = box11134_9_gram4_right := by decide +kernel

private def box11134_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram4_left.bind (run row11134Orientation.signs 13 0x946393b8b34232102130b39832b4b243324093b8b39893644031))).map Grid.toRows)
private def box11134_9_gram5_run0 : Option (Grid 12) := box11134_9_gram5_run0Rows.map Grid.ofRows
private theorem box11134_9_gram5_run0_eq : (box11134_9_gram4_left.bind (run row11134Orientation.signs 13 0x946393b8b34232102130b39832b4b243324093b8b39893644031)) = box11134_9_gram5_run0 := by decide +kernel

private theorem box11134_9_gram5_run : box11134_9_gram4_left.bind (run row11134Orientation.signs 13 0x946393b8b34232102130b39832b4b243324093b8b39893644031) = box11134_9_gram5_run0 :=
  box11134_9_gram5_run0_eq

def box11134_9_gram5 : Tree 12 := .close 13 0x946393b8b34232102130b39832b4b243324093b8b39893644031
private theorem box11134_9_gram5_checked : box11134_9_gram5.checkToFrom row11134Orientation.signs (fun _ => false) box11134_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box11134_9_gram5_run (by decide +kernel)

private def box11134_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram4_right.bind (run row11134Orientation.signs 7 0x62939263924393b8b34232404031))).map Grid.toRows)
private def box11134_9_gram6_run0 : Option (Grid 12) := box11134_9_gram6_run0Rows.map Grid.ofRows
private theorem box11134_9_gram6_run0_eq : (box11134_9_gram4_right.bind (run row11134Orientation.signs 7 0x62939263924393b8b34232404031)) = box11134_9_gram6_run0 := by decide +kernel

private theorem box11134_9_gram6_run : box11134_9_gram4_right.bind (run row11134Orientation.signs 7 0x62939263924393b8b34232404031) = box11134_9_gram6_run0 :=
  box11134_9_gram6_run0_eq

def box11134_9_gram6 : Tree 12 := .close 7 0x62939263924393b8b34232404031
private theorem box11134_9_gram6_checked : box11134_9_gram6.checkToFrom row11134Orientation.signs (fun _ => false) box11134_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box11134_9_gram6_run (by decide +kernel)

def box11134_9_gram4 : Tree 12 := .split 0 0x0 3 4 (63244974698219) box11134_9_gram5 box11134_9_gram6
private theorem box11134_9_gram4_checked : box11134_9_gram4.checkToFrom row11134Orientation.signs (fun _ => false) box11134_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box11134_9_gram4_run box11134_9_gram4_left_eq box11134_9_gram4_right_eq box11134_9_gram5_checked box11134_9_gram6_checked

def box11134_9_gram2 : Tree 12 := .split 2 0x32102140 3 6 (67623796635054) box11134_9_gram3 box11134_9_gram4
private theorem box11134_9_gram2_checked : box11134_9_gram2.checkToFrom row11134Orientation.signs (fun _ => false) box11134_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11134_9_gram2_run box11134_9_gram2_left_eq box11134_9_gram2_right_eq box11134_9_gram3_checked box11134_9_gram4_checked

private def box11134_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram1_right.bind (run row11134Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11134_9_gram7_run0 : Option (Grid 12) := box11134_9_gram7_run0Rows.map Grid.ofRows
private theorem box11134_9_gram7_run0_eq : (box11134_9_gram1_right.bind (run row11134Orientation.signs 1 0x3041)) = box11134_9_gram7_run0 := by decide +kernel

private theorem box11134_9_gram7_run : box11134_9_gram1_right.bind (run row11134Orientation.signs 1 0x3041) = box11134_9_gram7_run0 :=
  box11134_9_gram7_run0_eq

def box11134_9_gram7 : Tree 12 := .close 1 0x3041
private theorem box11134_9_gram7_checked : box11134_9_gram7.checkToFrom row11134Orientation.signs (fun _ => false) box11134_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box11134_9_gram7_run (by decide +kernel)

def box11134_9_gram1 : Tree 12 := .split 0 0x0 3 4 (103172542534525) box11134_9_gram2 box11134_9_gram7
private theorem box11134_9_gram1_checked : box11134_9_gram1.checkToFrom row11134Orientation.signs (fun _ => false) box11134_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11134_9_gram1_run box11134_9_gram1_left_eq box11134_9_gram1_right_eq box11134_9_gram2_checked box11134_9_gram7_checked

private def box11134_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram0_right.bind (run row11134Orientation.signs 1 0x4361))).map Grid.toRows)
private def box11134_9_gram8_run0 : Option (Grid 12) := box11134_9_gram8_run0Rows.map Grid.ofRows
private theorem box11134_9_gram8_run0_eq : (box11134_9_gram0_right.bind (run row11134Orientation.signs 1 0x4361)) = box11134_9_gram8_run0 := by decide +kernel

private theorem box11134_9_gram8_run : box11134_9_gram0_right.bind (run row11134Orientation.signs 1 0x4361) = box11134_9_gram8_run0 :=
  box11134_9_gram8_run0_eq

private def box11134_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_9_gram8_run0 0 0 3 4 (76412536812245) false).map Grid.toRows)
private def box11134_9_gram8_left : Option (Grid 12) := box11134_9_gram8_leftRows.map Grid.ofRows
private theorem box11134_9_gram8_left_eq : splitChild? row11134Orientation.signs box11134_9_gram8_run0 0 0 3 4 (76412536812245) false = box11134_9_gram8_left := by decide +kernel

private def box11134_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_9_gram8_run0 0 0 3 4 (76412536812245) true).map Grid.toRows)
private def box11134_9_gram8_right : Option (Grid 12) := box11134_9_gram8_rightRows.map Grid.ofRows
private theorem box11134_9_gram8_right_eq : splitChild? row11134Orientation.signs box11134_9_gram8_run0 0 0 3 4 (76412536812245) true = box11134_9_gram8_right := by decide +kernel

private def box11134_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram8_left.bind (run row11134Orientation.signs 10 0x321021303210213032102130b398639493643264))).map Grid.toRows)
private def box11134_9_gram9_run0 : Option (Grid 12) := box11134_9_gram9_run0Rows.map Grid.ofRows
private theorem box11134_9_gram9_run0_eq : (box11134_9_gram8_left.bind (run row11134Orientation.signs 10 0x321021303210213032102130b398639493643264)) = box11134_9_gram9_run0 := by decide +kernel

private theorem box11134_9_gram9_run : box11134_9_gram8_left.bind (run row11134Orientation.signs 10 0x321021303210213032102130b398639493643264) = box11134_9_gram9_run0 :=
  box11134_9_gram9_run0_eq

private def box11134_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_9_gram9_run0 0 0 3 6 (141033052101828) false).map Grid.toRows)
private def box11134_9_gram9_left : Option (Grid 12) := box11134_9_gram9_leftRows.map Grid.ofRows
private theorem box11134_9_gram9_left_eq : splitChild? row11134Orientation.signs box11134_9_gram9_run0 0 0 3 6 (141033052101828) false = box11134_9_gram9_left := by decide +kernel

private def box11134_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_9_gram9_run0 0 0 3 6 (141033052101828) true).map Grid.toRows)
private def box11134_9_gram9_right : Option (Grid 12) := box11134_9_gram9_rightRows.map Grid.ofRows
private theorem box11134_9_gram9_right_eq : splitChild? row11134Orientation.signs box11134_9_gram9_run0 0 0 3 6 (141033052101828) true = box11134_9_gram9_right := by decide +kernel

private theorem box11134_9_gram10_run : box11134_9_gram9_left.bind (run row11134Orientation.signs 0 0x0) = box11134_9_gram9_left :=
  run_from_zero row11134Orientation.signs 0 box11134_9_gram9_left

private def box11134_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_9_gram9_left 0 0 3 4 (49864971837079) false).map Grid.toRows)
private def box11134_9_gram10_left : Option (Grid 12) := box11134_9_gram10_leftRows.map Grid.ofRows
private theorem box11134_9_gram10_left_eq : splitChild? row11134Orientation.signs box11134_9_gram9_left 0 0 3 4 (49864971837079) false = box11134_9_gram10_left := by decide +kernel

private def box11134_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_9_gram9_left 0 0 3 4 (49864971837079) true).map Grid.toRows)
private def box11134_9_gram10_right : Option (Grid 12) := box11134_9_gram10_rightRows.map Grid.ofRows
private theorem box11134_9_gram10_right_eq : splitChild? row11134Orientation.signs box11134_9_gram9_left 0 0 3 4 (49864971837079) true = box11134_9_gram10_right := by decide +kernel

private def box11134_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram10_left.bind (run row11134Orientation.signs 32 0x93b8b398a3974296a2b532b46194ba43a943b243924391439162ba52b3422130321093b8b398a3974296a2b532b4ba43b2439243b3422130321093b8b398a397429632b4b2439243b3422130321093b8b398429632b4b2439243b143b3422130321093b8b398429632b4b2439243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b398b3422130321093b832b4b243b34232402130b39893643264b2434031))).map Grid.toRows)
private def box11134_9_gram11_run0 : Option (Grid 12) := box11134_9_gram11_run0Rows.map Grid.ofRows
private theorem box11134_9_gram11_run0_eq : (box11134_9_gram10_left.bind (run row11134Orientation.signs 32 0x93b8b398a3974296a2b532b46194ba43a943b243924391439162ba52b3422130321093b8b398a3974296a2b532b4ba43b2439243b3422130321093b8b398a397429632b4b2439243b3422130321093b8b398429632b4b2439243b143b3422130321093b8b398429632b4b2439243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b398b3422130321093b832b4b243b34232402130b39893643264b2434031)) = box11134_9_gram11_run0 := by decide +kernel

private def box11134_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram11_run0.bind (run row11134Orientation.signs 32 0x93b8b398a3974296a2b532b46194ba43a943b243924391439162ba52b3422130321093b8b398a3974296a2b532b4ba43b2439243b3422130321093b8b398a397429632b4b2439243b3422130321093b8b398429632b4b2439243b143b3422130321093b8b398429632b4b2439243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b342))).map Grid.toRows)
private def box11134_9_gram11_run32 : Option (Grid 12) := box11134_9_gram11_run32Rows.map Grid.ofRows
private theorem box11134_9_gram11_run32_eq : (box11134_9_gram11_run0.bind (run row11134Orientation.signs 32 0x93b8b398a3974296a2b532b46194ba43a943b243924391439162ba52b3422130321093b8b398a3974296a2b532b4ba43b2439243b3422130321093b8b398a397429632b4b2439243b3422130321093b8b398429632b4b2439243b143b3422130321093b8b398429632b4b2439243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b342)) = box11134_9_gram11_run32 := by decide +kernel

private def box11134_9_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram11_run32.bind (run row11134Orientation.signs 32 0x93b8b398a3974296a2b532b46194ba43a943b243924391439162ba52b3422130321093b8b398a3974296a2b532b4ba43b2439243b3422130321093b8b398a397429632b4b2439243b3422130))).map Grid.toRows)
private def box11134_9_gram11_run64 : Option (Grid 12) := box11134_9_gram11_run64Rows.map Grid.ofRows
private theorem box11134_9_gram11_run64_eq : (box11134_9_gram11_run32.bind (run row11134Orientation.signs 32 0x93b8b398a3974296a2b532b46194ba43a943b243924391439162ba52b3422130321093b8b398a3974296a2b532b4ba43b2439243b3422130321093b8b398a397429632b4b2439243b3422130)) = box11134_9_gram11_run64 := by decide +kernel

private def box11134_9_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram11_run64.bind (run row11134Orientation.signs 6 0x93b8b398a3974296a2b532b4))).map Grid.toRows)
private def box11134_9_gram11_run96 : Option (Grid 12) := box11134_9_gram11_run96Rows.map Grid.ofRows
private theorem box11134_9_gram11_run96_eq : (box11134_9_gram11_run64.bind (run row11134Orientation.signs 6 0x93b8b398a3974296a2b532b4)) = box11134_9_gram11_run96 := by decide +kernel

private theorem box11134_9_gram11_run : box11134_9_gram10_left.bind (run row11134Orientation.signs 102 0x93b8b398a3974296a2b532b46194ba43a943b243924391439162ba52b3422130321093b8b398a3974296a2b532b4ba43b2439243b3422130321093b8b398a397429632b4b2439243b3422130321093b8b398429632b4b2439243b143b3422130321093b8b398429632b4b2439243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b398b3422130321093b832b4b243b34232402130b39893643264b2434031) = box11134_9_gram11_run96 :=
  run_from_eq row11134Orientation.signs 32 70 0x93b8b398a3974296a2b532b46194ba43a943b243924391439162ba52b3422130321093b8b398a3974296a2b532b4ba43b2439243b3422130321093b8b398a397429632b4b2439243b3422130321093b8b398429632b4b2439243b143b3422130321093b8b398429632b4b2439243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b398b3422130321093b832b4b243b34232402130b39893643264b2434031 box11134_9_gram11_run0_eq (run_from_eq row11134Orientation.signs 32 38 0x93b8b398a3974296a2b532b46194ba43a943b243924391439162ba52b3422130321093b8b398a3974296a2b532b4ba43b2439243b3422130321093b8b398a397429632b4b2439243b3422130321093b8b398429632b4b2439243b143b3422130321093b8b398429632b4b2439243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b342 box11134_9_gram11_run32_eq (run_from_eq row11134Orientation.signs 32 6 0x93b8b398a3974296a2b532b46194ba43a943b243924391439162ba52b3422130321093b8b398a3974296a2b532b4ba43b2439243b3422130321093b8b398a397429632b4b2439243b3422130 box11134_9_gram11_run64_eq (box11134_9_gram11_run96_eq)))

private def box11134_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_9_gram11_run96 0 0 3 6 (126481619255011) false).map Grid.toRows)
private def box11134_9_gram11_left : Option (Grid 12) := box11134_9_gram11_leftRows.map Grid.ofRows
private theorem box11134_9_gram11_left_eq : splitChild? row11134Orientation.signs box11134_9_gram11_run96 0 0 3 6 (126481619255011) false = box11134_9_gram11_left := by decide +kernel

private def box11134_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_9_gram11_run96 0 0 3 6 (126481619255011) true).map Grid.toRows)
private def box11134_9_gram11_right : Option (Grid 12) := box11134_9_gram11_rightRows.map Grid.ofRows
private theorem box11134_9_gram11_right_eq : splitChild? row11134Orientation.signs box11134_9_gram11_run96 0 0 3 6 (126481619255011) true = box11134_9_gram11_right := by decide +kernel

private def box11134_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram11_left.bind (run row11134Orientation.signs 6 0x946393b8b3989364b3423210))).map Grid.toRows)
private def box11134_9_gram12_run0 : Option (Grid 12) := box11134_9_gram12_run0Rows.map Grid.ofRows
private theorem box11134_9_gram12_run0_eq : (box11134_9_gram11_left.bind (run row11134Orientation.signs 6 0x946393b8b3989364b3423210)) = box11134_9_gram12_run0 := by decide +kernel

private theorem box11134_9_gram12_run : box11134_9_gram11_left.bind (run row11134Orientation.signs 6 0x946393b8b3989364b3423210) = box11134_9_gram12_run0 :=
  box11134_9_gram12_run0_eq

def box11134_9_gram12 : Tree 12 := .close 6 0x946393b8b3989364b3423210
private theorem box11134_9_gram12_checked : box11134_9_gram12.checkToFrom row11134Orientation.signs (fun _ => false) box11134_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box11134_9_gram12_run (by decide +kernel)

private def box11134_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram11_right.bind (run row11134Orientation.signs 32 0xb98080b990b8b09890439072b052b2412130321093b8b398b493b183726350a2b342b1422130321093b8b398a0974296a2b53264ba937083876381637063a943b2439243b04390439062ba52b052b342a0426032603121303210))).map Grid.toRows)
private def box11134_9_gram13_run0 : Option (Grid 12) := box11134_9_gram13_run0Rows.map Grid.ofRows
private theorem box11134_9_gram13_run0_eq : (box11134_9_gram11_right.bind (run row11134Orientation.signs 32 0xb98080b990b8b09890439072b052b2412130321093b8b398b493b183726350a2b342b1422130321093b8b398a0974296a2b53264ba937083876381637063a943b2439243b04390439062ba52b052b342a0426032603121303210)) = box11134_9_gram13_run0 := by decide +kernel

private def box11134_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram13_run0.bind (run row11134Orientation.signs 13 0xb98080b990b8b09890439072b052b2412130321093b8b398b493))).map Grid.toRows)
private def box11134_9_gram13_run32 : Option (Grid 12) := box11134_9_gram13_run32Rows.map Grid.ofRows
private theorem box11134_9_gram13_run32_eq : (box11134_9_gram13_run0.bind (run row11134Orientation.signs 13 0xb98080b990b8b09890439072b052b2412130321093b8b398b493)) = box11134_9_gram13_run32 := by decide +kernel

private theorem box11134_9_gram13_run : box11134_9_gram11_right.bind (run row11134Orientation.signs 45 0xb98080b990b8b09890439072b052b2412130321093b8b398b493b183726350a2b342b1422130321093b8b398a0974296a2b53264ba937083876381637063a943b2439243b04390439062ba52b052b342a0426032603121303210) = box11134_9_gram13_run32 :=
  run_from_eq row11134Orientation.signs 32 13 0xb98080b990b8b09890439072b052b2412130321093b8b398b493b183726350a2b342b1422130321093b8b398a0974296a2b53264ba937083876381637063a943b2439243b04390439062ba52b052b342a0426032603121303210 box11134_9_gram13_run0_eq (box11134_9_gram13_run32_eq)

def box11134_9_gram13 : Tree 12 := .close 45 0xb98080b990b8b09890439072b052b2412130321093b8b398b493b183726350a2b342b1422130321093b8b398a0974296a2b53264ba937083876381637063a943b2439243b04390439062ba52b052b342a0426032603121303210
private theorem box11134_9_gram13_checked : box11134_9_gram13.checkToFrom row11134Orientation.signs (fun _ => false) box11134_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box11134_9_gram13_run (by decide +kernel)

def box11134_9_gram11 : Tree 12 := .split 102 0x93b8b398a3974296a2b532b46194ba43a943b243924391439162ba52b3422130321093b8b398a3974296a2b532b4ba43b2439243b3422130321093b8b398a397429632b4b2439243b3422130321093b8b398429632b4b2439243b143b3422130321093b8b398429632b4b2439243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b398b3422130321093b832b4b243b34232402130b39893643264b2434031 3 6 (126481619255011) box11134_9_gram12 box11134_9_gram13
private theorem box11134_9_gram11_checked : box11134_9_gram11.checkToFrom row11134Orientation.signs (fun _ => false) box11134_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box11134_9_gram11_run box11134_9_gram11_left_eq box11134_9_gram11_right_eq box11134_9_gram12_checked box11134_9_gram13_checked

private def box11134_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11134_9_gram14_run0 : Option (Grid 12) := box11134_9_gram14_run0Rows.map Grid.ofRows
private theorem box11134_9_gram14_run0_eq : (box11134_9_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031)) = box11134_9_gram14_run0 := by decide +kernel

private theorem box11134_9_gram14_run : box11134_9_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031) = box11134_9_gram14_run0 :=
  box11134_9_gram14_run0_eq

def box11134_9_gram14 : Tree 12 := .close 3 0x432032644031
private theorem box11134_9_gram14_checked : box11134_9_gram14.checkToFrom row11134Orientation.signs (fun _ => false) box11134_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box11134_9_gram14_run (by decide +kernel)

def box11134_9_gram10 : Tree 12 := .split 0 0x0 3 4 (49864971837079) box11134_9_gram11 box11134_9_gram14
private theorem box11134_9_gram10_checked : box11134_9_gram10.checkToFrom row11134Orientation.signs (fun _ => false) box11134_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box11134_9_gram10_run box11134_9_gram10_left_eq box11134_9_gram10_right_eq box11134_9_gram11_checked box11134_9_gram14_checked

private def box11134_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram9_right.bind (run row11134Orientation.signs 32 0xb298b2a582b492644263ba43a2434362b34242b18241b42184212130321082b9b398a397639493648493b142b24192418241432121303210b198936432648463916381632163))).map Grid.toRows)
private def box11134_9_gram15_run0 : Option (Grid 12) := box11134_9_gram15_run0Rows.map Grid.ofRows
private theorem box11134_9_gram15_run0_eq : (box11134_9_gram9_right.bind (run row11134Orientation.signs 32 0xb298b2a582b492644263ba43a2434362b34242b18241b42184212130321082b9b398a397639493648493b142b24192418241432121303210b198936432648463916381632163)) = box11134_9_gram15_run0 := by decide +kernel

private def box11134_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram15_run0.bind (run row11134Orientation.signs 3 0xb298b2a582b4))).map Grid.toRows)
private def box11134_9_gram15_run32 : Option (Grid 12) := box11134_9_gram15_run32Rows.map Grid.ofRows
private theorem box11134_9_gram15_run32_eq : (box11134_9_gram15_run0.bind (run row11134Orientation.signs 3 0xb298b2a582b4)) = box11134_9_gram15_run32 := by decide +kernel

private theorem box11134_9_gram15_run : box11134_9_gram9_right.bind (run row11134Orientation.signs 35 0xb298b2a582b492644263ba43a2434362b34242b18241b42184212130321082b9b398a397639493648493b142b24192418241432121303210b198936432648463916381632163) = box11134_9_gram15_run32 :=
  run_from_eq row11134Orientation.signs 32 3 0xb298b2a582b492644263ba43a2434362b34242b18241b42184212130321082b9b398a397639493648493b142b24192418241432121303210b198936432648463916381632163 box11134_9_gram15_run0_eq (box11134_9_gram15_run32_eq)

def box11134_9_gram15 : Tree 12 := .close 35 0xb298b2a582b492644263ba43a2434362b34242b18241b42184212130321082b9b398a397639493648493b142b24192418241432121303210b198936432648463916381632163
private theorem box11134_9_gram15_checked : box11134_9_gram15.checkToFrom row11134Orientation.signs (fun _ => false) box11134_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box11134_9_gram15_run (by decide +kernel)

def box11134_9_gram9 : Tree 12 := .split 10 0x321021303210213032102130b398639493643264 3 6 (141033052101828) box11134_9_gram10 box11134_9_gram15
private theorem box11134_9_gram9_checked : box11134_9_gram9.checkToFrom row11134Orientation.signs (fun _ => false) box11134_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box11134_9_gram9_run box11134_9_gram9_left_eq box11134_9_gram9_right_eq box11134_9_gram10_checked box11134_9_gram15_checked

private def box11134_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_9_gram8_right.bind (run row11134Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11134_9_gram16_run0 : Option (Grid 12) := box11134_9_gram16_run0Rows.map Grid.ofRows
private theorem box11134_9_gram16_run0_eq : (box11134_9_gram8_right.bind (run row11134Orientation.signs 2 0x31203264)) = box11134_9_gram16_run0 := by decide +kernel

private theorem box11134_9_gram16_run : box11134_9_gram8_right.bind (run row11134Orientation.signs 2 0x31203264) = box11134_9_gram16_run0 :=
  box11134_9_gram16_run0_eq

def box11134_9_gram16 : Tree 12 := .close 2 0x31203264
private theorem box11134_9_gram16_checked : box11134_9_gram16.checkToFrom row11134Orientation.signs (fun _ => false) box11134_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box11134_9_gram16_run (by decide +kernel)

def box11134_9_gram8 : Tree 12 := .split 1 0x4361 3 4 (76412536812245) box11134_9_gram9 box11134_9_gram16
private theorem box11134_9_gram8_checked : box11134_9_gram8.checkToFrom row11134Orientation.signs (fun _ => false) box11134_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11134_9_gram8_run box11134_9_gram8_left_eq box11134_9_gram8_right_eq box11134_9_gram9_checked box11134_9_gram16_checked

def box11134_9_gram0 : Tree 12 := .split 4 0x93b8b39893b8b398 3 6 (111930186408195) box11134_9_gram1 box11134_9_gram8
private theorem box11134_9_gram0_checked : box11134_9_gram0.checkToFrom row11134Orientation.signs (fun _ => false) box11134_9_start = true :=
  Tree.checkToFrom_split_eq box11134_9_gram0_run box11134_9_gram0_left_eq box11134_9_gram0_right_eq box11134_9_gram1_checked box11134_9_gram8_checked

def box11134_9 : CoherenceTree 12 := .box box11134_9_gram0

theorem box11134_9_checked : box11134_9.withAngles row11134Pattern row11134Orientation.signs row11134Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11134Pattern) (s := row11134Orientation.signs) (cuts := row11134Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11134_9_gram0)
    box11134_9_start_eq box11134_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
