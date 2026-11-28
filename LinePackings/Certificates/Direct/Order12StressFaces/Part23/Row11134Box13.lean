module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11134 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11134_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11134Pattern row11134Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11134_13_start : Option (Grid 12) := box11134_13_startRows.map Grid.ofRows
private theorem box11134_13_start_eq : (some (angleStart row11134Pattern row11134Cuts (208590549928640, 208959985835573))) = box11134_13_start := by decide +kernel

private def box11134_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_start.bind (run row11134Orientation.signs 6 0x93b8b39893b8b39893b8b398))).map Grid.toRows)
private def box11134_13_gram0_run0 : Option (Grid 12) := box11134_13_gram0_run0Rows.map Grid.ofRows
private theorem box11134_13_gram0_run0_eq : (box11134_13_start.bind (run row11134Orientation.signs 6 0x93b8b39893b8b39893b8b398)) = box11134_13_gram0_run0 := by decide +kernel

private theorem box11134_13_gram0_run : box11134_13_start.bind (run row11134Orientation.signs 6 0x93b8b39893b8b39893b8b398) = box11134_13_gram0_run0 :=
  box11134_13_gram0_run0_eq

private def box11134_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram0_run0 0 0 3 6 (111220743099502) false).map Grid.toRows)
private def box11134_13_gram0_left : Option (Grid 12) := box11134_13_gram0_leftRows.map Grid.ofRows
private theorem box11134_13_gram0_left_eq : splitChild? row11134Orientation.signs box11134_13_gram0_run0 0 0 3 6 (111220743099502) false = box11134_13_gram0_left := by decide +kernel

private def box11134_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram0_run0 0 0 3 6 (111220743099502) true).map Grid.toRows)
private def box11134_13_gram0_right : Option (Grid 12) := box11134_13_gram0_rightRows.map Grid.ofRows
private theorem box11134_13_gram0_right_eq : splitChild? row11134Orientation.signs box11134_13_gram0_run0 0 0 3 6 (111220743099502) true = box11134_13_gram0_right := by decide +kernel

private theorem box11134_13_gram1_run : box11134_13_gram0_left.bind (run row11134Orientation.signs 0 0x0) = box11134_13_gram0_left :=
  run_from_zero row11134Orientation.signs 0 box11134_13_gram0_left

private def box11134_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram0_left 0 0 3 4 (105097415515507) false).map Grid.toRows)
private def box11134_13_gram1_left : Option (Grid 12) := box11134_13_gram1_leftRows.map Grid.ofRows
private theorem box11134_13_gram1_left_eq : splitChild? row11134Orientation.signs box11134_13_gram0_left 0 0 3 4 (105097415515507) false = box11134_13_gram1_left := by decide +kernel

private def box11134_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram0_left 0 0 3 4 (105097415515507) true).map Grid.toRows)
private def box11134_13_gram1_right : Option (Grid 12) := box11134_13_gram1_rightRows.map Grid.ofRows
private theorem box11134_13_gram1_right_eq : splitChild? row11134Orientation.signs box11134_13_gram0_left 0 0 3 4 (105097415515507) true = box11134_13_gram1_right := by decide +kernel

private def box11134_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram1_left.bind (run row11134Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11134_13_gram2_run0 : Option (Grid 12) := box11134_13_gram2_run0Rows.map Grid.ofRows
private theorem box11134_13_gram2_run0_eq : (box11134_13_gram1_left.bind (run row11134Orientation.signs 3 0x321021404031)) = box11134_13_gram2_run0 := by decide +kernel

private theorem box11134_13_gram2_run : box11134_13_gram1_left.bind (run row11134Orientation.signs 3 0x321021404031) = box11134_13_gram2_run0 :=
  box11134_13_gram2_run0_eq

private def box11134_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram2_run0 0 0 3 6 (69451517600915) false).map Grid.toRows)
private def box11134_13_gram2_left : Option (Grid 12) := box11134_13_gram2_leftRows.map Grid.ofRows
private theorem box11134_13_gram2_left_eq : splitChild? row11134Orientation.signs box11134_13_gram2_run0 0 0 3 6 (69451517600915) false = box11134_13_gram2_left := by decide +kernel

private def box11134_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram2_run0 0 0 3 6 (69451517600915) true).map Grid.toRows)
private def box11134_13_gram2_right : Option (Grid 12) := box11134_13_gram2_rightRows.map Grid.ofRows
private theorem box11134_13_gram2_right_eq : splitChild? row11134Orientation.signs box11134_13_gram2_run0 0 0 3 6 (69451517600915) true = box11134_13_gram2_right := by decide +kernel

private def box11134_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram2_left.bind (run row11134Orientation.signs 32 0x324121303210439632b463949364b24343212130321093b8b39832b4936443212130321093b8b39832b49364b243432121303210b39832b4b2432130321093b8b39832b4b243213093b8b39832b4b24393b8b3989364))).map Grid.toRows)
private def box11134_13_gram3_run0 : Option (Grid 12) := box11134_13_gram3_run0Rows.map Grid.ofRows
private theorem box11134_13_gram3_run0_eq : (box11134_13_gram2_left.bind (run row11134Orientation.signs 32 0x324121303210439632b463949364b24343212130321093b8b39832b4936443212130321093b8b39832b49364b243432121303210b39832b4b2432130321093b8b39832b4b243213093b8b39832b4b24393b8b3989364)) = box11134_13_gram3_run0 := by decide +kernel

private def box11134_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram3_run0.bind (run row11134Orientation.signs 11 0x324121303210439632b463949364b243432121303210))).map Grid.toRows)
private def box11134_13_gram3_run32 : Option (Grid 12) := box11134_13_gram3_run32Rows.map Grid.ofRows
private theorem box11134_13_gram3_run32_eq : (box11134_13_gram3_run0.bind (run row11134Orientation.signs 11 0x324121303210439632b463949364b243432121303210)) = box11134_13_gram3_run32 := by decide +kernel

private theorem box11134_13_gram3_run : box11134_13_gram2_left.bind (run row11134Orientation.signs 43 0x324121303210439632b463949364b24343212130321093b8b39832b4936443212130321093b8b39832b49364b243432121303210b39832b4b2432130321093b8b39832b4b243213093b8b39832b4b24393b8b3989364) = box11134_13_gram3_run32 :=
  run_from_eq row11134Orientation.signs 32 11 0x324121303210439632b463949364b24343212130321093b8b39832b4936443212130321093b8b39832b49364b243432121303210b39832b4b2432130321093b8b39832b4b243213093b8b39832b4b24393b8b3989364 box11134_13_gram3_run0_eq (box11134_13_gram3_run32_eq)

def box11134_13_gram3 : Tree 12 := .close 43 0x324121303210439632b463949364b24343212130321093b8b39832b4936443212130321093b8b39832b49364b243432121303210b39832b4b2432130321093b8b39832b4b243213093b8b39832b4b24393b8b3989364
private theorem box11134_13_gram3_checked : box11134_13_gram3.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box11134_13_gram3_run (by decide +kernel)

private theorem box11134_13_gram4_run : box11134_13_gram2_right.bind (run row11134Orientation.signs 0 0x0) = box11134_13_gram2_right :=
  run_from_zero row11134Orientation.signs 0 box11134_13_gram2_right

private def box11134_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram2_right 0 0 3 4 (66389853808917) false).map Grid.toRows)
private def box11134_13_gram4_left : Option (Grid 12) := box11134_13_gram4_leftRows.map Grid.ofRows
private theorem box11134_13_gram4_left_eq : splitChild? row11134Orientation.signs box11134_13_gram2_right 0 0 3 4 (66389853808917) false = box11134_13_gram4_left := by decide +kernel

private def box11134_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram2_right 0 0 3 4 (66389853808917) true).map Grid.toRows)
private def box11134_13_gram4_right : Option (Grid 12) := box11134_13_gram4_rightRows.map Grid.ofRows
private theorem box11134_13_gram4_right_eq : splitChild? row11134Orientation.signs box11134_13_gram2_right 0 0 3 4 (66389853808917) true = box11134_13_gram4_right := by decide +kernel

private def box11134_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram4_left.bind (run row11134Orientation.signs 6 0xb39893b8b39893b8b3989364))).map Grid.toRows)
private def box11134_13_gram5_run0 : Option (Grid 12) := box11134_13_gram5_run0Rows.map Grid.ofRows
private theorem box11134_13_gram5_run0_eq : (box11134_13_gram4_left.bind (run row11134Orientation.signs 6 0xb39893b8b39893b8b3989364)) = box11134_13_gram5_run0 := by decide +kernel

private theorem box11134_13_gram5_run : box11134_13_gram4_left.bind (run row11134Orientation.signs 6 0xb39893b8b39893b8b3989364) = box11134_13_gram5_run0 :=
  box11134_13_gram5_run0_eq

private def box11134_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram5_run0 0 0 3 6 (90336130350208) false).map Grid.toRows)
private def box11134_13_gram5_left : Option (Grid 12) := box11134_13_gram5_leftRows.map Grid.ofRows
private theorem box11134_13_gram5_left_eq : splitChild? row11134Orientation.signs box11134_13_gram5_run0 0 0 3 6 (90336130350208) false = box11134_13_gram5_left := by decide +kernel

private def box11134_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram5_run0 0 0 3 6 (90336130350208) true).map Grid.toRows)
private def box11134_13_gram5_right : Option (Grid 12) := box11134_13_gram5_rightRows.map Grid.ofRows
private theorem box11134_13_gram5_right_eq : splitChild? row11134Orientation.signs box11134_13_gram5_run0 0 0 3 6 (90336130350208) true = box11134_13_gram5_right := by decide +kernel

private def box11134_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram5_left.bind (run row11134Orientation.signs 10 0xb43232612130321032b42130b39832b49364b243))).map Grid.toRows)
private def box11134_13_gram6_run0 : Option (Grid 12) := box11134_13_gram6_run0Rows.map Grid.ofRows
private theorem box11134_13_gram6_run0_eq : (box11134_13_gram5_left.bind (run row11134Orientation.signs 10 0xb43232612130321032b42130b39832b49364b243)) = box11134_13_gram6_run0 := by decide +kernel

private theorem box11134_13_gram6_run : box11134_13_gram5_left.bind (run row11134Orientation.signs 10 0xb43232612130321032b42130b39832b49364b243) = box11134_13_gram6_run0 :=
  box11134_13_gram6_run0_eq

def box11134_13_gram6 : Tree 12 := .close 10 0xb43232612130321032b42130b39832b49364b243
private theorem box11134_13_gram6_checked : box11134_13_gram6.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box11134_13_gram6_run (by decide +kernel)

private theorem box11134_13_gram7_run : box11134_13_gram5_right.bind (run row11134Orientation.signs 0 0x0) = box11134_13_gram5_right :=
  run_from_zero row11134Orientation.signs 0 box11134_13_gram5_right

private def box11134_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram5_right 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11134_13_gram7_left : Option (Grid 12) := box11134_13_gram7_leftRows.map Grid.ofRows
private theorem box11134_13_gram7_left_eq : splitChild? row11134Orientation.signs box11134_13_gram5_right 0 0 3 4 (47036072955622) false = box11134_13_gram7_left := by decide +kernel

private def box11134_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram5_right 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11134_13_gram7_right : Option (Grid 12) := box11134_13_gram7_rightRows.map Grid.ofRows
private theorem box11134_13_gram7_right_eq : splitChild? row11134Orientation.signs box11134_13_gram5_right 0 0 3 4 (47036072955622) true = box11134_13_gram7_right := by decide +kernel

private def box11134_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram7_left.bind (run row11134Orientation.signs 7 0x312032b4b243b39893b8b3989364))).map Grid.toRows)
private def box11134_13_gram8_run0 : Option (Grid 12) := box11134_13_gram8_run0Rows.map Grid.ofRows
private theorem box11134_13_gram8_run0_eq : (box11134_13_gram7_left.bind (run row11134Orientation.signs 7 0x312032b4b243b39893b8b3989364)) = box11134_13_gram8_run0 := by decide +kernel

private theorem box11134_13_gram8_run : box11134_13_gram7_left.bind (run row11134Orientation.signs 7 0x312032b4b243b39893b8b3989364) = box11134_13_gram8_run0 :=
  box11134_13_gram8_run0_eq

def box11134_13_gram8 : Tree 12 := .close 7 0x312032b4b243b39893b8b3989364
private theorem box11134_13_gram8_checked : box11134_13_gram8.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box11134_13_gram8_run (by decide +kernel)

private def box11134_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram7_right.bind (run row11134Orientation.signs 5 0xb4323240b39893644031))).map Grid.toRows)
private def box11134_13_gram9_run0 : Option (Grid 12) := box11134_13_gram9_run0Rows.map Grid.ofRows
private theorem box11134_13_gram9_run0_eq : (box11134_13_gram7_right.bind (run row11134Orientation.signs 5 0xb4323240b39893644031)) = box11134_13_gram9_run0 := by decide +kernel

private theorem box11134_13_gram9_run : box11134_13_gram7_right.bind (run row11134Orientation.signs 5 0xb4323240b39893644031) = box11134_13_gram9_run0 :=
  box11134_13_gram9_run0_eq

def box11134_13_gram9 : Tree 12 := .close 5 0xb4323240b39893644031
private theorem box11134_13_gram9_checked : box11134_13_gram9.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box11134_13_gram9_run (by decide +kernel)

def box11134_13_gram7 : Tree 12 := .split 0 0x0 3 4 (47036072955622) box11134_13_gram8 box11134_13_gram9
private theorem box11134_13_gram7_checked : box11134_13_gram7.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box11134_13_gram7_run box11134_13_gram7_left_eq box11134_13_gram7_right_eq box11134_13_gram8_checked box11134_13_gram9_checked

def box11134_13_gram5 : Tree 12 := .split 6 0xb39893b8b39893b8b3989364 3 6 (90336130350208) box11134_13_gram6 box11134_13_gram7
private theorem box11134_13_gram5_checked : box11134_13_gram5.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box11134_13_gram5_run box11134_13_gram5_left_eq box11134_13_gram5_right_eq box11134_13_gram6_checked box11134_13_gram7_checked

private def box11134_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram4_right.bind (run row11134Orientation.signs 6 0x3296924393b8b34232404031))).map Grid.toRows)
private def box11134_13_gram10_run0 : Option (Grid 12) := box11134_13_gram10_run0Rows.map Grid.ofRows
private theorem box11134_13_gram10_run0_eq : (box11134_13_gram4_right.bind (run row11134Orientation.signs 6 0x3296924393b8b34232404031)) = box11134_13_gram10_run0 := by decide +kernel

private theorem box11134_13_gram10_run : box11134_13_gram4_right.bind (run row11134Orientation.signs 6 0x3296924393b8b34232404031) = box11134_13_gram10_run0 :=
  box11134_13_gram10_run0_eq

def box11134_13_gram10 : Tree 12 := .close 6 0x3296924393b8b34232404031
private theorem box11134_13_gram10_checked : box11134_13_gram10.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box11134_13_gram10_run (by decide +kernel)

def box11134_13_gram4 : Tree 12 := .split 0 0x0 3 4 (66389853808917) box11134_13_gram5 box11134_13_gram10
private theorem box11134_13_gram4_checked : box11134_13_gram4.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11134_13_gram4_run box11134_13_gram4_left_eq box11134_13_gram4_right_eq box11134_13_gram5_checked box11134_13_gram10_checked

def box11134_13_gram2 : Tree 12 := .split 3 0x321021404031 3 6 (69451517600915) box11134_13_gram3 box11134_13_gram4
private theorem box11134_13_gram2_checked : box11134_13_gram2.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11134_13_gram2_run box11134_13_gram2_left_eq box11134_13_gram2_right_eq box11134_13_gram3_checked box11134_13_gram4_checked

private def box11134_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram1_right.bind (run row11134Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11134_13_gram11_run0 : Option (Grid 12) := box11134_13_gram11_run0Rows.map Grid.ofRows
private theorem box11134_13_gram11_run0_eq : (box11134_13_gram1_right.bind (run row11134Orientation.signs 1 0x3041)) = box11134_13_gram11_run0 := by decide +kernel

private theorem box11134_13_gram11_run : box11134_13_gram1_right.bind (run row11134Orientation.signs 1 0x3041) = box11134_13_gram11_run0 :=
  box11134_13_gram11_run0_eq

def box11134_13_gram11 : Tree 12 := .close 1 0x3041
private theorem box11134_13_gram11_checked : box11134_13_gram11.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box11134_13_gram11_run (by decide +kernel)

def box11134_13_gram1 : Tree 12 := .split 0 0x0 3 4 (105097415515507) box11134_13_gram2 box11134_13_gram11
private theorem box11134_13_gram1_checked : box11134_13_gram1.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11134_13_gram1_run box11134_13_gram1_left_eq box11134_13_gram1_right_eq box11134_13_gram2_checked box11134_13_gram11_checked

private def box11134_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram0_right.bind (run row11134Orientation.signs 2 0x43623210))).map Grid.toRows)
private def box11134_13_gram12_run0 : Option (Grid 12) := box11134_13_gram12_run0Rows.map Grid.ofRows
private theorem box11134_13_gram12_run0_eq : (box11134_13_gram0_right.bind (run row11134Orientation.signs 2 0x43623210)) = box11134_13_gram12_run0 := by decide +kernel

private theorem box11134_13_gram12_run : box11134_13_gram0_right.bind (run row11134Orientation.signs 2 0x43623210) = box11134_13_gram12_run0 :=
  box11134_13_gram12_run0_eq

private def box11134_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram12_run0 0 0 3 4 (75932114608173) false).map Grid.toRows)
private def box11134_13_gram12_left : Option (Grid 12) := box11134_13_gram12_leftRows.map Grid.ofRows
private theorem box11134_13_gram12_left_eq : splitChild? row11134Orientation.signs box11134_13_gram12_run0 0 0 3 4 (75932114608173) false = box11134_13_gram12_left := by decide +kernel

private def box11134_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram12_run0 0 0 3 4 (75932114608173) true).map Grid.toRows)
private def box11134_13_gram12_right : Option (Grid 12) := box11134_13_gram12_rightRows.map Grid.ofRows
private theorem box11134_13_gram12_right_eq : splitChild? row11134Orientation.signs box11134_13_gram12_run0 0 0 3 4 (75932114608173) true = box11134_13_gram12_right := by decide +kernel

private def box11134_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram12_left.bind (run row11134Orientation.signs 8 0x32102130321021303210213063943264))).map Grid.toRows)
private def box11134_13_gram13_run0 : Option (Grid 12) := box11134_13_gram13_run0Rows.map Grid.ofRows
private theorem box11134_13_gram13_run0_eq : (box11134_13_gram12_left.bind (run row11134Orientation.signs 8 0x32102130321021303210213063943264)) = box11134_13_gram13_run0 := by decide +kernel

private theorem box11134_13_gram13_run : box11134_13_gram12_left.bind (run row11134Orientation.signs 8 0x32102130321021303210213063943264) = box11134_13_gram13_run0 :=
  box11134_13_gram13_run0_eq

private def box11134_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram13_run0 0 0 3 6 (137181206789900) false).map Grid.toRows)
private def box11134_13_gram13_left : Option (Grid 12) := box11134_13_gram13_leftRows.map Grid.ofRows
private theorem box11134_13_gram13_left_eq : splitChild? row11134Orientation.signs box11134_13_gram13_run0 0 0 3 6 (137181206789900) false = box11134_13_gram13_left := by decide +kernel

private def box11134_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram13_run0 0 0 3 6 (137181206789900) true).map Grid.toRows)
private def box11134_13_gram13_right : Option (Grid 12) := box11134_13_gram13_rightRows.map Grid.ofRows
private theorem box11134_13_gram13_right_eq : splitChild? row11134Orientation.signs box11134_13_gram13_run0 0 0 3 6 (137181206789900) true = box11134_13_gram13_right := by decide +kernel

private theorem box11134_13_gram14_run : box11134_13_gram13_left.bind (run row11134Orientation.signs 0 0x0) = box11134_13_gram13_left :=
  run_from_zero row11134Orientation.signs 0 box11134_13_gram13_left

private def box11134_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram13_left 0 0 3 4 (51807203355250) false).map Grid.toRows)
private def box11134_13_gram14_left : Option (Grid 12) := box11134_13_gram14_leftRows.map Grid.ofRows
private theorem box11134_13_gram14_left_eq : splitChild? row11134Orientation.signs box11134_13_gram13_left 0 0 3 4 (51807203355250) false = box11134_13_gram14_left := by decide +kernel

private def box11134_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram13_left 0 0 3 4 (51807203355250) true).map Grid.toRows)
private def box11134_13_gram14_right : Option (Grid 12) := box11134_13_gram14_rightRows.map Grid.ofRows
private theorem box11134_13_gram14_right_eq : splitChild? row11134Orientation.signs box11134_13_gram13_left 0 0 3 4 (51807203355250) true = box11134_13_gram14_right := by decide +kernel

private def box11134_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram14_left.bind (run row11134Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11134_13_gram15_run0 : Option (Grid 12) := box11134_13_gram15_run0Rows.map Grid.ofRows
private theorem box11134_13_gram15_run0_eq : (box11134_13_gram14_left.bind (run row11134Orientation.signs 1 0x4031)) = box11134_13_gram15_run0 := by decide +kernel

private theorem box11134_13_gram15_run : box11134_13_gram14_left.bind (run row11134Orientation.signs 1 0x4031) = box11134_13_gram15_run0 :=
  box11134_13_gram15_run0_eq

private def box11134_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram15_run0 0 0 3 6 (124200974944701) false).map Grid.toRows)
private def box11134_13_gram15_left : Option (Grid 12) := box11134_13_gram15_leftRows.map Grid.ofRows
private theorem box11134_13_gram15_left_eq : splitChild? row11134Orientation.signs box11134_13_gram15_run0 0 0 3 6 (124200974944701) false = box11134_13_gram15_left := by decide +kernel

private def box11134_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram15_run0 0 0 3 6 (124200974944701) true).map Grid.toRows)
private def box11134_13_gram15_right : Option (Grid 12) := box11134_13_gram15_rightRows.map Grid.ofRows
private theorem box11134_13_gram15_right_eq : splitChild? row11134Orientation.signs box11134_13_gram15_run0 0 0 3 6 (124200974944701) true = box11134_13_gram15_right := by decide +kernel

private def box11134_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram15_left.bind (run row11134Orientation.signs 32 0xb98080b990b8b09890439062b0526032502121305120321093b8b39832b4b493b24351b2b3422130321093b8b39851b6429632b46194b493b183b643b2439243914365b29162b342b142b6212130321093b8b398429632b4b493b1839243b342b14251422130321093b8b39832b4b493b643b243b3422130321093b8b39832b4b3422130321093b8b39832b4b243b143b3422130321093b8b34221303210213032b4b243b39893648163))).map Grid.toRows)
private def box11134_13_gram16_run0 : Option (Grid 12) := box11134_13_gram16_run0Rows.map Grid.ofRows
private theorem box11134_13_gram16_run0_eq : (box11134_13_gram15_left.bind (run row11134Orientation.signs 32 0xb98080b990b8b09890439062b0526032502121305120321093b8b39832b4b493b24351b2b3422130321093b8b39851b6429632b46194b493b183b643b2439243914365b29162b342b142b6212130321093b8b398429632b4b493b1839243b342b14251422130321093b8b39832b4b493b643b243b3422130321093b8b39832b4b3422130321093b8b39832b4b243b143b3422130321093b8b34221303210213032b4b243b39893648163)) = box11134_13_gram16_run0 := by decide +kernel

private def box11134_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram16_run0.bind (run row11134Orientation.signs 32 0xb98080b990b8b09890439062b0526032502121305120321093b8b39832b4b493b24351b2b3422130321093b8b39851b6429632b46194b493b183b643b2439243914365b29162b342b142b6212130321093b8b398429632b4b493b1839243b342b14251422130321093b8))).map Grid.toRows)
private def box11134_13_gram16_run32 : Option (Grid 12) := box11134_13_gram16_run32Rows.map Grid.ofRows
private theorem box11134_13_gram16_run32_eq : (box11134_13_gram16_run0.bind (run row11134Orientation.signs 32 0xb98080b990b8b09890439062b0526032502121305120321093b8b39832b4b493b24351b2b3422130321093b8b39851b6429632b46194b493b183b643b2439243914365b29162b342b142b6212130321093b8b398429632b4b493b1839243b342b14251422130321093b8)) = box11134_13_gram16_run32 := by decide +kernel

private def box11134_13_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram16_run32.bind (run row11134Orientation.signs 21 0xb98080b990b8b09890439062b0526032502121305120321093b8b39832b4b493b24351b2b34221303210))).map Grid.toRows)
private def box11134_13_gram16_run64 : Option (Grid 12) := box11134_13_gram16_run64Rows.map Grid.ofRows
private theorem box11134_13_gram16_run64_eq : (box11134_13_gram16_run32.bind (run row11134Orientation.signs 21 0xb98080b990b8b09890439062b0526032502121305120321093b8b39832b4b493b24351b2b34221303210)) = box11134_13_gram16_run64 := by decide +kernel

private theorem box11134_13_gram16_run : box11134_13_gram15_left.bind (run row11134Orientation.signs 85 0xb98080b990b8b09890439062b0526032502121305120321093b8b39832b4b493b24351b2b3422130321093b8b39851b6429632b46194b493b183b643b2439243914365b29162b342b142b6212130321093b8b398429632b4b493b1839243b342b14251422130321093b8b39832b4b493b643b243b3422130321093b8b39832b4b3422130321093b8b39832b4b243b143b3422130321093b8b34221303210213032b4b243b39893648163) = box11134_13_gram16_run64 :=
  run_from_eq row11134Orientation.signs 32 53 0xb98080b990b8b09890439062b0526032502121305120321093b8b39832b4b493b24351b2b3422130321093b8b39851b6429632b46194b493b183b643b2439243914365b29162b342b142b6212130321093b8b398429632b4b493b1839243b342b14251422130321093b8b39832b4b493b643b243b3422130321093b8b39832b4b3422130321093b8b39832b4b243b143b3422130321093b8b34221303210213032b4b243b39893648163 box11134_13_gram16_run0_eq (run_from_eq row11134Orientation.signs 32 21 0xb98080b990b8b09890439062b0526032502121305120321093b8b39832b4b493b24351b2b3422130321093b8b39851b6429632b46194b493b183b643b2439243914365b29162b342b142b6212130321093b8b398429632b4b493b1839243b342b14251422130321093b8 box11134_13_gram16_run32_eq (box11134_13_gram16_run64_eq))

def box11134_13_gram16 : Tree 12 := .close 85 0xb98080b990b8b09890439062b0526032502121305120321093b8b39832b4b493b24351b2b3422130321093b8b39851b6429632b46194b493b183b643b2439243914365b29162b342b142b6212130321093b8b398429632b4b493b1839243b342b14251422130321093b8b39832b4b493b643b243b3422130321093b8b39832b4b3422130321093b8b39832b4b243b143b3422130321093b8b34221303210213032b4b243b39893648163
private theorem box11134_13_gram16_checked : box11134_13_gram16.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box11134_13_gram16_run (by decide +kernel)

private def box11134_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram15_right.bind (run row11134Orientation.signs 32 0x321093b8b39851b66194b1836543b243914353629162b342b6212130321093b8b3986194b18342636543b24391435362b342b14251422130321093b8b3984263b643654353629162b3422130321042636543b2439243b1435362b342213032102130936432648163))).map Grid.toRows)
private def box11134_13_gram17_run0 : Option (Grid 12) := box11134_13_gram17_run0Rows.map Grid.ofRows
private theorem box11134_13_gram17_run0_eq : (box11134_13_gram15_right.bind (run row11134Orientation.signs 32 0x321093b8b39851b66194b1836543b243914353629162b342b6212130321093b8b3986194b18342636543b24391435362b342b14251422130321093b8b3984263b643654353629162b3422130321042636543b2439243b1435362b342213032102130936432648163)) = box11134_13_gram17_run0 := by decide +kernel

private def box11134_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram17_run0.bind (run row11134Orientation.signs 20 0x321093b8b39851b66194b1836543b243914353629162b342b6212130321093b8b3986194b1834263))).map Grid.toRows)
private def box11134_13_gram17_run32 : Option (Grid 12) := box11134_13_gram17_run32Rows.map Grid.ofRows
private theorem box11134_13_gram17_run32_eq : (box11134_13_gram17_run0.bind (run row11134Orientation.signs 20 0x321093b8b39851b66194b1836543b243914353629162b342b6212130321093b8b3986194b1834263)) = box11134_13_gram17_run32 := by decide +kernel

private theorem box11134_13_gram17_run : box11134_13_gram15_right.bind (run row11134Orientation.signs 52 0x321093b8b39851b66194b1836543b243914353629162b342b6212130321093b8b3986194b18342636543b24391435362b342b14251422130321093b8b3984263b643654353629162b3422130321042636543b2439243b1435362b342213032102130936432648163) = box11134_13_gram17_run32 :=
  run_from_eq row11134Orientation.signs 32 20 0x321093b8b39851b66194b1836543b243914353629162b342b6212130321093b8b3986194b18342636543b24391435362b342b14251422130321093b8b3984263b643654353629162b3422130321042636543b2439243b1435362b342213032102130936432648163 box11134_13_gram17_run0_eq (box11134_13_gram17_run32_eq)

private def box11134_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram17_run32 0 0 3 4 (39744747728789) false).map Grid.toRows)
private def box11134_13_gram17_left : Option (Grid 12) := box11134_13_gram17_leftRows.map Grid.ofRows
private theorem box11134_13_gram17_left_eq : splitChild? row11134Orientation.signs box11134_13_gram17_run32 0 0 3 4 (39744747728789) false = box11134_13_gram17_left := by decide +kernel

private def box11134_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_13_gram17_run32 0 0 3 4 (39744747728789) true).map Grid.toRows)
private def box11134_13_gram17_right : Option (Grid 12) := box11134_13_gram17_rightRows.map Grid.ofRows
private theorem box11134_13_gram17_right_eq : splitChild? row11134Orientation.signs box11134_13_gram17_run32 0 0 3 4 (39744747728789) true = box11134_13_gram17_right := by decide +kernel

private def box11134_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram17_left.bind (run row11134Orientation.signs 27 0xb98080b990b8b09890439062b0526032502121305120321093b8b398b24351b2b342b142213093b8b3983264b493b1834263b243b342))).map Grid.toRows)
private def box11134_13_gram18_run0 : Option (Grid 12) := box11134_13_gram18_run0Rows.map Grid.ofRows
private theorem box11134_13_gram18_run0_eq : (box11134_13_gram17_left.bind (run row11134Orientation.signs 27 0xb98080b990b8b09890439062b0526032502121305120321093b8b398b24351b2b342b142213093b8b3983264b493b1834263b243b342)) = box11134_13_gram18_run0 := by decide +kernel

private theorem box11134_13_gram18_run : box11134_13_gram17_left.bind (run row11134Orientation.signs 27 0xb98080b990b8b09890439062b0526032502121305120321093b8b398b24351b2b342b142213093b8b3983264b493b1834263b243b342) = box11134_13_gram18_run0 :=
  box11134_13_gram18_run0_eq

def box11134_13_gram18 : Tree 12 := .close 27 0xb98080b990b8b09890439062b0526032502121305120321093b8b398b24351b2b342b142213093b8b3983264b493b1834263b243b342
private theorem box11134_13_gram18_checked : box11134_13_gram18.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box11134_13_gram18_run (by decide +kernel)

private def box11134_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram17_right.bind (run row11134Orientation.signs 4 0x3264436232414231))).map Grid.toRows)
private def box11134_13_gram19_run0 : Option (Grid 12) := box11134_13_gram19_run0Rows.map Grid.ofRows
private theorem box11134_13_gram19_run0_eq : (box11134_13_gram17_right.bind (run row11134Orientation.signs 4 0x3264436232414231)) = box11134_13_gram19_run0 := by decide +kernel

private theorem box11134_13_gram19_run : box11134_13_gram17_right.bind (run row11134Orientation.signs 4 0x3264436232414231) = box11134_13_gram19_run0 :=
  box11134_13_gram19_run0_eq

def box11134_13_gram19 : Tree 12 := .close 4 0x3264436232414231
private theorem box11134_13_gram19_checked : box11134_13_gram19.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box11134_13_gram19_run (by decide +kernel)

def box11134_13_gram17 : Tree 12 := .split 52 0x321093b8b39851b66194b1836543b243914353629162b342b6212130321093b8b3986194b18342636543b24391435362b342b14251422130321093b8b3984263b643654353629162b3422130321042636543b2439243b1435362b342213032102130936432648163 3 4 (39744747728789) box11134_13_gram18 box11134_13_gram19
private theorem box11134_13_gram17_checked : box11134_13_gram17.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box11134_13_gram17_run box11134_13_gram17_left_eq box11134_13_gram17_right_eq box11134_13_gram18_checked box11134_13_gram19_checked

def box11134_13_gram15 : Tree 12 := .split 1 0x4031 3 6 (124200974944701) box11134_13_gram16 box11134_13_gram17
private theorem box11134_13_gram15_checked : box11134_13_gram15.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box11134_13_gram15_run box11134_13_gram15_left_eq box11134_13_gram15_right_eq box11134_13_gram16_checked box11134_13_gram17_checked

private def box11134_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram14_right.bind (run row11134Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11134_13_gram20_run0 : Option (Grid 12) := box11134_13_gram20_run0Rows.map Grid.ofRows
private theorem box11134_13_gram20_run0_eq : (box11134_13_gram14_right.bind (run row11134Orientation.signs 3 0x432032644031)) = box11134_13_gram20_run0 := by decide +kernel

private theorem box11134_13_gram20_run : box11134_13_gram14_right.bind (run row11134Orientation.signs 3 0x432032644031) = box11134_13_gram20_run0 :=
  box11134_13_gram20_run0_eq

def box11134_13_gram20 : Tree 12 := .close 3 0x432032644031
private theorem box11134_13_gram20_checked : box11134_13_gram20.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box11134_13_gram20_run (by decide +kernel)

def box11134_13_gram14 : Tree 12 := .split 0 0x0 3 4 (51807203355250) box11134_13_gram15 box11134_13_gram20
private theorem box11134_13_gram14_checked : box11134_13_gram14.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box11134_13_gram14_run box11134_13_gram14_left_eq box11134_13_gram14_right_eq box11134_13_gram15_checked box11134_13_gram20_checked

private def box11134_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram13_right.bind (run row11134Orientation.signs 32 0x80b990b8b098904343629062b05250426032403242b1b24192414031b421432121303210b1989364326491645062b142b24180314321613021303210b198326460839163816321636031))).map Grid.toRows)
private def box11134_13_gram21_run0 : Option (Grid 12) := box11134_13_gram21_run0Rows.map Grid.ofRows
private theorem box11134_13_gram21_run0_eq : (box11134_13_gram13_right.bind (run row11134Orientation.signs 32 0x80b990b8b098904343629062b05250426032403242b1b24192414031b421432121303210b1989364326491645062b142b24180314321613021303210b198326460839163816321636031)) = box11134_13_gram21_run0 := by decide +kernel

private def box11134_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram21_run0.bind (run row11134Orientation.signs 5 0x80b990b8b09890434362))).map Grid.toRows)
private def box11134_13_gram21_run32 : Option (Grid 12) := box11134_13_gram21_run32Rows.map Grid.ofRows
private theorem box11134_13_gram21_run32_eq : (box11134_13_gram21_run0.bind (run row11134Orientation.signs 5 0x80b990b8b09890434362)) = box11134_13_gram21_run32 := by decide +kernel

private theorem box11134_13_gram21_run : box11134_13_gram13_right.bind (run row11134Orientation.signs 37 0x80b990b8b098904343629062b05250426032403242b1b24192414031b421432121303210b1989364326491645062b142b24180314321613021303210b198326460839163816321636031) = box11134_13_gram21_run32 :=
  run_from_eq row11134Orientation.signs 32 5 0x80b990b8b098904343629062b05250426032403242b1b24192414031b421432121303210b1989364326491645062b142b24180314321613021303210b198326460839163816321636031 box11134_13_gram21_run0_eq (box11134_13_gram21_run32_eq)

def box11134_13_gram21 : Tree 12 := .close 37 0x80b990b8b098904343629062b05250426032403242b1b24192414031b421432121303210b1989364326491645062b142b24180314321613021303210b198326460839163816321636031
private theorem box11134_13_gram21_checked : box11134_13_gram21.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box11134_13_gram21_run (by decide +kernel)

def box11134_13_gram13 : Tree 12 := .split 8 0x32102130321021303210213063943264 3 6 (137181206789900) box11134_13_gram14 box11134_13_gram21
private theorem box11134_13_gram13_checked : box11134_13_gram13.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box11134_13_gram13_run box11134_13_gram13_left_eq box11134_13_gram13_right_eq box11134_13_gram14_checked box11134_13_gram21_checked

private def box11134_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_13_gram12_right.bind (run row11134Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11134_13_gram22_run0 : Option (Grid 12) := box11134_13_gram22_run0Rows.map Grid.ofRows
private theorem box11134_13_gram22_run0_eq : (box11134_13_gram12_right.bind (run row11134Orientation.signs 2 0x31203264)) = box11134_13_gram22_run0 := by decide +kernel

private theorem box11134_13_gram22_run : box11134_13_gram12_right.bind (run row11134Orientation.signs 2 0x31203264) = box11134_13_gram22_run0 :=
  box11134_13_gram22_run0_eq

def box11134_13_gram22 : Tree 12 := .close 2 0x31203264
private theorem box11134_13_gram22_checked : box11134_13_gram22.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box11134_13_gram22_run (by decide +kernel)

def box11134_13_gram12 : Tree 12 := .split 2 0x43623210 3 4 (75932114608173) box11134_13_gram13 box11134_13_gram22
private theorem box11134_13_gram12_checked : box11134_13_gram12.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11134_13_gram12_run box11134_13_gram12_left_eq box11134_13_gram12_right_eq box11134_13_gram13_checked box11134_13_gram22_checked

def box11134_13_gram0 : Tree 12 := .split 6 0x93b8b39893b8b39893b8b398 3 6 (111220743099502) box11134_13_gram1 box11134_13_gram12
private theorem box11134_13_gram0_checked : box11134_13_gram0.checkToFrom row11134Orientation.signs (fun _ => false) box11134_13_start = true :=
  Tree.checkToFrom_split_eq box11134_13_gram0_run box11134_13_gram0_left_eq box11134_13_gram0_right_eq box11134_13_gram1_checked box11134_13_gram12_checked

def box11134_13 : CoherenceTree 12 := .box box11134_13_gram0

theorem box11134_13_checked : box11134_13.withAngles row11134Pattern row11134Orientation.signs row11134Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11134Pattern) (s := row11134Orientation.signs) (cuts := row11134Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11134_13_gram0)
    box11134_13_start_eq box11134_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
