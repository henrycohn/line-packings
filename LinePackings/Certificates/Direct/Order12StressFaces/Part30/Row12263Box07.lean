module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12263 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12263_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12263Pattern row12263Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12263_7_start : Option (Grid 12) := box12263_7_startRows.map Grid.ofRows
private theorem box12263_7_start_eq : (some (angleStart row12263Pattern row12263Cuts (206373934487043, 206743370393976))) = box12263_7_start := by decide +kernel

private def box12263_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_start.bind (run row12263Orientation.signs 13 0x213032104391927121303210649772b6b976a974917421303210))).map Grid.toRows)
private def box12263_7_gram0_run0 : Option (Grid 12) := box12263_7_gram0_run0Rows.map Grid.ofRows
private theorem box12263_7_gram0_run0_eq : (box12263_7_start.bind (run row12263Orientation.signs 13 0x213032104391927121303210649772b6b976a974917421303210)) = box12263_7_gram0_run0 := by decide +kernel

private theorem box12263_7_gram0_run : box12263_7_start.bind (run row12263Orientation.signs 13 0x213032104391927121303210649772b6b976a974917421303210) = box12263_7_gram0_run0 :=
  box12263_7_gram0_run0_eq

private def box12263_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram0_run0 0 0 6 8 (-113944985933378) false).map Grid.toRows)
private def box12263_7_gram0_left : Option (Grid 12) := box12263_7_gram0_leftRows.map Grid.ofRows
private theorem box12263_7_gram0_left_eq : splitChild? row12263Orientation.signs box12263_7_gram0_run0 0 0 6 8 (-113944985933378) false = box12263_7_gram0_left := by decide +kernel

private def box12263_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram0_run0 0 0 6 8 (-113944985933378) true).map Grid.toRows)
private def box12263_7_gram0_right : Option (Grid 12) := box12263_7_gram0_rightRows.map Grid.ofRows
private theorem box12263_7_gram0_right_eq : splitChild? row12263Orientation.signs box12263_7_gram0_run0 0 0 6 8 (-113944985933378) true = box12263_7_gram0_right := by decide +kernel

private def box12263_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram0_left.bind (run row12263Orientation.signs 23 0x32808296927121303280829692712130328082969271213032808296927195802130904140313280431082964031))).map Grid.toRows)
private def box12263_7_gram1_run0 : Option (Grid 12) := box12263_7_gram1_run0Rows.map Grid.ofRows
private theorem box12263_7_gram1_run0_eq : (box12263_7_gram0_left.bind (run row12263Orientation.signs 23 0x32808296927121303280829692712130328082969271213032808296927195802130904140313280431082964031)) = box12263_7_gram1_run0 := by decide +kernel

private theorem box12263_7_gram1_run : box12263_7_gram0_left.bind (run row12263Orientation.signs 23 0x32808296927121303280829692712130328082969271213032808296927195802130904140313280431082964031) = box12263_7_gram1_run0 :=
  box12263_7_gram1_run0_eq

private def box12263_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram1_run0 0 0 8 11 (-113944985933378) false).map Grid.toRows)
private def box12263_7_gram1_left : Option (Grid 12) := box12263_7_gram1_leftRows.map Grid.ofRows
private theorem box12263_7_gram1_left_eq : splitChild? row12263Orientation.signs box12263_7_gram1_run0 0 0 8 11 (-113944985933378) false = box12263_7_gram1_left := by decide +kernel

private def box12263_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram1_run0 0 0 8 11 (-113944985933378) true).map Grid.toRows)
private def box12263_7_gram1_right : Option (Grid 12) := box12263_7_gram1_rightRows.map Grid.ofRows
private theorem box12263_7_gram1_right_eq : splitChild? row12263Orientation.signs box12263_7_gram1_run0 0 0 8 11 (-113944985933378) true = box12263_7_gram1_right := by decide +kernel

private def box12263_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram1_left.bind (run row12263Orientation.signs 15 0xb29892b68296b985b2859582b962b852927172ba829682b5b28592712130))).map Grid.toRows)
private def box12263_7_gram2_run0 : Option (Grid 12) := box12263_7_gram2_run0Rows.map Grid.ofRows
private theorem box12263_7_gram2_run0_eq : (box12263_7_gram1_left.bind (run row12263Orientation.signs 15 0xb29892b68296b985b2859582b962b852927172ba829682b5b28592712130)) = box12263_7_gram2_run0 := by decide +kernel

private theorem box12263_7_gram2_run : box12263_7_gram1_left.bind (run row12263Orientation.signs 15 0xb29892b68296b985b2859582b962b852927172ba829682b5b28592712130) = box12263_7_gram2_run0 :=
  box12263_7_gram2_run0_eq

def box12263_7_gram2 : Tree 12 := .close 15 0xb29892b68296b985b2859582b962b852927172ba829682b5b28592712130
private theorem box12263_7_gram2_checked : box12263_7_gram2.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box12263_7_gram2_run (by decide +kernel)

private def box12263_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram1_right.bind (run row12263Orientation.signs 22 0x649886b7849787b6b8968496b985879495828471649886b7819787b682968794849186b7819787b692712130))).map Grid.toRows)
private def box12263_7_gram3_run0 : Option (Grid 12) := box12263_7_gram3_run0Rows.map Grid.ofRows
private theorem box12263_7_gram3_run0_eq : (box12263_7_gram1_right.bind (run row12263Orientation.signs 22 0x649886b7849787b6b8968496b985879495828471649886b7819787b682968794849186b7819787b692712130)) = box12263_7_gram3_run0 := by decide +kernel

private theorem box12263_7_gram3_run : box12263_7_gram1_right.bind (run row12263Orientation.signs 22 0x649886b7849787b6b8968496b985879495828471649886b7819787b682968794849186b7819787b692712130) = box12263_7_gram3_run0 :=
  box12263_7_gram3_run0_eq

def box12263_7_gram3 : Tree 12 := .close 22 0x649886b7849787b6b8968496b985879495828471649886b7819787b682968794849186b7819787b692712130
private theorem box12263_7_gram3_checked : box12263_7_gram3.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box12263_7_gram3_run (by decide +kernel)

def box12263_7_gram1 : Tree 12 := .split 23 0x32808296927121303280829692712130328082969271213032808296927195802130904140313280431082964031 8 11 (-113944985933378) box12263_7_gram2 box12263_7_gram3
private theorem box12263_7_gram1_checked : box12263_7_gram1.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12263_7_gram1_run box12263_7_gram1_left_eq box12263_7_gram1_right_eq box12263_7_gram2_checked box12263_7_gram3_checked

private def box12263_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram0_right.bind (run row12263Orientation.signs 10 0x9341958090414031431040314310403143104031))).map Grid.toRows)
private def box12263_7_gram4_run0 : Option (Grid 12) := box12263_7_gram4_run0Rows.map Grid.ofRows
private theorem box12263_7_gram4_run0_eq : (box12263_7_gram0_right.bind (run row12263Orientation.signs 10 0x9341958090414031431040314310403143104031)) = box12263_7_gram4_run0 := by decide +kernel

private theorem box12263_7_gram4_run : box12263_7_gram0_right.bind (run row12263Orientation.signs 10 0x9341958090414031431040314310403143104031) = box12263_7_gram4_run0 :=
  box12263_7_gram4_run0_eq

private def box12263_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram4_run0 0 0 8 11 (-113944985933378) false).map Grid.toRows)
private def box12263_7_gram4_left : Option (Grid 12) := box12263_7_gram4_leftRows.map Grid.ofRows
private theorem box12263_7_gram4_left_eq : splitChild? row12263Orientation.signs box12263_7_gram4_run0 0 0 8 11 (-113944985933378) false = box12263_7_gram4_left := by decide +kernel

private def box12263_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram4_run0 0 0 8 11 (-113944985933378) true).map Grid.toRows)
private def box12263_7_gram4_right : Option (Grid 12) := box12263_7_gram4_rightRows.map Grid.ofRows
private theorem box12263_7_gram4_right_eq : splitChild? row12263Orientation.signs box12263_7_gram4_run0 0 0 8 11 (-113944985933378) true = box12263_7_gram4_right := by decide +kernel

private theorem box12263_7_gram5_run : box12263_7_gram4_left.bind (run row12263Orientation.signs 0 0x0) = box12263_7_gram4_left :=
  run_from_zero row12263Orientation.signs 0 box12263_7_gram4_left

private def box12263_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram4_left 0 0 6 8 (-67545793703079) false).map Grid.toRows)
private def box12263_7_gram5_left : Option (Grid 12) := box12263_7_gram5_leftRows.map Grid.ofRows
private theorem box12263_7_gram5_left_eq : splitChild? row12263Orientation.signs box12263_7_gram4_left 0 0 6 8 (-67545793703079) false = box12263_7_gram5_left := by decide +kernel

private def box12263_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram4_left 0 0 6 8 (-67545793703079) true).map Grid.toRows)
private def box12263_7_gram5_right : Option (Grid 12) := box12263_7_gram5_rightRows.map Grid.ofRows
private theorem box12263_7_gram5_right_eq : splitChild? row12263Orientation.signs box12263_7_gram4_left 0 0 6 8 (-67545793703079) true = box12263_7_gram5_right := by decide +kernel

private def box12263_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram5_left.bind (run row12263Orientation.signs 10 0x8296927172b672bab2858296927172bab2858296))).map Grid.toRows)
private def box12263_7_gram6_run0 : Option (Grid 12) := box12263_7_gram6_run0Rows.map Grid.ofRows
private theorem box12263_7_gram6_run0_eq : (box12263_7_gram5_left.bind (run row12263Orientation.signs 10 0x8296927172b672bab2858296927172bab2858296)) = box12263_7_gram6_run0 := by decide +kernel

private theorem box12263_7_gram6_run : box12263_7_gram5_left.bind (run row12263Orientation.signs 10 0x8296927172b672bab2858296927172bab2858296) = box12263_7_gram6_run0 :=
  box12263_7_gram6_run0_eq

private def box12263_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram6_run0 0 0 8 11 (-160344178163677) false).map Grid.toRows)
private def box12263_7_gram6_left : Option (Grid 12) := box12263_7_gram6_leftRows.map Grid.ofRows
private theorem box12263_7_gram6_left_eq : splitChild? row12263Orientation.signs box12263_7_gram6_run0 0 0 8 11 (-160344178163677) false = box12263_7_gram6_left := by decide +kernel

private def box12263_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram6_run0 0 0 8 11 (-160344178163677) true).map Grid.toRows)
private def box12263_7_gram6_right : Option (Grid 12) := box12263_7_gram6_rightRows.map Grid.ofRows
private theorem box12263_7_gram6_right_eq : splitChild? row12263Orientation.signs box12263_7_gram6_run0 0 0 8 11 (-160344178163677) true = box12263_7_gram6_right := by decide +kernel

private def box12263_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram6_left.bind (run row12263Orientation.signs 6 0x9721213032102197928682b5))).map Grid.toRows)
private def box12263_7_gram7_run0 : Option (Grid 12) := box12263_7_gram7_run0Rows.map Grid.ofRows
private theorem box12263_7_gram7_run0_eq : (box12263_7_gram6_left.bind (run row12263Orientation.signs 6 0x9721213032102197928682b5)) = box12263_7_gram7_run0 := by decide +kernel

private theorem box12263_7_gram7_run : box12263_7_gram6_left.bind (run row12263Orientation.signs 6 0x9721213032102197928682b5) = box12263_7_gram7_run0 :=
  box12263_7_gram7_run0_eq

def box12263_7_gram7 : Tree 12 := .close 6 0x9721213032102197928682b5
private theorem box12263_7_gram7_checked : box12263_7_gram7.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box12263_7_gram7_run (by decide +kernel)

private def box12263_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram6_right.bind (run row12263Orientation.signs 4 0x865265b882b6b285))).map Grid.toRows)
private def box12263_7_gram8_run0 : Option (Grid 12) := box12263_7_gram8_run0Rows.map Grid.ofRows
private theorem box12263_7_gram8_run0_eq : (box12263_7_gram6_right.bind (run row12263Orientation.signs 4 0x865265b882b6b285)) = box12263_7_gram8_run0 := by decide +kernel

private theorem box12263_7_gram8_run : box12263_7_gram6_right.bind (run row12263Orientation.signs 4 0x865265b882b6b285) = box12263_7_gram8_run0 :=
  box12263_7_gram8_run0_eq

def box12263_7_gram8 : Tree 12 := .close 4 0x865265b882b6b285
private theorem box12263_7_gram8_checked : box12263_7_gram8.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box12263_7_gram8_run (by decide +kernel)

def box12263_7_gram6 : Tree 12 := .split 10 0x8296927172b672bab2858296927172bab2858296 8 11 (-160344178163677) box12263_7_gram7 box12263_7_gram8
private theorem box12263_7_gram6_checked : box12263_7_gram6.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box12263_7_gram6_run box12263_7_gram6_left_eq box12263_7_gram6_right_eq box12263_7_gram7_checked box12263_7_gram8_checked

private theorem box12263_7_gram9_run : box12263_7_gram5_right.bind (run row12263Orientation.signs 0 0x0) = box12263_7_gram5_right :=
  run_from_zero row12263Orientation.signs 0 box12263_7_gram5_right

private def box12263_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram5_right 0 0 8 11 (-160344178163677) false).map Grid.toRows)
private def box12263_7_gram9_left : Option (Grid 12) := box12263_7_gram9_leftRows.map Grid.ofRows
private theorem box12263_7_gram9_left_eq : splitChild? row12263Orientation.signs box12263_7_gram5_right 0 0 8 11 (-160344178163677) false = box12263_7_gram9_left := by decide +kernel

private def box12263_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram5_right 0 0 8 11 (-160344178163677) true).map Grid.toRows)
private def box12263_7_gram9_right : Option (Grid 12) := box12263_7_gram9_rightRows.map Grid.ofRows
private theorem box12263_7_gram9_right_eq : splitChild? row12263Orientation.signs box12263_7_gram5_right 0 0 8 11 (-160344178163677) true = box12263_7_gram9_right := by decide +kernel

private def box12263_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram9_left.bind (run row12263Orientation.signs 2 0x82b5b2a5))).map Grid.toRows)
private def box12263_7_gram10_run0 : Option (Grid 12) := box12263_7_gram10_run0Rows.map Grid.ofRows
private theorem box12263_7_gram10_run0_eq : (box12263_7_gram9_left.bind (run row12263Orientation.signs 2 0x82b5b2a5)) = box12263_7_gram10_run0 := by decide +kernel

private theorem box12263_7_gram10_run : box12263_7_gram9_left.bind (run row12263Orientation.signs 2 0x82b5b2a5) = box12263_7_gram10_run0 :=
  box12263_7_gram10_run0_eq

private def box12263_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram10_run0 0 0 6 8 (-44346197587930) false).map Grid.toRows)
private def box12263_7_gram10_left : Option (Grid 12) := box12263_7_gram10_leftRows.map Grid.ofRows
private theorem box12263_7_gram10_left_eq : splitChild? row12263Orientation.signs box12263_7_gram10_run0 0 0 6 8 (-44346197587930) false = box12263_7_gram10_left := by decide +kernel

private def box12263_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram10_run0 0 0 6 8 (-44346197587930) true).map Grid.toRows)
private def box12263_7_gram10_right : Option (Grid 12) := box12263_7_gram10_rightRows.map Grid.ofRows
private theorem box12263_7_gram10_right_eq : splitChild? row12263Orientation.signs box12263_7_gram10_run0 0 0 6 8 (-44346197587930) true = box12263_7_gram10_right := by decide +kernel

private def box12263_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram10_left.bind (run row12263Orientation.signs 26 0x82b68296b285927121303210219772b68296729192712130321072ba2197928682b5b28521303210829692712130321021979286))).map Grid.toRows)
private def box12263_7_gram11_run0 : Option (Grid 12) := box12263_7_gram11_run0Rows.map Grid.ofRows
private theorem box12263_7_gram11_run0_eq : (box12263_7_gram10_left.bind (run row12263Orientation.signs 26 0x82b68296b285927121303210219772b68296729192712130321072ba2197928682b5b28521303210829692712130321021979286)) = box12263_7_gram11_run0 := by decide +kernel

private theorem box12263_7_gram11_run : box12263_7_gram10_left.bind (run row12263Orientation.signs 26 0x82b68296b285927121303210219772b68296729192712130321072ba2197928682b5b28521303210829692712130321021979286) = box12263_7_gram11_run0 :=
  box12263_7_gram11_run0_eq

def box12263_7_gram11 : Tree 12 := .close 26 0x82b68296b285927121303210219772b68296729192712130321072ba2197928682b5b28521303210829692712130321021979286
private theorem box12263_7_gram11_checked : box12263_7_gram11.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box12263_7_gram11_run (by decide +kernel)

private theorem box12263_7_gram12_run : box12263_7_gram10_right.bind (run row12263Orientation.signs 0 0x0) = box12263_7_gram10_right :=
  run_from_zero row12263Orientation.signs 0 box12263_7_gram10_right

private def box12263_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram10_right 0 0 8 11 (-183543774278827) false).map Grid.toRows)
private def box12263_7_gram12_left : Option (Grid 12) := box12263_7_gram12_leftRows.map Grid.ofRows
private theorem box12263_7_gram12_left_eq : splitChild? row12263Orientation.signs box12263_7_gram10_right 0 0 8 11 (-183543774278827) false = box12263_7_gram12_left := by decide +kernel

private def box12263_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram10_right 0 0 8 11 (-183543774278827) true).map Grid.toRows)
private def box12263_7_gram12_right : Option (Grid 12) := box12263_7_gram12_rightRows.map Grid.ofRows
private theorem box12263_7_gram12_right_eq : splitChild? row12263Orientation.signs box12263_7_gram10_right 0 0 8 11 (-183543774278827) true = box12263_7_gram12_right := by decide +kernel

private def box12263_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram12_left.bind (run row12263Orientation.signs 2 0x658282b5))).map Grid.toRows)
private def box12263_7_gram13_run0 : Option (Grid 12) := box12263_7_gram13_run0Rows.map Grid.ofRows
private theorem box12263_7_gram13_run0_eq : (box12263_7_gram12_left.bind (run row12263Orientation.signs 2 0x658282b5)) = box12263_7_gram13_run0 := by decide +kernel

private theorem box12263_7_gram13_run : box12263_7_gram12_left.bind (run row12263Orientation.signs 2 0x658282b5) = box12263_7_gram13_run0 :=
  box12263_7_gram13_run0_eq

private def box12263_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram13_run0 0 0 6 8 (-32746399530355) false).map Grid.toRows)
private def box12263_7_gram13_left : Option (Grid 12) := box12263_7_gram13_leftRows.map Grid.ofRows
private theorem box12263_7_gram13_left_eq : splitChild? row12263Orientation.signs box12263_7_gram13_run0 0 0 6 8 (-32746399530355) false = box12263_7_gram13_left := by decide +kernel

private def box12263_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram13_run0 0 0 6 8 (-32746399530355) true).map Grid.toRows)
private def box12263_7_gram13_right : Option (Grid 12) := box12263_7_gram13_rightRows.map Grid.ofRows
private theorem box12263_7_gram13_right_eq : splitChild? row12263Orientation.signs box12263_7_gram13_run0 0 0 6 8 (-32746399530355) true = box12263_7_gram13_right := by decide +kernel

private def box12263_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram13_left.bind (run row12263Orientation.signs 23 0x972121303210219797b672b6b296b986928682b5b2a5b9859271213032102197a5b672b69586b2869286826565b8))).map Grid.toRows)
private def box12263_7_gram14_run0 : Option (Grid 12) := box12263_7_gram14_run0Rows.map Grid.ofRows
private theorem box12263_7_gram14_run0_eq : (box12263_7_gram13_left.bind (run row12263Orientation.signs 23 0x972121303210219797b672b6b296b986928682b5b2a5b9859271213032102197a5b672b69586b2869286826565b8)) = box12263_7_gram14_run0 := by decide +kernel

private theorem box12263_7_gram14_run : box12263_7_gram13_left.bind (run row12263Orientation.signs 23 0x972121303210219797b672b6b296b986928682b5b2a5b9859271213032102197a5b672b69586b2869286826565b8) = box12263_7_gram14_run0 :=
  box12263_7_gram14_run0_eq

def box12263_7_gram14 : Tree 12 := .close 23 0x972121303210219797b672b6b296b986928682b5b2a5b9859271213032102197a5b672b69586b2869286826565b8
private theorem box12263_7_gram14_checked : box12263_7_gram14.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box12263_7_gram14_run (by decide +kernel)

private def box12263_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram13_right.bind (run row12263Orientation.signs 12 0x312032a82197a8b672b6b286826565b86598a8b787b68796))).map Grid.toRows)
private def box12263_7_gram15_run0 : Option (Grid 12) := box12263_7_gram15_run0Rows.map Grid.ofRows
private theorem box12263_7_gram15_run0_eq : (box12263_7_gram13_right.bind (run row12263Orientation.signs 12 0x312032a82197a8b672b6b286826565b86598a8b787b68796)) = box12263_7_gram15_run0 := by decide +kernel

private theorem box12263_7_gram15_run : box12263_7_gram13_right.bind (run row12263Orientation.signs 12 0x312032a82197a8b672b6b286826565b86598a8b787b68796) = box12263_7_gram15_run0 :=
  box12263_7_gram15_run0_eq

def box12263_7_gram15 : Tree 12 := .close 12 0x312032a82197a8b672b6b286826565b86598a8b787b68796
private theorem box12263_7_gram15_checked : box12263_7_gram15.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box12263_7_gram15_run (by decide +kernel)

def box12263_7_gram13 : Tree 12 := .split 2 0x658282b5 6 8 (-32746399530355) box12263_7_gram14 box12263_7_gram15
private theorem box12263_7_gram13_checked : box12263_7_gram13.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box12263_7_gram13_run box12263_7_gram13_left_eq box12263_7_gram13_right_eq box12263_7_gram14_checked box12263_7_gram15_checked

private def box12263_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram12_right.bind (run row12263Orientation.signs 10 0x312032a82197a8b672b6b28682b5a8b787b6b286))).map Grid.toRows)
private def box12263_7_gram16_run0 : Option (Grid 12) := box12263_7_gram16_run0Rows.map Grid.ofRows
private theorem box12263_7_gram16_run0_eq : (box12263_7_gram12_right.bind (run row12263Orientation.signs 10 0x312032a82197a8b672b6b28682b5a8b787b6b286)) = box12263_7_gram16_run0 := by decide +kernel

private theorem box12263_7_gram16_run : box12263_7_gram12_right.bind (run row12263Orientation.signs 10 0x312032a82197a8b672b6b28682b5a8b787b6b286) = box12263_7_gram16_run0 :=
  box12263_7_gram16_run0_eq

def box12263_7_gram16 : Tree 12 := .close 10 0x312032a82197a8b672b6b28682b5a8b787b6b286
private theorem box12263_7_gram16_checked : box12263_7_gram16.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box12263_7_gram16_run (by decide +kernel)

def box12263_7_gram12 : Tree 12 := .split 0 0x0 8 11 (-183543774278827) box12263_7_gram13 box12263_7_gram16
private theorem box12263_7_gram12_checked : box12263_7_gram12.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box12263_7_gram12_run box12263_7_gram12_left_eq box12263_7_gram12_right_eq box12263_7_gram13_checked box12263_7_gram16_checked

def box12263_7_gram10 : Tree 12 := .split 2 0x82b5b2a5 6 8 (-44346197587930) box12263_7_gram11 box12263_7_gram12
private theorem box12263_7_gram10_checked : box12263_7_gram10.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box12263_7_gram10_run box12263_7_gram10_left_eq box12263_7_gram10_right_eq box12263_7_gram11_checked box12263_7_gram12_checked

private def box12263_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram9_right.bind (run row12263Orientation.signs 5 0x65a8a8b665b8a8b787b6))).map Grid.toRows)
private def box12263_7_gram17_run0 : Option (Grid 12) := box12263_7_gram17_run0Rows.map Grid.ofRows
private theorem box12263_7_gram17_run0_eq : (box12263_7_gram9_right.bind (run row12263Orientation.signs 5 0x65a8a8b665b8a8b787b6)) = box12263_7_gram17_run0 := by decide +kernel

private theorem box12263_7_gram17_run : box12263_7_gram9_right.bind (run row12263Orientation.signs 5 0x65a8a8b665b8a8b787b6) = box12263_7_gram17_run0 :=
  box12263_7_gram17_run0_eq

private def box12263_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram17_run0 0 0 6 8 (-44346197587930) false).map Grid.toRows)
private def box12263_7_gram17_left : Option (Grid 12) := box12263_7_gram17_leftRows.map Grid.ofRows
private theorem box12263_7_gram17_left_eq : splitChild? row12263Orientation.signs box12263_7_gram17_run0 0 0 6 8 (-44346197587930) false = box12263_7_gram17_left := by decide +kernel

private def box12263_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram17_run0 0 0 6 8 (-44346197587930) true).map Grid.toRows)
private def box12263_7_gram17_right : Option (Grid 12) := box12263_7_gram17_rightRows.map Grid.ofRows
private theorem box12263_7_gram17_right_eq : splitChild? row12263Orientation.signs box12263_7_gram17_run0 0 0 6 8 (-44346197587930) true = box12263_7_gram17_right := by decide +kernel

private def box12263_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram17_left.bind (run row12263Orientation.signs 32 0xb2858273726121306120321061b9b197219772b6b296b9866084917464a9b9a697a6a986a9b687a6a896a9b761b7b197b985b18384a69586817365b865a8b387a8b687b6))).map Grid.toRows)
private def box12263_7_gram18_run0 : Option (Grid 12) := box12263_7_gram18_run0Rows.map Grid.ofRows
private theorem box12263_7_gram18_run0_eq : (box12263_7_gram17_left.bind (run row12263Orientation.signs 32 0xb2858273726121306120321061b9b197219772b6b296b9866084917464a9b9a697a6a986a9b687a6a896a9b761b7b197b985b18384a69586817365b865a8b387a8b687b6)) = box12263_7_gram18_run0 := by decide +kernel

private def box12263_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram18_run0.bind (run row12263Orientation.signs 2 0xb2858273))).map Grid.toRows)
private def box12263_7_gram18_run32 : Option (Grid 12) := box12263_7_gram18_run32Rows.map Grid.ofRows
private theorem box12263_7_gram18_run32_eq : (box12263_7_gram18_run0.bind (run row12263Orientation.signs 2 0xb2858273)) = box12263_7_gram18_run32 := by decide +kernel

private theorem box12263_7_gram18_run : box12263_7_gram17_left.bind (run row12263Orientation.signs 34 0xb2858273726121306120321061b9b197219772b6b296b9866084917464a9b9a697a6a986a9b687a6a896a9b761b7b197b985b18384a69586817365b865a8b387a8b687b6) = box12263_7_gram18_run32 :=
  run_from_eq row12263Orientation.signs 32 2 0xb2858273726121306120321061b9b197219772b6b296b9866084917464a9b9a697a6a986a9b687a6a896a9b761b7b197b985b18384a69586817365b865a8b387a8b687b6 box12263_7_gram18_run0_eq (box12263_7_gram18_run32_eq)

def box12263_7_gram18 : Tree 12 := .close 34 0xb2858273726121306120321061b9b197219772b6b296b9866084917464a9b9a697a6a986a9b687a6a896a9b761b7b197b985b18384a69586817365b865a8b387a8b687b6
private theorem box12263_7_gram18_checked : box12263_7_gram18.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box12263_7_gram18_run (by decide +kernel)

private def box12263_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram17_right.bind (run row12263Orientation.signs 28 0x97212130321032a8219797b672b6b9a6b29682b5b985927121303210a9b7219772b6b2969586b985927165b865a8a8b672b69586b2868265))).map Grid.toRows)
private def box12263_7_gram19_run0 : Option (Grid 12) := box12263_7_gram19_run0Rows.map Grid.ofRows
private theorem box12263_7_gram19_run0_eq : (box12263_7_gram17_right.bind (run row12263Orientation.signs 28 0x97212130321032a8219797b672b6b9a6b29682b5b985927121303210a9b7219772b6b2969586b985927165b865a8a8b672b69586b2868265)) = box12263_7_gram19_run0 := by decide +kernel

private theorem box12263_7_gram19_run : box12263_7_gram17_right.bind (run row12263Orientation.signs 28 0x97212130321032a8219797b672b6b9a6b29682b5b985927121303210a9b7219772b6b2969586b985927165b865a8a8b672b69586b2868265) = box12263_7_gram19_run0 :=
  box12263_7_gram19_run0_eq

def box12263_7_gram19 : Tree 12 := .close 28 0x97212130321032a8219797b672b6b9a6b29682b5b985927121303210a9b7219772b6b2969586b985927165b865a8a8b672b69586b2868265
private theorem box12263_7_gram19_checked : box12263_7_gram19.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box12263_7_gram19_run (by decide +kernel)

def box12263_7_gram17 : Tree 12 := .split 5 0x65a8a8b665b8a8b787b6 6 8 (-44346197587930) box12263_7_gram18 box12263_7_gram19
private theorem box12263_7_gram17_checked : box12263_7_gram17.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box12263_7_gram17_run box12263_7_gram17_left_eq box12263_7_gram17_right_eq box12263_7_gram18_checked box12263_7_gram19_checked

def box12263_7_gram9 : Tree 12 := .split 0 0x0 8 11 (-160344178163677) box12263_7_gram10 box12263_7_gram17
private theorem box12263_7_gram9_checked : box12263_7_gram9.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box12263_7_gram9_run box12263_7_gram9_left_eq box12263_7_gram9_right_eq box12263_7_gram10_checked box12263_7_gram17_checked

def box12263_7_gram5 : Tree 12 := .split 0 0x0 6 8 (-67545793703079) box12263_7_gram6 box12263_7_gram9
private theorem box12263_7_gram5_checked : box12263_7_gram5.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box12263_7_gram5_run box12263_7_gram5_left_eq box12263_7_gram5_right_eq box12263_7_gram6_checked box12263_7_gram9_checked

private theorem box12263_7_gram20_run : box12263_7_gram4_right.bind (run row12263Orientation.signs 0 0x0) = box12263_7_gram4_right :=
  run_from_zero row12263Orientation.signs 0 box12263_7_gram4_right

private def box12263_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram4_right 0 0 6 8 (-67545793703079) false).map Grid.toRows)
private def box12263_7_gram20_left : Option (Grid 12) := box12263_7_gram20_leftRows.map Grid.ofRows
private theorem box12263_7_gram20_left_eq : splitChild? row12263Orientation.signs box12263_7_gram4_right 0 0 6 8 (-67545793703079) false = box12263_7_gram20_left := by decide +kernel

private def box12263_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram4_right 0 0 6 8 (-67545793703079) true).map Grid.toRows)
private def box12263_7_gram20_right : Option (Grid 12) := box12263_7_gram20_rightRows.map Grid.ofRows
private theorem box12263_7_gram20_right_eq : splitChild? row12263Orientation.signs box12263_7_gram4_right 0 0 6 8 (-67545793703079) true = box12263_7_gram20_right := by decide +kernel

private def box12263_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram20_left.bind (run row12263Orientation.signs 6 0xb8a6a8b6b8a6a8b787b6a896))).map Grid.toRows)
private def box12263_7_gram21_run0 : Option (Grid 12) := box12263_7_gram21_run0Rows.map Grid.ofRows
private theorem box12263_7_gram21_run0_eq : (box12263_7_gram20_left.bind (run row12263Orientation.signs 6 0xb8a6a8b6b8a6a8b787b6a896)) = box12263_7_gram21_run0 := by decide +kernel

private theorem box12263_7_gram21_run : box12263_7_gram20_left.bind (run row12263Orientation.signs 6 0xb8a6a8b6b8a6a8b787b6a896) = box12263_7_gram21_run0 :=
  box12263_7_gram21_run0_eq

private def box12263_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram21_run0 0 0 8 11 (-83249207375929) false).map Grid.toRows)
private def box12263_7_gram21_left : Option (Grid 12) := box12263_7_gram21_leftRows.map Grid.ofRows
private theorem box12263_7_gram21_left_eq : splitChild? row12263Orientation.signs box12263_7_gram21_run0 0 0 8 11 (-83249207375929) false = box12263_7_gram21_left := by decide +kernel

private def box12263_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram21_run0 0 0 8 11 (-83249207375929) true).map Grid.toRows)
private def box12263_7_gram21_right : Option (Grid 12) := box12263_7_gram21_rightRows.map Grid.ofRows
private theorem box12263_7_gram21_right_eq : splitChild? row12263Orientation.signs box12263_7_gram21_run0 0 0 8 11 (-83249207375929) true = box12263_7_gram21_right := by decide +kernel

private def box12263_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram21_left.bind (run row12263Orientation.signs 4 0xb896b98686b9b985))).map Grid.toRows)
private def box12263_7_gram22_run0 : Option (Grid 12) := box12263_7_gram22_run0Rows.map Grid.ofRows
private theorem box12263_7_gram22_run0_eq : (box12263_7_gram21_left.bind (run row12263Orientation.signs 4 0xb896b98686b9b985)) = box12263_7_gram22_run0 := by decide +kernel

private theorem box12263_7_gram22_run : box12263_7_gram21_left.bind (run row12263Orientation.signs 4 0xb896b98686b9b985) = box12263_7_gram22_run0 :=
  box12263_7_gram22_run0_eq

def box12263_7_gram22 : Tree 12 := .close 4 0xb896b98686b9b985
private theorem box12263_7_gram22_checked : box12263_7_gram22.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box12263_7_gram22_run (by decide +kernel)

private def box12263_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram21_right.bind (run row12263Orientation.signs 4 0x86bab896b986b985))).map Grid.toRows)
private def box12263_7_gram23_run0 : Option (Grid 12) := box12263_7_gram23_run0Rows.map Grid.ofRows
private theorem box12263_7_gram23_run0_eq : (box12263_7_gram21_right.bind (run row12263Orientation.signs 4 0x86bab896b986b985)) = box12263_7_gram23_run0 := by decide +kernel

private theorem box12263_7_gram23_run : box12263_7_gram21_right.bind (run row12263Orientation.signs 4 0x86bab896b986b985) = box12263_7_gram23_run0 :=
  box12263_7_gram23_run0_eq

def box12263_7_gram23 : Tree 12 := .close 4 0x86bab896b986b985
private theorem box12263_7_gram23_checked : box12263_7_gram23.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box12263_7_gram23_run (by decide +kernel)

def box12263_7_gram21 : Tree 12 := .split 6 0xb8a6a8b6b8a6a8b787b6a896 8 11 (-83249207375929) box12263_7_gram22 box12263_7_gram23
private theorem box12263_7_gram21_checked : box12263_7_gram21.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box12263_7_gram21_run box12263_7_gram21_left_eq box12263_7_gram21_right_eq box12263_7_gram22_checked box12263_7_gram23_checked

private def box12263_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram20_right.bind (run row12263Orientation.signs 3 0xa8b787b6a896))).map Grid.toRows)
private def box12263_7_gram24_run0 : Option (Grid 12) := box12263_7_gram24_run0Rows.map Grid.ofRows
private theorem box12263_7_gram24_run0_eq : (box12263_7_gram20_right.bind (run row12263Orientation.signs 3 0xa8b787b6a896)) = box12263_7_gram24_run0 := by decide +kernel

private theorem box12263_7_gram24_run : box12263_7_gram20_right.bind (run row12263Orientation.signs 3 0xa8b787b6a896) = box12263_7_gram24_run0 :=
  box12263_7_gram24_run0_eq

private def box12263_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram24_run0 0 0 8 11 (-67545793703079) false).map Grid.toRows)
private def box12263_7_gram24_left : Option (Grid 12) := box12263_7_gram24_leftRows.map Grid.ofRows
private theorem box12263_7_gram24_left_eq : splitChild? row12263Orientation.signs box12263_7_gram24_run0 0 0 8 11 (-67545793703079) false = box12263_7_gram24_left := by decide +kernel

private def box12263_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram24_run0 0 0 8 11 (-67545793703079) true).map Grid.toRows)
private def box12263_7_gram24_right : Option (Grid 12) := box12263_7_gram24_rightRows.map Grid.ofRows
private theorem box12263_7_gram24_right_eq : splitChild? row12263Orientation.signs box12263_7_gram24_run0 0 0 8 11 (-67545793703079) true = box12263_7_gram24_right := by decide +kernel

private def box12263_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram24_left.bind (run row12263Orientation.signs 12 0xa9b782b5b2a5b9859580903165b893b8b387a8b687b6b985))).map Grid.toRows)
private def box12263_7_gram25_run0 : Option (Grid 12) := box12263_7_gram25_run0Rows.map Grid.ofRows
private theorem box12263_7_gram25_run0_eq : (box12263_7_gram24_left.bind (run row12263Orientation.signs 12 0xa9b782b5b2a5b9859580903165b893b8b387a8b687b6b985)) = box12263_7_gram25_run0 := by decide +kernel

private theorem box12263_7_gram25_run : box12263_7_gram24_left.bind (run row12263Orientation.signs 12 0xa9b782b5b2a5b9859580903165b893b8b387a8b687b6b985) = box12263_7_gram25_run0 :=
  box12263_7_gram25_run0_eq

private def box12263_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram25_run0 0 0 6 8 (-44346197587930) false).map Grid.toRows)
private def box12263_7_gram25_left : Option (Grid 12) := box12263_7_gram25_leftRows.map Grid.ofRows
private theorem box12263_7_gram25_left_eq : splitChild? row12263Orientation.signs box12263_7_gram25_run0 0 0 6 8 (-44346197587930) false = box12263_7_gram25_left := by decide +kernel

private def box12263_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram25_run0 0 0 6 8 (-44346197587930) true).map Grid.toRows)
private def box12263_7_gram25_right : Option (Grid 12) := box12263_7_gram25_rightRows.map Grid.ofRows
private theorem box12263_7_gram25_right_eq : splitChild? row12263Orientation.signs box12263_7_gram25_run0 0 0 6 8 (-44346197587930) true = box12263_7_gram25_right := by decide +kernel

private def box12263_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram25_left.bind (run row12263Orientation.signs 11 0xb698b986b98595b393b853b8b38787b6b8a687a6a896))).map Grid.toRows)
private def box12263_7_gram26_run0 : Option (Grid 12) := box12263_7_gram26_run0Rows.map Grid.ofRows
private theorem box12263_7_gram26_run0_eq : (box12263_7_gram25_left.bind (run row12263Orientation.signs 11 0xb698b986b98595b393b853b8b38787b6b8a687a6a896)) = box12263_7_gram26_run0 := by decide +kernel

private theorem box12263_7_gram26_run : box12263_7_gram25_left.bind (run row12263Orientation.signs 11 0xb698b986b98595b393b853b8b38787b6b8a687a6a896) = box12263_7_gram26_run0 :=
  box12263_7_gram26_run0_eq

def box12263_7_gram26 : Tree 12 := .close 11 0xb698b986b98595b393b853b8b38787b6b8a687a6a896
private theorem box12263_7_gram26_checked : box12263_7_gram26.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box12263_7_gram26_run (by decide +kernel)

private def box12263_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram25_right.bind (run row12263Orientation.signs 32 0x9130931091a4a1949062a1326032923190312130321093b82197a9b672b6b9a697a6b296b9859271213032102197a9b672b69586b28682b5b2a5b9858265927165b863b865a8b387a8b687b672b6a986a5869586b2868265))).map Grid.toRows)
private def box12263_7_gram27_run0 : Option (Grid 12) := box12263_7_gram27_run0Rows.map Grid.ofRows
private theorem box12263_7_gram27_run0_eq : (box12263_7_gram25_right.bind (run row12263Orientation.signs 32 0x9130931091a4a1949062a1326032923190312130321093b82197a9b672b6b9a697a6b296b9859271213032102197a9b672b69586b28682b5b2a5b9858265927165b863b865a8b387a8b687b672b6a986a5869586b2868265)) = box12263_7_gram27_run0 := by decide +kernel

private def box12263_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram27_run0.bind (run row12263Orientation.signs 12 0x9130931091a4a1949062a1326032923190312130321093b8))).map Grid.toRows)
private def box12263_7_gram27_run32 : Option (Grid 12) := box12263_7_gram27_run32Rows.map Grid.ofRows
private theorem box12263_7_gram27_run32_eq : (box12263_7_gram27_run0.bind (run row12263Orientation.signs 12 0x9130931091a4a1949062a1326032923190312130321093b8)) = box12263_7_gram27_run32 := by decide +kernel

private theorem box12263_7_gram27_run : box12263_7_gram25_right.bind (run row12263Orientation.signs 44 0x9130931091a4a1949062a1326032923190312130321093b82197a9b672b6b9a697a6b296b9859271213032102197a9b672b69586b28682b5b2a5b9858265927165b863b865a8b387a8b687b672b6a986a5869586b2868265) = box12263_7_gram27_run32 :=
  run_from_eq row12263Orientation.signs 32 12 0x9130931091a4a1949062a1326032923190312130321093b82197a9b672b6b9a697a6b296b9859271213032102197a9b672b69586b28682b5b2a5b9858265927165b863b865a8b387a8b687b672b6a986a5869586b2868265 box12263_7_gram27_run0_eq (box12263_7_gram27_run32_eq)

def box12263_7_gram27 : Tree 12 := .close 44 0x9130931091a4a1949062a1326032923190312130321093b82197a9b672b6b9a697a6b296b9859271213032102197a9b672b69586b28682b5b2a5b9858265927165b863b865a8b387a8b687b672b6a986a5869586b2868265
private theorem box12263_7_gram27_checked : box12263_7_gram27.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box12263_7_gram27_run (by decide +kernel)

def box12263_7_gram25 : Tree 12 := .split 12 0xa9b782b5b2a5b9859580903165b893b8b387a8b687b6b985 6 8 (-44346197587930) box12263_7_gram26 box12263_7_gram27
private theorem box12263_7_gram25_checked : box12263_7_gram25.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box12263_7_gram25_run box12263_7_gram25_left_eq box12263_7_gram25_right_eq box12263_7_gram26_checked box12263_7_gram27_checked

private def box12263_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram24_right.bind (run row12263Orientation.signs 30 0x65b775baa5b732a075baa5b775baa5b7a0b550a275baa5b775baa5b775baa5b775baa5b775baa586a08375b865b8a0b860b8a8b687b6b086b085b083))).map Grid.toRows)
private def box12263_7_gram28_run0 : Option (Grid 12) := box12263_7_gram28_run0Rows.map Grid.ofRows
private theorem box12263_7_gram28_run0_eq : (box12263_7_gram24_right.bind (run row12263Orientation.signs 30 0x65b775baa5b732a075baa5b775baa5b7a0b550a275baa5b775baa5b775baa5b775baa5b775baa586a08375b865b8a0b860b8a8b687b6b086b085b083)) = box12263_7_gram28_run0 := by decide +kernel

private theorem box12263_7_gram28_run : box12263_7_gram24_right.bind (run row12263Orientation.signs 30 0x65b775baa5b732a075baa5b775baa5b7a0b550a275baa5b775baa5b775baa5b775baa5b775baa586a08375b865b8a0b860b8a8b687b6b086b085b083) = box12263_7_gram28_run0 :=
  box12263_7_gram28_run0_eq

private def box12263_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram28_run0 0 0 6 8 (-44346197587930) false).map Grid.toRows)
private def box12263_7_gram28_left : Option (Grid 12) := box12263_7_gram28_leftRows.map Grid.ofRows
private theorem box12263_7_gram28_left_eq : splitChild? row12263Orientation.signs box12263_7_gram28_run0 0 0 6 8 (-44346197587930) false = box12263_7_gram28_left := by decide +kernel

private def box12263_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_7_gram28_run0 0 0 6 8 (-44346197587930) true).map Grid.toRows)
private def box12263_7_gram28_right : Option (Grid 12) := box12263_7_gram28_rightRows.map Grid.ofRows
private theorem box12263_7_gram28_right_eq : splitChild? row12263Orientation.signs box12263_7_gram28_run0 0 0 6 8 (-44346197587930) true = box12263_7_gram28_right := by decide +kernel

private def box12263_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram28_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986))).map Grid.toRows)
private def box12263_7_gram29_run0 : Option (Grid 12) := box12263_7_gram29_run0Rows.map Grid.ofRows
private theorem box12263_7_gram29_run0_eq : (box12263_7_gram28_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986)) = box12263_7_gram29_run0 := by decide +kernel

private theorem box12263_7_gram29_run : box12263_7_gram28_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986) = box12263_7_gram29_run0 :=
  box12263_7_gram29_run0_eq

def box12263_7_gram29 : Tree 12 := .close 3 0xb8a6a896a986
private theorem box12263_7_gram29_checked : box12263_7_gram29.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box12263_7_gram29_run (by decide +kernel)

private def box12263_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram28_right.bind (run row12263Orientation.signs 32 0x931093b8b38787b6b8a687a6a89490629231903184a084702130321093b870b860b82197b387a8b687b672b6b9a6a896b986a986b2869286b086a08682b5a0b5b2a5826550a22130))).map Grid.toRows)
private def box12263_7_gram30_run0 : Option (Grid 12) := box12263_7_gram30_run0Rows.map Grid.ofRows
private theorem box12263_7_gram30_run0_eq : (box12263_7_gram28_right.bind (run row12263Orientation.signs 32 0x931093b8b38787b6b8a687a6a89490629231903184a084702130321093b870b860b82197b387a8b687b672b6b9a6a896b986a986b2869286b086a08682b5a0b5b2a5826550a22130)) = box12263_7_gram30_run0 := by decide +kernel

private def box12263_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_7_gram30_run0.bind (run row12263Orientation.signs 4 0x931093b8b38787b6))).map Grid.toRows)
private def box12263_7_gram30_run32 : Option (Grid 12) := box12263_7_gram30_run32Rows.map Grid.ofRows
private theorem box12263_7_gram30_run32_eq : (box12263_7_gram30_run0.bind (run row12263Orientation.signs 4 0x931093b8b38787b6)) = box12263_7_gram30_run32 := by decide +kernel

private theorem box12263_7_gram30_run : box12263_7_gram28_right.bind (run row12263Orientation.signs 36 0x931093b8b38787b6b8a687a6a89490629231903184a084702130321093b870b860b82197b387a8b687b672b6b9a6a896b986a986b2869286b086a08682b5a0b5b2a5826550a22130) = box12263_7_gram30_run32 :=
  run_from_eq row12263Orientation.signs 32 4 0x931093b8b38787b6b8a687a6a89490629231903184a084702130321093b870b860b82197b387a8b687b672b6b9a6a896b986a986b2869286b086a08682b5a0b5b2a5826550a22130 box12263_7_gram30_run0_eq (box12263_7_gram30_run32_eq)

def box12263_7_gram30 : Tree 12 := .close 36 0x931093b8b38787b6b8a687a6a89490629231903184a084702130321093b870b860b82197b387a8b687b672b6b9a6a896b986a986b2869286b086a08682b5a0b5b2a5826550a22130
private theorem box12263_7_gram30_checked : box12263_7_gram30.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box12263_7_gram30_run (by decide +kernel)

def box12263_7_gram28 : Tree 12 := .split 30 0x65b775baa5b732a075baa5b775baa5b7a0b550a275baa5b775baa5b775baa5b775baa5b775baa586a08375b865b8a0b860b8a8b687b6b086b085b083 6 8 (-44346197587930) box12263_7_gram29 box12263_7_gram30
private theorem box12263_7_gram28_checked : box12263_7_gram28.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box12263_7_gram28_run box12263_7_gram28_left_eq box12263_7_gram28_right_eq box12263_7_gram29_checked box12263_7_gram30_checked

def box12263_7_gram24 : Tree 12 := .split 3 0xa8b787b6a896 8 11 (-67545793703079) box12263_7_gram25 box12263_7_gram28
private theorem box12263_7_gram24_checked : box12263_7_gram24.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box12263_7_gram24_run box12263_7_gram24_left_eq box12263_7_gram24_right_eq box12263_7_gram25_checked box12263_7_gram28_checked

def box12263_7_gram20 : Tree 12 := .split 0 0x0 6 8 (-67545793703079) box12263_7_gram21 box12263_7_gram24
private theorem box12263_7_gram20_checked : box12263_7_gram20.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box12263_7_gram20_run box12263_7_gram20_left_eq box12263_7_gram20_right_eq box12263_7_gram21_checked box12263_7_gram24_checked

def box12263_7_gram4 : Tree 12 := .split 10 0x9341958090414031431040314310403143104031 8 11 (-113944985933378) box12263_7_gram5 box12263_7_gram20
private theorem box12263_7_gram4_checked : box12263_7_gram4.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12263_7_gram4_run box12263_7_gram4_left_eq box12263_7_gram4_right_eq box12263_7_gram5_checked box12263_7_gram20_checked

def box12263_7_gram0 : Tree 12 := .split 13 0x213032104391927121303210649772b6b976a974917421303210 6 8 (-113944985933378) box12263_7_gram1 box12263_7_gram4
private theorem box12263_7_gram0_checked : box12263_7_gram0.checkToFrom row12263Orientation.signs (fun _ => false) box12263_7_start = true :=
  Tree.checkToFrom_split_eq box12263_7_gram0_run box12263_7_gram0_left_eq box12263_7_gram0_right_eq box12263_7_gram1_checked box12263_7_gram4_checked

def box12263_7 : CoherenceTree 12 := .box box12263_7_gram0

theorem box12263_7_checked : box12263_7.withAngles row12263Pattern row12263Orientation.signs row12263Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12263Pattern) (s := row12263Orientation.signs) (cuts := row12263Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12263_7_gram0)
    box12263_7_start_eq box12263_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
