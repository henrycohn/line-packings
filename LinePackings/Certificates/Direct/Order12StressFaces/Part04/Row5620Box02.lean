module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5620 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5620_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5620Pattern row5620Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box5620_2_start : Option (Grid 12) := box5620_2_startRows.map Grid.ofRows
private theorem box5620_2_start_eq : (some (angleStart row5620Pattern row5620Cuts (204526754952379, 204896190859312))) = box5620_2_start := by decide +kernel

private def box5620_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_start.bind (run row5620Orientation.signs 8 0x326121303210326121303210326121303210326121303210326121303210a295326121303210))).map Grid.toRows)
private def box5620_2_gram0_run0 : Option (Grid 12) := box5620_2_gram0_run0Rows.map Grid.ofRows
private theorem box5620_2_gram0_run0_eq : (box5620_2_start.bind (run row5620Orientation.signs 8 0x326121303210326121303210326121303210326121303210326121303210a295326121303210)) = box5620_2_gram0_run0 := by decide +kernel

private def box5620_2_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram0_run0.bind (run row5620Orientation.signs 8 0x32612130321032612130321032612130321032612130))).map Grid.toRows)
private def box5620_2_gram0_run8 : Option (Grid 12) := box5620_2_gram0_run8Rows.map Grid.ofRows
private theorem box5620_2_gram0_run8_eq : (box5620_2_gram0_run0.bind (run row5620Orientation.signs 8 0x32612130321032612130321032612130321032612130)) = box5620_2_gram0_run8 := by decide +kernel

private def box5620_2_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram0_run8.bind (run row5620Orientation.signs 3 0x326121303210))).map Grid.toRows)
private def box5620_2_gram0_run16 : Option (Grid 12) := box5620_2_gram0_run16Rows.map Grid.ofRows
private theorem box5620_2_gram0_run16_eq : (box5620_2_gram0_run8.bind (run row5620Orientation.signs 3 0x326121303210)) = box5620_2_gram0_run16 := by decide +kernel

private theorem box5620_2_gram0_run : box5620_2_start.bind (run row5620Orientation.signs 19 0x326121303210326121303210326121303210326121303210326121303210a295326121303210) = box5620_2_gram0_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x326121303210326121303210326121303210326121303210326121303210a295326121303210 box5620_2_gram0_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x32612130321032612130321032612130321032612130 box5620_2_gram0_run8_eq (box5620_2_gram0_run16_eq))

private def box5620_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram0_run16 0 0 7 9 (-110324860391599) false).map Grid.toRows)
private def box5620_2_gram0_left : Option (Grid 12) := box5620_2_gram0_leftRows.map Grid.ofRows
private theorem box5620_2_gram0_left_eq : splitChild? row5620Orientation.signs box5620_2_gram0_run16 0 0 7 9 (-110324860391599) false = box5620_2_gram0_left := by decide +kernel

private def box5620_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram0_run16 0 0 7 9 (-110324860391599) true).map Grid.toRows)
private def box5620_2_gram0_right : Option (Grid 12) := box5620_2_gram0_rightRows.map Grid.ofRows
private theorem box5620_2_gram0_right_eq : splitChild? row5620Orientation.signs box5620_2_gram0_run16 0 0 7 9 (-110324860391599) true = box5620_2_gram0_right := by decide +kernel

private def box5620_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram0_left.bind (run row5620Orientation.signs 8 0x32102130321060323261213032108263326121303210326121303210))).map Grid.toRows)
private def box5620_2_gram1_run0 : Option (Grid 12) := box5620_2_gram1_run0Rows.map Grid.ofRows
private theorem box5620_2_gram1_run0_eq : (box5620_2_gram0_left.bind (run row5620Orientation.signs 8 0x32102130321060323261213032108263326121303210326121303210)) = box5620_2_gram1_run0 := by decide +kernel

private def box5620_2_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram1_run0.bind (run row5620Orientation.signs 6 0x321021303210603232612130))).map Grid.toRows)
private def box5620_2_gram1_run8 : Option (Grid 12) := box5620_2_gram1_run8Rows.map Grid.ofRows
private theorem box5620_2_gram1_run8_eq : (box5620_2_gram1_run0.bind (run row5620Orientation.signs 6 0x321021303210603232612130)) = box5620_2_gram1_run8 := by decide +kernel

private theorem box5620_2_gram1_run : box5620_2_gram0_left.bind (run row5620Orientation.signs 14 0x32102130321060323261213032108263326121303210326121303210) = box5620_2_gram1_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x32102130321060323261213032108263326121303210326121303210 box5620_2_gram1_run0_eq (box5620_2_gram1_run8_eq)

private def box5620_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram1_run8 0 0 1 9 (104912655279292) false).map Grid.toRows)
private def box5620_2_gram1_left : Option (Grid 12) := box5620_2_gram1_leftRows.map Grid.ofRows
private theorem box5620_2_gram1_left_eq : splitChild? row5620Orientation.signs box5620_2_gram1_run8 0 0 1 9 (104912655279292) false = box5620_2_gram1_left := by decide +kernel

private def box5620_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram1_run8 0 0 1 9 (104912655279292) true).map Grid.toRows)
private def box5620_2_gram1_right : Option (Grid 12) := box5620_2_gram1_rightRows.map Grid.ofRows
private theorem box5620_2_gram1_right_eq : splitChild? row5620Orientation.signs box5620_2_gram1_run8 0 0 1 9 (104912655279292) true = box5620_2_gram1_right := by decide +kernel

private theorem box5620_2_gram2_run : box5620_2_gram1_left.bind (run row5620Orientation.signs 0 0x0) = box5620_2_gram1_left :=
  run_from_zero row5620Orientation.signs 0 box5620_2_gram1_left

private def box5620_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram1_left 0 0 3 9 (-130351717463337) false).map Grid.toRows)
private def box5620_2_gram2_left : Option (Grid 12) := box5620_2_gram2_leftRows.map Grid.ofRows
private theorem box5620_2_gram2_left_eq : splitChild? row5620Orientation.signs box5620_2_gram1_left 0 0 3 9 (-130351717463337) false = box5620_2_gram2_left := by decide +kernel

private def box5620_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram1_left 0 0 3 9 (-130351717463337) true).map Grid.toRows)
private def box5620_2_gram2_right : Option (Grid 12) := box5620_2_gram2_rightRows.map Grid.ofRows
private theorem box5620_2_gram2_right_eq : splitChild? row5620Orientation.signs box5620_2_gram1_left 0 0 3 9 (-130351717463337) true = box5620_2_gram2_right := by decide +kernel

private def box5620_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram2_left.bind (run row5620Orientation.signs 1 0x9843))).map Grid.toRows)
private def box5620_2_gram3_run0 : Option (Grid 12) := box5620_2_gram3_run0Rows.map Grid.ofRows
private theorem box5620_2_gram3_run0_eq : (box5620_2_gram2_left.bind (run row5620Orientation.signs 1 0x9843)) = box5620_2_gram3_run0 := by decide +kernel

private theorem box5620_2_gram3_run : box5620_2_gram2_left.bind (run row5620Orientation.signs 1 0x9843) = box5620_2_gram3_run0 :=
  box5620_2_gram3_run0_eq

private def box5620_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram3_run0 0 0 7 9 (-157610525625456) false).map Grid.toRows)
private def box5620_2_gram3_left : Option (Grid 12) := box5620_2_gram3_leftRows.map Grid.ofRows
private theorem box5620_2_gram3_left_eq : splitChild? row5620Orientation.signs box5620_2_gram3_run0 0 0 7 9 (-157610525625456) false = box5620_2_gram3_left := by decide +kernel

private def box5620_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram3_run0 0 0 7 9 (-157610525625456) true).map Grid.toRows)
private def box5620_2_gram3_right : Option (Grid 12) := box5620_2_gram3_rightRows.map Grid.ofRows
private theorem box5620_2_gram3_right_eq : splitChild? row5620Orientation.signs box5620_2_gram3_run0 0 0 7 9 (-157610525625456) true = box5620_2_gram3_right := by decide +kernel

private def box5620_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram3_left.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_2_gram4_run0 : Option (Grid 12) := box5620_2_gram4_run0Rows.map Grid.ofRows
private theorem box5620_2_gram4_run0_eq : (box5620_2_gram3_left.bind (run row5620Orientation.signs 1 0xa397)) = box5620_2_gram4_run0 := by decide +kernel

private theorem box5620_2_gram4_run : box5620_2_gram3_left.bind (run row5620Orientation.signs 1 0xa397) = box5620_2_gram4_run0 :=
  box5620_2_gram4_run0_eq

private def box5620_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram4_run0 0 0 1 9 (60333092601589) false).map Grid.toRows)
private def box5620_2_gram4_left : Option (Grid 12) := box5620_2_gram4_leftRows.map Grid.ofRows
private theorem box5620_2_gram4_left_eq : splitChild? row5620Orientation.signs box5620_2_gram4_run0 0 0 1 9 (60333092601589) false = box5620_2_gram4_left := by decide +kernel

private def box5620_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram4_run0 0 0 1 9 (60333092601589) true).map Grid.toRows)
private def box5620_2_gram4_right : Option (Grid 12) := box5620_2_gram4_rightRows.map Grid.ofRows
private theorem box5620_2_gram4_right_eq : splitChild? row5620Orientation.signs box5620_2_gram4_run0 0 0 1 9 (60333092601589) true = box5620_2_gram4_right := by decide +kernel

private def box5620_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram4_left.bind (run row5620Orientation.signs 4 0x403172a943919261))).map Grid.toRows)
private def box5620_2_gram5_run0 : Option (Grid 12) := box5620_2_gram5_run0Rows.map Grid.ofRows
private theorem box5620_2_gram5_run0_eq : (box5620_2_gram4_left.bind (run row5620Orientation.signs 4 0x403172a943919261)) = box5620_2_gram5_run0 := by decide +kernel

private theorem box5620_2_gram5_run : box5620_2_gram4_left.bind (run row5620Orientation.signs 4 0x403172a943919261) = box5620_2_gram5_run0 :=
  box5620_2_gram5_run0_eq

private def box5620_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram5_run0 0 0 3 9 (-167623954161325) false).map Grid.toRows)
private def box5620_2_gram5_left : Option (Grid 12) := box5620_2_gram5_leftRows.map Grid.ofRows
private theorem box5620_2_gram5_left_eq : splitChild? row5620Orientation.signs box5620_2_gram5_run0 0 0 3 9 (-167623954161325) false = box5620_2_gram5_left := by decide +kernel

private def box5620_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram5_run0 0 0 3 9 (-167623954161325) true).map Grid.toRows)
private def box5620_2_gram5_right : Option (Grid 12) := box5620_2_gram5_rightRows.map Grid.ofRows
private theorem box5620_2_gram5_right_eq : splitChild? row5620Orientation.signs box5620_2_gram5_run0 0 0 3 9 (-167623954161325) true = box5620_2_gram5_right := by decide +kernel

private def box5620_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram5_left.bind (run row5620Orientation.signs 3 0x726376939063))).map Grid.toRows)
private def box5620_2_gram6_run0 : Option (Grid 12) := box5620_2_gram6_run0Rows.map Grid.ofRows
private theorem box5620_2_gram6_run0_eq : (box5620_2_gram5_left.bind (run row5620Orientation.signs 3 0x726376939063)) = box5620_2_gram6_run0 := by decide +kernel

private theorem box5620_2_gram6_run : box5620_2_gram5_left.bind (run row5620Orientation.signs 3 0x726376939063) = box5620_2_gram6_run0 :=
  box5620_2_gram6_run0_eq

private def box5620_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram6_run0 0 0 7 9 (-181253358242384) false).map Grid.toRows)
private def box5620_2_gram6_left : Option (Grid 12) := box5620_2_gram6_leftRows.map Grid.ofRows
private theorem box5620_2_gram6_left_eq : splitChild? row5620Orientation.signs box5620_2_gram6_run0 0 0 7 9 (-181253358242384) false = box5620_2_gram6_left := by decide +kernel

private def box5620_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram6_run0 0 0 7 9 (-181253358242384) true).map Grid.toRows)
private def box5620_2_gram6_right : Option (Grid 12) := box5620_2_gram6_rightRows.map Grid.ofRows
private theorem box5620_2_gram6_right_eq : splitChild? row5620Orientation.signs box5620_2_gram6_run0 0 0 7 9 (-181253358242384) true = box5620_2_gram6_right := by decide +kernel

private def box5620_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram6_left.bind (run row5620Orientation.signs 3 0xa063a697a397))).map Grid.toRows)
private def box5620_2_gram7_run0 : Option (Grid 12) := box5620_2_gram7_run0Rows.map Grid.ofRows
private theorem box5620_2_gram7_run0_eq : (box5620_2_gram6_left.bind (run row5620Orientation.signs 3 0xa063a697a397)) = box5620_2_gram7_run0 := by decide +kernel

private theorem box5620_2_gram7_run : box5620_2_gram6_left.bind (run row5620Orientation.signs 3 0xa063a697a397) = box5620_2_gram7_run0 :=
  box5620_2_gram7_run0_eq

private def box5620_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram7_run0 0 0 1 9 (38043311262737) false).map Grid.toRows)
private def box5620_2_gram7_left : Option (Grid 12) := box5620_2_gram7_leftRows.map Grid.ofRows
private theorem box5620_2_gram7_left_eq : splitChild? row5620Orientation.signs box5620_2_gram7_run0 0 0 1 9 (38043311262737) false = box5620_2_gram7_left := by decide +kernel

private def box5620_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram7_run0 0 0 1 9 (38043311262737) true).map Grid.toRows)
private def box5620_2_gram7_right : Option (Grid 12) := box5620_2_gram7_rightRows.map Grid.ofRows
private theorem box5620_2_gram7_right_eq : splitChild? row5620Orientation.signs box5620_2_gram7_run0 0 0 1 9 (38043311262737) true = box5620_2_gram7_right := by decide +kernel

private def box5620_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram7_left.bind (run row5620Orientation.signs 6 0x972072a990a7a09292619031))).map Grid.toRows)
private def box5620_2_gram8_run0 : Option (Grid 12) := box5620_2_gram8_run0Rows.map Grid.ofRows
private theorem box5620_2_gram8_run0_eq : (box5620_2_gram7_left.bind (run row5620Orientation.signs 6 0x972072a990a7a09292619031)) = box5620_2_gram8_run0 := by decide +kernel

private theorem box5620_2_gram8_run : box5620_2_gram7_left.bind (run row5620Orientation.signs 6 0x972072a990a7a09292619031) = box5620_2_gram8_run0 :=
  box5620_2_gram8_run0_eq

def box5620_2_gram8 : Tree 12 := .close 6 0x972072a990a7a09292619031
private theorem box5620_2_gram8_checked : box5620_2_gram8.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box5620_2_gram8_run (by decide +kernel)

private def box5620_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram7_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_2_gram9_run0 : Option (Grid 12) := box5620_2_gram9_run0Rows.map Grid.ofRows
private theorem box5620_2_gram9_run0_eq : (box5620_2_gram7_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_2_gram9_run0 := by decide +kernel

private theorem box5620_2_gram9_run : box5620_2_gram7_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_2_gram9_run0 :=
  box5620_2_gram9_run0_eq

def box5620_2_gram9 : Tree 12 := .close 1 0x9031
private theorem box5620_2_gram9_checked : box5620_2_gram9.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram9_run (by decide +kernel)

def box5620_2_gram7 : Tree 12 := .split 3 0xa063a697a397 1 9 (38043311262737) box5620_2_gram8 box5620_2_gram9
private theorem box5620_2_gram7_checked : box5620_2_gram7.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box5620_2_gram7_run box5620_2_gram7_left_eq box5620_2_gram7_right_eq box5620_2_gram8_checked box5620_2_gram9_checked

private def box5620_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram6_right.bind (run row5620Orientation.signs 2 0xa063a697))).map Grid.toRows)
private def box5620_2_gram10_run0 : Option (Grid 12) := box5620_2_gram10_run0Rows.map Grid.ofRows
private theorem box5620_2_gram10_run0_eq : (box5620_2_gram6_right.bind (run row5620Orientation.signs 2 0xa063a697)) = box5620_2_gram10_run0 := by decide +kernel

private theorem box5620_2_gram10_run : box5620_2_gram6_right.bind (run row5620Orientation.signs 2 0xa063a697) = box5620_2_gram10_run0 :=
  box5620_2_gram10_run0_eq

private def box5620_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram10_run0 0 0 1 9 (38043311262737) false).map Grid.toRows)
private def box5620_2_gram10_left : Option (Grid 12) := box5620_2_gram10_leftRows.map Grid.ofRows
private theorem box5620_2_gram10_left_eq : splitChild? row5620Orientation.signs box5620_2_gram10_run0 0 0 1 9 (38043311262737) false = box5620_2_gram10_left := by decide +kernel

private def box5620_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram10_run0 0 0 1 9 (38043311262737) true).map Grid.toRows)
private def box5620_2_gram10_right : Option (Grid 12) := box5620_2_gram10_rightRows.map Grid.ofRows
private theorem box5620_2_gram10_right_eq : splitChild? row5620Orientation.signs box5620_2_gram10_run0 0 0 1 9 (38043311262737) true = box5620_2_gram10_right := by decide +kernel

private def box5620_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram10_left.bind (run row5620Orientation.signs 6 0x972072a990a7a09292619031))).map Grid.toRows)
private def box5620_2_gram11_run0 : Option (Grid 12) := box5620_2_gram11_run0Rows.map Grid.ofRows
private theorem box5620_2_gram11_run0_eq : (box5620_2_gram10_left.bind (run row5620Orientation.signs 6 0x972072a990a7a09292619031)) = box5620_2_gram11_run0 := by decide +kernel

private theorem box5620_2_gram11_run : box5620_2_gram10_left.bind (run row5620Orientation.signs 6 0x972072a990a7a09292619031) = box5620_2_gram11_run0 :=
  box5620_2_gram11_run0_eq

def box5620_2_gram11 : Tree 12 := .close 6 0x972072a990a7a09292619031
private theorem box5620_2_gram11_checked : box5620_2_gram11.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box5620_2_gram11_run (by decide +kernel)

private def box5620_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram10_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_2_gram12_run0 : Option (Grid 12) := box5620_2_gram12_run0Rows.map Grid.ofRows
private theorem box5620_2_gram12_run0_eq : (box5620_2_gram10_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_2_gram12_run0 := by decide +kernel

private theorem box5620_2_gram12_run : box5620_2_gram10_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_2_gram12_run0 :=
  box5620_2_gram12_run0_eq

def box5620_2_gram12 : Tree 12 := .close 1 0x9031
private theorem box5620_2_gram12_checked : box5620_2_gram12.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram12_run (by decide +kernel)

def box5620_2_gram10 : Tree 12 := .split 2 0xa063a697 1 9 (38043311262737) box5620_2_gram11 box5620_2_gram12
private theorem box5620_2_gram10_checked : box5620_2_gram10.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box5620_2_gram10_run box5620_2_gram10_left_eq box5620_2_gram10_right_eq box5620_2_gram11_checked box5620_2_gram12_checked

def box5620_2_gram6 : Tree 12 := .split 3 0x726376939063 7 9 (-181253358242384) box5620_2_gram7 box5620_2_gram10
private theorem box5620_2_gram6_checked : box5620_2_gram6.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box5620_2_gram6_run box5620_2_gram6_left_eq box5620_2_gram6_right_eq box5620_2_gram7_checked box5620_2_gram10_checked

private def box5620_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram5_right.bind (run row5620Orientation.signs 8 0x72937263a0634290a397a69376939063))).map Grid.toRows)
private def box5620_2_gram13_run0 : Option (Grid 12) := box5620_2_gram13_run0Rows.map Grid.ofRows
private theorem box5620_2_gram13_run0_eq : (box5620_2_gram5_right.bind (run row5620Orientation.signs 8 0x72937263a0634290a397a69376939063)) = box5620_2_gram13_run0 := by decide +kernel

private theorem box5620_2_gram13_run : box5620_2_gram5_right.bind (run row5620Orientation.signs 8 0x72937263a0634290a397a69376939063) = box5620_2_gram13_run0 :=
  box5620_2_gram13_run0_eq

private def box5620_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram13_run0 0 0 7 9 (-181253358242384) false).map Grid.toRows)
private def box5620_2_gram13_left : Option (Grid 12) := box5620_2_gram13_leftRows.map Grid.ofRows
private theorem box5620_2_gram13_left_eq : splitChild? row5620Orientation.signs box5620_2_gram13_run0 0 0 7 9 (-181253358242384) false = box5620_2_gram13_left := by decide +kernel

private def box5620_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram13_run0 0 0 7 9 (-181253358242384) true).map Grid.toRows)
private def box5620_2_gram13_right : Option (Grid 12) := box5620_2_gram13_rightRows.map Grid.ofRows
private theorem box5620_2_gram13_right_eq : splitChild? row5620Orientation.signs box5620_2_gram13_run0 0 0 7 9 (-181253358242384) true = box5620_2_gram13_right := by decide +kernel

private def box5620_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram13_left.bind (run row5620Orientation.signs 8 0xa29772a9a29595a2a29772a9a29595a2a29772a9a29595a2a29772a9a29595a2a297a12072a9a295a06395a2a693a293a397))).map Grid.toRows)
private def box5620_2_gram14_run0 : Option (Grid 12) := box5620_2_gram14_run0Rows.map Grid.ofRows
private theorem box5620_2_gram14_run0_eq : (box5620_2_gram13_left.bind (run row5620Orientation.signs 8 0xa29772a9a29595a2a29772a9a29595a2a29772a9a29595a2a29772a9a29595a2a297a12072a9a295a06395a2a693a293a397)) = box5620_2_gram14_run0 := by decide +kernel

private def box5620_2_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram14_run0.bind (run row5620Orientation.signs 8 0xa29772a9a29595a2a29772a9a29595a2a29772a9a29595a2a29772a9a29595a2a297))).map Grid.toRows)
private def box5620_2_gram14_run8 : Option (Grid 12) := box5620_2_gram14_run8Rows.map Grid.ofRows
private theorem box5620_2_gram14_run8_eq : (box5620_2_gram14_run0.bind (run row5620Orientation.signs 8 0xa29772a9a29595a2a29772a9a29595a2a29772a9a29595a2a29772a9a29595a2a297)) = box5620_2_gram14_run8 := by decide +kernel

private def box5620_2_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram14_run8.bind (run row5620Orientation.signs 8 0xa29772a9a29595a2a29772a9a29595a2a297))).map Grid.toRows)
private def box5620_2_gram14_run16 : Option (Grid 12) := box5620_2_gram14_run16Rows.map Grid.ofRows
private theorem box5620_2_gram14_run16_eq : (box5620_2_gram14_run8.bind (run row5620Orientation.signs 8 0xa29772a9a29595a2a29772a9a29595a2a297)) = box5620_2_gram14_run16 := by decide +kernel

private def box5620_2_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram14_run16.bind (run row5620Orientation.signs 1 0xa297))).map Grid.toRows)
private def box5620_2_gram14_run24 : Option (Grid 12) := box5620_2_gram14_run24Rows.map Grid.ofRows
private theorem box5620_2_gram14_run24_eq : (box5620_2_gram14_run16.bind (run row5620Orientation.signs 1 0xa297)) = box5620_2_gram14_run24 := by decide +kernel

private theorem box5620_2_gram14_run : box5620_2_gram13_left.bind (run row5620Orientation.signs 25 0xa29772a9a29595a2a29772a9a29595a2a29772a9a29595a2a29772a9a29595a2a297a12072a9a295a06395a2a693a293a397) = box5620_2_gram14_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0xa29772a9a29595a2a29772a9a29595a2a29772a9a29595a2a29772a9a29595a2a297a12072a9a295a06395a2a693a293a397 box5620_2_gram14_run0_eq (run_from_eq row5620Orientation.signs 8 9 0xa29772a9a29595a2a29772a9a29595a2a29772a9a29595a2a29772a9a29595a2a297 box5620_2_gram14_run8_eq (run_from_eq row5620Orientation.signs 8 1 0xa29772a9a29595a2a29772a9a29595a2a297 box5620_2_gram14_run16_eq (box5620_2_gram14_run24_eq)))

private def box5620_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram14_run24 0 0 1 9 (38043311262737) false).map Grid.toRows)
private def box5620_2_gram14_left : Option (Grid 12) := box5620_2_gram14_leftRows.map Grid.ofRows
private theorem box5620_2_gram14_left_eq : splitChild? row5620Orientation.signs box5620_2_gram14_run24 0 0 1 9 (38043311262737) false = box5620_2_gram14_left := by decide +kernel

private def box5620_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram14_run24 0 0 1 9 (38043311262737) true).map Grid.toRows)
private def box5620_2_gram14_right : Option (Grid 12) := box5620_2_gram14_rightRows.map Grid.ofRows
private theorem box5620_2_gram14_right_eq : splitChild? row5620Orientation.signs box5620_2_gram14_run24 0 0 1 9 (38043311262737) true = box5620_2_gram14_right := by decide +kernel

private def box5620_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram14_left.bind (run row5620Orientation.signs 8 0x321032a921a9a194a492a13242919261))).map Grid.toRows)
private def box5620_2_gram15_run0 : Option (Grid 12) := box5620_2_gram15_run0Rows.map Grid.ofRows
private theorem box5620_2_gram15_run0_eq : (box5620_2_gram14_left.bind (run row5620Orientation.signs 8 0x321032a921a9a194a492a13242919261)) = box5620_2_gram15_run0 := by decide +kernel

private theorem box5620_2_gram15_run : box5620_2_gram14_left.bind (run row5620Orientation.signs 8 0x321032a921a9a194a492a13242919261) = box5620_2_gram15_run0 :=
  box5620_2_gram15_run0_eq

def box5620_2_gram15 : Tree 12 := .close 8 0x321032a921a9a194a492a13242919261
private theorem box5620_2_gram15_checked : box5620_2_gram15.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box5620_2_gram15_run (by decide +kernel)

private def box5620_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram14_right.bind (run row5620Orientation.signs 8 0x71939372713292612130321072a93297a295729395a27192937292612130a2973297a295729395a2937272a9a297a29595a29261))).map Grid.toRows)
private def box5620_2_gram16_run0 : Option (Grid 12) := box5620_2_gram16_run0Rows.map Grid.ofRows
private theorem box5620_2_gram16_run0_eq : (box5620_2_gram14_right.bind (run row5620Orientation.signs 8 0x71939372713292612130321072a93297a295729395a27192937292612130a2973297a295729395a2937272a9a297a29595a29261)) = box5620_2_gram16_run0 := by decide +kernel

private def box5620_2_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram16_run0.bind (run row5620Orientation.signs 8 0x71939372713292612130321072a93297a295729395a27192937292612130a2973297a295))).map Grid.toRows)
private def box5620_2_gram16_run8 : Option (Grid 12) := box5620_2_gram16_run8Rows.map Grid.ofRows
private theorem box5620_2_gram16_run8_eq : (box5620_2_gram16_run0.bind (run row5620Orientation.signs 8 0x71939372713292612130321072a93297a295729395a27192937292612130a2973297a295)) = box5620_2_gram16_run8 := by decide +kernel

private def box5620_2_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram16_run8.bind (run row5620Orientation.signs 8 0x71939372713292612130321072a93297a2957293))).map Grid.toRows)
private def box5620_2_gram16_run16 : Option (Grid 12) := box5620_2_gram16_run16Rows.map Grid.ofRows
private theorem box5620_2_gram16_run16_eq : (box5620_2_gram16_run8.bind (run row5620Orientation.signs 8 0x71939372713292612130321072a93297a2957293)) = box5620_2_gram16_run16 := by decide +kernel

private def box5620_2_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram16_run16.bind (run row5620Orientation.signs 2 0x71939372))).map Grid.toRows)
private def box5620_2_gram16_run24 : Option (Grid 12) := box5620_2_gram16_run24Rows.map Grid.ofRows
private theorem box5620_2_gram16_run24_eq : (box5620_2_gram16_run16.bind (run row5620Orientation.signs 2 0x71939372)) = box5620_2_gram16_run24 := by decide +kernel

private theorem box5620_2_gram16_run : box5620_2_gram14_right.bind (run row5620Orientation.signs 26 0x71939372713292612130321072a93297a295729395a27192937292612130a2973297a295729395a2937272a9a297a29595a29261) = box5620_2_gram16_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0x71939372713292612130321072a93297a295729395a27192937292612130a2973297a295729395a2937272a9a297a29595a29261 box5620_2_gram16_run0_eq (run_from_eq row5620Orientation.signs 8 10 0x71939372713292612130321072a93297a295729395a27192937292612130a2973297a295 box5620_2_gram16_run8_eq (run_from_eq row5620Orientation.signs 8 2 0x71939372713292612130321072a93297a2957293 box5620_2_gram16_run16_eq (box5620_2_gram16_run24_eq)))

def box5620_2_gram16 : Tree 12 := .close 26 0x71939372713292612130321072a93297a295729395a27192937292612130a2973297a295729395a2937272a9a297a29595a29261
private theorem box5620_2_gram16_checked : box5620_2_gram16.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram16_run (by decide +kernel)

def box5620_2_gram14 : Tree 12 := .split 25 0xa29772a9a29595a2a29772a9a29595a2a29772a9a29595a2a29772a9a29595a2a297a12072a9a295a06395a2a693a293a397 1 9 (38043311262737) box5620_2_gram15 box5620_2_gram16
private theorem box5620_2_gram14_checked : box5620_2_gram14.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box5620_2_gram14_run box5620_2_gram14_left_eq box5620_2_gram14_right_eq box5620_2_gram15_checked box5620_2_gram16_checked

private def box5620_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram13_right.bind (run row5620Orientation.signs 8 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297a295729395a29261213072a9a2973297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2a12072a9a297a29595a272a9a29595a2a297a29595a272a9a29595a2a397a297a0977293))).map Grid.toRows)
private def box5620_2_gram17_run0 : Option (Grid 12) := box5620_2_gram17_run0Rows.map Grid.ofRows
private theorem box5620_2_gram17_run0_eq : (box5620_2_gram13_right.bind (run row5620Orientation.signs 8 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297a295729395a29261213072a9a2973297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2a12072a9a297a29595a272a9a29595a2a297a29595a272a9a29595a2a397a297a0977293)) = box5620_2_gram17_run0 := by decide +kernel

private def box5620_2_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram17_run0.bind (run row5620Orientation.signs 8 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297a295729395a29261213072a9a2973297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2a12072a9a297a29595a272a9a29595a2a297a295))).map Grid.toRows)
private def box5620_2_gram17_run8 : Option (Grid 12) := box5620_2_gram17_run8Rows.map Grid.ofRows
private theorem box5620_2_gram17_run8_eq : (box5620_2_gram17_run0.bind (run row5620Orientation.signs 8 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297a295729395a29261213072a9a2973297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2a12072a9a297a29595a272a9a29595a2a297a295)) = box5620_2_gram17_run8 := by decide +kernel

private def box5620_2_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram17_run8.bind (run row5620Orientation.signs 8 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297a295729395a29261213072a9a2973297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2a12072a9))).map Grid.toRows)
private def box5620_2_gram17_run16 : Option (Grid 12) := box5620_2_gram17_run16Rows.map Grid.ofRows
private theorem box5620_2_gram17_run16_eq : (box5620_2_gram17_run8.bind (run row5620Orientation.signs 8 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297a295729395a29261213072a9a2973297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2a12072a9)) = box5620_2_gram17_run16 := by decide +kernel

private def box5620_2_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram17_run16.bind (run row5620Orientation.signs 8 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297a295729395a29261213072a9a2973297a29595a272a9a297a29595a272a9a297))).map Grid.toRows)
private def box5620_2_gram17_run24 : Option (Grid 12) := box5620_2_gram17_run24Rows.map Grid.ofRows
private theorem box5620_2_gram17_run24_eq : (box5620_2_gram17_run16.bind (run row5620Orientation.signs 8 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297a295729395a29261213072a9a2973297a29595a272a9a297a29595a272a9a297)) = box5620_2_gram17_run24 := by decide +kernel

private def box5620_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram17_run24.bind (run row5620Orientation.signs 8 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297a295729395a29261213072a9a2973297))).map Grid.toRows)
private def box5620_2_gram17_run32 : Option (Grid 12) := box5620_2_gram17_run32Rows.map Grid.ofRows
private theorem box5620_2_gram17_run32_eq : (box5620_2_gram17_run24.bind (run row5620Orientation.signs 8 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297a295729395a29261213072a9a2973297)) = box5620_2_gram17_run32 := by decide +kernel

private def box5620_2_gram17_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram17_run32.bind (run row5620Orientation.signs 8 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297))).map Grid.toRows)
private def box5620_2_gram17_run40 : Option (Grid 12) := box5620_2_gram17_run40Rows.map Grid.ofRows
private theorem box5620_2_gram17_run40_eq : (box5620_2_gram17_run32.bind (run row5620Orientation.signs 8 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297)) = box5620_2_gram17_run40 := by decide +kernel

private def box5620_2_gram17_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram17_run40.bind (run row5620Orientation.signs 8 0xa2973297a295729395a292612130321072a9a2973297a295))).map Grid.toRows)
private def box5620_2_gram17_run48 : Option (Grid 12) := box5620_2_gram17_run48Rows.map Grid.ofRows
private theorem box5620_2_gram17_run48_eq : (box5620_2_gram17_run40.bind (run row5620Orientation.signs 8 0xa2973297a295729395a292612130321072a9a2973297a295)) = box5620_2_gram17_run48 := by decide +kernel

private def box5620_2_gram17_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram17_run48.bind (run row5620Orientation.signs 4 0xa2973297a2957293))).map Grid.toRows)
private def box5620_2_gram17_run56 : Option (Grid 12) := box5620_2_gram17_run56Rows.map Grid.ofRows
private theorem box5620_2_gram17_run56_eq : (box5620_2_gram17_run48.bind (run row5620Orientation.signs 4 0xa2973297a2957293)) = box5620_2_gram17_run56 := by decide +kernel

private theorem box5620_2_gram17_run : box5620_2_gram13_right.bind (run row5620Orientation.signs 60 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297a295729395a29261213072a9a2973297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2a12072a9a297a29595a272a9a29595a2a297a29595a272a9a29595a2a397a297a0977293) = box5620_2_gram17_run56 :=
  run_from_eq row5620Orientation.signs 8 52 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297a295729395a29261213072a9a2973297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2a12072a9a297a29595a272a9a29595a2a297a29595a272a9a29595a2a397a297a0977293 box5620_2_gram17_run0_eq (run_from_eq row5620Orientation.signs 8 44 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297a295729395a29261213072a9a2973297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2a12072a9a297a29595a272a9a29595a2a297a295 box5620_2_gram17_run8_eq (run_from_eq row5620Orientation.signs 8 36 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297a295729395a29261213072a9a2973297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2a12072a9 box5620_2_gram17_run16_eq (run_from_eq row5620Orientation.signs 8 28 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297a295729395a29261213072a9a2973297a29595a272a9a297a29595a272a9a297 box5620_2_gram17_run24_eq (run_from_eq row5620Orientation.signs 8 20 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297a295729395a29261213072a9a2973297 box5620_2_gram17_run32_eq (run_from_eq row5620Orientation.signs 8 12 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297 box5620_2_gram17_run40_eq (run_from_eq row5620Orientation.signs 8 4 0xa2973297a295729395a292612130321072a9a2973297a295 box5620_2_gram17_run48_eq (box5620_2_gram17_run56_eq)))))))

private def box5620_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram17_run56 0 0 1 9 (38043311262737) false).map Grid.toRows)
private def box5620_2_gram17_left : Option (Grid 12) := box5620_2_gram17_leftRows.map Grid.ofRows
private theorem box5620_2_gram17_left_eq : splitChild? row5620Orientation.signs box5620_2_gram17_run56 0 0 1 9 (38043311262737) false = box5620_2_gram17_left := by decide +kernel

private def box5620_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram17_run56 0 0 1 9 (38043311262737) true).map Grid.toRows)
private def box5620_2_gram17_right : Option (Grid 12) := box5620_2_gram17_rightRows.map Grid.ofRows
private theorem box5620_2_gram17_right_eq : splitChild? row5620Orientation.signs box5620_2_gram17_run56 0 0 1 9 (38043311262737) true = box5620_2_gram17_right := by decide +kernel

private def box5620_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram17_left.bind (run row5620Orientation.signs 7 0x21a9a194a192a132926121303210))).map Grid.toRows)
private def box5620_2_gram18_run0 : Option (Grid 12) := box5620_2_gram18_run0Rows.map Grid.ofRows
private theorem box5620_2_gram18_run0_eq : (box5620_2_gram17_left.bind (run row5620Orientation.signs 7 0x21a9a194a192a132926121303210)) = box5620_2_gram18_run0 := by decide +kernel

private theorem box5620_2_gram18_run : box5620_2_gram17_left.bind (run row5620Orientation.signs 7 0x21a9a194a192a132926121303210) = box5620_2_gram18_run0 :=
  box5620_2_gram18_run0_eq

def box5620_2_gram18 : Tree 12 := .close 7 0x21a9a194a192a132926121303210
private theorem box5620_2_gram18_checked : box5620_2_gram18.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box5620_2_gram18_run (by decide +kernel)

private def box5620_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram17_right.bind (run row5620Orientation.signs 8 0x92a5a2939273937295215120321072a951a9a29595a25062a1326032926121303210))).map Grid.toRows)
private def box5620_2_gram19_run0 : Option (Grid 12) := box5620_2_gram19_run0Rows.map Grid.ofRows
private theorem box5620_2_gram19_run0_eq : (box5620_2_gram17_right.bind (run row5620Orientation.signs 8 0x92a5a2939273937295215120321072a951a9a29595a25062a1326032926121303210)) = box5620_2_gram19_run0 := by decide +kernel

private def box5620_2_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram19_run0.bind (run row5620Orientation.signs 8 0x92a5a2939273937295215120321072a951a9))).map Grid.toRows)
private def box5620_2_gram19_run8 : Option (Grid 12) := box5620_2_gram19_run8Rows.map Grid.ofRows
private theorem box5620_2_gram19_run8_eq : (box5620_2_gram19_run0.bind (run row5620Orientation.signs 8 0x92a5a2939273937295215120321072a951a9)) = box5620_2_gram19_run8 := by decide +kernel

private def box5620_2_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram19_run8.bind (run row5620Orientation.signs 1 0x92a5))).map Grid.toRows)
private def box5620_2_gram19_run16 : Option (Grid 12) := box5620_2_gram19_run16Rows.map Grid.ofRows
private theorem box5620_2_gram19_run16_eq : (box5620_2_gram19_run8.bind (run row5620Orientation.signs 1 0x92a5)) = box5620_2_gram19_run16 := by decide +kernel

private theorem box5620_2_gram19_run : box5620_2_gram17_right.bind (run row5620Orientation.signs 17 0x92a5a2939273937295215120321072a951a9a29595a25062a1326032926121303210) = box5620_2_gram19_run16 :=
  run_from_eq row5620Orientation.signs 8 9 0x92a5a2939273937295215120321072a951a9a29595a25062a1326032926121303210 box5620_2_gram19_run0_eq (run_from_eq row5620Orientation.signs 8 1 0x92a5a2939273937295215120321072a951a9 box5620_2_gram19_run8_eq (box5620_2_gram19_run16_eq))

def box5620_2_gram19 : Tree 12 := .close 17 0x92a5a2939273937295215120321072a951a9a29595a25062a1326032926121303210
private theorem box5620_2_gram19_checked : box5620_2_gram19.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram19_run (by decide +kernel)

def box5620_2_gram17 : Tree 12 := .split 60 0xa2973297a295729395a292612130321072a9a2973297a295729395a292612130321072a9a2973297a295729395a29261213072a9a2973297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2a12072a9a297a29595a272a9a29595a2a297a29595a272a9a29595a2a397a297a0977293 1 9 (38043311262737) box5620_2_gram18 box5620_2_gram19
private theorem box5620_2_gram17_checked : box5620_2_gram17.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box5620_2_gram17_run box5620_2_gram17_left_eq box5620_2_gram17_right_eq box5620_2_gram18_checked box5620_2_gram19_checked

def box5620_2_gram13 : Tree 12 := .split 8 0x72937263a0634290a397a69376939063 7 9 (-181253358242384) box5620_2_gram14 box5620_2_gram17
private theorem box5620_2_gram13_checked : box5620_2_gram13.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box5620_2_gram13_run box5620_2_gram13_left_eq box5620_2_gram13_right_eq box5620_2_gram14_checked box5620_2_gram17_checked

def box5620_2_gram5 : Tree 12 := .split 4 0x403172a943919261 3 9 (-167623954161325) box5620_2_gram6 box5620_2_gram13
private theorem box5620_2_gram5_checked : box5620_2_gram5.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box5620_2_gram5_run box5620_2_gram5_left_eq box5620_2_gram5_right_eq box5620_2_gram6_checked box5620_2_gram13_checked

private def box5620_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram4_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194))).map Grid.toRows)
private def box5620_2_gram20_run0 : Option (Grid 12) := box5620_2_gram20_run0Rows.map Grid.ofRows
private theorem box5620_2_gram20_run0_eq : (box5620_2_gram4_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194)) = box5620_2_gram20_run0 := by decide +kernel

private theorem box5620_2_gram20_run : box5620_2_gram4_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194) = box5620_2_gram20_run0 :=
  box5620_2_gram20_run0_eq

def box5620_2_gram20 : Tree 12 := .close 6 0x312021868194829198218194
private theorem box5620_2_gram20_checked : box5620_2_gram20.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram20_run (by decide +kernel)

def box5620_2_gram4 : Tree 12 := .split 1 0xa397 1 9 (60333092601589) box5620_2_gram5 box5620_2_gram20
private theorem box5620_2_gram4_checked : box5620_2_gram4.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box5620_2_gram4_run box5620_2_gram4_left_eq box5620_2_gram4_right_eq box5620_2_gram5_checked box5620_2_gram20_checked

private def box5620_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram3_right.bind (run row5620Orientation.signs 2 0x72637693))).map Grid.toRows)
private def box5620_2_gram21_run0 : Option (Grid 12) := box5620_2_gram21_run0Rows.map Grid.ofRows
private theorem box5620_2_gram21_run0_eq : (box5620_2_gram3_right.bind (run row5620Orientation.signs 2 0x72637693)) = box5620_2_gram21_run0 := by decide +kernel

private theorem box5620_2_gram21_run : box5620_2_gram3_right.bind (run row5620Orientation.signs 2 0x72637693) = box5620_2_gram21_run0 :=
  box5620_2_gram21_run0_eq

private def box5620_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram21_run0 0 0 1 9 (60333092601589) false).map Grid.toRows)
private def box5620_2_gram21_left : Option (Grid 12) := box5620_2_gram21_leftRows.map Grid.ofRows
private theorem box5620_2_gram21_left_eq : splitChild? row5620Orientation.signs box5620_2_gram21_run0 0 0 1 9 (60333092601589) false = box5620_2_gram21_left := by decide +kernel

private def box5620_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram21_run0 0 0 1 9 (60333092601589) true).map Grid.toRows)
private def box5620_2_gram21_right : Option (Grid 12) := box5620_2_gram21_rightRows.map Grid.ofRows
private theorem box5620_2_gram21_right_eq : splitChild? row5620Orientation.signs box5620_2_gram21_run0 0 0 1 9 (60333092601589) true = box5620_2_gram21_right := by decide +kernel

private def box5620_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram21_left.bind (run row5620Orientation.signs 1 0x9261))).map Grid.toRows)
private def box5620_2_gram22_run0 : Option (Grid 12) := box5620_2_gram22_run0Rows.map Grid.ofRows
private theorem box5620_2_gram22_run0_eq : (box5620_2_gram21_left.bind (run row5620Orientation.signs 1 0x9261)) = box5620_2_gram22_run0 := by decide +kernel

private theorem box5620_2_gram22_run : box5620_2_gram21_left.bind (run row5620Orientation.signs 1 0x9261) = box5620_2_gram22_run0 :=
  box5620_2_gram22_run0_eq

private def box5620_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram22_run0 0 0 3 9 (-167623954161325) false).map Grid.toRows)
private def box5620_2_gram22_left : Option (Grid 12) := box5620_2_gram22_leftRows.map Grid.ofRows
private theorem box5620_2_gram22_left_eq : splitChild? row5620Orientation.signs box5620_2_gram22_run0 0 0 3 9 (-167623954161325) false = box5620_2_gram22_left := by decide +kernel

private def box5620_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram22_run0 0 0 3 9 (-167623954161325) true).map Grid.toRows)
private def box5620_2_gram22_right : Option (Grid 12) := box5620_2_gram22_rightRows.map Grid.ofRows
private theorem box5620_2_gram22_right_eq : splitChild? row5620Orientation.signs box5620_2_gram22_run0 0 0 3 9 (-167623954161325) true = box5620_2_gram22_right := by decide +kernel

private def box5620_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram22_left.bind (run row5620Orientation.signs 8 0x72a9a29595a2a29772a9a29595a2a297729072a99261903191737163a063a697a39776939063))).map Grid.toRows)
private def box5620_2_gram23_run0 : Option (Grid 12) := box5620_2_gram23_run0Rows.map Grid.ofRows
private theorem box5620_2_gram23_run0_eq : (box5620_2_gram22_left.bind (run row5620Orientation.signs 8 0x72a9a29595a2a29772a9a29595a2a297729072a99261903191737163a063a697a39776939063)) = box5620_2_gram23_run0 := by decide +kernel

private def box5620_2_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram23_run0.bind (run row5620Orientation.signs 8 0x72a9a29595a2a29772a9a29595a2a297729072a99261))).map Grid.toRows)
private def box5620_2_gram23_run8 : Option (Grid 12) := box5620_2_gram23_run8Rows.map Grid.ofRows
private theorem box5620_2_gram23_run8_eq : (box5620_2_gram23_run0.bind (run row5620Orientation.signs 8 0x72a9a29595a2a29772a9a29595a2a297729072a99261)) = box5620_2_gram23_run8 := by decide +kernel

private def box5620_2_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram23_run8.bind (run row5620Orientation.signs 3 0x72a9a29595a2))).map Grid.toRows)
private def box5620_2_gram23_run16 : Option (Grid 12) := box5620_2_gram23_run16Rows.map Grid.ofRows
private theorem box5620_2_gram23_run16_eq : (box5620_2_gram23_run8.bind (run row5620Orientation.signs 3 0x72a9a29595a2)) = box5620_2_gram23_run16 := by decide +kernel

private theorem box5620_2_gram23_run : box5620_2_gram22_left.bind (run row5620Orientation.signs 19 0x72a9a29595a2a29772a9a29595a2a297729072a99261903191737163a063a697a39776939063) = box5620_2_gram23_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x72a9a29595a2a29772a9a29595a2a297729072a99261903191737163a063a697a39776939063 box5620_2_gram23_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x72a9a29595a2a29772a9a29595a2a297729072a99261 box5620_2_gram23_run8_eq (box5620_2_gram23_run16_eq))

private def box5620_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram23_run16 0 0 7 9 (-133967693008528) false).map Grid.toRows)
private def box5620_2_gram23_left : Option (Grid 12) := box5620_2_gram23_leftRows.map Grid.ofRows
private theorem box5620_2_gram23_left_eq : splitChild? row5620Orientation.signs box5620_2_gram23_run16 0 0 7 9 (-133967693008528) false = box5620_2_gram23_left := by decide +kernel

private def box5620_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram23_run16 0 0 7 9 (-133967693008528) true).map Grid.toRows)
private def box5620_2_gram23_right : Option (Grid 12) := box5620_2_gram23_rightRows.map Grid.ofRows
private theorem box5620_2_gram23_right_eq : splitChild? row5620Orientation.signs box5620_2_gram23_run16 0 0 7 9 (-133967693008528) true = box5620_2_gram23_right := by decide +kernel

private def box5620_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram23_left.bind (run row5620Orientation.signs 8 0x90a790a550a2a0927092a072a291926190317290a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a2))).map Grid.toRows)
private def box5620_2_gram24_run0 : Option (Grid 12) := box5620_2_gram24_run0Rows.map Grid.ofRows
private theorem box5620_2_gram24_run0_eq : (box5620_2_gram23_left.bind (run row5620Orientation.signs 8 0x90a790a550a2a0927092a072a291926190317290a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a2)) = box5620_2_gram24_run0 := by decide +kernel

private def box5620_2_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram24_run0.bind (run row5620Orientation.signs 8 0x90a790a550a2a0927092a072a291926190317290a1902190a12072a9a097a295917395a27192a092))).map Grid.toRows)
private def box5620_2_gram24_run8 : Option (Grid 12) := box5620_2_gram24_run8Rows.map Grid.ofRows
private theorem box5620_2_gram24_run8_eq : (box5620_2_gram24_run0.bind (run row5620Orientation.signs 8 0x90a790a550a2a0927092a072a291926190317290a1902190a12072a9a097a295917395a27192a092)) = box5620_2_gram24_run8 := by decide +kernel

private def box5620_2_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram24_run8.bind (run row5620Orientation.signs 8 0x90a790a550a2a0927092a072a291926190317290a1902190))).map Grid.toRows)
private def box5620_2_gram24_run16 : Option (Grid 12) := box5620_2_gram24_run16Rows.map Grid.ofRows
private theorem box5620_2_gram24_run16_eq : (box5620_2_gram24_run8.bind (run row5620Orientation.signs 8 0x90a790a550a2a0927092a072a291926190317290a1902190)) = box5620_2_gram24_run16 := by decide +kernel

private def box5620_2_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram24_run16.bind (run row5620Orientation.signs 4 0x90a790a550a2a092))).map Grid.toRows)
private def box5620_2_gram24_run24 : Option (Grid 12) := box5620_2_gram24_run24Rows.map Grid.ofRows
private theorem box5620_2_gram24_run24_eq : (box5620_2_gram24_run16.bind (run row5620Orientation.signs 4 0x90a790a550a2a092)) = box5620_2_gram24_run24 := by decide +kernel

private theorem box5620_2_gram24_run : box5620_2_gram23_left.bind (run row5620Orientation.signs 28 0x90a790a550a2a0927092a072a291926190317290a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a2) = box5620_2_gram24_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x90a790a550a2a0927092a072a291926190317290a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a2 box5620_2_gram24_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x90a790a550a2a0927092a072a291926190317290a1902190a12072a9a097a295917395a27192a092 box5620_2_gram24_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x90a790a550a2a0927092a072a291926190317290a1902190 box5620_2_gram24_run16_eq (box5620_2_gram24_run24_eq)))

def box5620_2_gram24 : Tree 12 := .close 28 0x90a790a550a2a0927092a072a291926190317290a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a2
private theorem box5620_2_gram24_checked : box5620_2_gram24.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box5620_2_gram24_run (by decide +kernel)

private def box5620_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram23_right.bind (run row5620Orientation.signs 8 0x72a5759095a250a2a0927290a297a09790737290))).map Grid.toRows)
private def box5620_2_gram25_run0 : Option (Grid 12) := box5620_2_gram25_run0Rows.map Grid.ofRows
private theorem box5620_2_gram25_run0_eq : (box5620_2_gram23_right.bind (run row5620Orientation.signs 8 0x72a5759095a250a2a0927290a297a09790737290)) = box5620_2_gram25_run0 := by decide +kernel

private def box5620_2_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram25_run0.bind (run row5620Orientation.signs 2 0x72a57590))).map Grid.toRows)
private def box5620_2_gram25_run8 : Option (Grid 12) := box5620_2_gram25_run8Rows.map Grid.ofRows
private theorem box5620_2_gram25_run8_eq : (box5620_2_gram25_run0.bind (run row5620Orientation.signs 2 0x72a57590)) = box5620_2_gram25_run8 := by decide +kernel

private theorem box5620_2_gram25_run : box5620_2_gram23_right.bind (run row5620Orientation.signs 10 0x72a5759095a250a2a0927290a297a09790737290) = box5620_2_gram25_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x72a5759095a250a2a0927290a297a09790737290 box5620_2_gram25_run0_eq (box5620_2_gram25_run8_eq)

def box5620_2_gram25 : Tree 12 := .close 10 0x72a5759095a250a2a0927290a297a09790737290
private theorem box5620_2_gram25_checked : box5620_2_gram25.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram25_run (by decide +kernel)

def box5620_2_gram23 : Tree 12 := .split 19 0x72a9a29595a2a29772a9a29595a2a297729072a99261903191737163a063a697a39776939063 7 9 (-133967693008528) box5620_2_gram24 box5620_2_gram25
private theorem box5620_2_gram23_checked : box5620_2_gram23.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box5620_2_gram23_run box5620_2_gram23_left_eq box5620_2_gram23_right_eq box5620_2_gram24_checked box5620_2_gram25_checked

private def box5620_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram22_right.bind (run row5620Orientation.signs 8 0x82638396983282638396983282638396729390639832))).map Grid.toRows)
private def box5620_2_gram26_run0 : Option (Grid 12) := box5620_2_gram26_run0Rows.map Grid.ofRows
private theorem box5620_2_gram26_run0_eq : (box5620_2_gram22_right.bind (run row5620Orientation.signs 8 0x82638396983282638396983282638396729390639832)) = box5620_2_gram26_run0 := by decide +kernel

private def box5620_2_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram26_run0.bind (run row5620Orientation.signs 3 0x826383969832))).map Grid.toRows)
private def box5620_2_gram26_run8 : Option (Grid 12) := box5620_2_gram26_run8Rows.map Grid.ofRows
private theorem box5620_2_gram26_run8_eq : (box5620_2_gram26_run0.bind (run row5620Orientation.signs 3 0x826383969832)) = box5620_2_gram26_run8 := by decide +kernel

private theorem box5620_2_gram26_run : box5620_2_gram22_right.bind (run row5620Orientation.signs 11 0x82638396983282638396983282638396729390639832) = box5620_2_gram26_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x82638396983282638396983282638396729390639832 box5620_2_gram26_run0_eq (box5620_2_gram26_run8_eq)

private def box5620_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram26_run8 0 0 7 9 (-133967693008528) false).map Grid.toRows)
private def box5620_2_gram26_left : Option (Grid 12) := box5620_2_gram26_leftRows.map Grid.ofRows
private theorem box5620_2_gram26_left_eq : splitChild? row5620Orientation.signs box5620_2_gram26_run8 0 0 7 9 (-133967693008528) false = box5620_2_gram26_left := by decide +kernel

private def box5620_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram26_run8 0 0 7 9 (-133967693008528) true).map Grid.toRows)
private def box5620_2_gram26_right : Option (Grid 12) := box5620_2_gram26_rightRows.map Grid.ofRows
private theorem box5620_2_gram26_right_eq : splitChild? row5620Orientation.signs box5620_2_gram26_run8 0 0 7 9 (-133967693008528) true = box5620_2_gram26_right := by decide +kernel

private def box5620_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram26_left.bind (run row5620Orientation.signs 8 0x72a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a293a3979832))).map Grid.toRows)
private def box5620_2_gram27_run0 : Option (Grid 12) := box5620_2_gram27_run0Rows.map Grid.ofRows
private theorem box5620_2_gram27_run0_eq : (box5620_2_gram26_left.bind (run row5620Orientation.signs 8 0x72a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a293a3979832)) = box5620_2_gram27_run0 := by decide +kernel

private def box5620_2_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram27_run0.bind (run row5620Orientation.signs 8 0x72a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297))).map Grid.toRows)
private def box5620_2_gram27_run8 : Option (Grid 12) := box5620_2_gram27_run8Rows.map Grid.ofRows
private theorem box5620_2_gram27_run8_eq : (box5620_2_gram27_run0.bind (run row5620Orientation.signs 8 0x72a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297)) = box5620_2_gram27_run8 := by decide +kernel

private def box5620_2_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram27_run8.bind (run row5620Orientation.signs 8 0x72a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297))).map Grid.toRows)
private def box5620_2_gram27_run16 : Option (Grid 12) := box5620_2_gram27_run16Rows.map Grid.ofRows
private theorem box5620_2_gram27_run16_eq : (box5620_2_gram27_run8.bind (run row5620Orientation.signs 8 0x72a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297)) = box5620_2_gram27_run16 := by decide +kernel

private def box5620_2_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram27_run16.bind (run row5620Orientation.signs 8 0x72a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297))).map Grid.toRows)
private def box5620_2_gram27_run24 : Option (Grid 12) := box5620_2_gram27_run24Rows.map Grid.ofRows
private theorem box5620_2_gram27_run24_eq : (box5620_2_gram27_run16.bind (run row5620Orientation.signs 8 0x72a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297)) = box5620_2_gram27_run24 := by decide +kernel

private def box5620_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram27_run24.bind (run row5620Orientation.signs 8 0x72a9a297a29595a272a9a297a29595a272a9a297))).map Grid.toRows)
private def box5620_2_gram27_run32 : Option (Grid 12) := box5620_2_gram27_run32Rows.map Grid.ofRows
private theorem box5620_2_gram27_run32_eq : (box5620_2_gram27_run24.bind (run row5620Orientation.signs 8 0x72a9a297a29595a272a9a297a29595a272a9a297)) = box5620_2_gram27_run32 := by decide +kernel

private def box5620_2_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram27_run32.bind (run row5620Orientation.signs 2 0x72a9a297))).map Grid.toRows)
private def box5620_2_gram27_run40 : Option (Grid 12) := box5620_2_gram27_run40Rows.map Grid.ofRows
private theorem box5620_2_gram27_run40_eq : (box5620_2_gram27_run32.bind (run row5620Orientation.signs 2 0x72a9a297)) = box5620_2_gram27_run40 := by decide +kernel

private theorem box5620_2_gram27_run : box5620_2_gram26_left.bind (run row5620Orientation.signs 42 0x72a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a293a3979832) = box5620_2_gram27_run40 :=
  run_from_eq row5620Orientation.signs 8 34 0x72a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a293a3979832 box5620_2_gram27_run0_eq (run_from_eq row5620Orientation.signs 8 26 0x72a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297 box5620_2_gram27_run8_eq (run_from_eq row5620Orientation.signs 8 18 0x72a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297 box5620_2_gram27_run16_eq (run_from_eq row5620Orientation.signs 8 10 0x72a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297 box5620_2_gram27_run24_eq (run_from_eq row5620Orientation.signs 8 2 0x72a9a297a29595a272a9a297a29595a272a9a297 box5620_2_gram27_run32_eq (box5620_2_gram27_run40_eq)))))

private def box5620_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram27_run40 0 0 1 9 (38043311262737) false).map Grid.toRows)
private def box5620_2_gram27_left : Option (Grid 12) := box5620_2_gram27_leftRows.map Grid.ofRows
private theorem box5620_2_gram27_left_eq : splitChild? row5620Orientation.signs box5620_2_gram27_run40 0 0 1 9 (38043311262737) false = box5620_2_gram27_left := by decide +kernel

private def box5620_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram27_run40 0 0 1 9 (38043311262737) true).map Grid.toRows)
private def box5620_2_gram27_right : Option (Grid 12) := box5620_2_gram27_rightRows.map Grid.ofRows
private theorem box5620_2_gram27_right_eq : splitChild? row5620Orientation.signs box5620_2_gram27_run40 0 0 1 9 (38043311262737) true = box5620_2_gram27_right := by decide +kernel

private def box5620_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram27_left.bind (run row5620Orientation.signs 3 0x937272a99261))).map Grid.toRows)
private def box5620_2_gram28_run0 : Option (Grid 12) := box5620_2_gram28_run0Rows.map Grid.ofRows
private theorem box5620_2_gram28_run0_eq : (box5620_2_gram27_left.bind (run row5620Orientation.signs 3 0x937272a99261)) = box5620_2_gram28_run0 := by decide +kernel

private theorem box5620_2_gram28_run : box5620_2_gram27_left.bind (run row5620Orientation.signs 3 0x937272a99261) = box5620_2_gram28_run0 :=
  box5620_2_gram28_run0_eq

def box5620_2_gram28 : Tree 12 := .close 3 0x937272a99261
private theorem box5620_2_gram28_checked : box5620_2_gram28.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box5620_2_gram28_run (by decide +kernel)

private def box5620_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram27_right.bind (run row5620Orientation.signs 8 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9a297329783969286a295819495a280629832829198418031813072a9a2978396a295819495a28062983282919841803172a9a2978396a295819495a281629832829172a9a297a2958194729395a29261))).map Grid.toRows)
private def box5620_2_gram29_run0 : Option (Grid 12) := box5620_2_gram29_run0Rows.map Grid.ofRows
private theorem box5620_2_gram29_run0_eq : (box5620_2_gram27_right.bind (run row5620Orientation.signs 8 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9a297329783969286a295819495a280629832829198418031813072a9a2978396a295819495a28062983282919841803172a9a2978396a295819495a281629832829172a9a297a2958194729395a29261)) = box5620_2_gram29_run0 := by decide +kernel

private def box5620_2_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram29_run0.bind (run row5620Orientation.signs 8 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9a297329783969286a295819495a280629832829198418031813072a9a2978396a295819495a28062983282919841803172a9a2978396a295819495a281629832))).map Grid.toRows)
private def box5620_2_gram29_run8 : Option (Grid 12) := box5620_2_gram29_run8Rows.map Grid.ofRows
private theorem box5620_2_gram29_run8_eq : (box5620_2_gram29_run0.bind (run row5620Orientation.signs 8 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9a297329783969286a295819495a280629832829198418031813072a9a2978396a295819495a28062983282919841803172a9a2978396a295819495a281629832)) = box5620_2_gram29_run8 := by decide +kernel

private def box5620_2_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram29_run8.bind (run row5620Orientation.signs 8 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9a297329783969286a295819495a280629832829198418031813072a9a2978396a295819495a280629832829198418031))).map Grid.toRows)
private def box5620_2_gram29_run16 : Option (Grid 12) := box5620_2_gram29_run16Rows.map Grid.ofRows
private theorem box5620_2_gram29_run16_eq : (box5620_2_gram29_run8.bind (run row5620Orientation.signs 8 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9a297329783969286a295819495a280629832829198418031813072a9a2978396a295819495a280629832829198418031)) = box5620_2_gram29_run16 := by decide +kernel

private def box5620_2_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram29_run16.bind (run row5620Orientation.signs 8 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9a297329783969286a295819495a280629832829198418031813072a9a2978396))).map Grid.toRows)
private def box5620_2_gram29_run24 : Option (Grid 12) := box5620_2_gram29_run24Rows.map Grid.ofRows
private theorem box5620_2_gram29_run24_eq : (box5620_2_gram29_run16.bind (run row5620Orientation.signs 8 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9a297329783969286a295819495a280629832829198418031813072a9a2978396)) = box5620_2_gram29_run24 := by decide +kernel

private def box5620_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram29_run24.bind (run row5620Orientation.signs 8 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9a297329783969286a295819495a28062))).map Grid.toRows)
private def box5620_2_gram29_run32 : Option (Grid 12) := box5620_2_gram29_run32Rows.map Grid.ofRows
private theorem box5620_2_gram29_run32_eq : (box5620_2_gram29_run24.bind (run row5620Orientation.signs 8 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9a297329783969286a295819495a28062)) = box5620_2_gram29_run32 := by decide +kernel

private def box5620_2_gram29_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram29_run32.bind (run row5620Orientation.signs 8 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9))).map Grid.toRows)
private def box5620_2_gram29_run40 : Option (Grid 12) := box5620_2_gram29_run40Rows.map Grid.ofRows
private theorem box5620_2_gram29_run40_eq : (box5620_2_gram29_run32.bind (run row5620Orientation.signs 8 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9)) = box5620_2_gram29_run40 := by decide +kernel

private def box5620_2_gram29_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram29_run40.bind (run row5620Orientation.signs 8 0x928692739843937298418130321072a9329783969286a2957293))).map Grid.toRows)
private def box5620_2_gram29_run48 : Option (Grid 12) := box5620_2_gram29_run48Rows.map Grid.ofRows
private theorem box5620_2_gram29_run48_eq : (box5620_2_gram29_run40.bind (run row5620Orientation.signs 8 0x928692739843937298418130321072a9329783969286a2957293)) = box5620_2_gram29_run48 := by decide +kernel

private def box5620_2_gram29_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram29_run48.bind (run row5620Orientation.signs 5 0x92869273984393729841))).map Grid.toRows)
private def box5620_2_gram29_run56 : Option (Grid 12) := box5620_2_gram29_run56Rows.map Grid.ofRows
private theorem box5620_2_gram29_run56_eq : (box5620_2_gram29_run48.bind (run row5620Orientation.signs 5 0x92869273984393729841)) = box5620_2_gram29_run56 := by decide +kernel

private theorem box5620_2_gram29_run : box5620_2_gram27_right.bind (run row5620Orientation.signs 61 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9a297329783969286a295819495a280629832829198418031813072a9a2978396a295819495a28062983282919841803172a9a2978396a295819495a281629832829172a9a297a2958194729395a29261) = box5620_2_gram29_run56 :=
  run_from_eq row5620Orientation.signs 8 53 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9a297329783969286a295819495a280629832829198418031813072a9a2978396a295819495a28062983282919841803172a9a2978396a295819495a281629832829172a9a297a2958194729395a29261 box5620_2_gram29_run0_eq (run_from_eq row5620Orientation.signs 8 45 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9a297329783969286a295819495a280629832829198418031813072a9a2978396a295819495a28062983282919841803172a9a2978396a295819495a281629832 box5620_2_gram29_run8_eq (run_from_eq row5620Orientation.signs 8 37 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9a297329783969286a295819495a280629832829198418031813072a9a2978396a295819495a280629832829198418031 box5620_2_gram29_run16_eq (run_from_eq row5620Orientation.signs 8 29 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9a297329783969286a295819495a280629832829198418031813072a9a2978396 box5620_2_gram29_run24_eq (run_from_eq row5620Orientation.signs 8 21 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9a297329783969286a295819495a28062 box5620_2_gram29_run32_eq (run_from_eq row5620Orientation.signs 8 13 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9 box5620_2_gram29_run40_eq (run_from_eq row5620Orientation.signs 8 5 0x928692739843937298418130321072a9329783969286a2957293 box5620_2_gram29_run48_eq (box5620_2_gram29_run56_eq)))))))

def box5620_2_gram29 : Tree 12 := .close 61 0x928692739843937298418130321072a9329783969286a295729395a298328291984180318130213072a9a297329783969286a295819495a280629832829198418031813072a9a2978396a295819495a28062983282919841803172a9a2978396a295819495a281629832829172a9a297a2958194729395a29261
private theorem box5620_2_gram29_checked : box5620_2_gram29.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram29_run (by decide +kernel)

def box5620_2_gram27 : Tree 12 := .split 42 0x72a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a293a3979832 1 9 (38043311262737) box5620_2_gram28 box5620_2_gram29
private theorem box5620_2_gram27_checked : box5620_2_gram27.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box5620_2_gram27_run box5620_2_gram27_left_eq box5620_2_gram27_right_eq box5620_2_gram28_checked box5620_2_gram29_checked

private def box5620_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram26_right.bind (run row5620Orientation.signs 8 0xa132a29595a2a29772a5a176a1737163a697a39776937293))).map Grid.toRows)
private def box5620_2_gram30_run0 : Option (Grid 12) := box5620_2_gram30_run0Rows.map Grid.ofRows
private theorem box5620_2_gram30_run0_eq : (box5620_2_gram26_right.bind (run row5620Orientation.signs 8 0xa132a29595a2a29772a5a176a1737163a697a39776937293)) = box5620_2_gram30_run0 := by decide +kernel

private def box5620_2_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram30_run0.bind (run row5620Orientation.signs 4 0xa132a29595a2a297))).map Grid.toRows)
private def box5620_2_gram30_run8 : Option (Grid 12) := box5620_2_gram30_run8Rows.map Grid.ofRows
private theorem box5620_2_gram30_run8_eq : (box5620_2_gram30_run0.bind (run row5620Orientation.signs 4 0xa132a29595a2a297)) = box5620_2_gram30_run8 := by decide +kernel

private theorem box5620_2_gram30_run : box5620_2_gram26_right.bind (run row5620Orientation.signs 12 0xa132a29595a2a29772a5a176a1737163a697a39776937293) = box5620_2_gram30_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0xa132a29595a2a29772a5a176a1737163a697a39776937293 box5620_2_gram30_run0_eq (box5620_2_gram30_run8_eq)

private def box5620_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram30_run8 0 0 1 9 (38043311262737) false).map Grid.toRows)
private def box5620_2_gram30_left : Option (Grid 12) := box5620_2_gram30_leftRows.map Grid.ofRows
private theorem box5620_2_gram30_left_eq : splitChild? row5620Orientation.signs box5620_2_gram30_run8 0 0 1 9 (38043311262737) false = box5620_2_gram30_left := by decide +kernel

private def box5620_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram30_run8 0 0 1 9 (38043311262737) true).map Grid.toRows)
private def box5620_2_gram30_right : Option (Grid 12) := box5620_2_gram30_rightRows.map Grid.ofRows
private theorem box5620_2_gram30_right_eq : splitChild? row5620Orientation.signs box5620_2_gram30_run8 0 0 1 9 (38043311262737) true = box5620_2_gram30_right := by decide +kernel

private def box5620_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram30_left.bind (run row5620Orientation.signs 8 0x9372973292a192619321a1902130a120321072a93297a097a295729395a2a0929072a2919261219072a9a176a29595a2a29192617190))).map Grid.toRows)
private def box5620_2_gram31_run0 : Option (Grid 12) := box5620_2_gram31_run0Rows.map Grid.ofRows
private theorem box5620_2_gram31_run0_eq : (box5620_2_gram30_left.bind (run row5620Orientation.signs 8 0x9372973292a192619321a1902130a120321072a93297a097a295729395a2a0929072a2919261219072a9a176a29595a2a29192617190)) = box5620_2_gram31_run0 := by decide +kernel

private def box5620_2_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram31_run0.bind (run row5620Orientation.signs 8 0x9372973292a192619321a1902130a120321072a93297a097a295729395a2a0929072a2919261))).map Grid.toRows)
private def box5620_2_gram31_run8 : Option (Grid 12) := box5620_2_gram31_run8Rows.map Grid.ofRows
private theorem box5620_2_gram31_run8_eq : (box5620_2_gram31_run0.bind (run row5620Orientation.signs 8 0x9372973292a192619321a1902130a120321072a93297a097a295729395a2a0929072a2919261)) = box5620_2_gram31_run8 := by decide +kernel

private def box5620_2_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram31_run8.bind (run row5620Orientation.signs 8 0x9372973292a192619321a1902130a120321072a93297))).map Grid.toRows)
private def box5620_2_gram31_run16 : Option (Grid 12) := box5620_2_gram31_run16Rows.map Grid.ofRows
private theorem box5620_2_gram31_run16_eq : (box5620_2_gram31_run8.bind (run row5620Orientation.signs 8 0x9372973292a192619321a1902130a120321072a93297)) = box5620_2_gram31_run16 := by decide +kernel

private def box5620_2_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram31_run16.bind (run row5620Orientation.signs 3 0x9372973292a1))).map Grid.toRows)
private def box5620_2_gram31_run24 : Option (Grid 12) := box5620_2_gram31_run24Rows.map Grid.ofRows
private theorem box5620_2_gram31_run24_eq : (box5620_2_gram31_run16.bind (run row5620Orientation.signs 3 0x9372973292a1)) = box5620_2_gram31_run24 := by decide +kernel

private theorem box5620_2_gram31_run : box5620_2_gram30_left.bind (run row5620Orientation.signs 27 0x9372973292a192619321a1902130a120321072a93297a097a295729395a2a0929072a2919261219072a9a176a29595a2a29192617190) = box5620_2_gram31_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x9372973292a192619321a1902130a120321072a93297a097a295729395a2a0929072a2919261219072a9a176a29595a2a29192617190 box5620_2_gram31_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x9372973292a192619321a1902130a120321072a93297a097a295729395a2a0929072a2919261 box5620_2_gram31_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x9372973292a192619321a1902130a120321072a93297 box5620_2_gram31_run16_eq (box5620_2_gram31_run24_eq)))

def box5620_2_gram31 : Tree 12 := .close 27 0x9372973292a192619321a1902130a120321072a93297a097a295729395a2a0929072a2919261219072a9a176a29595a2a29192617190
private theorem box5620_2_gram31_checked : box5620_2_gram31.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box5620_2_gram31_run (by decide +kernel)

private def box5620_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram30_right.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a2719280629832a132a291829198418031813072a983969286a295819495a28062983282919841803181308396a295819495a280629832a132a2918291984180318396a295819495a281629832829181949261))).map Grid.toRows)
private def box5620_2_gram32_run0 : Option (Grid 12) := box5620_2_gram32_run0Rows.map Grid.ofRows
private theorem box5620_2_gram32_run0_eq : (box5620_2_gram30_right.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a2719280629832a132a291829198418031813072a983969286a295819495a28062983282919841803181308396a295819495a280629832a132a2918291984180318396a295819495a281629832829181949261)) = box5620_2_gram32_run0 := by decide +kernel

private def box5620_2_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram32_run0.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a2719280629832a132a291829198418031813072a983969286a295819495a28062983282919841803181308396a295819495a280629832a132a2918291984180318396))).map Grid.toRows)
private def box5620_2_gram32_run8 : Option (Grid 12) := box5620_2_gram32_run8Rows.map Grid.ofRows
private theorem box5620_2_gram32_run8_eq : (box5620_2_gram32_run0.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a2719280629832a132a291829198418031813072a983969286a295819495a28062983282919841803181308396a295819495a280629832a132a2918291984180318396)) = box5620_2_gram32_run8 := by decide +kernel

private def box5620_2_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram32_run8.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a2719280629832a132a291829198418031813072a983969286a295819495a28062983282919841803181308396a295819495a2))).map Grid.toRows)
private def box5620_2_gram32_run16 : Option (Grid 12) := box5620_2_gram32_run16Rows.map Grid.ofRows
private theorem box5620_2_gram32_run16_eq : (box5620_2_gram32_run8.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a2719280629832a132a291829198418031813072a983969286a295819495a28062983282919841803181308396a295819495a2)) = box5620_2_gram32_run16 := by decide +kernel

private def box5620_2_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram32_run16.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a2719280629832a132a291829198418031813072a983969286a295819495a280629832))).map Grid.toRows)
private def box5620_2_gram32_run24 : Option (Grid 12) := box5620_2_gram32_run24Rows.map Grid.ofRows
private theorem box5620_2_gram32_run24_eq : (box5620_2_gram32_run16.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a2719280629832a132a291829198418031813072a983969286a295819495a280629832)) = box5620_2_gram32_run24 := by decide +kernel

private def box5620_2_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram32_run24.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a2719280629832a132a2918291984180318130))).map Grid.toRows)
private def box5620_2_gram32_run32 : Option (Grid 12) := box5620_2_gram32_run32Rows.map Grid.ofRows
private theorem box5620_2_gram32_run32_eq : (box5620_2_gram32_run24.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a2719280629832a132a2918291984180318130)) = box5620_2_gram32_run32 := by decide +kernel

private def box5620_2_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram32_run32.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a27192))).map Grid.toRows)
private def box5620_2_gram32_run40 : Option (Grid 12) := box5620_2_gram32_run40Rows.map Grid.ofRows
private theorem box5620_2_gram32_run40_eq : (box5620_2_gram32_run32.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a27192)) = box5620_2_gram32_run40 := by decide +kernel

private def box5620_2_gram32_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram32_run40.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a9))).map Grid.toRows)
private def box5620_2_gram32_run48 : Option (Grid 12) := box5620_2_gram32_run48Rows.map Grid.ofRows
private theorem box5620_2_gram32_run48_eq : (box5620_2_gram32_run40.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a9)) = box5620_2_gram32_run48 := by decide +kernel

private def box5620_2_gram32_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram32_run48.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a271928062))).map Grid.toRows)
private def box5620_2_gram32_run56 : Option (Grid 12) := box5620_2_gram32_run56Rows.map Grid.ofRows
private theorem box5620_2_gram32_run56_eq : (box5620_2_gram32_run48.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a271928062)) = box5620_2_gram32_run56 := by decide +kernel

private def box5620_2_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram32_run56.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a93297))).map Grid.toRows)
private def box5620_2_gram32_run64 : Option (Grid 12) := box5620_2_gram32_run64Rows.map Grid.ofRows
private theorem box5620_2_gram32_run64_eq : (box5620_2_gram32_run56.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a93297)) = box5620_2_gram32_run64 := by decide +kernel

private def box5620_2_gram32_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram32_run64.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a132))).map Grid.toRows)
private def box5620_2_gram32_run72 : Option (Grid 12) := box5620_2_gram32_run72Rows.map Grid.ofRows
private theorem box5620_2_gram32_run72_eq : (box5620_2_gram32_run64.bind (run row5620Orientation.signs 8 0x72a57293a29175902130321032979286a29595a2907250629832a132)) = box5620_2_gram32_run72 := by decide +kernel

private def box5620_2_gram32_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram32_run72.bind (run row5620Orientation.signs 6 0x72a57293a291759021303210))).map Grid.toRows)
private def box5620_2_gram32_run80 : Option (Grid 12) := box5620_2_gram32_run80Rows.map Grid.ofRows
private theorem box5620_2_gram32_run80_eq : (box5620_2_gram32_run72.bind (run row5620Orientation.signs 6 0x72a57293a291759021303210)) = box5620_2_gram32_run80 := by decide +kernel

private theorem box5620_2_gram32_run : box5620_2_gram30_right.bind (run row5620Orientation.signs 86 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a2719280629832a132a291829198418031813072a983969286a295819495a28062983282919841803181308396a295819495a280629832a132a2918291984180318396a295819495a281629832829181949261) = box5620_2_gram32_run80 :=
  run_from_eq row5620Orientation.signs 8 78 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a2719280629832a132a291829198418031813072a983969286a295819495a28062983282919841803181308396a295819495a280629832a132a2918291984180318396a295819495a281629832829181949261 box5620_2_gram32_run0_eq (run_from_eq row5620Orientation.signs 8 70 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a2719280629832a132a291829198418031813072a983969286a295819495a28062983282919841803181308396a295819495a280629832a132a2918291984180318396 box5620_2_gram32_run8_eq (run_from_eq row5620Orientation.signs 8 62 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a2719280629832a132a291829198418031813072a983969286a295819495a28062983282919841803181308396a295819495a2 box5620_2_gram32_run16_eq (run_from_eq row5620Orientation.signs 8 54 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a2719280629832a132a291829198418031813072a983969286a295819495a280629832 box5620_2_gram32_run24_eq (run_from_eq row5620Orientation.signs 8 46 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a2719280629832a132a2918291984180318130 box5620_2_gram32_run32_eq (run_from_eq row5620Orientation.signs 8 38 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a27192 box5620_2_gram32_run40_eq (run_from_eq row5620Orientation.signs 8 30 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a9 box5620_2_gram32_run48_eq (run_from_eq row5620Orientation.signs 8 22 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a271928062 box5620_2_gram32_run56_eq (run_from_eq row5620Orientation.signs 8 14 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a93297 box5620_2_gram32_run64_eq (run_from_eq row5620Orientation.signs 8 6 0x72a57293a29175902130321032979286a29595a2907250629832a132 box5620_2_gram32_run72_eq (box5620_2_gram32_run80_eq))))))))))

def box5620_2_gram32 : Tree 12 := .close 86 0x72a57293a29175902130321032979286a29595a2907250629832a1326032a291829198418130213072a9329783969286a176a295819495a2719280629832a132a291829198418031813072a983969286a176a2958194729395a2719280629832a132a291829198418031813072a983969286a295819495a28062983282919841803181308396a295819495a280629832a132a2918291984180318396a295819495a281629832829181949261
private theorem box5620_2_gram32_checked : box5620_2_gram32.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram32_run (by decide +kernel)

def box5620_2_gram30 : Tree 12 := .split 12 0xa132a29595a2a29772a5a176a1737163a697a39776937293 1 9 (38043311262737) box5620_2_gram31 box5620_2_gram32
private theorem box5620_2_gram30_checked : box5620_2_gram30.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box5620_2_gram30_run box5620_2_gram30_left_eq box5620_2_gram30_right_eq box5620_2_gram31_checked box5620_2_gram32_checked

def box5620_2_gram26 : Tree 12 := .split 11 0x82638396983282638396983282638396729390639832 7 9 (-133967693008528) box5620_2_gram27 box5620_2_gram30
private theorem box5620_2_gram26_checked : box5620_2_gram26.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box5620_2_gram26_run box5620_2_gram26_left_eq box5620_2_gram26_right_eq box5620_2_gram27_checked box5620_2_gram30_checked

def box5620_2_gram22 : Tree 12 := .split 1 0x9261 3 9 (-167623954161325) box5620_2_gram23 box5620_2_gram26
private theorem box5620_2_gram22_checked : box5620_2_gram22.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box5620_2_gram22_run box5620_2_gram22_left_eq box5620_2_gram22_right_eq box5620_2_gram23_checked box5620_2_gram26_checked

private def box5620_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram21_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194))).map Grid.toRows)
private def box5620_2_gram33_run0 : Option (Grid 12) := box5620_2_gram33_run0Rows.map Grid.ofRows
private theorem box5620_2_gram33_run0_eq : (box5620_2_gram21_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194)) = box5620_2_gram33_run0 := by decide +kernel

private theorem box5620_2_gram33_run : box5620_2_gram21_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194) = box5620_2_gram33_run0 :=
  box5620_2_gram33_run0_eq

def box5620_2_gram33 : Tree 12 := .close 6 0x312021868194829198218194
private theorem box5620_2_gram33_checked : box5620_2_gram33.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram33_run (by decide +kernel)

def box5620_2_gram21 : Tree 12 := .split 2 0x72637693 1 9 (60333092601589) box5620_2_gram22 box5620_2_gram33
private theorem box5620_2_gram21_checked : box5620_2_gram21.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box5620_2_gram21_run box5620_2_gram21_left_eq box5620_2_gram21_right_eq box5620_2_gram22_checked box5620_2_gram33_checked

def box5620_2_gram3 : Tree 12 := .split 1 0x9843 7 9 (-157610525625456) box5620_2_gram4 box5620_2_gram21
private theorem box5620_2_gram3_checked : box5620_2_gram3.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box5620_2_gram3_run box5620_2_gram3_left_eq box5620_2_gram3_right_eq box5620_2_gram4_checked box5620_2_gram21_checked

private def box5620_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram2_right.bind (run row5620Orientation.signs 8 0x321021868194829398329132932121303210918481629832213032968293))).map Grid.toRows)
private def box5620_2_gram34_run0 : Option (Grid 12) := box5620_2_gram34_run0Rows.map Grid.ofRows
private theorem box5620_2_gram34_run0_eq : (box5620_2_gram2_right.bind (run row5620Orientation.signs 8 0x321021868194829398329132932121303210918481629832213032968293)) = box5620_2_gram34_run0 := by decide +kernel

private def box5620_2_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram34_run0.bind (run row5620Orientation.signs 7 0x3210218681948293983291329321))).map Grid.toRows)
private def box5620_2_gram34_run8 : Option (Grid 12) := box5620_2_gram34_run8Rows.map Grid.ofRows
private theorem box5620_2_gram34_run8_eq : (box5620_2_gram34_run0.bind (run row5620Orientation.signs 7 0x3210218681948293983291329321)) = box5620_2_gram34_run8 := by decide +kernel

private theorem box5620_2_gram34_run : box5620_2_gram2_right.bind (run row5620Orientation.signs 15 0x321021868194829398329132932121303210918481629832213032968293) = box5620_2_gram34_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x321021868194829398329132932121303210918481629832213032968293 box5620_2_gram34_run0_eq (box5620_2_gram34_run8_eq)

def box5620_2_gram34 : Tree 12 := .close 15 0x321021868194829398329132932121303210918481629832213032968293
private theorem box5620_2_gram34_checked : box5620_2_gram34.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram34_run (by decide +kernel)

def box5620_2_gram2 : Tree 12 := .split 0 0x0 3 9 (-130351717463337) box5620_2_gram3 box5620_2_gram34
private theorem box5620_2_gram2_checked : box5620_2_gram2.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box5620_2_gram2_run box5620_2_gram2_left_eq box5620_2_gram2_right_eq box5620_2_gram3_checked box5620_2_gram34_checked

private def box5620_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321))).map Grid.toRows)
private def box5620_2_gram35_run0 : Option (Grid 12) := box5620_2_gram35_run0Rows.map Grid.ofRows
private theorem box5620_2_gram35_run0_eq : (box5620_2_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321)) = box5620_2_gram35_run0 := by decide +kernel

private theorem box5620_2_gram35_run : box5620_2_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321) = box5620_2_gram35_run0 :=
  box5620_2_gram35_run0_eq

def box5620_2_gram35 : Tree 12 := .close 5 0x21868194829398329321
private theorem box5620_2_gram35_checked : box5620_2_gram35.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram35_run (by decide +kernel)

def box5620_2_gram1 : Tree 12 := .split 14 0x32102130321060323261213032108263326121303210326121303210 1 9 (104912655279292) box5620_2_gram2 box5620_2_gram35
private theorem box5620_2_gram1_checked : box5620_2_gram1.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box5620_2_gram1_run box5620_2_gram1_left_eq box5620_2_gram1_right_eq box5620_2_gram2_checked box5620_2_gram35_checked

private def box5620_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram0_right.bind (run row5620Orientation.signs 5 0x60327230213032108263))).map Grid.toRows)
private def box5620_2_gram36_run0 : Option (Grid 12) := box5620_2_gram36_run0Rows.map Grid.ofRows
private theorem box5620_2_gram36_run0_eq : (box5620_2_gram0_right.bind (run row5620Orientation.signs 5 0x60327230213032108263)) = box5620_2_gram36_run0 := by decide +kernel

private theorem box5620_2_gram36_run : box5620_2_gram0_right.bind (run row5620Orientation.signs 5 0x60327230213032108263) = box5620_2_gram36_run0 :=
  box5620_2_gram36_run0_eq

private def box5620_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram36_run0 0 0 1 9 (104912655279292) false).map Grid.toRows)
private def box5620_2_gram36_left : Option (Grid 12) := box5620_2_gram36_leftRows.map Grid.ofRows
private theorem box5620_2_gram36_left_eq : splitChild? row5620Orientation.signs box5620_2_gram36_run0 0 0 1 9 (104912655279292) false = box5620_2_gram36_left := by decide +kernel

private def box5620_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram36_run0 0 0 1 9 (104912655279292) true).map Grid.toRows)
private def box5620_2_gram36_right : Option (Grid 12) := box5620_2_gram36_rightRows.map Grid.ofRows
private theorem box5620_2_gram36_right_eq : splitChild? row5620Orientation.signs box5620_2_gram36_run0 0 0 1 9 (104912655279292) true = box5620_2_gram36_right := by decide +kernel

private theorem box5620_2_gram37_run : box5620_2_gram36_left.bind (run row5620Orientation.signs 0 0x0) = box5620_2_gram36_left :=
  run_from_zero row5620Orientation.signs 0 box5620_2_gram36_left

private def box5620_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram36_left 0 0 3 9 (-130351717463337) false).map Grid.toRows)
private def box5620_2_gram37_left : Option (Grid 12) := box5620_2_gram37_leftRows.map Grid.ofRows
private theorem box5620_2_gram37_left_eq : splitChild? row5620Orientation.signs box5620_2_gram36_left 0 0 3 9 (-130351717463337) false = box5620_2_gram37_left := by decide +kernel

private def box5620_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram36_left 0 0 3 9 (-130351717463337) true).map Grid.toRows)
private def box5620_2_gram37_right : Option (Grid 12) := box5620_2_gram37_rightRows.map Grid.ofRows
private theorem box5620_2_gram37_right_eq : splitChild? row5620Orientation.signs box5620_2_gram36_left 0 0 3 9 (-130351717463337) true = box5620_2_gram37_right := by decide +kernel

private def box5620_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram37_left.bind (run row5620Orientation.signs 2 0x90739843))).map Grid.toRows)
private def box5620_2_gram38_run0 : Option (Grid 12) := box5620_2_gram38_run0Rows.map Grid.ofRows
private theorem box5620_2_gram38_run0_eq : (box5620_2_gram37_left.bind (run row5620Orientation.signs 2 0x90739843)) = box5620_2_gram38_run0 := by decide +kernel

private theorem box5620_2_gram38_run : box5620_2_gram37_left.bind (run row5620Orientation.signs 2 0x90739843) = box5620_2_gram38_run0 :=
  box5620_2_gram38_run0_eq

private def box5620_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram38_run0 0 0 7 9 (-63039195157743) false).map Grid.toRows)
private def box5620_2_gram38_left : Option (Grid 12) := box5620_2_gram38_leftRows.map Grid.ofRows
private theorem box5620_2_gram38_left_eq : splitChild? row5620Orientation.signs box5620_2_gram38_run0 0 0 7 9 (-63039195157743) false = box5620_2_gram38_left := by decide +kernel

private def box5620_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram38_run0 0 0 7 9 (-63039195157743) true).map Grid.toRows)
private def box5620_2_gram38_right : Option (Grid 12) := box5620_2_gram38_rightRows.map Grid.ofRows
private theorem box5620_2_gram38_right_eq : splitChild? row5620Orientation.signs box5620_2_gram38_run0 0 0 7 9 (-63039195157743) true = box5620_2_gram38_right := by decide +kernel

private theorem box5620_2_gram39_run : box5620_2_gram38_left.bind (run row5620Orientation.signs 0 0x0) = box5620_2_gram38_left :=
  run_from_zero row5620Orientation.signs 0 box5620_2_gram38_left

private def box5620_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram38_left 0 0 1 9 (60333092601589) false).map Grid.toRows)
private def box5620_2_gram39_left : Option (Grid 12) := box5620_2_gram39_leftRows.map Grid.ofRows
private theorem box5620_2_gram39_left_eq : splitChild? row5620Orientation.signs box5620_2_gram38_left 0 0 1 9 (60333092601589) false = box5620_2_gram39_left := by decide +kernel

private def box5620_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram38_left 0 0 1 9 (60333092601589) true).map Grid.toRows)
private def box5620_2_gram39_right : Option (Grid 12) := box5620_2_gram39_rightRows.map Grid.ofRows
private theorem box5620_2_gram39_right_eq : splitChild? row5620Orientation.signs box5620_2_gram38_left 0 0 1 9 (60333092601589) true = box5620_2_gram39_right := by decide +kernel

private def box5620_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram39_left.bind (run row5620Orientation.signs 1 0x9261))).map Grid.toRows)
private def box5620_2_gram40_run0 : Option (Grid 12) := box5620_2_gram40_run0Rows.map Grid.ofRows
private theorem box5620_2_gram40_run0_eq : (box5620_2_gram39_left.bind (run row5620Orientation.signs 1 0x9261)) = box5620_2_gram40_run0 := by decide +kernel

private theorem box5620_2_gram40_run : box5620_2_gram39_left.bind (run row5620Orientation.signs 1 0x9261) = box5620_2_gram40_run0 :=
  box5620_2_gram40_run0_eq

private def box5620_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram40_run0 0 0 3 9 (-167623954161325) false).map Grid.toRows)
private def box5620_2_gram40_left : Option (Grid 12) := box5620_2_gram40_leftRows.map Grid.ofRows
private theorem box5620_2_gram40_left_eq : splitChild? row5620Orientation.signs box5620_2_gram40_run0 0 0 3 9 (-167623954161325) false = box5620_2_gram40_left := by decide +kernel

private def box5620_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram40_run0 0 0 3 9 (-167623954161325) true).map Grid.toRows)
private def box5620_2_gram40_right : Option (Grid 12) := box5620_2_gram40_rightRows.map Grid.ofRows
private theorem box5620_2_gram40_right_eq : splitChild? row5620Orientation.signs box5620_2_gram40_run0 0 0 3 9 (-167623954161325) true = box5620_2_gram40_right := by decide +kernel

private def box5620_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram40_left.bind (run row5620Orientation.signs 8 0x9076a173a697a3977196769390739063))).map Grid.toRows)
private def box5620_2_gram41_run0 : Option (Grid 12) := box5620_2_gram41_run0Rows.map Grid.ofRows
private theorem box5620_2_gram41_run0_eq : (box5620_2_gram40_left.bind (run row5620Orientation.signs 8 0x9076a173a697a3977196769390739063)) = box5620_2_gram41_run0 := by decide +kernel

private theorem box5620_2_gram41_run : box5620_2_gram40_left.bind (run row5620Orientation.signs 8 0x9076a173a697a3977196769390739063) = box5620_2_gram41_run0 :=
  box5620_2_gram41_run0_eq

private def box5620_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram41_run0 0 0 1 9 (38043311262737) false).map Grid.toRows)
private def box5620_2_gram41_left : Option (Grid 12) := box5620_2_gram41_leftRows.map Grid.ofRows
private theorem box5620_2_gram41_left_eq : splitChild? row5620Orientation.signs box5620_2_gram41_run0 0 0 1 9 (38043311262737) false = box5620_2_gram41_left := by decide +kernel

private def box5620_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram41_run0 0 0 1 9 (38043311262737) true).map Grid.toRows)
private def box5620_2_gram41_right : Option (Grid 12) := box5620_2_gram41_rightRows.map Grid.ofRows
private theorem box5620_2_gram41_right_eq : splitChild? row5620Orientation.signs box5620_2_gram41_run0 0 0 1 9 (38043311262737) true = box5620_2_gram41_right := by decide +kernel

private def box5620_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram41_left.bind (run row5620Orientation.signs 8 0x907595a290a250a2a092a052a2919261759021905097a1769076a29595a25092a6917691a29192612190))).map Grid.toRows)
private def box5620_2_gram42_run0 : Option (Grid 12) := box5620_2_gram42_run0Rows.map Grid.ofRows
private theorem box5620_2_gram42_run0_eq : (box5620_2_gram41_left.bind (run row5620Orientation.signs 8 0x907595a290a250a2a092a052a2919261759021905097a1769076a29595a25092a6917691a29192612190)) = box5620_2_gram42_run0 := by decide +kernel

private def box5620_2_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram42_run0.bind (run row5620Orientation.signs 8 0x907595a290a250a2a092a052a2919261759021905097a1769076))).map Grid.toRows)
private def box5620_2_gram42_run8 : Option (Grid 12) := box5620_2_gram42_run8Rows.map Grid.ofRows
private theorem box5620_2_gram42_run8_eq : (box5620_2_gram42_run0.bind (run row5620Orientation.signs 8 0x907595a290a250a2a092a052a2919261759021905097a1769076)) = box5620_2_gram42_run8 := by decide +kernel

private def box5620_2_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram42_run8.bind (run row5620Orientation.signs 5 0x907595a290a250a2a092))).map Grid.toRows)
private def box5620_2_gram42_run16 : Option (Grid 12) := box5620_2_gram42_run16Rows.map Grid.ofRows
private theorem box5620_2_gram42_run16_eq : (box5620_2_gram42_run8.bind (run row5620Orientation.signs 5 0x907595a290a250a2a092)) = box5620_2_gram42_run16 := by decide +kernel

private theorem box5620_2_gram42_run : box5620_2_gram41_left.bind (run row5620Orientation.signs 21 0x907595a290a250a2a092a052a2919261759021905097a1769076a29595a25092a6917691a29192612190) = box5620_2_gram42_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x907595a290a250a2a092a052a2919261759021905097a1769076a29595a25092a6917691a29192612190 box5620_2_gram42_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x907595a290a250a2a092a052a2919261759021905097a1769076 box5620_2_gram42_run8_eq (box5620_2_gram42_run16_eq))

def box5620_2_gram42 : Tree 12 := .close 21 0x907595a290a250a2a092a052a2919261759021905097a1769076a29595a25092a6917691a29192612190
private theorem box5620_2_gram42_checked : box5620_2_gram42.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram41_left = true :=
  Tree.checkToFrom_close_eq box5620_2_gram42_run (by decide +kernel)

private def box5620_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram41_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_2_gram43_run0 : Option (Grid 12) := box5620_2_gram43_run0Rows.map Grid.ofRows
private theorem box5620_2_gram43_run0_eq : (box5620_2_gram41_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_2_gram43_run0 := by decide +kernel

private theorem box5620_2_gram43_run : box5620_2_gram41_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_2_gram43_run0 :=
  box5620_2_gram43_run0_eq

def box5620_2_gram43 : Tree 12 := .close 1 0x9031
private theorem box5620_2_gram43_checked : box5620_2_gram43.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram41_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram43_run (by decide +kernel)

def box5620_2_gram41 : Tree 12 := .split 8 0x9076a173a697a3977196769390739063 1 9 (38043311262737) box5620_2_gram42 box5620_2_gram43
private theorem box5620_2_gram41_checked : box5620_2_gram41.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram40_left = true :=
  Tree.checkToFrom_split_eq box5620_2_gram41_run box5620_2_gram41_left_eq box5620_2_gram41_right_eq box5620_2_gram42_checked box5620_2_gram43_checked

private def box5620_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram40_right.bind (run row5620Orientation.signs 7 0xa176a173a697a397719676939063))).map Grid.toRows)
private def box5620_2_gram44_run0 : Option (Grid 12) := box5620_2_gram44_run0Rows.map Grid.ofRows
private theorem box5620_2_gram44_run0_eq : (box5620_2_gram40_right.bind (run row5620Orientation.signs 7 0xa176a173a697a397719676939063)) = box5620_2_gram44_run0 := by decide +kernel

private theorem box5620_2_gram44_run : box5620_2_gram40_right.bind (run row5620Orientation.signs 7 0xa176a173a697a397719676939063) = box5620_2_gram44_run0 :=
  box5620_2_gram44_run0_eq

private def box5620_2_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram44_run0 0 0 7 9 (-86682027774671) false).map Grid.toRows)
private def box5620_2_gram44_left : Option (Grid 12) := box5620_2_gram44_leftRows.map Grid.ofRows
private theorem box5620_2_gram44_left_eq : splitChild? row5620Orientation.signs box5620_2_gram44_run0 0 0 7 9 (-86682027774671) false = box5620_2_gram44_left := by decide +kernel

private def box5620_2_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram44_run0 0 0 7 9 (-86682027774671) true).map Grid.toRows)
private def box5620_2_gram44_right : Option (Grid 12) := box5620_2_gram44_rightRows.map Grid.ofRows
private theorem box5620_2_gram44_right_eq : splitChild? row5620Orientation.signs box5620_2_gram44_run0 0 0 7 9 (-86682027774671) true = box5620_2_gram44_right := by decide +kernel

private def box5620_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram44_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a291a173a063a397))).map Grid.toRows)
private def box5620_2_gram45_run0 : Option (Grid 12) := box5620_2_gram45_run0Rows.map Grid.ofRows
private theorem box5620_2_gram45_run0_eq : (box5620_2_gram44_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a291a173a063a397)) = box5620_2_gram45_run0 := by decide +kernel

private def box5620_2_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram45_run0.bind (run row5620Orientation.signs 2 0xa29595a2))).map Grid.toRows)
private def box5620_2_gram45_run8 : Option (Grid 12) := box5620_2_gram45_run8Rows.map Grid.ofRows
private theorem box5620_2_gram45_run8_eq : (box5620_2_gram45_run0.bind (run row5620Orientation.signs 2 0xa29595a2)) = box5620_2_gram45_run8 := by decide +kernel

private theorem box5620_2_gram45_run : box5620_2_gram44_left.bind (run row5620Orientation.signs 10 0xa29595a2a29595a2a29595a2a291a173a063a397) = box5620_2_gram45_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0xa29595a2a29595a2a29595a2a291a173a063a397 box5620_2_gram45_run0_eq (box5620_2_gram45_run8_eq)

private def box5620_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram45_run8 0 0 1 9 (38043311262737) false).map Grid.toRows)
private def box5620_2_gram45_left : Option (Grid 12) := box5620_2_gram45_leftRows.map Grid.ofRows
private theorem box5620_2_gram45_left_eq : splitChild? row5620Orientation.signs box5620_2_gram45_run8 0 0 1 9 (38043311262737) false = box5620_2_gram45_left := by decide +kernel

private def box5620_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram45_run8 0 0 1 9 (38043311262737) true).map Grid.toRows)
private def box5620_2_gram45_right : Option (Grid 12) := box5620_2_gram45_rightRows.map Grid.ofRows
private theorem box5620_2_gram45_right_eq : splitChild? row5620Orientation.signs box5620_2_gram45_run8 0 0 1 9 (38043311262737) true = box5620_2_gram45_right := by decide +kernel

private def box5620_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram45_left.bind (run row5620Orientation.signs 8 0x975272919261952175902190512072a9509795a250a2a092a29192612190))).map Grid.toRows)
private def box5620_2_gram46_run0 : Option (Grid 12) := box5620_2_gram46_run0Rows.map Grid.ofRows
private theorem box5620_2_gram46_run0_eq : (box5620_2_gram45_left.bind (run row5620Orientation.signs 8 0x975272919261952175902190512072a9509795a250a2a092a29192612190)) = box5620_2_gram46_run0 := by decide +kernel

private def box5620_2_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram46_run0.bind (run row5620Orientation.signs 7 0x9752729192619521759021905120))).map Grid.toRows)
private def box5620_2_gram46_run8 : Option (Grid 12) := box5620_2_gram46_run8Rows.map Grid.ofRows
private theorem box5620_2_gram46_run8_eq : (box5620_2_gram46_run0.bind (run row5620Orientation.signs 7 0x9752729192619521759021905120)) = box5620_2_gram46_run8 := by decide +kernel

private theorem box5620_2_gram46_run : box5620_2_gram45_left.bind (run row5620Orientation.signs 15 0x975272919261952175902190512072a9509795a250a2a092a29192612190) = box5620_2_gram46_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x975272919261952175902190512072a9509795a250a2a092a29192612190 box5620_2_gram46_run0_eq (box5620_2_gram46_run8_eq)

def box5620_2_gram46 : Tree 12 := .close 15 0x975272919261952175902190512072a9509795a250a2a092a29192612190
private theorem box5620_2_gram46_checked : box5620_2_gram46.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram45_left = true :=
  Tree.checkToFrom_close_eq box5620_2_gram46_run (by decide +kernel)

private def box5620_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram45_right.bind (run row5620Orientation.signs 8 0x2184428381628291429143819261984198214290213032103297839672a5a295819495a2907281629832a291829192619841759021303210329772a5819495a28162506298326032a2918291926132617590729021903210a295819495a250629832a291409192612190))).map Grid.toRows)
private def box5620_2_gram47_run0 : Option (Grid 12) := box5620_2_gram47_run0Rows.map Grid.ofRows
private theorem box5620_2_gram47_run0_eq : (box5620_2_gram45_right.bind (run row5620Orientation.signs 8 0x2184428381628291429143819261984198214290213032103297839672a5a295819495a2907281629832a291829192619841759021303210329772a5819495a28162506298326032a2918291926132617590729021903210a295819495a250629832a291409192612190)) = box5620_2_gram47_run0 := by decide +kernel

private def box5620_2_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram47_run0.bind (run row5620Orientation.signs 8 0x2184428381628291429143819261984198214290213032103297839672a5a295819495a2907281629832a291829192619841759021303210329772a5819495a28162506298326032a2918291926132617590729021903210a295))).map Grid.toRows)
private def box5620_2_gram47_run8 : Option (Grid 12) := box5620_2_gram47_run8Rows.map Grid.ofRows
private theorem box5620_2_gram47_run8_eq : (box5620_2_gram47_run0.bind (run row5620Orientation.signs 8 0x2184428381628291429143819261984198214290213032103297839672a5a295819495a2907281629832a291829192619841759021303210329772a5819495a28162506298326032a2918291926132617590729021903210a295)) = box5620_2_gram47_run8 := by decide +kernel

private def box5620_2_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram47_run8.bind (run row5620Orientation.signs 8 0x2184428381628291429143819261984198214290213032103297839672a5a295819495a2907281629832a291829192619841759021303210329772a5819495a28162506298326032a291))).map Grid.toRows)
private def box5620_2_gram47_run16 : Option (Grid 12) := box5620_2_gram47_run16Rows.map Grid.ofRows
private theorem box5620_2_gram47_run16_eq : (box5620_2_gram47_run8.bind (run row5620Orientation.signs 8 0x2184428381628291429143819261984198214290213032103297839672a5a295819495a2907281629832a291829192619841759021303210329772a5819495a28162506298326032a291)) = box5620_2_gram47_run16 := by decide +kernel

private def box5620_2_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram47_run16.bind (run row5620Orientation.signs 8 0x2184428381628291429143819261984198214290213032103297839672a5a295819495a2907281629832a2918291926198417590213032103297))).map Grid.toRows)
private def box5620_2_gram47_run24 : Option (Grid 12) := box5620_2_gram47_run24Rows.map Grid.ofRows
private theorem box5620_2_gram47_run24_eq : (box5620_2_gram47_run16.bind (run row5620Orientation.signs 8 0x2184428381628291429143819261984198214290213032103297839672a5a295819495a2907281629832a2918291926198417590213032103297)) = box5620_2_gram47_run24 := by decide +kernel

private def box5620_2_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram47_run24.bind (run row5620Orientation.signs 8 0x2184428381628291429143819261984198214290213032103297839672a5a295819495a2907281629832))).map Grid.toRows)
private def box5620_2_gram47_run32 : Option (Grid 12) := box5620_2_gram47_run32Rows.map Grid.ofRows
private theorem box5620_2_gram47_run32_eq : (box5620_2_gram47_run24.bind (run row5620Orientation.signs 8 0x2184428381628291429143819261984198214290213032103297839672a5a295819495a2907281629832)) = box5620_2_gram47_run32 := by decide +kernel

private def box5620_2_gram47_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram47_run32.bind (run row5620Orientation.signs 8 0x2184428381628291429143819261984198214290213032103297))).map Grid.toRows)
private def box5620_2_gram47_run40 : Option (Grid 12) := box5620_2_gram47_run40Rows.map Grid.ofRows
private theorem box5620_2_gram47_run40_eq : (box5620_2_gram47_run32.bind (run row5620Orientation.signs 8 0x2184428381628291429143819261984198214290213032103297)) = box5620_2_gram47_run40 := by decide +kernel

private def box5620_2_gram47_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram47_run40.bind (run row5620Orientation.signs 5 0x21844283816282914291))).map Grid.toRows)
private def box5620_2_gram47_run48 : Option (Grid 12) := box5620_2_gram47_run48Rows.map Grid.ofRows
private theorem box5620_2_gram47_run48_eq : (box5620_2_gram47_run40.bind (run row5620Orientation.signs 5 0x21844283816282914291)) = box5620_2_gram47_run48 := by decide +kernel

private theorem box5620_2_gram47_run : box5620_2_gram45_right.bind (run row5620Orientation.signs 53 0x2184428381628291429143819261984198214290213032103297839672a5a295819495a2907281629832a291829192619841759021303210329772a5819495a28162506298326032a2918291926132617590729021903210a295819495a250629832a291409192612190) = box5620_2_gram47_run48 :=
  run_from_eq row5620Orientation.signs 8 45 0x2184428381628291429143819261984198214290213032103297839672a5a295819495a2907281629832a291829192619841759021303210329772a5819495a28162506298326032a2918291926132617590729021903210a295819495a250629832a291409192612190 box5620_2_gram47_run0_eq (run_from_eq row5620Orientation.signs 8 37 0x2184428381628291429143819261984198214290213032103297839672a5a295819495a2907281629832a291829192619841759021303210329772a5819495a28162506298326032a2918291926132617590729021903210a295 box5620_2_gram47_run8_eq (run_from_eq row5620Orientation.signs 8 29 0x2184428381628291429143819261984198214290213032103297839672a5a295819495a2907281629832a291829192619841759021303210329772a5819495a28162506298326032a291 box5620_2_gram47_run16_eq (run_from_eq row5620Orientation.signs 8 21 0x2184428381628291429143819261984198214290213032103297839672a5a295819495a2907281629832a2918291926198417590213032103297 box5620_2_gram47_run24_eq (run_from_eq row5620Orientation.signs 8 13 0x2184428381628291429143819261984198214290213032103297839672a5a295819495a2907281629832 box5620_2_gram47_run32_eq (run_from_eq row5620Orientation.signs 8 5 0x2184428381628291429143819261984198214290213032103297 box5620_2_gram47_run40_eq (box5620_2_gram47_run48_eq))))))

def box5620_2_gram47 : Tree 12 := .close 53 0x2184428381628291429143819261984198214290213032103297839672a5a295819495a2907281629832a291829192619841759021303210329772a5819495a28162506298326032a2918291926132617590729021903210a295819495a250629832a291409192612190
private theorem box5620_2_gram47_checked : box5620_2_gram47.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram45_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram47_run (by decide +kernel)

def box5620_2_gram45 : Tree 12 := .split 10 0xa29595a2a29595a2a29595a2a291a173a063a397 1 9 (38043311262737) box5620_2_gram46 box5620_2_gram47
private theorem box5620_2_gram45_checked : box5620_2_gram45.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram44_left = true :=
  Tree.checkToFrom_split_eq box5620_2_gram45_run box5620_2_gram45_left_eq box5620_2_gram45_right_eq box5620_2_gram46_checked box5620_2_gram47_checked

private def box5620_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram44_right.bind (run row5620Orientation.signs 8 0x72a57590729095a2a29192612190a295a17395a25062a397a297609772a59073a2917290))).map Grid.toRows)
private def box5620_2_gram48_run0 : Option (Grid 12) := box5620_2_gram48_run0Rows.map Grid.ofRows
private theorem box5620_2_gram48_run0_eq : (box5620_2_gram44_right.bind (run row5620Orientation.signs 8 0x72a57590729095a2a29192612190a295a17395a25062a397a297609772a59073a2917290)) = box5620_2_gram48_run0 := by decide +kernel

private def box5620_2_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram48_run0.bind (run row5620Orientation.signs 8 0x72a57590729095a2a29192612190a295a17395a2))).map Grid.toRows)
private def box5620_2_gram48_run8 : Option (Grid 12) := box5620_2_gram48_run8Rows.map Grid.ofRows
private theorem box5620_2_gram48_run8_eq : (box5620_2_gram48_run0.bind (run row5620Orientation.signs 8 0x72a57590729095a2a29192612190a295a17395a2)) = box5620_2_gram48_run8 := by decide +kernel

private def box5620_2_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram48_run8.bind (run row5620Orientation.signs 2 0x72a57590))).map Grid.toRows)
private def box5620_2_gram48_run16 : Option (Grid 12) := box5620_2_gram48_run16Rows.map Grid.ofRows
private theorem box5620_2_gram48_run16_eq : (box5620_2_gram48_run8.bind (run row5620Orientation.signs 2 0x72a57590)) = box5620_2_gram48_run16 := by decide +kernel

private theorem box5620_2_gram48_run : box5620_2_gram44_right.bind (run row5620Orientation.signs 18 0x72a57590729095a2a29192612190a295a17395a25062a397a297609772a59073a2917290) = box5620_2_gram48_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x72a57590729095a2a29192612190a295a17395a25062a397a297609772a59073a2917290 box5620_2_gram48_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x72a57590729095a2a29192612190a295a17395a2 box5620_2_gram48_run8_eq (box5620_2_gram48_run16_eq))

def box5620_2_gram48 : Tree 12 := .close 18 0x72a57590729095a2a29192612190a295a17395a25062a397a297609772a59073a2917290
private theorem box5620_2_gram48_checked : box5620_2_gram48.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram44_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram48_run (by decide +kernel)

def box5620_2_gram44 : Tree 12 := .split 7 0xa176a173a697a397719676939063 7 9 (-86682027774671) box5620_2_gram45 box5620_2_gram48
private theorem box5620_2_gram44_checked : box5620_2_gram44.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram40_right = true :=
  Tree.checkToFrom_split_eq box5620_2_gram44_run box5620_2_gram44_left_eq box5620_2_gram44_right_eq box5620_2_gram45_checked box5620_2_gram48_checked

def box5620_2_gram40 : Tree 12 := .split 1 0x9261 3 9 (-167623954161325) box5620_2_gram41 box5620_2_gram44
private theorem box5620_2_gram40_checked : box5620_2_gram40.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram39_left = true :=
  Tree.checkToFrom_split_eq box5620_2_gram40_run box5620_2_gram40_left_eq box5620_2_gram40_right_eq box5620_2_gram41_checked box5620_2_gram44_checked

private def box5620_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram39_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194))).map Grid.toRows)
private def box5620_2_gram49_run0 : Option (Grid 12) := box5620_2_gram49_run0Rows.map Grid.ofRows
private theorem box5620_2_gram49_run0_eq : (box5620_2_gram39_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194)) = box5620_2_gram49_run0 := by decide +kernel

private theorem box5620_2_gram49_run : box5620_2_gram39_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194) = box5620_2_gram49_run0 :=
  box5620_2_gram49_run0_eq

def box5620_2_gram49 : Tree 12 := .close 6 0x312021868194829198218194
private theorem box5620_2_gram49_checked : box5620_2_gram49.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram49_run (by decide +kernel)

def box5620_2_gram39 : Tree 12 := .split 0 0x0 1 9 (60333092601589) box5620_2_gram40 box5620_2_gram49
private theorem box5620_2_gram39_checked : box5620_2_gram39.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box5620_2_gram39_run box5620_2_gram39_left_eq box5620_2_gram39_right_eq box5620_2_gram40_checked box5620_2_gram49_checked

private def box5620_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram38_right.bind (run row5620Orientation.signs 8 0x769393767693a3979376769390639073))).map Grid.toRows)
private def box5620_2_gram50_run0 : Option (Grid 12) := box5620_2_gram50_run0Rows.map Grid.ofRows
private theorem box5620_2_gram50_run0_eq : (box5620_2_gram38_right.bind (run row5620Orientation.signs 8 0x769393767693a3979376769390639073)) = box5620_2_gram50_run0 := by decide +kernel

private theorem box5620_2_gram50_run : box5620_2_gram38_right.bind (run row5620Orientation.signs 8 0x769393767693a3979376769390639073) = box5620_2_gram50_run0 :=
  box5620_2_gram50_run0_eq

private def box5620_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram50_run0 0 0 1 9 (62591844572375) false).map Grid.toRows)
private def box5620_2_gram50_left : Option (Grid 12) := box5620_2_gram50_leftRows.map Grid.ofRows
private theorem box5620_2_gram50_left_eq : splitChild? row5620Orientation.signs box5620_2_gram50_run0 0 0 1 9 (62591844572375) false = box5620_2_gram50_left := by decide +kernel

private def box5620_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_2_gram50_run0 0 0 1 9 (62591844572375) true).map Grid.toRows)
private def box5620_2_gram50_right : Option (Grid 12) := box5620_2_gram50_rightRows.map Grid.ofRows
private theorem box5620_2_gram50_right_eq : splitChild? row5620Orientation.signs box5620_2_gram50_run0 0 0 1 9 (62591844572375) true = box5620_2_gram50_right := by decide +kernel

private def box5620_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram50_left.bind (run row5620Orientation.signs 8 0x72a5a295a2919261759072902190a176907695a25062a691a29165a7a697a1736073769197617190))).map Grid.toRows)
private def box5620_2_gram51_run0 : Option (Grid 12) := box5620_2_gram51_run0Rows.map Grid.ofRows
private theorem box5620_2_gram51_run0_eq : (box5620_2_gram50_left.bind (run row5620Orientation.signs 8 0x72a5a295a2919261759072902190a176907695a25062a691a29165a7a697a1736073769197617190)) = box5620_2_gram51_run0 := by decide +kernel

private def box5620_2_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram51_run0.bind (run row5620Orientation.signs 8 0x72a5a295a2919261759072902190a176907695a25062a691))).map Grid.toRows)
private def box5620_2_gram51_run8 : Option (Grid 12) := box5620_2_gram51_run8Rows.map Grid.ofRows
private theorem box5620_2_gram51_run8_eq : (box5620_2_gram51_run0.bind (run row5620Orientation.signs 8 0x72a5a295a2919261759072902190a176907695a25062a691)) = box5620_2_gram51_run8 := by decide +kernel

private def box5620_2_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram51_run8.bind (run row5620Orientation.signs 4 0x72a5a295a2919261))).map Grid.toRows)
private def box5620_2_gram51_run16 : Option (Grid 12) := box5620_2_gram51_run16Rows.map Grid.ofRows
private theorem box5620_2_gram51_run16_eq : (box5620_2_gram51_run8.bind (run row5620Orientation.signs 4 0x72a5a295a2919261)) = box5620_2_gram51_run16 := by decide +kernel

private theorem box5620_2_gram51_run : box5620_2_gram50_left.bind (run row5620Orientation.signs 20 0x72a5a295a2919261759072902190a176907695a25062a691a29165a7a697a1736073769197617190) = box5620_2_gram51_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x72a5a295a2919261759072902190a176907695a25062a691a29165a7a697a1736073769197617190 box5620_2_gram51_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x72a5a295a2919261759072902190a176907695a25062a691 box5620_2_gram51_run8_eq (box5620_2_gram51_run16_eq))

def box5620_2_gram51 : Tree 12 := .close 20 0x72a5a295a2919261759072902190a176907695a25062a691a29165a7a697a1736073769197617190
private theorem box5620_2_gram51_checked : box5620_2_gram51.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram50_left = true :=
  Tree.checkToFrom_close_eq box5620_2_gram51_run (by decide +kernel)

private def box5620_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram50_right.bind (run row5620Orientation.signs 6 0x321021868194829198218194))).map Grid.toRows)
private def box5620_2_gram52_run0 : Option (Grid 12) := box5620_2_gram52_run0Rows.map Grid.ofRows
private theorem box5620_2_gram52_run0_eq : (box5620_2_gram50_right.bind (run row5620Orientation.signs 6 0x321021868194829198218194)) = box5620_2_gram52_run0 := by decide +kernel

private theorem box5620_2_gram52_run : box5620_2_gram50_right.bind (run row5620Orientation.signs 6 0x321021868194829198218194) = box5620_2_gram52_run0 :=
  box5620_2_gram52_run0_eq

def box5620_2_gram52 : Tree 12 := .close 6 0x321021868194829198218194
private theorem box5620_2_gram52_checked : box5620_2_gram52.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram50_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram52_run (by decide +kernel)

def box5620_2_gram50 : Tree 12 := .split 8 0x769393767693a3979376769390639073 1 9 (62591844572375) box5620_2_gram51 box5620_2_gram52
private theorem box5620_2_gram50_checked : box5620_2_gram50.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram38_right = true :=
  Tree.checkToFrom_split_eq box5620_2_gram50_run box5620_2_gram50_left_eq box5620_2_gram50_right_eq box5620_2_gram51_checked box5620_2_gram52_checked

def box5620_2_gram38 : Tree 12 := .split 2 0x90739843 7 9 (-63039195157743) box5620_2_gram39 box5620_2_gram50
private theorem box5620_2_gram38_checked : box5620_2_gram38.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram37_left = true :=
  Tree.checkToFrom_split_eq box5620_2_gram38_run box5620_2_gram38_left_eq box5620_2_gram38_right_eq box5620_2_gram39_checked box5620_2_gram50_checked

private def box5620_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram37_right.bind (run row5620Orientation.signs 8 0x321021868194829398329132932121303210918481629832213032968293))).map Grid.toRows)
private def box5620_2_gram53_run0 : Option (Grid 12) := box5620_2_gram53_run0Rows.map Grid.ofRows
private theorem box5620_2_gram53_run0_eq : (box5620_2_gram37_right.bind (run row5620Orientation.signs 8 0x321021868194829398329132932121303210918481629832213032968293)) = box5620_2_gram53_run0 := by decide +kernel

private def box5620_2_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram53_run0.bind (run row5620Orientation.signs 7 0x3210218681948293983291329321))).map Grid.toRows)
private def box5620_2_gram53_run8 : Option (Grid 12) := box5620_2_gram53_run8Rows.map Grid.ofRows
private theorem box5620_2_gram53_run8_eq : (box5620_2_gram53_run0.bind (run row5620Orientation.signs 7 0x3210218681948293983291329321)) = box5620_2_gram53_run8 := by decide +kernel

private theorem box5620_2_gram53_run : box5620_2_gram37_right.bind (run row5620Orientation.signs 15 0x321021868194829398329132932121303210918481629832213032968293) = box5620_2_gram53_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x321021868194829398329132932121303210918481629832213032968293 box5620_2_gram53_run0_eq (box5620_2_gram53_run8_eq)

def box5620_2_gram53 : Tree 12 := .close 15 0x321021868194829398329132932121303210918481629832213032968293
private theorem box5620_2_gram53_checked : box5620_2_gram53.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram37_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram53_run (by decide +kernel)

def box5620_2_gram37 : Tree 12 := .split 0 0x0 3 9 (-130351717463337) box5620_2_gram38 box5620_2_gram53
private theorem box5620_2_gram37_checked : box5620_2_gram37.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram36_left = true :=
  Tree.checkToFrom_split_eq box5620_2_gram37_run box5620_2_gram37_left_eq box5620_2_gram37_right_eq box5620_2_gram38_checked box5620_2_gram53_checked

private def box5620_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_2_gram36_right.bind (run row5620Orientation.signs 5 0x21868194829398329321))).map Grid.toRows)
private def box5620_2_gram54_run0 : Option (Grid 12) := box5620_2_gram54_run0Rows.map Grid.ofRows
private theorem box5620_2_gram54_run0_eq : (box5620_2_gram36_right.bind (run row5620Orientation.signs 5 0x21868194829398329321)) = box5620_2_gram54_run0 := by decide +kernel

private theorem box5620_2_gram54_run : box5620_2_gram36_right.bind (run row5620Orientation.signs 5 0x21868194829398329321) = box5620_2_gram54_run0 :=
  box5620_2_gram54_run0_eq

def box5620_2_gram54 : Tree 12 := .close 5 0x21868194829398329321
private theorem box5620_2_gram54_checked : box5620_2_gram54.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box5620_2_gram54_run (by decide +kernel)

def box5620_2_gram36 : Tree 12 := .split 5 0x60327230213032108263 1 9 (104912655279292) box5620_2_gram37 box5620_2_gram54
private theorem box5620_2_gram36_checked : box5620_2_gram36.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box5620_2_gram36_run box5620_2_gram36_left_eq box5620_2_gram36_right_eq box5620_2_gram37_checked box5620_2_gram54_checked

def box5620_2_gram0 : Tree 12 := .split 19 0x326121303210326121303210326121303210326121303210326121303210a295326121303210 7 9 (-110324860391599) box5620_2_gram1 box5620_2_gram36
private theorem box5620_2_gram0_checked : box5620_2_gram0.checkToFrom row5620Orientation.signs (fun _ => false) box5620_2_start = true :=
  Tree.checkToFrom_split_eq box5620_2_gram0_run box5620_2_gram0_left_eq box5620_2_gram0_right_eq box5620_2_gram1_checked box5620_2_gram36_checked

def box5620_2 : CoherenceTree 12 := .box box5620_2_gram0

theorem box5620_2_checked : box5620_2.withAngles row5620Pattern row5620Orientation.signs row5620Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5620Pattern) (s := row5620Orientation.signs) (cuts := row5620Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box5620_2_gram0)
    box5620_2_start_eq box5620_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
