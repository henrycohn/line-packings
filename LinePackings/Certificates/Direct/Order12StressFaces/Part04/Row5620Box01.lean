module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5620 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5620_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5620Pattern row5620Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box5620_1_start : Option (Grid 12) := box5620_1_startRows.map Grid.ofRows
private theorem box5620_1_start_eq : (some (angleStart row5620Pattern row5620Cuts (204157319045446, 204526754952379))) = box5620_1_start := by decide +kernel

private def box5620_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_start.bind (run row5620Orientation.signs 8 0x3261213032103261213032103261213032102130321032612130321072a5a295326121303210))).map Grid.toRows)
private def box5620_1_gram0_run0 : Option (Grid 12) := box5620_1_gram0_run0Rows.map Grid.ofRows
private theorem box5620_1_gram0_run0_eq : (box5620_1_start.bind (run row5620Orientation.signs 8 0x3261213032103261213032103261213032102130321032612130321072a5a295326121303210)) = box5620_1_gram0_run0 := by decide +kernel

private def box5620_1_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram0_run0.bind (run row5620Orientation.signs 8 0x32612130321032612130321032612130321021303210))).map Grid.toRows)
private def box5620_1_gram0_run8 : Option (Grid 12) := box5620_1_gram0_run8Rows.map Grid.ofRows
private theorem box5620_1_gram0_run8_eq : (box5620_1_gram0_run0.bind (run row5620Orientation.signs 8 0x32612130321032612130321032612130321021303210)) = box5620_1_gram0_run8 := by decide +kernel

private def box5620_1_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram0_run8.bind (run row5620Orientation.signs 3 0x326121303210))).map Grid.toRows)
private def box5620_1_gram0_run16 : Option (Grid 12) := box5620_1_gram0_run16Rows.map Grid.ofRows
private theorem box5620_1_gram0_run16_eq : (box5620_1_gram0_run8.bind (run row5620Orientation.signs 3 0x326121303210)) = box5620_1_gram0_run16 := by decide +kernel

private theorem box5620_1_gram0_run : box5620_1_start.bind (run row5620Orientation.signs 19 0x3261213032103261213032103261213032102130321032612130321072a5a295326121303210) = box5620_1_gram0_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x3261213032103261213032103261213032102130321032612130321072a5a295326121303210 box5620_1_gram0_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x32612130321032612130321032612130321021303210 box5620_1_gram0_run8_eq (box5620_1_gram0_run16_eq))

private def box5620_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram0_run16 0 0 7 9 (-109603744591010) false).map Grid.toRows)
private def box5620_1_gram0_left : Option (Grid 12) := box5620_1_gram0_leftRows.map Grid.ofRows
private theorem box5620_1_gram0_left_eq : splitChild? row5620Orientation.signs box5620_1_gram0_run16 0 0 7 9 (-109603744591010) false = box5620_1_gram0_left := by decide +kernel

private def box5620_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram0_run16 0 0 7 9 (-109603744591010) true).map Grid.toRows)
private def box5620_1_gram0_right : Option (Grid 12) := box5620_1_gram0_rightRows.map Grid.ofRows
private theorem box5620_1_gram0_right_eq : splitChild? row5620Orientation.signs box5620_1_gram0_run16 0 0 7 9 (-109603744591010) true = box5620_1_gram0_right := by decide +kernel

private def box5620_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram0_left.bind (run row5620Orientation.signs 8 0x723032102130321032612130321050626032326121303210326121303210))).map Grid.toRows)
private def box5620_1_gram1_run0 : Option (Grid 12) := box5620_1_gram1_run0Rows.map Grid.ofRows
private theorem box5620_1_gram1_run0_eq : (box5620_1_gram0_left.bind (run row5620Orientation.signs 8 0x723032102130321032612130321050626032326121303210326121303210)) = box5620_1_gram1_run0 := by decide +kernel

private def box5620_1_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram1_run0.bind (run row5620Orientation.signs 7 0x7230321021303210326121303210))).map Grid.toRows)
private def box5620_1_gram1_run8 : Option (Grid 12) := box5620_1_gram1_run8Rows.map Grid.ofRows
private theorem box5620_1_gram1_run8_eq : (box5620_1_gram1_run0.bind (run row5620Orientation.signs 7 0x7230321021303210326121303210)) = box5620_1_gram1_run8 := by decide +kernel

private theorem box5620_1_gram1_run : box5620_1_gram0_left.bind (run row5620Orientation.signs 15 0x723032102130321032612130321050626032326121303210326121303210) = box5620_1_gram1_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x723032102130321032612130321050626032326121303210326121303210 box5620_1_gram1_run0_eq (box5620_1_gram1_run8_eq)

private def box5620_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram1_run8 0 0 1 9 (104544126555601) false).map Grid.toRows)
private def box5620_1_gram1_left : Option (Grid 12) := box5620_1_gram1_leftRows.map Grid.ofRows
private theorem box5620_1_gram1_left_eq : splitChild? row5620Orientation.signs box5620_1_gram1_run8 0 0 1 9 (104544126555601) false = box5620_1_gram1_left := by decide +kernel

private def box5620_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram1_run8 0 0 1 9 (104544126555601) true).map Grid.toRows)
private def box5620_1_gram1_right : Option (Grid 12) := box5620_1_gram1_rightRows.map Grid.ofRows
private theorem box5620_1_gram1_right_eq : splitChild? row5620Orientation.signs box5620_1_gram1_run8 0 0 1 9 (104544126555601) true = box5620_1_gram1_right := by decide +kernel

private theorem box5620_1_gram2_run : box5620_1_gram1_left.bind (run row5620Orientation.signs 0 0x0) = box5620_1_gram1_left :=
  run_from_zero row5620Orientation.signs 0 box5620_1_gram1_left

private def box5620_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram1_left 0 0 3 9 (-130982063412074) false).map Grid.toRows)
private def box5620_1_gram2_left : Option (Grid 12) := box5620_1_gram2_leftRows.map Grid.ofRows
private theorem box5620_1_gram2_left_eq : splitChild? row5620Orientation.signs box5620_1_gram1_left 0 0 3 9 (-130982063412074) false = box5620_1_gram2_left := by decide +kernel

private def box5620_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram1_left 0 0 3 9 (-130982063412074) true).map Grid.toRows)
private def box5620_1_gram2_right : Option (Grid 12) := box5620_1_gram2_rightRows.map Grid.ofRows
private theorem box5620_1_gram2_right_eq : splitChild? row5620Orientation.signs box5620_1_gram1_left 0 0 3 9 (-130982063412074) true = box5620_1_gram2_right := by decide +kernel

private def box5620_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram2_left.bind (run row5620Orientation.signs 1 0x9843))).map Grid.toRows)
private def box5620_1_gram3_run0 : Option (Grid 12) := box5620_1_gram3_run0Rows.map Grid.ofRows
private theorem box5620_1_gram3_run0_eq : (box5620_1_gram2_left.bind (run row5620Orientation.signs 1 0x9843)) = box5620_1_gram3_run0 := by decide +kernel

private theorem box5620_1_gram3_run : box5620_1_gram2_left.bind (run row5620Orientation.signs 1 0x9843) = box5620_1_gram3_run0 :=
  box5620_1_gram3_run0_eq

private def box5620_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram3_run0 0 0 7 9 (-157065249771695) false).map Grid.toRows)
private def box5620_1_gram3_left : Option (Grid 12) := box5620_1_gram3_leftRows.map Grid.ofRows
private theorem box5620_1_gram3_left_eq : splitChild? row5620Orientation.signs box5620_1_gram3_run0 0 0 7 9 (-157065249771695) false = box5620_1_gram3_left := by decide +kernel

private def box5620_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram3_run0 0 0 7 9 (-157065249771695) true).map Grid.toRows)
private def box5620_1_gram3_right : Option (Grid 12) := box5620_1_gram3_rightRows.map Grid.ofRows
private theorem box5620_1_gram3_right_eq : splitChild? row5620Orientation.signs box5620_1_gram3_run0 0 0 7 9 (-157065249771695) true = box5620_1_gram3_right := by decide +kernel

private theorem box5620_1_gram4_run : box5620_1_gram3_left.bind (run row5620Orientation.signs 0 0x0) = box5620_1_gram3_left :=
  run_from_zero row5620Orientation.signs 0 box5620_1_gram3_left

private def box5620_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram3_left 0 0 1 9 (59612430392620) false).map Grid.toRows)
private def box5620_1_gram4_left : Option (Grid 12) := box5620_1_gram4_leftRows.map Grid.ofRows
private theorem box5620_1_gram4_left_eq : splitChild? row5620Orientation.signs box5620_1_gram3_left 0 0 1 9 (59612430392620) false = box5620_1_gram4_left := by decide +kernel

private def box5620_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram3_left 0 0 1 9 (59612430392620) true).map Grid.toRows)
private def box5620_1_gram4_right : Option (Grid 12) := box5620_1_gram4_rightRows.map Grid.ofRows
private theorem box5620_1_gram4_right_eq : splitChild? row5620Orientation.signs box5620_1_gram3_left 0 0 1 9 (59612430392620) true = box5620_1_gram4_right := by decide +kernel

private def box5620_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram4_left.bind (run row5620Orientation.signs 2 0x72a99261))).map Grid.toRows)
private def box5620_1_gram5_run0 : Option (Grid 12) := box5620_1_gram5_run0Rows.map Grid.ofRows
private theorem box5620_1_gram5_run0_eq : (box5620_1_gram4_left.bind (run row5620Orientation.signs 2 0x72a99261)) = box5620_1_gram5_run0 := by decide +kernel

private theorem box5620_1_gram5_run : box5620_1_gram4_left.bind (run row5620Orientation.signs 2 0x72a99261) = box5620_1_gram5_run0 :=
  box5620_1_gram5_run0_eq

private def box5620_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram5_run0 0 0 3 9 (-167754409182227) false).map Grid.toRows)
private def box5620_1_gram5_left : Option (Grid 12) := box5620_1_gram5_leftRows.map Grid.ofRows
private theorem box5620_1_gram5_left_eq : splitChild? row5620Orientation.signs box5620_1_gram5_run0 0 0 3 9 (-167754409182227) false = box5620_1_gram5_left := by decide +kernel

private def box5620_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram5_run0 0 0 3 9 (-167754409182227) true).map Grid.toRows)
private def box5620_1_gram5_right : Option (Grid 12) := box5620_1_gram5_rightRows.map Grid.ofRows
private theorem box5620_1_gram5_right_eq : splitChild? row5620Orientation.signs box5620_1_gram5_run0 0 0 3 9 (-167754409182227) true = box5620_1_gram5_right := by decide +kernel

private def box5620_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram5_left.bind (run row5620Orientation.signs 4 0x7293726376939063))).map Grid.toRows)
private def box5620_1_gram6_run0 : Option (Grid 12) := box5620_1_gram6_run0Rows.map Grid.ofRows
private theorem box5620_1_gram6_run0_eq : (box5620_1_gram5_left.bind (run row5620Orientation.signs 4 0x7293726376939063)) = box5620_1_gram6_run0 := by decide +kernel

private theorem box5620_1_gram6_run : box5620_1_gram5_left.bind (run row5620Orientation.signs 4 0x7293726376939063) = box5620_1_gram6_run0 :=
  box5620_1_gram6_run0_eq

private def box5620_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram6_run0 0 0 7 9 (-180796002362037) false).map Grid.toRows)
private def box5620_1_gram6_left : Option (Grid 12) := box5620_1_gram6_leftRows.map Grid.ofRows
private theorem box5620_1_gram6_left_eq : splitChild? row5620Orientation.signs box5620_1_gram6_run0 0 0 7 9 (-180796002362037) false = box5620_1_gram6_left := by decide +kernel

private def box5620_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram6_run0 0 0 7 9 (-180796002362037) true).map Grid.toRows)
private def box5620_1_gram6_right : Option (Grid 12) := box5620_1_gram6_rightRows.map Grid.ofRows
private theorem box5620_1_gram6_right_eq : splitChild? row5620Orientation.signs box5620_1_gram6_run0 0 0 7 9 (-180796002362037) true = box5620_1_gram6_right := by decide +kernel

private def box5620_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram6_left.bind (run row5620Orientation.signs 3 0x9043937272a9))).map Grid.toRows)
private def box5620_1_gram7_run0 : Option (Grid 12) := box5620_1_gram7_run0Rows.map Grid.ofRows
private theorem box5620_1_gram7_run0_eq : (box5620_1_gram6_left.bind (run row5620Orientation.signs 3 0x9043937272a9)) = box5620_1_gram7_run0 := by decide +kernel

private theorem box5620_1_gram7_run : box5620_1_gram6_left.bind (run row5620Orientation.signs 3 0x9043937272a9) = box5620_1_gram7_run0 :=
  box5620_1_gram7_run0_eq

def box5620_1_gram7 : Tree 12 := .close 3 0x9043937272a9
private theorem box5620_1_gram7_checked : box5620_1_gram7.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box5620_1_gram7_run (by decide +kernel)

private def box5620_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram6_right.bind (run row5620Orientation.signs 8 0x9372973292617290219072a932973296a295927395a2907292613261219072a9a297a29595a29072729072a9a29790727290))).map Grid.toRows)
private def box5620_1_gram8_run0 : Option (Grid 12) := box5620_1_gram8_run0Rows.map Grid.ofRows
private theorem box5620_1_gram8_run0_eq : (box5620_1_gram6_right.bind (run row5620Orientation.signs 8 0x9372973292617290219072a932973296a295927395a2907292613261219072a9a297a29595a29072729072a9a29790727290)) = box5620_1_gram8_run0 := by decide +kernel

private def box5620_1_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram8_run0.bind (run row5620Orientation.signs 8 0x9372973292617290219072a932973296a295927395a2907292613261219072a9a297))).map Grid.toRows)
private def box5620_1_gram8_run8 : Option (Grid 12) := box5620_1_gram8_run8Rows.map Grid.ofRows
private theorem box5620_1_gram8_run8_eq : (box5620_1_gram8_run0.bind (run row5620Orientation.signs 8 0x9372973292617290219072a932973296a295927395a2907292613261219072a9a297)) = box5620_1_gram8_run8 := by decide +kernel

private def box5620_1_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram8_run8.bind (run row5620Orientation.signs 8 0x9372973292617290219072a932973296a295))).map Grid.toRows)
private def box5620_1_gram8_run16 : Option (Grid 12) := box5620_1_gram8_run16Rows.map Grid.ofRows
private theorem box5620_1_gram8_run16_eq : (box5620_1_gram8_run8.bind (run row5620Orientation.signs 8 0x9372973292617290219072a932973296a295)) = box5620_1_gram8_run16 := by decide +kernel

private def box5620_1_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram8_run16.bind (run row5620Orientation.signs 1 0x9372))).map Grid.toRows)
private def box5620_1_gram8_run24 : Option (Grid 12) := box5620_1_gram8_run24Rows.map Grid.ofRows
private theorem box5620_1_gram8_run24_eq : (box5620_1_gram8_run16.bind (run row5620Orientation.signs 1 0x9372)) = box5620_1_gram8_run24 := by decide +kernel

private theorem box5620_1_gram8_run : box5620_1_gram6_right.bind (run row5620Orientation.signs 25 0x9372973292617290219072a932973296a295927395a2907292613261219072a9a297a29595a29072729072a9a29790727290) = box5620_1_gram8_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x9372973292617290219072a932973296a295927395a2907292613261219072a9a297a29595a29072729072a9a29790727290 box5620_1_gram8_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x9372973292617290219072a932973296a295927395a2907292613261219072a9a297 box5620_1_gram8_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x9372973292617290219072a932973296a295 box5620_1_gram8_run16_eq (box5620_1_gram8_run24_eq)))

def box5620_1_gram8 : Tree 12 := .close 25 0x9372973292617290219072a932973296a295927395a2907292613261219072a9a297a29595a29072729072a9a29790727290
private theorem box5620_1_gram8_checked : box5620_1_gram8.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box5620_1_gram8_run (by decide +kernel)

def box5620_1_gram6 : Tree 12 := .split 4 0x7293726376939063 7 9 (-180796002362037) box5620_1_gram7 box5620_1_gram8
private theorem box5620_1_gram6_checked : box5620_1_gram6.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box5620_1_gram6_run box5620_1_gram6_left_eq box5620_1_gram6_right_eq box5620_1_gram7_checked box5620_1_gram8_checked

private def box5620_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram5_right.bind (run row5620Orientation.signs 1 0x7293))).map Grid.toRows)
private def box5620_1_gram9_run0 : Option (Grid 12) := box5620_1_gram9_run0Rows.map Grid.ofRows
private theorem box5620_1_gram9_run0_eq : (box5620_1_gram5_right.bind (run row5620Orientation.signs 1 0x7293)) = box5620_1_gram9_run0 := by decide +kernel

private theorem box5620_1_gram9_run : box5620_1_gram5_right.bind (run row5620Orientation.signs 1 0x7293) = box5620_1_gram9_run0 :=
  box5620_1_gram9_run0_eq

private def box5620_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram9_run0 0 0 7 9 (-180796002362037) false).map Grid.toRows)
private def box5620_1_gram9_left : Option (Grid 12) := box5620_1_gram9_leftRows.map Grid.ofRows
private theorem box5620_1_gram9_left_eq : splitChild? row5620Orientation.signs box5620_1_gram9_run0 0 0 7 9 (-180796002362037) false = box5620_1_gram9_left := by decide +kernel

private def box5620_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram9_run0 0 0 7 9 (-180796002362037) true).map Grid.toRows)
private def box5620_1_gram9_right : Option (Grid 12) := box5620_1_gram9_rightRows.map Grid.ofRows
private theorem box5620_1_gram9_right_eq : splitChild? row5620Orientation.signs box5620_1_gram9_run0 0 0 7 9 (-180796002362037) true = box5620_1_gram9_right := by decide +kernel

private def box5620_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram9_left.bind (run row5620Orientation.signs 8 0x716271322130321072a93297a295769395a293729261213072a9a2973297a29595a272a9a297))).map Grid.toRows)
private def box5620_1_gram10_run0 : Option (Grid 12) := box5620_1_gram10_run0Rows.map Grid.ofRows
private theorem box5620_1_gram10_run0_eq : (box5620_1_gram9_left.bind (run row5620Orientation.signs 8 0x716271322130321072a93297a295769395a293729261213072a9a2973297a29595a272a9a297)) = box5620_1_gram10_run0 := by decide +kernel

private def box5620_1_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram10_run0.bind (run row5620Orientation.signs 8 0x716271322130321072a93297a295769395a293729261))).map Grid.toRows)
private def box5620_1_gram10_run8 : Option (Grid 12) := box5620_1_gram10_run8Rows.map Grid.ofRows
private theorem box5620_1_gram10_run8_eq : (box5620_1_gram10_run0.bind (run row5620Orientation.signs 8 0x716271322130321072a93297a295769395a293729261)) = box5620_1_gram10_run8 := by decide +kernel

private def box5620_1_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram10_run8.bind (run row5620Orientation.signs 3 0x716271322130))).map Grid.toRows)
private def box5620_1_gram10_run16 : Option (Grid 12) := box5620_1_gram10_run16Rows.map Grid.ofRows
private theorem box5620_1_gram10_run16_eq : (box5620_1_gram10_run8.bind (run row5620Orientation.signs 3 0x716271322130)) = box5620_1_gram10_run16 := by decide +kernel

private theorem box5620_1_gram10_run : box5620_1_gram9_left.bind (run row5620Orientation.signs 19 0x716271322130321072a93297a295769395a293729261213072a9a2973297a29595a272a9a297) = box5620_1_gram10_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x716271322130321072a93297a295769395a293729261213072a9a2973297a29595a272a9a297 box5620_1_gram10_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x716271322130321072a93297a295769395a293729261 box5620_1_gram10_run8_eq (box5620_1_gram10_run16_eq))

def box5620_1_gram10 : Tree 12 := .close 19 0x716271322130321072a93297a295769395a293729261213072a9a2973297a29595a272a9a297
private theorem box5620_1_gram10_checked : box5620_1_gram10.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box5620_1_gram10_run (by decide +kernel)

private def box5620_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram9_right.bind (run row5620Orientation.signs 8 0x9372321072a9a29595a292612130a29732977293))).map Grid.toRows)
private def box5620_1_gram11_run0 : Option (Grid 12) := box5620_1_gram11_run0Rows.map Grid.ofRows
private theorem box5620_1_gram11_run0_eq : (box5620_1_gram9_right.bind (run row5620Orientation.signs 8 0x9372321072a9a29595a292612130a29732977293)) = box5620_1_gram11_run0 := by decide +kernel

private def box5620_1_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram11_run0.bind (run row5620Orientation.signs 2 0x93723210))).map Grid.toRows)
private def box5620_1_gram11_run8 : Option (Grid 12) := box5620_1_gram11_run8Rows.map Grid.ofRows
private theorem box5620_1_gram11_run8_eq : (box5620_1_gram11_run0.bind (run row5620Orientation.signs 2 0x93723210)) = box5620_1_gram11_run8 := by decide +kernel

private theorem box5620_1_gram11_run : box5620_1_gram9_right.bind (run row5620Orientation.signs 10 0x9372321072a9a29595a292612130a29732977293) = box5620_1_gram11_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x9372321072a9a29595a292612130a29732977293 box5620_1_gram11_run0_eq (box5620_1_gram11_run8_eq)

def box5620_1_gram11 : Tree 12 := .close 10 0x9372321072a9a29595a292612130a29732977293
private theorem box5620_1_gram11_checked : box5620_1_gram11.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box5620_1_gram11_run (by decide +kernel)

def box5620_1_gram9 : Tree 12 := .split 1 0x7293 7 9 (-180796002362037) box5620_1_gram10 box5620_1_gram11
private theorem box5620_1_gram9_checked : box5620_1_gram9.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box5620_1_gram9_run box5620_1_gram9_left_eq box5620_1_gram9_right_eq box5620_1_gram10_checked box5620_1_gram11_checked

def box5620_1_gram5 : Tree 12 := .split 2 0x72a99261 3 9 (-167754409182227) box5620_1_gram6 box5620_1_gram9
private theorem box5620_1_gram5_checked : box5620_1_gram5.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box5620_1_gram5_run box5620_1_gram5_left_eq box5620_1_gram5_right_eq box5620_1_gram6_checked box5620_1_gram9_checked

private def box5620_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram4_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194))).map Grid.toRows)
private def box5620_1_gram12_run0 : Option (Grid 12) := box5620_1_gram12_run0Rows.map Grid.ofRows
private theorem box5620_1_gram12_run0_eq : (box5620_1_gram4_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194)) = box5620_1_gram12_run0 := by decide +kernel

private theorem box5620_1_gram12_run : box5620_1_gram4_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194) = box5620_1_gram12_run0 :=
  box5620_1_gram12_run0_eq

def box5620_1_gram12 : Tree 12 := .close 6 0x312021868194829198218194
private theorem box5620_1_gram12_checked : box5620_1_gram12.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box5620_1_gram12_run (by decide +kernel)

def box5620_1_gram4 : Tree 12 := .split 0 0x0 1 9 (59612430392620) box5620_1_gram5 box5620_1_gram12
private theorem box5620_1_gram4_checked : box5620_1_gram4.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box5620_1_gram4_run box5620_1_gram4_left_eq box5620_1_gram4_right_eq box5620_1_gram5_checked box5620_1_gram12_checked

private theorem box5620_1_gram13_run : box5620_1_gram3_right.bind (run row5620Orientation.signs 0 0x0) = box5620_1_gram3_right :=
  run_from_zero row5620Orientation.signs 0 box5620_1_gram3_right

private def box5620_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram3_right 0 0 1 9 (59612430392620) false).map Grid.toRows)
private def box5620_1_gram13_left : Option (Grid 12) := box5620_1_gram13_leftRows.map Grid.ofRows
private theorem box5620_1_gram13_left_eq : splitChild? row5620Orientation.signs box5620_1_gram3_right 0 0 1 9 (59612430392620) false = box5620_1_gram13_left := by decide +kernel

private def box5620_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram3_right 0 0 1 9 (59612430392620) true).map Grid.toRows)
private def box5620_1_gram13_right : Option (Grid 12) := box5620_1_gram13_rightRows.map Grid.ofRows
private theorem box5620_1_gram13_right_eq : splitChild? row5620Orientation.signs box5620_1_gram3_right 0 0 1 9 (59612430392620) true = box5620_1_gram13_right := by decide +kernel

private def box5620_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram13_left.bind (run row5620Orientation.signs 2 0x72a99261))).map Grid.toRows)
private def box5620_1_gram14_run0 : Option (Grid 12) := box5620_1_gram14_run0Rows.map Grid.ofRows
private theorem box5620_1_gram14_run0_eq : (box5620_1_gram13_left.bind (run row5620Orientation.signs 2 0x72a99261)) = box5620_1_gram14_run0 := by decide +kernel

private theorem box5620_1_gram14_run : box5620_1_gram13_left.bind (run row5620Orientation.signs 2 0x72a99261) = box5620_1_gram14_run0 :=
  box5620_1_gram14_run0_eq

private def box5620_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram14_run0 0 0 3 9 (-167754409182227) false).map Grid.toRows)
private def box5620_1_gram14_left : Option (Grid 12) := box5620_1_gram14_leftRows.map Grid.ofRows
private theorem box5620_1_gram14_left_eq : splitChild? row5620Orientation.signs box5620_1_gram14_run0 0 0 3 9 (-167754409182227) false = box5620_1_gram14_left := by decide +kernel

private def box5620_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram14_run0 0 0 3 9 (-167754409182227) true).map Grid.toRows)
private def box5620_1_gram14_right : Option (Grid 12) := box5620_1_gram14_rightRows.map Grid.ofRows
private theorem box5620_1_gram14_right_eq : splitChild? row5620Orientation.signs box5620_1_gram14_run0 0 0 3 9 (-167754409182227) true = box5620_1_gram14_right := by decide +kernel

private def box5620_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram14_left.bind (run row5620Orientation.signs 8 0x72a9a297a29595a2729072a9a297a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a27290a29772a9926191737163a0637290a697a39776939063))).map Grid.toRows)
private def box5620_1_gram15_run0 : Option (Grid 12) := box5620_1_gram15_run0Rows.map Grid.ofRows
private theorem box5620_1_gram15_run0_eq : (box5620_1_gram14_left.bind (run row5620Orientation.signs 8 0x72a9a297a29595a2729072a9a297a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a27290a29772a9926191737163a0637290a697a39776939063)) = box5620_1_gram15_run0 := by decide +kernel

private def box5620_1_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram15_run0.bind (run row5620Orientation.signs 8 0x72a9a297a29595a2729072a9a297a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a27290a29772a99261))).map Grid.toRows)
private def box5620_1_gram15_run8 : Option (Grid 12) := box5620_1_gram15_run8Rows.map Grid.ofRows
private theorem box5620_1_gram15_run8_eq : (box5620_1_gram15_run0.bind (run row5620Orientation.signs 8 0x72a9a297a29595a2729072a9a297a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a27290a29772a99261)) = box5620_1_gram15_run8 := by decide +kernel

private def box5620_1_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram15_run8.bind (run row5620Orientation.signs 8 0x72a9a297a29595a2729072a9a297a29595a2907272a9a297a29595a272a9a297a29595a2))).map Grid.toRows)
private def box5620_1_gram15_run16 : Option (Grid 12) := box5620_1_gram15_run16Rows.map Grid.ofRows
private theorem box5620_1_gram15_run16_eq : (box5620_1_gram15_run8.bind (run row5620Orientation.signs 8 0x72a9a297a29595a2729072a9a297a29595a2907272a9a297a29595a272a9a297a29595a2)) = box5620_1_gram15_run16 := by decide +kernel

private def box5620_1_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram15_run16.bind (run row5620Orientation.signs 8 0x72a9a297a29595a2729072a9a297a29595a29072))).map Grid.toRows)
private def box5620_1_gram15_run24 : Option (Grid 12) := box5620_1_gram15_run24Rows.map Grid.ofRows
private theorem box5620_1_gram15_run24_eq : (box5620_1_gram15_run16.bind (run row5620Orientation.signs 8 0x72a9a297a29595a2729072a9a297a29595a29072)) = box5620_1_gram15_run24 := by decide +kernel

private def box5620_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram15_run24.bind (run row5620Orientation.signs 2 0x72a9a297))).map Grid.toRows)
private def box5620_1_gram15_run32 : Option (Grid 12) := box5620_1_gram15_run32Rows.map Grid.ofRows
private theorem box5620_1_gram15_run32_eq : (box5620_1_gram15_run24.bind (run row5620Orientation.signs 2 0x72a9a297)) = box5620_1_gram15_run32 := by decide +kernel

private theorem box5620_1_gram15_run : box5620_1_gram14_left.bind (run row5620Orientation.signs 34 0x72a9a297a29595a2729072a9a297a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a27290a29772a9926191737163a0637290a697a39776939063) = box5620_1_gram15_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x72a9a297a29595a2729072a9a297a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a27290a29772a9926191737163a0637290a697a39776939063 box5620_1_gram15_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x72a9a297a29595a2729072a9a297a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a27290a29772a99261 box5620_1_gram15_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x72a9a297a29595a2729072a9a297a29595a2907272a9a297a29595a272a9a297a29595a2 box5620_1_gram15_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x72a9a297a29595a2729072a9a297a29595a29072 box5620_1_gram15_run24_eq (box5620_1_gram15_run32_eq))))

private def box5620_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram15_run32 0 0 7 9 (-133334497181353) false).map Grid.toRows)
private def box5620_1_gram15_left : Option (Grid 12) := box5620_1_gram15_leftRows.map Grid.ofRows
private theorem box5620_1_gram15_left_eq : splitChild? row5620Orientation.signs box5620_1_gram15_run32 0 0 7 9 (-133334497181353) false = box5620_1_gram15_left := by decide +kernel

private def box5620_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram15_run32 0 0 7 9 (-133334497181353) true).map Grid.toRows)
private def box5620_1_gram15_right : Option (Grid 12) := box5620_1_gram15_rightRows.map Grid.ofRows
private theorem box5620_1_gram15_right_eq : splitChild? row5620Orientation.signs box5620_1_gram15_run32 0 0 7 9 (-133334497181353) true = box5620_1_gram15_right := by decide +kernel

private def box5620_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram15_left.bind (run row5620Orientation.signs 8 0xa2919261a1902190a2706130a12072a992a7a097a295917395a27192a09270929072607292619031729072a9a297a2957693917395a271929072))).map Grid.toRows)
private def box5620_1_gram16_run0 : Option (Grid 12) := box5620_1_gram16_run0Rows.map Grid.ofRows
private theorem box5620_1_gram16_run0_eq : (box5620_1_gram15_left.bind (run row5620Orientation.signs 8 0xa2919261a1902190a2706130a12072a992a7a097a295917395a27192a09270929072607292619031729072a9a297a2957693917395a271929072)) = box5620_1_gram16_run0 := by decide +kernel

private def box5620_1_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram16_run0.bind (run row5620Orientation.signs 8 0xa2919261a1902190a2706130a12072a992a7a097a295917395a27192a092709290726072926190317290))).map Grid.toRows)
private def box5620_1_gram16_run8 : Option (Grid 12) := box5620_1_gram16_run8Rows.map Grid.ofRows
private theorem box5620_1_gram16_run8_eq : (box5620_1_gram16_run0.bind (run row5620Orientation.signs 8 0xa2919261a1902190a2706130a12072a992a7a097a295917395a27192a092709290726072926190317290)) = box5620_1_gram16_run8 := by decide +kernel

private def box5620_1_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram16_run8.bind (run row5620Orientation.signs 8 0xa2919261a1902190a2706130a12072a992a7a097a295917395a2))).map Grid.toRows)
private def box5620_1_gram16_run16 : Option (Grid 12) := box5620_1_gram16_run16Rows.map Grid.ofRows
private theorem box5620_1_gram16_run16_eq : (box5620_1_gram16_run8.bind (run row5620Orientation.signs 8 0xa2919261a1902190a2706130a12072a992a7a097a295917395a2)) = box5620_1_gram16_run16 := by decide +kernel

private def box5620_1_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram16_run16.bind (run row5620Orientation.signs 5 0xa2919261a1902190a270))).map Grid.toRows)
private def box5620_1_gram16_run24 : Option (Grid 12) := box5620_1_gram16_run24Rows.map Grid.ofRows
private theorem box5620_1_gram16_run24_eq : (box5620_1_gram16_run16.bind (run row5620Orientation.signs 5 0xa2919261a1902190a270)) = box5620_1_gram16_run24 := by decide +kernel

private theorem box5620_1_gram16_run : box5620_1_gram15_left.bind (run row5620Orientation.signs 29 0xa2919261a1902190a2706130a12072a992a7a097a295917395a27192a09270929072607292619031729072a9a297a2957693917395a271929072) = box5620_1_gram16_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0xa2919261a1902190a2706130a12072a992a7a097a295917395a27192a09270929072607292619031729072a9a297a2957693917395a271929072 box5620_1_gram16_run0_eq (run_from_eq row5620Orientation.signs 8 13 0xa2919261a1902190a2706130a12072a992a7a097a295917395a27192a092709290726072926190317290 box5620_1_gram16_run8_eq (run_from_eq row5620Orientation.signs 8 5 0xa2919261a1902190a2706130a12072a992a7a097a295917395a2 box5620_1_gram16_run16_eq (box5620_1_gram16_run24_eq)))

def box5620_1_gram16 : Tree 12 := .close 29 0xa2919261a1902190a2706130a12072a992a7a097a295917395a27192a09270929072607292619031729072a9a297a2957693917395a271929072
private theorem box5620_1_gram16_checked : box5620_1_gram16.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box5620_1_gram16_run (by decide +kernel)

private def box5620_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram15_right.bind (run row5620Orientation.signs 8 0x95a09570756097209520652072a95097a295907395a250a2a09270929072a2919261a1902190a120a09760979073a0929072))).map Grid.toRows)
private def box5620_1_gram17_run0 : Option (Grid 12) := box5620_1_gram17_run0Rows.map Grid.ofRows
private theorem box5620_1_gram17_run0_eq : (box5620_1_gram15_right.bind (run row5620Orientation.signs 8 0x95a09570756097209520652072a95097a295907395a250a2a09270929072a2919261a1902190a120a09760979073a0929072)) = box5620_1_gram17_run0 := by decide +kernel

private def box5620_1_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram17_run0.bind (run row5620Orientation.signs 8 0x95a09570756097209520652072a95097a295907395a250a2a09270929072a2919261))).map Grid.toRows)
private def box5620_1_gram17_run8 : Option (Grid 12) := box5620_1_gram17_run8Rows.map Grid.ofRows
private theorem box5620_1_gram17_run8_eq : (box5620_1_gram17_run0.bind (run row5620Orientation.signs 8 0x95a09570756097209520652072a95097a295907395a250a2a09270929072a2919261)) = box5620_1_gram17_run8 := by decide +kernel

private def box5620_1_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram17_run8.bind (run row5620Orientation.signs 8 0x95a09570756097209520652072a95097a295))).map Grid.toRows)
private def box5620_1_gram17_run16 : Option (Grid 12) := box5620_1_gram17_run16Rows.map Grid.ofRows
private theorem box5620_1_gram17_run16_eq : (box5620_1_gram17_run8.bind (run row5620Orientation.signs 8 0x95a09570756097209520652072a95097a295)) = box5620_1_gram17_run16 := by decide +kernel

private def box5620_1_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram17_run16.bind (run row5620Orientation.signs 1 0x95a0))).map Grid.toRows)
private def box5620_1_gram17_run24 : Option (Grid 12) := box5620_1_gram17_run24Rows.map Grid.ofRows
private theorem box5620_1_gram17_run24_eq : (box5620_1_gram17_run16.bind (run row5620Orientation.signs 1 0x95a0)) = box5620_1_gram17_run24 := by decide +kernel

private theorem box5620_1_gram17_run : box5620_1_gram15_right.bind (run row5620Orientation.signs 25 0x95a09570756097209520652072a95097a295907395a250a2a09270929072a2919261a1902190a120a09760979073a0929072) = box5620_1_gram17_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x95a09570756097209520652072a95097a295907395a250a2a09270929072a2919261a1902190a120a09760979073a0929072 box5620_1_gram17_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x95a09570756097209520652072a95097a295907395a250a2a09270929072a2919261 box5620_1_gram17_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x95a09570756097209520652072a95097a295 box5620_1_gram17_run16_eq (box5620_1_gram17_run24_eq)))

def box5620_1_gram17 : Tree 12 := .close 25 0x95a09570756097209520652072a95097a295907395a250a2a09270929072a2919261a1902190a120a09760979073a0929072
private theorem box5620_1_gram17_checked : box5620_1_gram17.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box5620_1_gram17_run (by decide +kernel)

def box5620_1_gram15 : Tree 12 := .split 34 0x72a9a297a29595a2729072a9a297a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a27290a29772a9926191737163a0637290a697a39776939063 7 9 (-133334497181353) box5620_1_gram16 box5620_1_gram17
private theorem box5620_1_gram15_checked : box5620_1_gram15.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box5620_1_gram15_run box5620_1_gram15_left_eq box5620_1_gram15_right_eq box5620_1_gram16_checked box5620_1_gram17_checked

private def box5620_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram14_right.bind (run row5620Orientation.signs 6 0xa063a697a397769372939063))).map Grid.toRows)
private def box5620_1_gram18_run0 : Option (Grid 12) := box5620_1_gram18_run0Rows.map Grid.ofRows
private theorem box5620_1_gram18_run0_eq : (box5620_1_gram14_right.bind (run row5620Orientation.signs 6 0xa063a697a397769372939063)) = box5620_1_gram18_run0 := by decide +kernel

private theorem box5620_1_gram18_run : box5620_1_gram14_right.bind (run row5620Orientation.signs 6 0xa063a697a397769372939063) = box5620_1_gram18_run0 :=
  box5620_1_gram18_run0_eq

private def box5620_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram18_run0 0 0 7 9 (-133334497181353) false).map Grid.toRows)
private def box5620_1_gram18_left : Option (Grid 12) := box5620_1_gram18_leftRows.map Grid.ofRows
private theorem box5620_1_gram18_left_eq : splitChild? row5620Orientation.signs box5620_1_gram18_run0 0 0 7 9 (-133334497181353) false = box5620_1_gram18_left := by decide +kernel

private def box5620_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram18_run0 0 0 7 9 (-133334497181353) true).map Grid.toRows)
private def box5620_1_gram18_right : Option (Grid 12) := box5620_1_gram18_rightRows.map Grid.ofRows
private theorem box5620_1_gram18_right_eq : splitChild? row5620Orientation.signs box5620_1_gram18_run0 0 0 7 9 (-133334497181353) true = box5620_1_gram18_right := by decide +kernel

private def box5620_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram18_left.bind (run row5620Orientation.signs 8 0x92a792a572a5a2957293927395a29521759021305120321072a951a9a2973297a295729395a290725062a13260329261213072a9a2973297a29595a272a9a297a29595a2a12072a9a297a29595a272a9a397a297a097))).map Grid.toRows)
private def box5620_1_gram19_run0 : Option (Grid 12) := box5620_1_gram19_run0Rows.map Grid.ofRows
private theorem box5620_1_gram19_run0_eq : (box5620_1_gram18_left.bind (run row5620Orientation.signs 8 0x92a792a572a5a2957293927395a29521759021305120321072a951a9a2973297a295729395a290725062a13260329261213072a9a2973297a29595a272a9a297a29595a2a12072a9a297a29595a272a9a397a297a097)) = box5620_1_gram19_run0 := by decide +kernel

private def box5620_1_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram19_run0.bind (run row5620Orientation.signs 8 0x92a792a572a5a2957293927395a29521759021305120321072a951a9a2973297a295729395a290725062a13260329261213072a9a2973297a29595a272a9a297a29595a2a120))).map Grid.toRows)
private def box5620_1_gram19_run8 : Option (Grid 12) := box5620_1_gram19_run8Rows.map Grid.ofRows
private theorem box5620_1_gram19_run8_eq : (box5620_1_gram19_run0.bind (run row5620Orientation.signs 8 0x92a792a572a5a2957293927395a29521759021305120321072a951a9a2973297a295729395a290725062a13260329261213072a9a2973297a29595a272a9a297a29595a2a120)) = box5620_1_gram19_run8 := by decide +kernel

private def box5620_1_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram19_run8.bind (run row5620Orientation.signs 8 0x92a792a572a5a2957293927395a29521759021305120321072a951a9a2973297a295729395a290725062a13260329261213072a9a297))).map Grid.toRows)
private def box5620_1_gram19_run16 : Option (Grid 12) := box5620_1_gram19_run16Rows.map Grid.ofRows
private theorem box5620_1_gram19_run16_eq : (box5620_1_gram19_run8.bind (run row5620Orientation.signs 8 0x92a792a572a5a2957293927395a29521759021305120321072a951a9a2973297a295729395a290725062a13260329261213072a9a297)) = box5620_1_gram19_run16 := by decide +kernel

private def box5620_1_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram19_run16.bind (run row5620Orientation.signs 8 0x92a792a572a5a2957293927395a29521759021305120321072a951a9a2973297a295729395a2))).map Grid.toRows)
private def box5620_1_gram19_run24 : Option (Grid 12) := box5620_1_gram19_run24Rows.map Grid.ofRows
private theorem box5620_1_gram19_run24_eq : (box5620_1_gram19_run16.bind (run row5620Orientation.signs 8 0x92a792a572a5a2957293927395a29521759021305120321072a951a9a2973297a295729395a2)) = box5620_1_gram19_run24 := by decide +kernel

private def box5620_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram19_run24.bind (run row5620Orientation.signs 8 0x92a792a572a5a2957293927395a29521759021305120))).map Grid.toRows)
private def box5620_1_gram19_run32 : Option (Grid 12) := box5620_1_gram19_run32Rows.map Grid.ofRows
private theorem box5620_1_gram19_run32_eq : (box5620_1_gram19_run24.bind (run row5620Orientation.signs 8 0x92a792a572a5a2957293927395a29521759021305120)) = box5620_1_gram19_run32 := by decide +kernel

private def box5620_1_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram19_run32.bind (run row5620Orientation.signs 3 0x92a792a572a5))).map Grid.toRows)
private def box5620_1_gram19_run40 : Option (Grid 12) := box5620_1_gram19_run40Rows.map Grid.ofRows
private theorem box5620_1_gram19_run40_eq : (box5620_1_gram19_run32.bind (run row5620Orientation.signs 3 0x92a792a572a5)) = box5620_1_gram19_run40 := by decide +kernel

private theorem box5620_1_gram19_run : box5620_1_gram18_left.bind (run row5620Orientation.signs 43 0x92a792a572a5a2957293927395a29521759021305120321072a951a9a2973297a295729395a290725062a13260329261213072a9a2973297a29595a272a9a297a29595a2a12072a9a297a29595a272a9a397a297a097) = box5620_1_gram19_run40 :=
  run_from_eq row5620Orientation.signs 8 35 0x92a792a572a5a2957293927395a29521759021305120321072a951a9a2973297a295729395a290725062a13260329261213072a9a2973297a29595a272a9a297a29595a2a12072a9a297a29595a272a9a397a297a097 box5620_1_gram19_run0_eq (run_from_eq row5620Orientation.signs 8 27 0x92a792a572a5a2957293927395a29521759021305120321072a951a9a2973297a295729395a290725062a13260329261213072a9a2973297a29595a272a9a297a29595a2a120 box5620_1_gram19_run8_eq (run_from_eq row5620Orientation.signs 8 19 0x92a792a572a5a2957293927395a29521759021305120321072a951a9a2973297a295729395a290725062a13260329261213072a9a297 box5620_1_gram19_run16_eq (run_from_eq row5620Orientation.signs 8 11 0x92a792a572a5a2957293927395a29521759021305120321072a951a9a2973297a295729395a2 box5620_1_gram19_run24_eq (run_from_eq row5620Orientation.signs 8 3 0x92a792a572a5a2957293927395a29521759021305120 box5620_1_gram19_run32_eq (box5620_1_gram19_run40_eq)))))

def box5620_1_gram19 : Tree 12 := .close 43 0x92a792a572a5a2957293927395a29521759021305120321072a951a9a2973297a295729395a290725062a13260329261213072a9a2973297a29595a272a9a297a29595a2a12072a9a297a29595a272a9a397a297a097
private theorem box5620_1_gram19_checked : box5620_1_gram19.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box5620_1_gram19_run (by decide +kernel)

private def box5620_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram18_right.bind (run row5620Orientation.signs 8 0x72a5729375903210a297329772a5a2957293906395a290725062603292612130a297329772a5759095a2a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a29772a9a29595a2a2977293))).map Grid.toRows)
private def box5620_1_gram20_run0 : Option (Grid 12) := box5620_1_gram20_run0Rows.map Grid.ofRows
private theorem box5620_1_gram20_run0_eq : (box5620_1_gram18_right.bind (run row5620Orientation.signs 8 0x72a5729375903210a297329772a5a2957293906395a290725062603292612130a297329772a5759095a2a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a29772a9a29595a2a2977293)) = box5620_1_gram20_run0 := by decide +kernel

private def box5620_1_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram20_run0.bind (run row5620Orientation.signs 8 0x72a5729375903210a297329772a5a2957293906395a290725062603292612130a297329772a5759095a2a297a29595a272a9a297a29595a272a9a297a29595a272a9))).map Grid.toRows)
private def box5620_1_gram20_run8 : Option (Grid 12) := box5620_1_gram20_run8Rows.map Grid.ofRows
private theorem box5620_1_gram20_run8_eq : (box5620_1_gram20_run0.bind (run row5620Orientation.signs 8 0x72a5729375903210a297329772a5a2957293906395a290725062603292612130a297329772a5759095a2a297a29595a272a9a297a29595a272a9a297a29595a272a9)) = box5620_1_gram20_run8 := by decide +kernel

private def box5620_1_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram20_run8.bind (run row5620Orientation.signs 8 0x72a5729375903210a297329772a5a2957293906395a290725062603292612130a297329772a5759095a2a297a29595a272a9))).map Grid.toRows)
private def box5620_1_gram20_run16 : Option (Grid 12) := box5620_1_gram20_run16Rows.map Grid.ofRows
private theorem box5620_1_gram20_run16_eq : (box5620_1_gram20_run8.bind (run row5620Orientation.signs 8 0x72a5729375903210a297329772a5a2957293906395a290725062603292612130a297329772a5759095a2a297a29595a272a9)) = box5620_1_gram20_run16 := by decide +kernel

private def box5620_1_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram20_run16.bind (run row5620Orientation.signs 8 0x72a5729375903210a297329772a5a2957293906395a290725062603292612130a297))).map Grid.toRows)
private def box5620_1_gram20_run24 : Option (Grid 12) := box5620_1_gram20_run24Rows.map Grid.ofRows
private theorem box5620_1_gram20_run24_eq : (box5620_1_gram20_run16.bind (run row5620Orientation.signs 8 0x72a5729375903210a297329772a5a2957293906395a290725062603292612130a297)) = box5620_1_gram20_run24 := by decide +kernel

private def box5620_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram20_run24.bind (run row5620Orientation.signs 8 0x72a5729375903210a297329772a5a2957293))).map Grid.toRows)
private def box5620_1_gram20_run32 : Option (Grid 12) := box5620_1_gram20_run32Rows.map Grid.ofRows
private theorem box5620_1_gram20_run32_eq : (box5620_1_gram20_run24.bind (run row5620Orientation.signs 8 0x72a5729375903210a297329772a5a2957293)) = box5620_1_gram20_run32 := by decide +kernel

private def box5620_1_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram20_run32.bind (run row5620Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5620_1_gram20_run40 : Option (Grid 12) := box5620_1_gram20_run40Rows.map Grid.ofRows
private theorem box5620_1_gram20_run40_eq : (box5620_1_gram20_run32.bind (run row5620Orientation.signs 1 0x72a5)) = box5620_1_gram20_run40 := by decide +kernel

private theorem box5620_1_gram20_run : box5620_1_gram18_right.bind (run row5620Orientation.signs 41 0x72a5729375903210a297329772a5a2957293906395a290725062603292612130a297329772a5759095a2a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a29772a9a29595a2a2977293) = box5620_1_gram20_run40 :=
  run_from_eq row5620Orientation.signs 8 33 0x72a5729375903210a297329772a5a2957293906395a290725062603292612130a297329772a5759095a2a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a29772a9a29595a2a2977293 box5620_1_gram20_run0_eq (run_from_eq row5620Orientation.signs 8 25 0x72a5729375903210a297329772a5a2957293906395a290725062603292612130a297329772a5759095a2a297a29595a272a9a297a29595a272a9a297a29595a272a9 box5620_1_gram20_run8_eq (run_from_eq row5620Orientation.signs 8 17 0x72a5729375903210a297329772a5a2957293906395a290725062603292612130a297329772a5759095a2a297a29595a272a9 box5620_1_gram20_run16_eq (run_from_eq row5620Orientation.signs 8 9 0x72a5729375903210a297329772a5a2957293906395a290725062603292612130a297 box5620_1_gram20_run24_eq (run_from_eq row5620Orientation.signs 8 1 0x72a5729375903210a297329772a5a2957293 box5620_1_gram20_run32_eq (box5620_1_gram20_run40_eq)))))

def box5620_1_gram20 : Tree 12 := .close 41 0x72a5729375903210a297329772a5a2957293906395a290725062603292612130a297329772a5759095a2a297a29595a272a9a297a29595a272a9a297a29595a272a9a29595a2a29772a9a29595a2a2977293
private theorem box5620_1_gram20_checked : box5620_1_gram20.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box5620_1_gram20_run (by decide +kernel)

def box5620_1_gram18 : Tree 12 := .split 6 0xa063a697a397769372939063 7 9 (-133334497181353) box5620_1_gram19 box5620_1_gram20
private theorem box5620_1_gram18_checked : box5620_1_gram18.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box5620_1_gram18_run box5620_1_gram18_left_eq box5620_1_gram18_right_eq box5620_1_gram19_checked box5620_1_gram20_checked

def box5620_1_gram14 : Tree 12 := .split 2 0x72a99261 3 9 (-167754409182227) box5620_1_gram15 box5620_1_gram18
private theorem box5620_1_gram14_checked : box5620_1_gram14.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box5620_1_gram14_run box5620_1_gram14_left_eq box5620_1_gram14_right_eq box5620_1_gram15_checked box5620_1_gram18_checked

private def box5620_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram13_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194))).map Grid.toRows)
private def box5620_1_gram21_run0 : Option (Grid 12) := box5620_1_gram21_run0Rows.map Grid.ofRows
private theorem box5620_1_gram21_run0_eq : (box5620_1_gram13_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194)) = box5620_1_gram21_run0 := by decide +kernel

private theorem box5620_1_gram21_run : box5620_1_gram13_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194) = box5620_1_gram21_run0 :=
  box5620_1_gram21_run0_eq

def box5620_1_gram21 : Tree 12 := .close 6 0x312021868194829198218194
private theorem box5620_1_gram21_checked : box5620_1_gram21.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box5620_1_gram21_run (by decide +kernel)

def box5620_1_gram13 : Tree 12 := .split 0 0x0 1 9 (59612430392620) box5620_1_gram14 box5620_1_gram21
private theorem box5620_1_gram13_checked : box5620_1_gram13.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box5620_1_gram13_run box5620_1_gram13_left_eq box5620_1_gram13_right_eq box5620_1_gram14_checked box5620_1_gram21_checked

def box5620_1_gram3 : Tree 12 := .split 1 0x9843 7 9 (-157065249771695) box5620_1_gram4 box5620_1_gram13
private theorem box5620_1_gram3_checked : box5620_1_gram3.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box5620_1_gram3_run box5620_1_gram3_left_eq box5620_1_gram3_right_eq box5620_1_gram4_checked box5620_1_gram13_checked

private def box5620_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram2_right.bind (run row5620Orientation.signs 8 0x21868194983291328291329198419321213032108194918481629832913221303296819482939832))).map Grid.toRows)
private def box5620_1_gram22_run0 : Option (Grid 12) := box5620_1_gram22_run0Rows.map Grid.ofRows
private theorem box5620_1_gram22_run0_eq : (box5620_1_gram2_right.bind (run row5620Orientation.signs 8 0x21868194983291328291329198419321213032108194918481629832913221303296819482939832)) = box5620_1_gram22_run0 := by decide +kernel

private def box5620_1_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram22_run0.bind (run row5620Orientation.signs 8 0x218681949832913282913291984193212130321081949184))).map Grid.toRows)
private def box5620_1_gram22_run8 : Option (Grid 12) := box5620_1_gram22_run8Rows.map Grid.ofRows
private theorem box5620_1_gram22_run8_eq : (box5620_1_gram22_run0.bind (run row5620Orientation.signs 8 0x218681949832913282913291984193212130321081949184)) = box5620_1_gram22_run8 := by decide +kernel

private def box5620_1_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram22_run8.bind (run row5620Orientation.signs 4 0x2186819498329132))).map Grid.toRows)
private def box5620_1_gram22_run16 : Option (Grid 12) := box5620_1_gram22_run16Rows.map Grid.ofRows
private theorem box5620_1_gram22_run16_eq : (box5620_1_gram22_run8.bind (run row5620Orientation.signs 4 0x2186819498329132)) = box5620_1_gram22_run16 := by decide +kernel

private theorem box5620_1_gram22_run : box5620_1_gram2_right.bind (run row5620Orientation.signs 20 0x21868194983291328291329198419321213032108194918481629832913221303296819482939832) = box5620_1_gram22_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x21868194983291328291329198419321213032108194918481629832913221303296819482939832 box5620_1_gram22_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x218681949832913282913291984193212130321081949184 box5620_1_gram22_run8_eq (box5620_1_gram22_run16_eq))

def box5620_1_gram22 : Tree 12 := .close 20 0x21868194983291328291329198419321213032108194918481629832913221303296819482939832
private theorem box5620_1_gram22_checked : box5620_1_gram22.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box5620_1_gram22_run (by decide +kernel)

def box5620_1_gram2 : Tree 12 := .split 0 0x0 3 9 (-130982063412074) box5620_1_gram3 box5620_1_gram22
private theorem box5620_1_gram2_checked : box5620_1_gram2.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box5620_1_gram2_run box5620_1_gram2_left_eq box5620_1_gram2_right_eq box5620_1_gram3_checked box5620_1_gram22_checked

private def box5620_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321))).map Grid.toRows)
private def box5620_1_gram23_run0 : Option (Grid 12) := box5620_1_gram23_run0Rows.map Grid.ofRows
private theorem box5620_1_gram23_run0_eq : (box5620_1_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321)) = box5620_1_gram23_run0 := by decide +kernel

private theorem box5620_1_gram23_run : box5620_1_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321) = box5620_1_gram23_run0 :=
  box5620_1_gram23_run0_eq

def box5620_1_gram23 : Tree 12 := .close 5 0x21868194829398329321
private theorem box5620_1_gram23_checked : box5620_1_gram23.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box5620_1_gram23_run (by decide +kernel)

def box5620_1_gram1 : Tree 12 := .split 15 0x723032102130321032612130321050626032326121303210326121303210 1 9 (104544126555601) box5620_1_gram2 box5620_1_gram23
private theorem box5620_1_gram1_checked : box5620_1_gram1.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box5620_1_gram1_run box5620_1_gram1_left_eq box5620_1_gram1_right_eq box5620_1_gram2_checked box5620_1_gram23_checked

private def box5620_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram0_right.bind (run row5620Orientation.signs 2 0x60327230))).map Grid.toRows)
private def box5620_1_gram24_run0 : Option (Grid 12) := box5620_1_gram24_run0Rows.map Grid.ofRows
private theorem box5620_1_gram24_run0_eq : (box5620_1_gram0_right.bind (run row5620Orientation.signs 2 0x60327230)) = box5620_1_gram24_run0 := by decide +kernel

private theorem box5620_1_gram24_run : box5620_1_gram0_right.bind (run row5620Orientation.signs 2 0x60327230) = box5620_1_gram24_run0 :=
  box5620_1_gram24_run0_eq

private def box5620_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram24_run0 0 0 1 9 (104544126555601) false).map Grid.toRows)
private def box5620_1_gram24_left : Option (Grid 12) := box5620_1_gram24_leftRows.map Grid.ofRows
private theorem box5620_1_gram24_left_eq : splitChild? row5620Orientation.signs box5620_1_gram24_run0 0 0 1 9 (104544126555601) false = box5620_1_gram24_left := by decide +kernel

private def box5620_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram24_run0 0 0 1 9 (104544126555601) true).map Grid.toRows)
private def box5620_1_gram24_right : Option (Grid 12) := box5620_1_gram24_rightRows.map Grid.ofRows
private theorem box5620_1_gram24_right_eq : splitChild? row5620Orientation.signs box5620_1_gram24_run0 0 0 1 9 (104544126555601) true = box5620_1_gram24_right := by decide +kernel

private theorem box5620_1_gram25_run : box5620_1_gram24_left.bind (run row5620Orientation.signs 0 0x0) = box5620_1_gram24_left :=
  run_from_zero row5620Orientation.signs 0 box5620_1_gram24_left

private def box5620_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram24_left 0 0 3 9 (-130982063412074) false).map Grid.toRows)
private def box5620_1_gram25_left : Option (Grid 12) := box5620_1_gram25_leftRows.map Grid.ofRows
private theorem box5620_1_gram25_left_eq : splitChild? row5620Orientation.signs box5620_1_gram24_left 0 0 3 9 (-130982063412074) false = box5620_1_gram25_left := by decide +kernel

private def box5620_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram24_left 0 0 3 9 (-130982063412074) true).map Grid.toRows)
private def box5620_1_gram25_right : Option (Grid 12) := box5620_1_gram25_rightRows.map Grid.ofRows
private theorem box5620_1_gram25_right_eq : splitChild? row5620Orientation.signs box5620_1_gram24_left 0 0 3 9 (-130982063412074) true = box5620_1_gram25_right := by decide +kernel

private def box5620_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram25_left.bind (run row5620Orientation.signs 2 0x90739843))).map Grid.toRows)
private def box5620_1_gram26_run0 : Option (Grid 12) := box5620_1_gram26_run0Rows.map Grid.ofRows
private theorem box5620_1_gram26_run0_eq : (box5620_1_gram25_left.bind (run row5620Orientation.signs 2 0x90739843)) = box5620_1_gram26_run0 := by decide +kernel

private theorem box5620_1_gram26_run : box5620_1_gram25_left.bind (run row5620Orientation.signs 2 0x90739843) = box5620_1_gram26_run0 :=
  box5620_1_gram26_run0_eq

private def box5620_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram26_run0 0 0 7 9 (-63228328816982) false).map Grid.toRows)
private def box5620_1_gram26_left : Option (Grid 12) := box5620_1_gram26_leftRows.map Grid.ofRows
private theorem box5620_1_gram26_left_eq : splitChild? row5620Orientation.signs box5620_1_gram26_run0 0 0 7 9 (-63228328816982) false = box5620_1_gram26_left := by decide +kernel

private def box5620_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram26_run0 0 0 7 9 (-63228328816982) true).map Grid.toRows)
private def box5620_1_gram26_right : Option (Grid 12) := box5620_1_gram26_rightRows.map Grid.ofRows
private theorem box5620_1_gram26_right_eq : splitChild? row5620Orientation.signs box5620_1_gram26_run0 0 0 7 9 (-63228328816982) true = box5620_1_gram26_right := by decide +kernel

private theorem box5620_1_gram27_run : box5620_1_gram26_left.bind (run row5620Orientation.signs 0 0x0) = box5620_1_gram26_left :=
  run_from_zero row5620Orientation.signs 0 box5620_1_gram26_left

private def box5620_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram26_left 0 0 1 9 (59612430392620) false).map Grid.toRows)
private def box5620_1_gram27_left : Option (Grid 12) := box5620_1_gram27_leftRows.map Grid.ofRows
private theorem box5620_1_gram27_left_eq : splitChild? row5620Orientation.signs box5620_1_gram26_left 0 0 1 9 (59612430392620) false = box5620_1_gram27_left := by decide +kernel

private def box5620_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram26_left 0 0 1 9 (59612430392620) true).map Grid.toRows)
private def box5620_1_gram27_right : Option (Grid 12) := box5620_1_gram27_rightRows.map Grid.ofRows
private theorem box5620_1_gram27_right_eq : splitChild? row5620Orientation.signs box5620_1_gram26_left 0 0 1 9 (59612430392620) true = box5620_1_gram27_right := by decide +kernel

private def box5620_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram27_left.bind (run row5620Orientation.signs 1 0x9261))).map Grid.toRows)
private def box5620_1_gram28_run0 : Option (Grid 12) := box5620_1_gram28_run0Rows.map Grid.ofRows
private theorem box5620_1_gram28_run0_eq : (box5620_1_gram27_left.bind (run row5620Orientation.signs 1 0x9261)) = box5620_1_gram28_run0 := by decide +kernel

private theorem box5620_1_gram28_run : box5620_1_gram27_left.bind (run row5620Orientation.signs 1 0x9261) = box5620_1_gram28_run0 :=
  box5620_1_gram28_run0_eq

private def box5620_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram28_run0 0 0 3 9 (-167754409182227) false).map Grid.toRows)
private def box5620_1_gram28_left : Option (Grid 12) := box5620_1_gram28_leftRows.map Grid.ofRows
private theorem box5620_1_gram28_left_eq : splitChild? row5620Orientation.signs box5620_1_gram28_run0 0 0 3 9 (-167754409182227) false = box5620_1_gram28_left := by decide +kernel

private def box5620_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram28_run0 0 0 3 9 (-167754409182227) true).map Grid.toRows)
private def box5620_1_gram28_right : Option (Grid 12) := box5620_1_gram28_rightRows.map Grid.ofRows
private theorem box5620_1_gram28_right_eq : splitChild? row5620Orientation.signs box5620_1_gram28_run0 0 0 3 9 (-167754409182227) true = box5620_1_gram28_right := by decide +kernel

private def box5620_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram28_left.bind (run row5620Orientation.signs 8 0x72a5759095a250a2a092a297a097a29595a2a291a091a1769076a1737290a697a3976097719690767693907397639063))).map Grid.toRows)
private def box5620_1_gram29_run0 : Option (Grid 12) := box5620_1_gram29_run0Rows.map Grid.ofRows
private theorem box5620_1_gram29_run0_eq : (box5620_1_gram28_left.bind (run row5620Orientation.signs 8 0x72a5759095a250a2a092a297a097a29595a2a291a091a1769076a1737290a697a3976097719690767693907397639063)) = box5620_1_gram29_run0 := by decide +kernel

private def box5620_1_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram29_run0.bind (run row5620Orientation.signs 8 0x72a5759095a250a2a092a297a097a29595a2a291a091a1769076a1737290a697))).map Grid.toRows)
private def box5620_1_gram29_run8 : Option (Grid 12) := box5620_1_gram29_run8Rows.map Grid.ofRows
private theorem box5620_1_gram29_run8_eq : (box5620_1_gram29_run0.bind (run row5620Orientation.signs 8 0x72a5759095a250a2a092a297a097a29595a2a291a091a1769076a1737290a697)) = box5620_1_gram29_run8 := by decide +kernel

private def box5620_1_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram29_run8.bind (run row5620Orientation.signs 8 0x72a5759095a250a2a092a297a097a295))).map Grid.toRows)
private def box5620_1_gram29_run16 : Option (Grid 12) := box5620_1_gram29_run16Rows.map Grid.ofRows
private theorem box5620_1_gram29_run16_eq : (box5620_1_gram29_run8.bind (run row5620Orientation.signs 8 0x72a5759095a250a2a092a297a097a295)) = box5620_1_gram29_run16 := by decide +kernel

private theorem box5620_1_gram29_run : box5620_1_gram28_left.bind (run row5620Orientation.signs 24 0x72a5759095a250a2a092a297a097a29595a2a291a091a1769076a1737290a697a3976097719690767693907397639063) = box5620_1_gram29_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x72a5759095a250a2a092a297a097a29595a2a291a091a1769076a1737290a697a3976097719690767693907397639063 box5620_1_gram29_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x72a5759095a250a2a092a297a097a29595a2a291a091a1769076a1737290a697 box5620_1_gram29_run8_eq (box5620_1_gram29_run16_eq))

def box5620_1_gram29 : Tree 12 := .close 24 0x72a5759095a250a2a092a297a097a29595a2a291a091a1769076a1737290a697a3976097719690767693907397639063
private theorem box5620_1_gram29_checked : box5620_1_gram29.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box5620_1_gram29_run (by decide +kernel)

private def box5620_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram28_right.bind (run row5620Orientation.signs 8 0x329772a5a29595a2a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a6912190a176a691a176a6919261a176a6912190a176a173a697a397719676939063))).map Grid.toRows)
private def box5620_1_gram30_run0 : Option (Grid 12) := box5620_1_gram30_run0Rows.map Grid.ofRows
private theorem box5620_1_gram30_run0_eq : (box5620_1_gram28_right.bind (run row5620Orientation.signs 8 0x329772a5a29595a2a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a6912190a176a691a176a6919261a176a6912190a176a173a697a397719676939063)) = box5620_1_gram30_run0 := by decide +kernel

private def box5620_1_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram30_run0.bind (run row5620Orientation.signs 8 0x329772a5a29595a2a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a6912190a176a691a176a6919261a176a691))).map Grid.toRows)
private def box5620_1_gram30_run8 : Option (Grid 12) := box5620_1_gram30_run8Rows.map Grid.ofRows
private theorem box5620_1_gram30_run8_eq : (box5620_1_gram30_run0.bind (run row5620Orientation.signs 8 0x329772a5a29595a2a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a6912190a176a691a176a6919261a176a691)) = box5620_1_gram30_run8 := by decide +kernel

private def box5620_1_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram30_run8.bind (run row5620Orientation.signs 8 0x329772a5a29595a2a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a691))).map Grid.toRows)
private def box5620_1_gram30_run16 : Option (Grid 12) := box5620_1_gram30_run16Rows.map Grid.ofRows
private theorem box5620_1_gram30_run16_eq : (box5620_1_gram30_run8.bind (run row5620Orientation.signs 8 0x329772a5a29595a2a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a691)) = box5620_1_gram30_run16 := by decide +kernel

private def box5620_1_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram30_run16.bind (run row5620Orientation.signs 8 0x329772a5a29595a2a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a2))).map Grid.toRows)
private def box5620_1_gram30_run24 : Option (Grid 12) := box5620_1_gram30_run24Rows.map Grid.ofRows
private theorem box5620_1_gram30_run24_eq : (box5620_1_gram30_run16.bind (run row5620Orientation.signs 8 0x329772a5a29595a2a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a2)) = box5620_1_gram30_run24 := by decide +kernel

private def box5620_1_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram30_run24.bind (run row5620Orientation.signs 8 0x329772a5a29595a2a29192617590219095a2907272a5a2917590a176a29595a2a691a291))).map Grid.toRows)
private def box5620_1_gram30_run32 : Option (Grid 12) := box5620_1_gram30_run32Rows.map Grid.ofRows
private theorem box5620_1_gram30_run32_eq : (box5620_1_gram30_run24.bind (run row5620Orientation.signs 8 0x329772a5a29595a2a29192617590219095a2907272a5a2917590a176a29595a2a691a291)) = box5620_1_gram30_run32 := by decide +kernel

private def box5620_1_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram30_run32.bind (run row5620Orientation.signs 8 0x329772a5a29595a2a29192617590219095a29072))).map Grid.toRows)
private def box5620_1_gram30_run40 : Option (Grid 12) := box5620_1_gram30_run40Rows.map Grid.ofRows
private theorem box5620_1_gram30_run40_eq : (box5620_1_gram30_run32.bind (run row5620Orientation.signs 8 0x329772a5a29595a2a29192617590219095a29072)) = box5620_1_gram30_run40 := by decide +kernel

private def box5620_1_gram30_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram30_run40.bind (run row5620Orientation.signs 2 0x329772a5))).map Grid.toRows)
private def box5620_1_gram30_run48 : Option (Grid 12) := box5620_1_gram30_run48Rows.map Grid.ofRows
private theorem box5620_1_gram30_run48_eq : (box5620_1_gram30_run40.bind (run row5620Orientation.signs 2 0x329772a5)) = box5620_1_gram30_run48 := by decide +kernel

private theorem box5620_1_gram30_run : box5620_1_gram28_right.bind (run row5620Orientation.signs 50 0x329772a5a29595a2a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a6912190a176a691a176a6919261a176a6912190a176a173a697a397719676939063) = box5620_1_gram30_run48 :=
  run_from_eq row5620Orientation.signs 8 42 0x329772a5a29595a2a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a6912190a176a691a176a6919261a176a6912190a176a173a697a397719676939063 box5620_1_gram30_run0_eq (run_from_eq row5620Orientation.signs 8 34 0x329772a5a29595a2a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a6912190a176a691a176a6919261a176a691 box5620_1_gram30_run8_eq (run_from_eq row5620Orientation.signs 8 26 0x329772a5a29595a2a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a691 box5620_1_gram30_run16_eq (run_from_eq row5620Orientation.signs 8 18 0x329772a5a29595a2a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a2 box5620_1_gram30_run24_eq (run_from_eq row5620Orientation.signs 8 10 0x329772a5a29595a2a29192617590219095a2907272a5a2917590a176a29595a2a691a291 box5620_1_gram30_run32_eq (run_from_eq row5620Orientation.signs 8 2 0x329772a5a29595a2a29192617590219095a29072 box5620_1_gram30_run40_eq (box5620_1_gram30_run48_eq))))))

private def box5620_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram30_run48 0 0 7 9 (-86416036703996) false).map Grid.toRows)
private def box5620_1_gram30_left : Option (Grid 12) := box5620_1_gram30_leftRows.map Grid.ofRows
private theorem box5620_1_gram30_left_eq : splitChild? row5620Orientation.signs box5620_1_gram30_run48 0 0 7 9 (-86416036703996) false = box5620_1_gram30_left := by decide +kernel

private def box5620_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram30_run48 0 0 7 9 (-86416036703996) true).map Grid.toRows)
private def box5620_1_gram30_right : Option (Grid 12) := box5620_1_gram30_rightRows.map Grid.ofRows
private theorem box5620_1_gram30_right_eq : splitChild? row5620Orientation.signs box5620_1_gram30_run48 0 0 7 9 (-86416036703996) true = box5620_1_gram30_right := by decide +kernel

private def box5620_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram30_left.bind (run row5620Orientation.signs 3 0x973292703210))).map Grid.toRows)
private def box5620_1_gram31_run0 : Option (Grid 12) := box5620_1_gram31_run0Rows.map Grid.ofRows
private theorem box5620_1_gram31_run0_eq : (box5620_1_gram30_left.bind (run row5620Orientation.signs 3 0x973292703210)) = box5620_1_gram31_run0 := by decide +kernel

private theorem box5620_1_gram31_run : box5620_1_gram30_left.bind (run row5620Orientation.signs 3 0x973292703210) = box5620_1_gram31_run0 :=
  box5620_1_gram31_run0_eq

def box5620_1_gram31 : Tree 12 := .close 3 0x973292703210
private theorem box5620_1_gram31_checked : box5620_1_gram31.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box5620_1_gram31_run (by decide +kernel)

private def box5620_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram30_right.bind (run row5620Orientation.signs 6 0x973297217290927021303210))).map Grid.toRows)
private def box5620_1_gram32_run0 : Option (Grid 12) := box5620_1_gram32_run0Rows.map Grid.ofRows
private theorem box5620_1_gram32_run0_eq : (box5620_1_gram30_right.bind (run row5620Orientation.signs 6 0x973297217290927021303210)) = box5620_1_gram32_run0 := by decide +kernel

private theorem box5620_1_gram32_run : box5620_1_gram30_right.bind (run row5620Orientation.signs 6 0x973297217290927021303210) = box5620_1_gram32_run0 :=
  box5620_1_gram32_run0_eq

def box5620_1_gram32 : Tree 12 := .close 6 0x973297217290927021303210
private theorem box5620_1_gram32_checked : box5620_1_gram32.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box5620_1_gram32_run (by decide +kernel)

def box5620_1_gram30 : Tree 12 := .split 50 0x329772a5a29595a2a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a6912190a176a691a176a6919261a176a6912190a176a173a697a397719676939063 7 9 (-86416036703996) box5620_1_gram31 box5620_1_gram32
private theorem box5620_1_gram30_checked : box5620_1_gram30.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box5620_1_gram30_run box5620_1_gram30_left_eq box5620_1_gram30_right_eq box5620_1_gram31_checked box5620_1_gram32_checked

def box5620_1_gram28 : Tree 12 := .split 1 0x9261 3 9 (-167754409182227) box5620_1_gram29 box5620_1_gram30
private theorem box5620_1_gram28_checked : box5620_1_gram28.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram27_left = true :=
  Tree.checkToFrom_split_eq box5620_1_gram28_run box5620_1_gram28_left_eq box5620_1_gram28_right_eq box5620_1_gram29_checked box5620_1_gram30_checked

private def box5620_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram27_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194))).map Grid.toRows)
private def box5620_1_gram33_run0 : Option (Grid 12) := box5620_1_gram33_run0Rows.map Grid.ofRows
private theorem box5620_1_gram33_run0_eq : (box5620_1_gram27_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194)) = box5620_1_gram33_run0 := by decide +kernel

private theorem box5620_1_gram33_run : box5620_1_gram27_right.bind (run row5620Orientation.signs 6 0x312021868194829198218194) = box5620_1_gram33_run0 :=
  box5620_1_gram33_run0_eq

def box5620_1_gram33 : Tree 12 := .close 6 0x312021868194829198218194
private theorem box5620_1_gram33_checked : box5620_1_gram33.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram27_right = true :=
  Tree.checkToFrom_close_eq box5620_1_gram33_run (by decide +kernel)

def box5620_1_gram27 : Tree 12 := .split 0 0x0 1 9 (59612430392620) box5620_1_gram28 box5620_1_gram33
private theorem box5620_1_gram27_checked : box5620_1_gram27.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram26_left = true :=
  Tree.checkToFrom_split_eq box5620_1_gram27_run box5620_1_gram27_left_eq box5620_1_gram27_right_eq box5620_1_gram28_checked box5620_1_gram33_checked

private def box5620_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram26_right.bind (run row5620Orientation.signs 8 0x917690767693a17397635062a397609793767693976390639376769390737192))).map Grid.toRows)
private def box5620_1_gram34_run0 : Option (Grid 12) := box5620_1_gram34_run0Rows.map Grid.ofRows
private theorem box5620_1_gram34_run0_eq : (box5620_1_gram26_right.bind (run row5620Orientation.signs 8 0x917690767693a17397635062a397609793767693976390639376769390737192)) = box5620_1_gram34_run0 := by decide +kernel

private def box5620_1_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram34_run0.bind (run row5620Orientation.signs 8 0x917690767693a17397635062a3976097))).map Grid.toRows)
private def box5620_1_gram34_run8 : Option (Grid 12) := box5620_1_gram34_run8Rows.map Grid.ofRows
private theorem box5620_1_gram34_run8_eq : (box5620_1_gram34_run0.bind (run row5620Orientation.signs 8 0x917690767693a17397635062a3976097)) = box5620_1_gram34_run8 := by decide +kernel

private theorem box5620_1_gram34_run : box5620_1_gram26_right.bind (run row5620Orientation.signs 16 0x917690767693a17397635062a397609793767693976390639376769390737192) = box5620_1_gram34_run8 :=
  run_from_eq row5620Orientation.signs 8 8 0x917690767693a17397635062a397609793767693976390639376769390737192 box5620_1_gram34_run0_eq (box5620_1_gram34_run8_eq)

private def box5620_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram34_run8 0 0 1 9 (63482018277999) false).map Grid.toRows)
private def box5620_1_gram34_left : Option (Grid 12) := box5620_1_gram34_leftRows.map Grid.ofRows
private theorem box5620_1_gram34_left_eq : splitChild? row5620Orientation.signs box5620_1_gram34_run8 0 0 1 9 (63482018277999) false = box5620_1_gram34_left := by decide +kernel

private def box5620_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_1_gram34_run8 0 0 1 9 (63482018277999) true).map Grid.toRows)
private def box5620_1_gram34_right : Option (Grid 12) := box5620_1_gram34_rightRows.map Grid.ofRows
private theorem box5620_1_gram34_right_eq : splitChild? row5620Orientation.signs box5620_1_gram34_run8 0 0 1 9 (63482018277999) true = box5620_1_gram34_right := by decide +kernel

private def box5620_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram34_left.bind (run row5620Orientation.signs 8 0x972072a5a29595a29572a29192617590729021906197719691769076607395a27691a29192612190))).map Grid.toRows)
private def box5620_1_gram35_run0 : Option (Grid 12) := box5620_1_gram35_run0Rows.map Grid.ofRows
private theorem box5620_1_gram35_run0_eq : (box5620_1_gram34_left.bind (run row5620Orientation.signs 8 0x972072a5a29595a29572a29192617590729021906197719691769076607395a27691a29192612190)) = box5620_1_gram35_run0 := by decide +kernel

private def box5620_1_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram35_run0.bind (run row5620Orientation.signs 8 0x972072a5a29595a29572a291926175907290219061977196))).map Grid.toRows)
private def box5620_1_gram35_run8 : Option (Grid 12) := box5620_1_gram35_run8Rows.map Grid.ofRows
private theorem box5620_1_gram35_run8_eq : (box5620_1_gram35_run0.bind (run row5620Orientation.signs 8 0x972072a5a29595a29572a291926175907290219061977196)) = box5620_1_gram35_run8 := by decide +kernel

private def box5620_1_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram35_run8.bind (run row5620Orientation.signs 4 0x972072a5a29595a2))).map Grid.toRows)
private def box5620_1_gram35_run16 : Option (Grid 12) := box5620_1_gram35_run16Rows.map Grid.ofRows
private theorem box5620_1_gram35_run16_eq : (box5620_1_gram35_run8.bind (run row5620Orientation.signs 4 0x972072a5a29595a2)) = box5620_1_gram35_run16 := by decide +kernel

private theorem box5620_1_gram35_run : box5620_1_gram34_left.bind (run row5620Orientation.signs 20 0x972072a5a29595a29572a29192617590729021906197719691769076607395a27691a29192612190) = box5620_1_gram35_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x972072a5a29595a29572a29192617590729021906197719691769076607395a27691a29192612190 box5620_1_gram35_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x972072a5a29595a29572a291926175907290219061977196 box5620_1_gram35_run8_eq (box5620_1_gram35_run16_eq))

def box5620_1_gram35 : Tree 12 := .close 20 0x972072a5a29595a29572a29192617590729021906197719691769076607395a27691a29192612190
private theorem box5620_1_gram35_checked : box5620_1_gram35.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box5620_1_gram35_run (by decide +kernel)

private def box5620_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram34_right.bind (run row5620Orientation.signs 6 0x321021868194823198218194))).map Grid.toRows)
private def box5620_1_gram36_run0 : Option (Grid 12) := box5620_1_gram36_run0Rows.map Grid.ofRows
private theorem box5620_1_gram36_run0_eq : (box5620_1_gram34_right.bind (run row5620Orientation.signs 6 0x321021868194823198218194)) = box5620_1_gram36_run0 := by decide +kernel

private theorem box5620_1_gram36_run : box5620_1_gram34_right.bind (run row5620Orientation.signs 6 0x321021868194823198218194) = box5620_1_gram36_run0 :=
  box5620_1_gram36_run0_eq

def box5620_1_gram36 : Tree 12 := .close 6 0x321021868194823198218194
private theorem box5620_1_gram36_checked : box5620_1_gram36.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box5620_1_gram36_run (by decide +kernel)

def box5620_1_gram34 : Tree 12 := .split 16 0x917690767693a17397635062a397609793767693976390639376769390737192 1 9 (63482018277999) box5620_1_gram35 box5620_1_gram36
private theorem box5620_1_gram34_checked : box5620_1_gram34.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram26_right = true :=
  Tree.checkToFrom_split_eq box5620_1_gram34_run box5620_1_gram34_left_eq box5620_1_gram34_right_eq box5620_1_gram35_checked box5620_1_gram36_checked

def box5620_1_gram26 : Tree 12 := .split 2 0x90739843 7 9 (-63228328816982) box5620_1_gram27 box5620_1_gram34
private theorem box5620_1_gram26_checked : box5620_1_gram26.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram25_left = true :=
  Tree.checkToFrom_split_eq box5620_1_gram26_run box5620_1_gram26_left_eq box5620_1_gram26_right_eq box5620_1_gram27_checked box5620_1_gram34_checked

private def box5620_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram25_right.bind (run row5620Orientation.signs 8 0x218681949832913282913291984193212130321081949184816298329132932121303296819482939832))).map Grid.toRows)
private def box5620_1_gram37_run0 : Option (Grid 12) := box5620_1_gram37_run0Rows.map Grid.ofRows
private theorem box5620_1_gram37_run0_eq : (box5620_1_gram25_right.bind (run row5620Orientation.signs 8 0x218681949832913282913291984193212130321081949184816298329132932121303296819482939832)) = box5620_1_gram37_run0 := by decide +kernel

private def box5620_1_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram37_run0.bind (run row5620Orientation.signs 8 0x2186819498329132829132919841932121303210819491848162))).map Grid.toRows)
private def box5620_1_gram37_run8 : Option (Grid 12) := box5620_1_gram37_run8Rows.map Grid.ofRows
private theorem box5620_1_gram37_run8_eq : (box5620_1_gram37_run0.bind (run row5620Orientation.signs 8 0x2186819498329132829132919841932121303210819491848162)) = box5620_1_gram37_run8 := by decide +kernel

private def box5620_1_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram37_run8.bind (run row5620Orientation.signs 5 0x21868194983291328291))).map Grid.toRows)
private def box5620_1_gram37_run16 : Option (Grid 12) := box5620_1_gram37_run16Rows.map Grid.ofRows
private theorem box5620_1_gram37_run16_eq : (box5620_1_gram37_run8.bind (run row5620Orientation.signs 5 0x21868194983291328291)) = box5620_1_gram37_run16 := by decide +kernel

private theorem box5620_1_gram37_run : box5620_1_gram25_right.bind (run row5620Orientation.signs 21 0x218681949832913282913291984193212130321081949184816298329132932121303296819482939832) = box5620_1_gram37_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x218681949832913282913291984193212130321081949184816298329132932121303296819482939832 box5620_1_gram37_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x2186819498329132829132919841932121303210819491848162 box5620_1_gram37_run8_eq (box5620_1_gram37_run16_eq))

def box5620_1_gram37 : Tree 12 := .close 21 0x218681949832913282913291984193212130321081949184816298329132932121303296819482939832
private theorem box5620_1_gram37_checked : box5620_1_gram37.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box5620_1_gram37_run (by decide +kernel)

def box5620_1_gram25 : Tree 12 := .split 0 0x0 3 9 (-130982063412074) box5620_1_gram26 box5620_1_gram37
private theorem box5620_1_gram25_checked : box5620_1_gram25.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box5620_1_gram25_run box5620_1_gram25_left_eq box5620_1_gram25_right_eq box5620_1_gram26_checked box5620_1_gram37_checked

private def box5620_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_1_gram24_right.bind (run row5620Orientation.signs 5 0x21868194829398329321))).map Grid.toRows)
private def box5620_1_gram38_run0 : Option (Grid 12) := box5620_1_gram38_run0Rows.map Grid.ofRows
private theorem box5620_1_gram38_run0_eq : (box5620_1_gram24_right.bind (run row5620Orientation.signs 5 0x21868194829398329321)) = box5620_1_gram38_run0 := by decide +kernel

private theorem box5620_1_gram38_run : box5620_1_gram24_right.bind (run row5620Orientation.signs 5 0x21868194829398329321) = box5620_1_gram38_run0 :=
  box5620_1_gram38_run0_eq

def box5620_1_gram38 : Tree 12 := .close 5 0x21868194829398329321
private theorem box5620_1_gram38_checked : box5620_1_gram38.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box5620_1_gram38_run (by decide +kernel)

def box5620_1_gram24 : Tree 12 := .split 2 0x60327230 1 9 (104544126555601) box5620_1_gram25 box5620_1_gram38
private theorem box5620_1_gram24_checked : box5620_1_gram24.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box5620_1_gram24_run box5620_1_gram24_left_eq box5620_1_gram24_right_eq box5620_1_gram25_checked box5620_1_gram38_checked

def box5620_1_gram0 : Tree 12 := .split 19 0x3261213032103261213032103261213032102130321032612130321072a5a295326121303210 7 9 (-109603744591010) box5620_1_gram1 box5620_1_gram24
private theorem box5620_1_gram0_checked : box5620_1_gram0.checkToFrom row5620Orientation.signs (fun _ => false) box5620_1_start = true :=
  Tree.checkToFrom_split_eq box5620_1_gram0_run box5620_1_gram0_left_eq box5620_1_gram0_right_eq box5620_1_gram1_checked box5620_1_gram24_checked

def box5620_1 : CoherenceTree 12 := .box box5620_1_gram0

theorem box5620_1_checked : box5620_1.withAngles row5620Pattern row5620Orientation.signs row5620Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5620Pattern) (s := row5620Orientation.signs) (cuts := row5620Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box5620_1_gram0)
    box5620_1_start_eq box5620_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
