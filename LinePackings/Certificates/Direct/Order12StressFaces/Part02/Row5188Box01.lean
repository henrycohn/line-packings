module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5188 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5188_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5188Pattern row5188Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box5188_1_start : Option (Grid 12) := box5188_1_startRows.map Grid.ofRows
private theorem box5188_1_start_eq : (some (angleStart row5188Pattern row5188Cuts (204157319045446, 204526754952379))) = box5188_1_start := by decide +kernel

private def box5188_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_start.bind (run row5188Orientation.signs 8 0x326121303210326140312130321071434371326175a4714365b2))).map Grid.toRows)
private def box5188_1_gram0_run0 : Option (Grid 12) := box5188_1_gram0_run0Rows.map Grid.ofRows
private theorem box5188_1_gram0_run0_eq : (box5188_1_start.bind (run row5188Orientation.signs 8 0x326121303210326140312130321071434371326175a4714365b2)) = box5188_1_gram0_run0 := by decide +kernel

private def box5188_1_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram0_run0.bind (run row5188Orientation.signs 5 0x32612130321032614031))).map Grid.toRows)
private def box5188_1_gram0_run8 : Option (Grid 12) := box5188_1_gram0_run8Rows.map Grid.ofRows
private theorem box5188_1_gram0_run8_eq : (box5188_1_gram0_run0.bind (run row5188Orientation.signs 5 0x32612130321032614031)) = box5188_1_gram0_run8 := by decide +kernel

private theorem box5188_1_gram0_run : box5188_1_start.bind (run row5188Orientation.signs 13 0x326121303210326140312130321071434371326175a4714365b2) = box5188_1_gram0_run8 :=
  run_from_eq row5188Orientation.signs 8 5 0x326121303210326140312130321071434371326175a4714365b2 box5188_1_gram0_run0_eq (box5188_1_gram0_run8_eq)

private def box5188_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram0_run8 0 0 2 9 (109603744591009) false).map Grid.toRows)
private def box5188_1_gram0_left : Option (Grid 12) := box5188_1_gram0_leftRows.map Grid.ofRows
private theorem box5188_1_gram0_left_eq : splitChild? row5188Orientation.signs box5188_1_gram0_run8 0 0 2 9 (109603744591009) false = box5188_1_gram0_left := by decide +kernel

private def box5188_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram0_run8 0 0 2 9 (109603744591009) true).map Grid.toRows)
private def box5188_1_gram0_right : Option (Grid 12) := box5188_1_gram0_rightRows.map Grid.ofRows
private theorem box5188_1_gram0_right_eq : splitChild? row5188Orientation.signs box5188_1_gram0_run8 0 0 2 9 (109603744591009) true = box5188_1_gram0_right := by decide +kernel

private def box5188_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram0_left.bind (run row5188Orientation.signs 8 0x723021303210213032103261213032103261213032106032326121303210))).map Grid.toRows)
private def box5188_1_gram1_run0 : Option (Grid 12) := box5188_1_gram1_run0Rows.map Grid.ofRows
private theorem box5188_1_gram1_run0_eq : (box5188_1_gram0_left.bind (run row5188Orientation.signs 8 0x723021303210213032103261213032103261213032106032326121303210)) = box5188_1_gram1_run0 := by decide +kernel

private def box5188_1_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram1_run0.bind (run row5188Orientation.signs 7 0x7230213032102130321032612130))).map Grid.toRows)
private def box5188_1_gram1_run8 : Option (Grid 12) := box5188_1_gram1_run8Rows.map Grid.ofRows
private theorem box5188_1_gram1_run8_eq : (box5188_1_gram1_run0.bind (run row5188Orientation.signs 7 0x7230213032102130321032612130)) = box5188_1_gram1_run8 := by decide +kernel

private theorem box5188_1_gram1_run : box5188_1_gram0_left.bind (run row5188Orientation.signs 15 0x723021303210213032103261213032103261213032106032326121303210) = box5188_1_gram1_run8 :=
  run_from_eq row5188Orientation.signs 8 7 0x723021303210213032103261213032103261213032106032326121303210 box5188_1_gram1_run0_eq (box5188_1_gram1_run8_eq)

private def box5188_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram1_run8 0 0 3 9 (-109603744591010) false).map Grid.toRows)
private def box5188_1_gram1_left : Option (Grid 12) := box5188_1_gram1_leftRows.map Grid.ofRows
private theorem box5188_1_gram1_left_eq : splitChild? row5188Orientation.signs box5188_1_gram1_run8 0 0 3 9 (-109603744591010) false = box5188_1_gram1_left := by decide +kernel

private def box5188_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram1_run8 0 0 3 9 (-109603744591010) true).map Grid.toRows)
private def box5188_1_gram1_right : Option (Grid 12) := box5188_1_gram1_rightRows.map Grid.ofRows
private theorem box5188_1_gram1_right_eq : splitChild? row5188Orientation.signs box5188_1_gram1_run8 0 0 3 9 (-109603744591010) true = box5188_1_gram1_right := by decide +kernel

private theorem box5188_1_gram2_run : box5188_1_gram1_left.bind (run row5188Orientation.signs 0 0x0) = box5188_1_gram1_left :=
  run_from_zero row5188Orientation.signs 0 box5188_1_gram1_left

private def box5188_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram1_left 0 0 2 9 (62142239410324) false).map Grid.toRows)
private def box5188_1_gram2_left : Option (Grid 12) := box5188_1_gram2_leftRows.map Grid.ofRows
private theorem box5188_1_gram2_left_eq : splitChild? row5188Orientation.signs box5188_1_gram1_left 0 0 2 9 (62142239410324) false = box5188_1_gram2_left := by decide +kernel

private def box5188_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram1_left 0 0 2 9 (62142239410324) true).map Grid.toRows)
private def box5188_1_gram2_right : Option (Grid 12) := box5188_1_gram2_rightRows.map Grid.ofRows
private theorem box5188_1_gram2_right_eq : splitChild? row5188Orientation.signs box5188_1_gram1_left 0 0 2 9 (62142239410324) true = box5188_1_gram2_right := by decide +kernel

private def box5188_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram2_left.bind (run row5188Orientation.signs 1 0x7295))).map Grid.toRows)
private def box5188_1_gram3_run0 : Option (Grid 12) := box5188_1_gram3_run0Rows.map Grid.ofRows
private theorem box5188_1_gram3_run0_eq : (box5188_1_gram2_left.bind (run row5188Orientation.signs 1 0x7295)) = box5188_1_gram3_run0 := by decide +kernel

private theorem box5188_1_gram3_run : box5188_1_gram2_left.bind (run row5188Orientation.signs 1 0x7295) = box5188_1_gram3_run0 :=
  box5188_1_gram3_run0_eq

private def box5188_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram3_run0 0 0 3 9 (-154187808204553) false).map Grid.toRows)
private def box5188_1_gram3_left : Option (Grid 12) := box5188_1_gram3_leftRows.map Grid.ofRows
private theorem box5188_1_gram3_left_eq : splitChild? row5188Orientation.signs box5188_1_gram3_run0 0 0 3 9 (-154187808204553) false = box5188_1_gram3_left := by decide +kernel

private def box5188_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram3_run0 0 0 3 9 (-154187808204553) true).map Grid.toRows)
private def box5188_1_gram3_right : Option (Grid 12) := box5188_1_gram3_rightRows.map Grid.ofRows
private theorem box5188_1_gram3_right_eq : splitChild? row5188Orientation.signs box5188_1_gram3_run0 0 0 3 9 (-154187808204553) true = box5188_1_gram3_right := by decide +kernel

private def box5188_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram3_left.bind (run row5188Orientation.signs 8 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297769372619621932121303297769372937143719272616431403193214397769391329631))).map Grid.toRows)
private def box5188_1_gram4_run0 : Option (Grid 12) := box5188_1_gram4_run0Rows.map Grid.ofRows
private theorem box5188_1_gram4_run0_eq : (box5188_1_gram3_left.bind (run row5188Orientation.signs 8 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297769372619621932121303297769372937143719272616431403193214397769391329631)) = box5188_1_gram4_run0 := by decide +kernel

private def box5188_1_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram4_run0.bind (run row5188Orientation.signs 8 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b39732977693726196219321213032977693729371437192))).map Grid.toRows)
private def box5188_1_gram4_run8 : Option (Grid 12) := box5188_1_gram4_run8Rows.map Grid.ofRows
private theorem box5188_1_gram4_run8_eq : (box5188_1_gram4_run0.bind (run row5188Orientation.signs 8 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b39732977693726196219321213032977693729371437192)) = box5188_1_gram4_run8 := by decide +kernel

private def box5188_1_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram4_run8.bind (run row5188Orientation.signs 8 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b397329776937261))).map Grid.toRows)
private def box5188_1_gram4_run16 : Option (Grid 12) := box5188_1_gram4_run16Rows.map Grid.ofRows
private theorem box5188_1_gram4_run16_eq : (box5188_1_gram4_run8.bind (run row5188Orientation.signs 8 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b397329776937261)) = box5188_1_gram4_run16 := by decide +kernel

private def box5188_1_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram4_run16.bind (run row5188Orientation.signs 8 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321b470647042702130421032103297b793769342936173b0637192913260327261))).map Grid.toRows)
private def box5188_1_gram4_run24 : Option (Grid 12) := box5188_1_gram4_run24Rows.map Grid.ofRows
private theorem box5188_1_gram4_run24_eq : (box5188_1_gram4_run16.bind (run row5188Orientation.signs 8 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321b470647042702130421032103297b793769342936173b0637192913260327261)) = box5188_1_gram4_run24 := by decide +kernel

private def box5188_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram4_run24.bind (run row5188Orientation.signs 8 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321b470647042702130421032103297b793))).map Grid.toRows)
private def box5188_1_gram4_run32 : Option (Grid 12) := box5188_1_gram4_run32Rows.map Grid.ofRows
private theorem box5188_1_gram4_run32_eq : (box5188_1_gram4_run24.bind (run row5188Orientation.signs 8 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321b470647042702130421032103297b793)) = box5188_1_gram4_run32 := by decide +kernel

private def box5188_1_gram4_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram4_run32.bind (run row5188Orientation.signs 8 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321))).map Grid.toRows)
private def box5188_1_gram4_run40 : Option (Grid 12) := box5188_1_gram4_run40Rows.map Grid.ofRows
private theorem box5188_1_gram4_run40_eq : (box5188_1_gram4_run32.bind (run row5188Orientation.signs 8 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321)) = box5188_1_gram4_run40 := by decide +kernel

private def box5188_1_gram4_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram4_run40.bind (run row5188Orientation.signs 8 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130))).map Grid.toRows)
private def box5188_1_gram4_run48 : Option (Grid 12) := box5188_1_gram4_run48Rows.map Grid.ofRows
private theorem box5188_1_gram4_run48_eq : (box5188_1_gram4_run40.bind (run row5188Orientation.signs 8 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130)) = box5188_1_gram4_run48 := by decide +kernel

private def box5188_1_gram4_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram4_run48.bind (run row5188Orientation.signs 8 0x74607640643064b9b476b7937693967340636043))).map Grid.toRows)
private def box5188_1_gram4_run56 : Option (Grid 12) := box5188_1_gram4_run56Rows.map Grid.ofRows
private theorem box5188_1_gram4_run56_eq : (box5188_1_gram4_run48.bind (run row5188Orientation.signs 8 0x74607640643064b9b476b7937693967340636043)) = box5188_1_gram4_run56 := by decide +kernel

private def box5188_1_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram4_run56.bind (run row5188Orientation.signs 2 0x74607640))).map Grid.toRows)
private def box5188_1_gram4_run64 : Option (Grid 12) := box5188_1_gram4_run64Rows.map Grid.ofRows
private theorem box5188_1_gram4_run64_eq : (box5188_1_gram4_run56.bind (run row5188Orientation.signs 2 0x74607640)) = box5188_1_gram4_run64 := by decide +kernel

private theorem box5188_1_gram4_run : box5188_1_gram3_left.bind (run row5188Orientation.signs 66 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297769372619621932121303297769372937143719272616431403193214397769391329631) = box5188_1_gram4_run64 :=
  run_from_eq row5188Orientation.signs 8 58 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297769372619621932121303297769372937143719272616431403193214397769391329631 box5188_1_gram4_run0_eq (run_from_eq row5188Orientation.signs 8 50 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b39732977693726196219321213032977693729371437192 box5188_1_gram4_run8_eq (run_from_eq row5188Orientation.signs 8 42 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b397329776937261 box5188_1_gram4_run16_eq (run_from_eq row5188Orientation.signs 8 34 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321b470647042702130421032103297b793769342936173b0637192913260327261 box5188_1_gram4_run24_eq (run_from_eq row5188Orientation.signs 8 26 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321b470647042702130421032103297b793 box5188_1_gram4_run32_eq (run_from_eq row5188Orientation.signs 8 18 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321 box5188_1_gram4_run40_eq (run_from_eq row5188Orientation.signs 8 10 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130 box5188_1_gram4_run48_eq (run_from_eq row5188Orientation.signs 8 2 0x74607640643064b9b476b7937693967340636043 box5188_1_gram4_run56_eq (box5188_1_gram4_run64_eq))))))))

def box5188_1_gram4 : Tree 12 := .close 66 0x74607640643064b9b476b793769396734063604343924031962176219321432142302130321064b9329772614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297769372619621932121303297769372937143719272616431403193214397769391329631
private theorem box5188_1_gram4_checked : box5188_1_gram4.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box5188_1_gram4_run (by decide +kernel)

private def box5188_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram3_right.bind (run row5188Orientation.signs 8 0x21307293321032977293726121303297726172637693))).map Grid.toRows)
private def box5188_1_gram5_run0 : Option (Grid 12) := box5188_1_gram5_run0Rows.map Grid.ofRows
private theorem box5188_1_gram5_run0_eq : (box5188_1_gram3_right.bind (run row5188Orientation.signs 8 0x21307293321032977293726121303297726172637693)) = box5188_1_gram5_run0 := by decide +kernel

private def box5188_1_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram5_run0.bind (run row5188Orientation.signs 3 0x213072933210))).map Grid.toRows)
private def box5188_1_gram5_run8 : Option (Grid 12) := box5188_1_gram5_run8Rows.map Grid.ofRows
private theorem box5188_1_gram5_run8_eq : (box5188_1_gram5_run0.bind (run row5188Orientation.signs 3 0x213072933210)) = box5188_1_gram5_run8 := by decide +kernel

private theorem box5188_1_gram5_run : box5188_1_gram3_right.bind (run row5188Orientation.signs 11 0x21307293321032977293726121303297726172637693) = box5188_1_gram5_run8 :=
  run_from_eq row5188Orientation.signs 8 3 0x21307293321032977293726121303297726172637693 box5188_1_gram5_run0_eq (box5188_1_gram5_run8_eq)

private def box5188_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram5_run8 0 0 2 3 (80415637690050) false).map Grid.toRows)
private def box5188_1_gram5_left : Option (Grid 12) := box5188_1_gram5_leftRows.map Grid.ofRows
private theorem box5188_1_gram5_left_eq : splitChild? row5188Orientation.signs box5188_1_gram5_run8 0 0 2 3 (80415637690050) false = box5188_1_gram5_left := by decide +kernel

private def box5188_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram5_run8 0 0 2 3 (80415637690050) true).map Grid.toRows)
private def box5188_1_gram5_right : Option (Grid 12) := box5188_1_gram5_rightRows.map Grid.ofRows
private theorem box5188_1_gram5_right_eq : splitChild? row5188Orientation.signs box5188_1_gram5_run8 0 0 2 3 (80415637690050) true = box5188_1_gram5_right := by decide +kernel

private def box5188_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram5_left.bind (run row5188Orientation.signs 8 0x10636152513253977592937253626521512072935192506260322130))).map Grid.toRows)
private def box5188_1_gram6_run0 : Option (Grid 12) := box5188_1_gram6_run0Rows.map Grid.ofRows
private theorem box5188_1_gram6_run0_eq : (box5188_1_gram5_left.bind (run row5188Orientation.signs 8 0x10636152513253977592937253626521512072935192506260322130)) = box5188_1_gram6_run0 := by decide +kernel

private def box5188_1_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram6_run0.bind (run row5188Orientation.signs 6 0x106361525132539775929372))).map Grid.toRows)
private def box5188_1_gram6_run8 : Option (Grid 12) := box5188_1_gram6_run8Rows.map Grid.ofRows
private theorem box5188_1_gram6_run8_eq : (box5188_1_gram6_run0.bind (run row5188Orientation.signs 6 0x106361525132539775929372)) = box5188_1_gram6_run8 := by decide +kernel

private theorem box5188_1_gram6_run : box5188_1_gram5_left.bind (run row5188Orientation.signs 14 0x10636152513253977592937253626521512072935192506260322130) = box5188_1_gram6_run8 :=
  run_from_eq row5188Orientation.signs 8 6 0x10636152513253977592937253626521512072935192506260322130 box5188_1_gram6_run0_eq (box5188_1_gram6_run8_eq)

def box5188_1_gram6 : Tree 12 := .close 14 0x10636152513253977592937253626521512072935192506260322130
private theorem box5188_1_gram6_checked : box5188_1_gram6.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box5188_1_gram6_run (by decide +kernel)

private def box5188_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram5_right.bind (run row5188Orientation.signs 8 0x316261525132213032105397536275216521213051203210729375927192519250629132603221303210))).map Grid.toRows)
private def box5188_1_gram7_run0 : Option (Grid 12) := box5188_1_gram7_run0Rows.map Grid.ofRows
private theorem box5188_1_gram7_run0_eq : (box5188_1_gram5_right.bind (run row5188Orientation.signs 8 0x316261525132213032105397536275216521213051203210729375927192519250629132603221303210)) = box5188_1_gram7_run0 := by decide +kernel

private def box5188_1_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram7_run0.bind (run row5188Orientation.signs 8 0x3162615251322130321053975362752165212130512032107293))).map Grid.toRows)
private def box5188_1_gram7_run8 : Option (Grid 12) := box5188_1_gram7_run8Rows.map Grid.ofRows
private theorem box5188_1_gram7_run8_eq : (box5188_1_gram7_run0.bind (run row5188Orientation.signs 8 0x3162615251322130321053975362752165212130512032107293)) = box5188_1_gram7_run8 := by decide +kernel

private def box5188_1_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram7_run8.bind (run row5188Orientation.signs 5 0x31626152513221303210))).map Grid.toRows)
private def box5188_1_gram7_run16 : Option (Grid 12) := box5188_1_gram7_run16Rows.map Grid.ofRows
private theorem box5188_1_gram7_run16_eq : (box5188_1_gram7_run8.bind (run row5188Orientation.signs 5 0x31626152513221303210)) = box5188_1_gram7_run16 := by decide +kernel

private theorem box5188_1_gram7_run : box5188_1_gram5_right.bind (run row5188Orientation.signs 21 0x316261525132213032105397536275216521213051203210729375927192519250629132603221303210) = box5188_1_gram7_run16 :=
  run_from_eq row5188Orientation.signs 8 13 0x316261525132213032105397536275216521213051203210729375927192519250629132603221303210 box5188_1_gram7_run0_eq (run_from_eq row5188Orientation.signs 8 5 0x3162615251322130321053975362752165212130512032107293 box5188_1_gram7_run8_eq (box5188_1_gram7_run16_eq))

def box5188_1_gram7 : Tree 12 := .close 21 0x316261525132213032105397536275216521213051203210729375927192519250629132603221303210
private theorem box5188_1_gram7_checked : box5188_1_gram7.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box5188_1_gram7_run (by decide +kernel)

def box5188_1_gram5 : Tree 12 := .split 11 0x21307293321032977293726121303297726172637693 2 3 (80415637690050) box5188_1_gram6 box5188_1_gram7
private theorem box5188_1_gram5_checked : box5188_1_gram5.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box5188_1_gram5_run box5188_1_gram5_left_eq box5188_1_gram5_right_eq box5188_1_gram6_checked box5188_1_gram7_checked

def box5188_1_gram3 : Tree 12 := .split 1 0x7295 3 9 (-154187808204553) box5188_1_gram4 box5188_1_gram5
private theorem box5188_1_gram3_checked : box5188_1_gram3.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box5188_1_gram3_run box5188_1_gram3_left_eq box5188_1_gram3_right_eq box5188_1_gram4_checked box5188_1_gram5_checked

private def box5188_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram2_right.bind (run row5188Orientation.signs 8 0x4210403143214210714340314321421040314321421096217295429591329321))).map Grid.toRows)
private def box5188_1_gram8_run0 : Option (Grid 12) := box5188_1_gram8_run0Rows.map Grid.ofRows
private theorem box5188_1_gram8_run0_eq : (box5188_1_gram2_right.bind (run row5188Orientation.signs 8 0x4210403143214210714340314321421040314321421096217295429591329321)) = box5188_1_gram8_run0 := by decide +kernel

private def box5188_1_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram8_run0.bind (run row5188Orientation.signs 8 0x42104031432142107143403143214210))).map Grid.toRows)
private def box5188_1_gram8_run8 : Option (Grid 12) := box5188_1_gram8_run8Rows.map Grid.ofRows
private theorem box5188_1_gram8_run8_eq : (box5188_1_gram8_run0.bind (run row5188Orientation.signs 8 0x42104031432142107143403143214210)) = box5188_1_gram8_run8 := by decide +kernel

private theorem box5188_1_gram8_run : box5188_1_gram2_right.bind (run row5188Orientation.signs 16 0x4210403143214210714340314321421040314321421096217295429591329321) = box5188_1_gram8_run8 :=
  run_from_eq row5188Orientation.signs 8 8 0x4210403143214210714340314321421040314321421096217295429591329321 box5188_1_gram8_run0_eq (box5188_1_gram8_run8_eq)

private def box5188_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram8_run8 0 0 3 9 (-149680827909603) false).map Grid.toRows)
private def box5188_1_gram8_left : Option (Grid 12) := box5188_1_gram8_leftRows.map Grid.ofRows
private theorem box5188_1_gram8_left_eq : splitChild? row5188Orientation.signs box5188_1_gram8_run8 0 0 3 9 (-149680827909603) false = box5188_1_gram8_left := by decide +kernel

private def box5188_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram8_run8 0 0 3 9 (-149680827909603) true).map Grid.toRows)
private def box5188_1_gram8_right : Option (Grid 12) := box5188_1_gram8_rightRows.map Grid.ofRows
private theorem box5188_1_gram8_right_eq : splitChild? row5188Orientation.signs box5188_1_gram8_run8 0 0 3 9 (-149680827909603) true = box5188_1_gram8_right := by decide +kernel

private def box5188_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram8_left.bind (run row5188Orientation.signs 8 0x217672957693617396217621932175402130329776936173916371637143549250927261963140319621439776934293906391329631))).map Grid.toRows)
private def box5188_1_gram9_run0 : Option (Grid 12) := box5188_1_gram9_run0Rows.map Grid.ofRows
private theorem box5188_1_gram9_run0_eq : (box5188_1_gram8_left.bind (run row5188Orientation.signs 8 0x217672957693617396217621932175402130329776936173916371637143549250927261963140319621439776934293906391329631)) = box5188_1_gram9_run0 := by decide +kernel

private def box5188_1_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram9_run0.bind (run row5188Orientation.signs 8 0x2176729576936173962176219321754021303297769361739163716371435492509272619631))).map Grid.toRows)
private def box5188_1_gram9_run8 : Option (Grid 12) := box5188_1_gram9_run8Rows.map Grid.ofRows
private theorem box5188_1_gram9_run8_eq : (box5188_1_gram9_run0.bind (run row5188Orientation.signs 8 0x2176729576936173962176219321754021303297769361739163716371435492509272619631)) = box5188_1_gram9_run8 := by decide +kernel

private def box5188_1_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram9_run8.bind (run row5188Orientation.signs 8 0x21767295769361739621762193217540213032977693))).map Grid.toRows)
private def box5188_1_gram9_run16 : Option (Grid 12) := box5188_1_gram9_run16Rows.map Grid.ofRows
private theorem box5188_1_gram9_run16_eq : (box5188_1_gram9_run8.bind (run row5188Orientation.signs 8 0x21767295769361739621762193217540213032977693)) = box5188_1_gram9_run16 := by decide +kernel

private def box5188_1_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram9_run16.bind (run row5188Orientation.signs 3 0x217672957693))).map Grid.toRows)
private def box5188_1_gram9_run24 : Option (Grid 12) := box5188_1_gram9_run24Rows.map Grid.ofRows
private theorem box5188_1_gram9_run24_eq : (box5188_1_gram9_run16.bind (run row5188Orientation.signs 3 0x217672957693)) = box5188_1_gram9_run24 := by decide +kernel

private theorem box5188_1_gram9_run : box5188_1_gram8_left.bind (run row5188Orientation.signs 27 0x217672957693617396217621932175402130329776936173916371637143549250927261963140319621439776934293906391329631) = box5188_1_gram9_run24 :=
  run_from_eq row5188Orientation.signs 8 19 0x217672957693617396217621932175402130329776936173916371637143549250927261963140319621439776934293906391329631 box5188_1_gram9_run0_eq (run_from_eq row5188Orientation.signs 8 11 0x2176729576936173962176219321754021303297769361739163716371435492509272619631 box5188_1_gram9_run8_eq (run_from_eq row5188Orientation.signs 8 3 0x21767295769361739621762193217540213032977693 box5188_1_gram9_run16_eq (box5188_1_gram9_run24_eq)))

def box5188_1_gram9 : Tree 12 := .close 27 0x217672957693617396217621932175402130329776936173916371637143549250927261963140319621439776934293906391329631
private theorem box5188_1_gram9_checked : box5188_1_gram9.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box5188_1_gram9_run (by decide +kernel)

private def box5188_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram8_right.bind (run row5188Orientation.signs 8 0x72957543924372435492536265214321423021305120321032974293617371435192506260327261403176214321427021304210321032977261403143212130329761737163726153977693))).map Grid.toRows)
private def box5188_1_gram10_run0 : Option (Grid 12) := box5188_1_gram10_run0Rows.map Grid.ofRows
private theorem box5188_1_gram10_run0_eq : (box5188_1_gram8_right.bind (run row5188Orientation.signs 8 0x72957543924372435492536265214321423021305120321032974293617371435192506260327261403176214321427021304210321032977261403143212130329761737163726153977693)) = box5188_1_gram10_run0 := by decide +kernel

private def box5188_1_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram10_run0.bind (run row5188Orientation.signs 8 0x729575439243724354925362652143214230213051203210329742936173714351925062603272614031762143214270213042103210329772614031))).map Grid.toRows)
private def box5188_1_gram10_run8 : Option (Grid 12) := box5188_1_gram10_run8Rows.map Grid.ofRows
private theorem box5188_1_gram10_run8_eq : (box5188_1_gram10_run0.bind (run row5188Orientation.signs 8 0x729575439243724354925362652143214230213051203210329742936173714351925062603272614031762143214270213042103210329772614031)) = box5188_1_gram10_run8 := by decide +kernel

private def box5188_1_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram10_run8.bind (run row5188Orientation.signs 8 0x7295754392437243549253626521432142302130512032103297429361737143519250626032726140317621))).map Grid.toRows)
private def box5188_1_gram10_run16 : Option (Grid 12) := box5188_1_gram10_run16Rows.map Grid.ofRows
private theorem box5188_1_gram10_run16_eq : (box5188_1_gram10_run8.bind (run row5188Orientation.signs 8 0x7295754392437243549253626521432142302130512032103297429361737143519250626032726140317621)) = box5188_1_gram10_run16 := by decide +kernel

private def box5188_1_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram10_run16.bind (run row5188Orientation.signs 8 0x72957543924372435492536265214321423021305120321032974293))).map Grid.toRows)
private def box5188_1_gram10_run24 : Option (Grid 12) := box5188_1_gram10_run24Rows.map Grid.ofRows
private theorem box5188_1_gram10_run24_eq : (box5188_1_gram10_run16.bind (run row5188Orientation.signs 8 0x72957543924372435492536265214321423021305120321032974293)) = box5188_1_gram10_run24 := by decide +kernel

private def box5188_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram10_run24.bind (run row5188Orientation.signs 6 0x729575439243724354925362))).map Grid.toRows)
private def box5188_1_gram10_run32 : Option (Grid 12) := box5188_1_gram10_run32Rows.map Grid.ofRows
private theorem box5188_1_gram10_run32_eq : (box5188_1_gram10_run24.bind (run row5188Orientation.signs 6 0x729575439243724354925362)) = box5188_1_gram10_run32 := by decide +kernel

private theorem box5188_1_gram10_run : box5188_1_gram8_right.bind (run row5188Orientation.signs 38 0x72957543924372435492536265214321423021305120321032974293617371435192506260327261403176214321427021304210321032977261403143212130329761737163726153977693) = box5188_1_gram10_run32 :=
  run_from_eq row5188Orientation.signs 8 30 0x72957543924372435492536265214321423021305120321032974293617371435192506260327261403176214321427021304210321032977261403143212130329761737163726153977693 box5188_1_gram10_run0_eq (run_from_eq row5188Orientation.signs 8 22 0x729575439243724354925362652143214230213051203210329742936173714351925062603272614031762143214270213042103210329772614031 box5188_1_gram10_run8_eq (run_from_eq row5188Orientation.signs 8 14 0x7295754392437243549253626521432142302130512032103297429361737143519250626032726140317621 box5188_1_gram10_run16_eq (run_from_eq row5188Orientation.signs 8 6 0x72957543924372435492536265214321423021305120321032974293 box5188_1_gram10_run24_eq (box5188_1_gram10_run32_eq))))

def box5188_1_gram10 : Tree 12 := .close 38 0x72957543924372435492536265214321423021305120321032974293617371435192506260327261403176214321427021304210321032977261403143212130329761737163726153977693
private theorem box5188_1_gram10_checked : box5188_1_gram10.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box5188_1_gram10_run (by decide +kernel)

def box5188_1_gram8 : Tree 12 := .split 16 0x4210403143214210714340314321421040314321421096217295429591329321 3 9 (-149680827909603) box5188_1_gram9 box5188_1_gram10
private theorem box5188_1_gram8_checked : box5188_1_gram8.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box5188_1_gram8_run box5188_1_gram8_left_eq box5188_1_gram8_right_eq box5188_1_gram9_checked box5188_1_gram10_checked

def box5188_1_gram2 : Tree 12 := .split 0 0x0 2 9 (62142239410324) box5188_1_gram3 box5188_1_gram8
private theorem box5188_1_gram2_checked : box5188_1_gram2.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box5188_1_gram2_run box5188_1_gram2_left_eq box5188_1_gram2_right_eq box5188_1_gram3_checked box5188_1_gram8_checked

private theorem box5188_1_gram11_run : box5188_1_gram1_right.bind (run row5188Orientation.signs 0 0x0) = box5188_1_gram1_right :=
  run_from_zero row5188Orientation.signs 0 box5188_1_gram1_right

private def box5188_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram1_right 0 0 3 9 (-62142239410325) false).map Grid.toRows)
private def box5188_1_gram11_left : Option (Grid 12) := box5188_1_gram11_leftRows.map Grid.ofRows
private theorem box5188_1_gram11_left_eq : splitChild? row5188Orientation.signs box5188_1_gram1_right 0 0 3 9 (-62142239410325) false = box5188_1_gram11_left := by decide +kernel

private def box5188_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram1_right 0 0 3 9 (-62142239410325) true).map Grid.toRows)
private def box5188_1_gram11_right : Option (Grid 12) := box5188_1_gram11_rightRows.map Grid.ofRows
private theorem box5188_1_gram11_right_eq : splitChild? row5188Orientation.signs box5188_1_gram1_right 0 0 3 9 (-62142239410325) true = box5188_1_gram11_right := by decide +kernel

private theorem box5188_1_gram12_run : box5188_1_gram11_left.bind (run row5188Orientation.signs 0 0x0) = box5188_1_gram11_left :=
  run_from_zero row5188Orientation.signs 0 box5188_1_gram11_left

private def box5188_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram11_left 0 0 2 9 (62142239410324) false).map Grid.toRows)
private def box5188_1_gram12_left : Option (Grid 12) := box5188_1_gram12_leftRows.map Grid.ofRows
private theorem box5188_1_gram12_left_eq : splitChild? row5188Orientation.signs box5188_1_gram11_left 0 0 2 9 (62142239410324) false = box5188_1_gram12_left := by decide +kernel

private def box5188_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram11_left 0 0 2 9 (62142239410324) true).map Grid.toRows)
private def box5188_1_gram12_right : Option (Grid 12) := box5188_1_gram12_rightRows.map Grid.ofRows
private theorem box5188_1_gram12_right_eq : splitChild? row5188Orientation.signs box5188_1_gram11_left 0 0 2 9 (62142239410324) true = box5188_1_gram12_right := by decide +kernel

private def box5188_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram12_left.bind (run row5188Orientation.signs 1 0x7295))).map Grid.toRows)
private def box5188_1_gram13_run0 : Option (Grid 12) := box5188_1_gram13_run0Rows.map Grid.ofRows
private theorem box5188_1_gram13_run0_eq : (box5188_1_gram12_left.bind (run row5188Orientation.signs 1 0x7295)) = box5188_1_gram13_run0 := by decide +kernel

private theorem box5188_1_gram13_run : box5188_1_gram12_left.bind (run row5188Orientation.signs 1 0x7295) = box5188_1_gram13_run0 :=
  box5188_1_gram13_run0_eq

private def box5188_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram13_run0 0 0 2 3 (77388515816919) false).map Grid.toRows)
private def box5188_1_gram13_left : Option (Grid 12) := box5188_1_gram13_leftRows.map Grid.ofRows
private theorem box5188_1_gram13_left_eq : splitChild? row5188Orientation.signs box5188_1_gram13_run0 0 0 2 3 (77388515816919) false = box5188_1_gram13_left := by decide +kernel

private def box5188_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram13_run0 0 0 2 3 (77388515816919) true).map Grid.toRows)
private def box5188_1_gram13_right : Option (Grid 12) := box5188_1_gram13_rightRows.map Grid.ofRows
private theorem box5188_1_gram13_right_eq : splitChild? row5188Orientation.signs box5188_1_gram13_run0 0 0 2 3 (77388515816919) true = box5188_1_gram13_right := by decide +kernel

private def box5188_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram13_left.bind (run row5188Orientation.signs 8 0xb1949132b4702130b165b065b793516350635362b062506251323261b251652151205397b3655062b152513275216521213051205397b265b1945192536275405062913271326032326165216130213051205192506291326032326172302130))).map Grid.toRows)
private def box5188_1_gram14_run0 : Option (Grid 12) := box5188_1_gram14_run0Rows.map Grid.ofRows
private theorem box5188_1_gram14_run0_eq : (box5188_1_gram13_left.bind (run row5188Orientation.signs 8 0xb1949132b4702130b165b065b793516350635362b062506251323261b251652151205397b3655062b152513275216521213051205397b265b1945192536275405062913271326032326165216130213051205192506291326032326172302130)) = box5188_1_gram14_run0 := by decide +kernel

private def box5188_1_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram14_run0.bind (run row5188Orientation.signs 8 0xb1949132b4702130b165b065b793516350635362b062506251323261b251652151205397b3655062b152513275216521213051205397b265b19451925362754050629132713260323261652161302130))).map Grid.toRows)
private def box5188_1_gram14_run8 : Option (Grid 12) := box5188_1_gram14_run8Rows.map Grid.ofRows
private theorem box5188_1_gram14_run8_eq : (box5188_1_gram14_run0.bind (run row5188Orientation.signs 8 0xb1949132b4702130b165b065b793516350635362b062506251323261b251652151205397b3655062b152513275216521213051205397b265b19451925362754050629132713260323261652161302130)) = box5188_1_gram14_run8 := by decide +kernel

private def box5188_1_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram14_run8.bind (run row5188Orientation.signs 8 0xb1949132b4702130b165b065b793516350635362b062506251323261b251652151205397b3655062b152513275216521213051205397b265b194519253627540))).map Grid.toRows)
private def box5188_1_gram14_run16 : Option (Grid 12) := box5188_1_gram14_run16Rows.map Grid.ofRows
private theorem box5188_1_gram14_run16_eq : (box5188_1_gram14_run8.bind (run row5188Orientation.signs 8 0xb1949132b4702130b165b065b793516350635362b062506251323261b251652151205397b3655062b152513275216521213051205397b265b194519253627540)) = box5188_1_gram14_run16 := by decide +kernel

private def box5188_1_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram14_run16.bind (run row5188Orientation.signs 8 0xb1949132b4702130b165b065b793516350635362b062506251323261b251652151205397b3655062b152513275216521))).map Grid.toRows)
private def box5188_1_gram14_run24 : Option (Grid 12) := box5188_1_gram14_run24Rows.map Grid.ofRows
private theorem box5188_1_gram14_run24_eq : (box5188_1_gram14_run16.bind (run row5188Orientation.signs 8 0xb1949132b4702130b165b065b793516350635362b062506251323261b251652151205397b3655062b152513275216521)) = box5188_1_gram14_run24 := by decide +kernel

private def box5188_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram14_run24.bind (run row5188Orientation.signs 8 0xb1949132b4702130b165b065b793516350635362b062506251323261b2516521))).map Grid.toRows)
private def box5188_1_gram14_run32 : Option (Grid 12) := box5188_1_gram14_run32Rows.map Grid.ofRows
private theorem box5188_1_gram14_run32_eq : (box5188_1_gram14_run24.bind (run row5188Orientation.signs 8 0xb1949132b4702130b165b065b793516350635362b062506251323261b2516521)) = box5188_1_gram14_run32 := by decide +kernel

private def box5188_1_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram14_run32.bind (run row5188Orientation.signs 8 0xb1949132b4702130b165b065b7935163))).map Grid.toRows)
private def box5188_1_gram14_run40 : Option (Grid 12) := box5188_1_gram14_run40Rows.map Grid.ofRows
private theorem box5188_1_gram14_run40_eq : (box5188_1_gram14_run32.bind (run row5188Orientation.signs 8 0xb1949132b4702130b165b065b7935163)) = box5188_1_gram14_run40 := by decide +kernel

private theorem box5188_1_gram14_run : box5188_1_gram13_left.bind (run row5188Orientation.signs 48 0xb1949132b4702130b165b065b793516350635362b062506251323261b251652151205397b3655062b152513275216521213051205397b265b1945192536275405062913271326032326165216130213051205192506291326032326172302130) = box5188_1_gram14_run40 :=
  run_from_eq row5188Orientation.signs 8 40 0xb1949132b4702130b165b065b793516350635362b062506251323261b251652151205397b3655062b152513275216521213051205397b265b1945192536275405062913271326032326165216130213051205192506291326032326172302130 box5188_1_gram14_run0_eq (run_from_eq row5188Orientation.signs 8 32 0xb1949132b4702130b165b065b793516350635362b062506251323261b251652151205397b3655062b152513275216521213051205397b265b19451925362754050629132713260323261652161302130 box5188_1_gram14_run8_eq (run_from_eq row5188Orientation.signs 8 24 0xb1949132b4702130b165b065b793516350635362b062506251323261b251652151205397b3655062b152513275216521213051205397b265b194519253627540 box5188_1_gram14_run16_eq (run_from_eq row5188Orientation.signs 8 16 0xb1949132b4702130b165b065b793516350635362b062506251323261b251652151205397b3655062b152513275216521 box5188_1_gram14_run24_eq (run_from_eq row5188Orientation.signs 8 8 0xb1949132b4702130b165b065b793516350635362b062506251323261b2516521 box5188_1_gram14_run32_eq (box5188_1_gram14_run40_eq)))))

def box5188_1_gram14 : Tree 12 := .close 48 0xb1949132b4702130b165b065b793516350635362b062506251323261b251652151205397b3655062b152513275216521213051205397b265b1945192536275405062913271326032326165216130213051205192506291326032326172302130
private theorem box5188_1_gram14_checked : box5188_1_gram14.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box5188_1_gram14_run (by decide +kernel)

private def box5188_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram13_right.bind (run row5188Orientation.signs 8 0x5321513053205397506250327521652153205397729372635063513276217521652121305120321053977263519253625062913261326032762175216521213051203210726351925062913260327621213032102130))).map Grid.toRows)
private def box5188_1_gram15_run0 : Option (Grid 12) := box5188_1_gram15_run0Rows.map Grid.ofRows
private theorem box5188_1_gram15_run0_eq : (box5188_1_gram13_right.bind (run row5188Orientation.signs 8 0x5321513053205397506250327521652153205397729372635063513276217521652121305120321053977263519253625062913261326032762175216521213051203210726351925062913260327621213032102130)) = box5188_1_gram15_run0 := by decide +kernel

private def box5188_1_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram15_run0.bind (run row5188Orientation.signs 8 0x53215130532053975062503275216521532053977293726350635132762175216521213051203210539772635192536250629132613260327621752165212130512032107263))).map Grid.toRows)
private def box5188_1_gram15_run8 : Option (Grid 12) := box5188_1_gram15_run8Rows.map Grid.ofRows
private theorem box5188_1_gram15_run8_eq : (box5188_1_gram15_run0.bind (run row5188Orientation.signs 8 0x53215130532053975062503275216521532053977293726350635132762175216521213051203210539772635192536250629132613260327621752165212130512032107263)) = box5188_1_gram15_run8 := by decide +kernel

private def box5188_1_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram15_run8.bind (run row5188Orientation.signs 8 0x532151305320539750625032752165215320539772937263506351327621752165212130512032105397726351925362506291326132))).map Grid.toRows)
private def box5188_1_gram15_run16 : Option (Grid 12) := box5188_1_gram15_run16Rows.map Grid.ofRows
private theorem box5188_1_gram15_run16_eq : (box5188_1_gram15_run8.bind (run row5188Orientation.signs 8 0x532151305320539750625032752165215320539772937263506351327621752165212130512032105397726351925362506291326132)) = box5188_1_gram15_run16 := by decide +kernel

private def box5188_1_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram15_run16.bind (run row5188Orientation.signs 8 0x5321513053205397506250327521652153205397729372635063513276217521652121305120))).map Grid.toRows)
private def box5188_1_gram15_run24 : Option (Grid 12) := box5188_1_gram15_run24Rows.map Grid.ofRows
private theorem box5188_1_gram15_run24_eq : (box5188_1_gram15_run16.bind (run row5188Orientation.signs 8 0x5321513053205397506250327521652153205397729372635063513276217521652121305120)) = box5188_1_gram15_run24 := by decide +kernel

private def box5188_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram15_run24.bind (run row5188Orientation.signs 8 0x53215130532053975062503275216521532053977293))).map Grid.toRows)
private def box5188_1_gram15_run32 : Option (Grid 12) := box5188_1_gram15_run32Rows.map Grid.ofRows
private theorem box5188_1_gram15_run32_eq : (box5188_1_gram15_run24.bind (run row5188Orientation.signs 8 0x53215130532053975062503275216521532053977293)) = box5188_1_gram15_run32 := by decide +kernel

private def box5188_1_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram15_run32.bind (run row5188Orientation.signs 3 0x532151305320))).map Grid.toRows)
private def box5188_1_gram15_run40 : Option (Grid 12) := box5188_1_gram15_run40Rows.map Grid.ofRows
private theorem box5188_1_gram15_run40_eq : (box5188_1_gram15_run32.bind (run row5188Orientation.signs 3 0x532151305320)) = box5188_1_gram15_run40 := by decide +kernel

private theorem box5188_1_gram15_run : box5188_1_gram13_right.bind (run row5188Orientation.signs 43 0x5321513053205397506250327521652153205397729372635063513276217521652121305120321053977263519253625062913261326032762175216521213051203210726351925062913260327621213032102130) = box5188_1_gram15_run40 :=
  run_from_eq row5188Orientation.signs 8 35 0x5321513053205397506250327521652153205397729372635063513276217521652121305120321053977263519253625062913261326032762175216521213051203210726351925062913260327621213032102130 box5188_1_gram15_run0_eq (run_from_eq row5188Orientation.signs 8 27 0x53215130532053975062503275216521532053977293726350635132762175216521213051203210539772635192536250629132613260327621752165212130512032107263 box5188_1_gram15_run8_eq (run_from_eq row5188Orientation.signs 8 19 0x532151305320539750625032752165215320539772937263506351327621752165212130512032105397726351925362506291326132 box5188_1_gram15_run16_eq (run_from_eq row5188Orientation.signs 8 11 0x5321513053205397506250327521652153205397729372635063513276217521652121305120 box5188_1_gram15_run24_eq (run_from_eq row5188Orientation.signs 8 3 0x53215130532053975062503275216521532053977293 box5188_1_gram15_run32_eq (box5188_1_gram15_run40_eq)))))

def box5188_1_gram15 : Tree 12 := .close 43 0x5321513053205397506250327521652153205397729372635063513276217521652121305120321053977263519253625062913261326032762175216521213051203210726351925062913260327621213032102130
private theorem box5188_1_gram15_checked : box5188_1_gram15.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box5188_1_gram15_run (by decide +kernel)

def box5188_1_gram13 : Tree 12 := .split 1 0x7295 2 3 (77388515816919) box5188_1_gram14 box5188_1_gram15
private theorem box5188_1_gram13_checked : box5188_1_gram13.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box5188_1_gram13_run box5188_1_gram13_left_eq box5188_1_gram13_right_eq box5188_1_gram14_checked box5188_1_gram15_checked

private def box5188_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram12_right.bind (run row5188Orientation.signs 8 0x42104031432142104031432142104295))).map Grid.toRows)
private def box5188_1_gram16_run0 : Option (Grid 12) := box5188_1_gram16_run0Rows.map Grid.ofRows
private theorem box5188_1_gram16_run0_eq : (box5188_1_gram12_right.bind (run row5188Orientation.signs 8 0x42104031432142104031432142104295)) = box5188_1_gram16_run0 := by decide +kernel

private theorem box5188_1_gram16_run : box5188_1_gram12_right.bind (run row5188Orientation.signs 8 0x42104031432142104031432142104295) = box5188_1_gram16_run0 :=
  box5188_1_gram16_run0_eq

private def box5188_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram16_run0 0 0 2 3 (77388515816919) false).map Grid.toRows)
private def box5188_1_gram16_left : Option (Grid 12) := box5188_1_gram16_leftRows.map Grid.ofRows
private theorem box5188_1_gram16_left_eq : splitChild? row5188Orientation.signs box5188_1_gram16_run0 0 0 2 3 (77388515816919) false = box5188_1_gram16_left := by decide +kernel

private def box5188_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram16_run0 0 0 2 3 (77388515816919) true).map Grid.toRows)
private def box5188_1_gram16_right : Option (Grid 12) := box5188_1_gram16_rightRows.map Grid.ofRows
private theorem box5188_1_gram16_right_eq : splitChild? row5188Orientation.signs box5188_1_gram16_run0 0 0 2 3 (77388515816919) true = box5188_1_gram16_right := by decide +kernel

private def box5188_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram16_left.bind (run row5188Orientation.signs 8 0x54935473539293725362652143214230613021305120539732977295403143217540213042107293724351925062603232614031432172302130))).map Grid.toRows)
private def box5188_1_gram17_run0 : Option (Grid 12) := box5188_1_gram17_run0Rows.map Grid.ofRows
private theorem box5188_1_gram17_run0_eq : (box5188_1_gram16_left.bind (run row5188Orientation.signs 8 0x54935473539293725362652143214230613021305120539732977295403143217540213042107293724351925062603232614031432172302130)) = box5188_1_gram17_run0 := by decide +kernel

private def box5188_1_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram17_run0.bind (run row5188Orientation.signs 8 0x549354735392937253626521432142306130213051205397329772954031432175402130421072937243))).map Grid.toRows)
private def box5188_1_gram17_run8 : Option (Grid 12) := box5188_1_gram17_run8Rows.map Grid.ofRows
private theorem box5188_1_gram17_run8_eq : (box5188_1_gram17_run0.bind (run row5188Orientation.signs 8 0x549354735392937253626521432142306130213051205397329772954031432175402130421072937243)) = box5188_1_gram17_run8 := by decide +kernel

private def box5188_1_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram17_run8.bind (run row5188Orientation.signs 8 0x5493547353929372536265214321423061302130512053973297))).map Grid.toRows)
private def box5188_1_gram17_run16 : Option (Grid 12) := box5188_1_gram17_run16Rows.map Grid.ofRows
private theorem box5188_1_gram17_run16_eq : (box5188_1_gram17_run8.bind (run row5188Orientation.signs 8 0x5493547353929372536265214321423061302130512053973297)) = box5188_1_gram17_run16 := by decide +kernel

private def box5188_1_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram17_run16.bind (run row5188Orientation.signs 5 0x54935473539293725362))).map Grid.toRows)
private def box5188_1_gram17_run24 : Option (Grid 12) := box5188_1_gram17_run24Rows.map Grid.ofRows
private theorem box5188_1_gram17_run24_eq : (box5188_1_gram17_run16.bind (run row5188Orientation.signs 5 0x54935473539293725362)) = box5188_1_gram17_run24 := by decide +kernel

private theorem box5188_1_gram17_run : box5188_1_gram16_left.bind (run row5188Orientation.signs 29 0x54935473539293725362652143214230613021305120539732977295403143217540213042107293724351925062603232614031432172302130) = box5188_1_gram17_run24 :=
  run_from_eq row5188Orientation.signs 8 21 0x54935473539293725362652143214230613021305120539732977295403143217540213042107293724351925062603232614031432172302130 box5188_1_gram17_run0_eq (run_from_eq row5188Orientation.signs 8 13 0x549354735392937253626521432142306130213051205397329772954031432175402130421072937243 box5188_1_gram17_run8_eq (run_from_eq row5188Orientation.signs 8 5 0x5493547353929372536265214321423061302130512053973297 box5188_1_gram17_run16_eq (box5188_1_gram17_run24_eq)))

def box5188_1_gram17 : Tree 12 := .close 29 0x54935473539293725362652143214230613021305120539732977295403143217540213042107293724351925062603232614031432172302130
private theorem box5188_1_gram17_checked : box5188_1_gram17.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box5188_1_gram17_run (by decide +kernel)

private def box5188_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram16_right.bind (run row5188Orientation.signs 8 0x329772957243754054925062603240314321423042103210432140212130))).map Grid.toRows)
private def box5188_1_gram18_run0 : Option (Grid 12) := box5188_1_gram18_run0Rows.map Grid.ofRows
private theorem box5188_1_gram18_run0_eq : (box5188_1_gram16_right.bind (run row5188Orientation.signs 8 0x329772957243754054925062603240314321423042103210432140212130)) = box5188_1_gram18_run0 := by decide +kernel

private def box5188_1_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram18_run0.bind (run row5188Orientation.signs 7 0x3297729572437540549250626032))).map Grid.toRows)
private def box5188_1_gram18_run8 : Option (Grid 12) := box5188_1_gram18_run8Rows.map Grid.ofRows
private theorem box5188_1_gram18_run8_eq : (box5188_1_gram18_run0.bind (run row5188Orientation.signs 7 0x3297729572437540549250626032)) = box5188_1_gram18_run8 := by decide +kernel

private theorem box5188_1_gram18_run : box5188_1_gram16_right.bind (run row5188Orientation.signs 15 0x329772957243754054925062603240314321423042103210432140212130) = box5188_1_gram18_run8 :=
  run_from_eq row5188Orientation.signs 8 7 0x329772957243754054925062603240314321423042103210432140212130 box5188_1_gram18_run0_eq (box5188_1_gram18_run8_eq)

def box5188_1_gram18 : Tree 12 := .close 15 0x329772957243754054925062603240314321423042103210432140212130
private theorem box5188_1_gram18_checked : box5188_1_gram18.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box5188_1_gram18_run (by decide +kernel)

def box5188_1_gram16 : Tree 12 := .split 8 0x42104031432142104031432142104295 2 3 (77388515816919) box5188_1_gram17 box5188_1_gram18
private theorem box5188_1_gram16_checked : box5188_1_gram16.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box5188_1_gram16_run box5188_1_gram16_left_eq box5188_1_gram16_right_eq box5188_1_gram17_checked box5188_1_gram18_checked

def box5188_1_gram12 : Tree 12 := .split 0 0x0 2 9 (62142239410324) box5188_1_gram13 box5188_1_gram16
private theorem box5188_1_gram12_checked : box5188_1_gram12.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box5188_1_gram12_run box5188_1_gram12_left_eq box5188_1_gram12_right_eq box5188_1_gram13_checked box5188_1_gram16_checked

private def box5188_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram11_right.bind (run row5188Orientation.signs 2 0x53979073))).map Grid.toRows)
private def box5188_1_gram19_run0 : Option (Grid 12) := box5188_1_gram19_run0Rows.map Grid.ofRows
private theorem box5188_1_gram19_run0_eq : (box5188_1_gram11_right.bind (run row5188Orientation.signs 2 0x53979073)) = box5188_1_gram19_run0 := by decide +kernel

private theorem box5188_1_gram19_run : box5188_1_gram11_right.bind (run row5188Orientation.signs 2 0x53979073) = box5188_1_gram19_run0 :=
  box5188_1_gram19_run0_eq

private def box5188_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram19_run0 0 0 2 9 (62142239410324) false).map Grid.toRows)
private def box5188_1_gram19_left : Option (Grid 12) := box5188_1_gram19_leftRows.map Grid.ofRows
private theorem box5188_1_gram19_left_eq : splitChild? row5188Orientation.signs box5188_1_gram19_run0 0 0 2 9 (62142239410324) false = box5188_1_gram19_left := by decide +kernel

private def box5188_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram19_run0 0 0 2 9 (62142239410324) true).map Grid.toRows)
private def box5188_1_gram19_right : Option (Grid 12) := box5188_1_gram19_rightRows.map Grid.ofRows
private theorem box5188_1_gram19_right_eq : splitChild? row5188Orientation.signs box5188_1_gram19_run0 0 0 2 9 (62142239410324) true = box5188_1_gram19_right := by decide +kernel

private theorem box5188_1_gram20_run : box5188_1_gram19_left.bind (run row5188Orientation.signs 0 0x0) = box5188_1_gram19_left :=
  run_from_zero row5188Orientation.signs 0 box5188_1_gram19_left

private def box5188_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram19_left 0 0 2 3 (77388515816919) false).map Grid.toRows)
private def box5188_1_gram20_left : Option (Grid 12) := box5188_1_gram20_leftRows.map Grid.ofRows
private theorem box5188_1_gram20_left_eq : splitChild? row5188Orientation.signs box5188_1_gram19_left 0 0 2 3 (77388515816919) false = box5188_1_gram20_left := by decide +kernel

private def box5188_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram19_left 0 0 2 3 (77388515816919) true).map Grid.toRows)
private def box5188_1_gram20_right : Option (Grid 12) := box5188_1_gram20_rightRows.map Grid.ofRows
private theorem box5188_1_gram20_right_eq : splitChild? row5188Orientation.signs box5188_1_gram19_left 0 0 2 3 (77388515816919) true = box5188_1_gram20_right := by decide +kernel

private def box5188_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram20_left.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194b793516350925362506291329032603232616521b0212130b365b265b1655194516353623261403165216130213051205062b15291326032437132616521613021305120519450629132603232612130))).map Grid.toRows)
private def box5188_1_gram21_run0 : Option (Grid 12) := box5188_1_gram21_run0Rows.map Grid.ofRows
private theorem box5188_1_gram21_run0_eq : (box5188_1_gram20_left.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194b793516350925362506291329032603232616521b0212130b365b265b1655194516353623261403165216130213051205062b15291326032437132616521613021305120519450629132603232612130)) = box5188_1_gram21_run0 := by decide +kernel

private def box5188_1_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram21_run0.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194b793516350925362506291329032603232616521b0212130b365b265b1655194516353623261403165216130213051205062b152913260324371326165216130))).map Grid.toRows)
private def box5188_1_gram21_run8 : Option (Grid 12) := box5188_1_gram21_run8Rows.map Grid.ofRows
private theorem box5188_1_gram21_run8_eq : (box5188_1_gram21_run0.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194b793516350925362506291329032603232616521b0212130b365b265b1655194516353623261403165216130213051205062b152913260324371326165216130)) = box5188_1_gram21_run8 := by decide +kernel

private def box5188_1_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram21_run8.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194b793516350925362506291329032603232616521b0212130b365b265b165519451635362326140316521613021305120))).map Grid.toRows)
private def box5188_1_gram21_run16 : Option (Grid 12) := box5188_1_gram21_run16Rows.map Grid.ofRows
private theorem box5188_1_gram21_run16_eq : (box5188_1_gram21_run8.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194b793516350925362506291329032603232616521b0212130b365b265b165519451635362326140316521613021305120)) = box5188_1_gram21_run16 := by decide +kernel

private def box5188_1_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram21_run16.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194b793516350925362506291329032603232616521b0212130b365b265b1655194))).map Grid.toRows)
private def box5188_1_gram21_run24 : Option (Grid 12) := box5188_1_gram21_run24Rows.map Grid.ofRows
private theorem box5188_1_gram21_run24_eq : (box5188_1_gram21_run16.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194b793516350925362506291329032603232616521b0212130b365b265b1655194)) = box5188_1_gram21_run24 := by decide +kernel

private def box5188_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram21_run24.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194b7935163509253625062913290326032))).map Grid.toRows)
private def box5188_1_gram21_run32 : Option (Grid 12) := box5188_1_gram21_run32Rows.map Grid.ofRows
private theorem box5188_1_gram21_run32_eq : (box5188_1_gram21_run24.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194b7935163509253625062913290326032)) = box5188_1_gram21_run32 := by decide +kernel

private def box5188_1_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram21_run32.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194))).map Grid.toRows)
private def box5188_1_gram21_run40 : Option (Grid 12) := box5188_1_gram21_run40Rows.map Grid.ofRows
private theorem box5188_1_gram21_run40_eq : (box5188_1_gram21_run32.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194)) = box5188_1_gram21_run40 := by decide +kernel

private def box5188_1_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram21_run40.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b19451639653))).map Grid.toRows)
private def box5188_1_gram21_run48 : Option (Grid 12) := box5188_1_gram21_run48Rows.map Grid.ofRows
private theorem box5188_1_gram21_run48_eq : (box5188_1_gram21_run40.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b19451639653)) = box5188_1_gram21_run48 := by decide +kernel

private theorem box5188_1_gram21_run : box5188_1_gram20_left.bind (run row5188Orientation.signs 56 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194b793516350925362506291329032603232616521b0212130b365b265b1655194516353623261403165216130213051205062b15291326032437132616521613021305120519450629132603232612130) = box5188_1_gram21_run48 :=
  run_from_eq row5188Orientation.signs 8 48 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194b793516350925362506291329032603232616521b0212130b365b265b1655194516353623261403165216130213051205062b15291326032437132616521613021305120519450629132603232612130 box5188_1_gram21_run0_eq (run_from_eq row5188Orientation.signs 8 40 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194b793516350925362506291329032603232616521b0212130b365b265b1655194516353623261403165216130213051205062b152913260324371326165216130 box5188_1_gram21_run8_eq (run_from_eq row5188Orientation.signs 8 32 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194b793516350925362506291329032603232616521b0212130b365b265b165519451635362326140316521613021305120 box5188_1_gram21_run16_eq (run_from_eq row5188Orientation.signs 8 24 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194b793516350925362506291329032603232616521b0212130b365b265b1655194 box5188_1_gram21_run24_eq (run_from_eq row5188Orientation.signs 8 16 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194b7935163509253625062913290326032 box5188_1_gram21_run32_eq (run_from_eq row5188Orientation.signs 8 8 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194 box5188_1_gram21_run40_eq (box5188_1_gram21_run48_eq))))))

def box5188_1_gram21 : Tree 12 := .close 56 0x952191b651b661b5b165b194516396535362965291326521b4702130b0655194b793516350925362506291329032603232616521b0212130b365b265b1655194516353623261403165216130213051205062b15291326032437132616521613021305120519450629132603232612130
private theorem box5188_1_gram21_checked : box5188_1_gram21.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box5188_1_gram21_run (by decide +kernel)

private def box5188_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram20_right.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194b470b450b487b065b7937063965350925362b062506296526032b2516521549051203210b365b265b165b1945194769350629652b152905291329032603265212130532051203210b487519250925062913290326032213032102130))).map Grid.toRows)
private def box5188_1_gram22_run0 : Option (Grid 12) := box5188_1_gram22_run0Rows.map Grid.ofRows
private theorem box5188_1_gram22_run0_eq : (box5188_1_gram20_right.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194b470b450b487b065b7937063965350925362b062506296526032b2516521549051203210b365b265b165b1945194769350629652b152905291329032603265212130532051203210b487519250925062913290326032213032102130)) = box5188_1_gram22_run0 := by decide +kernel

private def box5188_1_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram22_run0.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194b470b450b487b065b7937063965350925362b062506296526032b2516521549051203210b365b265b165b1945194769350629652b152905291329032603265212130532051203210b4875192))).map Grid.toRows)
private def box5188_1_gram22_run8 : Option (Grid 12) := box5188_1_gram22_run8Rows.map Grid.ofRows
private theorem box5188_1_gram22_run8_eq : (box5188_1_gram22_run0.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194b470b450b487b065b7937063965350925362b062506296526032b2516521549051203210b365b265b165b1945194769350629652b152905291329032603265212130532051203210b4875192)) = box5188_1_gram22_run8 := by decide +kernel

private def box5188_1_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram22_run8.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194b470b450b487b065b7937063965350925362b062506296526032b2516521549051203210b365b265b165b1945194769350629652b152905291329032))).map Grid.toRows)
private def box5188_1_gram22_run16 : Option (Grid 12) := box5188_1_gram22_run16Rows.map Grid.ofRows
private theorem box5188_1_gram22_run16_eq : (box5188_1_gram22_run8.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194b470b450b487b065b7937063965350925362b062506296526032b2516521549051203210b365b265b165b1945194769350629652b152905291329032)) = box5188_1_gram22_run16 := by decide +kernel

private def box5188_1_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram22_run16.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194b470b450b487b065b7937063965350925362b062506296526032b2516521549051203210b365b265b165b194))).map Grid.toRows)
private def box5188_1_gram22_run24 : Option (Grid 12) := box5188_1_gram22_run24Rows.map Grid.ofRows
private theorem box5188_1_gram22_run24_eq : (box5188_1_gram22_run16.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194b470b450b487b065b7937063965350925362b062506296526032b2516521549051203210b365b265b165b194)) = box5188_1_gram22_run24 := by decide +kernel

private def box5188_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram22_run24.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194b470b450b487b065b7937063965350925362b062506296526032b251))).map Grid.toRows)
private def box5188_1_gram22_run32 : Option (Grid 12) := box5188_1_gram22_run32Rows.map Grid.ofRows
private theorem box5188_1_gram22_run32_eq : (box5188_1_gram22_run24.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194b470b450b487b065b7937063965350925362b062506296526032b251)) = box5188_1_gram22_run32 := by decide +kernel

private def box5188_1_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram22_run32.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194b470b450b487b065b7937063))).map Grid.toRows)
private def box5188_1_gram22_run40 : Option (Grid 12) := box5188_1_gram22_run40Rows.map Grid.ofRows
private theorem box5188_1_gram22_run40_eq : (box5188_1_gram22_run32.bind (run row5188Orientation.signs 8 0x952191b651b661b5b165b194b470b450b487b065b7937063)) = box5188_1_gram22_run40 := by decide +kernel

private def box5188_1_gram22_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram22_run40.bind (run row5188Orientation.signs 4 0x952191b651b661b5))).map Grid.toRows)
private def box5188_1_gram22_run48 : Option (Grid 12) := box5188_1_gram22_run48Rows.map Grid.ofRows
private theorem box5188_1_gram22_run48_eq : (box5188_1_gram22_run40.bind (run row5188Orientation.signs 4 0x952191b651b661b5)) = box5188_1_gram22_run48 := by decide +kernel

private theorem box5188_1_gram22_run : box5188_1_gram20_right.bind (run row5188Orientation.signs 52 0x952191b651b661b5b165b194b470b450b487b065b7937063965350925362b062506296526032b2516521549051203210b365b265b165b1945194769350629652b152905291329032603265212130532051203210b487519250925062913290326032213032102130) = box5188_1_gram22_run48 :=
  run_from_eq row5188Orientation.signs 8 44 0x952191b651b661b5b165b194b470b450b487b065b7937063965350925362b062506296526032b2516521549051203210b365b265b165b1945194769350629652b152905291329032603265212130532051203210b487519250925062913290326032213032102130 box5188_1_gram22_run0_eq (run_from_eq row5188Orientation.signs 8 36 0x952191b651b661b5b165b194b470b450b487b065b7937063965350925362b062506296526032b2516521549051203210b365b265b165b1945194769350629652b152905291329032603265212130532051203210b4875192 box5188_1_gram22_run8_eq (run_from_eq row5188Orientation.signs 8 28 0x952191b651b661b5b165b194b470b450b487b065b7937063965350925362b062506296526032b2516521549051203210b365b265b165b1945194769350629652b152905291329032 box5188_1_gram22_run16_eq (run_from_eq row5188Orientation.signs 8 20 0x952191b651b661b5b165b194b470b450b487b065b7937063965350925362b062506296526032b2516521549051203210b365b265b165b194 box5188_1_gram22_run24_eq (run_from_eq row5188Orientation.signs 8 12 0x952191b651b661b5b165b194b470b450b487b065b7937063965350925362b062506296526032b251 box5188_1_gram22_run32_eq (run_from_eq row5188Orientation.signs 8 4 0x952191b651b661b5b165b194b470b450b487b065b7937063 box5188_1_gram22_run40_eq (box5188_1_gram22_run48_eq))))))

def box5188_1_gram22 : Tree 12 := .close 52 0x952191b651b661b5b165b194b470b450b487b065b7937063965350925362b062506296526032b2516521549051203210b365b265b165b1945194769350629652b152905291329032603265212130532051203210b487519250925062913290326032213032102130
private theorem box5188_1_gram22_checked : box5188_1_gram22.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box5188_1_gram22_run (by decide +kernel)

def box5188_1_gram20 : Tree 12 := .split 0 0x0 2 3 (77388515816919) box5188_1_gram21 box5188_1_gram22
private theorem box5188_1_gram20_checked : box5188_1_gram20.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box5188_1_gram20_run box5188_1_gram20_left_eq box5188_1_gram20_right_eq box5188_1_gram21_checked box5188_1_gram22_checked

private def box5188_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram19_right.bind (run row5188Orientation.signs 6 0x421040314321421072954295))).map Grid.toRows)
private def box5188_1_gram23_run0 : Option (Grid 12) := box5188_1_gram23_run0Rows.map Grid.ofRows
private theorem box5188_1_gram23_run0_eq : (box5188_1_gram19_right.bind (run row5188Orientation.signs 6 0x421040314321421072954295)) = box5188_1_gram23_run0 := by decide +kernel

private theorem box5188_1_gram23_run : box5188_1_gram19_right.bind (run row5188Orientation.signs 6 0x421040314321421072954295) = box5188_1_gram23_run0 :=
  box5188_1_gram23_run0_eq

private def box5188_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram23_run0 0 0 2 3 (77388515816919) false).map Grid.toRows)
private def box5188_1_gram23_left : Option (Grid 12) := box5188_1_gram23_leftRows.map Grid.ofRows
private theorem box5188_1_gram23_left_eq : splitChild? row5188Orientation.signs box5188_1_gram23_run0 0 0 2 3 (77388515816919) false = box5188_1_gram23_left := by decide +kernel

private def box5188_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_1_gram23_run0 0 0 2 3 (77388515816919) true).map Grid.toRows)
private def box5188_1_gram23_right : Option (Grid 12) := box5188_1_gram23_rightRows.map Grid.ofRows
private theorem box5188_1_gram23_right_eq : splitChild? row5188Orientation.signs box5188_1_gram23_run0 0 0 2 3 (77388515816919) true = box5188_1_gram23_right := by decide +kernel

private def box5188_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram23_left.bind (run row5188Orientation.signs 8 0x32955374549375435492539253627521652143215120519442937243506291326032432172302130))).map Grid.toRows)
private def box5188_1_gram24_run0 : Option (Grid 12) := box5188_1_gram24_run0Rows.map Grid.ofRows
private theorem box5188_1_gram24_run0_eq : (box5188_1_gram23_left.bind (run row5188Orientation.signs 8 0x32955374549375435492539253627521652143215120519442937243506291326032432172302130)) = box5188_1_gram24_run0 := by decide +kernel

private def box5188_1_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram24_run0.bind (run row5188Orientation.signs 8 0x329553745493754354925392536275216521432151205194))).map Grid.toRows)
private def box5188_1_gram24_run8 : Option (Grid 12) := box5188_1_gram24_run8Rows.map Grid.ofRows
private theorem box5188_1_gram24_run8_eq : (box5188_1_gram24_run0.bind (run row5188Orientation.signs 8 0x329553745493754354925392536275216521432151205194)) = box5188_1_gram24_run8 := by decide +kernel

private def box5188_1_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram24_run8.bind (run row5188Orientation.signs 4 0x3295537454937543))).map Grid.toRows)
private def box5188_1_gram24_run16 : Option (Grid 12) := box5188_1_gram24_run16Rows.map Grid.ofRows
private theorem box5188_1_gram24_run16_eq : (box5188_1_gram24_run8.bind (run row5188Orientation.signs 4 0x3295537454937543)) = box5188_1_gram24_run16 := by decide +kernel

private theorem box5188_1_gram24_run : box5188_1_gram23_left.bind (run row5188Orientation.signs 20 0x32955374549375435492539253627521652143215120519442937243506291326032432172302130) = box5188_1_gram24_run16 :=
  run_from_eq row5188Orientation.signs 8 12 0x32955374549375435492539253627521652143215120519442937243506291326032432172302130 box5188_1_gram24_run0_eq (run_from_eq row5188Orientation.signs 8 4 0x329553745493754354925392536275216521432151205194 box5188_1_gram24_run8_eq (box5188_1_gram24_run16_eq))

def box5188_1_gram24 : Tree 12 := .close 20 0x32955374549375435492539253627521652143215120519442937243506291326032432172302130
private theorem box5188_1_gram24_checked : box5188_1_gram24.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box5188_1_gram24_run (by decide +kernel)

private def box5188_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram23_right.bind (run row5188Orientation.signs 8 0x714271327295759454937243549253925362652143214230213051204210321051949132432140212130))).map Grid.toRows)
private def box5188_1_gram25_run0 : Option (Grid 12) := box5188_1_gram25_run0Rows.map Grid.ofRows
private theorem box5188_1_gram25_run0_eq : (box5188_1_gram23_right.bind (run row5188Orientation.signs 8 0x714271327295759454937243549253925362652143214230213051204210321051949132432140212130)) = box5188_1_gram25_run0 := by decide +kernel

private def box5188_1_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram25_run0.bind (run row5188Orientation.signs 8 0x7142713272957594549372435492539253626521432142302130))).map Grid.toRows)
private def box5188_1_gram25_run8 : Option (Grid 12) := box5188_1_gram25_run8Rows.map Grid.ofRows
private theorem box5188_1_gram25_run8_eq : (box5188_1_gram25_run0.bind (run row5188Orientation.signs 8 0x7142713272957594549372435492539253626521432142302130)) = box5188_1_gram25_run8 := by decide +kernel

private def box5188_1_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram25_run8.bind (run row5188Orientation.signs 5 0x71427132729575945493))).map Grid.toRows)
private def box5188_1_gram25_run16 : Option (Grid 12) := box5188_1_gram25_run16Rows.map Grid.ofRows
private theorem box5188_1_gram25_run16_eq : (box5188_1_gram25_run8.bind (run row5188Orientation.signs 5 0x71427132729575945493)) = box5188_1_gram25_run16 := by decide +kernel

private theorem box5188_1_gram25_run : box5188_1_gram23_right.bind (run row5188Orientation.signs 21 0x714271327295759454937243549253925362652143214230213051204210321051949132432140212130) = box5188_1_gram25_run16 :=
  run_from_eq row5188Orientation.signs 8 13 0x714271327295759454937243549253925362652143214230213051204210321051949132432140212130 box5188_1_gram25_run0_eq (run_from_eq row5188Orientation.signs 8 5 0x7142713272957594549372435492539253626521432142302130 box5188_1_gram25_run8_eq (box5188_1_gram25_run16_eq))

def box5188_1_gram25 : Tree 12 := .close 21 0x714271327295759454937243549253925362652143214230213051204210321051949132432140212130
private theorem box5188_1_gram25_checked : box5188_1_gram25.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box5188_1_gram25_run (by decide +kernel)

def box5188_1_gram23 : Tree 12 := .split 6 0x421040314321421072954295 2 3 (77388515816919) box5188_1_gram24 box5188_1_gram25
private theorem box5188_1_gram23_checked : box5188_1_gram23.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box5188_1_gram23_run box5188_1_gram23_left_eq box5188_1_gram23_right_eq box5188_1_gram24_checked box5188_1_gram25_checked

def box5188_1_gram19 : Tree 12 := .split 2 0x53979073 2 9 (62142239410324) box5188_1_gram20 box5188_1_gram23
private theorem box5188_1_gram19_checked : box5188_1_gram19.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box5188_1_gram19_run box5188_1_gram19_left_eq box5188_1_gram19_right_eq box5188_1_gram20_checked box5188_1_gram23_checked

def box5188_1_gram11 : Tree 12 := .split 0 0x0 3 9 (-62142239410325) box5188_1_gram12 box5188_1_gram19
private theorem box5188_1_gram11_checked : box5188_1_gram11.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box5188_1_gram11_run box5188_1_gram11_left_eq box5188_1_gram11_right_eq box5188_1_gram12_checked box5188_1_gram19_checked

def box5188_1_gram1 : Tree 12 := .split 15 0x723021303210213032103261213032103261213032106032326121303210 3 9 (-109603744591010) box5188_1_gram2 box5188_1_gram11
private theorem box5188_1_gram1_checked : box5188_1_gram1.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box5188_1_gram1_run box5188_1_gram1_left_eq box5188_1_gram1_right_eq box5188_1_gram2_checked box5188_1_gram11_checked

private def box5188_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram0_right.bind (run row5188Orientation.signs 8 0x429554727540423072957243704340314321754032404230421072955062603240314321402175403240213042105062603232614031432140212130421032613241403143212130421032613241403143212130421032613241403143212130326132412130421032613241213032104295326121303210))).map Grid.toRows)
private def box5188_1_gram26_run0 : Option (Grid 12) := box5188_1_gram26_run0Rows.map Grid.ofRows
private theorem box5188_1_gram26_run0_eq : (box5188_1_gram0_right.bind (run row5188Orientation.signs 8 0x429554727540423072957243704340314321754032404230421072955062603240314321402175403240213042105062603232614031432140212130421032613241403143212130421032613241403143212130421032613241403143212130326132412130421032613241213032104295326121303210)) = box5188_1_gram26_run0 := by decide +kernel

private def box5188_1_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram26_run0.bind (run row5188Orientation.signs 8 0x4295547275404230729572437043403143217540324042304210729550626032403143214021754032402130421050626032326140314321402121304210326132414031432121304210326132414031432121304210326132414031432121303261324121304210))).map Grid.toRows)
private def box5188_1_gram26_run8 : Option (Grid 12) := box5188_1_gram26_run8Rows.map Grid.ofRows
private theorem box5188_1_gram26_run8_eq : (box5188_1_gram26_run0.bind (run row5188Orientation.signs 8 0x4295547275404230729572437043403143217540324042304210729550626032403143214021754032402130421050626032326140314321402121304210326132414031432121304210326132414031432121304210326132414031432121303261324121304210)) = box5188_1_gram26_run8 := by decide +kernel

private def box5188_1_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram26_run8.bind (run row5188Orientation.signs 8 0x42955472754042307295724370434031432175403240423042107295506260324031432140217540324021304210506260323261403143214021213042103261324140314321213042103261324140314321213042103261))).map Grid.toRows)
private def box5188_1_gram26_run16 : Option (Grid 12) := box5188_1_gram26_run16Rows.map Grid.ofRows
private theorem box5188_1_gram26_run16_eq : (box5188_1_gram26_run8.bind (run row5188Orientation.signs 8 0x42955472754042307295724370434031432175403240423042107295506260324031432140217540324021304210506260323261403143214021213042103261324140314321213042103261324140314321213042103261)) = box5188_1_gram26_run16 := by decide +kernel

private def box5188_1_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram26_run16.bind (run row5188Orientation.signs 8 0x429554727540423072957243704340314321754032404230421072955062603240314321402175403240213042105062603232614031432140212130421032613241403143212130))).map Grid.toRows)
private def box5188_1_gram26_run24 : Option (Grid 12) := box5188_1_gram26_run24Rows.map Grid.ofRows
private theorem box5188_1_gram26_run24_eq : (box5188_1_gram26_run16.bind (run row5188Orientation.signs 8 0x429554727540423072957243704340314321754032404230421072955062603240314321402175403240213042105062603232614031432140212130421032613241403143212130)) = box5188_1_gram26_run24 := by decide +kernel

private def box5188_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram26_run24.bind (run row5188Orientation.signs 8 0x4295547275404230729572437043403143217540324042304210729550626032403143214021754032402130421050626032326140314321))).map Grid.toRows)
private def box5188_1_gram26_run32 : Option (Grid 12) := box5188_1_gram26_run32Rows.map Grid.ofRows
private theorem box5188_1_gram26_run32_eq : (box5188_1_gram26_run24.bind (run row5188Orientation.signs 8 0x4295547275404230729572437043403143217540324042304210729550626032403143214021754032402130421050626032326140314321)) = box5188_1_gram26_run32 := by decide +kernel

private def box5188_1_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram26_run32.bind (run row5188Orientation.signs 8 0x42955472754042307295724370434031432175403240423042107295506260324031432140217540))).map Grid.toRows)
private def box5188_1_gram26_run40 : Option (Grid 12) := box5188_1_gram26_run40Rows.map Grid.ofRows
private theorem box5188_1_gram26_run40_eq : (box5188_1_gram26_run32.bind (run row5188Orientation.signs 8 0x42955472754042307295724370434031432175403240423042107295506260324031432140217540)) = box5188_1_gram26_run40 := by decide +kernel

private def box5188_1_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram26_run40.bind (run row5188Orientation.signs 8 0x429554727540423072957243704340314321754032404230))).map Grid.toRows)
private def box5188_1_gram26_run48 : Option (Grid 12) := box5188_1_gram26_run48Rows.map Grid.ofRows
private theorem box5188_1_gram26_run48_eq : (box5188_1_gram26_run40.bind (run row5188Orientation.signs 8 0x429554727540423072957243704340314321754032404230)) = box5188_1_gram26_run48 := by decide +kernel

private def box5188_1_gram26_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_1_gram26_run48.bind (run row5188Orientation.signs 4 0x4295547275404230))).map Grid.toRows)
private def box5188_1_gram26_run56 : Option (Grid 12) := box5188_1_gram26_run56Rows.map Grid.ofRows
private theorem box5188_1_gram26_run56_eq : (box5188_1_gram26_run48.bind (run row5188Orientation.signs 4 0x4295547275404230)) = box5188_1_gram26_run56 := by decide +kernel

private theorem box5188_1_gram26_run : box5188_1_gram0_right.bind (run row5188Orientation.signs 60 0x429554727540423072957243704340314321754032404230421072955062603240314321402175403240213042105062603232614031432140212130421032613241403143212130421032613241403143212130421032613241403143212130326132412130421032613241213032104295326121303210) = box5188_1_gram26_run56 :=
  run_from_eq row5188Orientation.signs 8 52 0x429554727540423072957243704340314321754032404230421072955062603240314321402175403240213042105062603232614031432140212130421032613241403143212130421032613241403143212130421032613241403143212130326132412130421032613241213032104295326121303210 box5188_1_gram26_run0_eq (run_from_eq row5188Orientation.signs 8 44 0x4295547275404230729572437043403143217540324042304210729550626032403143214021754032402130421050626032326140314321402121304210326132414031432121304210326132414031432121304210326132414031432121303261324121304210 box5188_1_gram26_run8_eq (run_from_eq row5188Orientation.signs 8 36 0x42955472754042307295724370434031432175403240423042107295506260324031432140217540324021304210506260323261403143214021213042103261324140314321213042103261324140314321213042103261 box5188_1_gram26_run16_eq (run_from_eq row5188Orientation.signs 8 28 0x429554727540423072957243704340314321754032404230421072955062603240314321402175403240213042105062603232614031432140212130421032613241403143212130 box5188_1_gram26_run24_eq (run_from_eq row5188Orientation.signs 8 20 0x4295547275404230729572437043403143217540324042304210729550626032403143214021754032402130421050626032326140314321 box5188_1_gram26_run32_eq (run_from_eq row5188Orientation.signs 8 12 0x42955472754042307295724370434031432175403240423042107295506260324031432140217540 box5188_1_gram26_run40_eq (run_from_eq row5188Orientation.signs 8 4 0x429554727540423072957243704340314321754032404230 box5188_1_gram26_run48_eq (box5188_1_gram26_run56_eq)))))))

def box5188_1_gram26 : Tree 12 := .close 60 0x429554727540423072957243704340314321754032404230421072955062603240314321402175403240213042105062603232614031432140212130421032613241403143212130421032613241403143212130421032613241403143212130326132412130421032613241213032104295326121303210
private theorem box5188_1_gram26_checked : box5188_1_gram26.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box5188_1_gram26_run (by decide +kernel)

def box5188_1_gram0 : Tree 12 := .split 13 0x326121303210326140312130321071434371326175a4714365b2 2 9 (109603744591009) box5188_1_gram1 box5188_1_gram26
private theorem box5188_1_gram0_checked : box5188_1_gram0.checkToFrom row5188Orientation.signs (fun _ => false) box5188_1_start = true :=
  Tree.checkToFrom_split_eq box5188_1_gram0_run box5188_1_gram0_left_eq box5188_1_gram0_right_eq box5188_1_gram1_checked box5188_1_gram26_checked

def box5188_1 : CoherenceTree 12 := .box box5188_1_gram0

theorem box5188_1_checked : box5188_1.withAngles row5188Pattern row5188Orientation.signs row5188Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5188Pattern) (s := row5188Orientation.signs) (cuts := row5188Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box5188_1_gram0)
    box5188_1_start_eq box5188_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
