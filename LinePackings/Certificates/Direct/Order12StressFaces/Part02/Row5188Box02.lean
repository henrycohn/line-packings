module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5188 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5188_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5188Pattern row5188Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box5188_2_start : Option (Grid 12) := box5188_2_startRows.map Grid.ofRows
private theorem box5188_2_start_eq : (some (angleStart row5188Pattern row5188Cuts (204526754952379, 204896190859312))) = box5188_2_start := by decide +kernel

private def box5188_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_start.bind (run row5188Orientation.signs 8 0x21303210326140312130321032617631213032104371326121303210b48575a4714365b24371326121303210))).map Grid.toRows)
private def box5188_2_gram0_run0 : Option (Grid 12) := box5188_2_gram0_run0Rows.map Grid.ofRows
private theorem box5188_2_gram0_run0_eq : (box5188_2_start.bind (run row5188Orientation.signs 8 0x21303210326140312130321032617631213032104371326121303210b48575a4714365b24371326121303210)) = box5188_2_gram0_run0 := by decide +kernel

private def box5188_2_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram0_run0.bind (run row5188Orientation.signs 8 0x21303210326140312130321032617631213032104371326121303210))).map Grid.toRows)
private def box5188_2_gram0_run8 : Option (Grid 12) := box5188_2_gram0_run8Rows.map Grid.ofRows
private theorem box5188_2_gram0_run8_eq : (box5188_2_gram0_run0.bind (run row5188Orientation.signs 8 0x21303210326140312130321032617631213032104371326121303210)) = box5188_2_gram0_run8 := by decide +kernel

private def box5188_2_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram0_run8.bind (run row5188Orientation.signs 6 0x213032103261403121303210))).map Grid.toRows)
private def box5188_2_gram0_run16 : Option (Grid 12) := box5188_2_gram0_run16Rows.map Grid.ofRows
private theorem box5188_2_gram0_run16_eq : (box5188_2_gram0_run8.bind (run row5188Orientation.signs 6 0x213032103261403121303210)) = box5188_2_gram0_run16 := by decide +kernel

private theorem box5188_2_gram0_run : box5188_2_start.bind (run row5188Orientation.signs 22 0x21303210326140312130321032617631213032104371326121303210b48575a4714365b24371326121303210) = box5188_2_gram0_run16 :=
  run_from_eq row5188Orientation.signs 8 14 0x21303210326140312130321032617631213032104371326121303210b48575a4714365b24371326121303210 box5188_2_gram0_run0_eq (run_from_eq row5188Orientation.signs 8 6 0x21303210326140312130321032617631213032104371326121303210 box5188_2_gram0_run8_eq (box5188_2_gram0_run16_eq))

private def box5188_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram0_run16 0 0 2 9 (110324860391599) false).map Grid.toRows)
private def box5188_2_gram0_left : Option (Grid 12) := box5188_2_gram0_leftRows.map Grid.ofRows
private theorem box5188_2_gram0_left_eq : splitChild? row5188Orientation.signs box5188_2_gram0_run16 0 0 2 9 (110324860391599) false = box5188_2_gram0_left := by decide +kernel

private def box5188_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram0_run16 0 0 2 9 (110324860391599) true).map Grid.toRows)
private def box5188_2_gram0_right : Option (Grid 12) := box5188_2_gram0_rightRows.map Grid.ofRows
private theorem box5188_2_gram0_right_eq : splitChild? row5188Orientation.signs box5188_2_gram0_run16 0 0 2 9 (110324860391599) true = box5188_2_gram0_right := by decide +kernel

private def box5188_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram0_left.bind (run row5188Orientation.signs 8 0x723021303210603232612130326121303210))).map Grid.toRows)
private def box5188_2_gram1_run0 : Option (Grid 12) := box5188_2_gram1_run0Rows.map Grid.ofRows
private theorem box5188_2_gram1_run0_eq : (box5188_2_gram0_left.bind (run row5188Orientation.signs 8 0x723021303210603232612130326121303210)) = box5188_2_gram1_run0 := by decide +kernel

private def box5188_2_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram1_run0.bind (run row5188Orientation.signs 1 0x7230))).map Grid.toRows)
private def box5188_2_gram1_run8 : Option (Grid 12) := box5188_2_gram1_run8Rows.map Grid.ofRows
private theorem box5188_2_gram1_run8_eq : (box5188_2_gram1_run0.bind (run row5188Orientation.signs 1 0x7230)) = box5188_2_gram1_run8 := by decide +kernel

private theorem box5188_2_gram1_run : box5188_2_gram0_left.bind (run row5188Orientation.signs 9 0x723021303210603232612130326121303210) = box5188_2_gram1_run8 :=
  run_from_eq row5188Orientation.signs 8 1 0x723021303210603232612130326121303210 box5188_2_gram1_run0_eq (box5188_2_gram1_run8_eq)

private def box5188_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram1_run8 0 0 3 9 (-109769325662001) false).map Grid.toRows)
private def box5188_2_gram1_left : Option (Grid 12) := box5188_2_gram1_leftRows.map Grid.ofRows
private theorem box5188_2_gram1_left_eq : splitChild? row5188Orientation.signs box5188_2_gram1_run8 0 0 3 9 (-109769325662001) false = box5188_2_gram1_left := by decide +kernel

private def box5188_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram1_run8 0 0 3 9 (-109769325662001) true).map Grid.toRows)
private def box5188_2_gram1_right : Option (Grid 12) := box5188_2_gram1_rightRows.map Grid.ofRows
private theorem box5188_2_gram1_right_eq : splitChild? row5188Orientation.signs box5188_2_gram1_run8 0 0 3 9 (-109769325662001) true = box5188_2_gram1_right := by decide +kernel

private theorem box5188_2_gram2_run : box5188_2_gram1_left.bind (run row5188Orientation.signs 0 0x0) = box5188_2_gram1_left :=
  run_from_zero row5188Orientation.signs 0 box5188_2_gram1_left

private def box5188_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram1_left 0 0 2 9 (63039195157742) false).map Grid.toRows)
private def box5188_2_gram2_left : Option (Grid 12) := box5188_2_gram2_leftRows.map Grid.ofRows
private theorem box5188_2_gram2_left_eq : splitChild? row5188Orientation.signs box5188_2_gram1_left 0 0 2 9 (63039195157742) false = box5188_2_gram2_left := by decide +kernel

private def box5188_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram1_left 0 0 2 9 (63039195157742) true).map Grid.toRows)
private def box5188_2_gram2_right : Option (Grid 12) := box5188_2_gram2_rightRows.map Grid.ofRows
private theorem box5188_2_gram2_right_eq : splitChild? row5188Orientation.signs box5188_2_gram1_left 0 0 2 9 (63039195157742) true = box5188_2_gram2_right := by decide +kernel

private def box5188_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram2_left.bind (run row5188Orientation.signs 3 0x932172959132))).map Grid.toRows)
private def box5188_2_gram3_run0 : Option (Grid 12) := box5188_2_gram3_run0Rows.map Grid.ofRows
private theorem box5188_2_gram3_run0_eq : (box5188_2_gram2_left.bind (run row5188Orientation.signs 3 0x932172959132)) = box5188_2_gram3_run0 := by decide +kernel

private theorem box5188_2_gram3_run : box5188_2_gram2_left.bind (run row5188Orientation.signs 3 0x932172959132) = box5188_2_gram3_run0 :=
  box5188_2_gram3_run0_eq

private def box5188_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram3_run0 0 0 3 9 (-153736686638115) false).map Grid.toRows)
private def box5188_2_gram3_left : Option (Grid 12) := box5188_2_gram3_leftRows.map Grid.ofRows
private theorem box5188_2_gram3_left_eq : splitChild? row5188Orientation.signs box5188_2_gram3_run0 0 0 3 9 (-153736686638115) false = box5188_2_gram3_left := by decide +kernel

private def box5188_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram3_run0 0 0 3 9 (-153736686638115) true).map Grid.toRows)
private def box5188_2_gram3_right : Option (Grid 12) := box5188_2_gram3_rightRows.map Grid.ofRows
private theorem box5188_2_gram3_right_eq : splitChild? row5188Orientation.signs box5188_2_gram3_run0 0 0 3 9 (-153736686638115) true = box5188_2_gram3_right := by decide +kernel

private def box5188_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram3_left.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b47042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b79376936173719291327261962193212130b39732977693729361737143719272616431403193214397769391329631))).map Grid.toRows)
private def box5188_2_gram4_run0 : Option (Grid 12) := box5188_2_gram4_run0Rows.map Grid.ofRows
private theorem box5188_2_gram4_run0_eq : (box5188_2_gram3_left.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b47042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b79376936173719291327261962193212130b39732977693729361737143719272616431403193214397769391329631)) = box5188_2_gram4_run0 := by decide +kernel

private def box5188_2_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram4_run0.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b47042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b79376936173719291327261962193212130b397329776937293617371437192))).map Grid.toRows)
private def box5188_2_gram4_run8 : Option (Grid 12) := box5188_2_gram4_run8Rows.map Grid.ofRows
private theorem box5188_2_gram4_run8_eq : (box5188_2_gram4_run0.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b47042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b79376936173719291327261962193212130b397329776937293617371437192)) = box5188_2_gram4_run8 := by decide +kernel

private def box5188_2_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram4_run8.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b47042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b7937693617371929132726196219321))).map Grid.toRows)
private def box5188_2_gram4_run16 : Option (Grid 12) := box5188_2_gram4_run16Rows.map Grid.ofRows
private theorem box5188_2_gram4_run16_eq : (box5188_2_gram4_run8.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b47042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b7937693617371929132726196219321)) = box5188_2_gram4_run16 := by decide +kernel

private def box5188_2_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram4_run16.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b47042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297))).map Grid.toRows)
private def box5188_2_gram4_run24 : Option (Grid 12) := box5188_2_gram4_run24Rows.map Grid.ofRows
private theorem box5188_2_gram4_run24_eq : (box5188_2_gram4_run16.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b47042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297)) = box5188_2_gram4_run24 := by decide +kernel

private def box5188_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram4_run24.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b47042702130421032103297b793769342936173b06371929132))).map Grid.toRows)
private def box5188_2_gram4_run32 : Option (Grid 12) := box5188_2_gram4_run32Rows.map Grid.ofRows
private theorem box5188_2_gram4_run32_eq : (box5188_2_gram4_run24.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b47042702130421032103297b793769342936173b06371929132)) = box5188_2_gram4_run32 := by decide +kernel

private def box5188_2_gram4_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram4_run32.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b4704270213042103210))).map Grid.toRows)
private def box5188_2_gram4_run40 : Option (Grid 12) := box5188_2_gram4_run40Rows.map Grid.ofRows
private theorem box5188_2_gram4_run40_eq : (box5188_2_gram4_run32.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b4704270213042103210)) = box5188_2_gram4_run40 := by decide +kernel

private def box5188_2_gram4_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram4_run40.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031))).map Grid.toRows)
private def box5188_2_gram4_run48 : Option (Grid 12) := box5188_2_gram4_run48Rows.map Grid.ofRows
private theorem box5188_2_gram4_run48_eq : (box5188_2_gram4_run40.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031)) = box5188_2_gram4_run48 := by decide +kernel

private def box5188_2_gram4_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram4_run48.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b7937693))).map Grid.toRows)
private def box5188_2_gram4_run56 : Option (Grid 12) := box5188_2_gram4_run56Rows.map Grid.ofRows
private theorem box5188_2_gram4_run56_eq : (box5188_2_gram4_run48.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b7937693)) = box5188_2_gram4_run56 := by decide +kernel

private def box5188_2_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram4_run56.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470))).map Grid.toRows)
private def box5188_2_gram4_run64 : Option (Grid 12) := box5188_2_gram4_run64Rows.map Grid.ofRows
private theorem box5188_2_gram4_run64_eq : (box5188_2_gram4_run56.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b476429396737261403196217621642193214321b470)) = box5188_2_gram4_run64 := by decide +kernel

private def box5188_2_gram4_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram4_run64.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b47642939673))).map Grid.toRows)
private def box5188_2_gram4_run72 : Option (Grid 12) := box5188_2_gram4_run72Rows.map Grid.ofRows
private theorem box5188_2_gram4_run72_eq : (box5188_2_gram4_run64.bind (run row5188Orientation.signs 8 0x642142302130321064b93297b47642939673)) = box5188_2_gram4_run72 := by decide +kernel

private def box5188_2_gram4_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram4_run72.bind (run row5188Orientation.signs 1 0x6421))).map Grid.toRows)
private def box5188_2_gram4_run80 : Option (Grid 12) := box5188_2_gram4_run80Rows.map Grid.ofRows
private theorem box5188_2_gram4_run80_eq : (box5188_2_gram4_run72.bind (run row5188Orientation.signs 1 0x6421)) = box5188_2_gram4_run80 := by decide +kernel

private theorem box5188_2_gram4_run : box5188_2_gram3_left.bind (run row5188Orientation.signs 81 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b47042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b79376936173719291327261962193212130b39732977693729361737143719272616431403193214397769391329631) = box5188_2_gram4_run80 :=
  run_from_eq row5188Orientation.signs 8 73 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b47042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b79376936173719291327261962193212130b39732977693729361737143719272616431403193214397769391329631 box5188_2_gram4_run0_eq (run_from_eq row5188Orientation.signs 8 65 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b47042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b79376936173719291327261962193212130b397329776937293617371437192 box5188_2_gram4_run8_eq (run_from_eq row5188Orientation.signs 8 57 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b47042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b7937693617371929132726196219321 box5188_2_gram4_run16_eq (run_from_eq row5188Orientation.signs 8 49 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b47042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297 box5188_2_gram4_run24_eq (run_from_eq row5188Orientation.signs 8 41 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b47042702130421032103297b793769342936173b06371929132 box5188_2_gram4_run32_eq (run_from_eq row5188Orientation.signs 8 33 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b4704270213042103210 box5188_2_gram4_run40_eq (run_from_eq row5188Orientation.signs 8 25 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031 box5188_2_gram4_run48_eq (run_from_eq row5188Orientation.signs 8 17 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b7937693 box5188_2_gram4_run56_eq (run_from_eq row5188Orientation.signs 8 9 0x642142302130321064b93297b476429396737261403196217621642193214321b470 box5188_2_gram4_run64_eq (run_from_eq row5188Orientation.signs 8 1 0x642142302130321064b93297b47642939673 box5188_2_gram4_run72_eq (box5188_2_gram4_run80_eq))))))))))

def box5188_2_gram4 : Tree 12 := .close 81 0x642142302130321064b93297b476429396737261403196217621642193214321b470647042302130321064b93297b793769342936173714343927192913272614031962193214321b47042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b79376936173719291327261962193212130b39732977693729361737143719272616431403193214397769391329631
private theorem box5188_2_gram4_checked : box5188_2_gram4.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box5188_2_gram4_run (by decide +kernel)

private def box5188_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram3_right.bind (run row5188Orientation.signs 4 0x3297726172637693))).map Grid.toRows)
private def box5188_2_gram5_run0 : Option (Grid 12) := box5188_2_gram5_run0Rows.map Grid.ofRows
private theorem box5188_2_gram5_run0_eq : (box5188_2_gram3_right.bind (run row5188Orientation.signs 4 0x3297726172637693)) = box5188_2_gram5_run0 := by decide +kernel

private theorem box5188_2_gram5_run : box5188_2_gram3_right.bind (run row5188Orientation.signs 4 0x3297726172637693) = box5188_2_gram5_run0 :=
  box5188_2_gram5_run0_eq

private def box5188_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram5_run0 0 0 2 3 (79329904999546) false).map Grid.toRows)
private def box5188_2_gram5_left : Option (Grid 12) := box5188_2_gram5_leftRows.map Grid.ofRows
private theorem box5188_2_gram5_left_eq : splitChild? row5188Orientation.signs box5188_2_gram5_run0 0 0 2 3 (79329904999546) false = box5188_2_gram5_left := by decide +kernel

private def box5188_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram5_run0 0 0 2 3 (79329904999546) true).map Grid.toRows)
private def box5188_2_gram5_right : Option (Grid 12) := box5188_2_gram5_rightRows.map Grid.ofRows
private theorem box5188_2_gram5_right_eq : splitChild? row5188Orientation.signs box5188_2_gram5_run0 0 0 2 3 (79329904999546) true = box5188_2_gram5_right := by decide +kernel

private def box5188_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram5_left.bind (run row5188Orientation.signs 8 0x5321513051205397506393725362506265327521512053977293759293725362506271326032652121305120329772935192506260322130))).map Grid.toRows)
private def box5188_2_gram6_run0 : Option (Grid 12) := box5188_2_gram6_run0Rows.map Grid.ofRows
private theorem box5188_2_gram6_run0_eq : (box5188_2_gram5_left.bind (run row5188Orientation.signs 8 0x5321513051205397506393725362506265327521512053977293759293725362506271326032652121305120329772935192506260322130)) = box5188_2_gram6_run0 := by decide +kernel

private def box5188_2_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram6_run0.bind (run row5188Orientation.signs 8 0x53215130512053975063937253625062653275215120539772937592937253625062713260326521))).map Grid.toRows)
private def box5188_2_gram6_run8 : Option (Grid 12) := box5188_2_gram6_run8Rows.map Grid.ofRows
private theorem box5188_2_gram6_run8_eq : (box5188_2_gram6_run0.bind (run row5188Orientation.signs 8 0x53215130512053975063937253625062653275215120539772937592937253625062713260326521)) = box5188_2_gram6_run8 := by decide +kernel

private def box5188_2_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram6_run8.bind (run row5188Orientation.signs 8 0x532151305120539750639372536250626532752151205397))).map Grid.toRows)
private def box5188_2_gram6_run16 : Option (Grid 12) := box5188_2_gram6_run16Rows.map Grid.ofRows
private theorem box5188_2_gram6_run16_eq : (box5188_2_gram6_run8.bind (run row5188Orientation.signs 8 0x532151305120539750639372536250626532752151205397)) = box5188_2_gram6_run16 := by decide +kernel

private def box5188_2_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram6_run16.bind (run row5188Orientation.signs 4 0x5321513051205397))).map Grid.toRows)
private def box5188_2_gram6_run24 : Option (Grid 12) := box5188_2_gram6_run24Rows.map Grid.ofRows
private theorem box5188_2_gram6_run24_eq : (box5188_2_gram6_run16.bind (run row5188Orientation.signs 4 0x5321513051205397)) = box5188_2_gram6_run24 := by decide +kernel

private theorem box5188_2_gram6_run : box5188_2_gram5_left.bind (run row5188Orientation.signs 28 0x5321513051205397506393725362506265327521512053977293759293725362506271326032652121305120329772935192506260322130) = box5188_2_gram6_run24 :=
  run_from_eq row5188Orientation.signs 8 20 0x5321513051205397506393725362506265327521512053977293759293725362506271326032652121305120329772935192506260322130 box5188_2_gram6_run0_eq (run_from_eq row5188Orientation.signs 8 12 0x53215130512053975063937253625062653275215120539772937592937253625062713260326521 box5188_2_gram6_run8_eq (run_from_eq row5188Orientation.signs 8 4 0x532151305120539750639372536250626532752151205397 box5188_2_gram6_run16_eq (box5188_2_gram6_run24_eq)))

def box5188_2_gram6 : Tree 12 := .close 28 0x5321513051205397506393725362506265327521512053977293759293725362506271326032652121305120329772935192506260322130
private theorem box5188_2_gram6_checked : box5188_2_gram6.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box5188_2_gram6_run (by decide +kernel)

private def box5188_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram5_right.bind (run row5188Orientation.signs 8 0x3162615251323210539753627521652151207293714375925192506260324321213042103210729342932130))).map Grid.toRows)
private def box5188_2_gram7_run0 : Option (Grid 12) := box5188_2_gram7_run0Rows.map Grid.ofRows
private theorem box5188_2_gram7_run0_eq : (box5188_2_gram5_right.bind (run row5188Orientation.signs 8 0x3162615251323210539753627521652151207293714375925192506260324321213042103210729342932130)) = box5188_2_gram7_run0 := by decide +kernel

private def box5188_2_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram7_run0.bind (run row5188Orientation.signs 8 0x31626152513232105397536275216521512072937143759251925062))).map Grid.toRows)
private def box5188_2_gram7_run8 : Option (Grid 12) := box5188_2_gram7_run8Rows.map Grid.ofRows
private theorem box5188_2_gram7_run8_eq : (box5188_2_gram7_run0.bind (run row5188Orientation.signs 8 0x31626152513232105397536275216521512072937143759251925062)) = box5188_2_gram7_run8 := by decide +kernel

private def box5188_2_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram7_run8.bind (run row5188Orientation.signs 6 0x316261525132321053975362))).map Grid.toRows)
private def box5188_2_gram7_run16 : Option (Grid 12) := box5188_2_gram7_run16Rows.map Grid.ofRows
private theorem box5188_2_gram7_run16_eq : (box5188_2_gram7_run8.bind (run row5188Orientation.signs 6 0x316261525132321053975362)) = box5188_2_gram7_run16 := by decide +kernel

private theorem box5188_2_gram7_run : box5188_2_gram5_right.bind (run row5188Orientation.signs 22 0x3162615251323210539753627521652151207293714375925192506260324321213042103210729342932130) = box5188_2_gram7_run16 :=
  run_from_eq row5188Orientation.signs 8 14 0x3162615251323210539753627521652151207293714375925192506260324321213042103210729342932130 box5188_2_gram7_run0_eq (run_from_eq row5188Orientation.signs 8 6 0x31626152513232105397536275216521512072937143759251925062 box5188_2_gram7_run8_eq (box5188_2_gram7_run16_eq))

def box5188_2_gram7 : Tree 12 := .close 22 0x3162615251323210539753627521652151207293714375925192506260324321213042103210729342932130
private theorem box5188_2_gram7_checked : box5188_2_gram7.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box5188_2_gram7_run (by decide +kernel)

def box5188_2_gram5 : Tree 12 := .split 4 0x3297726172637693 2 3 (79329904999546) box5188_2_gram6 box5188_2_gram7
private theorem box5188_2_gram5_checked : box5188_2_gram5.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box5188_2_gram5_run box5188_2_gram5_left_eq box5188_2_gram5_right_eq box5188_2_gram6_checked box5188_2_gram7_checked

def box5188_2_gram3 : Tree 12 := .split 3 0x932172959132 3 9 (-153736686638115) box5188_2_gram4 box5188_2_gram5
private theorem box5188_2_gram3_checked : box5188_2_gram3.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box5188_2_gram3_run box5188_2_gram3_left_eq box5188_2_gram3_right_eq box5188_2_gram4_checked box5188_2_gram5_checked

private def box5188_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram2_right.bind (run row5188Orientation.signs 8 0x4210403143214210714340314321421096217295429591329321))).map Grid.toRows)
private def box5188_2_gram8_run0 : Option (Grid 12) := box5188_2_gram8_run0Rows.map Grid.ofRows
private theorem box5188_2_gram8_run0_eq : (box5188_2_gram2_right.bind (run row5188Orientation.signs 8 0x4210403143214210714340314321421096217295429591329321)) = box5188_2_gram8_run0 := by decide +kernel

private def box5188_2_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram8_run0.bind (run row5188Orientation.signs 5 0x42104031432142107143))).map Grid.toRows)
private def box5188_2_gram8_run8 : Option (Grid 12) := box5188_2_gram8_run8Rows.map Grid.ofRows
private theorem box5188_2_gram8_run8_eq : (box5188_2_gram8_run0.bind (run row5188Orientation.signs 5 0x42104031432142107143)) = box5188_2_gram8_run8 := by decide +kernel

private theorem box5188_2_gram8_run : box5188_2_gram2_right.bind (run row5188Orientation.signs 13 0x4210403143214210714340314321421096217295429591329321) = box5188_2_gram8_run8 :=
  run_from_eq row5188Orientation.signs 8 5 0x4210403143214210714340314321421096217295429591329321 box5188_2_gram8_run0_eq (box5188_2_gram8_run8_eq)

private def box5188_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram8_run8 0 0 3 9 (-149331088230322) false).map Grid.toRows)
private def box5188_2_gram8_left : Option (Grid 12) := box5188_2_gram8_leftRows.map Grid.ofRows
private theorem box5188_2_gram8_left_eq : splitChild? row5188Orientation.signs box5188_2_gram8_run8 0 0 3 9 (-149331088230322) false = box5188_2_gram8_left := by decide +kernel

private def box5188_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram8_run8 0 0 3 9 (-149331088230322) true).map Grid.toRows)
private def box5188_2_gram8_right : Option (Grid 12) := box5188_2_gram8_rightRows.map Grid.ofRows
private theorem box5188_2_gram8_right_eq : splitChild? row5188Orientation.signs box5188_2_gram8_run8 0 0 3 9 (-149331088230322) true = box5188_2_gram8_right := by decide +kernel

private def box5188_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram8_left.bind (run row5188Orientation.signs 8 0x217672957693967361739621762193217540213032977693617391637163714354925092726140319621439776934293906391329631))).map Grid.toRows)
private def box5188_2_gram9_run0 : Option (Grid 12) := box5188_2_gram9_run0Rows.map Grid.ofRows
private theorem box5188_2_gram9_run0_eq : (box5188_2_gram8_left.bind (run row5188Orientation.signs 8 0x217672957693967361739621762193217540213032977693617391637163714354925092726140319621439776934293906391329631)) = box5188_2_gram9_run0 := by decide +kernel

private def box5188_2_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram9_run0.bind (run row5188Orientation.signs 8 0x2176729576939673617396217621932175402130329776936173916371637143549250927261))).map Grid.toRows)
private def box5188_2_gram9_run8 : Option (Grid 12) := box5188_2_gram9_run8Rows.map Grid.ofRows
private theorem box5188_2_gram9_run8_eq : (box5188_2_gram9_run0.bind (run row5188Orientation.signs 8 0x2176729576939673617396217621932175402130329776936173916371637143549250927261)) = box5188_2_gram9_run8 := by decide +kernel

private def box5188_2_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram9_run8.bind (run row5188Orientation.signs 8 0x21767295769396736173962176219321754021303297))).map Grid.toRows)
private def box5188_2_gram9_run16 : Option (Grid 12) := box5188_2_gram9_run16Rows.map Grid.ofRows
private theorem box5188_2_gram9_run16_eq : (box5188_2_gram9_run8.bind (run row5188Orientation.signs 8 0x21767295769396736173962176219321754021303297)) = box5188_2_gram9_run16 := by decide +kernel

private def box5188_2_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram9_run16.bind (run row5188Orientation.signs 3 0x217672957693))).map Grid.toRows)
private def box5188_2_gram9_run24 : Option (Grid 12) := box5188_2_gram9_run24Rows.map Grid.ofRows
private theorem box5188_2_gram9_run24_eq : (box5188_2_gram9_run16.bind (run row5188Orientation.signs 3 0x217672957693)) = box5188_2_gram9_run24 := by decide +kernel

private theorem box5188_2_gram9_run : box5188_2_gram8_left.bind (run row5188Orientation.signs 27 0x217672957693967361739621762193217540213032977693617391637163714354925092726140319621439776934293906391329631) = box5188_2_gram9_run24 :=
  run_from_eq row5188Orientation.signs 8 19 0x217672957693967361739621762193217540213032977693617391637163714354925092726140319621439776934293906391329631 box5188_2_gram9_run0_eq (run_from_eq row5188Orientation.signs 8 11 0x2176729576939673617396217621932175402130329776936173916371637143549250927261 box5188_2_gram9_run8_eq (run_from_eq row5188Orientation.signs 8 3 0x21767295769396736173962176219321754021303297 box5188_2_gram9_run16_eq (box5188_2_gram9_run24_eq)))

def box5188_2_gram9 : Tree 12 := .close 27 0x217672957693967361739621762193217540213032977693617391637163714354925092726140319621439776934293906391329631
private theorem box5188_2_gram9_checked : box5188_2_gram9.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box5188_2_gram9_run (by decide +kernel)

private def box5188_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram8_right.bind (run row5188Orientation.signs 8 0x7295754392437243549253626521432142302130512032103297429372614031432142702130421032103297769372614031962143212130329751936173716350927261539776939063))).map Grid.toRows)
private def box5188_2_gram10_run0 : Option (Grid 12) := box5188_2_gram10_run0Rows.map Grid.ofRows
private theorem box5188_2_gram10_run0_eq : (box5188_2_gram8_right.bind (run row5188Orientation.signs 8 0x7295754392437243549253626521432142302130512032103297429372614031432142702130421032103297769372614031962143212130329751936173716350927261539776939063)) = box5188_2_gram10_run0 := by decide +kernel

private def box5188_2_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram10_run0.bind (run row5188Orientation.signs 8 0x72957543924372435492536265214321423021305120321032974293726140314321427021304210321032977693726140319621432121303297))).map Grid.toRows)
private def box5188_2_gram10_run8 : Option (Grid 12) := box5188_2_gram10_run8Rows.map Grid.ofRows
private theorem box5188_2_gram10_run8_eq : (box5188_2_gram10_run0.bind (run row5188Orientation.signs 8 0x72957543924372435492536265214321423021305120321032974293726140314321427021304210321032977693726140319621432121303297)) = box5188_2_gram10_run8 := by decide +kernel

private def box5188_2_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram10_run8.bind (run row5188Orientation.signs 8 0x729575439243724354925362652143214230213051203210329742937261403143214270213042103210))).map Grid.toRows)
private def box5188_2_gram10_run16 : Option (Grid 12) := box5188_2_gram10_run16Rows.map Grid.ofRows
private theorem box5188_2_gram10_run16_eq : (box5188_2_gram10_run8.bind (run row5188Orientation.signs 8 0x729575439243724354925362652143214230213051203210329742937261403143214270213042103210)) = box5188_2_gram10_run16 := by decide +kernel

private def box5188_2_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram10_run16.bind (run row5188Orientation.signs 8 0x7295754392437243549253626521432142302130512032103297))).map Grid.toRows)
private def box5188_2_gram10_run24 : Option (Grid 12) := box5188_2_gram10_run24Rows.map Grid.ofRows
private theorem box5188_2_gram10_run24_eq : (box5188_2_gram10_run16.bind (run row5188Orientation.signs 8 0x7295754392437243549253626521432142302130512032103297)) = box5188_2_gram10_run24 := by decide +kernel

private def box5188_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram10_run24.bind (run row5188Orientation.signs 5 0x72957543924372435492))).map Grid.toRows)
private def box5188_2_gram10_run32 : Option (Grid 12) := box5188_2_gram10_run32Rows.map Grid.ofRows
private theorem box5188_2_gram10_run32_eq : (box5188_2_gram10_run24.bind (run row5188Orientation.signs 5 0x72957543924372435492)) = box5188_2_gram10_run32 := by decide +kernel

private theorem box5188_2_gram10_run : box5188_2_gram8_right.bind (run row5188Orientation.signs 37 0x7295754392437243549253626521432142302130512032103297429372614031432142702130421032103297769372614031962143212130329751936173716350927261539776939063) = box5188_2_gram10_run32 :=
  run_from_eq row5188Orientation.signs 8 29 0x7295754392437243549253626521432142302130512032103297429372614031432142702130421032103297769372614031962143212130329751936173716350927261539776939063 box5188_2_gram10_run0_eq (run_from_eq row5188Orientation.signs 8 21 0x72957543924372435492536265214321423021305120321032974293726140314321427021304210321032977693726140319621432121303297 box5188_2_gram10_run8_eq (run_from_eq row5188Orientation.signs 8 13 0x729575439243724354925362652143214230213051203210329742937261403143214270213042103210 box5188_2_gram10_run16_eq (run_from_eq row5188Orientation.signs 8 5 0x7295754392437243549253626521432142302130512032103297 box5188_2_gram10_run24_eq (box5188_2_gram10_run32_eq))))

def box5188_2_gram10 : Tree 12 := .close 37 0x7295754392437243549253626521432142302130512032103297429372614031432142702130421032103297769372614031962143212130329751936173716350927261539776939063
private theorem box5188_2_gram10_checked : box5188_2_gram10.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box5188_2_gram10_run (by decide +kernel)

def box5188_2_gram8 : Tree 12 := .split 13 0x4210403143214210714340314321421096217295429591329321 3 9 (-149331088230322) box5188_2_gram9 box5188_2_gram10
private theorem box5188_2_gram8_checked : box5188_2_gram8.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box5188_2_gram8_run box5188_2_gram8_left_eq box5188_2_gram8_right_eq box5188_2_gram9_checked box5188_2_gram10_checked

def box5188_2_gram2 : Tree 12 := .split 0 0x0 2 9 (63039195157742) box5188_2_gram3 box5188_2_gram8
private theorem box5188_2_gram2_checked : box5188_2_gram2.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box5188_2_gram2_run box5188_2_gram2_left_eq box5188_2_gram2_right_eq box5188_2_gram3_checked box5188_2_gram8_checked

private theorem box5188_2_gram11_run : box5188_2_gram1_right.bind (run row5188Orientation.signs 0 0x0) = box5188_2_gram1_right :=
  run_from_zero row5188Orientation.signs 0 box5188_2_gram1_right

private def box5188_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram1_right 0 0 2 9 (63039195157742) false).map Grid.toRows)
private def box5188_2_gram11_left : Option (Grid 12) := box5188_2_gram11_leftRows.map Grid.ofRows
private theorem box5188_2_gram11_left_eq : splitChild? row5188Orientation.signs box5188_2_gram1_right 0 0 2 9 (63039195157742) false = box5188_2_gram11_left := by decide +kernel

private def box5188_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram1_right 0 0 2 9 (63039195157742) true).map Grid.toRows)
private def box5188_2_gram11_right : Option (Grid 12) := box5188_2_gram11_rightRows.map Grid.ofRows
private theorem box5188_2_gram11_right_eq : splitChild? row5188Orientation.signs box5188_2_gram1_right 0 0 2 9 (63039195157742) true = box5188_2_gram11_right := by decide +kernel

private def box5188_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram11_left.bind (run row5188Orientation.signs 1 0x7295))).map Grid.toRows)
private def box5188_2_gram12_run0 : Option (Grid 12) := box5188_2_gram12_run0Rows.map Grid.ofRows
private theorem box5188_2_gram12_run0_eq : (box5188_2_gram11_left.bind (run row5188Orientation.signs 1 0x7295)) = box5188_2_gram12_run0 := by decide +kernel

private theorem box5188_2_gram12_run : box5188_2_gram11_left.bind (run row5188Orientation.signs 1 0x7295) = box5188_2_gram12_run0 :=
  box5188_2_gram12_run0_eq

private def box5188_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram12_run0 0 0 3 9 (-62761427792944) false).map Grid.toRows)
private def box5188_2_gram12_left : Option (Grid 12) := box5188_2_gram12_leftRows.map Grid.ofRows
private theorem box5188_2_gram12_left_eq : splitChild? row5188Orientation.signs box5188_2_gram12_run0 0 0 3 9 (-62761427792944) false = box5188_2_gram12_left := by decide +kernel

private def box5188_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram12_run0 0 0 3 9 (-62761427792944) true).map Grid.toRows)
private def box5188_2_gram12_right : Option (Grid 12) := box5188_2_gram12_rightRows.map Grid.ofRows
private theorem box5188_2_gram12_right_eq : splitChild? row5188Orientation.signs box5188_2_gram12_run0 0 0 3 9 (-62761427792944) true = box5188_2_gram12_right := by decide +kernel

private theorem box5188_2_gram13_run : box5188_2_gram12_left.bind (run row5188Orientation.signs 0 0x0) = box5188_2_gram12_left :=
  run_from_zero row5188Orientation.signs 0 box5188_2_gram12_left

private def box5188_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram12_left 0 0 2 3 (78145238858513) false).map Grid.toRows)
private def box5188_2_gram13_left : Option (Grid 12) := box5188_2_gram13_leftRows.map Grid.ofRows
private theorem box5188_2_gram13_left_eq : splitChild? row5188Orientation.signs box5188_2_gram12_left 0 0 2 3 (78145238858513) false = box5188_2_gram13_left := by decide +kernel

private def box5188_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram12_left 0 0 2 3 (78145238858513) true).map Grid.toRows)
private def box5188_2_gram13_right : Option (Grid 12) := box5188_2_gram13_rightRows.map Grid.ofRows
private theorem box5188_2_gram13_right_eq : splitChild? row5188Orientation.signs box5188_2_gram12_left 0 0 2 3 (78145238858513) true = box5188_2_gram13_right := by decide +kernel

private def box5188_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram13_left.bind (run row5188Orientation.signs 8 0xb165b19451635362913251326521b4705397b065516350635362b0625062b25175216521b1525132213051205397b265b1945362506260323261652175406130213051205062326165212130512050626032326165216130213051205192506291326032326172302130))).map Grid.toRows)
private def box5188_2_gram14_run0 : Option (Grid 12) := box5188_2_gram14_run0Rows.map Grid.ofRows
private theorem box5188_2_gram14_run0_eq : (box5188_2_gram13_left.bind (run row5188Orientation.signs 8 0xb165b19451635362913251326521b4705397b065516350635362b0625062b25175216521b1525132213051205397b265b1945362506260323261652175406130213051205062326165212130512050626032326165216130213051205192506291326032326172302130)) = box5188_2_gram14_run0 := by decide +kernel

private def box5188_2_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram14_run0.bind (run row5188Orientation.signs 8 0xb165b19451635362913251326521b4705397b065516350635362b0625062b25175216521b1525132213051205397b265b19453625062603232616521754061302130512050623261652121305120506260323261652161302130))).map Grid.toRows)
private def box5188_2_gram14_run8 : Option (Grid 12) := box5188_2_gram14_run8Rows.map Grid.ofRows
private theorem box5188_2_gram14_run8_eq : (box5188_2_gram14_run0.bind (run row5188Orientation.signs 8 0xb165b19451635362913251326521b4705397b065516350635362b0625062b25175216521b1525132213051205397b265b19453625062603232616521754061302130512050623261652121305120506260323261652161302130)) = box5188_2_gram14_run8 := by decide +kernel

private def box5188_2_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram14_run8.bind (run row5188Orientation.signs 8 0xb165b19451635362913251326521b4705397b065516350635362b0625062b25175216521b1525132213051205397b265b194536250626032326165217540613021305120506232616521))).map Grid.toRows)
private def box5188_2_gram14_run16 : Option (Grid 12) := box5188_2_gram14_run16Rows.map Grid.ofRows
private theorem box5188_2_gram14_run16_eq : (box5188_2_gram14_run8.bind (run row5188Orientation.signs 8 0xb165b19451635362913251326521b4705397b065516350635362b0625062b25175216521b1525132213051205397b265b194536250626032326165217540613021305120506232616521)) = box5188_2_gram14_run16 := by decide +kernel

private def box5188_2_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram14_run16.bind (run row5188Orientation.signs 8 0xb165b19451635362913251326521b4705397b065516350635362b0625062b25175216521b1525132213051205397b265b1945362506260323261))).map Grid.toRows)
private def box5188_2_gram14_run24 : Option (Grid 12) := box5188_2_gram14_run24Rows.map Grid.ofRows
private theorem box5188_2_gram14_run24_eq : (box5188_2_gram14_run16.bind (run row5188Orientation.signs 8 0xb165b19451635362913251326521b4705397b065516350635362b0625062b25175216521b1525132213051205397b265b1945362506260323261)) = box5188_2_gram14_run24 := by decide +kernel

private def box5188_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram14_run24.bind (run row5188Orientation.signs 8 0xb165b19451635362913251326521b4705397b065516350635362b0625062b25175216521b15251322130))).map Grid.toRows)
private def box5188_2_gram14_run32 : Option (Grid 12) := box5188_2_gram14_run32Rows.map Grid.ofRows
private theorem box5188_2_gram14_run32_eq : (box5188_2_gram14_run24.bind (run row5188Orientation.signs 8 0xb165b19451635362913251326521b4705397b065516350635362b0625062b25175216521b15251322130)) = box5188_2_gram14_run32 := by decide +kernel

private def box5188_2_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram14_run32.bind (run row5188Orientation.signs 8 0xb165b19451635362913251326521b4705397b065516350635362))).map Grid.toRows)
private def box5188_2_gram14_run40 : Option (Grid 12) := box5188_2_gram14_run40Rows.map Grid.ofRows
private theorem box5188_2_gram14_run40_eq : (box5188_2_gram14_run32.bind (run row5188Orientation.signs 8 0xb165b19451635362913251326521b4705397b065516350635362)) = box5188_2_gram14_run40 := by decide +kernel

private def box5188_2_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram14_run40.bind (run row5188Orientation.signs 5 0xb165b194516353629132))).map Grid.toRows)
private def box5188_2_gram14_run48 : Option (Grid 12) := box5188_2_gram14_run48Rows.map Grid.ofRows
private theorem box5188_2_gram14_run48_eq : (box5188_2_gram14_run40.bind (run row5188Orientation.signs 5 0xb165b194516353629132)) = box5188_2_gram14_run48 := by decide +kernel

private theorem box5188_2_gram14_run : box5188_2_gram13_left.bind (run row5188Orientation.signs 53 0xb165b19451635362913251326521b4705397b065516350635362b0625062b25175216521b1525132213051205397b265b1945362506260323261652175406130213051205062326165212130512050626032326165216130213051205192506291326032326172302130) = box5188_2_gram14_run48 :=
  run_from_eq row5188Orientation.signs 8 45 0xb165b19451635362913251326521b4705397b065516350635362b0625062b25175216521b1525132213051205397b265b1945362506260323261652175406130213051205062326165212130512050626032326165216130213051205192506291326032326172302130 box5188_2_gram14_run0_eq (run_from_eq row5188Orientation.signs 8 37 0xb165b19451635362913251326521b4705397b065516350635362b0625062b25175216521b1525132213051205397b265b19453625062603232616521754061302130512050623261652121305120506260323261652161302130 box5188_2_gram14_run8_eq (run_from_eq row5188Orientation.signs 8 29 0xb165b19451635362913251326521b4705397b065516350635362b0625062b25175216521b1525132213051205397b265b194536250626032326165217540613021305120506232616521 box5188_2_gram14_run16_eq (run_from_eq row5188Orientation.signs 8 21 0xb165b19451635362913251326521b4705397b065516350635362b0625062b25175216521b1525132213051205397b265b1945362506260323261 box5188_2_gram14_run24_eq (run_from_eq row5188Orientation.signs 8 13 0xb165b19451635362913251326521b4705397b065516350635362b0625062b25175216521b15251322130 box5188_2_gram14_run32_eq (run_from_eq row5188Orientation.signs 8 5 0xb165b19451635362913251326521b4705397b065516350635362 box5188_2_gram14_run40_eq (box5188_2_gram14_run48_eq))))))

def box5188_2_gram14 : Tree 12 := .close 53 0xb165b19451635362913251326521b4705397b065516350635362b0625062b25175216521b1525132213051205397b265b1945362506260323261652175406130213051205062326165212130512050626032326165216130213051205192506291326032326172302130
private theorem box5188_2_gram14_checked : box5188_2_gram14.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box5188_2_gram14_run (by decide +kernel)

private def box5188_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram13_right.bind (run row5188Orientation.signs 8 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397b365b194b25175216521512032105397b2655192509253625062b15291329032603275216521213051203210b265b1947263906351925062913260327621652121305120321051925062913260322130))).map Grid.toRows)
private def box5188_2_gram15_run0 : Option (Grid 12) := box5188_2_gram15_run0Rows.map Grid.ofRows
private theorem box5188_2_gram15_run0_eq : (box5188_2_gram13_right.bind (run row5188Orientation.signs 8 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397b365b194b25175216521512032105397b2655192509253625062b15291329032603275216521213051203210b265b1947263906351925062913260327621652121305120321051925062913260322130)) = box5188_2_gram15_run0 := by decide +kernel

private def box5188_2_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram15_run0.bind (run row5188Orientation.signs 8 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397b365b194b25175216521512032105397b2655192509253625062b15291329032603275216521213051203210b265b19472639063519250629132603276216521))).map Grid.toRows)
private def box5188_2_gram15_run8 : Option (Grid 12) := box5188_2_gram15_run8Rows.map Grid.ofRows
private theorem box5188_2_gram15_run8_eq : (box5188_2_gram15_run0.bind (run row5188Orientation.signs 8 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397b365b194b25175216521512032105397b2655192509253625062b15291329032603275216521213051203210b265b19472639063519250629132603276216521)) = box5188_2_gram15_run8 := by decide +kernel

private def box5188_2_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram15_run8.bind (run row5188Orientation.signs 8 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397b365b194b25175216521512032105397b2655192509253625062b15291329032603275216521213051203210b265b194))).map Grid.toRows)
private def box5188_2_gram15_run16 : Option (Grid 12) := box5188_2_gram15_run16Rows.map Grid.ofRows
private theorem box5188_2_gram15_run16_eq : (box5188_2_gram15_run8.bind (run row5188Orientation.signs 8 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397b365b194b25175216521512032105397b2655192509253625062b15291329032603275216521213051203210b265b194)) = box5188_2_gram15_run16 := by decide +kernel

private def box5188_2_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram15_run16.bind (run row5188Orientation.signs 8 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397b365b194b25175216521512032105397b2655192509253625062b15291329032))).map Grid.toRows)
private def box5188_2_gram15_run24 : Option (Grid 12) := box5188_2_gram15_run24Rows.map Grid.ofRows
private theorem box5188_2_gram15_run24_eq : (box5188_2_gram15_run16.bind (run row5188Orientation.signs 8 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397b365b194b25175216521512032105397b2655192509253625062b15291329032)) = box5188_2_gram15_run24 := by decide +kernel

private def box5188_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram15_run24.bind (run row5188Orientation.signs 8 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397b365b194b25175216521512032105397))).map Grid.toRows)
private def box5188_2_gram15_run32 : Option (Grid 12) := box5188_2_gram15_run32Rows.map Grid.ofRows
private theorem box5188_2_gram15_run32_eq : (box5188_2_gram15_run24.bind (run row5188Orientation.signs 8 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397b365b194b25175216521512032105397)) = box5188_2_gram15_run32 := by decide +kernel

private def box5188_2_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram15_run32.bind (run row5188Orientation.signs 8 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397))).map Grid.toRows)
private def box5188_2_gram15_run40 : Option (Grid 12) := box5188_2_gram15_run40Rows.map Grid.ofRows
private theorem box5188_2_gram15_run40_eq : (box5188_2_gram15_run32.bind (run row5188Orientation.signs 8 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397)) = box5188_2_gram15_run40 := by decide +kernel

private def box5188_2_gram15_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram15_run40.bind (run row5188Orientation.signs 8 0xb194b192b261b251b4702130b165b065b194b793))).map Grid.toRows)
private def box5188_2_gram15_run48 : Option (Grid 12) := box5188_2_gram15_run48Rows.map Grid.ofRows
private theorem box5188_2_gram15_run48_eq : (box5188_2_gram15_run40.bind (run row5188Orientation.signs 8 0xb194b192b261b251b4702130b165b065b194b793)) = box5188_2_gram15_run48 := by decide +kernel

private def box5188_2_gram15_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram15_run48.bind (run row5188Orientation.signs 2 0xb194b192))).map Grid.toRows)
private def box5188_2_gram15_run56 : Option (Grid 12) := box5188_2_gram15_run56Rows.map Grid.ofRows
private theorem box5188_2_gram15_run56_eq : (box5188_2_gram15_run48.bind (run row5188Orientation.signs 2 0xb194b192)) = box5188_2_gram15_run56 := by decide +kernel

private theorem box5188_2_gram15_run : box5188_2_gram13_right.bind (run row5188Orientation.signs 58 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397b365b194b25175216521512032105397b2655192509253625062b15291329032603275216521213051203210b265b1947263906351925062913260327621652121305120321051925062913260322130) = box5188_2_gram15_run56 :=
  run_from_eq row5188Orientation.signs 8 50 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397b365b194b25175216521512032105397b2655192509253625062b15291329032603275216521213051203210b265b1947263906351925062913260327621652121305120321051925062913260322130 box5188_2_gram15_run0_eq (run_from_eq row5188Orientation.signs 8 42 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397b365b194b25175216521512032105397b2655192509253625062b15291329032603275216521213051203210b265b19472639063519250629132603276216521 box5188_2_gram15_run8_eq (run_from_eq row5188Orientation.signs 8 34 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397b365b194b25175216521512032105397b2655192509253625062b15291329032603275216521213051203210b265b194 box5188_2_gram15_run16_eq (run_from_eq row5188Orientation.signs 8 26 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397b365b194b25175216521512032105397b2655192509253625062b15291329032 box5188_2_gram15_run24_eq (run_from_eq row5188Orientation.signs 8 18 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397b365b194b25175216521512032105397 box5188_2_gram15_run32_eq (run_from_eq row5188Orientation.signs 8 10 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397 box5188_2_gram15_run40_eq (run_from_eq row5188Orientation.signs 8 2 0xb194b192b261b251b4702130b165b065b194b793 box5188_2_gram15_run48_eq (box5188_2_gram15_run56_eq)))))))

def box5188_2_gram15 : Tree 12 := .close 58 0xb194b192b261b251b4702130b165b065b194b793b0625062b152913251326032b2615397b365b194b25175216521512032105397b2655192509253625062b15291329032603275216521213051203210b265b1947263906351925062913260327621652121305120321051925062913260322130
private theorem box5188_2_gram15_checked : box5188_2_gram15.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box5188_2_gram15_run (by decide +kernel)

def box5188_2_gram13 : Tree 12 := .split 0 0x0 2 3 (78145238858513) box5188_2_gram14 box5188_2_gram15
private theorem box5188_2_gram13_checked : box5188_2_gram13.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box5188_2_gram13_run box5188_2_gram13_left_eq box5188_2_gram13_right_eq box5188_2_gram14_checked box5188_2_gram15_checked

private def box5188_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram12_right.bind (run row5188Orientation.signs 2 0x53979073))).map Grid.toRows)
private def box5188_2_gram16_run0 : Option (Grid 12) := box5188_2_gram16_run0Rows.map Grid.ofRows
private theorem box5188_2_gram16_run0_eq : (box5188_2_gram12_right.bind (run row5188Orientation.signs 2 0x53979073)) = box5188_2_gram16_run0 := by decide +kernel

private theorem box5188_2_gram16_run : box5188_2_gram12_right.bind (run row5188Orientation.signs 2 0x53979073) = box5188_2_gram16_run0 :=
  box5188_2_gram16_run0_eq

private def box5188_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram16_run0 0 0 2 3 (78145238858513) false).map Grid.toRows)
private def box5188_2_gram16_left : Option (Grid 12) := box5188_2_gram16_leftRows.map Grid.ofRows
private theorem box5188_2_gram16_left_eq : splitChild? row5188Orientation.signs box5188_2_gram16_run0 0 0 2 3 (78145238858513) false = box5188_2_gram16_left := by decide +kernel

private def box5188_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram16_run0 0 0 2 3 (78145238858513) true).map Grid.toRows)
private def box5188_2_gram16_right : Option (Grid 12) := box5188_2_gram16_rightRows.map Grid.ofRows
private theorem box5188_2_gram16_right_eq : splitChild? row5188Orientation.signs box5188_2_gram16_run0 0 0 2 3 (78145238858513) true = box5188_2_gram16_right := by decide +kernel

private def box5188_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram16_left.bind (run row5188Orientation.signs 8 0xb651652151b661b5b1945194b470b065b7935092b062506291329032b25165212130b365b265b1655163536232616521213051205062b152603232616521613021305120b194519450629132603232612130))).map Grid.toRows)
private def box5188_2_gram17_run0 : Option (Grid 12) := box5188_2_gram17_run0Rows.map Grid.ofRows
private theorem box5188_2_gram17_run0_eq : (box5188_2_gram16_left.bind (run row5188Orientation.signs 8 0xb651652151b661b5b1945194b470b065b7935092b062506291329032b25165212130b365b265b1655163536232616521213051205062b152603232616521613021305120b194519450629132603232612130)) = box5188_2_gram17_run0 := by decide +kernel

private def box5188_2_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram17_run0.bind (run row5188Orientation.signs 8 0xb651652151b661b5b1945194b470b065b7935092b062506291329032b25165212130b365b265b1655163536232616521213051205062b15260323261652161302130))).map Grid.toRows)
private def box5188_2_gram17_run8 : Option (Grid 12) := box5188_2_gram17_run8Rows.map Grid.ofRows
private theorem box5188_2_gram17_run8_eq : (box5188_2_gram17_run0.bind (run row5188Orientation.signs 8 0xb651652151b661b5b1945194b470b065b7935092b062506291329032b25165212130b365b265b1655163536232616521213051205062b15260323261652161302130)) = box5188_2_gram17_run8 := by decide +kernel

private def box5188_2_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram17_run8.bind (run row5188Orientation.signs 8 0xb651652151b661b5b1945194b470b065b7935092b062506291329032b25165212130b365b265b16551635362326165212130))).map Grid.toRows)
private def box5188_2_gram17_run16 : Option (Grid 12) := box5188_2_gram17_run16Rows.map Grid.ofRows
private theorem box5188_2_gram17_run16_eq : (box5188_2_gram17_run8.bind (run row5188Orientation.signs 8 0xb651652151b661b5b1945194b470b065b7935092b062506291329032b25165212130b365b265b16551635362326165212130)) = box5188_2_gram17_run16 := by decide +kernel

private def box5188_2_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram17_run16.bind (run row5188Orientation.signs 8 0xb651652151b661b5b1945194b470b065b7935092b062506291329032b25165212130))).map Grid.toRows)
private def box5188_2_gram17_run24 : Option (Grid 12) := box5188_2_gram17_run24Rows.map Grid.ofRows
private theorem box5188_2_gram17_run24_eq : (box5188_2_gram17_run16.bind (run row5188Orientation.signs 8 0xb651652151b661b5b1945194b470b065b7935092b062506291329032b25165212130)) = box5188_2_gram17_run24 := by decide +kernel

private def box5188_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram17_run24.bind (run row5188Orientation.signs 8 0xb651652151b661b5b1945194b470b065b793))).map Grid.toRows)
private def box5188_2_gram17_run32 : Option (Grid 12) := box5188_2_gram17_run32Rows.map Grid.ofRows
private theorem box5188_2_gram17_run32_eq : (box5188_2_gram17_run24.bind (run row5188Orientation.signs 8 0xb651652151b661b5b1945194b470b065b793)) = box5188_2_gram17_run32 := by decide +kernel

private def box5188_2_gram17_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram17_run32.bind (run row5188Orientation.signs 1 0xb651))).map Grid.toRows)
private def box5188_2_gram17_run40 : Option (Grid 12) := box5188_2_gram17_run40Rows.map Grid.ofRows
private theorem box5188_2_gram17_run40_eq : (box5188_2_gram17_run32.bind (run row5188Orientation.signs 1 0xb651)) = box5188_2_gram17_run40 := by decide +kernel

private theorem box5188_2_gram17_run : box5188_2_gram16_left.bind (run row5188Orientation.signs 41 0xb651652151b661b5b1945194b470b065b7935092b062506291329032b25165212130b365b265b1655163536232616521213051205062b152603232616521613021305120b194519450629132603232612130) = box5188_2_gram17_run40 :=
  run_from_eq row5188Orientation.signs 8 33 0xb651652151b661b5b1945194b470b065b7935092b062506291329032b25165212130b365b265b1655163536232616521213051205062b152603232616521613021305120b194519450629132603232612130 box5188_2_gram17_run0_eq (run_from_eq row5188Orientation.signs 8 25 0xb651652151b661b5b1945194b470b065b7935092b062506291329032b25165212130b365b265b1655163536232616521213051205062b15260323261652161302130 box5188_2_gram17_run8_eq (run_from_eq row5188Orientation.signs 8 17 0xb651652151b661b5b1945194b470b065b7935092b062506291329032b25165212130b365b265b16551635362326165212130 box5188_2_gram17_run16_eq (run_from_eq row5188Orientation.signs 8 9 0xb651652151b661b5b1945194b470b065b7935092b062506291329032b25165212130 box5188_2_gram17_run24_eq (run_from_eq row5188Orientation.signs 8 1 0xb651652151b661b5b1945194b470b065b793 box5188_2_gram17_run32_eq (box5188_2_gram17_run40_eq)))))

def box5188_2_gram17 : Tree 12 := .close 41 0xb651652151b661b5b1945194b470b065b7935092b062506291329032b25165212130b365b265b1655163536232616521213051205062b152603232616521613021305120b194519450629132603232612130
private theorem box5188_2_gram17_checked : box5188_2_gram17.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box5188_2_gram17_run (by decide +kernel)

private def box5188_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram16_right.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b194b470b450b487b065b7937063b06250626032b2516521549051203210b365b265b165b194519476935092536250629652b15290529132903260326521213051203210b4875194b79350629132603221303210b39696322130))).map Grid.toRows)
private def box5188_2_gram18_run0 : Option (Grid 12) := box5188_2_gram18_run0Rows.map Grid.ofRows
private theorem box5188_2_gram18_run0_eq : (box5188_2_gram16_right.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b194b470b450b487b065b7937063b06250626032b2516521549051203210b365b265b165b194519476935092536250629652b15290529132903260326521213051203210b4875194b79350629132603221303210b39696322130)) = box5188_2_gram18_run0 := by decide +kernel

private def box5188_2_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram18_run0.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b194b470b450b487b065b7937063b06250626032b2516521549051203210b365b265b165b194519476935092536250629652b15290529132903260326521213051203210b4875194b793))).map Grid.toRows)
private def box5188_2_gram18_run8 : Option (Grid 12) := box5188_2_gram18_run8Rows.map Grid.ofRows
private theorem box5188_2_gram18_run8_eq : (box5188_2_gram18_run0.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b194b470b450b487b065b7937063b06250626032b2516521549051203210b365b265b165b194519476935092536250629652b15290529132903260326521213051203210b4875194b793)) = box5188_2_gram18_run8 := by decide +kernel

private def box5188_2_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram18_run8.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b194b470b450b487b065b7937063b06250626032b2516521549051203210b365b265b165b194519476935092536250629652b152905291329032))).map Grid.toRows)
private def box5188_2_gram18_run16 : Option (Grid 12) := box5188_2_gram18_run16Rows.map Grid.ofRows
private theorem box5188_2_gram18_run16_eq : (box5188_2_gram18_run8.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b194b470b450b487b065b7937063b06250626032b2516521549051203210b365b265b165b194519476935092536250629652b152905291329032)) = box5188_2_gram18_run16 := by decide +kernel

private def box5188_2_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram18_run16.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b194b470b450b487b065b7937063b06250626032b2516521549051203210b365b265b165b19451947693))).map Grid.toRows)
private def box5188_2_gram18_run24 : Option (Grid 12) := box5188_2_gram18_run24Rows.map Grid.ofRows
private theorem box5188_2_gram18_run24_eq : (box5188_2_gram18_run16.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b194b470b450b487b065b7937063b06250626032b2516521549051203210b365b265b165b19451947693)) = box5188_2_gram18_run24 := by decide +kernel

private def box5188_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram18_run24.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b194b470b450b487b065b7937063b06250626032b25165215490))).map Grid.toRows)
private def box5188_2_gram18_run32 : Option (Grid 12) := box5188_2_gram18_run32Rows.map Grid.ofRows
private theorem box5188_2_gram18_run32_eq : (box5188_2_gram18_run24.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b194b470b450b487b065b7937063b06250626032b25165215490)) = box5188_2_gram18_run32 := by decide +kernel

private def box5188_2_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram18_run32.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b194b470b450b487b065))).map Grid.toRows)
private def box5188_2_gram18_run40 : Option (Grid 12) := box5188_2_gram18_run40Rows.map Grid.ofRows
private theorem box5188_2_gram18_run40_eq : (box5188_2_gram18_run32.bind (run row5188Orientation.signs 8 0xb261b25151b661b5b194b470b450b487b065)) = box5188_2_gram18_run40 := by decide +kernel

private def box5188_2_gram18_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram18_run40.bind (run row5188Orientation.signs 1 0xb261))).map Grid.toRows)
private def box5188_2_gram18_run48 : Option (Grid 12) := box5188_2_gram18_run48Rows.map Grid.ofRows
private theorem box5188_2_gram18_run48_eq : (box5188_2_gram18_run40.bind (run row5188Orientation.signs 1 0xb261)) = box5188_2_gram18_run48 := by decide +kernel

private theorem box5188_2_gram18_run : box5188_2_gram16_right.bind (run row5188Orientation.signs 49 0xb261b25151b661b5b194b470b450b487b065b7937063b06250626032b2516521549051203210b365b265b165b194519476935092536250629652b15290529132903260326521213051203210b4875194b79350629132603221303210b39696322130) = box5188_2_gram18_run48 :=
  run_from_eq row5188Orientation.signs 8 41 0xb261b25151b661b5b194b470b450b487b065b7937063b06250626032b2516521549051203210b365b265b165b194519476935092536250629652b15290529132903260326521213051203210b4875194b79350629132603221303210b39696322130 box5188_2_gram18_run0_eq (run_from_eq row5188Orientation.signs 8 33 0xb261b25151b661b5b194b470b450b487b065b7937063b06250626032b2516521549051203210b365b265b165b194519476935092536250629652b15290529132903260326521213051203210b4875194b793 box5188_2_gram18_run8_eq (run_from_eq row5188Orientation.signs 8 25 0xb261b25151b661b5b194b470b450b487b065b7937063b06250626032b2516521549051203210b365b265b165b194519476935092536250629652b152905291329032 box5188_2_gram18_run16_eq (run_from_eq row5188Orientation.signs 8 17 0xb261b25151b661b5b194b470b450b487b065b7937063b06250626032b2516521549051203210b365b265b165b19451947693 box5188_2_gram18_run24_eq (run_from_eq row5188Orientation.signs 8 9 0xb261b25151b661b5b194b470b450b487b065b7937063b06250626032b25165215490 box5188_2_gram18_run32_eq (run_from_eq row5188Orientation.signs 8 1 0xb261b25151b661b5b194b470b450b487b065 box5188_2_gram18_run40_eq (box5188_2_gram18_run48_eq))))))

def box5188_2_gram18 : Tree 12 := .close 49 0xb261b25151b661b5b194b470b450b487b065b7937063b06250626032b2516521549051203210b365b265b165b194519476935092536250629652b15290529132903260326521213051203210b4875194b79350629132603221303210b39696322130
private theorem box5188_2_gram18_checked : box5188_2_gram18.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box5188_2_gram18_run (by decide +kernel)

def box5188_2_gram16 : Tree 12 := .split 2 0x53979073 2 3 (78145238858513) box5188_2_gram17 box5188_2_gram18
private theorem box5188_2_gram16_checked : box5188_2_gram16.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box5188_2_gram16_run box5188_2_gram16_left_eq box5188_2_gram16_right_eq box5188_2_gram17_checked box5188_2_gram18_checked

def box5188_2_gram12 : Tree 12 := .split 1 0x7295 3 9 (-62761427792944) box5188_2_gram13 box5188_2_gram16
private theorem box5188_2_gram12_checked : box5188_2_gram12.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box5188_2_gram12_run box5188_2_gram12_left_eq box5188_2_gram12_right_eq box5188_2_gram13_checked box5188_2_gram16_checked

private def box5188_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram11_right.bind (run row5188Orientation.signs 8 0x421040314321421040314321421072954295))).map Grid.toRows)
private def box5188_2_gram19_run0 : Option (Grid 12) := box5188_2_gram19_run0Rows.map Grid.ofRows
private theorem box5188_2_gram19_run0_eq : (box5188_2_gram11_right.bind (run row5188Orientation.signs 8 0x421040314321421040314321421072954295)) = box5188_2_gram19_run0 := by decide +kernel

private def box5188_2_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram19_run0.bind (run row5188Orientation.signs 1 0x4210))).map Grid.toRows)
private def box5188_2_gram19_run8 : Option (Grid 12) := box5188_2_gram19_run8Rows.map Grid.ofRows
private theorem box5188_2_gram19_run8_eq : (box5188_2_gram19_run0.bind (run row5188Orientation.signs 1 0x4210)) = box5188_2_gram19_run8 := by decide +kernel

private theorem box5188_2_gram19_run : box5188_2_gram11_right.bind (run row5188Orientation.signs 9 0x421040314321421040314321421072954295) = box5188_2_gram19_run8 :=
  run_from_eq row5188Orientation.signs 8 1 0x421040314321421040314321421072954295 box5188_2_gram19_run0_eq (box5188_2_gram19_run8_eq)

private def box5188_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram19_run8 0 0 3 9 (-62761427792944) false).map Grid.toRows)
private def box5188_2_gram19_left : Option (Grid 12) := box5188_2_gram19_leftRows.map Grid.ofRows
private theorem box5188_2_gram19_left_eq : splitChild? row5188Orientation.signs box5188_2_gram19_run8 0 0 3 9 (-62761427792944) false = box5188_2_gram19_left := by decide +kernel

private def box5188_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram19_run8 0 0 3 9 (-62761427792944) true).map Grid.toRows)
private def box5188_2_gram19_right : Option (Grid 12) := box5188_2_gram19_rightRows.map Grid.ofRows
private theorem box5188_2_gram19_right_eq : splitChild? row5188Orientation.signs box5188_2_gram19_run8 0 0 3 9 (-62761427792944) true = box5188_2_gram19_right := by decide +kernel

private theorem box5188_2_gram20_run : box5188_2_gram19_left.bind (run row5188Orientation.signs 0 0x0) = box5188_2_gram19_left :=
  run_from_zero row5188Orientation.signs 0 box5188_2_gram19_left

private def box5188_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram19_left 0 0 2 3 (78145238858513) false).map Grid.toRows)
private def box5188_2_gram20_left : Option (Grid 12) := box5188_2_gram20_leftRows.map Grid.ofRows
private theorem box5188_2_gram20_left_eq : splitChild? row5188Orientation.signs box5188_2_gram19_left 0 0 2 3 (78145238858513) false = box5188_2_gram20_left := by decide +kernel

private def box5188_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram19_left 0 0 2 3 (78145238858513) true).map Grid.toRows)
private def box5188_2_gram20_right : Option (Grid 12) := box5188_2_gram20_rightRows.map Grid.ofRows
private theorem box5188_2_gram20_right_eq : splitChild? row5188Orientation.signs box5188_2_gram19_left 0 0 2 3 (78145238858513) true = box5188_2_gram20_right := by decide +kernel

private def box5188_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram20_left.bind (run row5188Orientation.signs 8 0x729592737543724354924321423021305397329772957293326140314321427075406130421072435362506260324031432172302130))).map Grid.toRows)
private def box5188_2_gram21_run0 : Option (Grid 12) := box5188_2_gram21_run0Rows.map Grid.ofRows
private theorem box5188_2_gram21_run0_eq : (box5188_2_gram20_left.bind (run row5188Orientation.signs 8 0x729592737543724354924321423021305397329772957293326140314321427075406130421072435362506260324031432172302130)) = box5188_2_gram21_run0 := by decide +kernel

private def box5188_2_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram21_run0.bind (run row5188Orientation.signs 8 0x7295927375437243549243214230213053973297729572933261403143214270754061304210))).map Grid.toRows)
private def box5188_2_gram21_run8 : Option (Grid 12) := box5188_2_gram21_run8Rows.map Grid.ofRows
private theorem box5188_2_gram21_run8_eq : (box5188_2_gram21_run0.bind (run row5188Orientation.signs 8 0x7295927375437243549243214230213053973297729572933261403143214270754061304210)) = box5188_2_gram21_run8 := by decide +kernel

private def box5188_2_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram21_run8.bind (run row5188Orientation.signs 8 0x72959273754372435492432142302130539732977295))).map Grid.toRows)
private def box5188_2_gram21_run16 : Option (Grid 12) := box5188_2_gram21_run16Rows.map Grid.ofRows
private theorem box5188_2_gram21_run16_eq : (box5188_2_gram21_run8.bind (run row5188Orientation.signs 8 0x72959273754372435492432142302130539732977295)) = box5188_2_gram21_run16 := by decide +kernel

private def box5188_2_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram21_run16.bind (run row5188Orientation.signs 3 0x729592737543))).map Grid.toRows)
private def box5188_2_gram21_run24 : Option (Grid 12) := box5188_2_gram21_run24Rows.map Grid.ofRows
private theorem box5188_2_gram21_run24_eq : (box5188_2_gram21_run16.bind (run row5188Orientation.signs 3 0x729592737543)) = box5188_2_gram21_run24 := by decide +kernel

private theorem box5188_2_gram21_run : box5188_2_gram20_left.bind (run row5188Orientation.signs 27 0x729592737543724354924321423021305397329772957293326140314321427075406130421072435362506260324031432172302130) = box5188_2_gram21_run24 :=
  run_from_eq row5188Orientation.signs 8 19 0x729592737543724354924321423021305397329772957293326140314321427075406130421072435362506260324031432172302130 box5188_2_gram21_run0_eq (run_from_eq row5188Orientation.signs 8 11 0x7295927375437243549243214230213053973297729572933261403143214270754061304210 box5188_2_gram21_run8_eq (run_from_eq row5188Orientation.signs 8 3 0x72959273754372435492432142302130539732977295 box5188_2_gram21_run16_eq (box5188_2_gram21_run24_eq)))

def box5188_2_gram21 : Tree 12 := .close 27 0x729592737543724354924321423021305397329772957293326140314321427075406130421072435362506260324031432172302130
private theorem box5188_2_gram21_checked : box5188_2_gram21.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box5188_2_gram21_run (by decide +kernel)

private def box5188_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram20_right.bind (run row5188Orientation.signs 8 0x32977295724375403210549250626032403143214230213042103210432140212130))).map Grid.toRows)
private def box5188_2_gram22_run0 : Option (Grid 12) := box5188_2_gram22_run0Rows.map Grid.ofRows
private theorem box5188_2_gram22_run0_eq : (box5188_2_gram20_right.bind (run row5188Orientation.signs 8 0x32977295724375403210549250626032403143214230213042103210432140212130)) = box5188_2_gram22_run0 := by decide +kernel

private def box5188_2_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram22_run0.bind (run row5188Orientation.signs 8 0x329772957243754032105492506260324031))).map Grid.toRows)
private def box5188_2_gram22_run8 : Option (Grid 12) := box5188_2_gram22_run8Rows.map Grid.ofRows
private theorem box5188_2_gram22_run8_eq : (box5188_2_gram22_run0.bind (run row5188Orientation.signs 8 0x329772957243754032105492506260324031)) = box5188_2_gram22_run8 := by decide +kernel

private def box5188_2_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram22_run8.bind (run row5188Orientation.signs 1 0x3297))).map Grid.toRows)
private def box5188_2_gram22_run16 : Option (Grid 12) := box5188_2_gram22_run16Rows.map Grid.ofRows
private theorem box5188_2_gram22_run16_eq : (box5188_2_gram22_run8.bind (run row5188Orientation.signs 1 0x3297)) = box5188_2_gram22_run16 := by decide +kernel

private theorem box5188_2_gram22_run : box5188_2_gram20_right.bind (run row5188Orientation.signs 17 0x32977295724375403210549250626032403143214230213042103210432140212130) = box5188_2_gram22_run16 :=
  run_from_eq row5188Orientation.signs 8 9 0x32977295724375403210549250626032403143214230213042103210432140212130 box5188_2_gram22_run0_eq (run_from_eq row5188Orientation.signs 8 1 0x329772957243754032105492506260324031 box5188_2_gram22_run8_eq (box5188_2_gram22_run16_eq))

def box5188_2_gram22 : Tree 12 := .close 17 0x32977295724375403210549250626032403143214230213042103210432140212130
private theorem box5188_2_gram22_checked : box5188_2_gram22.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box5188_2_gram22_run (by decide +kernel)

def box5188_2_gram20 : Tree 12 := .split 0 0x0 2 3 (78145238858513) box5188_2_gram21 box5188_2_gram22
private theorem box5188_2_gram20_checked : box5188_2_gram20.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box5188_2_gram20_run box5188_2_gram20_left_eq box5188_2_gram20_right_eq box5188_2_gram21_checked box5188_2_gram22_checked

private def box5188_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram19_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_2_gram23_run0 : Option (Grid 12) := box5188_2_gram23_run0Rows.map Grid.ofRows
private theorem box5188_2_gram23_run0_eq : (box5188_2_gram19_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_2_gram23_run0 := by decide +kernel

private theorem box5188_2_gram23_run : box5188_2_gram19_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_2_gram23_run0 :=
  box5188_2_gram23_run0_eq

private def box5188_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram23_run0 0 0 2 3 (78145238858513) false).map Grid.toRows)
private def box5188_2_gram23_left : Option (Grid 12) := box5188_2_gram23_leftRows.map Grid.ofRows
private theorem box5188_2_gram23_left_eq : splitChild? row5188Orientation.signs box5188_2_gram23_run0 0 0 2 3 (78145238858513) false = box5188_2_gram23_left := by decide +kernel

private def box5188_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_2_gram23_run0 0 0 2 3 (78145238858513) true).map Grid.toRows)
private def box5188_2_gram23_right : Option (Grid 12) := box5188_2_gram23_rightRows.map Grid.ofRows
private theorem box5188_2_gram23_right_eq : splitChild? row5188Orientation.signs box5188_2_gram23_run0 0 0 2 3 (78145238858513) true = box5188_2_gram23_right := by decide +kernel

private def box5188_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram23_left.bind (run row5188Orientation.signs 8 0x43214230213043b9b4953295b3655374549375435492539253624031752165214321213051205194429321637243506291327132613260323261432172302130))).map Grid.toRows)
private def box5188_2_gram24_run0 : Option (Grid 12) := box5188_2_gram24_run0Rows.map Grid.ofRows
private theorem box5188_2_gram24_run0_eq : (box5188_2_gram23_left.bind (run row5188Orientation.signs 8 0x43214230213043b9b4953295b3655374549375435492539253624031752165214321213051205194429321637243506291327132613260323261432172302130)) = box5188_2_gram24_run0 := by decide +kernel

private def box5188_2_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram24_run0.bind (run row5188Orientation.signs 8 0x43214230213043b9b4953295b36553745493754354925392536240317521652143212130512051944293216372435062))).map Grid.toRows)
private def box5188_2_gram24_run8 : Option (Grid 12) := box5188_2_gram24_run8Rows.map Grid.ofRows
private theorem box5188_2_gram24_run8_eq : (box5188_2_gram24_run0.bind (run row5188Orientation.signs 8 0x43214230213043b9b4953295b36553745493754354925392536240317521652143212130512051944293216372435062)) = box5188_2_gram24_run8 := by decide +kernel

private def box5188_2_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram24_run8.bind (run row5188Orientation.signs 8 0x43214230213043b9b4953295b365537454937543549253925362403175216521))).map Grid.toRows)
private def box5188_2_gram24_run16 : Option (Grid 12) := box5188_2_gram24_run16Rows.map Grid.ofRows
private theorem box5188_2_gram24_run16_eq : (box5188_2_gram24_run8.bind (run row5188Orientation.signs 8 0x43214230213043b9b4953295b365537454937543549253925362403175216521)) = box5188_2_gram24_run16 := by decide +kernel

private def box5188_2_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram24_run16.bind (run row5188Orientation.signs 8 0x43214230213043b9b4953295b3655374))).map Grid.toRows)
private def box5188_2_gram24_run24 : Option (Grid 12) := box5188_2_gram24_run24Rows.map Grid.ofRows
private theorem box5188_2_gram24_run24_eq : (box5188_2_gram24_run16.bind (run row5188Orientation.signs 8 0x43214230213043b9b4953295b3655374)) = box5188_2_gram24_run24 := by decide +kernel

private theorem box5188_2_gram24_run : box5188_2_gram23_left.bind (run row5188Orientation.signs 32 0x43214230213043b9b4953295b3655374549375435492539253624031752165214321213051205194429321637243506291327132613260323261432172302130) = box5188_2_gram24_run24 :=
  run_from_eq row5188Orientation.signs 8 24 0x43214230213043b9b4953295b3655374549375435492539253624031752165214321213051205194429321637243506291327132613260323261432172302130 box5188_2_gram24_run0_eq (run_from_eq row5188Orientation.signs 8 16 0x43214230213043b9b4953295b36553745493754354925392536240317521652143212130512051944293216372435062 box5188_2_gram24_run8_eq (run_from_eq row5188Orientation.signs 8 8 0x43214230213043b9b4953295b365537454937543549253925362403175216521 box5188_2_gram24_run16_eq (box5188_2_gram24_run24_eq)))

def box5188_2_gram24 : Tree 12 := .close 32 0x43214230213043b9b4953295b3655374549375435492539253624031752165214321213051205194429321637243506291327132613260323261432172302130
private theorem box5188_2_gram24_checked : box5188_2_gram24.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box5188_2_gram24_run (by decide +kernel)

private def box5188_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram23_right.bind (run row5188Orientation.signs 8 0x7142713232107295759454937243549253925362652143214230213051204210321051949132432140212130))).map Grid.toRows)
private def box5188_2_gram25_run0 : Option (Grid 12) := box5188_2_gram25_run0Rows.map Grid.ofRows
private theorem box5188_2_gram25_run0_eq : (box5188_2_gram23_right.bind (run row5188Orientation.signs 8 0x7142713232107295759454937243549253925362652143214230213051204210321051949132432140212130)) = box5188_2_gram25_run0 := by decide +kernel

private def box5188_2_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram25_run0.bind (run row5188Orientation.signs 8 0x71427132321072957594549372435492539253626521432142302130))).map Grid.toRows)
private def box5188_2_gram25_run8 : Option (Grid 12) := box5188_2_gram25_run8Rows.map Grid.ofRows
private theorem box5188_2_gram25_run8_eq : (box5188_2_gram25_run0.bind (run row5188Orientation.signs 8 0x71427132321072957594549372435492539253626521432142302130)) = box5188_2_gram25_run8 := by decide +kernel

private def box5188_2_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram25_run8.bind (run row5188Orientation.signs 6 0x714271323210729575945493))).map Grid.toRows)
private def box5188_2_gram25_run16 : Option (Grid 12) := box5188_2_gram25_run16Rows.map Grid.ofRows
private theorem box5188_2_gram25_run16_eq : (box5188_2_gram25_run8.bind (run row5188Orientation.signs 6 0x714271323210729575945493)) = box5188_2_gram25_run16 := by decide +kernel

private theorem box5188_2_gram25_run : box5188_2_gram23_right.bind (run row5188Orientation.signs 22 0x7142713232107295759454937243549253925362652143214230213051204210321051949132432140212130) = box5188_2_gram25_run16 :=
  run_from_eq row5188Orientation.signs 8 14 0x7142713232107295759454937243549253925362652143214230213051204210321051949132432140212130 box5188_2_gram25_run0_eq (run_from_eq row5188Orientation.signs 8 6 0x71427132321072957594549372435492539253626521432142302130 box5188_2_gram25_run8_eq (box5188_2_gram25_run16_eq))

def box5188_2_gram25 : Tree 12 := .close 22 0x7142713232107295759454937243549253925362652143214230213051204210321051949132432140212130
private theorem box5188_2_gram25_checked : box5188_2_gram25.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box5188_2_gram25_run (by decide +kernel)

def box5188_2_gram23 : Tree 12 := .split 1 0x5397 2 3 (78145238858513) box5188_2_gram24 box5188_2_gram25
private theorem box5188_2_gram23_checked : box5188_2_gram23.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box5188_2_gram23_run box5188_2_gram23_left_eq box5188_2_gram23_right_eq box5188_2_gram24_checked box5188_2_gram25_checked

def box5188_2_gram19 : Tree 12 := .split 9 0x421040314321421040314321421072954295 3 9 (-62761427792944) box5188_2_gram20 box5188_2_gram23
private theorem box5188_2_gram19_checked : box5188_2_gram19.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box5188_2_gram19_run box5188_2_gram19_left_eq box5188_2_gram19_right_eq box5188_2_gram20_checked box5188_2_gram23_checked

def box5188_2_gram11 : Tree 12 := .split 0 0x0 2 9 (63039195157742) box5188_2_gram12 box5188_2_gram19
private theorem box5188_2_gram11_checked : box5188_2_gram11.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box5188_2_gram11_run box5188_2_gram11_left_eq box5188_2_gram11_right_eq box5188_2_gram12_checked box5188_2_gram19_checked

def box5188_2_gram1 : Tree 12 := .split 9 0x723021303210603232612130326121303210 3 9 (-109769325662001) box5188_2_gram2 box5188_2_gram11
private theorem box5188_2_gram1_checked : box5188_2_gram1.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box5188_2_gram1_run box5188_2_gram1_left_eq box5188_2_gram1_right_eq box5188_2_gram2_checked box5188_2_gram11_checked

private def box5188_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram0_right.bind (run row5188Orientation.signs 8 0x4295547275404230729572437043506260324032326140314321754032404230613021305062603232614031432140213240213042103261403143214021324021304210729532613241403143214021324021304210326132414031432140212130421032613241403143212130421032613241403143212130421032613241403143212130421065b23261324140314321213042103210b2954295326121303210))).map Grid.toRows)
private def box5188_2_gram26_run0 : Option (Grid 12) := box5188_2_gram26_run0Rows.map Grid.ofRows
private theorem box5188_2_gram26_run0_eq : (box5188_2_gram0_right.bind (run row5188Orientation.signs 8 0x4295547275404230729572437043506260324032326140314321754032404230613021305062603232614031432140213240213042103261403143214021324021304210729532613241403143214021324021304210326132414031432140212130421032613241403143212130421032613241403143212130421032613241403143212130421065b23261324140314321213042103210b2954295326121303210)) = box5188_2_gram26_run0 := by decide +kernel

private def box5188_2_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram26_run0.bind (run row5188Orientation.signs 8 0x4295547275404230729572437043506260324032326140314321754032404230613021305062603232614031432140213240213042103261403143214021324021304210729532613241403143214021324021304210326132414031432140212130421032613241403143212130421032613241403143212130421032613241403143212130421065b23261324140314321))).map Grid.toRows)
private def box5188_2_gram26_run8 : Option (Grid 12) := box5188_2_gram26_run8Rows.map Grid.ofRows
private theorem box5188_2_gram26_run8_eq : (box5188_2_gram26_run0.bind (run row5188Orientation.signs 8 0x4295547275404230729572437043506260324032326140314321754032404230613021305062603232614031432140213240213042103261403143214021324021304210729532613241403143214021324021304210326132414031432140212130421032613241403143212130421032613241403143212130421032613241403143212130421065b23261324140314321)) = box5188_2_gram26_run8 := by decide +kernel

private def box5188_2_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram26_run8.bind (run row5188Orientation.signs 8 0x42955472754042307295724370435062603240323261403143217540324042306130213050626032326140314321402132402130421032614031432140213240213042107295326132414031432140213240213042103261324140314321402121304210326132414031432121304210326132414031432121304210326132414031))).map Grid.toRows)
private def box5188_2_gram26_run16 : Option (Grid 12) := box5188_2_gram26_run16Rows.map Grid.ofRows
private theorem box5188_2_gram26_run16_eq : (box5188_2_gram26_run8.bind (run row5188Orientation.signs 8 0x42955472754042307295724370435062603240323261403143217540324042306130213050626032326140314321402132402130421032614031432140213240213042107295326132414031432140213240213042103261324140314321402121304210326132414031432121304210326132414031432121304210326132414031)) = box5188_2_gram26_run16 := by decide +kernel

private def box5188_2_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram26_run16.bind (run row5188Orientation.signs 8 0x429554727540423072957243704350626032403232614031432175403240423061302130506260323261403143214021324021304210326140314321402132402130421072953261324140314321402132402130421032613241403143214021213042103261324140314321213042103261))).map Grid.toRows)
private def box5188_2_gram26_run24 : Option (Grid 12) := box5188_2_gram26_run24Rows.map Grid.ofRows
private theorem box5188_2_gram26_run24_eq : (box5188_2_gram26_run16.bind (run row5188Orientation.signs 8 0x429554727540423072957243704350626032403232614031432175403240423061302130506260323261403143214021324021304210326140314321402132402130421072953261324140314321402132402130421032613241403143214021213042103261324140314321213042103261)) = box5188_2_gram26_run24 := by decide +kernel

private def box5188_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram26_run24.bind (run row5188Orientation.signs 8 0x4295547275404230729572437043506260324032326140314321754032404230613021305062603232614031432140213240213042103261403143214021324021304210729532613241403143214021324021304210326132414031432140212130))).map Grid.toRows)
private def box5188_2_gram26_run32 : Option (Grid 12) := box5188_2_gram26_run32Rows.map Grid.ofRows
private theorem box5188_2_gram26_run32_eq : (box5188_2_gram26_run24.bind (run row5188Orientation.signs 8 0x4295547275404230729572437043506260324032326140314321754032404230613021305062603232614031432140213240213042103261403143214021324021304210729532613241403143214021324021304210326132414031432140212130)) = box5188_2_gram26_run32 := by decide +kernel

private def box5188_2_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram26_run32.bind (run row5188Orientation.signs 8 0x42955472754042307295724370435062603240323261403143217540324042306130213050626032326140314321402132402130421032614031432140213240213042107295326132414031432140213240))).map Grid.toRows)
private def box5188_2_gram26_run40 : Option (Grid 12) := box5188_2_gram26_run40Rows.map Grid.ofRows
private theorem box5188_2_gram26_run40_eq : (box5188_2_gram26_run32.bind (run row5188Orientation.signs 8 0x42955472754042307295724370435062603240323261403143217540324042306130213050626032326140314321402132402130421032614031432140213240213042107295326132414031432140213240)) = box5188_2_gram26_run40 := by decide +kernel

private def box5188_2_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram26_run40.bind (run row5188Orientation.signs 8 0x429554727540423072957243704350626032403232614031432175403240423061302130506260323261403143214021324021304210326140314321402132402130))).map Grid.toRows)
private def box5188_2_gram26_run48 : Option (Grid 12) := box5188_2_gram26_run48Rows.map Grid.ofRows
private theorem box5188_2_gram26_run48_eq : (box5188_2_gram26_run40.bind (run row5188Orientation.signs 8 0x429554727540423072957243704350626032403232614031432175403240423061302130506260323261403143214021324021304210326140314321402132402130)) = box5188_2_gram26_run48 := by decide +kernel

private def box5188_2_gram26_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram26_run48.bind (run row5188Orientation.signs 8 0x4295547275404230729572437043506260324032326140314321754032404230613021305062603232614031432140213240))).map Grid.toRows)
private def box5188_2_gram26_run56 : Option (Grid 12) := box5188_2_gram26_run56Rows.map Grid.ofRows
private theorem box5188_2_gram26_run56_eq : (box5188_2_gram26_run48.bind (run row5188Orientation.signs 8 0x4295547275404230729572437043506260324032326140314321754032404230613021305062603232614031432140213240)) = box5188_2_gram26_run56 := by decide +kernel

private def box5188_2_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram26_run56.bind (run row5188Orientation.signs 8 0x42955472754042307295724370435062603240323261403143217540324042306130))).map Grid.toRows)
private def box5188_2_gram26_run64 : Option (Grid 12) := box5188_2_gram26_run64Rows.map Grid.ofRows
private theorem box5188_2_gram26_run64_eq : (box5188_2_gram26_run56.bind (run row5188Orientation.signs 8 0x42955472754042307295724370435062603240323261403143217540324042306130)) = box5188_2_gram26_run64 := by decide +kernel

private def box5188_2_gram26_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram26_run64.bind (run row5188Orientation.signs 8 0x429554727540423072957243704350626032))).map Grid.toRows)
private def box5188_2_gram26_run72 : Option (Grid 12) := box5188_2_gram26_run72Rows.map Grid.ofRows
private theorem box5188_2_gram26_run72_eq : (box5188_2_gram26_run64.bind (run row5188Orientation.signs 8 0x429554727540423072957243704350626032)) = box5188_2_gram26_run72 := by decide +kernel

private def box5188_2_gram26_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_2_gram26_run72.bind (run row5188Orientation.signs 1 0x4295))).map Grid.toRows)
private def box5188_2_gram26_run80 : Option (Grid 12) := box5188_2_gram26_run80Rows.map Grid.ofRows
private theorem box5188_2_gram26_run80_eq : (box5188_2_gram26_run72.bind (run row5188Orientation.signs 1 0x4295)) = box5188_2_gram26_run80 := by decide +kernel

private theorem box5188_2_gram26_run : box5188_2_gram0_right.bind (run row5188Orientation.signs 81 0x4295547275404230729572437043506260324032326140314321754032404230613021305062603232614031432140213240213042103261403143214021324021304210729532613241403143214021324021304210326132414031432140212130421032613241403143212130421032613241403143212130421032613241403143212130421065b23261324140314321213042103210b2954295326121303210) = box5188_2_gram26_run80 :=
  run_from_eq row5188Orientation.signs 8 73 0x4295547275404230729572437043506260324032326140314321754032404230613021305062603232614031432140213240213042103261403143214021324021304210729532613241403143214021324021304210326132414031432140212130421032613241403143212130421032613241403143212130421032613241403143212130421065b23261324140314321213042103210b2954295326121303210 box5188_2_gram26_run0_eq (run_from_eq row5188Orientation.signs 8 65 0x4295547275404230729572437043506260324032326140314321754032404230613021305062603232614031432140213240213042103261403143214021324021304210729532613241403143214021324021304210326132414031432140212130421032613241403143212130421032613241403143212130421032613241403143212130421065b23261324140314321 box5188_2_gram26_run8_eq (run_from_eq row5188Orientation.signs 8 57 0x42955472754042307295724370435062603240323261403143217540324042306130213050626032326140314321402132402130421032614031432140213240213042107295326132414031432140213240213042103261324140314321402121304210326132414031432121304210326132414031432121304210326132414031 box5188_2_gram26_run16_eq (run_from_eq row5188Orientation.signs 8 49 0x429554727540423072957243704350626032403232614031432175403240423061302130506260323261403143214021324021304210326140314321402132402130421072953261324140314321402132402130421032613241403143214021213042103261324140314321213042103261 box5188_2_gram26_run24_eq (run_from_eq row5188Orientation.signs 8 41 0x4295547275404230729572437043506260324032326140314321754032404230613021305062603232614031432140213240213042103261403143214021324021304210729532613241403143214021324021304210326132414031432140212130 box5188_2_gram26_run32_eq (run_from_eq row5188Orientation.signs 8 33 0x42955472754042307295724370435062603240323261403143217540324042306130213050626032326140314321402132402130421032614031432140213240213042107295326132414031432140213240 box5188_2_gram26_run40_eq (run_from_eq row5188Orientation.signs 8 25 0x429554727540423072957243704350626032403232614031432175403240423061302130506260323261403143214021324021304210326140314321402132402130 box5188_2_gram26_run48_eq (run_from_eq row5188Orientation.signs 8 17 0x4295547275404230729572437043506260324032326140314321754032404230613021305062603232614031432140213240 box5188_2_gram26_run56_eq (run_from_eq row5188Orientation.signs 8 9 0x42955472754042307295724370435062603240323261403143217540324042306130 box5188_2_gram26_run64_eq (run_from_eq row5188Orientation.signs 8 1 0x429554727540423072957243704350626032 box5188_2_gram26_run72_eq (box5188_2_gram26_run80_eq))))))))))

def box5188_2_gram26 : Tree 12 := .close 81 0x4295547275404230729572437043506260324032326140314321754032404230613021305062603232614031432140213240213042103261403143214021324021304210729532613241403143214021324021304210326132414031432140212130421032613241403143212130421032613241403143212130421032613241403143212130421065b23261324140314321213042103210b2954295326121303210
private theorem box5188_2_gram26_checked : box5188_2_gram26.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box5188_2_gram26_run (by decide +kernel)

def box5188_2_gram0 : Tree 12 := .split 22 0x21303210326140312130321032617631213032104371326121303210b48575a4714365b24371326121303210 2 9 (110324860391599) box5188_2_gram1 box5188_2_gram26
private theorem box5188_2_gram0_checked : box5188_2_gram0.checkToFrom row5188Orientation.signs (fun _ => false) box5188_2_start = true :=
  Tree.checkToFrom_split_eq box5188_2_gram0_run box5188_2_gram0_left_eq box5188_2_gram0_right_eq box5188_2_gram1_checked box5188_2_gram26_checked

def box5188_2 : CoherenceTree 12 := .box box5188_2_gram0

theorem box5188_2_checked : box5188_2.withAngles row5188Pattern row5188Orientation.signs row5188Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5188Pattern) (s := row5188Orientation.signs) (cuts := row5188Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box5188_2_gram0)
    box5188_2_start_eq box5188_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
