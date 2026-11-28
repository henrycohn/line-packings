module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5188 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5188_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5188Pattern row5188Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box5188_3_start : Option (Grid 12) := box5188_3_startRows.map Grid.ofRows
private theorem box5188_3_start_eq : (some (angleStart row5188Pattern row5188Cuts (204896190859312, 205265626766245))) = box5188_3_start := by decide +kernel

private def box5188_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_start.bind (run row5188Orientation.signs 8 0x3261763140312130321071434371326121303210b48575a4714365b232612130))).map Grid.toRows)
private def box5188_3_gram0_run0 : Option (Grid 12) := box5188_3_gram0_run0Rows.map Grid.ofRows
private theorem box5188_3_gram0_run0_eq : (box5188_3_start.bind (run row5188Orientation.signs 8 0x3261763140312130321071434371326121303210b48575a4714365b232612130)) = box5188_3_gram0_run0 := by decide +kernel

private def box5188_3_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram0_run0.bind (run row5188Orientation.signs 8 0x32617631403121303210714343713261))).map Grid.toRows)
private def box5188_3_gram0_run8 : Option (Grid 12) := box5188_3_gram0_run8Rows.map Grid.ofRows
private theorem box5188_3_gram0_run8_eq : (box5188_3_gram0_run0.bind (run row5188Orientation.signs 8 0x32617631403121303210714343713261)) = box5188_3_gram0_run8 := by decide +kernel

private theorem box5188_3_gram0_run : box5188_3_start.bind (run row5188Orientation.signs 16 0x3261763140312130321071434371326121303210b48575a4714365b232612130) = box5188_3_gram0_run8 :=
  run_from_eq row5188Orientation.signs 8 8 0x3261763140312130321071434371326121303210b48575a4714365b232612130 box5188_3_gram0_run0_eq (box5188_3_gram0_run8_eq)

private def box5188_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram0_run8 0 0 2 9 (111046945961443) false).map Grid.toRows)
private def box5188_3_gram0_left : Option (Grid 12) := box5188_3_gram0_leftRows.map Grid.ofRows
private theorem box5188_3_gram0_left_eq : splitChild? row5188Orientation.signs box5188_3_gram0_run8 0 0 2 9 (111046945961443) false = box5188_3_gram0_left := by decide +kernel

private def box5188_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram0_run8 0 0 2 9 (111046945961443) true).map Grid.toRows)
private def box5188_3_gram0_right : Option (Grid 12) := box5188_3_gram0_rightRows.map Grid.ofRows
private theorem box5188_3_gram0_right_eq : splitChild? row5188Orientation.signs box5188_3_gram0_run8 0 0 2 9 (111046945961443) true = box5188_3_gram0_right := by decide +kernel

private def box5188_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram0_left.bind (run row5188Orientation.signs 8 0x32102130321060323261723021303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5188_3_gram1_run0 : Option (Grid 12) := box5188_3_gram1_run0Rows.map Grid.ofRows
private theorem box5188_3_gram1_run0_eq : (box5188_3_gram0_left.bind (run row5188Orientation.signs 8 0x32102130321060323261723021303210326121303210326121303210326121303210)) = box5188_3_gram1_run0 := by decide +kernel

private def box5188_3_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram1_run0.bind (run row5188Orientation.signs 8 0x321021303210603232617230213032103261))).map Grid.toRows)
private def box5188_3_gram1_run8 : Option (Grid 12) := box5188_3_gram1_run8Rows.map Grid.ofRows
private theorem box5188_3_gram1_run8_eq : (box5188_3_gram1_run0.bind (run row5188Orientation.signs 8 0x321021303210603232617230213032103261)) = box5188_3_gram1_run8 := by decide +kernel

private def box5188_3_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram1_run8.bind (run row5188Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5188_3_gram1_run16 : Option (Grid 12) := box5188_3_gram1_run16Rows.map Grid.ofRows
private theorem box5188_3_gram1_run16_eq : (box5188_3_gram1_run8.bind (run row5188Orientation.signs 1 0x3210)) = box5188_3_gram1_run16 := by decide +kernel

private theorem box5188_3_gram1_run : box5188_3_gram0_left.bind (run row5188Orientation.signs 17 0x32102130321060323261723021303210326121303210326121303210326121303210) = box5188_3_gram1_run16 :=
  run_from_eq row5188Orientation.signs 8 9 0x32102130321060323261723021303210326121303210326121303210326121303210 box5188_3_gram1_run0_eq (run_from_eq row5188Orientation.signs 8 1 0x321021303210603232617230213032103261 box5188_3_gram1_run8_eq (box5188_3_gram1_run16_eq))

private def box5188_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram1_run16 0 0 3 9 (-109858010147898) false).map Grid.toRows)
private def box5188_3_gram1_left : Option (Grid 12) := box5188_3_gram1_leftRows.map Grid.ofRows
private theorem box5188_3_gram1_left_eq : splitChild? row5188Orientation.signs box5188_3_gram1_run16 0 0 3 9 (-109858010147898) false = box5188_3_gram1_left := by decide +kernel

private def box5188_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram1_run16 0 0 3 9 (-109858010147898) true).map Grid.toRows)
private def box5188_3_gram1_right : Option (Grid 12) := box5188_3_gram1_rightRows.map Grid.ofRows
private theorem box5188_3_gram1_right_eq : splitChild? row5188Orientation.signs box5188_3_gram1_run16 0 0 3 9 (-109858010147898) true = box5188_3_gram1_right := by decide +kernel

private theorem box5188_3_gram2_run : box5188_3_gram1_left.bind (run row5188Orientation.signs 0 0x0) = box5188_3_gram1_left :=
  run_from_zero row5188Orientation.signs 0 box5188_3_gram1_left

private def box5188_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram1_left 0 0 2 9 (63937605559042) false).map Grid.toRows)
private def box5188_3_gram2_left : Option (Grid 12) := box5188_3_gram2_leftRows.map Grid.ofRows
private theorem box5188_3_gram2_left_eq : splitChild? row5188Orientation.signs box5188_3_gram1_left 0 0 2 9 (63937605559042) false = box5188_3_gram2_left := by decide +kernel

private def box5188_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram1_left 0 0 2 9 (63937605559042) true).map Grid.toRows)
private def box5188_3_gram2_right : Option (Grid 12) := box5188_3_gram2_rightRows.map Grid.ofRows
private theorem box5188_3_gram2_right_eq : splitChild? row5188Orientation.signs box5188_3_gram1_left 0 0 2 9 (63937605559042) true = box5188_3_gram2_right := by decide +kernel

private def box5188_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram2_left.bind (run row5188Orientation.signs 3 0x932172959132))).map Grid.toRows)
private def box5188_3_gram3_run0 : Option (Grid 12) := box5188_3_gram3_run0Rows.map Grid.ofRows
private theorem box5188_3_gram3_run0_eq : (box5188_3_gram2_left.bind (run row5188Orientation.signs 3 0x932172959132)) = box5188_3_gram3_run0 := by decide +kernel

private theorem box5188_3_gram3_run : box5188_3_gram2_left.bind (run row5188Orientation.signs 3 0x932172959132) = box5188_3_gram3_run0 :=
  box5188_3_gram3_run0_eq

private def box5188_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram3_run0 0 0 3 9 (-153248529778357) false).map Grid.toRows)
private def box5188_3_gram3_left : Option (Grid 12) := box5188_3_gram3_leftRows.map Grid.ofRows
private theorem box5188_3_gram3_left_eq : splitChild? row5188Orientation.signs box5188_3_gram3_run0 0 0 3 9 (-153248529778357) false = box5188_3_gram3_left := by decide +kernel

private def box5188_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram3_run0 0 0 3 9 (-153248529778357) true).map Grid.toRows)
private def box5188_3_gram3_right : Option (Grid 12) := box5188_3_gram3_rightRows.map Grid.ofRows
private theorem box5188_3_gram3_right_eq : splitChild? row5188Orientation.signs box5188_3_gram3_run0 0 0 3 9 (-153248529778357) true = box5188_3_gram3_right := by decide +kernel

private def box5188_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram3_left.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b793769361737192913272619621932121303210329776936173719291327261962193212130b397329776937293617371437192726164314031962193214397769391329631))).map Grid.toRows)
private def box5188_3_gram4_run0 : Option (Grid 12) := box5188_3_gram4_run0Rows.map Grid.ofRows
private theorem box5188_3_gram4_run0_eq : (box5188_3_gram3_left.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b793769361737192913272619621932121303210329776936173719291327261962193212130b397329776937293617371437192726164314031962193214397769391329631)) = box5188_3_gram4_run0 := by decide +kernel

private def box5188_3_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram4_run0.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b793769361737192913272619621932121303210329776936173719291327261962193212130b3973297769372936173714371927261))).map Grid.toRows)
private def box5188_3_gram4_run8 : Option (Grid 12) := box5188_3_gram4_run8Rows.map Grid.ofRows
private theorem box5188_3_gram4_run8_eq : (box5188_3_gram4_run0.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b793769361737192913272619621932121303210329776936173719291327261962193212130b3973297769372936173714371927261)) = box5188_3_gram4_run8 := by decide +kernel

private def box5188_3_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram4_run8.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b793769361737192913272619621932121303210329776936173719291327261962193212130))).map Grid.toRows)
private def box5188_3_gram4_run16 : Option (Grid 12) := box5188_3_gram4_run16Rows.map Grid.ofRows
private theorem box5188_3_gram4_run16_eq : (box5188_3_gram4_run8.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b793769361737192913272619621932121303210329776936173719291327261962193212130)) = box5188_3_gram4_run16 := by decide +kernel

private def box5188_3_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram4_run16.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b7937693617371929132726196219321213032103297))).map Grid.toRows)
private def box5188_3_gram4_run24 : Option (Grid 12) := box5188_3_gram4_run24Rows.map Grid.ofRows
private theorem box5188_3_gram4_run24_eq : (box5188_3_gram4_run16.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b7937693617371929132726196219321213032103297)) = box5188_3_gram4_run24 := by decide +kernel

private def box5188_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram4_run24.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b79376936173))).map Grid.toRows)
private def box5188_3_gram4_run32 : Option (Grid 12) := box5188_3_gram4_run32Rows.map Grid.ofRows
private theorem box5188_3_gram4_run32_eq : (box5188_3_gram4_run24.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b79376936173)) = box5188_3_gram4_run32 := by decide +kernel

private def box5188_3_gram4_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram4_run32.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621))).map Grid.toRows)
private def box5188_3_gram4_run40 : Option (Grid 12) := box5188_3_gram4_run40Rows.map Grid.ofRows
private theorem box5188_3_gram4_run40_eq : (box5188_3_gram4_run32.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621)) = box5188_3_gram4_run40 := by decide +kernel

private def box5188_3_gram4_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram4_run40.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b7937693))).map Grid.toRows)
private def box5188_3_gram4_run48 : Option (Grid 12) := box5188_3_gram4_run48Rows.map Grid.ofRows
private theorem box5188_3_gram4_run48_eq : (box5188_3_gram4_run40.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b7937693)) = box5188_3_gram4_run48 := by decide +kernel

private def box5188_3_gram4_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram4_run48.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470))).map Grid.toRows)
private def box5188_3_gram4_run56 : Option (Grid 12) := box5188_3_gram4_run56Rows.map Grid.ofRows
private theorem box5188_3_gram4_run56_eq : (box5188_3_gram4_run48.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470)) = box5188_3_gram4_run56 := by decide +kernel

private def box5188_3_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram4_run56.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b396429361737143))).map Grid.toRows)
private def box5188_3_gram4_run64 : Option (Grid 12) := box5188_3_gram4_run64Rows.map Grid.ofRows
private theorem box5188_3_gram4_run64_eq : (box5188_3_gram4_run56.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b396429361737143)) = box5188_3_gram4_run64 := by decide +kernel

private def box5188_3_gram4_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram4_run64.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b79376939673906390436043439270314031962176216421932143214230))).map Grid.toRows)
private def box5188_3_gram4_run72 : Option (Grid 12) := box5188_3_gram4_run72Rows.map Grid.ofRows
private theorem box5188_3_gram4_run72_eq : (box5188_3_gram4_run64.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b79376939673906390436043439270314031962176216421932143214230)) = box5188_3_gram4_run72 := by decide +kernel

private def box5188_3_gram4_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram4_run72.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392))).map Grid.toRows)
private def box5188_3_gram4_run80 : Option (Grid 12) := box5188_3_gram4_run80Rows.map Grid.ofRows
private theorem box5188_3_gram4_run80_eq : (box5188_3_gram4_run72.bind (run row5188Orientation.signs 8 0x7460764064b940b9b476b076b094b793769396739063904360434392)) = box5188_3_gram4_run80 := by decide +kernel

private def box5188_3_gram4_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram4_run80.bind (run row5188Orientation.signs 6 0x7460764064b940b9b476b076))).map Grid.toRows)
private def box5188_3_gram4_run88 : Option (Grid 12) := box5188_3_gram4_run88Rows.map Grid.ofRows
private theorem box5188_3_gram4_run88_eq : (box5188_3_gram4_run80.bind (run row5188Orientation.signs 6 0x7460764064b940b9b476b076)) = box5188_3_gram4_run88 := by decide +kernel

private theorem box5188_3_gram4_run : box5188_3_gram3_left.bind (run row5188Orientation.signs 94 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b793769361737192913272619621932121303210329776936173719291327261962193212130b397329776937293617371437192726164314031962193214397769391329631) = box5188_3_gram4_run88 :=
  run_from_eq row5188Orientation.signs 8 86 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b793769361737192913272619621932121303210329776936173719291327261962193212130b397329776937293617371437192726164314031962193214397769391329631 box5188_3_gram4_run0_eq (run_from_eq row5188Orientation.signs 8 78 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b793769361737192913272619621932121303210329776936173719291327261962193212130b3973297769372936173714371927261 box5188_3_gram4_run8_eq (run_from_eq row5188Orientation.signs 8 70 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b793769361737192913272619621932121303210329776936173719291327261962193212130 box5188_3_gram4_run16_eq (run_from_eq row5188Orientation.signs 8 62 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b7937693617371929132726196219321213032103297 box5188_3_gram4_run24_eq (run_from_eq row5188Orientation.signs 8 54 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b79376936173 box5188_3_gram4_run32_eq (run_from_eq row5188Orientation.signs 8 46 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621 box5188_3_gram4_run40_eq (run_from_eq row5188Orientation.signs 8 38 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b7937693 box5188_3_gram4_run48_eq (run_from_eq row5188Orientation.signs 8 30 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470 box5188_3_gram4_run56_eq (run_from_eq row5188Orientation.signs 8 22 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b396429361737143 box5188_3_gram4_run64_eq (run_from_eq row5188Orientation.signs 8 14 0x7460764064b940b9b476b076b094b79376939673906390436043439270314031962176216421932143214230 box5188_3_gram4_run72_eq (run_from_eq row5188Orientation.signs 8 6 0x7460764064b940b9b476b076b094b793769396739063904360434392 box5188_3_gram4_run80_eq (box5188_3_gram4_run88_eq)))))))))))

def box5188_3_gram4 : Tree 12 := .close 94 0x7460764064b940b9b476b076b094b793769396739063904360434392703140319621762164219321432142302130321064b93297b3964293617371437192913272614031962193214321b470647042702130421032103297b793769342936173b06371929132603272619621932121303210b3973297b793769361737192913272619621932121303210329776936173719291327261962193212130b397329776937293617371437192726164314031962193214397769391329631
private theorem box5188_3_gram4_checked : box5188_3_gram4.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box5188_3_gram4_run (by decide +kernel)

private def box5188_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram3_right.bind (run row5188Orientation.signs 5 0x21303297726172637693))).map Grid.toRows)
private def box5188_3_gram5_run0 : Option (Grid 12) := box5188_3_gram5_run0Rows.map Grid.ofRows
private theorem box5188_3_gram5_run0_eq : (box5188_3_gram3_right.bind (run row5188Orientation.signs 5 0x21303297726172637693)) = box5188_3_gram5_run0 := by decide +kernel

private theorem box5188_3_gram5_run : box5188_3_gram3_right.bind (run row5188Orientation.signs 5 0x21303297726172637693) = box5188_3_gram5_run0 :=
  box5188_3_gram5_run0_eq

private def box5188_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram5_run0 0 0 2 3 (79583916167254) false).map Grid.toRows)
private def box5188_3_gram5_left : Option (Grid 12) := box5188_3_gram5_leftRows.map Grid.ofRows
private theorem box5188_3_gram5_left_eq : splitChild? row5188Orientation.signs box5188_3_gram5_run0 0 0 2 3 (79583916167254) false = box5188_3_gram5_left := by decide +kernel

private def box5188_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram5_run0 0 0 2 3 (79583916167254) true).map Grid.toRows)
private def box5188_3_gram5_right : Option (Grid 12) := box5188_3_gram5_rightRows.map Grid.ofRows
private theorem box5188_3_gram5_right_eq : splitChild? row5188Orientation.signs box5188_3_gram5_run0 0 0 2 3 (79583916167254) true = box5188_3_gram5_right := by decide +kernel

private def box5188_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram5_left.bind (run row5188Orientation.signs 8 0x615251325320539750635362752165215120539775925192506261326032213032977293))).map Grid.toRows)
private def box5188_3_gram6_run0 : Option (Grid 12) := box5188_3_gram6_run0Rows.map Grid.ofRows
private theorem box5188_3_gram6_run0_eq : (box5188_3_gram5_left.bind (run row5188Orientation.signs 8 0x615251325320539750635362752165215120539775925192506261326032213032977293)) = box5188_3_gram6_run0 := by decide +kernel

private def box5188_3_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram6_run0.bind (run row5188Orientation.signs 8 0x6152513253205397506353627521652151205397))).map Grid.toRows)
private def box5188_3_gram6_run8 : Option (Grid 12) := box5188_3_gram6_run8Rows.map Grid.ofRows
private theorem box5188_3_gram6_run8_eq : (box5188_3_gram6_run0.bind (run row5188Orientation.signs 8 0x6152513253205397506353627521652151205397)) = box5188_3_gram6_run8 := by decide +kernel

private def box5188_3_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram6_run8.bind (run row5188Orientation.signs 2 0x61525132))).map Grid.toRows)
private def box5188_3_gram6_run16 : Option (Grid 12) := box5188_3_gram6_run16Rows.map Grid.ofRows
private theorem box5188_3_gram6_run16_eq : (box5188_3_gram6_run8.bind (run row5188Orientation.signs 2 0x61525132)) = box5188_3_gram6_run16 := by decide +kernel

private theorem box5188_3_gram6_run : box5188_3_gram5_left.bind (run row5188Orientation.signs 18 0x615251325320539750635362752165215120539775925192506261326032213032977293) = box5188_3_gram6_run16 :=
  run_from_eq row5188Orientation.signs 8 10 0x615251325320539750635362752165215120539775925192506261326032213032977293 box5188_3_gram6_run0_eq (run_from_eq row5188Orientation.signs 8 2 0x6152513253205397506353627521652151205397 box5188_3_gram6_run8_eq (box5188_3_gram6_run16_eq))

def box5188_3_gram6 : Tree 12 := .close 18 0x615251325320539750635362752165215120539775925192506261326032213032977293
private theorem box5188_3_gram6_checked : box5188_3_gram6.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box5188_3_gram6_run (by decide +kernel)

private def box5188_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram5_right.bind (run row5188Orientation.signs 8 0x31626152513253975362752165212130512032107293714375927192519250629132603243212130421032107293429321303210))).map Grid.toRows)
private def box5188_3_gram7_run0 : Option (Grid 12) := box5188_3_gram7_run0Rows.map Grid.ofRows
private theorem box5188_3_gram7_run0_eq : (box5188_3_gram5_right.bind (run row5188Orientation.signs 8 0x31626152513253975362752165212130512032107293714375927192519250629132603243212130421032107293429321303210)) = box5188_3_gram7_run0 := by decide +kernel

private def box5188_3_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram7_run0.bind (run row5188Orientation.signs 8 0x316261525132539753627521652121305120321072937143759271925192506291326032))).map Grid.toRows)
private def box5188_3_gram7_run8 : Option (Grid 12) := box5188_3_gram7_run8Rows.map Grid.ofRows
private theorem box5188_3_gram7_run8_eq : (box5188_3_gram7_run0.bind (run row5188Orientation.signs 8 0x316261525132539753627521652121305120321072937143759271925192506291326032)) = box5188_3_gram7_run8 := by decide +kernel

private def box5188_3_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram7_run8.bind (run row5188Orientation.signs 8 0x3162615251325397536275216521213051203210))).map Grid.toRows)
private def box5188_3_gram7_run16 : Option (Grid 12) := box5188_3_gram7_run16Rows.map Grid.ofRows
private theorem box5188_3_gram7_run16_eq : (box5188_3_gram7_run8.bind (run row5188Orientation.signs 8 0x3162615251325397536275216521213051203210)) = box5188_3_gram7_run16 := by decide +kernel

private def box5188_3_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram7_run16.bind (run row5188Orientation.signs 2 0x31626152))).map Grid.toRows)
private def box5188_3_gram7_run24 : Option (Grid 12) := box5188_3_gram7_run24Rows.map Grid.ofRows
private theorem box5188_3_gram7_run24_eq : (box5188_3_gram7_run16.bind (run row5188Orientation.signs 2 0x31626152)) = box5188_3_gram7_run24 := by decide +kernel

private theorem box5188_3_gram7_run : box5188_3_gram5_right.bind (run row5188Orientation.signs 26 0x31626152513253975362752165212130512032107293714375927192519250629132603243212130421032107293429321303210) = box5188_3_gram7_run24 :=
  run_from_eq row5188Orientation.signs 8 18 0x31626152513253975362752165212130512032107293714375927192519250629132603243212130421032107293429321303210 box5188_3_gram7_run0_eq (run_from_eq row5188Orientation.signs 8 10 0x316261525132539753627521652121305120321072937143759271925192506291326032 box5188_3_gram7_run8_eq (run_from_eq row5188Orientation.signs 8 2 0x3162615251325397536275216521213051203210 box5188_3_gram7_run16_eq (box5188_3_gram7_run24_eq)))

def box5188_3_gram7 : Tree 12 := .close 26 0x31626152513253975362752165212130512032107293714375927192519250629132603243212130421032107293429321303210
private theorem box5188_3_gram7_checked : box5188_3_gram7.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box5188_3_gram7_run (by decide +kernel)

def box5188_3_gram5 : Tree 12 := .split 5 0x21303297726172637693 2 3 (79583916167254) box5188_3_gram6 box5188_3_gram7
private theorem box5188_3_gram5_checked : box5188_3_gram5.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box5188_3_gram5_run box5188_3_gram5_left_eq box5188_3_gram5_right_eq box5188_3_gram6_checked box5188_3_gram7_checked

def box5188_3_gram3 : Tree 12 := .split 3 0x932172959132 3 9 (-153248529778357) box5188_3_gram4 box5188_3_gram5
private theorem box5188_3_gram3_checked : box5188_3_gram3.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box5188_3_gram3_run box5188_3_gram3_left_eq box5188_3_gram3_right_eq box5188_3_gram4_checked box5188_3_gram5_checked

private def box5188_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram2_right.bind (run row5188Orientation.signs 6 0x421096217295429591329321))).map Grid.toRows)
private def box5188_3_gram8_run0 : Option (Grid 12) := box5188_3_gram8_run0Rows.map Grid.ofRows
private theorem box5188_3_gram8_run0_eq : (box5188_3_gram2_right.bind (run row5188Orientation.signs 6 0x421096217295429591329321)) = box5188_3_gram8_run0 := by decide +kernel

private theorem box5188_3_gram8_run : box5188_3_gram2_right.bind (run row5188Orientation.signs 6 0x421096217295429591329321) = box5188_3_gram8_run0 :=
  box5188_3_gram8_run0_eq

private def box5188_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram8_run0 0 0 3 9 (-148943538750452) false).map Grid.toRows)
private def box5188_3_gram8_left : Option (Grid 12) := box5188_3_gram8_leftRows.map Grid.ofRows
private theorem box5188_3_gram8_left_eq : splitChild? row5188Orientation.signs box5188_3_gram8_run0 0 0 3 9 (-148943538750452) false = box5188_3_gram8_left := by decide +kernel

private def box5188_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram8_run0 0 0 3 9 (-148943538750452) true).map Grid.toRows)
private def box5188_3_gram8_right : Option (Grid 12) := box5188_3_gram8_rightRows.map Grid.ofRows
private theorem box5188_3_gram8_right_eq : splitChild? row5188Orientation.signs box5188_3_gram8_run0 0 0 3 9 (-148943538750452) true = box5188_3_gram8_right := by decide +kernel

private def box5188_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram8_left.bind (run row5188Orientation.signs 8 0x3210329721767295769393217540213032976173509272614031962143977693906391329631))).map Grid.toRows)
private def box5188_3_gram9_run0 : Option (Grid 12) := box5188_3_gram9_run0Rows.map Grid.ofRows
private theorem box5188_3_gram9_run0_eq : (box5188_3_gram8_left.bind (run row5188Orientation.signs 8 0x3210329721767295769393217540213032976173509272614031962143977693906391329631)) = box5188_3_gram9_run0 := by decide +kernel

private def box5188_3_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram9_run0.bind (run row5188Orientation.signs 8 0x32103297217672957693932175402130329761735092))).map Grid.toRows)
private def box5188_3_gram9_run8 : Option (Grid 12) := box5188_3_gram9_run8Rows.map Grid.ofRows
private theorem box5188_3_gram9_run8_eq : (box5188_3_gram9_run0.bind (run row5188Orientation.signs 8 0x32103297217672957693932175402130329761735092)) = box5188_3_gram9_run8 := by decide +kernel

private def box5188_3_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram9_run8.bind (run row5188Orientation.signs 3 0x321032972176))).map Grid.toRows)
private def box5188_3_gram9_run16 : Option (Grid 12) := box5188_3_gram9_run16Rows.map Grid.ofRows
private theorem box5188_3_gram9_run16_eq : (box5188_3_gram9_run8.bind (run row5188Orientation.signs 3 0x321032972176)) = box5188_3_gram9_run16 := by decide +kernel

private theorem box5188_3_gram9_run : box5188_3_gram8_left.bind (run row5188Orientation.signs 19 0x3210329721767295769393217540213032976173509272614031962143977693906391329631) = box5188_3_gram9_run16 :=
  run_from_eq row5188Orientation.signs 8 11 0x3210329721767295769393217540213032976173509272614031962143977693906391329631 box5188_3_gram9_run0_eq (run_from_eq row5188Orientation.signs 8 3 0x32103297217672957693932175402130329761735092 box5188_3_gram9_run8_eq (box5188_3_gram9_run16_eq))

def box5188_3_gram9 : Tree 12 := .close 19 0x3210329721767295769393217540213032976173509272614031962143977693906391329631
private theorem box5188_3_gram9_checked : box5188_3_gram9.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box5188_3_gram9_run (by decide +kernel)

private def box5188_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram8_right.bind (run row5188Orientation.signs 8 0x729575439243724354925362652143214230213032103297429372614031432142702130512042103210329776937293429340319621432121303297519350927261539776939063))).map Grid.toRows)
private def box5188_3_gram10_run0 : Option (Grid 12) := box5188_3_gram10_run0Rows.map Grid.ofRows
private theorem box5188_3_gram10_run0_eq : (box5188_3_gram8_right.bind (run row5188Orientation.signs 8 0x729575439243724354925362652143214230213032103297429372614031432142702130512042103210329776937293429340319621432121303297519350927261539776939063)) = box5188_3_gram10_run0 := by decide +kernel

private def box5188_3_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram10_run0.bind (run row5188Orientation.signs 8 0x7295754392437243549253626521432142302130321032974293726140314321427021305120421032103297769372934293403196214321))).map Grid.toRows)
private def box5188_3_gram10_run8 : Option (Grid 12) := box5188_3_gram10_run8Rows.map Grid.ofRows
private theorem box5188_3_gram10_run8_eq : (box5188_3_gram10_run0.bind (run row5188Orientation.signs 8 0x7295754392437243549253626521432142302130321032974293726140314321427021305120421032103297769372934293403196214321)) = box5188_3_gram10_run8 := by decide +kernel

private def box5188_3_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram10_run8.bind (run row5188Orientation.signs 8 0x72957543924372435492536265214321423021303210329742937261403143214270213051204210))).map Grid.toRows)
private def box5188_3_gram10_run16 : Option (Grid 12) := box5188_3_gram10_run16Rows.map Grid.ofRows
private theorem box5188_3_gram10_run16_eq : (box5188_3_gram10_run8.bind (run row5188Orientation.signs 8 0x72957543924372435492536265214321423021303210329742937261403143214270213051204210)) = box5188_3_gram10_run16 := by decide +kernel

private def box5188_3_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram10_run16.bind (run row5188Orientation.signs 8 0x729575439243724354925362652143214230213032103297))).map Grid.toRows)
private def box5188_3_gram10_run24 : Option (Grid 12) := box5188_3_gram10_run24Rows.map Grid.ofRows
private theorem box5188_3_gram10_run24_eq : (box5188_3_gram10_run16.bind (run row5188Orientation.signs 8 0x729575439243724354925362652143214230213032103297)) = box5188_3_gram10_run24 := by decide +kernel

private def box5188_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram10_run24.bind (run row5188Orientation.signs 4 0x7295754392437243))).map Grid.toRows)
private def box5188_3_gram10_run32 : Option (Grid 12) := box5188_3_gram10_run32Rows.map Grid.ofRows
private theorem box5188_3_gram10_run32_eq : (box5188_3_gram10_run24.bind (run row5188Orientation.signs 4 0x7295754392437243)) = box5188_3_gram10_run32 := by decide +kernel

private theorem box5188_3_gram10_run : box5188_3_gram8_right.bind (run row5188Orientation.signs 36 0x729575439243724354925362652143214230213032103297429372614031432142702130512042103210329776937293429340319621432121303297519350927261539776939063) = box5188_3_gram10_run32 :=
  run_from_eq row5188Orientation.signs 8 28 0x729575439243724354925362652143214230213032103297429372614031432142702130512042103210329776937293429340319621432121303297519350927261539776939063 box5188_3_gram10_run0_eq (run_from_eq row5188Orientation.signs 8 20 0x7295754392437243549253626521432142302130321032974293726140314321427021305120421032103297769372934293403196214321 box5188_3_gram10_run8_eq (run_from_eq row5188Orientation.signs 8 12 0x72957543924372435492536265214321423021303210329742937261403143214270213051204210 box5188_3_gram10_run16_eq (run_from_eq row5188Orientation.signs 8 4 0x729575439243724354925362652143214230213032103297 box5188_3_gram10_run24_eq (box5188_3_gram10_run32_eq))))

def box5188_3_gram10 : Tree 12 := .close 36 0x729575439243724354925362652143214230213032103297429372614031432142702130512042103210329776937293429340319621432121303297519350927261539776939063
private theorem box5188_3_gram10_checked : box5188_3_gram10.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box5188_3_gram10_run (by decide +kernel)

def box5188_3_gram8 : Tree 12 := .split 6 0x421096217295429591329321 3 9 (-148943538750452) box5188_3_gram9 box5188_3_gram10
private theorem box5188_3_gram8_checked : box5188_3_gram8.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box5188_3_gram8_run box5188_3_gram8_left_eq box5188_3_gram8_right_eq box5188_3_gram9_checked box5188_3_gram10_checked

def box5188_3_gram2 : Tree 12 := .split 0 0x0 2 9 (63937605559042) box5188_3_gram3 box5188_3_gram8
private theorem box5188_3_gram2_checked : box5188_3_gram2.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box5188_3_gram2_run box5188_3_gram2_left_eq box5188_3_gram2_right_eq box5188_3_gram3_checked box5188_3_gram8_checked

private theorem box5188_3_gram11_run : box5188_3_gram1_right.bind (run row5188Orientation.signs 0 0x0) = box5188_3_gram1_right :=
  run_from_zero row5188Orientation.signs 0 box5188_3_gram1_right

private def box5188_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram1_right 0 0 2 9 (63937605559042) false).map Grid.toRows)
private def box5188_3_gram11_left : Option (Grid 12) := box5188_3_gram11_leftRows.map Grid.ofRows
private theorem box5188_3_gram11_left_eq : splitChild? row5188Orientation.signs box5188_3_gram1_right 0 0 2 9 (63937605559042) false = box5188_3_gram11_left := by decide +kernel

private def box5188_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram1_right 0 0 2 9 (63937605559042) true).map Grid.toRows)
private def box5188_3_gram11_right : Option (Grid 12) := box5188_3_gram11_rightRows.map Grid.ofRows
private theorem box5188_3_gram11_right_eq : splitChild? row5188Orientation.signs box5188_3_gram1_right 0 0 2 9 (63937605559042) true = box5188_3_gram11_right := by decide +kernel

private def box5188_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram11_left.bind (run row5188Orientation.signs 1 0x7295))).map Grid.toRows)
private def box5188_3_gram12_run0 : Option (Grid 12) := box5188_3_gram12_run0Rows.map Grid.ofRows
private theorem box5188_3_gram12_run0_eq : (box5188_3_gram11_left.bind (run row5188Orientation.signs 1 0x7295)) = box5188_3_gram12_run0 := by decide +kernel

private theorem box5188_3_gram12_run : box5188_3_gram11_left.bind (run row5188Orientation.signs 1 0x7295) = box5188_3_gram12_run0 :=
  box5188_3_gram12_run0_eq

private def box5188_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram12_run0 0 0 3 9 (-63343137652270) false).map Grid.toRows)
private def box5188_3_gram12_left : Option (Grid 12) := box5188_3_gram12_leftRows.map Grid.ofRows
private theorem box5188_3_gram12_left_eq : splitChild? row5188Orientation.signs box5188_3_gram12_run0 0 0 3 9 (-63343137652270) false = box5188_3_gram12_left := by decide +kernel

private def box5188_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram12_run0 0 0 3 9 (-63343137652270) true).map Grid.toRows)
private def box5188_3_gram12_right : Option (Grid 12) := box5188_3_gram12_rightRows.map Grid.ofRows
private theorem box5188_3_gram12_right_eq : splitChild? row5188Orientation.signs box5188_3_gram12_run0 0 0 3 9 (-63343137652270) true = box5188_3_gram12_right := by decide +kernel

private theorem box5188_3_gram13_run : box5188_3_gram12_left.bind (run row5188Orientation.signs 0 0x0) = box5188_3_gram12_left :=
  run_from_zero row5188Orientation.signs 0 box5188_3_gram12_left

private def box5188_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram12_left 0 0 2 3 (78904284241806) false).map Grid.toRows)
private def box5188_3_gram13_left : Option (Grid 12) := box5188_3_gram13_leftRows.map Grid.ofRows
private theorem box5188_3_gram13_left_eq : splitChild? row5188Orientation.signs box5188_3_gram12_left 0 0 2 3 (78904284241806) false = box5188_3_gram13_left := by decide +kernel

private def box5188_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram12_left 0 0 2 3 (78904284241806) true).map Grid.toRows)
private def box5188_3_gram13_right : Option (Grid 12) := box5188_3_gram13_rightRows.map Grid.ofRows
private theorem box5188_3_gram13_right_eq : splitChild? row5188Orientation.signs box5188_3_gram12_left 0 0 2 3 (78904284241806) true = box5188_3_gram13_right := by decide +kernel

private def box5188_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram13_left.bind (run row5188Orientation.signs 8 0x536251205062652121305120906351925062963291326032326172302130))).map Grid.toRows)
private def box5188_3_gram14_run0 : Option (Grid 12) := box5188_3_gram14_run0Rows.map Grid.ofRows
private theorem box5188_3_gram14_run0_eq : (box5188_3_gram13_left.bind (run row5188Orientation.signs 8 0x536251205062652121305120906351925062963291326032326172302130)) = box5188_3_gram14_run0 := by decide +kernel

private def box5188_3_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram14_run0.bind (run row5188Orientation.signs 7 0x5362512050626521213051209063))).map Grid.toRows)
private def box5188_3_gram14_run8 : Option (Grid 12) := box5188_3_gram14_run8Rows.map Grid.ofRows
private theorem box5188_3_gram14_run8_eq : (box5188_3_gram14_run0.bind (run row5188Orientation.signs 7 0x5362512050626521213051209063)) = box5188_3_gram14_run8 := by decide +kernel

private theorem box5188_3_gram14_run : box5188_3_gram13_left.bind (run row5188Orientation.signs 15 0x536251205062652121305120906351925062963291326032326172302130) = box5188_3_gram14_run8 :=
  run_from_eq row5188Orientation.signs 8 7 0x536251205062652121305120906351925062963291326032326172302130 box5188_3_gram14_run0_eq (box5188_3_gram14_run8_eq)

private def box5188_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram14_run8 0 0 2 9 (40382935357842) false).map Grid.toRows)
private def box5188_3_gram14_left : Option (Grid 12) := box5188_3_gram14_leftRows.map Grid.ofRows
private theorem box5188_3_gram14_left_eq : splitChild? row5188Orientation.signs box5188_3_gram14_run8 0 0 2 9 (40382935357842) false = box5188_3_gram14_left := by decide +kernel

private def box5188_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram14_run8 0 0 2 9 (40382935357842) true).map Grid.toRows)
private def box5188_3_gram14_right : Option (Grid 12) := box5188_3_gram14_rightRows.map Grid.ofRows
private theorem box5188_3_gram14_right_eq : splitChild? row5188Orientation.signs box5188_3_gram14_run8 0 0 2 9 (40382935357842) true = box5188_3_gram14_right := by decide +kernel

private def box5188_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram14_left.bind (run row5188Orientation.signs 8 0x60526530539750627521652172957293519250929032))).map Grid.toRows)
private def box5188_3_gram15_run0 : Option (Grid 12) := box5188_3_gram15_run0Rows.map Grid.ofRows
private theorem box5188_3_gram15_run0_eq : (box5188_3_gram14_left.bind (run row5188Orientation.signs 8 0x60526530539750627521652172957293519250929032)) = box5188_3_gram15_run0 := by decide +kernel

private def box5188_3_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram15_run0.bind (run row5188Orientation.signs 3 0x605265305397))).map Grid.toRows)
private def box5188_3_gram15_run8 : Option (Grid 12) := box5188_3_gram15_run8Rows.map Grid.ofRows
private theorem box5188_3_gram15_run8_eq : (box5188_3_gram15_run0.bind (run row5188Orientation.signs 3 0x605265305397)) = box5188_3_gram15_run8 := by decide +kernel

private theorem box5188_3_gram15_run : box5188_3_gram14_left.bind (run row5188Orientation.signs 11 0x60526530539750627521652172957293519250929032) = box5188_3_gram15_run8 :=
  run_from_eq row5188Orientation.signs 8 3 0x60526530539750627521652172957293519250929032 box5188_3_gram15_run0_eq (box5188_3_gram15_run8_eq)

def box5188_3_gram15 : Tree 12 := .close 11 0x60526530539750627521652172957293519250929032
private theorem box5188_3_gram15_checked : box5188_3_gram15.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box5188_3_gram15_run (by decide +kernel)

private def box5188_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram14_right.bind (run row5188Orientation.signs 8 0xb165b194b45354925192b152615291325132427165214321427021305397329772955192713240317521432142907295429551635392519291329032))).map Grid.toRows)
private def box5188_3_gram16_run0 : Option (Grid 12) := box5188_3_gram16_run0Rows.map Grid.ofRows
private theorem box5188_3_gram16_run0_eq : (box5188_3_gram14_right.bind (run row5188Orientation.signs 8 0xb165b194b45354925192b152615291325132427165214321427021305397329772955192713240317521432142907295429551635392519291329032)) = box5188_3_gram16_run0 := by decide +kernel

private def box5188_3_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram16_run0.bind (run row5188Orientation.signs 8 0xb165b194b45354925192b1526152913251324271652143214270213053973297729551927132403175214321))).map Grid.toRows)
private def box5188_3_gram16_run8 : Option (Grid 12) := box5188_3_gram16_run8Rows.map Grid.ofRows
private theorem box5188_3_gram16_run8_eq : (box5188_3_gram16_run0.bind (run row5188Orientation.signs 8 0xb165b194b45354925192b1526152913251324271652143214270213053973297729551927132403175214321)) = box5188_3_gram16_run8 := by decide +kernel

private def box5188_3_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram16_run8.bind (run row5188Orientation.signs 8 0xb165b194b45354925192b15261529132513242716521432142702130))).map Grid.toRows)
private def box5188_3_gram16_run16 : Option (Grid 12) := box5188_3_gram16_run16Rows.map Grid.ofRows
private theorem box5188_3_gram16_run16_eq : (box5188_3_gram16_run8.bind (run row5188Orientation.signs 8 0xb165b194b45354925192b15261529132513242716521432142702130)) = box5188_3_gram16_run16 := by decide +kernel

private def box5188_3_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram16_run16.bind (run row5188Orientation.signs 6 0xb165b194b45354925192b152))).map Grid.toRows)
private def box5188_3_gram16_run24 : Option (Grid 12) := box5188_3_gram16_run24Rows.map Grid.ofRows
private theorem box5188_3_gram16_run24_eq : (box5188_3_gram16_run16.bind (run row5188Orientation.signs 6 0xb165b194b45354925192b152)) = box5188_3_gram16_run24 := by decide +kernel

private theorem box5188_3_gram16_run : box5188_3_gram14_right.bind (run row5188Orientation.signs 30 0xb165b194b45354925192b152615291325132427165214321427021305397329772955192713240317521432142907295429551635392519291329032) = box5188_3_gram16_run24 :=
  run_from_eq row5188Orientation.signs 8 22 0xb165b194b45354925192b152615291325132427165214321427021305397329772955192713240317521432142907295429551635392519291329032 box5188_3_gram16_run0_eq (run_from_eq row5188Orientation.signs 8 14 0xb165b194b45354925192b1526152913251324271652143214270213053973297729551927132403175214321 box5188_3_gram16_run8_eq (run_from_eq row5188Orientation.signs 8 6 0xb165b194b45354925192b15261529132513242716521432142702130 box5188_3_gram16_run16_eq (box5188_3_gram16_run24_eq)))

def box5188_3_gram16 : Tree 12 := .close 30 0xb165b194b45354925192b152615291325132427165214321427021305397329772955192713240317521432142907295429551635392519291329032
private theorem box5188_3_gram16_checked : box5188_3_gram16.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box5188_3_gram16_run (by decide +kernel)

def box5188_3_gram14 : Tree 12 := .split 15 0x536251205062652121305120906351925062963291326032326172302130 2 9 (40382935357842) box5188_3_gram15 box5188_3_gram16
private theorem box5188_3_gram14_checked : box5188_3_gram14.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box5188_3_gram14_run box5188_3_gram14_left_eq box5188_3_gram14_right_eq box5188_3_gram15_checked box5188_3_gram16_checked

private def box5188_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram13_right.bind (run row5188Orientation.signs 8 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b15251329032752151205397b365b2935362506260327521512032105397b3657263906353627621752165212130512032105397b26572635192506291326132603276216521213051203210213032105192506291322130))).map Grid.toRows)
private def box5188_3_gram17_run0 : Option (Grid 12) := box5188_3_gram17_run0Rows.map Grid.ofRows
private theorem box5188_3_gram17_run0_eq : (box5188_3_gram13_right.bind (run row5188Orientation.signs 8 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b15251329032752151205397b365b2935362506260327521512032105397b3657263906353627621752165212130512032105397b26572635192506291326132603276216521213051203210213032105192506291322130)) = box5188_3_gram17_run0 := by decide +kernel

private def box5188_3_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram17_run0.bind (run row5188Orientation.signs 8 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b15251329032752151205397b365b2935362506260327521512032105397b3657263906353627621752165212130512032105397b265726351925062913261326032762165212130))).map Grid.toRows)
private def box5188_3_gram17_run8 : Option (Grid 12) := box5188_3_gram17_run8Rows.map Grid.ofRows
private theorem box5188_3_gram17_run8_eq : (box5188_3_gram17_run0.bind (run row5188Orientation.signs 8 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b15251329032752151205397b365b2935362506260327521512032105397b3657263906353627621752165212130512032105397b265726351925062913261326032762165212130)) = box5188_3_gram17_run8 := by decide +kernel

private def box5188_3_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram17_run8.bind (run row5188Orientation.signs 8 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b15251329032752151205397b365b2935362506260327521512032105397b3657263906353627621752165212130512032105397b2657263))).map Grid.toRows)
private def box5188_3_gram17_run16 : Option (Grid 12) := box5188_3_gram17_run16Rows.map Grid.ofRows
private theorem box5188_3_gram17_run16_eq : (box5188_3_gram17_run8.bind (run row5188Orientation.signs 8 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b15251329032752151205397b365b2935362506260327521512032105397b3657263906353627621752165212130512032105397b2657263)) = box5188_3_gram17_run16 := by decide +kernel

private def box5188_3_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram17_run16.bind (run row5188Orientation.signs 8 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b15251329032752151205397b365b2935362506260327521512032105397b3657263906353627621))).map Grid.toRows)
private def box5188_3_gram17_run24 : Option (Grid 12) := box5188_3_gram17_run24Rows.map Grid.ofRows
private theorem box5188_3_gram17_run24_eq : (box5188_3_gram17_run16.bind (run row5188Orientation.signs 8 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b15251329032752151205397b365b2935362506260327521512032105397b3657263906353627621)) = box5188_3_gram17_run24 := by decide +kernel

private def box5188_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram17_run24.bind (run row5188Orientation.signs 8 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b15251329032752151205397b365b2935362506260327521))).map Grid.toRows)
private def box5188_3_gram17_run32 : Option (Grid 12) := box5188_3_gram17_run32Rows.map Grid.ofRows
private theorem box5188_3_gram17_run32_eq : (box5188_3_gram17_run24.bind (run row5188Orientation.signs 8 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b15251329032752151205397b365b2935362506260327521)) = box5188_3_gram17_run32 := by decide +kernel

private def box5188_3_gram17_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram17_run32.bind (run row5188Orientation.signs 8 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b152513290327521))).map Grid.toRows)
private def box5188_3_gram17_run40 : Option (Grid 12) := box5188_3_gram17_run40Rows.map Grid.ofRows
private theorem box5188_3_gram17_run40_eq : (box5188_3_gram17_run32.bind (run row5188Orientation.signs 8 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b152513290327521)) = box5188_3_gram17_run40 := by decide +kernel

private def box5188_3_gram17_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram17_run40.bind (run row5188Orientation.signs 8 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194))).map Grid.toRows)
private def box5188_3_gram17_run48 : Option (Grid 12) := box5188_3_gram17_run48Rows.map Grid.ofRows
private theorem box5188_3_gram17_run48_eq : (box5188_3_gram17_run40.bind (run row5188Orientation.signs 8 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194)) = box5188_3_gram17_run48 := by decide +kernel

private def box5188_3_gram17_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram17_run48.bind (run row5188Orientation.signs 8 0x952151b991b651b661b5b165b194b162b15291326132))).map Grid.toRows)
private def box5188_3_gram17_run56 : Option (Grid 12) := box5188_3_gram17_run56Rows.map Grid.ofRows
private theorem box5188_3_gram17_run56_eq : (box5188_3_gram17_run48.bind (run row5188Orientation.signs 8 0x952151b991b651b661b5b165b194b162b15291326132)) = box5188_3_gram17_run56 := by decide +kernel

private def box5188_3_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram17_run56.bind (run row5188Orientation.signs 3 0x952151b991b6))).map Grid.toRows)
private def box5188_3_gram17_run64 : Option (Grid 12) := box5188_3_gram17_run64Rows.map Grid.ofRows
private theorem box5188_3_gram17_run64_eq : (box5188_3_gram17_run56.bind (run row5188Orientation.signs 3 0x952151b991b6)) = box5188_3_gram17_run64 := by decide +kernel

private theorem box5188_3_gram17_run : box5188_3_gram13_right.bind (run row5188Orientation.signs 67 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b15251329032752151205397b365b2935362506260327521512032105397b3657263906353627621752165212130512032105397b26572635192506291326132603276216521213051203210213032105192506291322130) = box5188_3_gram17_run64 :=
  run_from_eq row5188Orientation.signs 8 59 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b15251329032752151205397b365b2935362506260327521512032105397b3657263906353627621752165212130512032105397b26572635192506291326132603276216521213051203210213032105192506291322130 box5188_3_gram17_run0_eq (run_from_eq row5188Orientation.signs 8 51 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b15251329032752151205397b365b2935362506260327521512032105397b3657263906353627621752165212130512032105397b265726351925062913261326032762165212130 box5188_3_gram17_run8_eq (run_from_eq row5188Orientation.signs 8 43 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b15251329032752151205397b365b2935362506260327521512032105397b3657263906353627621752165212130512032105397b2657263 box5188_3_gram17_run16_eq (run_from_eq row5188Orientation.signs 8 35 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b15251329032752151205397b365b2935362506260327521512032105397b3657263906353627621 box5188_3_gram17_run24_eq (run_from_eq row5188Orientation.signs 8 27 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b15251329032752151205397b365b2935362506260327521 box5188_3_gram17_run32_eq (run_from_eq row5188Orientation.signs 8 19 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b152513290327521 box5188_3_gram17_run40_eq (run_from_eq row5188Orientation.signs 8 11 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194 box5188_3_gram17_run48_eq (run_from_eq row5188Orientation.signs 8 3 0x952151b991b651b661b5b165b194b162b15291326132 box5188_3_gram17_run56_eq (box5188_3_gram17_run64_eq))))))))

def box5188_3_gram17 : Tree 12 := .close 67 0x952151b991b651b661b5b165b194b162b152913261325132b26196216521b4705397b065b194b793b2935092b062b15251329032752151205397b365b2935362506260327521512032105397b3657263906353627621752165212130512032105397b26572635192506291326132603276216521213051203210213032105192506291322130
private theorem box5188_3_gram17_checked : box5188_3_gram17.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box5188_3_gram17_run (by decide +kernel)

def box5188_3_gram13 : Tree 12 := .split 0 0x0 2 3 (78904284241806) box5188_3_gram14 box5188_3_gram17
private theorem box5188_3_gram13_checked : box5188_3_gram13.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box5188_3_gram13_run box5188_3_gram13_left_eq box5188_3_gram13_right_eq box5188_3_gram14_checked box5188_3_gram17_checked

private def box5188_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram12_right.bind (run row5188Orientation.signs 2 0x53979073))).map Grid.toRows)
private def box5188_3_gram18_run0 : Option (Grid 12) := box5188_3_gram18_run0Rows.map Grid.ofRows
private theorem box5188_3_gram18_run0_eq : (box5188_3_gram12_right.bind (run row5188Orientation.signs 2 0x53979073)) = box5188_3_gram18_run0 := by decide +kernel

private theorem box5188_3_gram18_run : box5188_3_gram12_right.bind (run row5188Orientation.signs 2 0x53979073) = box5188_3_gram18_run0 :=
  box5188_3_gram18_run0_eq

private def box5188_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram18_run0 0 0 2 3 (78904284241806) false).map Grid.toRows)
private def box5188_3_gram18_left : Option (Grid 12) := box5188_3_gram18_leftRows.map Grid.ofRows
private theorem box5188_3_gram18_left_eq : splitChild? row5188Orientation.signs box5188_3_gram18_run0 0 0 2 3 (78904284241806) false = box5188_3_gram18_left := by decide +kernel

private def box5188_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram18_run0 0 0 2 3 (78904284241806) true).map Grid.toRows)
private def box5188_3_gram18_right : Option (Grid 12) := box5188_3_gram18_rightRows.map Grid.ofRows
private theorem box5188_3_gram18_right_eq : splitChild? row5188Orientation.signs box5188_3_gram18_run0 0 0 2 3 (78904284241806) true = box5188_3_gram18_right := by decide +kernel

private def box5188_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram18_left.bind (run row5188Orientation.signs 8 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065b793516350925362b0625062903260323261b251403165212130b365b265b165b19451635362b15243713261652161305120b487b265b7935062652121305120b3965194506296329132603232612130))).map Grid.toRows)
private def box5188_3_gram19_run0 : Option (Grid 12) := box5188_3_gram19_run0Rows.map Grid.ofRows
private theorem box5188_3_gram19_run0_eq : (box5188_3_gram18_left.bind (run row5188Orientation.signs 8 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065b793516350925362b0625062903260323261b251403165212130b365b265b165b19451635362b15243713261652161305120b487b265b7935062652121305120b3965194506296329132603232612130)) = box5188_3_gram19_run0 := by decide +kernel

private def box5188_3_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram19_run0.bind (run row5188Orientation.signs 8 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065b793516350925362b0625062903260323261b251403165212130b365b265b165b19451635362b15243713261652161305120b487b265b7935062652121305120))).map Grid.toRows)
private def box5188_3_gram19_run8 : Option (Grid 12) := box5188_3_gram19_run8Rows.map Grid.ofRows
private theorem box5188_3_gram19_run8_eq : (box5188_3_gram19_run0.bind (run row5188Orientation.signs 8 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065b793516350925362b0625062903260323261b251403165212130b365b265b165b19451635362b15243713261652161305120b487b265b7935062652121305120)) = box5188_3_gram19_run8 := by decide +kernel

private def box5188_3_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram19_run8.bind (run row5188Orientation.signs 8 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065b793516350925362b0625062903260323261b251403165212130b365b265b165b19451635362b1524371326165216130))).map Grid.toRows)
private def box5188_3_gram19_run16 : Option (Grid 12) := box5188_3_gram19_run16Rows.map Grid.ofRows
private theorem box5188_3_gram19_run16_eq : (box5188_3_gram19_run8.bind (run row5188Orientation.signs 8 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065b793516350925362b0625062903260323261b251403165212130b365b265b165b19451635362b1524371326165216130)) = box5188_3_gram19_run16 := by decide +kernel

private def box5188_3_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram19_run16.bind (run row5188Orientation.signs 8 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065b793516350925362b0625062903260323261b251403165212130b365b265b165))).map Grid.toRows)
private def box5188_3_gram19_run24 : Option (Grid 12) := box5188_3_gram19_run24Rows.map Grid.ofRows
private theorem box5188_3_gram19_run24_eq : (box5188_3_gram19_run16.bind (run row5188Orientation.signs 8 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065b793516350925362b0625062903260323261b251403165212130b365b265b165)) = box5188_3_gram19_run24 := by decide +kernel

private def box5188_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram19_run24.bind (run row5188Orientation.signs 8 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065b793516350925362b062506290326032))).map Grid.toRows)
private def box5188_3_gram19_run32 : Option (Grid 12) := box5188_3_gram19_run32Rows.map Grid.ofRows
private theorem box5188_3_gram19_run32_eq : (box5188_3_gram19_run24.bind (run row5188Orientation.signs 8 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065b793516350925362b062506290326032)) = box5188_3_gram19_run32 := by decide +kernel

private def box5188_3_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram19_run32.bind (run row5188Orientation.signs 8 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065))).map Grid.toRows)
private def box5188_3_gram19_run40 : Option (Grid 12) := box5188_3_gram19_run40Rows.map Grid.ofRows
private theorem box5188_3_gram19_run40_eq : (box5188_3_gram19_run32.bind (run row5188Orientation.signs 8 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065)) = box5188_3_gram19_run40 := by decide +kernel

private def box5188_3_gram19_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram19_run40.bind (run row5188Orientation.signs 8 0x615265b151b661b5b165b19451945163))).map Grid.toRows)
private def box5188_3_gram19_run48 : Option (Grid 12) := box5188_3_gram19_run48Rows.map Grid.ofRows
private theorem box5188_3_gram19_run48_eq : (box5188_3_gram19_run40.bind (run row5188Orientation.signs 8 0x615265b151b661b5b165b19451945163)) = box5188_3_gram19_run48 := by decide +kernel

private theorem box5188_3_gram19_run : box5188_3_gram18_left.bind (run row5188Orientation.signs 56 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065b793516350925362b0625062903260323261b251403165212130b365b265b165b19451635362b15243713261652161305120b487b265b7935062652121305120b3965194506296329132603232612130) = box5188_3_gram19_run48 :=
  run_from_eq row5188Orientation.signs 8 48 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065b793516350925362b0625062903260323261b251403165212130b365b265b165b19451635362b15243713261652161305120b487b265b7935062652121305120b3965194506296329132603232612130 box5188_3_gram19_run0_eq (run_from_eq row5188Orientation.signs 8 40 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065b793516350925362b0625062903260323261b251403165212130b365b265b165b19451635362b15243713261652161305120b487b265b7935062652121305120 box5188_3_gram19_run8_eq (run_from_eq row5188Orientation.signs 8 32 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065b793516350925362b0625062903260323261b251403165212130b365b265b165b19451635362b1524371326165216130 box5188_3_gram19_run16_eq (run_from_eq row5188Orientation.signs 8 24 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065b793516350925362b0625062903260323261b251403165212130b365b265b165 box5188_3_gram19_run24_eq (run_from_eq row5188Orientation.signs 8 16 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065b793516350925362b062506290326032 box5188_3_gram19_run32_eq (run_from_eq row5188Orientation.signs 8 8 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065 box5188_3_gram19_run40_eq (box5188_3_gram19_run48_eq))))))

def box5188_3_gram19 : Tree 12 := .close 56 0x615265b151b661b5b165b194519451635362913232616521b47061302130b065b793516350925362b0625062903260323261b251403165212130b365b265b165b19451635362b15243713261652161305120b487b265b7935062652121305120b3965194506296329132603232612130
private theorem box5188_3_gram19_checked : box5188_3_gram19.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box5188_3_gram19_run (by decide +kernel)

private def box5188_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram18_right.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210b365b26551947693b293536250629652913261326032437165215321213051203210b3655194719253625062b15291326132603265212130512032105194726350629132603221303210769396322130))).map Grid.toRows)
private def box5188_3_gram20_run0 : Option (Grid 12) := box5188_3_gram20_run0Rows.map Grid.ofRows
private theorem box5188_3_gram20_run0_eq : (box5188_3_gram18_right.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210b365b26551947693b293536250629652913261326032437165215321213051203210b3655194719253625062b15291326132603265212130512032105194726350629132603221303210769396322130)) = box5188_3_gram20_run0 := by decide +kernel

private def box5188_3_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram20_run0.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210b365b26551947693b293536250629652913261326032437165215321213051203210b3655194719253625062b152913261326032652121305120321051947263))).map Grid.toRows)
private def box5188_3_gram20_run8 : Option (Grid 12) := box5188_3_gram20_run8Rows.map Grid.ofRows
private theorem box5188_3_gram20_run8_eq : (box5188_3_gram20_run0.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210b365b26551947693b293536250629652913261326032437165215321213051203210b3655194719253625062b152913261326032652121305120321051947263)) = box5188_3_gram20_run8 := by decide +kernel

private def box5188_3_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram20_run8.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210b365b26551947693b293536250629652913261326032437165215321213051203210b3655194719253625062b1529132))).map Grid.toRows)
private def box5188_3_gram20_run16 : Option (Grid 12) := box5188_3_gram20_run16Rows.map Grid.ofRows
private theorem box5188_3_gram20_run16_eq : (box5188_3_gram20_run8.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210b365b26551947693b293536250629652913261326032437165215321213051203210b3655194719253625062b1529132)) = box5188_3_gram20_run16 := by decide +kernel

private def box5188_3_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram20_run16.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210b365b26551947693b29353625062965291326132603243716521532121305120))).map Grid.toRows)
private def box5188_3_gram20_run24 : Option (Grid 12) := box5188_3_gram20_run24Rows.map Grid.ofRows
private theorem box5188_3_gram20_run24_eq : (box5188_3_gram20_run16.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210b365b26551947693b29353625062965291326132603243716521532121305120)) = box5188_3_gram20_run24 := by decide +kernel

private def box5188_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram20_run24.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210b365b26551947693b293536250629652))).map Grid.toRows)
private def box5188_3_gram20_run32 : Option (Grid 12) := box5188_3_gram20_run32Rows.map Grid.ofRows
private theorem box5188_3_gram20_run32_eq : (box5188_3_gram20_run24.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210b365b26551947693b293536250629652)) = box5188_3_gram20_run32 := by decide +kernel

private def box5188_3_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram20_run32.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210))).map Grid.toRows)
private def box5188_3_gram20_run40 : Option (Grid 12) := box5188_3_gram20_run40Rows.map Grid.ofRows
private theorem box5188_3_gram20_run40_eq : (box5188_3_gram20_run32.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210)) = box5188_3_gram20_run40 := by decide +kernel

private def box5188_3_gram20_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram20_run40.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b06250629132))).map Grid.toRows)
private def box5188_3_gram20_run48 : Option (Grid 12) := box5188_3_gram20_run48Rows.map Grid.ofRows
private theorem box5188_3_gram20_run48_eq : (box5188_3_gram20_run40.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b06250629132)) = box5188_3_gram20_run48 := by decide +kernel

private def box5188_3_gram20_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram20_run48.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b194965353629652913265215321b470213051203210))).map Grid.toRows)
private def box5188_3_gram20_run56 : Option (Grid 12) := box5188_3_gram20_run56Rows.map Grid.ofRows
private theorem box5188_3_gram20_run56_eq : (box5188_3_gram20_run48.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b194965353629652913265215321b470213051203210)) = box5188_3_gram20_run56 := by decide +kernel

private def box5188_3_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram20_run56.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b19496535362))).map Grid.toRows)
private def box5188_3_gram20_run64 : Option (Grid 12) := box5188_3_gram20_run64Rows.map Grid.ofRows
private theorem box5188_3_gram20_run64_eq : (box5188_3_gram20_run56.bind (run row5188Orientation.signs 8 0x925191b651b661b5b165b19496535362)) = box5188_3_gram20_run64 := by decide +kernel

private theorem box5188_3_gram20_run : box5188_3_gram18_right.bind (run row5188Orientation.signs 72 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210b365b26551947693b293536250629652913261326032437165215321213051203210b3655194719253625062b15291326132603265212130512032105194726350629132603221303210769396322130) = box5188_3_gram20_run64 :=
  run_from_eq row5188Orientation.signs 8 64 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210b365b26551947693b293536250629652913261326032437165215321213051203210b3655194719253625062b15291326132603265212130512032105194726350629132603221303210769396322130 box5188_3_gram20_run0_eq (run_from_eq row5188Orientation.signs 8 56 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210b365b26551947693b293536250629652913261326032437165215321213051203210b3655194719253625062b152913261326032652121305120321051947263 box5188_3_gram20_run8_eq (run_from_eq row5188Orientation.signs 8 48 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210b365b26551947693b293536250629652913261326032437165215321213051203210b3655194719253625062b1529132 box5188_3_gram20_run16_eq (run_from_eq row5188Orientation.signs 8 40 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210b365b26551947693b29353625062965291326132603243716521532121305120 box5188_3_gram20_run24_eq (run_from_eq row5188Orientation.signs 8 32 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210b365b26551947693b293536250629652 box5188_3_gram20_run32_eq (run_from_eq row5188Orientation.signs 8 24 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210 box5188_3_gram20_run40_eq (run_from_eq row5188Orientation.signs 8 16 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b06250629132 box5188_3_gram20_run48_eq (run_from_eq row5188Orientation.signs 8 8 0x925191b651b661b5b165b194965353629652913265215321b470213051203210 box5188_3_gram20_run56_eq (box5188_3_gram20_run64_eq))))))))

def box5188_3_gram20 : Tree 12 := .close 72 0x925191b651b661b5b165b194965353629652913265215321b470213051203210b0655194b79370635092b0625062913261329032603240316521213051203210b365b26551947693b293536250629652913261326032437165215321213051203210b3655194719253625062b15291326132603265212130512032105194726350629132603221303210769396322130
private theorem box5188_3_gram20_checked : box5188_3_gram20.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box5188_3_gram20_run (by decide +kernel)

def box5188_3_gram18 : Tree 12 := .split 2 0x53979073 2 3 (78904284241806) box5188_3_gram19 box5188_3_gram20
private theorem box5188_3_gram18_checked : box5188_3_gram18.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box5188_3_gram18_run box5188_3_gram18_left_eq box5188_3_gram18_right_eq box5188_3_gram19_checked box5188_3_gram20_checked

def box5188_3_gram12 : Tree 12 := .split 1 0x7295 3 9 (-63343137652270) box5188_3_gram13 box5188_3_gram18
private theorem box5188_3_gram12_checked : box5188_3_gram12.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box5188_3_gram12_run box5188_3_gram12_left_eq box5188_3_gram12_right_eq box5188_3_gram13_checked box5188_3_gram18_checked

private def box5188_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram11_right.bind (run row5188Orientation.signs 6 0x421040314321421072954295))).map Grid.toRows)
private def box5188_3_gram21_run0 : Option (Grid 12) := box5188_3_gram21_run0Rows.map Grid.ofRows
private theorem box5188_3_gram21_run0_eq : (box5188_3_gram11_right.bind (run row5188Orientation.signs 6 0x421040314321421072954295)) = box5188_3_gram21_run0 := by decide +kernel

private theorem box5188_3_gram21_run : box5188_3_gram11_right.bind (run row5188Orientation.signs 6 0x421040314321421072954295) = box5188_3_gram21_run0 :=
  box5188_3_gram21_run0_eq

private def box5188_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram21_run0 0 0 3 9 (-63343137652270) false).map Grid.toRows)
private def box5188_3_gram21_left : Option (Grid 12) := box5188_3_gram21_leftRows.map Grid.ofRows
private theorem box5188_3_gram21_left_eq : splitChild? row5188Orientation.signs box5188_3_gram21_run0 0 0 3 9 (-63343137652270) false = box5188_3_gram21_left := by decide +kernel

private def box5188_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram21_run0 0 0 3 9 (-63343137652270) true).map Grid.toRows)
private def box5188_3_gram21_right : Option (Grid 12) := box5188_3_gram21_rightRows.map Grid.ofRows
private theorem box5188_3_gram21_right_eq : splitChild? row5188Orientation.signs box5188_3_gram21_run0 0 0 3 9 (-63343137652270) true = box5188_3_gram21_right := by decide +kernel

private theorem box5188_3_gram22_run : box5188_3_gram21_left.bind (run row5188Orientation.signs 0 0x0) = box5188_3_gram21_left :=
  run_from_zero row5188Orientation.signs 0 box5188_3_gram21_left

private def box5188_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram21_left 0 0 2 3 (78904284241806) false).map Grid.toRows)
private def box5188_3_gram22_left : Option (Grid 12) := box5188_3_gram22_leftRows.map Grid.ofRows
private theorem box5188_3_gram22_left_eq : splitChild? row5188Orientation.signs box5188_3_gram21_left 0 0 2 3 (78904284241806) false = box5188_3_gram22_left := by decide +kernel

private def box5188_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram21_left 0 0 2 3 (78904284241806) true).map Grid.toRows)
private def box5188_3_gram22_right : Option (Grid 12) := box5188_3_gram22_rightRows.map Grid.ofRows
private theorem box5188_3_gram22_right_eq : splitChild? row5188Orientation.signs box5188_3_gram21_left 0 0 2 3 (78904284241806) true = box5188_3_gram22_right := by decide +kernel

private def box5188_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram22_left.bind (run row5188Orientation.signs 8 0x329772957540724354925062432142704210216372436032403143217230))).map Grid.toRows)
private def box5188_3_gram23_run0 : Option (Grid 12) := box5188_3_gram23_run0Rows.map Grid.ofRows
private theorem box5188_3_gram23_run0_eq : (box5188_3_gram22_left.bind (run row5188Orientation.signs 8 0x329772957540724354925062432142704210216372436032403143217230)) = box5188_3_gram23_run0 := by decide +kernel

private def box5188_3_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram23_run0.bind (run row5188Orientation.signs 7 0x3297729575407243549250624321))).map Grid.toRows)
private def box5188_3_gram23_run8 : Option (Grid 12) := box5188_3_gram23_run8Rows.map Grid.ofRows
private theorem box5188_3_gram23_run8_eq : (box5188_3_gram23_run0.bind (run row5188Orientation.signs 7 0x3297729575407243549250624321)) = box5188_3_gram23_run8 := by decide +kernel

private theorem box5188_3_gram23_run : box5188_3_gram22_left.bind (run row5188Orientation.signs 15 0x329772957540724354925062432142704210216372436032403143217230) = box5188_3_gram23_run8 :=
  run_from_eq row5188Orientation.signs 8 7 0x329772957540724354925062432142704210216372436032403143217230 box5188_3_gram23_run0_eq (box5188_3_gram23_run8_eq)

def box5188_3_gram23 : Tree 12 := .close 15 0x329772957540724354925062432142704210216372436032403143217230
private theorem box5188_3_gram23_checked : box5188_3_gram23.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box5188_3_gram23_run (by decide +kernel)

private def box5188_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram22_right.bind (run row5188Orientation.signs 8 0x32977295724343217540423032105492506260324031432142302130421032104031432140212130))).map Grid.toRows)
private def box5188_3_gram24_run0 : Option (Grid 12) := box5188_3_gram24_run0Rows.map Grid.ofRows
private theorem box5188_3_gram24_run0_eq : (box5188_3_gram22_right.bind (run row5188Orientation.signs 8 0x32977295724343217540423032105492506260324031432142302130421032104031432140212130)) = box5188_3_gram24_run0 := by decide +kernel

private def box5188_3_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram24_run0.bind (run row5188Orientation.signs 8 0x329772957243432175404230321054925062603240314321))).map Grid.toRows)
private def box5188_3_gram24_run8 : Option (Grid 12) := box5188_3_gram24_run8Rows.map Grid.ofRows
private theorem box5188_3_gram24_run8_eq : (box5188_3_gram24_run0.bind (run row5188Orientation.signs 8 0x329772957243432175404230321054925062603240314321)) = box5188_3_gram24_run8 := by decide +kernel

private def box5188_3_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram24_run8.bind (run row5188Orientation.signs 4 0x3297729572434321))).map Grid.toRows)
private def box5188_3_gram24_run16 : Option (Grid 12) := box5188_3_gram24_run16Rows.map Grid.ofRows
private theorem box5188_3_gram24_run16_eq : (box5188_3_gram24_run8.bind (run row5188Orientation.signs 4 0x3297729572434321)) = box5188_3_gram24_run16 := by decide +kernel

private theorem box5188_3_gram24_run : box5188_3_gram22_right.bind (run row5188Orientation.signs 20 0x32977295724343217540423032105492506260324031432142302130421032104031432140212130) = box5188_3_gram24_run16 :=
  run_from_eq row5188Orientation.signs 8 12 0x32977295724343217540423032105492506260324031432142302130421032104031432140212130 box5188_3_gram24_run0_eq (run_from_eq row5188Orientation.signs 8 4 0x329772957243432175404230321054925062603240314321 box5188_3_gram24_run8_eq (box5188_3_gram24_run16_eq))

def box5188_3_gram24 : Tree 12 := .close 20 0x32977295724343217540423032105492506260324031432142302130421032104031432140212130
private theorem box5188_3_gram24_checked : box5188_3_gram24.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box5188_3_gram24_run (by decide +kernel)

def box5188_3_gram22 : Tree 12 := .split 0 0x0 2 3 (78904284241806) box5188_3_gram23 box5188_3_gram24
private theorem box5188_3_gram22_checked : box5188_3_gram22.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box5188_3_gram22_run box5188_3_gram22_left_eq box5188_3_gram22_right_eq box5188_3_gram23_checked box5188_3_gram24_checked

private def box5188_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram21_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_3_gram25_run0 : Option (Grid 12) := box5188_3_gram25_run0Rows.map Grid.ofRows
private theorem box5188_3_gram25_run0_eq : (box5188_3_gram21_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_3_gram25_run0 := by decide +kernel

private theorem box5188_3_gram25_run : box5188_3_gram21_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_3_gram25_run0 :=
  box5188_3_gram25_run0_eq

private def box5188_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram25_run0 0 0 2 3 (78904284241806) false).map Grid.toRows)
private def box5188_3_gram25_left : Option (Grid 12) := box5188_3_gram25_leftRows.map Grid.ofRows
private theorem box5188_3_gram25_left_eq : splitChild? row5188Orientation.signs box5188_3_gram25_run0 0 0 2 3 (78904284241806) false = box5188_3_gram25_left := by decide +kernel

private def box5188_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram25_run0 0 0 2 3 (78904284241806) true).map Grid.toRows)
private def box5188_3_gram25_right : Option (Grid 12) := box5188_3_gram25_rightRows.map Grid.ofRows
private theorem box5188_3_gram25_right_eq : splitChild? row5188Orientation.signs box5188_3_gram25_run0 0 0 2 3 (78904284241806) true = box5188_3_gram25_right := by decide +kernel

private def box5188_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram25_left.bind (run row5188Orientation.signs 8 0x714271327295759454937243549253925362652143215120519442932163506291324321))).map Grid.toRows)
private def box5188_3_gram26_run0 : Option (Grid 12) := box5188_3_gram26_run0Rows.map Grid.ofRows
private theorem box5188_3_gram26_run0_eq : (box5188_3_gram25_left.bind (run row5188Orientation.signs 8 0x714271327295759454937243549253925362652143215120519442932163506291324321)) = box5188_3_gram26_run0 := by decide +kernel

private def box5188_3_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram26_run0.bind (run row5188Orientation.signs 8 0x7142713272957594549372435492539253626521))).map Grid.toRows)
private def box5188_3_gram26_run8 : Option (Grid 12) := box5188_3_gram26_run8Rows.map Grid.ofRows
private theorem box5188_3_gram26_run8_eq : (box5188_3_gram26_run0.bind (run row5188Orientation.signs 8 0x7142713272957594549372435492539253626521)) = box5188_3_gram26_run8 := by decide +kernel

private def box5188_3_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram26_run8.bind (run row5188Orientation.signs 2 0x71427132))).map Grid.toRows)
private def box5188_3_gram26_run16 : Option (Grid 12) := box5188_3_gram26_run16Rows.map Grid.ofRows
private theorem box5188_3_gram26_run16_eq : (box5188_3_gram26_run8.bind (run row5188Orientation.signs 2 0x71427132)) = box5188_3_gram26_run16 := by decide +kernel

private theorem box5188_3_gram26_run : box5188_3_gram25_left.bind (run row5188Orientation.signs 18 0x714271327295759454937243549253925362652143215120519442932163506291324321) = box5188_3_gram26_run16 :=
  run_from_eq row5188Orientation.signs 8 10 0x714271327295759454937243549253925362652143215120519442932163506291324321 box5188_3_gram26_run0_eq (run_from_eq row5188Orientation.signs 8 2 0x7142713272957594549372435492539253626521 box5188_3_gram26_run8_eq (box5188_3_gram26_run16_eq))

def box5188_3_gram26 : Tree 12 := .close 18 0x714271327295759454937243549253925362652143215120519442932163506291324321
private theorem box5188_3_gram26_checked : box5188_3_gram26.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box5188_3_gram26_run (by decide +kernel)

private def box5188_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram25_right.bind (run row5188Orientation.signs 8 0x2143437243214270729575945493724354925392536240316521432142302130512042103210519491324031432140212130))).map Grid.toRows)
private def box5188_3_gram27_run0 : Option (Grid 12) := box5188_3_gram27_run0Rows.map Grid.ofRows
private theorem box5188_3_gram27_run0_eq : (box5188_3_gram25_right.bind (run row5188Orientation.signs 8 0x2143437243214270729575945493724354925392536240316521432142302130512042103210519491324031432140212130)) = box5188_3_gram27_run0 := by decide +kernel

private def box5188_3_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram27_run0.bind (run row5188Orientation.signs 8 0x21434372432142707295759454937243549253925362403165214321423021305120))).map Grid.toRows)
private def box5188_3_gram27_run8 : Option (Grid 12) := box5188_3_gram27_run8Rows.map Grid.ofRows
private theorem box5188_3_gram27_run8_eq : (box5188_3_gram27_run0.bind (run row5188Orientation.signs 8 0x21434372432142707295759454937243549253925362403165214321423021305120)) = box5188_3_gram27_run8 := by decide +kernel

private def box5188_3_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram27_run8.bind (run row5188Orientation.signs 8 0x214343724321427072957594549372435492))).map Grid.toRows)
private def box5188_3_gram27_run16 : Option (Grid 12) := box5188_3_gram27_run16Rows.map Grid.ofRows
private theorem box5188_3_gram27_run16_eq : (box5188_3_gram27_run8.bind (run row5188Orientation.signs 8 0x214343724321427072957594549372435492)) = box5188_3_gram27_run16 := by decide +kernel

private def box5188_3_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram27_run16.bind (run row5188Orientation.signs 1 0x2143))).map Grid.toRows)
private def box5188_3_gram27_run24 : Option (Grid 12) := box5188_3_gram27_run24Rows.map Grid.ofRows
private theorem box5188_3_gram27_run24_eq : (box5188_3_gram27_run16.bind (run row5188Orientation.signs 1 0x2143)) = box5188_3_gram27_run24 := by decide +kernel

private theorem box5188_3_gram27_run : box5188_3_gram25_right.bind (run row5188Orientation.signs 25 0x2143437243214270729575945493724354925392536240316521432142302130512042103210519491324031432140212130) = box5188_3_gram27_run24 :=
  run_from_eq row5188Orientation.signs 8 17 0x2143437243214270729575945493724354925392536240316521432142302130512042103210519491324031432140212130 box5188_3_gram27_run0_eq (run_from_eq row5188Orientation.signs 8 9 0x21434372432142707295759454937243549253925362403165214321423021305120 box5188_3_gram27_run8_eq (run_from_eq row5188Orientation.signs 8 1 0x214343724321427072957594549372435492 box5188_3_gram27_run16_eq (box5188_3_gram27_run24_eq)))

def box5188_3_gram27 : Tree 12 := .close 25 0x2143437243214270729575945493724354925392536240316521432142302130512042103210519491324031432140212130
private theorem box5188_3_gram27_checked : box5188_3_gram27.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box5188_3_gram27_run (by decide +kernel)

def box5188_3_gram25 : Tree 12 := .split 1 0x5397 2 3 (78904284241806) box5188_3_gram26 box5188_3_gram27
private theorem box5188_3_gram25_checked : box5188_3_gram25.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram21_right = true :=
  Tree.checkToFrom_split_eq box5188_3_gram25_run box5188_3_gram25_left_eq box5188_3_gram25_right_eq box5188_3_gram26_checked box5188_3_gram27_checked

def box5188_3_gram21 : Tree 12 := .split 6 0x421040314321421072954295 3 9 (-63343137652270) box5188_3_gram22 box5188_3_gram25
private theorem box5188_3_gram21_checked : box5188_3_gram21.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box5188_3_gram21_run box5188_3_gram21_left_eq box5188_3_gram21_right_eq box5188_3_gram22_checked box5188_3_gram25_checked

def box5188_3_gram11 : Tree 12 := .split 0 0x0 2 9 (63937605559042) box5188_3_gram12 box5188_3_gram21
private theorem box5188_3_gram11_checked : box5188_3_gram11.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box5188_3_gram11_run box5188_3_gram11_left_eq box5188_3_gram11_right_eq box5188_3_gram12_checked box5188_3_gram21_checked

def box5188_3_gram1 : Tree 12 := .split 17 0x32102130321060323261723021303210326121303210326121303210326121303210 3 9 (-109858010147898) box5188_3_gram2 box5188_3_gram11
private theorem box5188_3_gram1_checked : box5188_3_gram1.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box5188_3_gram1_run box5188_3_gram1_left_eq box5188_3_gram1_right_eq box5188_3_gram2_checked box5188_3_gram11_checked

private def box5188_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram0_right.bind (run row5188Orientation.signs 8 0x729521637243704350625142603240323261403143217540324042306130213070435062603240323261403143213240423061302130421072956032326140314321402132402130421040314321402132402130421032614031432132402130421032613241403143214021213042103261324140314321213042103261324140314321213042103261324140314321213042103261324140314321213065b232613241213042103210b2954295326121303210))).map Grid.toRows)
private def box5188_3_gram28_run0 : Option (Grid 12) := box5188_3_gram28_run0Rows.map Grid.ofRows
private theorem box5188_3_gram28_run0_eq : (box5188_3_gram0_right.bind (run row5188Orientation.signs 8 0x729521637243704350625142603240323261403143217540324042306130213070435062603240323261403143213240423061302130421072956032326140314321402132402130421040314321402132402130421032614031432132402130421032613241403143214021213042103261324140314321213042103261324140314321213042103261324140314321213042103261324140314321213065b232613241213042103210b2954295326121303210)) = box5188_3_gram28_run0 := by decide +kernel

private def box5188_3_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram28_run0.bind (run row5188Orientation.signs 8 0x729521637243704350625142603240323261403143217540324042306130213070435062603240323261403143213240423061302130421072956032326140314321402132402130421040314321402132402130421032614031432132402130421032613241403143214021213042103261324140314321213042103261324140314321213042103261324140314321213042103261324140314321213065b232613241))).map Grid.toRows)
private def box5188_3_gram28_run8 : Option (Grid 12) := box5188_3_gram28_run8Rows.map Grid.ofRows
private theorem box5188_3_gram28_run8_eq : (box5188_3_gram28_run0.bind (run row5188Orientation.signs 8 0x729521637243704350625142603240323261403143217540324042306130213070435062603240323261403143213240423061302130421072956032326140314321402132402130421040314321402132402130421032614031432132402130421032613241403143214021213042103261324140314321213042103261324140314321213042103261324140314321213042103261324140314321213065b232613241)) = box5188_3_gram28_run8 := by decide +kernel

private def box5188_3_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram28_run8.bind (run row5188Orientation.signs 8 0x72952163724370435062514260324032326140314321754032404230613021307043506260324032326140314321324042306130213042107295603232614031432140213240213042104031432140213240213042103261403143213240213042103261324140314321402121304210326132414031432121304210326132414031432121304210326132414031432121304210))).map Grid.toRows)
private def box5188_3_gram28_run16 : Option (Grid 12) := box5188_3_gram28_run16Rows.map Grid.ofRows
private theorem box5188_3_gram28_run16_eq : (box5188_3_gram28_run8.bind (run row5188Orientation.signs 8 0x72952163724370435062514260324032326140314321754032404230613021307043506260324032326140314321324042306130213042107295603232614031432140213240213042104031432140213240213042103261403143213240213042103261324140314321402121304210326132414031432121304210326132414031432121304210326132414031432121304210)) = box5188_3_gram28_run16 := by decide +kernel

private def box5188_3_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram28_run16.bind (run row5188Orientation.signs 8 0x729521637243704350625142603240323261403143217540324042306130213070435062603240323261403143213240423061302130421072956032326140314321402132402130421040314321402132402130421032614031432132402130421032613241403143214021213042103261324140314321213042103261324140314321))).map Grid.toRows)
private def box5188_3_gram28_run24 : Option (Grid 12) := box5188_3_gram28_run24Rows.map Grid.ofRows
private theorem box5188_3_gram28_run24_eq : (box5188_3_gram28_run16.bind (run row5188Orientation.signs 8 0x729521637243704350625142603240323261403143217540324042306130213070435062603240323261403143213240423061302130421072956032326140314321402132402130421040314321402132402130421032614031432132402130421032613241403143214021213042103261324140314321213042103261324140314321)) = box5188_3_gram28_run24 := by decide +kernel

private def box5188_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram28_run24.bind (run row5188Orientation.signs 8 0x7295216372437043506251426032403232614031432175403240423061302130704350626032403232614031432132404230613021304210729560323261403143214021324021304210403143214021324021304210326140314321324021304210326132414031432140212130421032613241))).map Grid.toRows)
private def box5188_3_gram28_run32 : Option (Grid 12) := box5188_3_gram28_run32Rows.map Grid.ofRows
private theorem box5188_3_gram28_run32_eq : (box5188_3_gram28_run24.bind (run row5188Orientation.signs 8 0x7295216372437043506251426032403232614031432175403240423061302130704350626032403232614031432132404230613021304210729560323261403143214021324021304210403143214021324021304210326140314321324021304210326132414031432140212130421032613241)) = box5188_3_gram28_run32 := by decide +kernel

private def box5188_3_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram28_run32.bind (run row5188Orientation.signs 8 0x72952163724370435062514260324032326140314321754032404230613021307043506260324032326140314321324042306130213042107295603232614031432140213240213042104031432140213240213042103261403143213240213042103261))).map Grid.toRows)
private def box5188_3_gram28_run40 : Option (Grid 12) := box5188_3_gram28_run40Rows.map Grid.ofRows
private theorem box5188_3_gram28_run40_eq : (box5188_3_gram28_run32.bind (run row5188Orientation.signs 8 0x72952163724370435062514260324032326140314321754032404230613021307043506260324032326140314321324042306130213042107295603232614031432140213240213042104031432140213240213042103261403143213240213042103261)) = box5188_3_gram28_run40 := by decide +kernel

private def box5188_3_gram28_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram28_run40.bind (run row5188Orientation.signs 8 0x729521637243704350625142603240323261403143217540324042306130213070435062603240323261403143213240423061302130421072956032326140314321402132402130421040314321402132402130))).map Grid.toRows)
private def box5188_3_gram28_run48 : Option (Grid 12) := box5188_3_gram28_run48Rows.map Grid.ofRows
private theorem box5188_3_gram28_run48_eq : (box5188_3_gram28_run40.bind (run row5188Orientation.signs 8 0x729521637243704350625142603240323261403143217540324042306130213070435062603240323261403143213240423061302130421072956032326140314321402132402130421040314321402132402130)) = box5188_3_gram28_run48 := by decide +kernel

private def box5188_3_gram28_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram28_run48.bind (run row5188Orientation.signs 8 0x7295216372437043506251426032403232614031432175403240423061302130704350626032403232614031432132404230613021304210729560323261403143214021))).map Grid.toRows)
private def box5188_3_gram28_run56 : Option (Grid 12) := box5188_3_gram28_run56Rows.map Grid.ofRows
private theorem box5188_3_gram28_run56_eq : (box5188_3_gram28_run48.bind (run row5188Orientation.signs 8 0x7295216372437043506251426032403232614031432175403240423061302130704350626032403232614031432132404230613021304210729560323261403143214021)) = box5188_3_gram28_run56 := by decide +kernel

private def box5188_3_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram28_run56.bind (run row5188Orientation.signs 8 0x72952163724370435062514260324032326140314321754032404230613021307043506260324032326140314321324042306130))).map Grid.toRows)
private def box5188_3_gram28_run64 : Option (Grid 12) := box5188_3_gram28_run64Rows.map Grid.ofRows
private theorem box5188_3_gram28_run64_eq : (box5188_3_gram28_run56.bind (run row5188Orientation.signs 8 0x72952163724370435062514260324032326140314321754032404230613021307043506260324032326140314321324042306130)) = box5188_3_gram28_run64 := by decide +kernel

private def box5188_3_gram28_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram28_run64.bind (run row5188Orientation.signs 8 0x729521637243704350625142603240323261403143217540324042306130213070435062))).map Grid.toRows)
private def box5188_3_gram28_run72 : Option (Grid 12) := box5188_3_gram28_run72Rows.map Grid.ofRows
private theorem box5188_3_gram28_run72_eq : (box5188_3_gram28_run64.bind (run row5188Orientation.signs 8 0x729521637243704350625142603240323261403143217540324042306130213070435062)) = box5188_3_gram28_run72 := by decide +kernel

private def box5188_3_gram28_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram28_run72.bind (run row5188Orientation.signs 8 0x7295216372437043506251426032403232614031))).map Grid.toRows)
private def box5188_3_gram28_run80 : Option (Grid 12) := box5188_3_gram28_run80Rows.map Grid.ofRows
private theorem box5188_3_gram28_run80_eq : (box5188_3_gram28_run72.bind (run row5188Orientation.signs 8 0x7295216372437043506251426032403232614031)) = box5188_3_gram28_run80 := by decide +kernel

private def box5188_3_gram28_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram28_run80.bind (run row5188Orientation.signs 2 0x72952163))).map Grid.toRows)
private def box5188_3_gram28_run88 : Option (Grid 12) := box5188_3_gram28_run88Rows.map Grid.ofRows
private theorem box5188_3_gram28_run88_eq : (box5188_3_gram28_run80.bind (run row5188Orientation.signs 2 0x72952163)) = box5188_3_gram28_run88 := by decide +kernel

private theorem box5188_3_gram28_run : box5188_3_gram0_right.bind (run row5188Orientation.signs 90 0x729521637243704350625142603240323261403143217540324042306130213070435062603240323261403143213240423061302130421072956032326140314321402132402130421040314321402132402130421032614031432132402130421032613241403143214021213042103261324140314321213042103261324140314321213042103261324140314321213042103261324140314321213065b232613241213042103210b2954295326121303210) = box5188_3_gram28_run88 :=
  run_from_eq row5188Orientation.signs 8 82 0x729521637243704350625142603240323261403143217540324042306130213070435062603240323261403143213240423061302130421072956032326140314321402132402130421040314321402132402130421032614031432132402130421032613241403143214021213042103261324140314321213042103261324140314321213042103261324140314321213042103261324140314321213065b232613241213042103210b2954295326121303210 box5188_3_gram28_run0_eq (run_from_eq row5188Orientation.signs 8 74 0x729521637243704350625142603240323261403143217540324042306130213070435062603240323261403143213240423061302130421072956032326140314321402132402130421040314321402132402130421032614031432132402130421032613241403143214021213042103261324140314321213042103261324140314321213042103261324140314321213042103261324140314321213065b232613241 box5188_3_gram28_run8_eq (run_from_eq row5188Orientation.signs 8 66 0x72952163724370435062514260324032326140314321754032404230613021307043506260324032326140314321324042306130213042107295603232614031432140213240213042104031432140213240213042103261403143213240213042103261324140314321402121304210326132414031432121304210326132414031432121304210326132414031432121304210 box5188_3_gram28_run16_eq (run_from_eq row5188Orientation.signs 8 58 0x729521637243704350625142603240323261403143217540324042306130213070435062603240323261403143213240423061302130421072956032326140314321402132402130421040314321402132402130421032614031432132402130421032613241403143214021213042103261324140314321213042103261324140314321 box5188_3_gram28_run24_eq (run_from_eq row5188Orientation.signs 8 50 0x7295216372437043506251426032403232614031432175403240423061302130704350626032403232614031432132404230613021304210729560323261403143214021324021304210403143214021324021304210326140314321324021304210326132414031432140212130421032613241 box5188_3_gram28_run32_eq (run_from_eq row5188Orientation.signs 8 42 0x72952163724370435062514260324032326140314321754032404230613021307043506260324032326140314321324042306130213042107295603232614031432140213240213042104031432140213240213042103261403143213240213042103261 box5188_3_gram28_run40_eq (run_from_eq row5188Orientation.signs 8 34 0x729521637243704350625142603240323261403143217540324042306130213070435062603240323261403143213240423061302130421072956032326140314321402132402130421040314321402132402130 box5188_3_gram28_run48_eq (run_from_eq row5188Orientation.signs 8 26 0x7295216372437043506251426032403232614031432175403240423061302130704350626032403232614031432132404230613021304210729560323261403143214021 box5188_3_gram28_run56_eq (run_from_eq row5188Orientation.signs 8 18 0x72952163724370435062514260324032326140314321754032404230613021307043506260324032326140314321324042306130 box5188_3_gram28_run64_eq (run_from_eq row5188Orientation.signs 8 10 0x729521637243704350625142603240323261403143217540324042306130213070435062 box5188_3_gram28_run72_eq (run_from_eq row5188Orientation.signs 8 2 0x7295216372437043506251426032403232614031 box5188_3_gram28_run80_eq (box5188_3_gram28_run88_eq)))))))))))

private def box5188_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram28_run88 0 0 3 9 (-79948583966874) false).map Grid.toRows)
private def box5188_3_gram28_left : Option (Grid 12) := box5188_3_gram28_leftRows.map Grid.ofRows
private theorem box5188_3_gram28_left_eq : splitChild? row5188Orientation.signs box5188_3_gram28_run88 0 0 3 9 (-79948583966874) false = box5188_3_gram28_left := by decide +kernel

private def box5188_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_3_gram28_run88 0 0 3 9 (-79948583966874) true).map Grid.toRows)
private def box5188_3_gram28_right : Option (Grid 12) := box5188_3_gram28_rightRows.map Grid.ofRows
private theorem box5188_3_gram28_right_eq : splitChild? row5188Orientation.signs box5188_3_gram28_run88 0 0 3 9 (-79948583966874) true = box5188_3_gram28_right := by decide +kernel

private def box5188_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram28_left.bind (run row5188Orientation.signs 8 0x2195519421639243547291429132326175403240423061305120))).map Grid.toRows)
private def box5188_3_gram29_run0 : Option (Grid 12) := box5188_3_gram29_run0Rows.map Grid.ofRows
private theorem box5188_3_gram29_run0_eq : (box5188_3_gram28_left.bind (run row5188Orientation.signs 8 0x2195519421639243547291429132326175403240423061305120)) = box5188_3_gram29_run0 := by decide +kernel

private def box5188_3_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram29_run0.bind (run row5188Orientation.signs 5 0x21955194216392435472))).map Grid.toRows)
private def box5188_3_gram29_run8 : Option (Grid 12) := box5188_3_gram29_run8Rows.map Grid.ofRows
private theorem box5188_3_gram29_run8_eq : (box5188_3_gram29_run0.bind (run row5188Orientation.signs 5 0x21955194216392435472)) = box5188_3_gram29_run8 := by decide +kernel

private theorem box5188_3_gram29_run : box5188_3_gram28_left.bind (run row5188Orientation.signs 13 0x2195519421639243547291429132326175403240423061305120) = box5188_3_gram29_run8 :=
  run_from_eq row5188Orientation.signs 8 5 0x2195519421639243547291429132326175403240423061305120 box5188_3_gram29_run0_eq (box5188_3_gram29_run8_eq)

def box5188_3_gram29 : Tree 12 := .close 13 0x2195519421639243547291429132326175403240423061305120
private theorem box5188_3_gram29_checked : box5188_3_gram29.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box5188_3_gram29_run (by decide +kernel)

private def box5188_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram28_right.bind (run row5188Orientation.signs 8 0x50949074904354725062904260324032326140316521432175403240423061305120))).map Grid.toRows)
private def box5188_3_gram30_run0 : Option (Grid 12) := box5188_3_gram30_run0Rows.map Grid.ofRows
private theorem box5188_3_gram30_run0_eq : (box5188_3_gram28_right.bind (run row5188Orientation.signs 8 0x50949074904354725062904260324032326140316521432175403240423061305120)) = box5188_3_gram30_run0 := by decide +kernel

private def box5188_3_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram30_run0.bind (run row5188Orientation.signs 8 0x509490749043547250629042603240323261))).map Grid.toRows)
private def box5188_3_gram30_run8 : Option (Grid 12) := box5188_3_gram30_run8Rows.map Grid.ofRows
private theorem box5188_3_gram30_run8_eq : (box5188_3_gram30_run0.bind (run row5188Orientation.signs 8 0x509490749043547250629042603240323261)) = box5188_3_gram30_run8 := by decide +kernel

private def box5188_3_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_3_gram30_run8.bind (run row5188Orientation.signs 1 0x5094))).map Grid.toRows)
private def box5188_3_gram30_run16 : Option (Grid 12) := box5188_3_gram30_run16Rows.map Grid.ofRows
private theorem box5188_3_gram30_run16_eq : (box5188_3_gram30_run8.bind (run row5188Orientation.signs 1 0x5094)) = box5188_3_gram30_run16 := by decide +kernel

private theorem box5188_3_gram30_run : box5188_3_gram28_right.bind (run row5188Orientation.signs 17 0x50949074904354725062904260324032326140316521432175403240423061305120) = box5188_3_gram30_run16 :=
  run_from_eq row5188Orientation.signs 8 9 0x50949074904354725062904260324032326140316521432175403240423061305120 box5188_3_gram30_run0_eq (run_from_eq row5188Orientation.signs 8 1 0x509490749043547250629042603240323261 box5188_3_gram30_run8_eq (box5188_3_gram30_run16_eq))

def box5188_3_gram30 : Tree 12 := .close 17 0x50949074904354725062904260324032326140316521432175403240423061305120
private theorem box5188_3_gram30_checked : box5188_3_gram30.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box5188_3_gram30_run (by decide +kernel)

def box5188_3_gram28 : Tree 12 := .split 90 0x729521637243704350625142603240323261403143217540324042306130213070435062603240323261403143213240423061302130421072956032326140314321402132402130421040314321402132402130421032614031432132402130421032613241403143214021213042103261324140314321213042103261324140314321213042103261324140314321213042103261324140314321213065b232613241213042103210b2954295326121303210 3 9 (-79948583966874) box5188_3_gram29 box5188_3_gram30
private theorem box5188_3_gram28_checked : box5188_3_gram28.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box5188_3_gram28_run box5188_3_gram28_left_eq box5188_3_gram28_right_eq box5188_3_gram29_checked box5188_3_gram30_checked

def box5188_3_gram0 : Tree 12 := .split 16 0x3261763140312130321071434371326121303210b48575a4714365b232612130 2 9 (111046945961443) box5188_3_gram1 box5188_3_gram28
private theorem box5188_3_gram0_checked : box5188_3_gram0.checkToFrom row5188Orientation.signs (fun _ => false) box5188_3_start = true :=
  Tree.checkToFrom_split_eq box5188_3_gram0_run box5188_3_gram0_left_eq box5188_3_gram0_right_eq box5188_3_gram1_checked box5188_3_gram28_checked

def box5188_3 : CoherenceTree 12 := .box box5188_3_gram0

theorem box5188_3_checked : box5188_3.withAngles row5188Pattern row5188Orientation.signs row5188Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5188Pattern) (s := row5188Orientation.signs) (cuts := row5188Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box5188_3_gram0)
    box5188_3_start_eq box5188_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
