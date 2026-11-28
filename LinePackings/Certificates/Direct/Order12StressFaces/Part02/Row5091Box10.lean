module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5091 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5091_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5091Pattern row5091Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box5091_10_start : Option (Grid 12) := box5091_10_startRows.map Grid.ofRows
private theorem box5091_10_start_eq : (some (angleStart row5091Pattern row5091Cuts (207482242207841, 207851678114774))) = box5091_10_start := by decide +kernel

private def box5091_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_start.bind (run row5091Orientation.signs 8 0x40312130321065b24381326121303210b5a974835163326121303210))).map Grid.toRows)
private def box5091_10_gram0_run0 : Option (Grid 12) := box5091_10_gram0_run0Rows.map Grid.ofRows
private theorem box5091_10_gram0_run0_eq : (box5091_10_start.bind (run row5091Orientation.signs 8 0x40312130321065b24381326121303210b5a974835163326121303210)) = box5091_10_gram0_run0 := by decide +kernel

private def box5091_10_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram0_run0.bind (run row5091Orientation.signs 6 0x40312130321065b243813261))).map Grid.toRows)
private def box5091_10_gram0_run8 : Option (Grid 12) := box5091_10_gram0_run8Rows.map Grid.ofRows
private theorem box5091_10_gram0_run8_eq : (box5091_10_gram0_run0.bind (run row5091Orientation.signs 6 0x40312130321065b243813261)) = box5091_10_gram0_run8 := by decide +kernel

private theorem box5091_10_gram0_run : box5091_10_start.bind (run row5091Orientation.signs 14 0x40312130321065b24381326121303210b5a974835163326121303210) = box5091_10_gram0_run8 :=
  run_from_eq row5091Orientation.signs 8 6 0x40312130321065b24381326121303210b5a974835163326121303210 box5091_10_gram0_run0_eq (box5091_10_gram0_run8_eq)

private def box5091_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram0_run8 0 0 6 7 (115666655431249) false).map Grid.toRows)
private def box5091_10_gram0_left : Option (Grid 12) := box5091_10_gram0_leftRows.map Grid.ofRows
private theorem box5091_10_gram0_left_eq : splitChild? row5091Orientation.signs box5091_10_gram0_run8 0 0 6 7 (115666655431249) false = box5091_10_gram0_left := by decide +kernel

private def box5091_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram0_run8 0 0 6 7 (115666655431249) true).map Grid.toRows)
private def box5091_10_gram0_right : Option (Grid 12) := box5091_10_gram0_rightRows.map Grid.ofRows
private theorem box5091_10_gram0_right_eq : splitChild? row5091Orientation.signs box5091_10_gram0_run8 0 0 6 7 (115666655431249) true = box5091_10_gram0_right := by decide +kernel

private def box5091_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram0_left.bind (run row5091Orientation.signs 8 0x603232102130321032612130326121303210))).map Grid.toRows)
private def box5091_10_gram1_run0 : Option (Grid 12) := box5091_10_gram1_run0Rows.map Grid.ofRows
private theorem box5091_10_gram1_run0_eq : (box5091_10_gram0_left.bind (run row5091Orientation.signs 8 0x603232102130321032612130326121303210)) = box5091_10_gram1_run0 := by decide +kernel

private def box5091_10_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram1_run0.bind (run row5091Orientation.signs 1 0x6032))).map Grid.toRows)
private def box5091_10_gram1_run8 : Option (Grid 12) := box5091_10_gram1_run8Rows.map Grid.ofRows
private theorem box5091_10_gram1_run8_eq : (box5091_10_gram1_run0.bind (run row5091Orientation.signs 1 0x6032)) = box5091_10_gram1_run8 := by decide +kernel

private theorem box5091_10_gram1_run : box5091_10_gram0_left.bind (run row5091Orientation.signs 9 0x603232102130321032612130326121303210) = box5091_10_gram1_run8 :=
  run_from_eq row5091Orientation.signs 8 1 0x603232102130321032612130326121303210 box5091_10_gram1_run0_eq (box5091_10_gram1_run8_eq)

private def box5091_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram1_run8 0 0 5 6 (104534014942024) false).map Grid.toRows)
private def box5091_10_gram1_left : Option (Grid 12) := box5091_10_gram1_leftRows.map Grid.ofRows
private theorem box5091_10_gram1_left_eq : splitChild? row5091Orientation.signs box5091_10_gram1_run8 0 0 5 6 (104534014942024) false = box5091_10_gram1_left := by decide +kernel

private def box5091_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram1_run8 0 0 5 6 (104534014942024) true).map Grid.toRows)
private def box5091_10_gram1_right : Option (Grid 12) := box5091_10_gram1_rightRows.map Grid.ofRows
private theorem box5091_10_gram1_right_eq : splitChild? row5091Orientation.signs box5091_10_gram1_run8 0 0 5 6 (104534014942024) true = box5091_10_gram1_right := by decide +kernel

private theorem box5091_10_gram2_run : box5091_10_gram1_left.bind (run row5091Orientation.signs 0 0x0) = box5091_10_gram1_left :=
  run_from_zero row5091Orientation.signs 0 box5091_10_gram1_left

private def box5091_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram1_left 0 0 6 7 (72132417915795) false).map Grid.toRows)
private def box5091_10_gram2_left : Option (Grid 12) := box5091_10_gram2_leftRows.map Grid.ofRows
private theorem box5091_10_gram2_left_eq : splitChild? row5091Orientation.signs box5091_10_gram1_left 0 0 6 7 (72132417915795) false = box5091_10_gram2_left := by decide +kernel

private def box5091_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram1_left 0 0 6 7 (72132417915795) true).map Grid.toRows)
private def box5091_10_gram2_right : Option (Grid 12) := box5091_10_gram2_rightRows.map Grid.ofRows
private theorem box5091_10_gram2_right_eq : splitChild? row5091Orientation.signs box5091_10_gram1_left 0 0 6 7 (72132417915795) true = box5091_10_gram2_right := by decide +kernel

private def box5091_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram2_left.bind (run row5091Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5091_10_gram3_run0 : Option (Grid 12) := box5091_10_gram3_run0Rows.map Grid.ofRows
private theorem box5091_10_gram3_run0_eq : (box5091_10_gram2_left.bind (run row5091Orientation.signs 2 0x20636072)) = box5091_10_gram3_run0 := by decide +kernel

private theorem box5091_10_gram3_run : box5091_10_gram2_left.bind (run row5091Orientation.signs 2 0x20636072) = box5091_10_gram3_run0 :=
  box5091_10_gram3_run0_eq

def box5091_10_gram3 : Tree 12 := .close 2 0x20636072
private theorem box5091_10_gram3_checked : box5091_10_gram3.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box5091_10_gram3_run (by decide +kernel)

private def box5091_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram2_right.bind (run row5091Orientation.signs 7 0x213060323210213032b7a387b376))).map Grid.toRows)
private def box5091_10_gram4_run0 : Option (Grid 12) := box5091_10_gram4_run0Rows.map Grid.ofRows
private theorem box5091_10_gram4_run0_eq : (box5091_10_gram2_right.bind (run row5091Orientation.signs 7 0x213060323210213032b7a387b376)) = box5091_10_gram4_run0 := by decide +kernel

private theorem box5091_10_gram4_run : box5091_10_gram2_right.bind (run row5091Orientation.signs 7 0x213060323210213032b7a387b376) = box5091_10_gram4_run0 :=
  box5091_10_gram4_run0_eq

private def box5091_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram4_run0 0 0 5 6 (64469866903137) false).map Grid.toRows)
private def box5091_10_gram4_left : Option (Grid 12) := box5091_10_gram4_leftRows.map Grid.ofRows
private theorem box5091_10_gram4_left_eq : splitChild? row5091Orientation.signs box5091_10_gram4_run0 0 0 5 6 (64469866903137) false = box5091_10_gram4_left := by decide +kernel

private def box5091_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram4_run0 0 0 5 6 (64469866903137) true).map Grid.toRows)
private def box5091_10_gram4_right : Option (Grid 12) := box5091_10_gram4_rightRows.map Grid.ofRows
private theorem box5091_10_gram4_right_eq : splitChild? row5091Orientation.signs box5091_10_gram4_run0 0 0 5 6 (64469866903137) true = box5091_10_gram4_right := by decide +kernel

private theorem box5091_10_gram5_run : box5091_10_gram4_left.bind (run row5091Orientation.signs 0 0x0) = box5091_10_gram4_left :=
  run_from_zero row5091Orientation.signs 0 box5091_10_gram4_left

private def box5091_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram4_left 0 0 6 7 (93899536673522) false).map Grid.toRows)
private def box5091_10_gram5_left : Option (Grid 12) := box5091_10_gram5_leftRows.map Grid.ofRows
private theorem box5091_10_gram5_left_eq : splitChild? row5091Orientation.signs box5091_10_gram4_left 0 0 6 7 (93899536673522) false = box5091_10_gram5_left := by decide +kernel

private def box5091_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram4_left 0 0 6 7 (93899536673522) true).map Grid.toRows)
private def box5091_10_gram5_right : Option (Grid 12) := box5091_10_gram5_rightRows.map Grid.ofRows
private theorem box5091_10_gram5_right_eq : splitChild? row5091Orientation.signs box5091_10_gram4_left 0 0 6 7 (93899536673522) true = box5091_10_gram5_right := by decide +kernel

private def box5091_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram5_left.bind (run row5091Orientation.signs 5 0x31203276726332b7b376))).map Grid.toRows)
private def box5091_10_gram6_run0 : Option (Grid 12) := box5091_10_gram6_run0Rows.map Grid.ofRows
private theorem box5091_10_gram6_run0_eq : (box5091_10_gram5_left.bind (run row5091Orientation.signs 5 0x31203276726332b7b376)) = box5091_10_gram6_run0 := by decide +kernel

private theorem box5091_10_gram6_run : box5091_10_gram5_left.bind (run row5091Orientation.signs 5 0x31203276726332b7b376) = box5091_10_gram6_run0 :=
  box5091_10_gram6_run0_eq

def box5091_10_gram6 : Tree 12 := .close 5 0x31203276726332b7b376
private theorem box5091_10_gram6_checked : box5091_10_gram6.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box5091_10_gram6_run (by decide +kernel)

private def box5091_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram5_right.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210716370636072713260327261326161302130321061737063607271326032726132616130213032102130321061737063607271326032726132616130213032107063607260323261516061302130321032b7617371637063b372607250627132603271306130213051203210726370636072603221303210706350636072603221303210726370636032213032b7b376))).map Grid.toRows)
private def box5091_10_gram7_run0 : Option (Grid 12) := box5091_10_gram7_run0Rows.map Grid.ofRows
private theorem box5091_10_gram7_run0_eq : (box5091_10_gram5_right.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210716370636072713260327261326161302130321061737063607271326032726132616130213032102130321061737063607271326032726132616130213032107063607260323261516061302130321032b7617371637063b372607250627132603271306130213051203210726370636072603221303210706350636072603221303210726370636032213032b7b376)) = box5091_10_gram7_run0 := by decide +kernel

private def box5091_10_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram7_run0.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210716370636072713260327261326161302130321061737063607271326032726132616130213032102130321061737063607271326032726132616130213032107063607260323261516061302130321032b7617371637063b3726072506271326032713061302130512032107263706360726032213032107063506360726032))).map Grid.toRows)
private def box5091_10_gram7_run8 : Option (Grid 12) := box5091_10_gram7_run8Rows.map Grid.ofRows
private theorem box5091_10_gram7_run8_eq : (box5091_10_gram7_run0.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210716370636072713260327261326161302130321061737063607271326032726132616130213032102130321061737063607271326032726132616130213032107063607260323261516061302130321032b7617371637063b3726072506271326032713061302130512032107263706360726032213032107063506360726032)) = box5091_10_gram7_run8 := by decide +kernel

private def box5091_10_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram7_run8.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210716370636072713260327261326161302130321061737063607271326032726132616130213032102130321061737063607271326032726132616130213032107063607260323261516061302130321032b7617371637063b37260725062713260327130613021305120321072637063))).map Grid.toRows)
private def box5091_10_gram7_run16 : Option (Grid 12) := box5091_10_gram7_run16Rows.map Grid.ofRows
private theorem box5091_10_gram7_run16_eq : (box5091_10_gram7_run8.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210716370636072713260327261326161302130321061737063607271326032726132616130213032102130321061737063607271326032726132616130213032107063607260323261516061302130321032b7617371637063b37260725062713260327130613021305120321072637063)) = box5091_10_gram7_run16 := by decide +kernel

private def box5091_10_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram7_run16.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210716370636072713260327261326161302130321061737063607271326032726132616130213032102130321061737063607271326032726132616130213032107063607260323261516061302130321032b7617371637063b372607250627132))).map Grid.toRows)
private def box5091_10_gram7_run24 : Option (Grid 12) := box5091_10_gram7_run24Rows.map Grid.ofRows
private theorem box5091_10_gram7_run24_eq : (box5091_10_gram7_run16.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210716370636072713260327261326161302130321061737063607271326032726132616130213032102130321061737063607271326032726132616130213032107063607260323261516061302130321032b7617371637063b372607250627132)) = box5091_10_gram7_run24 := by decide +kernel

private def box5091_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram7_run24.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b372607271326032726132616130213032107163706360727132603272613261613021303210617370636072713260327261326161302130321021303210617370636072713260327261326161302130321070636072603232615160613021303210))).map Grid.toRows)
private def box5091_10_gram7_run32 : Option (Grid 12) := box5091_10_gram7_run32Rows.map Grid.ofRows
private theorem box5091_10_gram7_run32_eq : (box5091_10_gram7_run24.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b372607271326032726132616130213032107163706360727132603272613261613021303210617370636072713260327261326161302130321021303210617370636072713260327261326161302130321070636072603232615160613021303210)) = box5091_10_gram7_run32 := by decide +kernel

private def box5091_10_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram7_run32.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b3726072713260327261326161302130321071637063607271326032726132616130213032106173706360727132603272613261613021303210213032106173706360727132603272613261613021303210))).map Grid.toRows)
private def box5091_10_gram7_run40 : Option (Grid 12) := box5091_10_gram7_run40Rows.map Grid.ofRows
private theorem box5091_10_gram7_run40_eq : (box5091_10_gram7_run32.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b3726072713260327261326161302130321071637063607271326032726132616130213032106173706360727132603272613261613021303210213032106173706360727132603272613261613021303210)) = box5091_10_gram7_run40 := by decide +kernel

private def box5091_10_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram7_run40.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210716370636072713260327261326161302130321061737063607271326032726132616130213032102130321061737063))).map Grid.toRows)
private def box5091_10_gram7_run48 : Option (Grid 12) := box5091_10_gram7_run48Rows.map Grid.ofRows
private theorem box5091_10_gram7_run48_eq : (box5091_10_gram7_run40.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210716370636072713260327261326161302130321061737063607271326032726132616130213032102130321061737063)) = box5091_10_gram7_run48 := by decide +kernel

private def box5091_10_gram7_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram7_run48.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b372607271326032726132616130213032107163706360727132603272613261613021303210617370636072713260327261))).map Grid.toRows)
private def box5091_10_gram7_run56 : Option (Grid 12) := box5091_10_gram7_run56Rows.map Grid.ofRows
private theorem box5091_10_gram7_run56_eq : (box5091_10_gram7_run48.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b372607271326032726132616130213032107163706360727132603272613261613021303210617370636072713260327261)) = box5091_10_gram7_run56 := by decide +kernel

private def box5091_10_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram7_run56.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b3726072713260327261326161302130321071637063607271326032726132616130))).map Grid.toRows)
private def box5091_10_gram7_run64 : Option (Grid 12) := box5091_10_gram7_run64Rows.map Grid.ofRows
private theorem box5091_10_gram7_run64_eq : (box5091_10_gram7_run56.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b3726072713260327261326161302130321071637063607271326032726132616130)) = box5091_10_gram7_run64 := by decide +kernel

private def box5091_10_gram7_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram7_run64.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210))).map Grid.toRows)
private def box5091_10_gram7_run72 : Option (Grid 12) := box5091_10_gram7_run72Rows.map Grid.ofRows
private theorem box5091_10_gram7_run72_eq : (box5091_10_gram7_run64.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210)) = box5091_10_gram7_run72 := by decide +kernel

private def box5091_10_gram7_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram7_run72.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b372))).map Grid.toRows)
private def box5091_10_gram7_run80 : Option (Grid 12) := box5091_10_gram7_run80Rows.map Grid.ofRows
private theorem box5091_10_gram7_run80_eq : (box5091_10_gram7_run72.bind (run row5091Orientation.signs 8 0x53b7327672613261b5216130213032105176b17361737163b372)) = box5091_10_gram7_run80 := by decide +kernel

private def box5091_10_gram7_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram7_run80.bind (run row5091Orientation.signs 5 0x53b7327672613261b521))).map Grid.toRows)
private def box5091_10_gram7_run88 : Option (Grid 12) := box5091_10_gram7_run88Rows.map Grid.ofRows
private theorem box5091_10_gram7_run88_eq : (box5091_10_gram7_run80.bind (run row5091Orientation.signs 5 0x53b7327672613261b521)) = box5091_10_gram7_run88 := by decide +kernel

private theorem box5091_10_gram7_run : box5091_10_gram5_right.bind (run row5091Orientation.signs 93 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210716370636072713260327261326161302130321061737063607271326032726132616130213032102130321061737063607271326032726132616130213032107063607260323261516061302130321032b7617371637063b372607250627132603271306130213051203210726370636072603221303210706350636072603221303210726370636032213032b7b376) = box5091_10_gram7_run88 :=
  run_from_eq row5091Orientation.signs 8 85 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210716370636072713260327261326161302130321061737063607271326032726132616130213032102130321061737063607271326032726132616130213032107063607260323261516061302130321032b7617371637063b372607250627132603271306130213051203210726370636072603221303210706350636072603221303210726370636032213032b7b376 box5091_10_gram7_run0_eq (run_from_eq row5091Orientation.signs 8 77 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210716370636072713260327261326161302130321061737063607271326032726132616130213032102130321061737063607271326032726132616130213032107063607260323261516061302130321032b7617371637063b3726072506271326032713061302130512032107263706360726032213032107063506360726032 box5091_10_gram7_run8_eq (run_from_eq row5091Orientation.signs 8 69 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210716370636072713260327261326161302130321061737063607271326032726132616130213032102130321061737063607271326032726132616130213032107063607260323261516061302130321032b7617371637063b37260725062713260327130613021305120321072637063 box5091_10_gram7_run16_eq (run_from_eq row5091Orientation.signs 8 61 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210716370636072713260327261326161302130321061737063607271326032726132616130213032102130321061737063607271326032726132616130213032107063607260323261516061302130321032b7617371637063b372607250627132 box5091_10_gram7_run24_eq (run_from_eq row5091Orientation.signs 8 53 0x53b7327672613261b5216130213032105176b17361737163b372607271326032726132616130213032107163706360727132603272613261613021303210617370636072713260327261326161302130321021303210617370636072713260327261326161302130321070636072603232615160613021303210 box5091_10_gram7_run32_eq (run_from_eq row5091Orientation.signs 8 45 0x53b7327672613261b5216130213032105176b17361737163b3726072713260327261326161302130321071637063607271326032726132616130213032106173706360727132603272613261613021303210213032106173706360727132603272613261613021303210 box5091_10_gram7_run40_eq (run_from_eq row5091Orientation.signs 8 37 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210716370636072713260327261326161302130321061737063607271326032726132616130213032102130321061737063 box5091_10_gram7_run48_eq (run_from_eq row5091Orientation.signs 8 29 0x53b7327672613261b5216130213032105176b17361737163b372607271326032726132616130213032107163706360727132603272613261613021303210617370636072713260327261 box5091_10_gram7_run56_eq (run_from_eq row5091Orientation.signs 8 21 0x53b7327672613261b5216130213032105176b17361737163b3726072713260327261326161302130321071637063607271326032726132616130 box5091_10_gram7_run64_eq (run_from_eq row5091Orientation.signs 8 13 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210 box5091_10_gram7_run72_eq (run_from_eq row5091Orientation.signs 8 5 0x53b7327672613261b5216130213032105176b17361737163b372 box5091_10_gram7_run80_eq (box5091_10_gram7_run88_eq)))))))))))

private def box5091_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram7_run88 0 0 5 6 (43139916158312) false).map Grid.toRows)
private def box5091_10_gram7_left : Option (Grid 12) := box5091_10_gram7_leftRows.map Grid.ofRows
private theorem box5091_10_gram7_left_eq : splitChild? row5091Orientation.signs box5091_10_gram7_run88 0 0 5 6 (43139916158312) false = box5091_10_gram7_left := by decide +kernel

private def box5091_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram7_run88 0 0 5 6 (43139916158312) true).map Grid.toRows)
private def box5091_10_gram7_right : Option (Grid 12) := box5091_10_gram7_rightRows.map Grid.ofRows
private theorem box5091_10_gram7_right_eq : splitChild? row5091Orientation.signs box5091_10_gram7_run88 0 0 5 6 (43139916158312) true = box5091_10_gram7_right := by decide +kernel

private def box5091_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram7_left.bind (run row5091Orientation.signs 5 0x63727632726132102130))).map Grid.toRows)
private def box5091_10_gram8_run0 : Option (Grid 12) := box5091_10_gram8_run0Rows.map Grid.ofRows
private theorem box5091_10_gram8_run0_eq : (box5091_10_gram7_left.bind (run row5091Orientation.signs 5 0x63727632726132102130)) = box5091_10_gram8_run0 := by decide +kernel

private theorem box5091_10_gram8_run : box5091_10_gram7_left.bind (run row5091Orientation.signs 5 0x63727632726132102130) = box5091_10_gram8_run0 :=
  box5091_10_gram8_run0_eq

def box5091_10_gram8 : Tree 12 := .close 5 0x63727632726132102130
private theorem box5091_10_gram8_checked : box5091_10_gram8.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box5091_10_gram8_run (by decide +kernel)

private def box5091_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram7_right.bind (run row5091Orientation.signs 3 0x605250323210))).map Grid.toRows)
private def box5091_10_gram9_run0 : Option (Grid 12) := box5091_10_gram9_run0Rows.map Grid.ofRows
private theorem box5091_10_gram9_run0_eq : (box5091_10_gram7_right.bind (run row5091Orientation.signs 3 0x605250323210)) = box5091_10_gram9_run0 := by decide +kernel

private theorem box5091_10_gram9_run : box5091_10_gram7_right.bind (run row5091Orientation.signs 3 0x605250323210) = box5091_10_gram9_run0 :=
  box5091_10_gram9_run0_eq

def box5091_10_gram9 : Tree 12 := .close 3 0x605250323210
private theorem box5091_10_gram9_checked : box5091_10_gram9.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box5091_10_gram9_run (by decide +kernel)

def box5091_10_gram7 : Tree 12 := .split 93 0x53b7327672613261b5216130213032105176b17361737163b37260727132603272613261613021303210716370636072713260327261326161302130321061737063607271326032726132616130213032102130321061737063607271326032726132616130213032107063607260323261516061302130321032b7617371637063b372607250627132603271306130213051203210726370636072603221303210706350636072603221303210726370636032213032b7b376 5 6 (43139916158312) box5091_10_gram8 box5091_10_gram9
private theorem box5091_10_gram7_checked : box5091_10_gram7.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box5091_10_gram7_run box5091_10_gram7_left_eq box5091_10_gram7_right_eq box5091_10_gram8_checked box5091_10_gram9_checked

def box5091_10_gram5 : Tree 12 := .split 0 0x0 6 7 (93899536673522) box5091_10_gram6 box5091_10_gram7
private theorem box5091_10_gram5_checked : box5091_10_gram5.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box5091_10_gram5_run box5091_10_gram5_left_eq box5091_10_gram5_right_eq box5091_10_gram6_checked box5091_10_gram7_checked

private def box5091_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram4_right.bind (run row5091Orientation.signs 8 0xb2a3ba53b570a375a265b563b06360535341a67551625062))).map Grid.toRows)
private def box5091_10_gram10_run0 : Option (Grid 12) := box5091_10_gram10_run0Rows.map Grid.ofRows
private theorem box5091_10_gram10_run0_eq : (box5091_10_gram4_right.bind (run row5091Orientation.signs 8 0xb2a3ba53b570a375a265b563b06360535341a67551625062)) = box5091_10_gram10_run0 := by decide +kernel

private def box5091_10_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram10_run0.bind (run row5091Orientation.signs 4 0xb2a3ba53b570a375))).map Grid.toRows)
private def box5091_10_gram10_run8 : Option (Grid 12) := box5091_10_gram10_run8Rows.map Grid.ofRows
private theorem box5091_10_gram10_run8_eq : (box5091_10_gram10_run0.bind (run row5091Orientation.signs 4 0xb2a3ba53b570a375)) = box5091_10_gram10_run8 := by decide +kernel

private theorem box5091_10_gram10_run : box5091_10_gram4_right.bind (run row5091Orientation.signs 12 0xb2a3ba53b570a375a265b563b06360535341a67551625062) = box5091_10_gram10_run8 :=
  run_from_eq row5091Orientation.signs 8 4 0xb2a3ba53b570a375a265b563b06360535341a67551625062 box5091_10_gram10_run0_eq (box5091_10_gram10_run8_eq)

def box5091_10_gram10 : Tree 12 := .close 12 0xb2a3ba53b570a375a265b563b06360535341a67551625062
private theorem box5091_10_gram10_checked : box5091_10_gram10.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box5091_10_gram10_run (by decide +kernel)

def box5091_10_gram4 : Tree 12 := .split 7 0x213060323210213032b7a387b376 5 6 (64469866903137) box5091_10_gram5 box5091_10_gram10
private theorem box5091_10_gram4_checked : box5091_10_gram4.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box5091_10_gram4_run box5091_10_gram4_left_eq box5091_10_gram4_right_eq box5091_10_gram5_checked box5091_10_gram10_checked

def box5091_10_gram2 : Tree 12 := .split 0 0x0 6 7 (72132417915795) box5091_10_gram3 box5091_10_gram4
private theorem box5091_10_gram2_checked : box5091_10_gram2.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box5091_10_gram2_run box5091_10_gram2_left_eq box5091_10_gram2_right_eq box5091_10_gram3_checked box5091_10_gram4_checked

private def box5091_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram1_right.bind (run row5091Orientation.signs 8 0x204142314031435042502130541032b7b365516250626052))).map Grid.toRows)
private def box5091_10_gram11_run0 : Option (Grid 12) := box5091_10_gram11_run0Rows.map Grid.ofRows
private theorem box5091_10_gram11_run0_eq : (box5091_10_gram1_right.bind (run row5091Orientation.signs 8 0x204142314031435042502130541032b7b365516250626052)) = box5091_10_gram11_run0 := by decide +kernel

private def box5091_10_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram11_run0.bind (run row5091Orientation.signs 4 0x2041423140314350))).map Grid.toRows)
private def box5091_10_gram11_run8 : Option (Grid 12) := box5091_10_gram11_run8Rows.map Grid.ofRows
private theorem box5091_10_gram11_run8_eq : (box5091_10_gram11_run0.bind (run row5091Orientation.signs 4 0x2041423140314350)) = box5091_10_gram11_run8 := by decide +kernel

private theorem box5091_10_gram11_run : box5091_10_gram1_right.bind (run row5091Orientation.signs 12 0x204142314031435042502130541032b7b365516250626052) = box5091_10_gram11_run8 :=
  run_from_eq row5091Orientation.signs 8 4 0x204142314031435042502130541032b7b365516250626052 box5091_10_gram11_run0_eq (box5091_10_gram11_run8_eq)

def box5091_10_gram11 : Tree 12 := .close 12 0x204142314031435042502130541032b7b365516250626052
private theorem box5091_10_gram11_checked : box5091_10_gram11.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box5091_10_gram11_run (by decide +kernel)

def box5091_10_gram1 : Tree 12 := .split 9 0x603232102130321032612130326121303210 5 6 (104534014942024) box5091_10_gram2 box5091_10_gram11
private theorem box5091_10_gram1_checked : box5091_10_gram1.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box5091_10_gram1_run box5091_10_gram1_left_eq box5091_10_gram1_right_eq box5091_10_gram2_checked box5091_10_gram11_checked

private def box5091_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram0_right.bind (run row5091Orientation.signs 8 0x321060322130321032612130321032612130321032612130321085a765728762326121303210))).map Grid.toRows)
private def box5091_10_gram12_run0 : Option (Grid 12) := box5091_10_gram12_run0Rows.map Grid.ofRows
private theorem box5091_10_gram12_run0_eq : (box5091_10_gram0_right.bind (run row5091Orientation.signs 8 0x321060322130321032612130321032612130321032612130321085a765728762326121303210)) = box5091_10_gram12_run0 := by decide +kernel

private def box5091_10_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram12_run0.bind (run row5091Orientation.signs 8 0x32106032213032103261213032103261213032103261))).map Grid.toRows)
private def box5091_10_gram12_run8 : Option (Grid 12) := box5091_10_gram12_run8Rows.map Grid.ofRows
private theorem box5091_10_gram12_run8_eq : (box5091_10_gram12_run0.bind (run row5091Orientation.signs 8 0x32106032213032103261213032103261213032103261)) = box5091_10_gram12_run8 := by decide +kernel

private def box5091_10_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram12_run8.bind (run row5091Orientation.signs 3 0x321060322130))).map Grid.toRows)
private def box5091_10_gram12_run16 : Option (Grid 12) := box5091_10_gram12_run16Rows.map Grid.ofRows
private theorem box5091_10_gram12_run16_eq : (box5091_10_gram12_run8.bind (run row5091Orientation.signs 3 0x321060322130)) = box5091_10_gram12_run16 := by decide +kernel

private theorem box5091_10_gram12_run : box5091_10_gram0_right.bind (run row5091Orientation.signs 19 0x321060322130321032612130321032612130321032612130321085a765728762326121303210) = box5091_10_gram12_run16 :=
  run_from_eq row5091Orientation.signs 8 11 0x321060322130321032612130321032612130321032612130321085a765728762326121303210 box5091_10_gram12_run0_eq (run_from_eq row5091Orientation.signs 8 3 0x32106032213032103261213032103261213032103261 box5091_10_gram12_run8_eq (box5091_10_gram12_run16_eq))

private def box5091_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram12_run16 0 0 5 6 (78334419847556) false).map Grid.toRows)
private def box5091_10_gram12_left : Option (Grid 12) := box5091_10_gram12_leftRows.map Grid.ofRows
private theorem box5091_10_gram12_left_eq : splitChild? row5091Orientation.signs box5091_10_gram12_run16 0 0 5 6 (78334419847556) false = box5091_10_gram12_left := by decide +kernel

private def box5091_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram12_run16 0 0 5 6 (78334419847556) true).map Grid.toRows)
private def box5091_10_gram12_right : Option (Grid 12) := box5091_10_gram12_rightRows.map Grid.ofRows
private theorem box5091_10_gram12_right_eq : splitChild? row5091Orientation.signs box5091_10_gram12_run16 0 0 5 6 (78334419847556) true = box5091_10_gram12_right := by decide +kernel

private def box5091_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram12_left.bind (run row5091Orientation.signs 3 0x706376a5a675))).map Grid.toRows)
private def box5091_10_gram13_run0 : Option (Grid 12) := box5091_10_gram13_run0Rows.map Grid.ofRows
private theorem box5091_10_gram13_run0_eq : (box5091_10_gram12_left.bind (run row5091Orientation.signs 3 0x706376a5a675)) = box5091_10_gram13_run0 := by decide +kernel

private theorem box5091_10_gram13_run : box5091_10_gram12_left.bind (run row5091Orientation.signs 3 0x706376a5a675) = box5091_10_gram13_run0 :=
  box5091_10_gram13_run0_eq

private def box5091_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram13_run0 0 0 5 6 (51370069355903) false).map Grid.toRows)
private def box5091_10_gram13_left : Option (Grid 12) := box5091_10_gram13_leftRows.map Grid.ofRows
private theorem box5091_10_gram13_left_eq : splitChild? row5091Orientation.signs box5091_10_gram13_run0 0 0 5 6 (51370069355903) false = box5091_10_gram13_left := by decide +kernel

private def box5091_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram13_run0 0 0 5 6 (51370069355903) true).map Grid.toRows)
private def box5091_10_gram13_right : Option (Grid 12) := box5091_10_gram13_rightRows.map Grid.ofRows
private theorem box5091_10_gram13_right_eq : splitChild? row5091Orientation.signs box5091_10_gram13_run0 0 0 5 6 (51370069355903) true = box5091_10_gram13_right := by decide +kernel

private def box5091_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram13_left.bind (run row5091Orientation.signs 8 0x42104031438181434381814343818162b832b376827676a5a675))).map Grid.toRows)
private def box5091_10_gram14_run0 : Option (Grid 12) := box5091_10_gram14_run0Rows.map Grid.ofRows
private theorem box5091_10_gram14_run0_eq : (box5091_10_gram13_left.bind (run row5091Orientation.signs 8 0x42104031438181434381814343818162b832b376827676a5a675)) = box5091_10_gram14_run0 := by decide +kernel

private def box5091_10_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram14_run0.bind (run row5091Orientation.signs 5 0x42104031438181434381))).map Grid.toRows)
private def box5091_10_gram14_run8 : Option (Grid 12) := box5091_10_gram14_run8Rows.map Grid.ofRows
private theorem box5091_10_gram14_run8_eq : (box5091_10_gram14_run0.bind (run row5091Orientation.signs 5 0x42104031438181434381)) = box5091_10_gram14_run8 := by decide +kernel

private theorem box5091_10_gram14_run : box5091_10_gram13_left.bind (run row5091Orientation.signs 13 0x42104031438181434381814343818162b832b376827676a5a675) = box5091_10_gram14_run8 :=
  run_from_eq row5091Orientation.signs 8 5 0x42104031438181434381814343818162b832b376827676a5a675 box5091_10_gram14_run0_eq (box5091_10_gram14_run8_eq)

private def box5091_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram14_run8 0 0 6 7 (138086615123383) false).map Grid.toRows)
private def box5091_10_gram14_left : Option (Grid 12) := box5091_10_gram14_leftRows.map Grid.ofRows
private theorem box5091_10_gram14_left_eq : splitChild? row5091Orientation.signs box5091_10_gram14_run8 0 0 6 7 (138086615123383) false = box5091_10_gram14_left := by decide +kernel

private def box5091_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram14_run8 0 0 6 7 (138086615123383) true).map Grid.toRows)
private def box5091_10_gram14_right : Option (Grid 12) := box5091_10_gram14_rightRows.map Grid.ofRows
private theorem box5091_10_gram14_right_eq : splitChild? row5091Orientation.signs box5091_10_gram14_run8 0 0 6 7 (138086615123383) true = box5091_10_gram14_right := by decide +kernel

private def box5091_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram14_left.bind (run row5091Orientation.signs 4 0xa38787b6b832b376))).map Grid.toRows)
private def box5091_10_gram15_run0 : Option (Grid 12) := box5091_10_gram15_run0Rows.map Grid.ofRows
private theorem box5091_10_gram15_run0_eq : (box5091_10_gram14_left.bind (run row5091Orientation.signs 4 0xa38787b6b832b376)) = box5091_10_gram15_run0 := by decide +kernel

private theorem box5091_10_gram15_run : box5091_10_gram14_left.bind (run row5091Orientation.signs 4 0xa38787b6b832b376) = box5091_10_gram15_run0 :=
  box5091_10_gram15_run0_eq

private def box5091_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram15_run0 0 0 5 6 (37887894110076) false).map Grid.toRows)
private def box5091_10_gram15_left : Option (Grid 12) := box5091_10_gram15_leftRows.map Grid.ofRows
private theorem box5091_10_gram15_left_eq : splitChild? row5091Orientation.signs box5091_10_gram15_run0 0 0 5 6 (37887894110076) false = box5091_10_gram15_left := by decide +kernel

private def box5091_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram15_run0 0 0 5 6 (37887894110076) true).map Grid.toRows)
private def box5091_10_gram15_right : Option (Grid 12) := box5091_10_gram15_rightRows.map Grid.ofRows
private theorem box5091_10_gram15_right_eq : splitChild? row5091Orientation.signs box5091_10_gram15_run0 0 0 5 6 (37887894110076) true = box5091_10_gram15_right := by decide +kernel

private def box5091_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram15_left.bind (run row5091Orientation.signs 8 0x3265536221303210827672a5a25321303210a38787b6b83221305120321082763265213053b7a2653265b563506353b7b576a675b563))).map Grid.toRows)
private def box5091_10_gram16_run0 : Option (Grid 12) := box5091_10_gram16_run0Rows.map Grid.ofRows
private theorem box5091_10_gram16_run0_eq : (box5091_10_gram15_left.bind (run row5091Orientation.signs 8 0x3265536221303210827672a5a25321303210a38787b6b83221305120321082763265213053b7a2653265b563506353b7b576a675b563)) = box5091_10_gram16_run0 := by decide +kernel

private def box5091_10_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram16_run0.bind (run row5091Orientation.signs 8 0x3265536221303210827672a5a25321303210a38787b6b83221305120321082763265213053b7))).map Grid.toRows)
private def box5091_10_gram16_run8 : Option (Grid 12) := box5091_10_gram16_run8Rows.map Grid.ofRows
private theorem box5091_10_gram16_run8_eq : (box5091_10_gram16_run0.bind (run row5091Orientation.signs 8 0x3265536221303210827672a5a25321303210a38787b6b83221305120321082763265213053b7)) = box5091_10_gram16_run8 := by decide +kernel

private def box5091_10_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram16_run8.bind (run row5091Orientation.signs 8 0x3265536221303210827672a5a25321303210a38787b6))).map Grid.toRows)
private def box5091_10_gram16_run16 : Option (Grid 12) := box5091_10_gram16_run16Rows.map Grid.ofRows
private theorem box5091_10_gram16_run16_eq : (box5091_10_gram16_run8.bind (run row5091Orientation.signs 8 0x3265536221303210827672a5a25321303210a38787b6)) = box5091_10_gram16_run16 := by decide +kernel

private def box5091_10_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram16_run16.bind (run row5091Orientation.signs 3 0x326553622130))).map Grid.toRows)
private def box5091_10_gram16_run24 : Option (Grid 12) := box5091_10_gram16_run24Rows.map Grid.ofRows
private theorem box5091_10_gram16_run24_eq : (box5091_10_gram16_run16.bind (run row5091Orientation.signs 3 0x326553622130)) = box5091_10_gram16_run24 := by decide +kernel

private theorem box5091_10_gram16_run : box5091_10_gram15_left.bind (run row5091Orientation.signs 27 0x3265536221303210827672a5a25321303210a38787b6b83221305120321082763265213053b7a2653265b563506353b7b576a675b563) = box5091_10_gram16_run24 :=
  run_from_eq row5091Orientation.signs 8 19 0x3265536221303210827672a5a25321303210a38787b6b83221305120321082763265213053b7a2653265b563506353b7b576a675b563 box5091_10_gram16_run0_eq (run_from_eq row5091Orientation.signs 8 11 0x3265536221303210827672a5a25321303210a38787b6b83221305120321082763265213053b7 box5091_10_gram16_run8_eq (run_from_eq row5091Orientation.signs 8 3 0x3265536221303210827672a5a25321303210a38787b6 box5091_10_gram16_run16_eq (box5091_10_gram16_run24_eq)))

private def box5091_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram16_run24 0 0 6 7 (126876635277316) false).map Grid.toRows)
private def box5091_10_gram16_left : Option (Grid 12) := box5091_10_gram16_leftRows.map Grid.ofRows
private theorem box5091_10_gram16_left_eq : splitChild? row5091Orientation.signs box5091_10_gram16_run24 0 0 6 7 (126876635277316) false = box5091_10_gram16_left := by decide +kernel

private def box5091_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_10_gram16_run24 0 0 6 7 (126876635277316) true).map Grid.toRows)
private def box5091_10_gram16_right : Option (Grid 12) := box5091_10_gram16_rightRows.map Grid.ofRows
private theorem box5091_10_gram16_right_eq : splitChild? row5091Orientation.signs box5091_10_gram16_run24 0 0 6 7 (126876635277316) true = box5091_10_gram16_right := by decide +kernel

private def box5091_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram16_left.bind (run row5091Orientation.signs 8 0x53212130321051b953b732b7b2869184b5639853536281626152b8328532b13251322130321093ba93b753b732b783b685a6b286b876b576b376827672a5a6759365a2535362b83221303210))).map Grid.toRows)
private def box5091_10_gram17_run0 : Option (Grid 12) := box5091_10_gram17_run0Rows.map Grid.ofRows
private theorem box5091_10_gram17_run0_eq : (box5091_10_gram16_left.bind (run row5091Orientation.signs 8 0x53212130321051b953b732b7b2869184b5639853536281626152b8328532b13251322130321093ba93b753b732b783b685a6b286b876b576b376827672a5a6759365a2535362b83221303210)) = box5091_10_gram17_run0 := by decide +kernel

private def box5091_10_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram17_run0.bind (run row5091Orientation.signs 8 0x53212130321051b953b732b7b2869184b5639853536281626152b8328532b13251322130321093ba93b753b732b783b685a6b286b876b576b3768276))).map Grid.toRows)
private def box5091_10_gram17_run8 : Option (Grid 12) := box5091_10_gram17_run8Rows.map Grid.ofRows
private theorem box5091_10_gram17_run8_eq : (box5091_10_gram17_run0.bind (run row5091Orientation.signs 8 0x53212130321051b953b732b7b2869184b5639853536281626152b8328532b13251322130321093ba93b753b732b783b685a6b286b876b576b3768276)) = box5091_10_gram17_run8 := by decide +kernel

private def box5091_10_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram17_run8.bind (run row5091Orientation.signs 8 0x53212130321051b953b732b7b2869184b5639853536281626152b8328532b13251322130321093ba93b753b7))).map Grid.toRows)
private def box5091_10_gram17_run16 : Option (Grid 12) := box5091_10_gram17_run16Rows.map Grid.ofRows
private theorem box5091_10_gram17_run16_eq : (box5091_10_gram17_run8.bind (run row5091Orientation.signs 8 0x53212130321051b953b732b7b2869184b5639853536281626152b8328532b13251322130321093ba93b753b7)) = box5091_10_gram17_run16 := by decide +kernel

private def box5091_10_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram17_run16.bind (run row5091Orientation.signs 8 0x53212130321051b953b732b7b2869184b5639853536281626152b832))).map Grid.toRows)
private def box5091_10_gram17_run24 : Option (Grid 12) := box5091_10_gram17_run24Rows.map Grid.ofRows
private theorem box5091_10_gram17_run24_eq : (box5091_10_gram17_run16.bind (run row5091Orientation.signs 8 0x53212130321051b953b732b7b2869184b5639853536281626152b832)) = box5091_10_gram17_run24 := by decide +kernel

private def box5091_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram17_run24.bind (run row5091Orientation.signs 6 0x53212130321051b953b732b7))).map Grid.toRows)
private def box5091_10_gram17_run32 : Option (Grid 12) := box5091_10_gram17_run32Rows.map Grid.ofRows
private theorem box5091_10_gram17_run32_eq : (box5091_10_gram17_run24.bind (run row5091Orientation.signs 6 0x53212130321051b953b732b7)) = box5091_10_gram17_run32 := by decide +kernel

private theorem box5091_10_gram17_run : box5091_10_gram16_left.bind (run row5091Orientation.signs 38 0x53212130321051b953b732b7b2869184b5639853536281626152b8328532b13251322130321093ba93b753b732b783b685a6b286b876b576b376827672a5a6759365a2535362b83221303210) = box5091_10_gram17_run32 :=
  run_from_eq row5091Orientation.signs 8 30 0x53212130321051b953b732b7b2869184b5639853536281626152b8328532b13251322130321093ba93b753b732b783b685a6b286b876b576b376827672a5a6759365a2535362b83221303210 box5091_10_gram17_run0_eq (run_from_eq row5091Orientation.signs 8 22 0x53212130321051b953b732b7b2869184b5639853536281626152b8328532b13251322130321093ba93b753b732b783b685a6b286b876b576b3768276 box5091_10_gram17_run8_eq (run_from_eq row5091Orientation.signs 8 14 0x53212130321051b953b732b7b2869184b5639853536281626152b8328532b13251322130321093ba93b753b7 box5091_10_gram17_run16_eq (run_from_eq row5091Orientation.signs 8 6 0x53212130321051b953b732b7b2869184b5639853536281626152b832 box5091_10_gram17_run24_eq (box5091_10_gram17_run32_eq))))

def box5091_10_gram17 : Tree 12 := .close 38 0x53212130321051b953b732b7b2869184b5639853536281626152b8328532b13251322130321093ba93b753b732b783b685a6b286b876b576b376827672a5a6759365a2535362b83221303210
private theorem box5091_10_gram17_checked : box5091_10_gram17.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box5091_10_gram17_run (by decide +kernel)

private def box5091_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram16_right.bind (run row5091Orientation.signs 8 0x875383725362873285323210328772a587658365a26585322130321053b785a732b6b286b876b5768576b3768276a675b832))).map Grid.toRows)
private def box5091_10_gram18_run0 : Option (Grid 12) := box5091_10_gram18_run0Rows.map Grid.ofRows
private theorem box5091_10_gram18_run0_eq : (box5091_10_gram16_right.bind (run row5091Orientation.signs 8 0x875383725362873285323210328772a587658365a26585322130321053b785a732b6b286b876b5768576b3768276a675b832)) = box5091_10_gram18_run0 := by decide +kernel

private def box5091_10_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram18_run0.bind (run row5091Orientation.signs 8 0x875383725362873285323210328772a587658365a26585322130321053b785a732b6))).map Grid.toRows)
private def box5091_10_gram18_run8 : Option (Grid 12) := box5091_10_gram18_run8Rows.map Grid.ofRows
private theorem box5091_10_gram18_run8_eq : (box5091_10_gram18_run0.bind (run row5091Orientation.signs 8 0x875383725362873285323210328772a587658365a26585322130321053b785a732b6)) = box5091_10_gram18_run8 := by decide +kernel

private def box5091_10_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram18_run8.bind (run row5091Orientation.signs 8 0x875383725362873285323210328772a58765))).map Grid.toRows)
private def box5091_10_gram18_run16 : Option (Grid 12) := box5091_10_gram18_run16Rows.map Grid.ofRows
private theorem box5091_10_gram18_run16_eq : (box5091_10_gram18_run8.bind (run row5091Orientation.signs 8 0x875383725362873285323210328772a58765)) = box5091_10_gram18_run16 := by decide +kernel

private def box5091_10_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram18_run16.bind (run row5091Orientation.signs 1 0x8753))).map Grid.toRows)
private def box5091_10_gram18_run24 : Option (Grid 12) := box5091_10_gram18_run24Rows.map Grid.ofRows
private theorem box5091_10_gram18_run24_eq : (box5091_10_gram18_run16.bind (run row5091Orientation.signs 1 0x8753)) = box5091_10_gram18_run24 := by decide +kernel

private theorem box5091_10_gram18_run : box5091_10_gram16_right.bind (run row5091Orientation.signs 25 0x875383725362873285323210328772a587658365a26585322130321053b785a732b6b286b876b5768576b3768276a675b832) = box5091_10_gram18_run24 :=
  run_from_eq row5091Orientation.signs 8 17 0x875383725362873285323210328772a587658365a26585322130321053b785a732b6b286b876b5768576b3768276a675b832 box5091_10_gram18_run0_eq (run_from_eq row5091Orientation.signs 8 9 0x875383725362873285323210328772a587658365a26585322130321053b785a732b6 box5091_10_gram18_run8_eq (run_from_eq row5091Orientation.signs 8 1 0x875383725362873285323210328772a58765 box5091_10_gram18_run16_eq (box5091_10_gram18_run24_eq)))

def box5091_10_gram18 : Tree 12 := .close 25 0x875383725362873285323210328772a587658365a26585322130321053b785a732b6b286b876b5768576b3768276a675b832
private theorem box5091_10_gram18_checked : box5091_10_gram18.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box5091_10_gram18_run (by decide +kernel)

def box5091_10_gram16 : Tree 12 := .split 27 0x3265536221303210827672a5a25321303210a38787b6b83221305120321082763265213053b7a2653265b563506353b7b576a675b563 6 7 (126876635277316) box5091_10_gram17 box5091_10_gram18
private theorem box5091_10_gram16_checked : box5091_10_gram16.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box5091_10_gram16_run box5091_10_gram16_left_eq box5091_10_gram16_right_eq box5091_10_gram17_checked box5091_10_gram18_checked

private def box5091_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram15_right.bind (run row5091Orientation.signs 5 0x53a6a675a375a3655362))).map Grid.toRows)
private def box5091_10_gram19_run0 : Option (Grid 12) := box5091_10_gram19_run0Rows.map Grid.ofRows
private theorem box5091_10_gram19_run0_eq : (box5091_10_gram15_right.bind (run row5091Orientation.signs 5 0x53a6a675a375a3655362)) = box5091_10_gram19_run0 := by decide +kernel

private theorem box5091_10_gram19_run : box5091_10_gram15_right.bind (run row5091Orientation.signs 5 0x53a6a675a375a3655362) = box5091_10_gram19_run0 :=
  box5091_10_gram19_run0_eq

def box5091_10_gram19 : Tree 12 := .close 5 0x53a6a675a375a3655362
private theorem box5091_10_gram19_checked : box5091_10_gram19.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box5091_10_gram19_run (by decide +kernel)

def box5091_10_gram15 : Tree 12 := .split 4 0xa38787b6b832b376 5 6 (37887894110076) box5091_10_gram16 box5091_10_gram19
private theorem box5091_10_gram15_checked : box5091_10_gram15.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box5091_10_gram15_run box5091_10_gram15_left_eq box5091_10_gram15_right_eq box5091_10_gram16_checked box5091_10_gram19_checked

private def box5091_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram14_right.bind (run row5091Orientation.signs 8 0x8043837280728732403143214270213032103287827687a572a5748342837063a25383728352853260324031432142702130321085a753a7a387428787b632b6b28672a57465a365a265a2b37063b83260322130a3b76487a38787b632b6b286b8768576b3768276a6757465))).map Grid.toRows)
private def box5091_10_gram20_run0 : Option (Grid 12) := box5091_10_gram20_run0Rows.map Grid.ofRows
private theorem box5091_10_gram20_run0_eq : (box5091_10_gram14_right.bind (run row5091Orientation.signs 8 0x8043837280728732403143214270213032103287827687a572a5748342837063a25383728352853260324031432142702130321085a753a7a387428787b632b6b28672a57465a365a265a2b37063b83260322130a3b76487a38787b632b6b286b8768576b3768276a6757465)) = box5091_10_gram20_run0 := by decide +kernel

private def box5091_10_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram20_run0.bind (run row5091Orientation.signs 8 0x8043837280728732403143214270213032103287827687a572a5748342837063a25383728352853260324031432142702130321085a753a7a387428787b632b6b28672a57465a365a265a2b37063b83260322130a3b76487a38787b6))).map Grid.toRows)
private def box5091_10_gram20_run8 : Option (Grid 12) := box5091_10_gram20_run8Rows.map Grid.ofRows
private theorem box5091_10_gram20_run8_eq : (box5091_10_gram20_run0.bind (run row5091Orientation.signs 8 0x8043837280728732403143214270213032103287827687a572a5748342837063a25383728352853260324031432142702130321085a753a7a387428787b632b6b28672a57465a365a265a2b37063b83260322130a3b76487a38787b6)) = box5091_10_gram20_run8 := by decide +kernel

private def box5091_10_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram20_run8.bind (run row5091Orientation.signs 8 0x8043837280728732403143214270213032103287827687a572a5748342837063a25383728352853260324031432142702130321085a753a7a387428787b632b6b28672a57465a365a265a2b3))).map Grid.toRows)
private def box5091_10_gram20_run16 : Option (Grid 12) := box5091_10_gram20_run16Rows.map Grid.ofRows
private theorem box5091_10_gram20_run16_eq : (box5091_10_gram20_run8.bind (run row5091Orientation.signs 8 0x8043837280728732403143214270213032103287827687a572a5748342837063a25383728352853260324031432142702130321085a753a7a387428787b632b6b28672a57465a365a265a2b3)) = box5091_10_gram20_run16 := by decide +kernel

private def box5091_10_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram20_run16.bind (run row5091Orientation.signs 8 0x8043837280728732403143214270213032103287827687a572a5748342837063a25383728352853260324031432142702130321085a753a7a3874287))).map Grid.toRows)
private def box5091_10_gram20_run24 : Option (Grid 12) := box5091_10_gram20_run24Rows.map Grid.ofRows
private theorem box5091_10_gram20_run24_eq : (box5091_10_gram20_run16.bind (run row5091Orientation.signs 8 0x8043837280728732403143214270213032103287827687a572a5748342837063a25383728352853260324031432142702130321085a753a7a3874287)) = box5091_10_gram20_run24 := by decide +kernel

private def box5091_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram20_run24.bind (run row5091Orientation.signs 8 0x8043837280728732403143214270213032103287827687a572a5748342837063a25383728352853260324031))).map Grid.toRows)
private def box5091_10_gram20_run32 : Option (Grid 12) := box5091_10_gram20_run32Rows.map Grid.ofRows
private theorem box5091_10_gram20_run32_eq : (box5091_10_gram20_run24.bind (run row5091Orientation.signs 8 0x8043837280728732403143214270213032103287827687a572a5748342837063a25383728352853260324031)) = box5091_10_gram20_run32 := by decide +kernel

private def box5091_10_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram20_run32.bind (run row5091Orientation.signs 8 0x8043837280728732403143214270213032103287827687a572a57483))).map Grid.toRows)
private def box5091_10_gram20_run40 : Option (Grid 12) := box5091_10_gram20_run40Rows.map Grid.ofRows
private theorem box5091_10_gram20_run40_eq : (box5091_10_gram20_run32.bind (run row5091Orientation.signs 8 0x8043837280728732403143214270213032103287827687a572a57483)) = box5091_10_gram20_run40 := by decide +kernel

private def box5091_10_gram20_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram20_run40.bind (run row5091Orientation.signs 6 0x804383728072873240314321))).map Grid.toRows)
private def box5091_10_gram20_run48 : Option (Grid 12) := box5091_10_gram20_run48Rows.map Grid.ofRows
private theorem box5091_10_gram20_run48_eq : (box5091_10_gram20_run40.bind (run row5091Orientation.signs 6 0x804383728072873240314321)) = box5091_10_gram20_run48 := by decide +kernel

private theorem box5091_10_gram20_run : box5091_10_gram14_right.bind (run row5091Orientation.signs 54 0x8043837280728732403143214270213032103287827687a572a5748342837063a25383728352853260324031432142702130321085a753a7a387428787b632b6b28672a57465a365a265a2b37063b83260322130a3b76487a38787b632b6b286b8768576b3768276a6757465) = box5091_10_gram20_run48 :=
  run_from_eq row5091Orientation.signs 8 46 0x8043837280728732403143214270213032103287827687a572a5748342837063a25383728352853260324031432142702130321085a753a7a387428787b632b6b28672a57465a365a265a2b37063b83260322130a3b76487a38787b632b6b286b8768576b3768276a6757465 box5091_10_gram20_run0_eq (run_from_eq row5091Orientation.signs 8 38 0x8043837280728732403143214270213032103287827687a572a5748342837063a25383728352853260324031432142702130321085a753a7a387428787b632b6b28672a57465a365a265a2b37063b83260322130a3b76487a38787b6 box5091_10_gram20_run8_eq (run_from_eq row5091Orientation.signs 8 30 0x8043837280728732403143214270213032103287827687a572a5748342837063a25383728352853260324031432142702130321085a753a7a387428787b632b6b28672a57465a365a265a2b3 box5091_10_gram20_run16_eq (run_from_eq row5091Orientation.signs 8 22 0x8043837280728732403143214270213032103287827687a572a5748342837063a25383728352853260324031432142702130321085a753a7a3874287 box5091_10_gram20_run24_eq (run_from_eq row5091Orientation.signs 8 14 0x8043837280728732403143214270213032103287827687a572a5748342837063a25383728352853260324031 box5091_10_gram20_run32_eq (run_from_eq row5091Orientation.signs 8 6 0x8043837280728732403143214270213032103287827687a572a57483 box5091_10_gram20_run40_eq (box5091_10_gram20_run48_eq))))))

def box5091_10_gram20 : Tree 12 := .close 54 0x8043837280728732403143214270213032103287827687a572a5748342837063a25383728352853260324031432142702130321085a753a7a387428787b632b6b28672a57465a365a265a2b37063b83260322130a3b76487a38787b632b6b286b8768576b3768276a6757465
private theorem box5091_10_gram20_checked : box5091_10_gram20.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box5091_10_gram20_run (by decide +kernel)

def box5091_10_gram14 : Tree 12 := .split 13 0x42104031438181434381814343818162b832b376827676a5a675 6 7 (138086615123383) box5091_10_gram15 box5091_10_gram20
private theorem box5091_10_gram14_checked : box5091_10_gram14.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box5091_10_gram14_run box5091_10_gram14_left_eq box5091_10_gram14_right_eq box5091_10_gram15_checked box5091_10_gram20_checked

private def box5091_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram13_right.bind (run row5091Orientation.signs 8 0x3062605250a7a075a073a062a3878765a2655062))).map Grid.toRows)
private def box5091_10_gram21_run0 : Option (Grid 12) := box5091_10_gram21_run0Rows.map Grid.ofRows
private theorem box5091_10_gram21_run0_eq : (box5091_10_gram13_right.bind (run row5091Orientation.signs 8 0x3062605250a7a075a073a062a3878765a2655062)) = box5091_10_gram21_run0 := by decide +kernel

private def box5091_10_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram21_run0.bind (run row5091Orientation.signs 2 0x30626052))).map Grid.toRows)
private def box5091_10_gram21_run8 : Option (Grid 12) := box5091_10_gram21_run8Rows.map Grid.ofRows
private theorem box5091_10_gram21_run8_eq : (box5091_10_gram21_run0.bind (run row5091Orientation.signs 2 0x30626052)) = box5091_10_gram21_run8 := by decide +kernel

private theorem box5091_10_gram21_run : box5091_10_gram13_right.bind (run row5091Orientation.signs 10 0x3062605250a7a075a073a062a3878765a2655062) = box5091_10_gram21_run8 :=
  run_from_eq row5091Orientation.signs 8 2 0x3062605250a7a075a073a062a3878765a2655062 box5091_10_gram21_run0_eq (box5091_10_gram21_run8_eq)

def box5091_10_gram21 : Tree 12 := .close 10 0x3062605250a7a075a073a062a3878765a2655062
private theorem box5091_10_gram21_checked : box5091_10_gram21.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box5091_10_gram21_run (by decide +kernel)

def box5091_10_gram13 : Tree 12 := .split 3 0x706376a5a675 5 6 (51370069355903) box5091_10_gram14 box5091_10_gram21
private theorem box5091_10_gram13_checked : box5091_10_gram13.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box5091_10_gram13_run box5091_10_gram13_left_eq box5091_10_gram13_right_eq box5091_10_gram14_checked box5091_10_gram21_checked

private def box5091_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_10_gram12_right.bind (run row5091Orientation.signs 4 0x75a885a785768765))).map Grid.toRows)
private def box5091_10_gram22_run0 : Option (Grid 12) := box5091_10_gram22_run0Rows.map Grid.ofRows
private theorem box5091_10_gram22_run0_eq : (box5091_10_gram12_right.bind (run row5091Orientation.signs 4 0x75a885a785768765)) = box5091_10_gram22_run0 := by decide +kernel

private theorem box5091_10_gram22_run : box5091_10_gram12_right.bind (run row5091Orientation.signs 4 0x75a885a785768765) = box5091_10_gram22_run0 :=
  box5091_10_gram22_run0_eq

def box5091_10_gram22 : Tree 12 := .close 4 0x75a885a785768765
private theorem box5091_10_gram22_checked : box5091_10_gram22.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box5091_10_gram22_run (by decide +kernel)

def box5091_10_gram12 : Tree 12 := .split 19 0x321060322130321032612130321032612130321032612130321085a765728762326121303210 5 6 (78334419847556) box5091_10_gram13 box5091_10_gram22
private theorem box5091_10_gram12_checked : box5091_10_gram12.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box5091_10_gram12_run box5091_10_gram12_left_eq box5091_10_gram12_right_eq box5091_10_gram13_checked box5091_10_gram22_checked

def box5091_10_gram0 : Tree 12 := .split 14 0x40312130321065b24381326121303210b5a974835163326121303210 6 7 (115666655431249) box5091_10_gram1 box5091_10_gram12
private theorem box5091_10_gram0_checked : box5091_10_gram0.checkToFrom row5091Orientation.signs (fun _ => false) box5091_10_start = true :=
  Tree.checkToFrom_split_eq box5091_10_gram0_run box5091_10_gram0_left_eq box5091_10_gram0_right_eq box5091_10_gram1_checked box5091_10_gram12_checked

def box5091_10 : CoherenceTree 12 := .box box5091_10_gram0

theorem box5091_10_checked : box5091_10.withAngles row5091Pattern row5091Orientation.signs row5091Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5091Pattern) (s := row5091Orientation.signs) (cuts := row5091Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box5091_10_gram0)
    box5091_10_start_eq box5091_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
