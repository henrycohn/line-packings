module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box07.Bounds

/-! # Gram checks for row 5188 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_7_gram2_run : box5188_7_gram1_left.bind (run row5188Orientation.signs 0 0x0) = box5188_7_gram1_left :=
  run_from_zero row5188Orientation.signs 0 box5188_7_gram1_left

private def box5188_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram1_left 0 0 2 9 (67545793703079) false).map Grid.toRows)
private def box5188_7_gram2_left : Option (Grid 12) := box5188_7_gram2_leftRows.map Grid.ofRows
private theorem box5188_7_gram2_left_eq : splitChild? row5188Orientation.signs box5188_7_gram1_left 0 0 2 9 (67545793703079) false = box5188_7_gram2_left := by decide +kernel

private def box5188_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram1_left 0 0 2 9 (67545793703079) true).map Grid.toRows)
private def box5188_7_gram2_right : Option (Grid 12) := box5188_7_gram2_rightRows.map Grid.ofRows
private theorem box5188_7_gram2_right_eq : splitChild? row5188Orientation.signs box5188_7_gram1_left 0 0 2 9 (67545793703079) true = box5188_7_gram2_right := by decide +kernel

private def box5188_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram2_left.bind (run row5188Orientation.signs 1 0x7295))).map Grid.toRows)
private def box5188_7_gram3_run0 : Option (Grid 12) := box5188_7_gram3_run0Rows.map Grid.ofRows
private theorem box5188_7_gram3_run0_eq : (box5188_7_gram2_left.bind (run row5188Orientation.signs 1 0x7295)) = box5188_7_gram3_run0 := by decide +kernel

private theorem box5188_7_gram3_run : box5188_7_gram2_left.bind (run row5188Orientation.signs 1 0x7295) = box5188_7_gram3_run0 :=
  box5188_7_gram3_run0_eq

private def box5188_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram3_run0 0 0 3 9 (-151245148180057) false).map Grid.toRows)
private def box5188_7_gram3_left : Option (Grid 12) := box5188_7_gram3_leftRows.map Grid.ofRows
private theorem box5188_7_gram3_left_eq : splitChild? row5188Orientation.signs box5188_7_gram3_run0 0 0 3 9 (-151245148180057) false = box5188_7_gram3_left := by decide +kernel

private def box5188_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram3_run0 0 0 3 9 (-151245148180057) true).map Grid.toRows)
private def box5188_7_gram3_right : Option (Grid 12) := box5188_7_gram3_rightRows.map Grid.ofRows
private theorem box5188_7_gram3_right_eq : splitChild? row5188Orientation.signs box5188_7_gram3_run0 0 0 3 9 (-151245148180057) true = box5188_7_gram3_right := by decide +kernel

private def box5188_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram3_left.bind (run row5188Orientation.signs 8 0x64b9b3973297769342936173913272619631962193212130321032977693617371639132726196219321213032103297769361737163913272619621932121303210329776936173913272619621932121303210329776936173716391327261962193212130329776936173716391327261962193212130321032977693617371639132726132619621932121303210769361737163913232619621932121303210769332619621617376937143643140319621932143979132))).map Grid.toRows)
private def box5188_7_gram4_run0 : Option (Grid 12) := box5188_7_gram4_run0Rows.map Grid.ofRows
private theorem box5188_7_gram4_run0_eq : (box5188_7_gram3_left.bind (run row5188Orientation.signs 8 0x64b9b3973297769342936173913272619631962193212130321032977693617371639132726196219321213032103297769361737163913272619621932121303210329776936173913272619621932121303210329776936173716391327261962193212130329776936173716391327261962193212130321032977693617371639132726132619621932121303210769361737163913232619621932121303210769332619621617376937143643140319621932143979132)) = box5188_7_gram4_run0 := by decide +kernel

private def box5188_7_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram4_run0.bind (run row5188Orientation.signs 8 0x64b9b39732977693429361739132726196319621932121303210329776936173716391327261962193212130321032977693617371639132726196219321213032103297769361739132726196219321213032103297769361737163913272619621932121303297769361737163913272619621932121303210329776936173716391327261326196219321213032107693617371639132326196219321213032107693326196216173))).map Grid.toRows)
private def box5188_7_gram4_run8 : Option (Grid 12) := box5188_7_gram4_run8Rows.map Grid.ofRows
private theorem box5188_7_gram4_run8_eq : (box5188_7_gram4_run0.bind (run row5188Orientation.signs 8 0x64b9b39732977693429361739132726196319621932121303210329776936173716391327261962193212130321032977693617371639132726196219321213032103297769361739132726196219321213032103297769361737163913272619621932121303297769361737163913272619621932121303210329776936173716391327261326196219321213032107693617371639132326196219321213032107693326196216173)) = box5188_7_gram4_run8 := by decide +kernel

private def box5188_7_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram4_run8.bind (run row5188Orientation.signs 8 0x64b9b397329776934293617391327261963196219321213032103297769361737163913272619621932121303210329776936173716391327261962193212130321032977693617391327261962193212130321032977693617371639132726196219321213032977693617371639132726196219321213032103297769361737163913272613261962193212130321076936173716391323261))).map Grid.toRows)
private def box5188_7_gram4_run16 : Option (Grid 12) := box5188_7_gram4_run16Rows.map Grid.ofRows
private theorem box5188_7_gram4_run16_eq : (box5188_7_gram4_run8.bind (run row5188Orientation.signs 8 0x64b9b397329776934293617391327261963196219321213032103297769361737163913272619621932121303210329776936173716391327261962193212130321032977693617391327261962193212130321032977693617371639132726196219321213032977693617371639132726196219321213032103297769361737163913272613261962193212130321076936173716391323261)) = box5188_7_gram4_run16 := by decide +kernel

private def box5188_7_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram4_run16.bind (run row5188Orientation.signs 8 0x64b9b3973297769342936173913272619631962193212130321032977693617371639132726196219321213032103297769361737163913272619621932121303210329776936173913272619621932121303210329776936173716391327261962193212130329776936173716391327261962193212130321032977693617371639132726132619621))).map Grid.toRows)
private def box5188_7_gram4_run24 : Option (Grid 12) := box5188_7_gram4_run24Rows.map Grid.ofRows
private theorem box5188_7_gram4_run24_eq : (box5188_7_gram4_run16.bind (run row5188Orientation.signs 8 0x64b9b3973297769342936173913272619631962193212130321032977693617371639132726196219321213032103297769361737163913272619621932121303210329776936173913272619621932121303210329776936173716391327261962193212130329776936173716391327261962193212130321032977693617371639132726132619621)) = box5188_7_gram4_run24 := by decide +kernel

private def box5188_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram4_run24.bind (run row5188Orientation.signs 8 0x64b9b39732977693429361739132726196319621932121303210329776936173716391327261962193212130321032977693617371639132726196219321213032103297769361739132726196219321213032103297769361737163913272619621932121303297769361737163913272619621932121303210))).map Grid.toRows)
private def box5188_7_gram4_run32 : Option (Grid 12) := box5188_7_gram4_run32Rows.map Grid.ofRows
private theorem box5188_7_gram4_run32_eq : (box5188_7_gram4_run24.bind (run row5188Orientation.signs 8 0x64b9b39732977693429361739132726196319621932121303210329776936173716391327261962193212130321032977693617371639132726196219321213032103297769361739132726196219321213032103297769361737163913272619621932121303297769361737163913272619621932121303210)) = box5188_7_gram4_run32 := by decide +kernel

private def box5188_7_gram4_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram4_run32.bind (run row5188Orientation.signs 8 0x64b9b397329776934293617391327261963196219321213032103297769361737163913272619621932121303210329776936173716391327261962193212130321032977693617391327261962193212130321032977693617371639132726196219321213032977693))).map Grid.toRows)
private def box5188_7_gram4_run40 : Option (Grid 12) := box5188_7_gram4_run40Rows.map Grid.ofRows
private theorem box5188_7_gram4_run40_eq : (box5188_7_gram4_run32.bind (run row5188Orientation.signs 8 0x64b9b397329776934293617391327261963196219321213032103297769361737163913272619621932121303210329776936173716391327261962193212130321032977693617391327261962193212130321032977693617371639132726196219321213032977693)) = box5188_7_gram4_run40 := by decide +kernel

private def box5188_7_gram4_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram4_run40.bind (run row5188Orientation.signs 8 0x64b9b3973297769342936173913272619631962193212130321032977693617371639132726196219321213032103297769361737163913272619621932121303210329776936173913272619621932121303210329776936173))).map Grid.toRows)
private def box5188_7_gram4_run48 : Option (Grid 12) := box5188_7_gram4_run48Rows.map Grid.ofRows
private theorem box5188_7_gram4_run48_eq : (box5188_7_gram4_run40.bind (run row5188Orientation.signs 8 0x64b9b3973297769342936173913272619631962193212130321032977693617371639132726196219321213032103297769361737163913272619621932121303210329776936173913272619621932121303210329776936173)) = box5188_7_gram4_run48 := by decide +kernel

private def box5188_7_gram4_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram4_run48.bind (run row5188Orientation.signs 8 0x64b9b39732977693429361739132726196319621932121303210329776936173716391327261962193212130321032977693617371639132726196219321213032103297769361739132))).map Grid.toRows)
private def box5188_7_gram4_run56 : Option (Grid 12) := box5188_7_gram4_run56Rows.map Grid.ofRows
private theorem box5188_7_gram4_run56_eq : (box5188_7_gram4_run48.bind (run row5188Orientation.signs 8 0x64b9b39732977693429361739132726196319621932121303210329776936173716391327261962193212130321032977693617371639132726196219321213032103297769361739132)) = box5188_7_gram4_run56 := by decide +kernel

private def box5188_7_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram4_run56.bind (run row5188Orientation.signs 8 0x64b9b397329776934293617391327261963196219321213032103297769361737163913272619621932121303210329776936173716391327261))).map Grid.toRows)
private def box5188_7_gram4_run64 : Option (Grid 12) := box5188_7_gram4_run64Rows.map Grid.ofRows
private theorem box5188_7_gram4_run64_eq : (box5188_7_gram4_run56.bind (run row5188Orientation.signs 8 0x64b9b397329776934293617391327261963196219321213032103297769361737163913272619621932121303210329776936173716391327261)) = box5188_7_gram4_run64 := by decide +kernel

private def box5188_7_gram4_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram4_run64.bind (run row5188Orientation.signs 8 0x64b9b3973297769342936173913272619631962193212130321032977693617371639132726196219321))).map Grid.toRows)
private def box5188_7_gram4_run72 : Option (Grid 12) := box5188_7_gram4_run72Rows.map Grid.ofRows
private theorem box5188_7_gram4_run72_eq : (box5188_7_gram4_run64.bind (run row5188Orientation.signs 8 0x64b9b3973297769342936173913272619631962193212130321032977693617371639132726196219321)) = box5188_7_gram4_run72 := by decide +kernel

private def box5188_7_gram4_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram4_run72.bind (run row5188Orientation.signs 8 0x64b9b39732977693429361739132726196319621932121303210))).map Grid.toRows)
private def box5188_7_gram4_run80 : Option (Grid 12) := box5188_7_gram4_run80Rows.map Grid.ofRows
private theorem box5188_7_gram4_run80_eq : (box5188_7_gram4_run72.bind (run row5188Orientation.signs 8 0x64b9b39732977693429361739132726196319621932121303210)) = box5188_7_gram4_run80 := by decide +kernel

private def box5188_7_gram4_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram4_run80.bind (run row5188Orientation.signs 5 0x64b9b397329776934293))).map Grid.toRows)
private def box5188_7_gram4_run88 : Option (Grid 12) := box5188_7_gram4_run88Rows.map Grid.ofRows
private theorem box5188_7_gram4_run88_eq : (box5188_7_gram4_run80.bind (run row5188Orientation.signs 5 0x64b9b397329776934293)) = box5188_7_gram4_run88 := by decide +kernel

private theorem box5188_7_gram4_run : box5188_7_gram3_left.bind (run row5188Orientation.signs 93 0x64b9b3973297769342936173913272619631962193212130321032977693617371639132726196219321213032103297769361737163913272619621932121303210329776936173913272619621932121303210329776936173716391327261962193212130329776936173716391327261962193212130321032977693617371639132726132619621932121303210769361737163913232619621932121303210769332619621617376937143643140319621932143979132) = box5188_7_gram4_run88 :=
  run_from_eq row5188Orientation.signs 8 85 0x64b9b3973297769342936173913272619631962193212130321032977693617371639132726196219321213032103297769361737163913272619621932121303210329776936173913272619621932121303210329776936173716391327261962193212130329776936173716391327261962193212130321032977693617371639132726132619621932121303210769361737163913232619621932121303210769332619621617376937143643140319621932143979132 box5188_7_gram4_run0_eq (run_from_eq row5188Orientation.signs 8 77 0x64b9b39732977693429361739132726196319621932121303210329776936173716391327261962193212130321032977693617371639132726196219321213032103297769361739132726196219321213032103297769361737163913272619621932121303297769361737163913272619621932121303210329776936173716391327261326196219321213032107693617371639132326196219321213032107693326196216173 box5188_7_gram4_run8_eq (run_from_eq row5188Orientation.signs 8 69 0x64b9b397329776934293617391327261963196219321213032103297769361737163913272619621932121303210329776936173716391327261962193212130321032977693617391327261962193212130321032977693617371639132726196219321213032977693617371639132726196219321213032103297769361737163913272613261962193212130321076936173716391323261 box5188_7_gram4_run16_eq (run_from_eq row5188Orientation.signs 8 61 0x64b9b3973297769342936173913272619631962193212130321032977693617371639132726196219321213032103297769361737163913272619621932121303210329776936173913272619621932121303210329776936173716391327261962193212130329776936173716391327261962193212130321032977693617371639132726132619621 box5188_7_gram4_run24_eq (run_from_eq row5188Orientation.signs 8 53 0x64b9b39732977693429361739132726196319621932121303210329776936173716391327261962193212130321032977693617371639132726196219321213032103297769361739132726196219321213032103297769361737163913272619621932121303297769361737163913272619621932121303210 box5188_7_gram4_run32_eq (run_from_eq row5188Orientation.signs 8 45 0x64b9b397329776934293617391327261963196219321213032103297769361737163913272619621932121303210329776936173716391327261962193212130321032977693617391327261962193212130321032977693617371639132726196219321213032977693 box5188_7_gram4_run40_eq (run_from_eq row5188Orientation.signs 8 37 0x64b9b3973297769342936173913272619631962193212130321032977693617371639132726196219321213032103297769361737163913272619621932121303210329776936173913272619621932121303210329776936173 box5188_7_gram4_run48_eq (run_from_eq row5188Orientation.signs 8 29 0x64b9b39732977693429361739132726196319621932121303210329776936173716391327261962193212130321032977693617371639132726196219321213032103297769361739132 box5188_7_gram4_run56_eq (run_from_eq row5188Orientation.signs 8 21 0x64b9b397329776934293617391327261963196219321213032103297769361737163913272619621932121303210329776936173716391327261 box5188_7_gram4_run64_eq (run_from_eq row5188Orientation.signs 8 13 0x64b9b3973297769342936173913272619631962193212130321032977693617371639132726196219321 box5188_7_gram4_run72_eq (run_from_eq row5188Orientation.signs 8 5 0x64b9b39732977693429361739132726196319621932121303210 box5188_7_gram4_run80_eq (box5188_7_gram4_run88_eq)))))))))))

private def box5188_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram4_run88 0 0 2 3 (85592021013786) false).map Grid.toRows)
private def box5188_7_gram4_left : Option (Grid 12) := box5188_7_gram4_leftRows.map Grid.ofRows
private theorem box5188_7_gram4_left_eq : splitChild? row5188Orientation.signs box5188_7_gram4_run88 0 0 2 3 (85592021013786) false = box5188_7_gram4_left := by decide +kernel

private def box5188_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram4_run88 0 0 2 3 (85592021013786) true).map Grid.toRows)
private def box5188_7_gram4_right : Option (Grid 12) := box5188_7_gram4_rightRows.map Grid.ofRows
private theorem box5188_7_gram4_right_eq : splitChild? row5188Orientation.signs box5188_7_gram4_run88 0 0 2 3 (85592021013786) true = box5188_7_gram4_right := by decide +kernel

private def box5188_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram4_left.bind (run row5188Orientation.signs 8 0x643064b940b9b476b076b7937693b06390639643904370436032403240319621762164219321432142302130421064b9b3973297b39672934293714371929132613272619631403196219321432121304210))).map Grid.toRows)
private def box5188_7_gram5_run0 : Option (Grid 12) := box5188_7_gram5_run0Rows.map Grid.ofRows
private theorem box5188_7_gram5_run0_eq : (box5188_7_gram4_left.bind (run row5188Orientation.signs 8 0x643064b940b9b476b076b7937693b06390639643904370436032403240319621762164219321432142302130421064b9b3973297b39672934293714371929132613272619631403196219321432121304210)) = box5188_7_gram5_run0 := by decide +kernel

private def box5188_7_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram5_run0.bind (run row5188Orientation.signs 8 0x643064b940b9b476b076b7937693b06390639643904370436032403240319621762164219321432142302130421064b9b3973297b396729342937143719291326132))).map Grid.toRows)
private def box5188_7_gram5_run8 : Option (Grid 12) := box5188_7_gram5_run8Rows.map Grid.ofRows
private theorem box5188_7_gram5_run8_eq : (box5188_7_gram5_run0.bind (run row5188Orientation.signs 8 0x643064b940b9b476b076b7937693b06390639643904370436032403240319621762164219321432142302130421064b9b3973297b396729342937143719291326132)) = box5188_7_gram5_run8 := by decide +kernel

private def box5188_7_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram5_run8.bind (run row5188Orientation.signs 8 0x643064b940b9b476b076b7937693b06390639643904370436032403240319621762164219321432142302130421064b9b397))).map Grid.toRows)
private def box5188_7_gram5_run16 : Option (Grid 12) := box5188_7_gram5_run16Rows.map Grid.ofRows
private theorem box5188_7_gram5_run16_eq : (box5188_7_gram5_run8.bind (run row5188Orientation.signs 8 0x643064b940b9b476b076b7937693b06390639643904370436032403240319621762164219321432142302130421064b9b397)) = box5188_7_gram5_run16 := by decide +kernel

private def box5188_7_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram5_run16.bind (run row5188Orientation.signs 8 0x643064b940b9b476b076b7937693b063906396439043704360324032403196217621))).map Grid.toRows)
private def box5188_7_gram5_run24 : Option (Grid 12) := box5188_7_gram5_run24Rows.map Grid.ofRows
private theorem box5188_7_gram5_run24_eq : (box5188_7_gram5_run16.bind (run row5188Orientation.signs 8 0x643064b940b9b476b076b7937693b063906396439043704360324032403196217621)) = box5188_7_gram5_run24 := by decide +kernel

private def box5188_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram5_run24.bind (run row5188Orientation.signs 8 0x643064b940b9b476b076b7937693b0639063))).map Grid.toRows)
private def box5188_7_gram5_run32 : Option (Grid 12) := box5188_7_gram5_run32Rows.map Grid.ofRows
private theorem box5188_7_gram5_run32_eq : (box5188_7_gram5_run24.bind (run row5188Orientation.signs 8 0x643064b940b9b476b076b7937693b0639063)) = box5188_7_gram5_run32 := by decide +kernel

private def box5188_7_gram5_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram5_run32.bind (run row5188Orientation.signs 1 0x6430))).map Grid.toRows)
private def box5188_7_gram5_run40 : Option (Grid 12) := box5188_7_gram5_run40Rows.map Grid.ofRows
private theorem box5188_7_gram5_run40_eq : (box5188_7_gram5_run32.bind (run row5188Orientation.signs 1 0x6430)) = box5188_7_gram5_run40 := by decide +kernel

private theorem box5188_7_gram5_run : box5188_7_gram4_left.bind (run row5188Orientation.signs 41 0x643064b940b9b476b076b7937693b06390639643904370436032403240319621762164219321432142302130421064b9b3973297b39672934293714371929132613272619631403196219321432121304210) = box5188_7_gram5_run40 :=
  run_from_eq row5188Orientation.signs 8 33 0x643064b940b9b476b076b7937693b06390639643904370436032403240319621762164219321432142302130421064b9b3973297b39672934293714371929132613272619631403196219321432121304210 box5188_7_gram5_run0_eq (run_from_eq row5188Orientation.signs 8 25 0x643064b940b9b476b076b7937693b06390639643904370436032403240319621762164219321432142302130421064b9b3973297b396729342937143719291326132 box5188_7_gram5_run8_eq (run_from_eq row5188Orientation.signs 8 17 0x643064b940b9b476b076b7937693b06390639643904370436032403240319621762164219321432142302130421064b9b397 box5188_7_gram5_run16_eq (run_from_eq row5188Orientation.signs 8 9 0x643064b940b9b476b076b7937693b063906396439043704360324032403196217621 box5188_7_gram5_run24_eq (run_from_eq row5188Orientation.signs 8 1 0x643064b940b9b476b076b7937693b0639063 box5188_7_gram5_run32_eq (box5188_7_gram5_run40_eq)))))

def box5188_7_gram5 : Tree 12 := .close 41 0x643064b940b9b476b076b7937693b06390639643904370436032403240319621762164219321432142302130421064b9b3973297b39672934293714371929132613272619631403196219321432121304210
private theorem box5188_7_gram5_checked : box5188_7_gram5.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box5188_7_gram5_run (by decide +kernel)

private def box5188_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram4_right.bind (run row5188Orientation.signs 8 0x64b9b476b485b793769354939643764343929342534296216421423021304210))).map Grid.toRows)
private def box5188_7_gram6_run0 : Option (Grid 12) := box5188_7_gram6_run0Rows.map Grid.ofRows
private theorem box5188_7_gram6_run0_eq : (box5188_7_gram4_right.bind (run row5188Orientation.signs 8 0x64b9b476b485b793769354939643764343929342534296216421423021304210)) = box5188_7_gram6_run0 := by decide +kernel

private def box5188_7_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram6_run0.bind (run row5188Orientation.signs 8 0x64b9b476b485b7937693549396437643))).map Grid.toRows)
private def box5188_7_gram6_run8 : Option (Grid 12) := box5188_7_gram6_run8Rows.map Grid.ofRows
private theorem box5188_7_gram6_run8_eq : (box5188_7_gram6_run0.bind (run row5188Orientation.signs 8 0x64b9b476b485b7937693549396437643)) = box5188_7_gram6_run8 := by decide +kernel

private theorem box5188_7_gram6_run : box5188_7_gram4_right.bind (run row5188Orientation.signs 16 0x64b9b476b485b793769354939643764343929342534296216421423021304210) = box5188_7_gram6_run8 :=
  run_from_eq row5188Orientation.signs 8 8 0x64b9b476b485b793769354939643764343929342534296216421423021304210 box5188_7_gram6_run0_eq (box5188_7_gram6_run8_eq)

def box5188_7_gram6 : Tree 12 := .close 16 0x64b9b476b485b793769354939643764343929342534296216421423021304210
private theorem box5188_7_gram6_checked : box5188_7_gram6.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box5188_7_gram6_run (by decide +kernel)

def box5188_7_gram4 : Tree 12 := .split 93 0x64b9b3973297769342936173913272619631962193212130321032977693617371639132726196219321213032103297769361737163913272619621932121303210329776936173913272619621932121303210329776936173716391327261962193212130329776936173716391327261962193212130321032977693617371639132726132619621932121303210769361737163913232619621932121303210769332619621617376937143643140319621932143979132 2 3 (85592021013786) box5188_7_gram5 box5188_7_gram6
private theorem box5188_7_gram4_checked : box5188_7_gram4.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box5188_7_gram4_run box5188_7_gram4_left_eq box5188_7_gram4_right_eq box5188_7_gram5_checked box5188_7_gram6_checked

private theorem box5188_7_gram7_run : box5188_7_gram3_right.bind (run row5188Orientation.signs 0 0x0) = box5188_7_gram3_right :=
  run_from_zero row5188Orientation.signs 0 box5188_7_gram3_right

private def box5188_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram3_right 0 0 2 3 (81964125010849) false).map Grid.toRows)
private def box5188_7_gram7_left : Option (Grid 12) := box5188_7_gram7_leftRows.map Grid.ofRows
private theorem box5188_7_gram7_left_eq : splitChild? row5188Orientation.signs box5188_7_gram3_right 0 0 2 3 (81964125010849) false = box5188_7_gram7_left := by decide +kernel

private def box5188_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram3_right 0 0 2 3 (81964125010849) true).map Grid.toRows)
private def box5188_7_gram7_right : Option (Grid 12) := box5188_7_gram7_rightRows.map Grid.ofRows
private theorem box5188_7_gram7_right_eq : splitChild? row5188Orientation.signs box5188_7_gram3_right 0 0 2 3 (81964125010849) true = box5188_7_gram7_right := by decide +kernel

private def box5188_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram7_left.bind (run row5188Orientation.signs 3 0x536272937230))).map Grid.toRows)
private def box5188_7_gram8_run0 : Option (Grid 12) := box5188_7_gram8_run0Rows.map Grid.ofRows
private theorem box5188_7_gram8_run0_eq : (box5188_7_gram7_left.bind (run row5188Orientation.signs 3 0x536272937230)) = box5188_7_gram8_run0 := by decide +kernel

private theorem box5188_7_gram8_run : box5188_7_gram7_left.bind (run row5188Orientation.signs 3 0x536272937230) = box5188_7_gram8_run0 :=
  box5188_7_gram8_run0_eq

private def box5188_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram8_run0 0 0 2 9 (44346197587929) false).map Grid.toRows)
private def box5188_7_gram8_left : Option (Grid 12) := box5188_7_gram8_leftRows.map Grid.ofRows
private theorem box5188_7_gram8_left_eq : splitChild? row5188Orientation.signs box5188_7_gram8_run0 0 0 2 9 (44346197587929) false = box5188_7_gram8_left := by decide +kernel

private def box5188_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram8_run0 0 0 2 9 (44346197587929) true).map Grid.toRows)
private def box5188_7_gram8_right : Option (Grid 12) := box5188_7_gram8_rightRows.map Grid.ofRows
private theorem box5188_7_gram8_right_eq : splitChild? row5188Orientation.signs box5188_7_gram8_run0 0 0 2 9 (44346197587929) true = box5188_7_gram8_right := by decide +kernel

private def box5188_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram8_left.bind (run row5188Orientation.signs 8 0x615261325132213053973297729575925192))).map Grid.toRows)
private def box5188_7_gram9_run0 : Option (Grid 12) := box5188_7_gram9_run0Rows.map Grid.ofRows
private theorem box5188_7_gram9_run0_eq : (box5188_7_gram8_left.bind (run row5188Orientation.signs 8 0x615261325132213053973297729575925192)) = box5188_7_gram9_run0 := by decide +kernel

private def box5188_7_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram9_run0.bind (run row5188Orientation.signs 1 0x6152))).map Grid.toRows)
private def box5188_7_gram9_run8 : Option (Grid 12) := box5188_7_gram9_run8Rows.map Grid.ofRows
private theorem box5188_7_gram9_run8_eq : (box5188_7_gram9_run0.bind (run row5188Orientation.signs 1 0x6152)) = box5188_7_gram9_run8 := by decide +kernel

private theorem box5188_7_gram9_run : box5188_7_gram8_left.bind (run row5188Orientation.signs 9 0x615261325132213053973297729575925192) = box5188_7_gram9_run8 :=
  run_from_eq row5188Orientation.signs 8 1 0x615261325132213053973297729575925192 box5188_7_gram9_run0_eq (box5188_7_gram9_run8_eq)

def box5188_7_gram9 : Tree 12 := .close 9 0x615261325132213053973297729575925192
private theorem box5188_7_gram9_checked : box5188_7_gram9.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box5188_7_gram9_run (by decide +kernel)

private def box5188_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram8_right.bind (run row5188Orientation.signs 2 0x32977295))).map Grid.toRows)
private def box5188_7_gram10_run0 : Option (Grid 12) := box5188_7_gram10_run0Rows.map Grid.ofRows
private theorem box5188_7_gram10_run0_eq : (box5188_7_gram8_right.bind (run row5188Orientation.signs 2 0x32977295)) = box5188_7_gram10_run0 := by decide +kernel

private theorem box5188_7_gram10_run : box5188_7_gram8_right.bind (run row5188Orientation.signs 2 0x32977295) = box5188_7_gram10_run0 :=
  box5188_7_gram10_run0_eq

def box5188_7_gram10 : Tree 12 := .close 2 0x32977295
private theorem box5188_7_gram10_checked : box5188_7_gram10.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box5188_7_gram10_run (by decide +kernel)

def box5188_7_gram8 : Tree 12 := .split 3 0x536272937230 2 9 (44346197587929) box5188_7_gram9 box5188_7_gram10
private theorem box5188_7_gram8_checked : box5188_7_gram8.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box5188_7_gram8_run box5188_7_gram8_left_eq box5188_7_gram8_right_eq box5188_7_gram9_checked box5188_7_gram10_checked

private def box5188_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram7_right.bind (run row5188Orientation.signs 8 0x416261525132642164b95397b453754354925362432142305397b39675614031962165214321647064304230213051203210769351925062913260326431403196214321213042103210429391322130))).map Grid.toRows)
private def box5188_7_gram11_run0 : Option (Grid 12) := box5188_7_gram11_run0Rows.map Grid.ofRows
private theorem box5188_7_gram11_run0_eq : (box5188_7_gram7_right.bind (run row5188Orientation.signs 8 0x416261525132642164b95397b453754354925362432142305397b39675614031962165214321647064304230213051203210769351925062913260326431403196214321213042103210429391322130)) = box5188_7_gram11_run0 := by decide +kernel

private def box5188_7_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram11_run0.bind (run row5188Orientation.signs 8 0x416261525132642164b95397b453754354925362432142305397b396756140319621652143216470643042302130512032107693519250629132603264314031))).map Grid.toRows)
private def box5188_7_gram11_run8 : Option (Grid 12) := box5188_7_gram11_run8Rows.map Grid.ofRows
private theorem box5188_7_gram11_run8_eq : (box5188_7_gram11_run0.bind (run row5188Orientation.signs 8 0x416261525132642164b95397b453754354925362432142305397b396756140319621652143216470643042302130512032107693519250629132603264314031)) = box5188_7_gram11_run8 := by decide +kernel

private def box5188_7_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram11_run8.bind (run row5188Orientation.signs 8 0x416261525132642164b95397b453754354925362432142305397b3967561403196216521432164706430423021305120))).map Grid.toRows)
private def box5188_7_gram11_run16 : Option (Grid 12) := box5188_7_gram11_run16Rows.map Grid.ofRows
private theorem box5188_7_gram11_run16_eq : (box5188_7_gram11_run8.bind (run row5188Orientation.signs 8 0x416261525132642164b95397b453754354925362432142305397b3967561403196216521432164706430423021305120)) = box5188_7_gram11_run16 := by decide +kernel

private def box5188_7_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram11_run16.bind (run row5188Orientation.signs 8 0x416261525132642164b95397b453754354925362432142305397b39675614031))).map Grid.toRows)
private def box5188_7_gram11_run24 : Option (Grid 12) := box5188_7_gram11_run24Rows.map Grid.ofRows
private theorem box5188_7_gram11_run24_eq : (box5188_7_gram11_run16.bind (run row5188Orientation.signs 8 0x416261525132642164b95397b453754354925362432142305397b39675614031)) = box5188_7_gram11_run24 := by decide +kernel

private def box5188_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram11_run24.bind (run row5188Orientation.signs 8 0x416261525132642164b95397b4537543))).map Grid.toRows)
private def box5188_7_gram11_run32 : Option (Grid 12) := box5188_7_gram11_run32Rows.map Grid.ofRows
private theorem box5188_7_gram11_run32_eq : (box5188_7_gram11_run24.bind (run row5188Orientation.signs 8 0x416261525132642164b95397b4537543)) = box5188_7_gram11_run32 := by decide +kernel

private theorem box5188_7_gram11_run : box5188_7_gram7_right.bind (run row5188Orientation.signs 40 0x416261525132642164b95397b453754354925362432142305397b39675614031962165214321647064304230213051203210769351925062913260326431403196214321213042103210429391322130) = box5188_7_gram11_run32 :=
  run_from_eq row5188Orientation.signs 8 32 0x416261525132642164b95397b453754354925362432142305397b39675614031962165214321647064304230213051203210769351925062913260326431403196214321213042103210429391322130 box5188_7_gram11_run0_eq (run_from_eq row5188Orientation.signs 8 24 0x416261525132642164b95397b453754354925362432142305397b396756140319621652143216470643042302130512032107693519250629132603264314031 box5188_7_gram11_run8_eq (run_from_eq row5188Orientation.signs 8 16 0x416261525132642164b95397b453754354925362432142305397b3967561403196216521432164706430423021305120 box5188_7_gram11_run16_eq (run_from_eq row5188Orientation.signs 8 8 0x416261525132642164b95397b453754354925362432142305397b39675614031 box5188_7_gram11_run24_eq (box5188_7_gram11_run32_eq))))

def box5188_7_gram11 : Tree 12 := .close 40 0x416261525132642164b95397b453754354925362432142305397b39675614031962165214321647064304230213051203210769351925062913260326431403196214321213042103210429391322130
private theorem box5188_7_gram11_checked : box5188_7_gram11.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box5188_7_gram11_run (by decide +kernel)

def box5188_7_gram7 : Tree 12 := .split 0 0x0 2 3 (81964125010849) box5188_7_gram8 box5188_7_gram11
private theorem box5188_7_gram7_checked : box5188_7_gram7.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box5188_7_gram7_run box5188_7_gram7_left_eq box5188_7_gram7_right_eq box5188_7_gram8_checked box5188_7_gram11_checked

def box5188_7_gram3 : Tree 12 := .split 1 0x7295 3 9 (-151245148180057) box5188_7_gram4 box5188_7_gram7
private theorem box5188_7_gram3_checked : box5188_7_gram3.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box5188_7_gram3_run box5188_7_gram3_left_eq box5188_7_gram3_right_eq box5188_7_gram4_checked box5188_7_gram7_checked

private def box5188_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram2_right.bind (run row5188Orientation.signs 8 0x4210403143214210714340314321421040314321421040314321421096217295429591329321))).map Grid.toRows)
private def box5188_7_gram12_run0 : Option (Grid 12) := box5188_7_gram12_run0Rows.map Grid.ofRows
private theorem box5188_7_gram12_run0_eq : (box5188_7_gram2_right.bind (run row5188Orientation.signs 8 0x4210403143214210714340314321421040314321421040314321421096217295429591329321)) = box5188_7_gram12_run0 := by decide +kernel

private def box5188_7_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram12_run0.bind (run row5188Orientation.signs 8 0x42104031432142107143403143214210403143214210))).map Grid.toRows)
private def box5188_7_gram12_run8 : Option (Grid 12) := box5188_7_gram12_run8Rows.map Grid.ofRows
private theorem box5188_7_gram12_run8_eq : (box5188_7_gram12_run0.bind (run row5188Orientation.signs 8 0x42104031432142107143403143214210403143214210)) = box5188_7_gram12_run8 := by decide +kernel

private def box5188_7_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram12_run8.bind (run row5188Orientation.signs 3 0x421040314321))).map Grid.toRows)
private def box5188_7_gram12_run16 : Option (Grid 12) := box5188_7_gram12_run16Rows.map Grid.ofRows
private theorem box5188_7_gram12_run16_eq : (box5188_7_gram12_run8.bind (run row5188Orientation.signs 3 0x421040314321)) = box5188_7_gram12_run16 := by decide +kernel

private theorem box5188_7_gram12_run : box5188_7_gram2_right.bind (run row5188Orientation.signs 19 0x4210403143214210714340314321421040314321421040314321421096217295429591329321) = box5188_7_gram12_run16 :=
  run_from_eq row5188Orientation.signs 8 11 0x4210403143214210714340314321421040314321421040314321421096217295429591329321 box5188_7_gram12_run0_eq (run_from_eq row5188Orientation.signs 8 3 0x42104031432142107143403143214210403143214210 box5188_7_gram12_run8_eq (box5188_7_gram12_run16_eq))

private def box5188_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram12_run16 0 0 3 9 (-147368591720832) false).map Grid.toRows)
private def box5188_7_gram12_left : Option (Grid 12) := box5188_7_gram12_leftRows.map Grid.ofRows
private theorem box5188_7_gram12_left_eq : splitChild? row5188Orientation.signs box5188_7_gram12_run16 0 0 3 9 (-147368591720832) false = box5188_7_gram12_left := by decide +kernel

private def box5188_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram12_run16 0 0 3 9 (-147368591720832) true).map Grid.toRows)
private def box5188_7_gram12_right : Option (Grid 12) := box5188_7_gram12_rightRows.map Grid.ofRows
private theorem box5188_7_gram12_right_eq : splitChild? row5188Orientation.signs box5188_7_gram12_run16 0 0 3 9 (-147368591720832) true = box5188_7_gram12_right := by decide +kernel

private def box5188_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram12_left.bind (run row5188Orientation.signs 8 0x32977295726132419321754021303297769361739163716371435492509272613241403196214021439776934293916390639631))).map Grid.toRows)
private def box5188_7_gram13_run0 : Option (Grid 12) := box5188_7_gram13_run0Rows.map Grid.ofRows
private theorem box5188_7_gram13_run0_eq : (box5188_7_gram12_left.bind (run row5188Orientation.signs 8 0x32977295726132419321754021303297769361739163716371435492509272613241403196214021439776934293916390639631)) = box5188_7_gram13_run0 := by decide +kernel

private def box5188_7_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram13_run0.bind (run row5188Orientation.signs 8 0x329772957261324193217540213032977693617391637163714354925092726132414031))).map Grid.toRows)
private def box5188_7_gram13_run8 : Option (Grid 12) := box5188_7_gram13_run8Rows.map Grid.ofRows
private theorem box5188_7_gram13_run8_eq : (box5188_7_gram13_run0.bind (run row5188Orientation.signs 8 0x329772957261324193217540213032977693617391637163714354925092726132414031)) = box5188_7_gram13_run8 := by decide +kernel

private def box5188_7_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram13_run8.bind (run row5188Orientation.signs 8 0x3297729572613241932175402130329776936173))).map Grid.toRows)
private def box5188_7_gram13_run16 : Option (Grid 12) := box5188_7_gram13_run16Rows.map Grid.ofRows
private theorem box5188_7_gram13_run16_eq : (box5188_7_gram13_run8.bind (run row5188Orientation.signs 8 0x3297729572613241932175402130329776936173)) = box5188_7_gram13_run16 := by decide +kernel

private def box5188_7_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram13_run16.bind (run row5188Orientation.signs 2 0x32977295))).map Grid.toRows)
private def box5188_7_gram13_run24 : Option (Grid 12) := box5188_7_gram13_run24Rows.map Grid.ofRows
private theorem box5188_7_gram13_run24_eq : (box5188_7_gram13_run16.bind (run row5188Orientation.signs 2 0x32977295)) = box5188_7_gram13_run24 := by decide +kernel

private theorem box5188_7_gram13_run : box5188_7_gram12_left.bind (run row5188Orientation.signs 26 0x32977295726132419321754021303297769361739163716371435492509272613241403196214021439776934293916390639631) = box5188_7_gram13_run24 :=
  run_from_eq row5188Orientation.signs 8 18 0x32977295726132419321754021303297769361739163716371435492509272613241403196214021439776934293916390639631 box5188_7_gram13_run0_eq (run_from_eq row5188Orientation.signs 8 10 0x329772957261324193217540213032977693617391637163714354925092726132414031 box5188_7_gram13_run8_eq (run_from_eq row5188Orientation.signs 8 2 0x3297729572613241932175402130329776936173 box5188_7_gram13_run16_eq (box5188_7_gram13_run24_eq)))

def box5188_7_gram13 : Tree 12 := .close 26 0x32977295726132419321754021303297769361739163716371435492509272613241403196214021439776934293916390639631
private theorem box5188_7_gram13_checked : box5188_7_gram13.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box5188_7_gram13_run (by decide +kernel)

private def box5188_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram12_right.bind (run row5188Orientation.signs 8 0x217672957693617375439243714354925362962176216521432142302130512032103297769342936173913272614031962143214021213042103210329776937293429396737143726140319621762143212130329751936173716350927261539776939063))).map Grid.toRows)
private def box5188_7_gram14_run0 : Option (Grid 12) := box5188_7_gram14_run0Rows.map Grid.ofRows
private theorem box5188_7_gram14_run0_eq : (box5188_7_gram12_right.bind (run row5188Orientation.signs 8 0x217672957693617375439243714354925362962176216521432142302130512032103297769342936173913272614031962143214021213042103210329776937293429396737143726140319621762143212130329751936173716350927261539776939063)) = box5188_7_gram14_run0 := by decide +kernel

private def box5188_7_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram14_run0.bind (run row5188Orientation.signs 8 0x2176729576936173754392437143549253629621762165214321423021305120321032977693429361739132726140319621432140212130421032103297769372934293967371437261403196217621432121303297))).map Grid.toRows)
private def box5188_7_gram14_run8 : Option (Grid 12) := box5188_7_gram14_run8Rows.map Grid.ofRows
private theorem box5188_7_gram14_run8_eq : (box5188_7_gram14_run0.bind (run row5188Orientation.signs 8 0x2176729576936173754392437143549253629621762165214321423021305120321032977693429361739132726140319621432140212130421032103297769372934293967371437261403196217621432121303297)) = box5188_7_gram14_run8 := by decide +kernel

private def box5188_7_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram14_run8.bind (run row5188Orientation.signs 8 0x21767295769361737543924371435492536296217621652143214230213051203210329776934293617391327261403196214321402121304210321032977693729342939673))).map Grid.toRows)
private def box5188_7_gram14_run16 : Option (Grid 12) := box5188_7_gram14_run16Rows.map Grid.ofRows
private theorem box5188_7_gram14_run16_eq : (box5188_7_gram14_run8.bind (run row5188Orientation.signs 8 0x21767295769361737543924371435492536296217621652143214230213051203210329776934293617391327261403196214321402121304210321032977693729342939673)) = box5188_7_gram14_run16 := by decide +kernel

private def box5188_7_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram14_run16.bind (run row5188Orientation.signs 8 0x217672957693617375439243714354925362962176216521432142302130512032103297769342936173913272614031962143214021))).map Grid.toRows)
private def box5188_7_gram14_run24 : Option (Grid 12) := box5188_7_gram14_run24Rows.map Grid.ofRows
private theorem box5188_7_gram14_run24_eq : (box5188_7_gram14_run16.bind (run row5188Orientation.signs 8 0x217672957693617375439243714354925362962176216521432142302130512032103297769342936173913272614031962143214021)) = box5188_7_gram14_run24 := by decide +kernel

private def box5188_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram14_run24.bind (run row5188Orientation.signs 8 0x2176729576936173754392437143549253629621762165214321423021305120321032977693))).map Grid.toRows)
private def box5188_7_gram14_run32 : Option (Grid 12) := box5188_7_gram14_run32Rows.map Grid.ofRows
private theorem box5188_7_gram14_run32_eq : (box5188_7_gram14_run24.bind (run row5188Orientation.signs 8 0x2176729576936173754392437143549253629621762165214321423021305120321032977693)) = box5188_7_gram14_run32 := by decide +kernel

private def box5188_7_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram14_run32.bind (run row5188Orientation.signs 8 0x21767295769361737543924371435492536296217621))).map Grid.toRows)
private def box5188_7_gram14_run40 : Option (Grid 12) := box5188_7_gram14_run40Rows.map Grid.ofRows
private theorem box5188_7_gram14_run40_eq : (box5188_7_gram14_run32.bind (run row5188Orientation.signs 8 0x21767295769361737543924371435492536296217621)) = box5188_7_gram14_run40 := by decide +kernel

private def box5188_7_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram14_run40.bind (run row5188Orientation.signs 3 0x217672957693))).map Grid.toRows)
private def box5188_7_gram14_run48 : Option (Grid 12) := box5188_7_gram14_run48Rows.map Grid.ofRows
private theorem box5188_7_gram14_run48_eq : (box5188_7_gram14_run40.bind (run row5188Orientation.signs 3 0x217672957693)) = box5188_7_gram14_run48 := by decide +kernel

private theorem box5188_7_gram14_run : box5188_7_gram12_right.bind (run row5188Orientation.signs 51 0x217672957693617375439243714354925362962176216521432142302130512032103297769342936173913272614031962143214021213042103210329776937293429396737143726140319621762143212130329751936173716350927261539776939063) = box5188_7_gram14_run48 :=
  run_from_eq row5188Orientation.signs 8 43 0x217672957693617375439243714354925362962176216521432142302130512032103297769342936173913272614031962143214021213042103210329776937293429396737143726140319621762143212130329751936173716350927261539776939063 box5188_7_gram14_run0_eq (run_from_eq row5188Orientation.signs 8 35 0x2176729576936173754392437143549253629621762165214321423021305120321032977693429361739132726140319621432140212130421032103297769372934293967371437261403196217621432121303297 box5188_7_gram14_run8_eq (run_from_eq row5188Orientation.signs 8 27 0x21767295769361737543924371435492536296217621652143214230213051203210329776934293617391327261403196214321402121304210321032977693729342939673 box5188_7_gram14_run16_eq (run_from_eq row5188Orientation.signs 8 19 0x217672957693617375439243714354925362962176216521432142302130512032103297769342936173913272614031962143214021 box5188_7_gram14_run24_eq (run_from_eq row5188Orientation.signs 8 11 0x2176729576936173754392437143549253629621762165214321423021305120321032977693 box5188_7_gram14_run32_eq (run_from_eq row5188Orientation.signs 8 3 0x21767295769361737543924371435492536296217621 box5188_7_gram14_run40_eq (box5188_7_gram14_run48_eq))))))

def box5188_7_gram14 : Tree 12 := .close 51 0x217672957693617375439243714354925362962176216521432142302130512032103297769342936173913272614031962143214021213042103210329776937293429396737143726140319621762143212130329751936173716350927261539776939063
private theorem box5188_7_gram14_checked : box5188_7_gram14.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box5188_7_gram14_run (by decide +kernel)

def box5188_7_gram12 : Tree 12 := .split 19 0x4210403143214210714340314321421040314321421040314321421096217295429591329321 3 9 (-147368591720832) box5188_7_gram13 box5188_7_gram14
private theorem box5188_7_gram12_checked : box5188_7_gram12.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box5188_7_gram12_run box5188_7_gram12_left_eq box5188_7_gram12_right_eq box5188_7_gram13_checked box5188_7_gram14_checked

def box5188_7_gram2 : Tree 12 := .split 0 0x0 2 9 (67545793703079) box5188_7_gram3 box5188_7_gram12
theorem box5188_7_gram2_checked : box5188_7_gram2.checkToFrom row5188Orientation.signs (fun _ => false) box5188_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box5188_7_gram2_run box5188_7_gram2_left_eq box5188_7_gram2_right_eq box5188_7_gram3_checked box5188_7_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
