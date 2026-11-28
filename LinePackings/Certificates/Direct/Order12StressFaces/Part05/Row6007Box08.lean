module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6007 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box6007_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6007Pattern row6007Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box6007_8_start : Option (Grid 12) := box6007_8_startRows.map Grid.ofRows
private theorem box6007_8_start_eq : (some (angleStart row6007Pattern row6007Cuts (206743370393976, 207112806300908))) = box6007_8_start := by decide +kernel

private def box6007_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_start.bind (run row6007Orientation.signs 8 0x8196a28698a451a4a694a184b374b483a84371435062603282912130321064a964a853b7b387a387a8438743326121303210a387438798a4a694b3749864b483a8438743814332612130321064a94387a694874332612130321064a964a843a8a38432612130))).map Grid.toRows)
private def box6007_8_gram0_run0 : Option (Grid 12) := box6007_8_gram0_run0Rows.map Grid.ofRows
private theorem box6007_8_gram0_run0_eq : (box6007_8_start.bind (run row6007Orientation.signs 8 0x8196a28698a451a4a694a184b374b483a84371435062603282912130321064a964a853b7b387a387a8438743326121303210a387438798a4a694b3749864b483a8438743814332612130321064a94387a694874332612130321064a964a843a8a38432612130)) = box6007_8_gram0_run0 := by decide +kernel

private def box6007_8_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram0_run0.bind (run row6007Orientation.signs 8 0x8196a28698a451a4a694a184b374b483a84371435062603282912130321064a964a853b7b387a387a8438743326121303210a387438798a4a694b3749864b483a8438743814332612130321064a94387a69487433261))).map Grid.toRows)
private def box6007_8_gram0_run8 : Option (Grid 12) := box6007_8_gram0_run8Rows.map Grid.ofRows
private theorem box6007_8_gram0_run8_eq : (box6007_8_gram0_run0.bind (run row6007Orientation.signs 8 0x8196a28698a451a4a694a184b374b483a84371435062603282912130321064a964a853b7b387a387a8438743326121303210a387438798a4a694b3749864b483a8438743814332612130321064a94387a69487433261)) = box6007_8_gram0_run8 := by decide +kernel

private def box6007_8_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram0_run8.bind (run row6007Orientation.signs 8 0x8196a28698a451a4a694a184b374b483a84371435062603282912130321064a964a853b7b387a387a8438743326121303210a387438798a4a694b3749864b483a84387438143))).map Grid.toRows)
private def box6007_8_gram0_run16 : Option (Grid 12) := box6007_8_gram0_run16Rows.map Grid.ofRows
private theorem box6007_8_gram0_run16_eq : (box6007_8_gram0_run8.bind (run row6007Orientation.signs 8 0x8196a28698a451a4a694a184b374b483a84371435062603282912130321064a964a853b7b387a387a8438743326121303210a387438798a4a694b3749864b483a84387438143)) = box6007_8_gram0_run16 := by decide +kernel

private def box6007_8_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram0_run16.bind (run row6007Orientation.signs 8 0x8196a28698a451a4a694a184b374b483a84371435062603282912130321064a964a853b7b387a387a8438743326121303210a3874387))).map Grid.toRows)
private def box6007_8_gram0_run24 : Option (Grid 12) := box6007_8_gram0_run24Rows.map Grid.ofRows
private theorem box6007_8_gram0_run24_eq : (box6007_8_gram0_run16.bind (run row6007Orientation.signs 8 0x8196a28698a451a4a694a184b374b483a84371435062603282912130321064a964a853b7b387a387a8438743326121303210a3874387)) = box6007_8_gram0_run24 := by decide +kernel

private def box6007_8_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram0_run24.bind (run row6007Orientation.signs 8 0x8196a28698a451a4a694a184b374b483a84371435062603282912130321064a964a853b7b387))).map Grid.toRows)
private def box6007_8_gram0_run32 : Option (Grid 12) := box6007_8_gram0_run32Rows.map Grid.ofRows
private theorem box6007_8_gram0_run32_eq : (box6007_8_gram0_run24.bind (run row6007Orientation.signs 8 0x8196a28698a451a4a694a184b374b483a84371435062603282912130321064a964a853b7b387)) = box6007_8_gram0_run32 := by decide +kernel

private def box6007_8_gram0_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram0_run32.bind (run row6007Orientation.signs 8 0x8196a28698a451a4a694a184b374b483a84371435062))).map Grid.toRows)
private def box6007_8_gram0_run40 : Option (Grid 12) := box6007_8_gram0_run40Rows.map Grid.ofRows
private theorem box6007_8_gram0_run40_eq : (box6007_8_gram0_run32.bind (run row6007Orientation.signs 8 0x8196a28698a451a4a694a184b374b483a84371435062)) = box6007_8_gram0_run40 := by decide +kernel

private def box6007_8_gram0_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram0_run40.bind (run row6007Orientation.signs 3 0x8196a28698a4))).map Grid.toRows)
private def box6007_8_gram0_run48 : Option (Grid 12) := box6007_8_gram0_run48Rows.map Grid.ofRows
private theorem box6007_8_gram0_run48_eq : (box6007_8_gram0_run40.bind (run row6007Orientation.signs 3 0x8196a28698a4)) = box6007_8_gram0_run48 := by decide +kernel

private theorem box6007_8_gram0_run : box6007_8_start.bind (run row6007Orientation.signs 51 0x8196a28698a451a4a694a184b374b483a84371435062603282912130321064a964a853b7b387a387a8438743326121303210a387438798a4a694b3749864b483a8438743814332612130321064a94387a694874332612130321064a964a843a8a38432612130) = box6007_8_gram0_run48 :=
  run_from_eq row6007Orientation.signs 8 43 0x8196a28698a451a4a694a184b374b483a84371435062603282912130321064a964a853b7b387a387a8438743326121303210a387438798a4a694b3749864b483a8438743814332612130321064a94387a694874332612130321064a964a843a8a38432612130 box6007_8_gram0_run0_eq (run_from_eq row6007Orientation.signs 8 35 0x8196a28698a451a4a694a184b374b483a84371435062603282912130321064a964a853b7b387a387a8438743326121303210a387438798a4a694b3749864b483a8438743814332612130321064a94387a69487433261 box6007_8_gram0_run8_eq (run_from_eq row6007Orientation.signs 8 27 0x8196a28698a451a4a694a184b374b483a84371435062603282912130321064a964a853b7b387a387a8438743326121303210a387438798a4a694b3749864b483a84387438143 box6007_8_gram0_run16_eq (run_from_eq row6007Orientation.signs 8 19 0x8196a28698a451a4a694a184b374b483a84371435062603282912130321064a964a853b7b387a387a8438743326121303210a3874387 box6007_8_gram0_run24_eq (run_from_eq row6007Orientation.signs 8 11 0x8196a28698a451a4a694a184b374b483a84371435062603282912130321064a964a853b7b387 box6007_8_gram0_run32_eq (run_from_eq row6007Orientation.signs 8 3 0x8196a28698a451a4a694a184b374b483a84371435062 box6007_8_gram0_run40_eq (box6007_8_gram0_run48_eq))))))

private def box6007_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_8_gram0_run48 0 0 1 5 (54599980322629) false).map Grid.toRows)
private def box6007_8_gram0_left : Option (Grid 12) := box6007_8_gram0_leftRows.map Grid.ofRows
private theorem box6007_8_gram0_left_eq : splitChild? row6007Orientation.signs box6007_8_gram0_run48 0 0 1 5 (54599980322629) false = box6007_8_gram0_left := by decide +kernel

private def box6007_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_8_gram0_run48 0 0 1 5 (54599980322629) true).map Grid.toRows)
private def box6007_8_gram0_right : Option (Grid 12) := box6007_8_gram0_rightRows.map Grid.ofRows
private theorem box6007_8_gram0_right_eq : splitChild? row6007Orientation.signs box6007_8_gram0_run48 0 0 1 5 (54599980322629) true = box6007_8_gram0_right := by decide +kernel

private def box6007_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram0_left.bind (run row6007Orientation.signs 8 0x8196918451928196918481969184819691848196918481969184819691842130321053b781969184754332612130321053b7819691845483758185713261213032108196918485a37183854375a13261534121303210819691845192326121303210))).map Grid.toRows)
private def box6007_8_gram1_run0 : Option (Grid 12) := box6007_8_gram1_run0Rows.map Grid.ofRows
private theorem box6007_8_gram1_run0_eq : (box6007_8_gram0_left.bind (run row6007Orientation.signs 8 0x8196918451928196918481969184819691848196918481969184819691842130321053b781969184754332612130321053b7819691845483758185713261213032108196918485a37183854375a13261534121303210819691845192326121303210)) = box6007_8_gram1_run0 := by decide +kernel

private def box6007_8_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram1_run0.bind (run row6007Orientation.signs 8 0x8196918451928196918481969184819691848196918481969184819691842130321053b781969184754332612130321053b7819691845483758185713261213032108196918485a37183854375a132615341))).map Grid.toRows)
private def box6007_8_gram1_run8 : Option (Grid 12) := box6007_8_gram1_run8Rows.map Grid.ofRows
private theorem box6007_8_gram1_run8_eq : (box6007_8_gram1_run0.bind (run row6007Orientation.signs 8 0x8196918451928196918481969184819691848196918481969184819691842130321053b781969184754332612130321053b7819691845483758185713261213032108196918485a37183854375a132615341)) = box6007_8_gram1_run8 := by decide +kernel

private def box6007_8_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram1_run8.bind (run row6007Orientation.signs 8 0x8196918451928196918481969184819691848196918481969184819691842130321053b781969184754332612130321053b781969184548375818571326121303210))).map Grid.toRows)
private def box6007_8_gram1_run16 : Option (Grid 12) := box6007_8_gram1_run16Rows.map Grid.ofRows
private theorem box6007_8_gram1_run16_eq : (box6007_8_gram1_run8.bind (run row6007Orientation.signs 8 0x8196918451928196918481969184819691848196918481969184819691842130321053b781969184754332612130321053b781969184548375818571326121303210)) = box6007_8_gram1_run16 := by decide +kernel

private def box6007_8_gram1_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram1_run16.bind (run row6007Orientation.signs 8 0x8196918451928196918481969184819691848196918481969184819691842130321053b781969184754332612130321053b7))).map Grid.toRows)
private def box6007_8_gram1_run24 : Option (Grid 12) := box6007_8_gram1_run24Rows.map Grid.ofRows
private theorem box6007_8_gram1_run24_eq : (box6007_8_gram1_run16.bind (run row6007Orientation.signs 8 0x8196918451928196918481969184819691848196918481969184819691842130321053b781969184754332612130321053b7)) = box6007_8_gram1_run24 := by decide +kernel

private def box6007_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram1_run24.bind (run row6007Orientation.signs 8 0x81969184519281969184819691848196918481969184819691848196918421303210))).map Grid.toRows)
private def box6007_8_gram1_run32 : Option (Grid 12) := box6007_8_gram1_run32Rows.map Grid.ofRows
private theorem box6007_8_gram1_run32_eq : (box6007_8_gram1_run24.bind (run row6007Orientation.signs 8 0x81969184519281969184819691848196918481969184819691848196918421303210)) = box6007_8_gram1_run32 := by decide +kernel

private def box6007_8_gram1_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram1_run32.bind (run row6007Orientation.signs 8 0x819691845192819691848196918481969184))).map Grid.toRows)
private def box6007_8_gram1_run40 : Option (Grid 12) := box6007_8_gram1_run40Rows.map Grid.ofRows
private theorem box6007_8_gram1_run40_eq : (box6007_8_gram1_run32.bind (run row6007Orientation.signs 8 0x819691845192819691848196918481969184)) = box6007_8_gram1_run40 := by decide +kernel

private def box6007_8_gram1_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram1_run40.bind (run row6007Orientation.signs 1 0x8196))).map Grid.toRows)
private def box6007_8_gram1_run48 : Option (Grid 12) := box6007_8_gram1_run48Rows.map Grid.ofRows
private theorem box6007_8_gram1_run48_eq : (box6007_8_gram1_run40.bind (run row6007Orientation.signs 1 0x8196)) = box6007_8_gram1_run48 := by decide +kernel

private theorem box6007_8_gram1_run : box6007_8_gram0_left.bind (run row6007Orientation.signs 49 0x8196918451928196918481969184819691848196918481969184819691842130321053b781969184754332612130321053b7819691845483758185713261213032108196918485a37183854375a13261534121303210819691845192326121303210) = box6007_8_gram1_run48 :=
  run_from_eq row6007Orientation.signs 8 41 0x8196918451928196918481969184819691848196918481969184819691842130321053b781969184754332612130321053b7819691845483758185713261213032108196918485a37183854375a13261534121303210819691845192326121303210 box6007_8_gram1_run0_eq (run_from_eq row6007Orientation.signs 8 33 0x8196918451928196918481969184819691848196918481969184819691842130321053b781969184754332612130321053b7819691845483758185713261213032108196918485a37183854375a132615341 box6007_8_gram1_run8_eq (run_from_eq row6007Orientation.signs 8 25 0x8196918451928196918481969184819691848196918481969184819691842130321053b781969184754332612130321053b781969184548375818571326121303210 box6007_8_gram1_run16_eq (run_from_eq row6007Orientation.signs 8 17 0x8196918451928196918481969184819691848196918481969184819691842130321053b781969184754332612130321053b7 box6007_8_gram1_run24_eq (run_from_eq row6007Orientation.signs 8 9 0x81969184519281969184819691848196918481969184819691848196918421303210 box6007_8_gram1_run32_eq (run_from_eq row6007Orientation.signs 8 1 0x819691845192819691848196918481969184 box6007_8_gram1_run40_eq (box6007_8_gram1_run48_eq))))))

private def box6007_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_8_gram1_run48 0 0 10 11 (154941898788353) false).map Grid.toRows)
private def box6007_8_gram1_left : Option (Grid 12) := box6007_8_gram1_leftRows.map Grid.ofRows
private theorem box6007_8_gram1_left_eq : splitChild? row6007Orientation.signs box6007_8_gram1_run48 0 0 10 11 (154941898788353) false = box6007_8_gram1_left := by decide +kernel

private def box6007_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_8_gram1_run48 0 0 10 11 (154941898788353) true).map Grid.toRows)
private def box6007_8_gram1_right : Option (Grid 12) := box6007_8_gram1_rightRows.map Grid.ofRows
private theorem box6007_8_gram1_right_eq : splitChild? row6007Orientation.signs box6007_8_gram1_run48 0 0 10 11 (154941898788353) true = box6007_8_gram1_right := by decide +kernel

private def box6007_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram1_left.bind (run row6007Orientation.signs 8 0x53b7b3a7b387ba538743534143a8a3b753b7b3a7b387ba53a84387435192534143a8a3b753b7b3a79184ba535341))).map Grid.toRows)
private def box6007_8_gram2_run0 : Option (Grid 12) := box6007_8_gram2_run0Rows.map Grid.ofRows
private theorem box6007_8_gram2_run0_eq : (box6007_8_gram1_left.bind (run row6007Orientation.signs 8 0x53b7b3a7b387ba538743534143a8a3b753b7b3a7b387ba53a84387435192534143a8a3b753b7b3a79184ba535341)) = box6007_8_gram2_run0 := by decide +kernel

private def box6007_8_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram2_run0.bind (run row6007Orientation.signs 8 0x53b7b3a7b387ba538743534143a8a3b753b7b3a7b387ba53a84387435192))).map Grid.toRows)
private def box6007_8_gram2_run8 : Option (Grid 12) := box6007_8_gram2_run8Rows.map Grid.ofRows
private theorem box6007_8_gram2_run8_eq : (box6007_8_gram2_run0.bind (run row6007Orientation.signs 8 0x53b7b3a7b387ba538743534143a8a3b753b7b3a7b387ba53a84387435192)) = box6007_8_gram2_run8 := by decide +kernel

private def box6007_8_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram2_run8.bind (run row6007Orientation.signs 7 0x53b7b3a7b387ba538743534143a8))).map Grid.toRows)
private def box6007_8_gram2_run16 : Option (Grid 12) := box6007_8_gram2_run16Rows.map Grid.ofRows
private theorem box6007_8_gram2_run16_eq : (box6007_8_gram2_run8.bind (run row6007Orientation.signs 7 0x53b7b3a7b387ba538743534143a8)) = box6007_8_gram2_run16 := by decide +kernel

private theorem box6007_8_gram2_run : box6007_8_gram1_left.bind (run row6007Orientation.signs 23 0x53b7b3a7b387ba538743534143a8a3b753b7b3a7b387ba53a84387435192534143a8a3b753b7b3a79184ba535341) = box6007_8_gram2_run16 :=
  run_from_eq row6007Orientation.signs 8 15 0x53b7b3a7b387ba538743534143a8a3b753b7b3a7b387ba53a84387435192534143a8a3b753b7b3a79184ba535341 box6007_8_gram2_run0_eq (run_from_eq row6007Orientation.signs 8 7 0x53b7b3a7b387ba538743534143a8a3b753b7b3a7b387ba53a84387435192 box6007_8_gram2_run8_eq (box6007_8_gram2_run16_eq))

def box6007_8_gram2 : Tree 12 := .close 23 0x53b7b3a7b387ba538743534143a8a3b753b7b3a7b387ba53a84387435192534143a8a3b753b7b3a79184ba535341
private theorem box6007_8_gram2_checked : box6007_8_gram2.checkToFrom row6007Orientation.signs (fun _ => false) box6007_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box6007_8_gram2_run (by decide +kernel)

private def box6007_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram1_right.bind (run row6007Orientation.signs 4 0xba84a8b3b4a3ba53))).map Grid.toRows)
private def box6007_8_gram3_run0 : Option (Grid 12) := box6007_8_gram3_run0Rows.map Grid.ofRows
private theorem box6007_8_gram3_run0_eq : (box6007_8_gram1_right.bind (run row6007Orientation.signs 4 0xba84a8b3b4a3ba53)) = box6007_8_gram3_run0 := by decide +kernel

private theorem box6007_8_gram3_run : box6007_8_gram1_right.bind (run row6007Orientation.signs 4 0xba84a8b3b4a3ba53) = box6007_8_gram3_run0 :=
  box6007_8_gram3_run0_eq

def box6007_8_gram3 : Tree 12 := .close 4 0xba84a8b3b4a3ba53
private theorem box6007_8_gram3_checked : box6007_8_gram3.checkToFrom row6007Orientation.signs (fun _ => false) box6007_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box6007_8_gram3_run (by decide +kernel)

def box6007_8_gram1 : Tree 12 := .split 49 0x8196918451928196918481969184819691848196918481969184819691842130321053b781969184754332612130321053b7819691845483758185713261213032108196918485a37183854375a13261534121303210819691845192326121303210 10 11 (154941898788353) box6007_8_gram2 box6007_8_gram3
private theorem box6007_8_gram1_checked : box6007_8_gram1.checkToFrom row6007Orientation.signs (fun _ => false) box6007_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box6007_8_gram1_run box6007_8_gram1_left_eq box6007_8_gram1_right_eq box6007_8_gram2_checked box6007_8_gram3_checked

private def box6007_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_8_gram0_right.bind (run row6007Orientation.signs 6 0x21a52195a174718351925120))).map Grid.toRows)
private def box6007_8_gram4_run0 : Option (Grid 12) := box6007_8_gram4_run0Rows.map Grid.ofRows
private theorem box6007_8_gram4_run0_eq : (box6007_8_gram0_right.bind (run row6007Orientation.signs 6 0x21a52195a174718351925120)) = box6007_8_gram4_run0 := by decide +kernel

private theorem box6007_8_gram4_run : box6007_8_gram0_right.bind (run row6007Orientation.signs 6 0x21a52195a174718351925120) = box6007_8_gram4_run0 :=
  box6007_8_gram4_run0_eq

def box6007_8_gram4 : Tree 12 := .close 6 0x21a52195a174718351925120
private theorem box6007_8_gram4_checked : box6007_8_gram4.checkToFrom row6007Orientation.signs (fun _ => false) box6007_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box6007_8_gram4_run (by decide +kernel)

def box6007_8_gram0 : Tree 12 := .split 51 0x8196a28698a451a4a694a184b374b483a84371435062603282912130321064a964a853b7b387a387a8438743326121303210a387438798a4a694b3749864b483a8438743814332612130321064a94387a694874332612130321064a964a843a8a38432612130 1 5 (54599980322629) box6007_8_gram1 box6007_8_gram4
private theorem box6007_8_gram0_checked : box6007_8_gram0.checkToFrom row6007Orientation.signs (fun _ => false) box6007_8_start = true :=
  Tree.checkToFrom_split_eq box6007_8_gram0_run box6007_8_gram0_left_eq box6007_8_gram0_right_eq box6007_8_gram1_checked box6007_8_gram4_checked

def box6007_8 : CoherenceTree 12 := .box box6007_8_gram0

theorem box6007_8_checked : box6007_8.withAngles row6007Pattern row6007Orientation.signs row6007Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6007Pattern) (s := row6007Orientation.signs) (cuts := row6007Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box6007_8_gram0)
    box6007_8_start_eq box6007_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
