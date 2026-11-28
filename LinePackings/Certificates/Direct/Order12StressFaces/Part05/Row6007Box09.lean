module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6007 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box6007_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6007Pattern row6007Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box6007_9_start : Option (Grid 12) := box6007_9_startRows.map Grid.ofRows
private theorem box6007_9_start_eq : (some (angleStart row6007Pattern row6007Cuts (207112806300908, 207482242207841))) = box6007_9_start := by decide +kernel

private def box6007_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_start.bind (run row6007Orientation.signs 8 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387819698a451a4a694a1849184b374a174b4837183a843326121303210a387819698a49864a8438743814332612130321064a9a3874387a694874332612130321064a964a84387a384b374a84387434371))).map Grid.toRows)
private def box6007_9_gram0_run0 : Option (Grid 12) := box6007_9_gram0_run0Rows.map Grid.ofRows
private theorem box6007_9_gram0_run0_eq : (box6007_9_start.bind (run row6007Orientation.signs 8 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387819698a451a4a694a1849184b374a174b4837183a843326121303210a387819698a49864a8438743814332612130321064a9a3874387a694874332612130321064a964a84387a384b374a84387434371)) = box6007_9_gram0_run0 := by decide +kernel

private def box6007_9_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_gram0_run0.bind (run row6007Orientation.signs 8 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387819698a451a4a694a1849184b374a174b4837183a843326121303210a387819698a49864a8438743814332612130321064a9a3874387a6948743326121303210))).map Grid.toRows)
private def box6007_9_gram0_run8 : Option (Grid 12) := box6007_9_gram0_run8Rows.map Grid.ofRows
private theorem box6007_9_gram0_run8_eq : (box6007_9_gram0_run0.bind (run row6007Orientation.signs 8 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387819698a451a4a694a1849184b374a174b4837183a843326121303210a387819698a49864a8438743814332612130321064a9a3874387a6948743326121303210)) = box6007_9_gram0_run8 := by decide +kernel

private def box6007_9_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_gram0_run8.bind (run row6007Orientation.signs 8 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387819698a451a4a694a1849184b374a174b4837183a843326121303210a387819698a49864a84387438143326121303210))).map Grid.toRows)
private def box6007_9_gram0_run16 : Option (Grid 12) := box6007_9_gram0_run16Rows.map Grid.ofRows
private theorem box6007_9_gram0_run16_eq : (box6007_9_gram0_run8.bind (run row6007Orientation.signs 8 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387819698a451a4a694a1849184b374a174b4837183a843326121303210a387819698a49864a84387438143326121303210)) = box6007_9_gram0_run16 := by decide +kernel

private def box6007_9_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_gram0_run16.bind (run row6007Orientation.signs 8 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387819698a451a4a694a1849184b374a174b4837183a843326121303210a3878196))).map Grid.toRows)
private def box6007_9_gram0_run24 : Option (Grid 12) := box6007_9_gram0_run24Rows.map Grid.ofRows
private theorem box6007_9_gram0_run24_eq : (box6007_9_gram0_run16.bind (run row6007Orientation.signs 8 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387819698a451a4a694a1849184b374a174b4837183a843326121303210a3878196)) = box6007_9_gram0_run24 := by decide +kernel

private def box6007_9_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_gram0_run24.bind (run row6007Orientation.signs 8 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387819698a451a4a694a1849184b374a174))).map Grid.toRows)
private def box6007_9_gram0_run32 : Option (Grid 12) := box6007_9_gram0_run32Rows.map Grid.ofRows
private theorem box6007_9_gram0_run32_eq : (box6007_9_gram0_run24.bind (run row6007Orientation.signs 8 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387819698a451a4a694a1849184b374a174)) = box6007_9_gram0_run32 := by decide +kernel

private def box6007_9_gram0_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_gram0_run32.bind (run row6007Orientation.signs 8 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387))).map Grid.toRows)
private def box6007_9_gram0_run40 : Option (Grid 12) := box6007_9_gram0_run40Rows.map Grid.ofRows
private theorem box6007_9_gram0_run40_eq : (box6007_9_gram0_run32.bind (run row6007Orientation.signs 8 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387)) = box6007_9_gram0_run40 := by decide +kernel

private def box6007_9_gram0_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_gram0_run40.bind (run row6007Orientation.signs 8 0x8196a28675b498a49184b374b483a843874381437143))).map Grid.toRows)
private def box6007_9_gram0_run48 : Option (Grid 12) := box6007_9_gram0_run48Rows.map Grid.ofRows
private theorem box6007_9_gram0_run48_eq : (box6007_9_gram0_run40.bind (run row6007Orientation.signs 8 0x8196a28675b498a49184b374b483a843874381437143)) = box6007_9_gram0_run48 := by decide +kernel

private def box6007_9_gram0_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_gram0_run48.bind (run row6007Orientation.signs 3 0x8196a28675b4))).map Grid.toRows)
private def box6007_9_gram0_run56 : Option (Grid 12) := box6007_9_gram0_run56Rows.map Grid.ofRows
private theorem box6007_9_gram0_run56_eq : (box6007_9_gram0_run48.bind (run row6007Orientation.signs 3 0x8196a28675b4)) = box6007_9_gram0_run56 := by decide +kernel

private theorem box6007_9_gram0_run : box6007_9_start.bind (run row6007Orientation.signs 59 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387819698a451a4a694a1849184b374a174b4837183a843326121303210a387819698a49864a8438743814332612130321064a9a3874387a694874332612130321064a964a84387a384b374a84387434371) = box6007_9_gram0_run56 :=
  run_from_eq row6007Orientation.signs 8 51 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387819698a451a4a694a1849184b374a174b4837183a843326121303210a387819698a49864a8438743814332612130321064a9a3874387a694874332612130321064a964a84387a384b374a84387434371 box6007_9_gram0_run0_eq (run_from_eq row6007Orientation.signs 8 43 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387819698a451a4a694a1849184b374a174b4837183a843326121303210a387819698a49864a8438743814332612130321064a9a3874387a6948743326121303210 box6007_9_gram0_run8_eq (run_from_eq row6007Orientation.signs 8 35 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387819698a451a4a694a1849184b374a174b4837183a843326121303210a387819698a49864a84387438143326121303210 box6007_9_gram0_run16_eq (run_from_eq row6007Orientation.signs 8 27 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387819698a451a4a694a1849184b374a174b4837183a843326121303210a3878196 box6007_9_gram0_run24_eq (run_from_eq row6007Orientation.signs 8 19 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387819698a451a4a694a1849184b374a174 box6007_9_gram0_run32_eq (run_from_eq row6007Orientation.signs 8 11 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387 box6007_9_gram0_run40_eq (run_from_eq row6007Orientation.signs 8 3 0x8196a28675b498a49184b374b483a843874381437143 box6007_9_gram0_run48_eq (box6007_9_gram0_run56_eq)))))))

private def box6007_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_9_gram0_run56 0 0 1 5 (54387683252883) false).map Grid.toRows)
private def box6007_9_gram0_left : Option (Grid 12) := box6007_9_gram0_leftRows.map Grid.ofRows
private theorem box6007_9_gram0_left_eq : splitChild? row6007Orientation.signs box6007_9_gram0_run56 0 0 1 5 (54387683252883) false = box6007_9_gram0_left := by decide +kernel

private def box6007_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_9_gram0_run56 0 0 1 5 (54387683252883) true).map Grid.toRows)
private def box6007_9_gram0_right : Option (Grid 12) := box6007_9_gram0_rightRows.map Grid.ofRows
private theorem box6007_9_gram0_right_eq : splitChild? row6007Orientation.signs box6007_9_gram0_run56 0 0 1 5 (54387683252883) true = box6007_9_gram0_right := by decide +kernel

private def box6007_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_gram0_left.bind (run row6007Orientation.signs 8 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074a1549054548371839063754351926032a6918571405153415041932175402130321053b7819691845074a154548371835192758185713261854153415041213032108196918471835192326121303210))).map Grid.toRows)
private def box6007_9_gram1_run0 : Option (Grid 12) := box6007_9_gram1_run0Rows.map Grid.ofRows
private theorem box6007_9_gram1_run0_eq : (box6007_9_gram0_left.bind (run row6007Orientation.signs 8 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074a1549054548371839063754351926032a6918571405153415041932175402130321053b7819691845074a154548371835192758185713261854153415041213032108196918471835192326121303210)) = box6007_9_gram1_run0 := by decide +kernel

private def box6007_9_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_gram1_run0.bind (run row6007Orientation.signs 8 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074a1549054548371839063754351926032a6918571405153415041932175402130321053b7819691845074a1545483718351927581857132618541534150412130))).map Grid.toRows)
private def box6007_9_gram1_run8 : Option (Grid 12) := box6007_9_gram1_run8Rows.map Grid.ofRows
private theorem box6007_9_gram1_run8_eq : (box6007_9_gram1_run0.bind (run row6007Orientation.signs 8 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074a1549054548371839063754351926032a6918571405153415041932175402130321053b7819691845074a1545483718351927581857132618541534150412130)) = box6007_9_gram1_run8 := by decide +kernel

private def box6007_9_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_gram1_run8.bind (run row6007Orientation.signs 8 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074a1549054548371839063754351926032a6918571405153415041932175402130321053b7819691845074a15454837183))).map Grid.toRows)
private def box6007_9_gram1_run16 : Option (Grid 12) := box6007_9_gram1_run16Rows.map Grid.ofRows
private theorem box6007_9_gram1_run16_eq : (box6007_9_gram1_run8.bind (run row6007Orientation.signs 8 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074a1549054548371839063754351926032a6918571405153415041932175402130321053b7819691845074a15454837183)) = box6007_9_gram1_run16 := by decide +kernel

private def box6007_9_gram1_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_gram1_run16.bind (run row6007Orientation.signs 8 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074a1549054548371839063754351926032a6918571405153415041932175402130))).map Grid.toRows)
private def box6007_9_gram1_run24 : Option (Grid 12) := box6007_9_gram1_run24Rows.map Grid.ofRows
private theorem box6007_9_gram1_run24_eq : (box6007_9_gram1_run16.bind (run row6007Orientation.signs 8 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074a1549054548371839063754351926032a6918571405153415041932175402130)) = box6007_9_gram1_run24 := by decide +kernel

private def box6007_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_gram1_run24.bind (run row6007Orientation.signs 8 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074a1549054548371839063754351926032))).map Grid.toRows)
private def box6007_9_gram1_run32 : Option (Grid 12) := box6007_9_gram1_run32Rows.map Grid.ofRows
private theorem box6007_9_gram1_run32_eq : (box6007_9_gram1_run24.bind (run row6007Orientation.signs 8 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074a1549054548371839063754351926032)) = box6007_9_gram1_run32 := by decide +kernel

private def box6007_9_gram1_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_gram1_run32.bind (run row6007Orientation.signs 8 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074))).map Grid.toRows)
private def box6007_9_gram1_run40 : Option (Grid 12) := box6007_9_gram1_run40Rows.map Grid.ofRows
private theorem box6007_9_gram1_run40_eq : (box6007_9_gram1_run32.bind (run row6007Orientation.signs 8 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074)) = box6007_9_gram1_run40 := by decide +kernel

private def box6007_9_gram1_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_gram1_run40.bind (run row6007Orientation.signs 8 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051))).map Grid.toRows)
private def box6007_9_gram1_run48 : Option (Grid 12) := box6007_9_gram1_run48Rows.map Grid.ofRows
private theorem box6007_9_gram1_run48_eq : (box6007_9_gram1_run40.bind (run row6007Orientation.signs 8 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051)) = box6007_9_gram1_run48 := by decide +kernel

private def box6007_9_gram1_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_gram1_run48.bind (run row6007Orientation.signs 8 0x74507540543043a8a3b753b7b3a783a64075))).map Grid.toRows)
private def box6007_9_gram1_run56 : Option (Grid 12) := box6007_9_gram1_run56Rows.map Grid.ofRows
private theorem box6007_9_gram1_run56_eq : (box6007_9_gram1_run48.bind (run row6007Orientation.signs 8 0x74507540543043a8a3b753b7b3a783a64075)) = box6007_9_gram1_run56 := by decide +kernel

private def box6007_9_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_gram1_run56.bind (run row6007Orientation.signs 1 0x7450))).map Grid.toRows)
private def box6007_9_gram1_run64 : Option (Grid 12) := box6007_9_gram1_run64Rows.map Grid.ofRows
private theorem box6007_9_gram1_run64_eq : (box6007_9_gram1_run56.bind (run row6007Orientation.signs 1 0x7450)) = box6007_9_gram1_run64 := by decide +kernel

private theorem box6007_9_gram1_run : box6007_9_gram0_left.bind (run row6007Orientation.signs 65 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074a1549054548371839063754351926032a6918571405153415041932175402130321053b7819691845074a154548371835192758185713261854153415041213032108196918471835192326121303210) = box6007_9_gram1_run64 :=
  run_from_eq row6007Orientation.signs 8 57 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074a1549054548371839063754351926032a6918571405153415041932175402130321053b7819691845074a154548371835192758185713261854153415041213032108196918471835192326121303210 box6007_9_gram1_run0_eq (run_from_eq row6007Orientation.signs 8 49 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074a1549054548371839063754351926032a6918571405153415041932175402130321053b7819691845074a1545483718351927581857132618541534150412130 box6007_9_gram1_run8_eq (run_from_eq row6007Orientation.signs 8 41 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074a1549054548371839063754351926032a6918571405153415041932175402130321053b7819691845074a15454837183 box6007_9_gram1_run16_eq (run_from_eq row6007Orientation.signs 8 33 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074a1549054548371839063754351926032a6918571405153415041932175402130 box6007_9_gram1_run24_eq (run_from_eq row6007Orientation.signs 8 25 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074a1549054548371839063754351926032 box6007_9_gram1_run32_eq (run_from_eq row6007Orientation.signs 8 17 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074 box6007_9_gram1_run40_eq (run_from_eq row6007Orientation.signs 8 9 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051 box6007_9_gram1_run48_eq (run_from_eq row6007Orientation.signs 8 1 0x74507540543043a8a3b753b7b3a783a64075 box6007_9_gram1_run56_eq (box6007_9_gram1_run64_eq))))))))

def box6007_9_gram1 : Tree 12 := .close 65 0x74507540543043a8a3b753b7b3a783a6407550745483ba5375435092a69185714051534153b783a6819651a4a18491845074a1549054548371839063754351926032a6918571405153415041932175402130321053b7819691845074a154548371835192758185713261854153415041213032108196918471835192326121303210
private theorem box6007_9_gram1_checked : box6007_9_gram1.checkToFrom row6007Orientation.signs (fun _ => false) box6007_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box6007_9_gram1_run (by decide +kernel)

private def box6007_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_9_gram0_right.bind (run row6007Orientation.signs 5 0x21a5a184519221303210))).map Grid.toRows)
private def box6007_9_gram2_run0 : Option (Grid 12) := box6007_9_gram2_run0Rows.map Grid.ofRows
private theorem box6007_9_gram2_run0_eq : (box6007_9_gram0_right.bind (run row6007Orientation.signs 5 0x21a5a184519221303210)) = box6007_9_gram2_run0 := by decide +kernel

private theorem box6007_9_gram2_run : box6007_9_gram0_right.bind (run row6007Orientation.signs 5 0x21a5a184519221303210) = box6007_9_gram2_run0 :=
  box6007_9_gram2_run0_eq

def box6007_9_gram2 : Tree 12 := .close 5 0x21a5a184519221303210
private theorem box6007_9_gram2_checked : box6007_9_gram2.checkToFrom row6007Orientation.signs (fun _ => false) box6007_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box6007_9_gram2_run (by decide +kernel)

def box6007_9_gram0 : Tree 12 := .split 59 0x8196a28675b498a49184b374b483a84387438143714382913261403121303210b387a3874387819698a451a4a694a1849184b374a174b4837183a843326121303210a387819698a49864a8438743814332612130321064a9a3874387a694874332612130321064a964a84387a384b374a84387434371 1 5 (54387683252883) box6007_9_gram1 box6007_9_gram2
private theorem box6007_9_gram0_checked : box6007_9_gram0.checkToFrom row6007Orientation.signs (fun _ => false) box6007_9_start = true :=
  Tree.checkToFrom_split_eq box6007_9_gram0_run box6007_9_gram0_left_eq box6007_9_gram0_right_eq box6007_9_gram1_checked box6007_9_gram2_checked

def box6007_9 : CoherenceTree 12 := .box box6007_9_gram0

theorem box6007_9_checked : box6007_9.withAngles row6007Pattern row6007Orientation.signs row6007Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6007Pattern) (s := row6007Orientation.signs) (cuts := row6007Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box6007_9_gram0)
    box6007_9_start_eq box6007_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
