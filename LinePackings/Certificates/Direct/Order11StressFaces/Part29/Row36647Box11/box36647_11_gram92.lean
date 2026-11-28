module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564))).map Grid.toRows)
private def box36647_11_gram92_run0 : Option (Grid 11) := box36647_11_gram92_run0Rows.map Grid.ofRows
private theorem box36647_11_gram92_run0_eq : (box36647_11_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564)) = box36647_11_gram92_run0 := by decide +kernel

private theorem box36647_11_gram92_run : box36647_11_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564) = box36647_11_gram92_run0 :=
  box36647_11_gram92_run0_eq

private def box36647_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram92_run0 0 0 5 6 (49660330265026) false).map Grid.toRows)
private def box36647_11_gram92_left : Option (Grid 11) := box36647_11_gram92_leftRows.map Grid.ofRows
private theorem box36647_11_gram92_left_eq : splitChild? row36647Orientation.signs box36647_11_gram92_run0 0 0 5 6 (49660330265026) false = box36647_11_gram92_left := by decide +kernel

private def box36647_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram92_run0 0 0 5 6 (49660330265026) true).map Grid.toRows)
private def box36647_11_gram92_right : Option (Grid 11) := box36647_11_gram92_rightRows.map Grid.ofRows
private theorem box36647_11_gram92_right_eq : splitChild? row36647Orientation.signs box36647_11_gram92_run0 0 0 5 6 (49660330265026) true = box36647_11_gram92_right := by decide +kernel

private def box36647_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram92_left.bind (run row36647Orientation.signs 8 0x86a5856486a5856486a5856465a286a5a26565a2a265915465a261a5a26595648564))).map Grid.toRows)
private def box36647_11_gram93_run0 : Option (Grid 11) := box36647_11_gram93_run0Rows.map Grid.ofRows
private theorem box36647_11_gram93_run0_eq : (box36647_11_gram92_left.bind (run row36647Orientation.signs 8 0x86a5856486a5856486a5856465a286a5a26565a2a265915465a261a5a26595648564)) = box36647_11_gram93_run0 := by decide +kernel

private def box36647_11_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram93_run0.bind (run row36647Orientation.signs 8 0x86a5856486a5856486a5856465a286a5a265))).map Grid.toRows)
private def box36647_11_gram93_run8 : Option (Grid 11) := box36647_11_gram93_run8Rows.map Grid.ofRows
private theorem box36647_11_gram93_run8_eq : (box36647_11_gram93_run0.bind (run row36647Orientation.signs 8 0x86a5856486a5856486a5856465a286a5a265)) = box36647_11_gram93_run8 := by decide +kernel

private def box36647_11_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram93_run8.bind (run row36647Orientation.signs 1 0x86a5))).map Grid.toRows)
private def box36647_11_gram93_run16 : Option (Grid 11) := box36647_11_gram93_run16Rows.map Grid.ofRows
private theorem box36647_11_gram93_run16_eq : (box36647_11_gram93_run8.bind (run row36647Orientation.signs 1 0x86a5)) = box36647_11_gram93_run16 := by decide +kernel

private theorem box36647_11_gram93_run : box36647_11_gram92_left.bind (run row36647Orientation.signs 17 0x86a5856486a5856486a5856465a286a5a26565a2a265915465a261a5a26595648564) = box36647_11_gram93_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x86a5856486a5856486a5856465a286a5a26565a2a265915465a261a5a26595648564 box36647_11_gram93_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x86a5856486a5856486a5856465a286a5a265 box36647_11_gram93_run8_eq (box36647_11_gram93_run16_eq))

private def box36647_11_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram93_run16 0 0 4 6 (-124518222493662) false).map Grid.toRows)
private def box36647_11_gram93_left : Option (Grid 11) := box36647_11_gram93_leftRows.map Grid.ofRows
private theorem box36647_11_gram93_left_eq : splitChild? row36647Orientation.signs box36647_11_gram93_run16 0 0 4 6 (-124518222493662) false = box36647_11_gram93_left := by decide +kernel

private def box36647_11_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram93_run16 0 0 4 6 (-124518222493662) true).map Grid.toRows)
private def box36647_11_gram93_right : Option (Grid 11) := box36647_11_gram93_rightRows.map Grid.ofRows
private theorem box36647_11_gram93_right_eq : splitChild? row36647Orientation.signs box36647_11_gram93_run16 0 0 4 6 (-124518222493662) true = box36647_11_gram93_right := by decide +kernel

private def box36647_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram93_left.bind (run row36647Orientation.signs 8 0x928682a57692a06260a1856190419864a062605286a19251405150212165816465a2a2654265a1658194619495649164))).map Grid.toRows)
private def box36647_11_gram94_run0 : Option (Grid 11) := box36647_11_gram94_run0Rows.map Grid.ofRows
private theorem box36647_11_gram94_run0_eq : (box36647_11_gram93_left.bind (run row36647Orientation.signs 8 0x928682a57692a06260a1856190419864a062605286a19251405150212165816465a2a2654265a1658194619495649164)) = box36647_11_gram94_run0 := by decide +kernel

private def box36647_11_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram94_run0.bind (run row36647Orientation.signs 8 0x928682a57692a06260a1856190419864a062605286a192514051502121658164))).map Grid.toRows)
private def box36647_11_gram94_run8 : Option (Grid 11) := box36647_11_gram94_run8Rows.map Grid.ofRows
private theorem box36647_11_gram94_run8_eq : (box36647_11_gram94_run0.bind (run row36647Orientation.signs 8 0x928682a57692a06260a1856190419864a062605286a192514051502121658164)) = box36647_11_gram94_run8 := by decide +kernel

private def box36647_11_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram94_run8.bind (run row36647Orientation.signs 8 0x928682a57692a06260a1856190419864))).map Grid.toRows)
private def box36647_11_gram94_run16 : Option (Grid 11) := box36647_11_gram94_run16Rows.map Grid.ofRows
private theorem box36647_11_gram94_run16_eq : (box36647_11_gram94_run8.bind (run row36647Orientation.signs 8 0x928682a57692a06260a1856190419864)) = box36647_11_gram94_run16 := by decide +kernel

private theorem box36647_11_gram94_run : box36647_11_gram93_left.bind (run row36647Orientation.signs 24 0x928682a57692a06260a1856190419864a062605286a19251405150212165816465a2a2654265a1658194619495649164) = box36647_11_gram94_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x928682a57692a06260a1856190419864a062605286a19251405150212165816465a2a2654265a1658194619495649164 box36647_11_gram94_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x928682a57692a06260a1856190419864a062605286a192514051502121658164 box36647_11_gram94_run8_eq (box36647_11_gram94_run16_eq))

private def box36647_11_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram94_run16 0 0 4 5 (24707699522148) false).map Grid.toRows)
private def box36647_11_gram94_left : Option (Grid 11) := box36647_11_gram94_leftRows.map Grid.ofRows
private theorem box36647_11_gram94_left_eq : splitChild? row36647Orientation.signs box36647_11_gram94_run16 0 0 4 5 (24707699522148) false = box36647_11_gram94_left := by decide +kernel

private def box36647_11_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram94_run16 0 0 4 5 (24707699522148) true).map Grid.toRows)
private def box36647_11_gram94_right : Option (Grid 11) := box36647_11_gram94_rightRows.map Grid.ofRows
private theorem box36647_11_gram94_right_eq : splitChild? row36647Orientation.signs box36647_11_gram94_run16 0 0 4 5 (24707699522148) true = box36647_11_gram94_right := by decide +kernel

private def box36647_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram94_left.bind (run row36647Orientation.signs 8 0x21505097708380738092907287427496927695747654725470837692809287427496926476547254769290417496928682a54265956485647654749274514051))).map Grid.toRows)
private def box36647_11_gram95_run0 : Option (Grid 11) := box36647_11_gram95_run0Rows.map Grid.ofRows
private theorem box36647_11_gram95_run0_eq : (box36647_11_gram94_left.bind (run row36647Orientation.signs 8 0x21505097708380738092907287427496927695747654725470837692809287427496926476547254769290417496928682a54265956485647654749274514051)) = box36647_11_gram95_run0 := by decide +kernel

private def box36647_11_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram95_run0.bind (run row36647Orientation.signs 8 0x215050977083807380929072874274969276957476547254708376928092874274969264765472547692904174969286))).map Grid.toRows)
private def box36647_11_gram95_run8 : Option (Grid 11) := box36647_11_gram95_run8Rows.map Grid.ofRows
private theorem box36647_11_gram95_run8_eq : (box36647_11_gram95_run0.bind (run row36647Orientation.signs 8 0x215050977083807380929072874274969276957476547254708376928092874274969264765472547692904174969286)) = box36647_11_gram95_run8 := by decide +kernel

private def box36647_11_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram95_run8.bind (run row36647Orientation.signs 8 0x2150509770838073809290728742749692769574765472547083769280928742))).map Grid.toRows)
private def box36647_11_gram95_run16 : Option (Grid 11) := box36647_11_gram95_run16Rows.map Grid.ofRows
private theorem box36647_11_gram95_run16_eq : (box36647_11_gram95_run8.bind (run row36647Orientation.signs 8 0x2150509770838073809290728742749692769574765472547083769280928742)) = box36647_11_gram95_run16 := by decide +kernel

private def box36647_11_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram95_run16.bind (run row36647Orientation.signs 8 0x21505097708380738092907287427496))).map Grid.toRows)
private def box36647_11_gram95_run24 : Option (Grid 11) := box36647_11_gram95_run24Rows.map Grid.ofRows
private theorem box36647_11_gram95_run24_eq : (box36647_11_gram95_run16.bind (run row36647Orientation.signs 8 0x21505097708380738092907287427496)) = box36647_11_gram95_run24 := by decide +kernel

private theorem box36647_11_gram95_run : box36647_11_gram94_left.bind (run row36647Orientation.signs 32 0x21505097708380738092907287427496927695747654725470837692809287427496926476547254769290417496928682a54265956485647654749274514051) = box36647_11_gram95_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x21505097708380738092907287427496927695747654725470837692809287427496926476547254769290417496928682a54265956485647654749274514051 box36647_11_gram95_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x215050977083807380929072874274969276957476547254708376928092874274969264765472547692904174969286 box36647_11_gram95_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x2150509770838073809290728742749692769574765472547083769280928742 box36647_11_gram95_run16_eq (box36647_11_gram95_run24_eq)))

def box36647_11_gram95 : Tree 11 := .close 32 0x21505097708380738092907287427496927695747654725470837692809287427496926476547254769290417496928682a54265956485647654749274514051
private theorem box36647_11_gram95_checked : box36647_11_gram95.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram94_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram95_run (by decide +kernel)

private def box36647_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram94_right.bind (run row36647Orientation.signs 8 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a9649864926476547254715461547083769274924372a062a4526052874286a160a154614051502182a980a97496a965a4654265a16521659564926476547254615476927492a062954260a1925142519541))).map Grid.toRows)
private def box36647_11_gram96_run0 : Option (Grid 11) := box36647_11_gram96_run0Rows.map Grid.ofRows
private theorem box36647_11_gram96_run0_eq : (box36647_11_gram94_right.bind (run row36647Orientation.signs 8 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a9649864926476547254715461547083769274924372a062a4526052874286a160a154614051502182a980a97496a965a4654265a16521659564926476547254615476927492a062954260a1925142519541)) = box36647_11_gram96_run0 := by decide +kernel

private def box36647_11_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram96_run0.bind (run row36647Orientation.signs 8 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a9649864926476547254715461547083769274924372a062a4526052874286a160a154614051502182a980a97496a965a4654265a165216595649264765472546154))).map Grid.toRows)
private def box36647_11_gram96_run8 : Option (Grid 11) := box36647_11_gram96_run8Rows.map Grid.ofRows
private theorem box36647_11_gram96_run8_eq : (box36647_11_gram96_run0.bind (run row36647Orientation.signs 8 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a9649864926476547254715461547083769274924372a062a4526052874286a160a154614051502182a980a97496a965a4654265a165216595649264765472546154)) = box36647_11_gram96_run8 := by decide +kernel

private def box36647_11_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram96_run8.bind (run row36647Orientation.signs 8 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a9649864926476547254715461547083769274924372a062a4526052874286a160a154614051502182a980a97496a965a465))).map Grid.toRows)
private def box36647_11_gram96_run16 : Option (Grid 11) := box36647_11_gram96_run16Rows.map Grid.ofRows
private theorem box36647_11_gram96_run16_eq : (box36647_11_gram96_run8.bind (run row36647Orientation.signs 8 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a9649864926476547254715461547083769274924372a062a4526052874286a160a154614051502182a980a97496a965a465)) = box36647_11_gram96_run16 := by decide +kernel

private def box36647_11_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram96_run16.bind (run row36647Orientation.signs 8 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a9649864926476547254715461547083769274924372a062a4526052874286a160a1))).map Grid.toRows)
private def box36647_11_gram96_run24 : Option (Grid 11) := box36647_11_gram96_run24Rows.map Grid.ofRows
private theorem box36647_11_gram96_run24_eq : (box36647_11_gram96_run16.bind (run row36647Orientation.signs 8 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a9649864926476547254715461547083769274924372a062a4526052874286a160a1)) = box36647_11_gram96_run24 := by decide +kernel

private def box36647_11_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram96_run24.bind (run row36647Orientation.signs 8 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a96498649264765472547154615470837692))).map Grid.toRows)
private def box36647_11_gram96_run32 : Option (Grid 11) := box36647_11_gram96_run32Rows.map Grid.ofRows
private theorem box36647_11_gram96_run32_eq : (box36647_11_gram96_run24.bind (run row36647Orientation.signs 8 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a96498649264765472547154615470837692)) = box36647_11_gram96_run32 := by decide +kernel

private def box36647_11_gram96_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram96_run32.bind (run row36647Orientation.signs 8 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a964))).map Grid.toRows)
private def box36647_11_gram96_run40 : Option (Grid 11) := box36647_11_gram96_run40Rows.map Grid.ofRows
private theorem box36647_11_gram96_run40_eq : (box36647_11_gram96_run32.bind (run row36647Orientation.signs 8 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a964)) = box36647_11_gram96_run40 := by decide +kernel

private def box36647_11_gram96_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram96_run40.bind (run row36647Orientation.signs 8 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a9))).map Grid.toRows)
private def box36647_11_gram96_run48 : Option (Grid 11) := box36647_11_gram96_run48Rows.map Grid.ofRows
private theorem box36647_11_gram96_run48_eq : (box36647_11_gram96_run40.bind (run row36647Orientation.signs 8 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a9)) = box36647_11_gram96_run48 := by decide +kernel

private def box36647_11_gram96_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram96_run48.bind (run row36647Orientation.signs 8 0x80a5a08450747083408380737492809290724072a06298428742))).map Grid.toRows)
private def box36647_11_gram96_run56 : Option (Grid 11) := box36647_11_gram96_run56Rows.map Grid.ofRows
private theorem box36647_11_gram96_run56_eq : (box36647_11_gram96_run48.bind (run row36647Orientation.signs 8 0x80a5a08450747083408380737492809290724072a06298428742)) = box36647_11_gram96_run56 := by decide +kernel

private def box36647_11_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram96_run56.bind (run row36647Orientation.signs 5 0x80a5a084507470834083))).map Grid.toRows)
private def box36647_11_gram96_run64 : Option (Grid 11) := box36647_11_gram96_run64Rows.map Grid.ofRows
private theorem box36647_11_gram96_run64_eq : (box36647_11_gram96_run56.bind (run row36647Orientation.signs 5 0x80a5a084507470834083)) = box36647_11_gram96_run64 := by decide +kernel

private theorem box36647_11_gram96_run : box36647_11_gram94_right.bind (run row36647Orientation.signs 69 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a9649864926476547254715461547083769274924372a062a4526052874286a160a154614051502182a980a97496a965a4654265a16521659564926476547254615476927492a062954260a1925142519541) = box36647_11_gram96_run64 :=
  run_from_eq row36647Orientation.signs 8 61 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a9649864926476547254715461547083769274924372a062a4526052874286a160a154614051502182a980a97496a965a4654265a16521659564926476547254615476927492a062954260a1925142519541 box36647_11_gram96_run0_eq (run_from_eq row36647Orientation.signs 8 53 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a9649864926476547254715461547083769274924372a062a4526052874286a160a154614051502182a980a97496a965a4654265a165216595649264765472546154 box36647_11_gram96_run8_eq (run_from_eq row36647Orientation.signs 8 45 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a9649864926476547254715461547083769274924372a062a4526052874286a160a154614051502182a980a97496a965a465 box36647_11_gram96_run16_eq (run_from_eq row36647Orientation.signs 8 37 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a9649864926476547254715461547083769274924372a062a4526052874286a160a1 box36647_11_gram96_run24_eq (run_from_eq row36647Orientation.signs 8 29 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a96498649264765472547154615470837692 box36647_11_gram96_run32_eq (run_from_eq row36647Orientation.signs 8 21 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a964 box36647_11_gram96_run40_eq (run_from_eq row36647Orientation.signs 8 13 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a9 box36647_11_gram96_run48_eq (run_from_eq row36647Orientation.signs 8 5 0x80a5a08450747083408380737492809290724072a06298428742 box36647_11_gram96_run56_eq (box36647_11_gram96_run64_eq))))))))

def box36647_11_gram96 : Tree 11 := .close 69 0x80a5a08450747083408380737492809290724072a06298428742854270a160a1856142519041502182a943a87496a765a16571652165a384a9649864926476547254715461547083769274924372a062a4526052874286a160a154614051502182a980a97496a965a4654265a16521659564926476547254615476927492a062954260a1925142519541
private theorem box36647_11_gram96_checked : box36647_11_gram96.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram94_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram96_run (by decide +kernel)

def box36647_11_gram94 : Tree 11 := .split 24 0x928682a57692a06260a1856190419864a062605286a19251405150212165816465a2a2654265a1658194619495649164 4 5 (24707699522148) box36647_11_gram95 box36647_11_gram96
private theorem box36647_11_gram94_checked : box36647_11_gram94.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram93_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram94_run box36647_11_gram94_left_eq box36647_11_gram94_right_eq box36647_11_gram95_checked box36647_11_gram96_checked

private def box36647_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram93_right.bind (run row36647Orientation.signs 8 0x5097708380738792809270929041928682a54065986495648564605286a154616051502121656194916481648154))).map Grid.toRows)
private def box36647_11_gram97_run0 : Option (Grid 11) := box36647_11_gram97_run0Rows.map Grid.ofRows
private theorem box36647_11_gram97_run0_eq : (box36647_11_gram93_right.bind (run row36647Orientation.signs 8 0x5097708380738792809270929041928682a54065986495648564605286a154616051502121656194916481648154)) = box36647_11_gram97_run0 := by decide +kernel

private def box36647_11_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram97_run0.bind (run row36647Orientation.signs 8 0x5097708380738792809270929041928682a54065986495648564605286a1))).map Grid.toRows)
private def box36647_11_gram97_run8 : Option (Grid 11) := box36647_11_gram97_run8Rows.map Grid.ofRows
private theorem box36647_11_gram97_run8_eq : (box36647_11_gram97_run0.bind (run row36647Orientation.signs 8 0x5097708380738792809270929041928682a54065986495648564605286a1)) = box36647_11_gram97_run8 := by decide +kernel

private def box36647_11_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram97_run8.bind (run row36647Orientation.signs 7 0x5097708380738792809270929041))).map Grid.toRows)
private def box36647_11_gram97_run16 : Option (Grid 11) := box36647_11_gram97_run16Rows.map Grid.ofRows
private theorem box36647_11_gram97_run16_eq : (box36647_11_gram97_run8.bind (run row36647Orientation.signs 7 0x5097708380738792809270929041)) = box36647_11_gram97_run16 := by decide +kernel

private theorem box36647_11_gram97_run : box36647_11_gram93_right.bind (run row36647Orientation.signs 23 0x5097708380738792809270929041928682a54065986495648564605286a154616051502121656194916481648154) = box36647_11_gram97_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x5097708380738792809270929041928682a54065986495648564605286a154616051502121656194916481648154 box36647_11_gram97_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x5097708380738792809270929041928682a54065986495648564605286a1 box36647_11_gram97_run8_eq (box36647_11_gram97_run16_eq))

def box36647_11_gram97 : Tree 11 := .close 23 0x5097708380738792809270929041928682a54065986495648564605286a154616051502121656194916481648154
private theorem box36647_11_gram97_checked : box36647_11_gram97.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram93_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram97_run (by decide +kernel)

def box36647_11_gram93 : Tree 11 := .split 17 0x86a5856486a5856486a5856465a286a5a26565a2a265915465a261a5a26595648564 4 6 (-124518222493662) box36647_11_gram94 box36647_11_gram97
private theorem box36647_11_gram93_checked : box36647_11_gram93.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram92_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram93_run box36647_11_gram93_left_eq box36647_11_gram93_right_eq box36647_11_gram94_checked box36647_11_gram97_checked

private def box36647_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram92_right.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_11_gram98_run0 : Option (Grid 11) := box36647_11_gram98_run0Rows.map Grid.ofRows
private theorem box36647_11_gram98_run0_eq : (box36647_11_gram92_right.bind (run row36647Orientation.signs 1 0x6152)) = box36647_11_gram98_run0 := by decide +kernel

private theorem box36647_11_gram98_run : box36647_11_gram92_right.bind (run row36647Orientation.signs 1 0x6152) = box36647_11_gram98_run0 :=
  box36647_11_gram98_run0_eq

private def box36647_11_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram98_run0 0 0 4 6 (-124518222493662) false).map Grid.toRows)
private def box36647_11_gram98_left : Option (Grid 11) := box36647_11_gram98_leftRows.map Grid.ofRows
private theorem box36647_11_gram98_left_eq : splitChild? row36647Orientation.signs box36647_11_gram98_run0 0 0 4 6 (-124518222493662) false = box36647_11_gram98_left := by decide +kernel

private def box36647_11_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram98_run0 0 0 4 6 (-124518222493662) true).map Grid.toRows)
private def box36647_11_gram98_right : Option (Grid 11) := box36647_11_gram98_rightRows.map Grid.ofRows
private theorem box36647_11_gram98_right_eq : splitChild? row36647Orientation.signs box36647_11_gram98_run0 0 0 4 6 (-124518222493662) true = box36647_11_gram98_right := by decide +kernel

private def box36647_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram98_left.bind (run row36647Orientation.signs 8 0x6194916461949154a45242a698649564))).map Grid.toRows)
private def box36647_11_gram99_run0 : Option (Grid 11) := box36647_11_gram99_run0Rows.map Grid.ofRows
private theorem box36647_11_gram99_run0_eq : (box36647_11_gram98_left.bind (run row36647Orientation.signs 8 0x6194916461949154a45242a698649564)) = box36647_11_gram99_run0 := by decide +kernel

private theorem box36647_11_gram99_run : box36647_11_gram98_left.bind (run row36647Orientation.signs 8 0x6194916461949154a45242a698649564) = box36647_11_gram99_run0 :=
  box36647_11_gram99_run0_eq

private def box36647_11_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram99_run0 0 0 5 6 (74612961007904) false).map Grid.toRows)
private def box36647_11_gram99_left : Option (Grid 11) := box36647_11_gram99_leftRows.map Grid.ofRows
private theorem box36647_11_gram99_left_eq : splitChild? row36647Orientation.signs box36647_11_gram99_run0 0 0 5 6 (74612961007904) false = box36647_11_gram99_left := by decide +kernel

private def box36647_11_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram99_run0 0 0 5 6 (74612961007904) true).map Grid.toRows)
private def box36647_11_gram99_right : Option (Grid 11) := box36647_11_gram99_rightRows.map Grid.ofRows
private theorem box36647_11_gram99_right_eq : splitChild? row36647Orientation.signs box36647_11_gram99_run0 0 0 5 6 (74612961007904) true = box36647_11_gram99_right := by decide +kernel

private def box36647_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram99_left.bind (run row36647Orientation.signs 8 0x986486a18164a452502186a5426521658194856491646152))).map Grid.toRows)
private def box36647_11_gram100_run0 : Option (Grid 11) := box36647_11_gram100_run0Rows.map Grid.ofRows
private theorem box36647_11_gram100_run0_eq : (box36647_11_gram99_left.bind (run row36647Orientation.signs 8 0x986486a18164a452502186a5426521658194856491646152)) = box36647_11_gram100_run0 := by decide +kernel

private def box36647_11_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram100_run0.bind (run row36647Orientation.signs 4 0x986486a18164a452))).map Grid.toRows)
private def box36647_11_gram100_run8 : Option (Grid 11) := box36647_11_gram100_run8Rows.map Grid.ofRows
private theorem box36647_11_gram100_run8_eq : (box36647_11_gram100_run0.bind (run row36647Orientation.signs 4 0x986486a18164a452)) = box36647_11_gram100_run8 := by decide +kernel

private theorem box36647_11_gram100_run : box36647_11_gram99_left.bind (run row36647Orientation.signs 12 0x986486a18164a452502186a5426521658194856491646152) = box36647_11_gram100_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x986486a18164a452502186a5426521658194856491646152 box36647_11_gram100_run0_eq (box36647_11_gram100_run8_eq)

private def box36647_11_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram100_run8 0 0 4 5 (24707699522148) false).map Grid.toRows)
private def box36647_11_gram100_left : Option (Grid 11) := box36647_11_gram100_leftRows.map Grid.ofRows
private theorem box36647_11_gram100_left_eq : splitChild? row36647Orientation.signs box36647_11_gram100_run8 0 0 4 5 (24707699522148) false = box36647_11_gram100_left := by decide +kernel

private def box36647_11_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram100_run8 0 0 4 5 (24707699522148) true).map Grid.toRows)
private def box36647_11_gram100_right : Option (Grid 11) := box36647_11_gram100_rightRows.map Grid.ofRows
private theorem box36647_11_gram100_right_eq : splitChild? row36647Orientation.signs box36647_11_gram100_run8 0 0 4 5 (24707699522148) true = box36647_11_gram100_right := by decide +kernel

private def box36647_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram100_left.bind (run row36647Orientation.signs 8 0x74967692765472547496765474967654749676547496765474967654749676547692749676549254904182a5749542659564856440519541))).map Grid.toRows)
private def box36647_11_gram101_run0 : Option (Grid 11) := box36647_11_gram101_run0Rows.map Grid.ofRows
private theorem box36647_11_gram101_run0_eq : (box36647_11_gram100_left.bind (run row36647Orientation.signs 8 0x74967692765472547496765474967654749676547496765474967654749676547692749676549254904182a5749542659564856440519541)) = box36647_11_gram101_run0 := by decide +kernel

private def box36647_11_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram101_run0.bind (run row36647Orientation.signs 8 0x74967692765472547496765474967654749676547496765474967654749676547692749676549254))).map Grid.toRows)
private def box36647_11_gram101_run8 : Option (Grid 11) := box36647_11_gram101_run8Rows.map Grid.ofRows
private theorem box36647_11_gram101_run8_eq : (box36647_11_gram101_run0.bind (run row36647Orientation.signs 8 0x74967692765472547496765474967654749676547496765474967654749676547692749676549254)) = box36647_11_gram101_run8 := by decide +kernel

private def box36647_11_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram101_run8.bind (run row36647Orientation.signs 8 0x749676927654725474967654749676547496765474967654))).map Grid.toRows)
private def box36647_11_gram101_run16 : Option (Grid 11) := box36647_11_gram101_run16Rows.map Grid.ofRows
private theorem box36647_11_gram101_run16_eq : (box36647_11_gram101_run8.bind (run row36647Orientation.signs 8 0x749676927654725474967654749676547496765474967654)) = box36647_11_gram101_run16 := by decide +kernel

private def box36647_11_gram101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram101_run16.bind (run row36647Orientation.signs 4 0x7496769276547254))).map Grid.toRows)
private def box36647_11_gram101_run24 : Option (Grid 11) := box36647_11_gram101_run24Rows.map Grid.ofRows
private theorem box36647_11_gram101_run24_eq : (box36647_11_gram101_run16.bind (run row36647Orientation.signs 4 0x7496769276547254)) = box36647_11_gram101_run24 := by decide +kernel

private theorem box36647_11_gram101_run : box36647_11_gram100_left.bind (run row36647Orientation.signs 28 0x74967692765472547496765474967654749676547496765474967654749676547692749676549254904182a5749542659564856440519541) = box36647_11_gram101_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x74967692765472547496765474967654749676547496765474967654749676547692749676549254904182a5749542659564856440519541 box36647_11_gram101_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x74967692765472547496765474967654749676547496765474967654749676547692749676549254 box36647_11_gram101_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x749676927654725474967654749676547496765474967654 box36647_11_gram101_run16_eq (box36647_11_gram101_run24_eq)))

private def box36647_11_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram101_run24 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram101_left : Option (Grid 11) := box36647_11_gram101_leftRows.map Grid.ofRows
private theorem box36647_11_gram101_left_eq : splitChild? row36647Orientation.signs box36647_11_gram101_run24 0 0 4 5 (12231384150709) false = box36647_11_gram101_left := by decide +kernel

private def box36647_11_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram101_run24 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram101_right : Option (Grid 11) := box36647_11_gram101_rightRows.map Grid.ofRows
private theorem box36647_11_gram101_right_eq : splitChild? row36647Orientation.signs box36647_11_gram101_run24 0 0 4 5 (12231384150709) true = box36647_11_gram101_right := by decide +kernel

private def box36647_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram101_left.bind (run row36647Orientation.signs 8 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083827376927496765472547692809243a87496a3847654725482734372874243a87496a3849864765472547692437286a190417496765492547254915481547692749682a5a46542659564856476549254))).map Grid.toRows)
private def box36647_11_gram102_run0 : Option (Grid 11) := box36647_11_gram102_run0Rows.map Grid.ofRows
private theorem box36647_11_gram102_run0_eq : (box36647_11_gram101_left.bind (run row36647Orientation.signs 8 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083827376927496765472547692809243a87496a3847654725482734372874243a87496a3849864765472547692437286a190417496765492547254915481547692749682a5a46542659564856476549254)) = box36647_11_gram102_run0 := by decide +kernel

private def box36647_11_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram102_run0.bind (run row36647Orientation.signs 8 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083827376927496765472547692809243a87496a3847654725482734372874243a87496a3849864765472547692437286a190417496765492547254915481547692))).map Grid.toRows)
private def box36647_11_gram102_run8 : Option (Grid 11) := box36647_11_gram102_run8Rows.map Grid.ofRows
private theorem box36647_11_gram102_run8_eq : (box36647_11_gram102_run0.bind (run row36647Orientation.signs 8 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083827376927496765472547692809243a87496a3847654725482734372874243a87496a3849864765472547692437286a190417496765492547254915481547692)) = box36647_11_gram102_run8 := by decide +kernel

private def box36647_11_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram102_run8.bind (run row36647Orientation.signs 8 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083827376927496765472547692809243a87496a3847654725482734372874243a87496a3849864765472547692437286a1))).map Grid.toRows)
private def box36647_11_gram102_run16 : Option (Grid 11) := box36647_11_gram102_run16Rows.map Grid.ofRows
private theorem box36647_11_gram102_run16_eq : (box36647_11_gram102_run8.bind (run row36647Orientation.signs 8 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083827376927496765472547692809243a87496a3847654725482734372874243a87496a3849864765472547692437286a1)) = box36647_11_gram102_run16 := by decide +kernel

private def box36647_11_gram102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram102_run16.bind (run row36647Orientation.signs 8 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083827376927496765472547692809243a87496a3847654725482734372874243a8))).map Grid.toRows)
private def box36647_11_gram102_run24 : Option (Grid 11) := box36647_11_gram102_run24Rows.map Grid.ofRows
private theorem box36647_11_gram102_run24_eq : (box36647_11_gram102_run16.bind (run row36647Orientation.signs 8 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083827376927496765472547692809243a87496a3847654725482734372874243a8)) = box36647_11_gram102_run24 := by decide +kernel

private def box36647_11_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram102_run24.bind (run row36647Orientation.signs 8 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083827376927496765472547692809243a8))).map Grid.toRows)
private def box36647_11_gram102_run32 : Option (Grid 11) := box36647_11_gram102_run32Rows.map Grid.ofRows
private theorem box36647_11_gram102_run32_eq : (box36647_11_gram102_run24.bind (run row36647Orientation.signs 8 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083827376927496765472547692809243a8)) = box36647_11_gram102_run32 := by decide +kernel

private def box36647_11_gram102_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram102_run32.bind (run row36647Orientation.signs 8 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083))).map Grid.toRows)
private def box36647_11_gram102_run40 : Option (Grid 11) := box36647_11_gram102_run40Rows.map Grid.ofRows
private theorem box36647_11_gram102_run40_eq : (box36647_11_gram102_run32.bind (run row36647Orientation.signs 8 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083)) = box36647_11_gram102_run40 := by decide +kernel

private def box36647_11_gram102_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram102_run40.bind (run row36647Orientation.signs 8 0x9286725470838273879280923210749692867654725482737692874231203210749692863274765472548273769287423120321074969286327476547254827376928742312032107496327476547254827376928742904131207496))).map Grid.toRows)
private def box36647_11_gram102_run48 : Option (Grid 11) := box36647_11_gram102_run48Rows.map Grid.ofRows
private theorem box36647_11_gram102_run48_eq : (box36647_11_gram102_run40.bind (run row36647Orientation.signs 8 0x9286725470838273879280923210749692867654725482737692874231203210749692863274765472548273769287423120321074969286327476547254827376928742312032107496327476547254827376928742904131207496)) = box36647_11_gram102_run48 := by decide +kernel

private def box36647_11_gram102_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram102_run48.bind (run row36647Orientation.signs 8 0x92867254708382738792809232107496928676547254827376928742312032107496928632747654725482737692874231203210749692863274765472548273769287423120321074963274))).map Grid.toRows)
private def box36647_11_gram102_run56 : Option (Grid 11) := box36647_11_gram102_run56Rows.map Grid.ofRows
private theorem box36647_11_gram102_run56_eq : (box36647_11_gram102_run48.bind (run row36647Orientation.signs 8 0x92867254708382738792809232107496928676547254827376928742312032107496928632747654725482737692874231203210749692863274765472548273769287423120321074963274)) = box36647_11_gram102_run56 := by decide +kernel

private def box36647_11_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram102_run56.bind (run row36647Orientation.signs 8 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654))).map Grid.toRows)
private def box36647_11_gram102_run64 : Option (Grid 11) := box36647_11_gram102_run64Rows.map Grid.ofRows
private theorem box36647_11_gram102_run64_eq : (box36647_11_gram102_run56.bind (run row36647Orientation.signs 8 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654)) = box36647_11_gram102_run64 := by decide +kernel

private def box36647_11_gram102_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram102_run64.bind (run row36647Orientation.signs 8 0x9286725470838273879280923210749692867654725482737692874231203210749692863274765472548273))).map Grid.toRows)
private def box36647_11_gram102_run72 : Option (Grid 11) := box36647_11_gram102_run72Rows.map Grid.ofRows
private theorem box36647_11_gram102_run72_eq : (box36647_11_gram102_run64.bind (run row36647Orientation.signs 8 0x9286725470838273879280923210749692867654725482737692874231203210749692863274765472548273)) = box36647_11_gram102_run72 := by decide +kernel

private def box36647_11_gram102_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram102_run72.bind (run row36647Orientation.signs 8 0x92867254708382738792809232107496928676547254827376928742))).map Grid.toRows)
private def box36647_11_gram102_run80 : Option (Grid 11) := box36647_11_gram102_run80Rows.map Grid.ofRows
private theorem box36647_11_gram102_run80_eq : (box36647_11_gram102_run72.bind (run row36647Orientation.signs 8 0x92867254708382738792809232107496928676547254827376928742)) = box36647_11_gram102_run80 := by decide +kernel

private def box36647_11_gram102_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram102_run80.bind (run row36647Orientation.signs 6 0x928672547083827387928092))).map Grid.toRows)
private def box36647_11_gram102_run88 : Option (Grid 11) := box36647_11_gram102_run88Rows.map Grid.ofRows
private theorem box36647_11_gram102_run88_eq : (box36647_11_gram102_run80.bind (run row36647Orientation.signs 6 0x928672547083827387928092)) = box36647_11_gram102_run88 := by decide +kernel

private theorem box36647_11_gram102_run : box36647_11_gram101_left.bind (run row36647Orientation.signs 94 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083827376927496765472547692809243a87496a3847654725482734372874243a87496a3849864765472547692437286a190417496765492547254915481547692749682a5a46542659564856476549254) = box36647_11_gram102_run88 :=
  run_from_eq row36647Orientation.signs 8 86 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083827376927496765472547692809243a87496a3847654725482734372874243a87496a3849864765472547692437286a190417496765492547254915481547692749682a5a46542659564856476549254 box36647_11_gram102_run0_eq (run_from_eq row36647Orientation.signs 8 78 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083827376927496765472547692809243a87496a3847654725482734372874243a87496a3849864765472547692437286a190417496765492547254915481547692 box36647_11_gram102_run8_eq (run_from_eq row36647Orientation.signs 8 70 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083827376927496765472547692809243a87496a3847654725482734372874243a87496a3849864765472547692437286a1 box36647_11_gram102_run16_eq (run_from_eq row36647Orientation.signs 8 62 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083827376927496765472547692809243a87496a3847654725482734372874243a8 box36647_11_gram102_run24_eq (run_from_eq row36647Orientation.signs 8 54 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083827376927496765472547692809243a8 box36647_11_gram102_run32_eq (run_from_eq row36647Orientation.signs 8 46 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083 box36647_11_gram102_run40_eq (run_from_eq row36647Orientation.signs 8 38 0x9286725470838273879280923210749692867654725482737692874231203210749692863274765472548273769287423120321074969286327476547254827376928742312032107496327476547254827376928742904131207496 box36647_11_gram102_run48_eq (run_from_eq row36647Orientation.signs 8 30 0x92867254708382738792809232107496928676547254827376928742312032107496928632747654725482737692874231203210749692863274765472548273769287423120321074963274 box36647_11_gram102_run56_eq (run_from_eq row36647Orientation.signs 8 22 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654 box36647_11_gram102_run64_eq (run_from_eq row36647Orientation.signs 8 14 0x9286725470838273879280923210749692867654725482737692874231203210749692863274765472548273 box36647_11_gram102_run72_eq (run_from_eq row36647Orientation.signs 8 6 0x92867254708382738792809232107496928676547254827376928742 box36647_11_gram102_run80_eq (box36647_11_gram102_run88_eq)))))))))))

private def box36647_11_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram102_run88 0 0 4 6 (-136994537865101) false).map Grid.toRows)
private def box36647_11_gram102_left : Option (Grid 11) := box36647_11_gram102_leftRows.map Grid.ofRows
private theorem box36647_11_gram102_left_eq : splitChild? row36647Orientation.signs box36647_11_gram102_run88 0 0 4 6 (-136994537865101) false = box36647_11_gram102_left := by decide +kernel

private def box36647_11_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram102_run88 0 0 4 6 (-136994537865101) true).map Grid.toRows)
private def box36647_11_gram102_right : Option (Grid 11) := box36647_11_gram102_rightRows.map Grid.ofRows
private theorem box36647_11_gram102_right_eq : splitChild? row36647Orientation.signs box36647_11_gram102_run88 0 0 4 6 (-136994537865101) true = box36647_11_gram102_right := by decide +kernel

private def box36647_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram102_left.bind (run row36647Orientation.signs 8 0x605260515097619495647083879280929072))).map Grid.toRows)
private def box36647_11_gram103_run0 : Option (Grid 11) := box36647_11_gram103_run0Rows.map Grid.ofRows
private theorem box36647_11_gram103_run0_eq : (box36647_11_gram102_left.bind (run row36647Orientation.signs 8 0x605260515097619495647083879280929072)) = box36647_11_gram103_run0 := by decide +kernel

private def box36647_11_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram103_run0.bind (run row36647Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36647_11_gram103_run8 : Option (Grid 11) := box36647_11_gram103_run8Rows.map Grid.ofRows
private theorem box36647_11_gram103_run8_eq : (box36647_11_gram103_run0.bind (run row36647Orientation.signs 1 0x6052)) = box36647_11_gram103_run8 := by decide +kernel

private theorem box36647_11_gram103_run : box36647_11_gram102_left.bind (run row36647Orientation.signs 9 0x605260515097619495647083879280929072) = box36647_11_gram103_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x605260515097619495647083879280929072 box36647_11_gram103_run0_eq (box36647_11_gram103_run8_eq)

def box36647_11_gram103 : Tree 11 := .close 9 0x605260515097619495647083879280929072
private theorem box36647_11_gram103_checked : box36647_11_gram103.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram102_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram103_run (by decide +kernel)

private def box36647_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram102_right.bind (run row36647Orientation.signs 8 0x705470838073806250626052874286a1605142705097749682a56194956485648164765470838792769280929072))).map Grid.toRows)
private def box36647_11_gram104_run0 : Option (Grid 11) := box36647_11_gram104_run0Rows.map Grid.ofRows
private theorem box36647_11_gram104_run0_eq : (box36647_11_gram102_right.bind (run row36647Orientation.signs 8 0x705470838073806250626052874286a1605142705097749682a56194956485648164765470838792769280929072)) = box36647_11_gram104_run0 := by decide +kernel

private def box36647_11_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram104_run0.bind (run row36647Orientation.signs 8 0x705470838073806250626052874286a1605142705097749682a561949564))).map Grid.toRows)
private def box36647_11_gram104_run8 : Option (Grid 11) := box36647_11_gram104_run8Rows.map Grid.ofRows
private theorem box36647_11_gram104_run8_eq : (box36647_11_gram104_run0.bind (run row36647Orientation.signs 8 0x705470838073806250626052874286a1605142705097749682a561949564)) = box36647_11_gram104_run8 := by decide +kernel

private def box36647_11_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram104_run8.bind (run row36647Orientation.signs 7 0x7054708380738062506260528742))).map Grid.toRows)
private def box36647_11_gram104_run16 : Option (Grid 11) := box36647_11_gram104_run16Rows.map Grid.ofRows
private theorem box36647_11_gram104_run16_eq : (box36647_11_gram104_run8.bind (run row36647Orientation.signs 7 0x7054708380738062506260528742)) = box36647_11_gram104_run16 := by decide +kernel

private theorem box36647_11_gram104_run : box36647_11_gram102_right.bind (run row36647Orientation.signs 23 0x705470838073806250626052874286a1605142705097749682a56194956485648164765470838792769280929072) = box36647_11_gram104_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x705470838073806250626052874286a1605142705097749682a56194956485648164765470838792769280929072 box36647_11_gram104_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x705470838073806250626052874286a1605142705097749682a561949564 box36647_11_gram104_run8_eq (box36647_11_gram104_run16_eq))

def box36647_11_gram104 : Tree 11 := .close 23 0x705470838073806250626052874286a1605142705097749682a56194956485648164765470838792769280929072
private theorem box36647_11_gram104_checked : box36647_11_gram104.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram102_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram104_run (by decide +kernel)

def box36647_11_gram102 : Tree 11 := .split 94 0x928672547083827387928092321074969286765472548273769287423120321074969286327476547254827376928742312032107496928632747654725482737692874231203210749632747654725482737692874290413120749632747654725440723270749676547083827376927496765472547692809243a87496a3847654725482734372874243a87496a3849864765472547692437286a190417496765492547254915481547692749682a5a46542659564856476549254 4 6 (-136994537865101) box36647_11_gram103 box36647_11_gram104
private theorem box36647_11_gram102_checked : box36647_11_gram102.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram101_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram102_run box36647_11_gram102_left_eq box36647_11_gram102_right_eq box36647_11_gram103_checked box36647_11_gram104_checked

private def box36647_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram101_right.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a052874274517041712050977254715470838273769274928092907240728742904132707254708382737492809290724072874290413270725470838273749280928742405150217496a964926476549254725421548273769287427496a465426595647654925472544251))).map Grid.toRows)
private def box36647_11_gram105_run0 : Option (Grid 11) := box36647_11_gram105_run0Rows.map Grid.ofRows
private theorem box36647_11_gram105_run0_eq : (box36647_11_gram101_right.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a052874274517041712050977254715470838273769274928092907240728742904132707254708382737492809290724072874290413270725470838273749280928742405150217496a964926476549254725421548273769287427496a465426595647654925472544251)) = box36647_11_gram105_run0 := by decide +kernel

private def box36647_11_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram105_run0.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a052874274517041712050977254715470838273769274928092907240728742904132707254708382737492809290724072874290413270725470838273749280928742405150217496a96492647654925472542154827376928742))).map Grid.toRows)
private def box36647_11_gram105_run8 : Option (Grid 11) := box36647_11_gram105_run8Rows.map Grid.ofRows
private theorem box36647_11_gram105_run8_eq : (box36647_11_gram105_run0.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a052874274517041712050977254715470838273769274928092907240728742904132707254708382737492809290724072874290413270725470838273749280928742405150217496a96492647654925472542154827376928742)) = box36647_11_gram105_run8 := by decide +kernel

private def box36647_11_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram105_run8.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a052874274517041712050977254715470838273769274928092907240728742904132707254708382737492809290724072874290413270725470838273749280928742405150217496a964))).map Grid.toRows)
private def box36647_11_gram105_run16 : Option (Grid 11) := box36647_11_gram105_run16Rows.map Grid.ofRows
private theorem box36647_11_gram105_run16_eq : (box36647_11_gram105_run8.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a052874274517041712050977254715470838273769274928092907240728742904132707254708382737492809290724072874290413270725470838273749280928742405150217496a964)) = box36647_11_gram105_run16 := by decide +kernel

private def box36647_11_gram105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram105_run16.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a05287427451704171205097725471547083827376927492809290724072874290413270725470838273749280929072407287429041327072547083))).map Grid.toRows)
private def box36647_11_gram105_run24 : Option (Grid 11) := box36647_11_gram105_run24Rows.map Grid.ofRows
private theorem box36647_11_gram105_run24_eq : (box36647_11_gram105_run16.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a05287427451704171205097725471547083827376927492809290724072874290413270725470838273749280929072407287429041327072547083)) = box36647_11_gram105_run24 := by decide +kernel

private def box36647_11_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram105_run24.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a052874274517041712050977254715470838273769274928092907240728742904132707254708382737492))).map Grid.toRows)
private def box36647_11_gram105_run32 : Option (Grid 11) := box36647_11_gram105_run32Rows.map Grid.ofRows
private theorem box36647_11_gram105_run32_eq : (box36647_11_gram105_run24.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a052874274517041712050977254715470838273769274928092907240728742904132707254708382737492)) = box36647_11_gram105_run32 := by decide +kernel

private def box36647_11_gram105_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram105_run32.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a0528742745170417120509772547154708382737692749280929072))).map Grid.toRows)
private def box36647_11_gram105_run40 : Option (Grid 11) := box36647_11_gram105_run40Rows.map Grid.ofRows
private theorem box36647_11_gram105_run40_eq : (box36647_11_gram105_run32.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a0528742745170417120509772547154708382737692749280929072)) = box36647_11_gram105_run40 := by decide +kernel

private def box36647_11_gram105_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram105_run40.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a05287427451704171205097))).map Grid.toRows)
private def box36647_11_gram105_run48 : Option (Grid 11) := box36647_11_gram105_run48Rows.map Grid.ofRows
private theorem box36647_11_gram105_run48_eq : (box36647_11_gram105_run40.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a05287427451704171205097)) = box36647_11_gram105_run48 := by decide +kernel

private def box36647_11_gram105_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram105_run48.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a08472547154708380737692749280929072))).map Grid.toRows)
private def box36647_11_gram105_run56 : Option (Grid 11) := box36647_11_gram105_run56Rows.map Grid.ofRows
private theorem box36647_11_gram105_run56_eq : (box36647_11_gram105_run48.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a08472547154708380737692749280929072)) = box36647_11_gram105_run56 := by decide +kernel

private def box36647_11_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram105_run56.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a084))).map Grid.toRows)
private def box36647_11_gram105_run64 : Option (Grid 11) := box36647_11_gram105_run64Rows.map Grid.ofRows
private theorem box36647_11_gram105_run64_eq : (box36647_11_gram105_run56.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a084)) = box36647_11_gram105_run64 := by decide +kernel

private def box36647_11_gram105_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram105_run64.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742))).map Grid.toRows)
private def box36647_11_gram105_run72 : Option (Grid 11) := box36647_11_gram105_run72Rows.map Grid.ofRows
private theorem box36647_11_gram105_run72_eq : (box36647_11_gram105_run64.bind (run row36647Orientation.signs 8 0x2180816021508140812050a8a09882a580a580736072a0628742)) = box36647_11_gram105_run72 := by decide +kernel

private def box36647_11_gram105_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram105_run72.bind (run row36647Orientation.signs 5 0x21808160215081408120))).map Grid.toRows)
private def box36647_11_gram105_run80 : Option (Grid 11) := box36647_11_gram105_run80Rows.map Grid.ofRows
private theorem box36647_11_gram105_run80_eq : (box36647_11_gram105_run72.bind (run row36647Orientation.signs 5 0x21808160215081408120)) = box36647_11_gram105_run80 := by decide +kernel

private theorem box36647_11_gram105_run : box36647_11_gram101_right.bind (run row36647Orientation.signs 85 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a052874274517041712050977254715470838273769274928092907240728742904132707254708382737492809290724072874290413270725470838273749280928742405150217496a964926476549254725421548273769287427496a465426595647654925472544251) = box36647_11_gram105_run80 :=
  run_from_eq row36647Orientation.signs 8 77 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a052874274517041712050977254715470838273769274928092907240728742904132707254708382737492809290724072874290413270725470838273749280928742405150217496a964926476549254725421548273769287427496a465426595647654925472544251 box36647_11_gram105_run0_eq (run_from_eq row36647Orientation.signs 8 69 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a052874274517041712050977254715470838273769274928092907240728742904132707254708382737492809290724072874290413270725470838273749280928742405150217496a96492647654925472542154827376928742 box36647_11_gram105_run8_eq (run_from_eq row36647Orientation.signs 8 61 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a052874274517041712050977254715470838273769274928092907240728742904132707254708382737492809290724072874290413270725470838273749280928742405150217496a964 box36647_11_gram105_run16_eq (run_from_eq row36647Orientation.signs 8 53 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a05287427451704171205097725471547083827376927492809290724072874290413270725470838273749280929072407287429041327072547083 box36647_11_gram105_run24_eq (run_from_eq row36647Orientation.signs 8 45 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a052874274517041712050977254715470838273769274928092907240728742904132707254708382737492 box36647_11_gram105_run32_eq (run_from_eq row36647Orientation.signs 8 37 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a0528742745170417120509772547154708382737692749280929072 box36647_11_gram105_run40_eq (run_from_eq row36647Orientation.signs 8 29 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a05287427451704171205097 box36647_11_gram105_run48_eq (run_from_eq row36647Orientation.signs 8 21 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a08472547154708380737692749280929072 box36647_11_gram105_run56_eq (run_from_eq row36647Orientation.signs 8 13 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a084 box36647_11_gram105_run64_eq (run_from_eq row36647Orientation.signs 8 5 0x2180816021508140812050a8a09882a580a580736072a0628742 box36647_11_gram105_run72_eq (box36647_11_gram105_run80_eq))))))))))

def box36647_11_gram105 : Tree 11 := .close 85 0x2180816021508140812050a8a09882a580a580736072a0628742854260a1704150418290a0985097a0847254715470838073769274928092907260724072a052874274517041712050977254715470838273769274928092907240728742904132707254708382737492809290724072874290413270725470838273749280928742405150217496a964926476549254725421548273769287427496a465426595647654925472544251
private theorem box36647_11_gram105_checked : box36647_11_gram105.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram101_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram105_run (by decide +kernel)

def box36647_11_gram101 : Tree 11 := .split 28 0x74967692765472547496765474967654749676547496765474967654749676547692749676549254904182a5749542659564856440519541 4 5 (12231384150709) box36647_11_gram102 box36647_11_gram105
private theorem box36647_11_gram101_checked : box36647_11_gram101.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram100_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram101_run box36647_11_gram101_left_eq box36647_11_gram101_right_eq box36647_11_gram102_checked box36647_11_gram105_checked

private def box36647_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram100_right.bind (run row36647Orientation.signs 8 0xa761a7317631312032103176a384327472547154749263724372764263a13270312043a8a38463843274725470547692749243727254749243a892649254a461502142652165956461544251))).map Grid.toRows)
private def box36647_11_gram106_run0 : Option (Grid 11) := box36647_11_gram106_run0Rows.map Grid.ofRows
private theorem box36647_11_gram106_run0_eq : (box36647_11_gram100_right.bind (run row36647Orientation.signs 8 0xa761a7317631312032103176a384327472547154749263724372764263a13270312043a8a38463843274725470547692749243727254749243a892649254a461502142652165956461544251)) = box36647_11_gram106_run0 := by decide +kernel

private def box36647_11_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram106_run0.bind (run row36647Orientation.signs 8 0xa761a7317631312032103176a384327472547154749263724372764263a13270312043a8a38463843274725470547692749243727254749243a89264))).map Grid.toRows)
private def box36647_11_gram106_run8 : Option (Grid 11) := box36647_11_gram106_run8Rows.map Grid.ofRows
private theorem box36647_11_gram106_run8_eq : (box36647_11_gram106_run0.bind (run row36647Orientation.signs 8 0xa761a7317631312032103176a384327472547154749263724372764263a13270312043a8a38463843274725470547692749243727254749243a89264)) = box36647_11_gram106_run8 := by decide +kernel

private def box36647_11_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram106_run8.bind (run row36647Orientation.signs 8 0xa761a7317631312032103176a384327472547154749263724372764263a13270312043a8a384638432747254))).map Grid.toRows)
private def box36647_11_gram106_run16 : Option (Grid 11) := box36647_11_gram106_run16Rows.map Grid.ofRows
private theorem box36647_11_gram106_run16_eq : (box36647_11_gram106_run8.bind (run row36647Orientation.signs 8 0xa761a7317631312032103176a384327472547154749263724372764263a13270312043a8a384638432747254)) = box36647_11_gram106_run16 := by decide +kernel

private def box36647_11_gram106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram106_run16.bind (run row36647Orientation.signs 8 0xa761a7317631312032103176a3843274725471547492637243727642))).map Grid.toRows)
private def box36647_11_gram106_run24 : Option (Grid 11) := box36647_11_gram106_run24Rows.map Grid.ofRows
private theorem box36647_11_gram106_run24_eq : (box36647_11_gram106_run16.bind (run row36647Orientation.signs 8 0xa761a7317631312032103176a3843274725471547492637243727642)) = box36647_11_gram106_run24 := by decide +kernel

private def box36647_11_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram106_run24.bind (run row36647Orientation.signs 6 0xa761a7317631312032103176))).map Grid.toRows)
private def box36647_11_gram106_run32 : Option (Grid 11) := box36647_11_gram106_run32Rows.map Grid.ofRows
private theorem box36647_11_gram106_run32_eq : (box36647_11_gram106_run24.bind (run row36647Orientation.signs 6 0xa761a7317631312032103176)) = box36647_11_gram106_run32 := by decide +kernel

private theorem box36647_11_gram106_run : box36647_11_gram100_right.bind (run row36647Orientation.signs 38 0xa761a7317631312032103176a384327472547154749263724372764263a13270312043a8a38463843274725470547692749243727254749243a892649254a461502142652165956461544251) = box36647_11_gram106_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0xa761a7317631312032103176a384327472547154749263724372764263a13270312043a8a38463843274725470547692749243727254749243a892649254a461502142652165956461544251 box36647_11_gram106_run0_eq (run_from_eq row36647Orientation.signs 8 22 0xa761a7317631312032103176a384327472547154749263724372764263a13270312043a8a38463843274725470547692749243727254749243a89264 box36647_11_gram106_run8_eq (run_from_eq row36647Orientation.signs 8 14 0xa761a7317631312032103176a384327472547154749263724372764263a13270312043a8a384638432747254 box36647_11_gram106_run16_eq (run_from_eq row36647Orientation.signs 8 6 0xa761a7317631312032103176a3843274725471547492637243727642 box36647_11_gram106_run24_eq (box36647_11_gram106_run32_eq))))

def box36647_11_gram106 : Tree 11 := .close 38 0xa761a7317631312032103176a384327472547154749263724372764263a13270312043a8a38463843274725470547692749243727254749243a892649254a461502142652165956461544251
private theorem box36647_11_gram106_checked : box36647_11_gram106.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram100_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram106_run (by decide +kernel)

def box36647_11_gram100 : Tree 11 := .split 12 0x986486a18164a452502186a5426521658194856491646152 4 5 (24707699522148) box36647_11_gram101 box36647_11_gram106
private theorem box36647_11_gram100_checked : box36647_11_gram100.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram99_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram100_run box36647_11_gram100_left_eq box36647_11_gram100_right_eq box36647_11_gram101_checked box36647_11_gram106_checked

private def box36647_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram99_right.bind (run row36647Orientation.signs 5 0x43a886a4a46581946152))).map Grid.toRows)
private def box36647_11_gram107_run0 : Option (Grid 11) := box36647_11_gram107_run0Rows.map Grid.ofRows
private theorem box36647_11_gram107_run0_eq : (box36647_11_gram99_right.bind (run row36647Orientation.signs 5 0x43a886a4a46581946152)) = box36647_11_gram107_run0 := by decide +kernel

private theorem box36647_11_gram107_run : box36647_11_gram99_right.bind (run row36647Orientation.signs 5 0x43a886a4a46581946152) = box36647_11_gram107_run0 :=
  box36647_11_gram107_run0_eq

private def box36647_11_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram107_run0 0 0 4 5 (24707699522148) false).map Grid.toRows)
private def box36647_11_gram107_left : Option (Grid 11) := box36647_11_gram107_leftRows.map Grid.ofRows
private theorem box36647_11_gram107_left_eq : splitChild? row36647Orientation.signs box36647_11_gram107_run0 0 0 4 5 (24707699522148) false = box36647_11_gram107_left := by decide +kernel

private def box36647_11_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram107_run0 0 0 4 5 (24707699522148) true).map Grid.toRows)
private def box36647_11_gram107_right : Option (Grid 11) := box36647_11_gram107_rightRows.map Grid.ofRows
private theorem box36647_11_gram107_right_eq : splitChild? row36647Orientation.signs box36647_11_gram107_run0 0 0 4 5 (24707699522148) true = box36647_11_gram107_right := by decide +kernel

private theorem box36647_11_gram108_run : box36647_11_gram107_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram107_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram107_left

private def box36647_11_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram107_left 0 0 5 6 (87089276379343) false).map Grid.toRows)
private def box36647_11_gram108_left : Option (Grid 11) := box36647_11_gram108_leftRows.map Grid.ofRows
private theorem box36647_11_gram108_left_eq : splitChild? row36647Orientation.signs box36647_11_gram107_left 0 0 5 6 (87089276379343) false = box36647_11_gram108_left := by decide +kernel

private def box36647_11_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram107_left 0 0 5 6 (87089276379343) true).map Grid.toRows)
private def box36647_11_gram108_right : Option (Grid 11) := box36647_11_gram108_rightRows.map Grid.ofRows
private theorem box36647_11_gram108_right_eq : splitChild? row36647Orientation.signs box36647_11_gram107_left 0 0 5 6 (87089276379343) true = box36647_11_gram108_right := by decide +kernel

private def box36647_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram108_left.bind (run row36647Orientation.signs 8 0x92a6a964986486a140515021a465a2654265a1652165916481646152))).map Grid.toRows)
private def box36647_11_gram109_run0 : Option (Grid 11) := box36647_11_gram109_run0Rows.map Grid.ofRows
private theorem box36647_11_gram109_run0_eq : (box36647_11_gram108_left.bind (run row36647Orientation.signs 8 0x92a6a964986486a140515021a465a2654265a1652165916481646152)) = box36647_11_gram109_run0 := by decide +kernel

private def box36647_11_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram109_run0.bind (run row36647Orientation.signs 6 0x92a6a964986486a140515021))).map Grid.toRows)
private def box36647_11_gram109_run8 : Option (Grid 11) := box36647_11_gram109_run8Rows.map Grid.ofRows
private theorem box36647_11_gram109_run8_eq : (box36647_11_gram109_run0.bind (run row36647Orientation.signs 6 0x92a6a964986486a140515021)) = box36647_11_gram109_run8 := by decide +kernel

private theorem box36647_11_gram109_run : box36647_11_gram108_left.bind (run row36647Orientation.signs 14 0x92a6a964986486a140515021a465a2654265a1652165916481646152) = box36647_11_gram109_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x92a6a964986486a140515021a465a2654265a1652165916481646152 box36647_11_gram109_run0_eq (box36647_11_gram109_run8_eq)

private def box36647_11_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram109_run8 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram109_left : Option (Grid 11) := box36647_11_gram109_leftRows.map Grid.ofRows
private theorem box36647_11_gram109_left_eq : splitChild? row36647Orientation.signs box36647_11_gram109_run8 0 0 4 5 (12231384150709) false = box36647_11_gram109_left := by decide +kernel

private def box36647_11_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram109_run8 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram109_right : Option (Grid 11) := box36647_11_gram109_rightRows.map Grid.ofRows
private theorem box36647_11_gram109_right_eq : splitChild? row36647Orientation.signs box36647_11_gram109_run8 0 0 4 5 (12231384150709) true = box36647_11_gram109_right := by decide +kernel

private def box36647_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram109_left.bind (run row36647Orientation.signs 8 0x9570956090755062605260515097708387928092829092a6a96472548061904182a57495a4654265956485646052405195415041))).map Grid.toRows)
private def box36647_11_gram110_run0 : Option (Grid 11) := box36647_11_gram110_run0Rows.map Grid.ofRows
private theorem box36647_11_gram110_run0_eq : (box36647_11_gram109_left.bind (run row36647Orientation.signs 8 0x9570956090755062605260515097708387928092829092a6a96472548061904182a57495a4654265956485646052405195415041)) = box36647_11_gram110_run0 := by decide +kernel

private def box36647_11_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram110_run0.bind (run row36647Orientation.signs 8 0x9570956090755062605260515097708387928092829092a6a96472548061904182a57495))).map Grid.toRows)
private def box36647_11_gram110_run8 : Option (Grid 11) := box36647_11_gram110_run8Rows.map Grid.ofRows
private theorem box36647_11_gram110_run8_eq : (box36647_11_gram110_run0.bind (run row36647Orientation.signs 8 0x9570956090755062605260515097708387928092829092a6a96472548061904182a57495)) = box36647_11_gram110_run8 := by decide +kernel

private def box36647_11_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram110_run8.bind (run row36647Orientation.signs 8 0x9570956090755062605260515097708387928092))).map Grid.toRows)
private def box36647_11_gram110_run16 : Option (Grid 11) := box36647_11_gram110_run16Rows.map Grid.ofRows
private theorem box36647_11_gram110_run16_eq : (box36647_11_gram110_run8.bind (run row36647Orientation.signs 8 0x9570956090755062605260515097708387928092)) = box36647_11_gram110_run16 := by decide +kernel

private def box36647_11_gram110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram110_run16.bind (run row36647Orientation.signs 2 0x95709560))).map Grid.toRows)
private def box36647_11_gram110_run24 : Option (Grid 11) := box36647_11_gram110_run24Rows.map Grid.ofRows
private theorem box36647_11_gram110_run24_eq : (box36647_11_gram110_run16.bind (run row36647Orientation.signs 2 0x95709560)) = box36647_11_gram110_run24 := by decide +kernel

private theorem box36647_11_gram110_run : box36647_11_gram109_left.bind (run row36647Orientation.signs 26 0x9570956090755062605260515097708387928092829092a6a96472548061904182a57495a4654265956485646052405195415041) = box36647_11_gram110_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x9570956090755062605260515097708387928092829092a6a96472548061904182a57495a4654265956485646052405195415041 box36647_11_gram110_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x9570956090755062605260515097708387928092829092a6a96472548061904182a57495 box36647_11_gram110_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x9570956090755062605260515097708387928092 box36647_11_gram110_run16_eq (box36647_11_gram110_run24_eq)))

def box36647_11_gram110 : Tree 11 := .close 26 0x9570956090755062605260515097708387928092829092a6a96472548061904182a57495a4654265956485646052405195415041
private theorem box36647_11_gram110_checked : box36647_11_gram110.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram109_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram110_run (by decide +kernel)

private def box36647_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram109_right.bind (run row36647Orientation.signs 8 0x705470838073749280927092874290415021402182a9749682a542652165a96498648564926491647654725461547492a45264524251))).map Grid.toRows)
private def box36647_11_gram111_run0 : Option (Grid 11) := box36647_11_gram111_run0Rows.map Grid.ofRows
private theorem box36647_11_gram111_run0_eq : (box36647_11_gram109_right.bind (run row36647Orientation.signs 8 0x705470838073749280927092874290415021402182a9749682a542652165a96498648564926491647654725461547492a45264524251)) = box36647_11_gram111_run0 := by decide +kernel

private def box36647_11_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram111_run0.bind (run row36647Orientation.signs 8 0x705470838073749280927092874290415021402182a9749682a542652165a964986485649264))).map Grid.toRows)
private def box36647_11_gram111_run8 : Option (Grid 11) := box36647_11_gram111_run8Rows.map Grid.ofRows
private theorem box36647_11_gram111_run8_eq : (box36647_11_gram111_run0.bind (run row36647Orientation.signs 8 0x705470838073749280927092874290415021402182a9749682a542652165a964986485649264)) = box36647_11_gram111_run8 := by decide +kernel

private def box36647_11_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram111_run8.bind (run row36647Orientation.signs 8 0x705470838073749280927092874290415021402182a9))).map Grid.toRows)
private def box36647_11_gram111_run16 : Option (Grid 11) := box36647_11_gram111_run16Rows.map Grid.ofRows
private theorem box36647_11_gram111_run16_eq : (box36647_11_gram111_run8.bind (run row36647Orientation.signs 8 0x705470838073749280927092874290415021402182a9)) = box36647_11_gram111_run16 := by decide +kernel

private def box36647_11_gram111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram111_run16.bind (run row36647Orientation.signs 3 0x705470838073))).map Grid.toRows)
private def box36647_11_gram111_run24 : Option (Grid 11) := box36647_11_gram111_run24Rows.map Grid.ofRows
private theorem box36647_11_gram111_run24_eq : (box36647_11_gram111_run16.bind (run row36647Orientation.signs 3 0x705470838073)) = box36647_11_gram111_run24 := by decide +kernel

private theorem box36647_11_gram111_run : box36647_11_gram109_right.bind (run row36647Orientation.signs 27 0x705470838073749280927092874290415021402182a9749682a542652165a96498648564926491647654725461547492a45264524251) = box36647_11_gram111_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x705470838073749280927092874290415021402182a9749682a542652165a96498648564926491647654725461547492a45264524251 box36647_11_gram111_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x705470838073749280927092874290415021402182a9749682a542652165a964986485649264 box36647_11_gram111_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x705470838073749280927092874290415021402182a9 box36647_11_gram111_run16_eq (box36647_11_gram111_run24_eq)))

def box36647_11_gram111 : Tree 11 := .close 27 0x705470838073749280927092874290415021402182a9749682a542652165a96498648564926491647654725461547492a45264524251
private theorem box36647_11_gram111_checked : box36647_11_gram111.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram109_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram111_run (by decide +kernel)

def box36647_11_gram109 : Tree 11 := .split 14 0x92a6a964986486a140515021a465a2654265a1652165916481646152 4 5 (12231384150709) box36647_11_gram110 box36647_11_gram111
private theorem box36647_11_gram109_checked : box36647_11_gram109.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram108_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram109_run box36647_11_gram109_left_eq box36647_11_gram109_right_eq box36647_11_gram110_checked box36647_11_gram111_checked

private def box36647_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram108_right.bind (run row36647Orientation.signs 8 0x9041406160525061604192a6a964986486a140515021a465a2654265a1652165916481646152))).map Grid.toRows)
private def box36647_11_gram112_run0 : Option (Grid 11) := box36647_11_gram112_run0Rows.map Grid.ofRows
private theorem box36647_11_gram112_run0_eq : (box36647_11_gram108_right.bind (run row36647Orientation.signs 8 0x9041406160525061604192a6a964986486a140515021a465a2654265a1652165916481646152)) = box36647_11_gram112_run0 := by decide +kernel

private def box36647_11_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram112_run0.bind (run row36647Orientation.signs 8 0x9041406160525061604192a6a964986486a140515021))).map Grid.toRows)
private def box36647_11_gram112_run8 : Option (Grid 11) := box36647_11_gram112_run8Rows.map Grid.ofRows
private theorem box36647_11_gram112_run8_eq : (box36647_11_gram112_run0.bind (run row36647Orientation.signs 8 0x9041406160525061604192a6a964986486a140515021)) = box36647_11_gram112_run8 := by decide +kernel

private def box36647_11_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram112_run8.bind (run row36647Orientation.signs 3 0x904140616052))).map Grid.toRows)
private def box36647_11_gram112_run16 : Option (Grid 11) := box36647_11_gram112_run16Rows.map Grid.ofRows
private theorem box36647_11_gram112_run16_eq : (box36647_11_gram112_run8.bind (run row36647Orientation.signs 3 0x904140616052)) = box36647_11_gram112_run16 := by decide +kernel

private theorem box36647_11_gram112_run : box36647_11_gram108_right.bind (run row36647Orientation.signs 19 0x9041406160525061604192a6a964986486a140515021a465a2654265a1652165916481646152) = box36647_11_gram112_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x9041406160525061604192a6a964986486a140515021a465a2654265a1652165916481646152 box36647_11_gram112_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x9041406160525061604192a6a964986486a140515021 box36647_11_gram112_run8_eq (box36647_11_gram112_run16_eq))

private def box36647_11_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram112_run16 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram112_left : Option (Grid 11) := box36647_11_gram112_leftRows.map Grid.ofRows
private theorem box36647_11_gram112_left_eq : splitChild? row36647Orientation.signs box36647_11_gram112_run16 0 0 4 5 (12231384150709) false = box36647_11_gram112_left := by decide +kernel

private def box36647_11_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram112_run16 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram112_right : Option (Grid 11) := box36647_11_gram112_rightRows.map Grid.ofRows
private theorem box36647_11_gram112_right_eq : splitChild? row36647Orientation.signs box36647_11_gram112_run16 0 0 4 5 (12231384150709) true = box36647_11_gram112_right := by decide +kernel

private def box36647_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram112_left.bind (run row36647Orientation.signs 8 0x6075708380736073874263a1a3815061769081606320312042107495406532547083438260528742829095705397509790757083879274928092938250428290421082a992a6a9648061406182a5a46542659564856460525041))).map Grid.toRows)
private def box36647_11_gram113_run0 : Option (Grid 11) := box36647_11_gram113_run0Rows.map Grid.ofRows
private theorem box36647_11_gram113_run0_eq : (box36647_11_gram112_left.bind (run row36647Orientation.signs 8 0x6075708380736073874263a1a3815061769081606320312042107495406532547083438260528742829095705397509790757083879274928092938250428290421082a992a6a9648061406182a5a46542659564856460525041)) = box36647_11_gram113_run0 := by decide +kernel

private def box36647_11_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram113_run0.bind (run row36647Orientation.signs 8 0x6075708380736073874263a1a3815061769081606320312042107495406532547083438260528742829095705397509790757083879274928092938250428290421082a992a6a9648061))).map Grid.toRows)
private def box36647_11_gram113_run8 : Option (Grid 11) := box36647_11_gram113_run8Rows.map Grid.ofRows
private theorem box36647_11_gram113_run8_eq : (box36647_11_gram113_run0.bind (run row36647Orientation.signs 8 0x6075708380736073874263a1a3815061769081606320312042107495406532547083438260528742829095705397509790757083879274928092938250428290421082a992a6a9648061)) = box36647_11_gram113_run8 := by decide +kernel

private def box36647_11_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram113_run8.bind (run row36647Orientation.signs 8 0x6075708380736073874263a1a3815061769081606320312042107495406532547083438260528742829095705397509790757083879274928092))).map Grid.toRows)
private def box36647_11_gram113_run16 : Option (Grid 11) := box36647_11_gram113_run16Rows.map Grid.ofRows
private theorem box36647_11_gram113_run16_eq : (box36647_11_gram113_run8.bind (run row36647Orientation.signs 8 0x6075708380736073874263a1a3815061769081606320312042107495406532547083438260528742829095705397509790757083879274928092)) = box36647_11_gram113_run16 := by decide +kernel

private def box36647_11_gram113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram113_run16.bind (run row36647Orientation.signs 8 0x6075708380736073874263a1a38150617690816063203120421074954065325470834382605287428290))).map Grid.toRows)
private def box36647_11_gram113_run24 : Option (Grid 11) := box36647_11_gram113_run24Rows.map Grid.ofRows
private theorem box36647_11_gram113_run24_eq : (box36647_11_gram113_run16.bind (run row36647Orientation.signs 8 0x6075708380736073874263a1a38150617690816063203120421074954065325470834382605287428290)) = box36647_11_gram113_run24 := by decide +kernel

private def box36647_11_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram113_run24.bind (run row36647Orientation.signs 8 0x6075708380736073874263a1a381506176908160632031204210))).map Grid.toRows)
private def box36647_11_gram113_run32 : Option (Grid 11) := box36647_11_gram113_run32Rows.map Grid.ofRows
private theorem box36647_11_gram113_run32_eq : (box36647_11_gram113_run24.bind (run row36647Orientation.signs 8 0x6075708380736073874263a1a381506176908160632031204210)) = box36647_11_gram113_run32 := by decide +kernel

private def box36647_11_gram113_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram113_run32.bind (run row36647Orientation.signs 5 0x60757083807360738742))).map Grid.toRows)
private def box36647_11_gram113_run40 : Option (Grid 11) := box36647_11_gram113_run40Rows.map Grid.ofRows
private theorem box36647_11_gram113_run40_eq : (box36647_11_gram113_run32.bind (run row36647Orientation.signs 5 0x60757083807360738742)) = box36647_11_gram113_run40 := by decide +kernel

private theorem box36647_11_gram113_run : box36647_11_gram112_left.bind (run row36647Orientation.signs 45 0x6075708380736073874263a1a3815061769081606320312042107495406532547083438260528742829095705397509790757083879274928092938250428290421082a992a6a9648061406182a5a46542659564856460525041) = box36647_11_gram113_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x6075708380736073874263a1a3815061769081606320312042107495406532547083438260528742829095705397509790757083879274928092938250428290421082a992a6a9648061406182a5a46542659564856460525041 box36647_11_gram113_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x6075708380736073874263a1a3815061769081606320312042107495406532547083438260528742829095705397509790757083879274928092938250428290421082a992a6a9648061 box36647_11_gram113_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x6075708380736073874263a1a3815061769081606320312042107495406532547083438260528742829095705397509790757083879274928092 box36647_11_gram113_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x6075708380736073874263a1a38150617690816063203120421074954065325470834382605287428290 box36647_11_gram113_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x6075708380736073874263a1a381506176908160632031204210 box36647_11_gram113_run32_eq (box36647_11_gram113_run40_eq)))))

def box36647_11_gram113 : Tree 11 := .close 45 0x6075708380736073874263a1a3815061769081606320312042107495406532547083438260528742829095705397509790757083879274928092938250428290421082a992a6a9648061406182a5a46542659564856460525041
private theorem box36647_11_gram113_checked : box36647_11_gram113.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram112_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram113_run (by decide +kernel)

private def box36647_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram112_right.bind (run row36647Orientation.signs 8 0x938293729842829082a982a5a26542658065a96498648564926472547492a452645242516541))).map Grid.toRows)
private def box36647_11_gram114_run0 : Option (Grid 11) := box36647_11_gram114_run0Rows.map Grid.ofRows
private theorem box36647_11_gram114_run0_eq : (box36647_11_gram112_right.bind (run row36647Orientation.signs 8 0x938293729842829082a982a5a26542658065a96498648564926472547492a452645242516541)) = box36647_11_gram114_run0 := by decide +kernel

private def box36647_11_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram114_run0.bind (run row36647Orientation.signs 8 0x938293729842829082a982a5a26542658065a9649864))).map Grid.toRows)
private def box36647_11_gram114_run8 : Option (Grid 11) := box36647_11_gram114_run8Rows.map Grid.ofRows
private theorem box36647_11_gram114_run8_eq : (box36647_11_gram114_run0.bind (run row36647Orientation.signs 8 0x938293729842829082a982a5a26542658065a9649864)) = box36647_11_gram114_run8 := by decide +kernel

private def box36647_11_gram114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram114_run8.bind (run row36647Orientation.signs 3 0x938293729842))).map Grid.toRows)
private def box36647_11_gram114_run16 : Option (Grid 11) := box36647_11_gram114_run16Rows.map Grid.ofRows
private theorem box36647_11_gram114_run16_eq : (box36647_11_gram114_run8.bind (run row36647Orientation.signs 3 0x938293729842)) = box36647_11_gram114_run16 := by decide +kernel

private theorem box36647_11_gram114_run : box36647_11_gram112_right.bind (run row36647Orientation.signs 19 0x938293729842829082a982a5a26542658065a96498648564926472547492a452645242516541) = box36647_11_gram114_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x938293729842829082a982a5a26542658065a96498648564926472547492a452645242516541 box36647_11_gram114_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x938293729842829082a982a5a26542658065a9649864 box36647_11_gram114_run8_eq (box36647_11_gram114_run16_eq))

def box36647_11_gram114 : Tree 11 := .close 19 0x938293729842829082a982a5a26542658065a96498648564926472547492a452645242516541
private theorem box36647_11_gram114_checked : box36647_11_gram114.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram112_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram114_run (by decide +kernel)

def box36647_11_gram112 : Tree 11 := .split 19 0x9041406160525061604192a6a964986486a140515021a465a2654265a1652165916481646152 4 5 (12231384150709) box36647_11_gram113 box36647_11_gram114
private theorem box36647_11_gram112_checked : box36647_11_gram112.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram108_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram112_run box36647_11_gram112_left_eq box36647_11_gram112_right_eq box36647_11_gram113_checked box36647_11_gram114_checked

def box36647_11_gram108 : Tree 11 := .split 0 0x0 5 6 (87089276379343) box36647_11_gram109 box36647_11_gram112
private theorem box36647_11_gram108_checked : box36647_11_gram108.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram107_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram108_run box36647_11_gram108_left_eq box36647_11_gram108_right_eq box36647_11_gram109_checked box36647_11_gram112_checked

private def box36647_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram107_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_11_gram115_run0 : Option (Grid 11) := box36647_11_gram115_run0Rows.map Grid.ofRows
private theorem box36647_11_gram115_run0_eq : (box36647_11_gram107_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_11_gram115_run0 := by decide +kernel

private theorem box36647_11_gram115_run : box36647_11_gram107_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_11_gram115_run0 :=
  box36647_11_gram115_run0_eq

def box36647_11_gram115 : Tree 11 := .close 1 0x6541
private theorem box36647_11_gram115_checked : box36647_11_gram115.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram107_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram115_run (by decide +kernel)

def box36647_11_gram107 : Tree 11 := .split 5 0x43a886a4a46581946152 4 5 (24707699522148) box36647_11_gram108 box36647_11_gram115
private theorem box36647_11_gram107_checked : box36647_11_gram107.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram99_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram107_run box36647_11_gram107_left_eq box36647_11_gram107_right_eq box36647_11_gram108_checked box36647_11_gram115_checked

def box36647_11_gram99 : Tree 11 := .split 8 0x6194916461949154a45242a698649564 5 6 (74612961007904) box36647_11_gram100 box36647_11_gram107
private theorem box36647_11_gram99_checked : box36647_11_gram99.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram98_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram99_run box36647_11_gram99_left_eq box36647_11_gram99_right_eq box36647_11_gram100_checked box36647_11_gram107_checked

private def box36647_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram98_right.bind (run row36647Orientation.signs 8 0x86a181648194619491649154619498649564))).map Grid.toRows)
private def box36647_11_gram116_run0 : Option (Grid 11) := box36647_11_gram116_run0Rows.map Grid.ofRows
private theorem box36647_11_gram116_run0_eq : (box36647_11_gram98_right.bind (run row36647Orientation.signs 8 0x86a181648194619491649154619498649564)) = box36647_11_gram116_run0 := by decide +kernel

private def box36647_11_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram116_run0.bind (run row36647Orientation.signs 1 0x86a1))).map Grid.toRows)
private def box36647_11_gram116_run8 : Option (Grid 11) := box36647_11_gram116_run8Rows.map Grid.ofRows
private theorem box36647_11_gram116_run8_eq : (box36647_11_gram116_run0.bind (run row36647Orientation.signs 1 0x86a1)) = box36647_11_gram116_run8 := by decide +kernel

private theorem box36647_11_gram116_run : box36647_11_gram98_right.bind (run row36647Orientation.signs 9 0x86a181648194619491649154619498649564) = box36647_11_gram116_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x86a181648194619491649154619498649564 box36647_11_gram116_run0_eq (box36647_11_gram116_run8_eq)

private def box36647_11_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram116_run8 0 0 5 6 (74612961007904) false).map Grid.toRows)
private def box36647_11_gram116_left : Option (Grid 11) := box36647_11_gram116_leftRows.map Grid.ofRows
private theorem box36647_11_gram116_left_eq : splitChild? row36647Orientation.signs box36647_11_gram116_run8 0 0 5 6 (74612961007904) false = box36647_11_gram116_left := by decide +kernel

private def box36647_11_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram116_run8 0 0 5 6 (74612961007904) true).map Grid.toRows)
private def box36647_11_gram116_right : Option (Grid 11) := box36647_11_gram116_rightRows.map Grid.ofRows
private theorem box36647_11_gram116_right_eq : splitChild? row36647Orientation.signs box36647_11_gram116_run8 0 0 5 6 (74612961007904) true = box36647_11_gram116_right := by decide +kernel

private def box36647_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram116_left.bind (run row36647Orientation.signs 8 0x907290626052605192705097928672547083807387927492809290418290427074967654708380738792769280929072407290417496928682a5765470838792769274928092856140519041928682a542659864956486a18561546140515021a2652165916481646152))).map Grid.toRows)
private def box36647_11_gram117_run0 : Option (Grid 11) := box36647_11_gram117_run0Rows.map Grid.ofRows
private theorem box36647_11_gram117_run0_eq : (box36647_11_gram116_left.bind (run row36647Orientation.signs 8 0x907290626052605192705097928672547083807387927492809290418290427074967654708380738792769280929072407290417496928682a5765470838792769274928092856140519041928682a542659864956486a18561546140515021a2652165916481646152)) = box36647_11_gram117_run0 := by decide +kernel

private def box36647_11_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram117_run0.bind (run row36647Orientation.signs 8 0x907290626052605192705097928672547083807387927492809290418290427074967654708380738792769280929072407290417496928682a5765470838792769274928092856140519041928682a542659864956486a18561))).map Grid.toRows)
private def box36647_11_gram117_run8 : Option (Grid 11) := box36647_11_gram117_run8Rows.map Grid.ofRows
private theorem box36647_11_gram117_run8_eq : (box36647_11_gram117_run0.bind (run row36647Orientation.signs 8 0x907290626052605192705097928672547083807387927492809290418290427074967654708380738792769280929072407290417496928682a5765470838792769274928092856140519041928682a542659864956486a18561)) = box36647_11_gram117_run8 := by decide +kernel

private def box36647_11_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram117_run8.bind (run row36647Orientation.signs 8 0x907290626052605192705097928672547083807387927492809290418290427074967654708380738792769280929072407290417496928682a576547083879276927492809285614051))).map Grid.toRows)
private def box36647_11_gram117_run16 : Option (Grid 11) := box36647_11_gram117_run16Rows.map Grid.ofRows
private theorem box36647_11_gram117_run16_eq : (box36647_11_gram117_run8.bind (run row36647Orientation.signs 8 0x907290626052605192705097928672547083807387927492809290418290427074967654708380738792769280929072407290417496928682a576547083879276927492809285614051)) = box36647_11_gram117_run16 := by decide +kernel

private def box36647_11_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram117_run16.bind (run row36647Orientation.signs 8 0x907290626052605192705097928672547083807387927492809290418290427074967654708380738792769280929072407290417496928682a5))).map Grid.toRows)
private def box36647_11_gram117_run24 : Option (Grid 11) := box36647_11_gram117_run24Rows.map Grid.ofRows
private theorem box36647_11_gram117_run24_eq : (box36647_11_gram117_run16.bind (run row36647Orientation.signs 8 0x907290626052605192705097928672547083807387927492809290418290427074967654708380738792769280929072407290417496928682a5)) = box36647_11_gram117_run24 := by decide +kernel

private def box36647_11_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram117_run24.bind (run row36647Orientation.signs 8 0x907290626052605192705097928672547083807387927492809290418290427074967654708380738792))).map Grid.toRows)
private def box36647_11_gram117_run32 : Option (Grid 11) := box36647_11_gram117_run32Rows.map Grid.ofRows
private theorem box36647_11_gram117_run32_eq : (box36647_11_gram117_run24.bind (run row36647Orientation.signs 8 0x907290626052605192705097928672547083807387927492809290418290427074967654708380738792)) = box36647_11_gram117_run32 := by decide +kernel

private def box36647_11_gram117_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram117_run32.bind (run row36647Orientation.signs 8 0x9072906260526051927050979286725470838073879274928092))).map Grid.toRows)
private def box36647_11_gram117_run40 : Option (Grid 11) := box36647_11_gram117_run40Rows.map Grid.ofRows
private theorem box36647_11_gram117_run40_eq : (box36647_11_gram117_run32.bind (run row36647Orientation.signs 8 0x9072906260526051927050979286725470838073879274928092)) = box36647_11_gram117_run40 := by decide +kernel

private def box36647_11_gram117_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram117_run40.bind (run row36647Orientation.signs 5 0x90729062605260519270))).map Grid.toRows)
private def box36647_11_gram117_run48 : Option (Grid 11) := box36647_11_gram117_run48Rows.map Grid.ofRows
private theorem box36647_11_gram117_run48_eq : (box36647_11_gram117_run40.bind (run row36647Orientation.signs 5 0x90729062605260519270)) = box36647_11_gram117_run48 := by decide +kernel

private theorem box36647_11_gram117_run : box36647_11_gram116_left.bind (run row36647Orientation.signs 53 0x907290626052605192705097928672547083807387927492809290418290427074967654708380738792769280929072407290417496928682a5765470838792769274928092856140519041928682a542659864956486a18561546140515021a2652165916481646152) = box36647_11_gram117_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x907290626052605192705097928672547083807387927492809290418290427074967654708380738792769280929072407290417496928682a5765470838792769274928092856140519041928682a542659864956486a18561546140515021a2652165916481646152 box36647_11_gram117_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x907290626052605192705097928672547083807387927492809290418290427074967654708380738792769280929072407290417496928682a5765470838792769274928092856140519041928682a542659864956486a18561 box36647_11_gram117_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x907290626052605192705097928672547083807387927492809290418290427074967654708380738792769280929072407290417496928682a576547083879276927492809285614051 box36647_11_gram117_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x907290626052605192705097928672547083807387927492809290418290427074967654708380738792769280929072407290417496928682a5 box36647_11_gram117_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x907290626052605192705097928672547083807387927492809290418290427074967654708380738792 box36647_11_gram117_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x9072906260526051927050979286725470838073879274928092 box36647_11_gram117_run40_eq (box36647_11_gram117_run48_eq))))))

def box36647_11_gram117 : Tree 11 := .close 53 0x907290626052605192705097928672547083807387927492809290418290427074967654708380738792769280929072407290417496928682a5765470838792769274928092856140519041928682a542659864956486a18561546140515021a2652165916481646152
private theorem box36647_11_gram117_checked : box36647_11_gram117.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram116_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram117_run (by decide +kernel)

private def box36647_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram116_right.bind (run row36647Orientation.signs 8 0x209792867254905470838073879274928092829095704210928690757083879280924061829050626052806150619041604140214210928682a540656052856150616041986486a1546140515021a265426521659164816461525461))).map Grid.toRows)
private def box36647_11_gram118_run0 : Option (Grid 11) := box36647_11_gram118_run0Rows.map Grid.ofRows
private theorem box36647_11_gram118_run0_eq : (box36647_11_gram116_right.bind (run row36647Orientation.signs 8 0x209792867254905470838073879274928092829095704210928690757083879280924061829050626052806150619041604140214210928682a540656052856150616041986486a1546140515021a265426521659164816461525461)) = box36647_11_gram118_run0 := by decide +kernel

private def box36647_11_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram118_run0.bind (run row36647Orientation.signs 8 0x209792867254905470838073879274928092829095704210928690757083879280924061829050626052806150619041604140214210928682a540656052856150616041986486a154614051))).map Grid.toRows)
private def box36647_11_gram118_run8 : Option (Grid 11) := box36647_11_gram118_run8Rows.map Grid.ofRows
private theorem box36647_11_gram118_run8_eq : (box36647_11_gram118_run0.bind (run row36647Orientation.signs 8 0x209792867254905470838073879274928092829095704210928690757083879280924061829050626052806150619041604140214210928682a540656052856150616041986486a154614051)) = box36647_11_gram118_run8 := by decide +kernel

private def box36647_11_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram118_run8.bind (run row36647Orientation.signs 8 0x209792867254905470838073879274928092829095704210928690757083879280924061829050626052806150619041604140214210928682a54065))).map Grid.toRows)
private def box36647_11_gram118_run16 : Option (Grid 11) := box36647_11_gram118_run16Rows.map Grid.ofRows
private theorem box36647_11_gram118_run16_eq : (box36647_11_gram118_run8.bind (run row36647Orientation.signs 8 0x209792867254905470838073879274928092829095704210928690757083879280924061829050626052806150619041604140214210928682a54065)) = box36647_11_gram118_run16 := by decide +kernel

private def box36647_11_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram118_run16.bind (run row36647Orientation.signs 8 0x2097928672549054708380738792749280928290957042109286907570838792809240618290506260528061))).map Grid.toRows)
private def box36647_11_gram118_run24 : Option (Grid 11) := box36647_11_gram118_run24Rows.map Grid.ofRows
private theorem box36647_11_gram118_run24_eq : (box36647_11_gram118_run16.bind (run row36647Orientation.signs 8 0x2097928672549054708380738792749280928290957042109286907570838792809240618290506260528061)) = box36647_11_gram118_run24 := by decide +kernel

private def box36647_11_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram118_run24.bind (run row36647Orientation.signs 8 0x20979286725490547083807387927492809282909570421092869075))).map Grid.toRows)
private def box36647_11_gram118_run32 : Option (Grid 11) := box36647_11_gram118_run32Rows.map Grid.ofRows
private theorem box36647_11_gram118_run32_eq : (box36647_11_gram118_run24.bind (run row36647Orientation.signs 8 0x20979286725490547083807387927492809282909570421092869075)) = box36647_11_gram118_run32 := by decide +kernel

private def box36647_11_gram118_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram118_run32.bind (run row36647Orientation.signs 6 0x209792867254905470838073))).map Grid.toRows)
private def box36647_11_gram118_run40 : Option (Grid 11) := box36647_11_gram118_run40Rows.map Grid.ofRows
private theorem box36647_11_gram118_run40_eq : (box36647_11_gram118_run32.bind (run row36647Orientation.signs 6 0x209792867254905470838073)) = box36647_11_gram118_run40 := by decide +kernel

private theorem box36647_11_gram118_run : box36647_11_gram116_right.bind (run row36647Orientation.signs 46 0x209792867254905470838073879274928092829095704210928690757083879280924061829050626052806150619041604140214210928682a540656052856150616041986486a1546140515021a265426521659164816461525461) = box36647_11_gram118_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x209792867254905470838073879274928092829095704210928690757083879280924061829050626052806150619041604140214210928682a540656052856150616041986486a1546140515021a265426521659164816461525461 box36647_11_gram118_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x209792867254905470838073879274928092829095704210928690757083879280924061829050626052806150619041604140214210928682a540656052856150616041986486a154614051 box36647_11_gram118_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x209792867254905470838073879274928092829095704210928690757083879280924061829050626052806150619041604140214210928682a54065 box36647_11_gram118_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x2097928672549054708380738792749280928290957042109286907570838792809240618290506260528061 box36647_11_gram118_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x20979286725490547083807387927492809282909570421092869075 box36647_11_gram118_run32_eq (box36647_11_gram118_run40_eq)))))

def box36647_11_gram118 : Tree 11 := .close 46 0x209792867254905470838073879274928092829095704210928690757083879280924061829050626052806150619041604140214210928682a540656052856150616041986486a1546140515021a265426521659164816461525461
private theorem box36647_11_gram118_checked : box36647_11_gram118.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram116_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram118_run (by decide +kernel)

def box36647_11_gram116 : Tree 11 := .split 9 0x86a181648194619491649154619498649564 5 6 (74612961007904) box36647_11_gram117 box36647_11_gram118
private theorem box36647_11_gram116_checked : box36647_11_gram116.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram98_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram116_run box36647_11_gram116_left_eq box36647_11_gram116_right_eq box36647_11_gram117_checked box36647_11_gram118_checked

def box36647_11_gram98 : Tree 11 := .split 1 0x6152 4 6 (-124518222493662) box36647_11_gram99 box36647_11_gram116
private theorem box36647_11_gram98_checked : box36647_11_gram98.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram92_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram98_run box36647_11_gram98_left_eq box36647_11_gram98_right_eq box36647_11_gram99_checked box36647_11_gram116_checked

def box36647_11_gram92 : Tree 11 := .split 5 0x21a66194915442a69564 5 6 (49660330265026) box36647_11_gram93 box36647_11_gram98
theorem box36647_11_gram92_checked : box36647_11_gram92.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram92_run box36647_11_gram92_left_eq box36647_11_gram92_right_eq box36647_11_gram93_checked box36647_11_gram98_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
