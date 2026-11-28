module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6006Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6006Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6006 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box6006_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6006Pattern row6006Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box6006_13_start : Option (Grid 12) := box6006_13_startRows.map Grid.ofRows
private theorem box6006_13_start_eq : (some (angleStart row6006Pattern row6006Cuts (208590549928640, 208959985835573))) = box6006_13_start := by decide +kernel

private def box6006_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_start.bind (run row6006Orientation.signs 8 0x326121303210b387a28675b49874b3748374b48374839843814382913261403193212130321043879874b3748374b48374838743814332612130321043872130321087434371326121303210))).map Grid.toRows)
private def box6006_13_gram0_run0 : Option (Grid 12) := box6006_13_gram0_run0Rows.map Grid.ofRows
private theorem box6006_13_gram0_run0_eq : (box6006_13_start.bind (run row6006Orientation.signs 8 0x326121303210b387a28675b49874b3748374b48374839843814382913261403193212130321043879874b3748374b48374838743814332612130321043872130321087434371326121303210)) = box6006_13_gram0_run0 := by decide +kernel

private def box6006_13_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram0_run0.bind (run row6006Orientation.signs 8 0x326121303210b387a28675b49874b3748374b48374839843814382913261403193212130321043879874b3748374b483748387438143326121303210))).map Grid.toRows)
private def box6006_13_gram0_run8 : Option (Grid 12) := box6006_13_gram0_run8Rows.map Grid.ofRows
private theorem box6006_13_gram0_run8_eq : (box6006_13_gram0_run0.bind (run row6006Orientation.signs 8 0x326121303210b387a28675b49874b3748374b48374839843814382913261403193212130321043879874b3748374b483748387438143326121303210)) = box6006_13_gram0_run8 := by decide +kernel

private def box6006_13_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram0_run8.bind (run row6006Orientation.signs 8 0x326121303210b387a28675b49874b3748374b48374839843814382913261403193212130321043879874b374))).map Grid.toRows)
private def box6006_13_gram0_run16 : Option (Grid 12) := box6006_13_gram0_run16Rows.map Grid.ofRows
private theorem box6006_13_gram0_run16_eq : (box6006_13_gram0_run8.bind (run row6006Orientation.signs 8 0x326121303210b387a28675b49874b3748374b48374839843814382913261403193212130321043879874b374)) = box6006_13_gram0_run16 := by decide +kernel

private def box6006_13_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram0_run16.bind (run row6006Orientation.signs 8 0x326121303210b387a28675b49874b3748374b4837483984381438291))).map Grid.toRows)
private def box6006_13_gram0_run24 : Option (Grid 12) := box6006_13_gram0_run24Rows.map Grid.ofRows
private theorem box6006_13_gram0_run24_eq : (box6006_13_gram0_run16.bind (run row6006Orientation.signs 8 0x326121303210b387a28675b49874b3748374b4837483984381438291)) = box6006_13_gram0_run24 := by decide +kernel

private def box6006_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram0_run24.bind (run row6006Orientation.signs 6 0x326121303210b387a28675b4))).map Grid.toRows)
private def box6006_13_gram0_run32 : Option (Grid 12) := box6006_13_gram0_run32Rows.map Grid.ofRows
private theorem box6006_13_gram0_run32_eq : (box6006_13_gram0_run24.bind (run row6006Orientation.signs 6 0x326121303210b387a28675b4)) = box6006_13_gram0_run32 := by decide +kernel

private theorem box6006_13_gram0_run : box6006_13_start.bind (run row6006Orientation.signs 38 0x326121303210b387a28675b49874b3748374b48374839843814382913261403193212130321043879874b3748374b48374838743814332612130321043872130321087434371326121303210) = box6006_13_gram0_run32 :=
  run_from_eq row6006Orientation.signs 8 30 0x326121303210b387a28675b49874b3748374b48374839843814382913261403193212130321043879874b3748374b48374838743814332612130321043872130321087434371326121303210 box6006_13_gram0_run0_eq (run_from_eq row6006Orientation.signs 8 22 0x326121303210b387a28675b49874b3748374b48374839843814382913261403193212130321043879874b3748374b483748387438143326121303210 box6006_13_gram0_run8_eq (run_from_eq row6006Orientation.signs 8 14 0x326121303210b387a28675b49874b3748374b48374839843814382913261403193212130321043879874b374 box6006_13_gram0_run16_eq (run_from_eq row6006Orientation.signs 8 6 0x326121303210b387a28675b49874b3748374b4837483984381438291 box6006_13_gram0_run24_eq (box6006_13_gram0_run32_eq))))

private def box6006_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_13_gram0_run32 0 0 3 9 (-134178352909390) false).map Grid.toRows)
private def box6006_13_gram0_left : Option (Grid 12) := box6006_13_gram0_leftRows.map Grid.ofRows
private theorem box6006_13_gram0_left_eq : splitChild? row6006Orientation.signs box6006_13_gram0_run32 0 0 3 9 (-134178352909390) false = box6006_13_gram0_left := by decide +kernel

private def box6006_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_13_gram0_run32 0 0 3 9 (-134178352909390) true).map Grid.toRows)
private def box6006_13_gram0_right : Option (Grid 12) := box6006_13_gram0_rightRows.map Grid.ofRows
private theorem box6006_13_gram0_right_eq : splitChild? row6006Orientation.signs box6006_13_gram0_run32 0 0 3 9 (-134178352909390) true = box6006_13_gram0_right := by decide +kernel

private def box6006_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram0_left.bind (run row6006Orientation.signs 8 0x9874748381438396938498747483603283969384321042a59843))).map Grid.toRows)
private def box6006_13_gram1_run0 : Option (Grid 12) := box6006_13_gram1_run0Rows.map Grid.ofRows
private theorem box6006_13_gram1_run0_eq : (box6006_13_gram0_left.bind (run row6006Orientation.signs 8 0x9874748381438396938498747483603283969384321042a59843)) = box6006_13_gram1_run0 := by decide +kernel

private def box6006_13_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram1_run0.bind (run row6006Orientation.signs 5 0x98747483814383969384))).map Grid.toRows)
private def box6006_13_gram1_run8 : Option (Grid 12) := box6006_13_gram1_run8Rows.map Grid.ofRows
private theorem box6006_13_gram1_run8_eq : (box6006_13_gram1_run0.bind (run row6006Orientation.signs 5 0x98747483814383969384)) = box6006_13_gram1_run8 := by decide +kernel

private theorem box6006_13_gram1_run : box6006_13_gram0_left.bind (run row6006Orientation.signs 13 0x9874748381438396938498747483603283969384321042a59843) = box6006_13_gram1_run8 :=
  run_from_eq row6006Orientation.signs 8 5 0x9874748381438396938498747483603283969384321042a59843 box6006_13_gram1_run0_eq (box6006_13_gram1_run8_eq)

private def box6006_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_13_gram1_run8 0 0 3 9 (-163194128994649) false).map Grid.toRows)
private def box6006_13_gram1_left : Option (Grid 12) := box6006_13_gram1_leftRows.map Grid.ofRows
private theorem box6006_13_gram1_left_eq : splitChild? row6006Orientation.signs box6006_13_gram1_run8 0 0 3 9 (-163194128994649) false = box6006_13_gram1_left := by decide +kernel

private def box6006_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_13_gram1_run8 0 0 3 9 (-163194128994649) true).map Grid.toRows)
private def box6006_13_gram1_right : Option (Grid 12) := box6006_13_gram1_rightRows.map Grid.ofRows
private theorem box6006_13_gram1_right_eq : splitChild? row6006Orientation.signs box6006_13_gram1_run8 0 0 3 9 (-163194128994649) true = box6006_13_gram1_right := by decide +kernel

private def box6006_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram1_left.bind (run row6006Orientation.signs 8 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b974a9ba98a7984397b987b487b3878396a2869286b2a5a89487949384918498747483617390639843814371439043403174a9ba98a798439783968196a286a89487949384b0747693b293b94398438291))).map Grid.toRows)
private def box6006_13_gram2_run0 : Option (Grid 12) := box6006_13_gram2_run0Rows.map Grid.ofRows
private theorem box6006_13_gram2_run0_eq : (box6006_13_gram1_left.bind (run row6006Orientation.signs 8 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b974a9ba98a7984397b987b487b3878396a2869286b2a5a89487949384918498747483617390639843814371439043403174a9ba98a798439783968196a286a89487949384b0747693b293b94398438291)) = box6006_13_gram2_run0 := by decide +kernel

private def box6006_13_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram2_run0.bind (run row6006Orientation.signs 8 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b974a9ba98a7984397b987b487b3878396a2869286b2a5a89487949384918498747483617390639843814371439043403174a9ba98a798439783968196a286a894))).map Grid.toRows)
private def box6006_13_gram2_run8 : Option (Grid 12) := box6006_13_gram2_run8Rows.map Grid.ofRows
private theorem box6006_13_gram2_run8_eq : (box6006_13_gram2_run0.bind (run row6006Orientation.signs 8 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b974a9ba98a7984397b987b487b3878396a2869286b2a5a89487949384918498747483617390639843814371439043403174a9ba98a798439783968196a286a894)) = box6006_13_gram2_run8 := by decide +kernel

private def box6006_13_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram2_run8.bind (run row6006Orientation.signs 8 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b974a9ba98a7984397b987b487b3878396a2869286b2a5a894879493849184987474836173906398438143714390434031))).map Grid.toRows)
private def box6006_13_gram2_run16 : Option (Grid 12) := box6006_13_gram2_run16Rows.map Grid.ofRows
private theorem box6006_13_gram2_run16_eq : (box6006_13_gram2_run8.bind (run row6006Orientation.signs 8 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b974a9ba98a7984397b987b487b3878396a2869286b2a5a894879493849184987474836173906398438143714390434031)) = box6006_13_gram2_run16 := by decide +kernel

private def box6006_13_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram2_run16.bind (run row6006Orientation.signs 8 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b974a9ba98a7984397b987b487b3878396a2869286b2a5a8948794938491849874))).map Grid.toRows)
private def box6006_13_gram2_run24 : Option (Grid 12) := box6006_13_gram2_run24Rows.map Grid.ofRows
private theorem box6006_13_gram2_run24_eq : (box6006_13_gram2_run16.bind (run row6006Orientation.signs 8 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b974a9ba98a7984397b987b487b3878396a2869286b2a5a8948794938491849874)) = box6006_13_gram2_run24 := by decide +kernel

private def box6006_13_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram2_run24.bind (run row6006Orientation.signs 8 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b974a9ba98a7984397b987b487b3878396))).map Grid.toRows)
private def box6006_13_gram2_run32 : Option (Grid 12) := box6006_13_gram2_run32Rows.map Grid.ofRows
private theorem box6006_13_gram2_run32_eq : (box6006_13_gram2_run24.bind (run row6006Orientation.signs 8 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b974a9ba98a7984397b987b487b3878396)) = box6006_13_gram2_run32 := by decide +kernel

private def box6006_13_gram2_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram2_run32.bind (run row6006Orientation.signs 8 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b9))).map Grid.toRows)
private def box6006_13_gram2_run40 : Option (Grid 12) := box6006_13_gram2_run40Rows.map Grid.ofRows
private theorem box6006_13_gram2_run40_eq : (box6006_13_gram2_run32.bind (run row6006Orientation.signs 8 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b9)) = box6006_13_gram2_run40 := by decide +kernel

private def box6006_13_gram2_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram2_run40.bind (run row6006Orientation.signs 8 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043))).map Grid.toRows)
private def box6006_13_gram2_run48 : Option (Grid 12) := box6006_13_gram2_run48Rows.map Grid.ofRows
private theorem box6006_13_gram2_run48_eq : (box6006_13_gram2_run40.bind (run row6006Orientation.signs 8 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043)) = box6006_13_gram2_run48 := by decide +kernel

private def box6006_13_gram2_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram2_run48.bind (run row6006Orientation.signs 8 0xb93292b0b290b970b9203210b3879286b2a58794))).map Grid.toRows)
private def box6006_13_gram2_run56 : Option (Grid 12) := box6006_13_gram2_run56Rows.map Grid.ofRows
private theorem box6006_13_gram2_run56_eq : (box6006_13_gram2_run48.bind (run row6006Orientation.signs 8 0xb93292b0b290b970b9203210b3879286b2a58794)) = box6006_13_gram2_run56 := by decide +kernel

private def box6006_13_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram2_run56.bind (run row6006Orientation.signs 2 0xb93292b0))).map Grid.toRows)
private def box6006_13_gram2_run64 : Option (Grid 12) := box6006_13_gram2_run64Rows.map Grid.ofRows
private theorem box6006_13_gram2_run64_eq : (box6006_13_gram2_run56.bind (run row6006Orientation.signs 2 0xb93292b0)) = box6006_13_gram2_run64 := by decide +kernel

private theorem box6006_13_gram2_run : box6006_13_gram1_left.bind (run row6006Orientation.signs 66 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b974a9ba98a7984397b987b487b3878396a2869286b2a5a89487949384918498747483617390639843814371439043403174a9ba98a798439783968196a286a89487949384b0747693b293b94398438291) = box6006_13_gram2_run64 :=
  run_from_eq row6006Orientation.signs 8 58 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b974a9ba98a7984397b987b487b3878396a2869286b2a5a89487949384918498747483617390639843814371439043403174a9ba98a798439783968196a286a89487949384b0747693b293b94398438291 box6006_13_gram2_run0_eq (run_from_eq row6006Orientation.signs 8 50 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b974a9ba98a7984397b987b487b3878396a2869286b2a5a89487949384918498747483617390639843814371439043403174a9ba98a798439783968196a286a894 box6006_13_gram2_run8_eq (run_from_eq row6006Orientation.signs 8 42 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b974a9ba98a7984397b987b487b3878396a2869286b2a5a894879493849184987474836173906398438143714390434031 box6006_13_gram2_run16_eq (run_from_eq row6006Orientation.signs 8 34 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b974a9ba98a7984397b987b487b3878396a2869286b2a5a8948794938491849874 box6006_13_gram2_run24_eq (run_from_eq row6006Orientation.signs 8 26 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b974a9ba98a7984397b987b487b3878396 box6006_13_gram2_run32_eq (run_from_eq row6006Orientation.signs 8 18 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b9 box6006_13_gram2_run40_eq (run_from_eq row6006Orientation.signs 8 10 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043 box6006_13_gram2_run48_eq (run_from_eq row6006Orientation.signs 8 2 0xb93292b0b290b970b9203210b3879286b2a58794 box6006_13_gram2_run56_eq (box6006_13_gram2_run64_eq))))))))

def box6006_13_gram2 : Tree 12 := .close 66 0xb93292b0b290b970b9203210b3879286b2a5879493849874748370839063b04390438043b392b0928062829160314031213032b974a9ba98a7984397b987b487b3878396a2869286b2a5a89487949384918498747483617390639843814371439043403174a9ba98a798439783968196a286a89487949384b0747693b293b94398438291
private theorem box6006_13_gram2_checked : box6006_13_gram2.checkToFrom row6006Orientation.signs (fun _ => false) box6006_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box6006_13_gram2_run (by decide +kernel)

private def box6006_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram1_right.bind (run row6006Orientation.signs 8 0x50626032321065929521213051203210506260324230213032103296928651a4a384a18442834083659280626032829121303210b48732969286a894748398738291213083963296928682939873))).map Grid.toRows)
private def box6006_13_gram3_run0 : Option (Grid 12) := box6006_13_gram3_run0Rows.map Grid.ofRows
private theorem box6006_13_gram3_run0_eq : (box6006_13_gram1_right.bind (run row6006Orientation.signs 8 0x50626032321065929521213051203210506260324230213032103296928651a4a384a18442834083659280626032829121303210b48732969286a894748398738291213083963296928682939873)) = box6006_13_gram3_run0 := by decide +kernel

private def box6006_13_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram3_run0.bind (run row6006Orientation.signs 8 0x50626032321065929521213051203210506260324230213032103296928651a4a384a18442834083659280626032829121303210b48732969286a8947483))).map Grid.toRows)
private def box6006_13_gram3_run8 : Option (Grid 12) := box6006_13_gram3_run8Rows.map Grid.ofRows
private theorem box6006_13_gram3_run8_eq : (box6006_13_gram3_run0.bind (run row6006Orientation.signs 8 0x50626032321065929521213051203210506260324230213032103296928651a4a384a18442834083659280626032829121303210b48732969286a8947483)) = box6006_13_gram3_run8 := by decide +kernel

private def box6006_13_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram3_run8.bind (run row6006Orientation.signs 8 0x50626032321065929521213051203210506260324230213032103296928651a4a384a18442834083659280626032))).map Grid.toRows)
private def box6006_13_gram3_run16 : Option (Grid 12) := box6006_13_gram3_run16Rows.map Grid.ofRows
private theorem box6006_13_gram3_run16_eq : (box6006_13_gram3_run8.bind (run row6006Orientation.signs 8 0x50626032321065929521213051203210506260324230213032103296928651a4a384a18442834083659280626032)) = box6006_13_gram3_run16 := by decide +kernel

private def box6006_13_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram3_run16.bind (run row6006Orientation.signs 8 0x506260323210659295212130512032105062603242302130321032969286))).map Grid.toRows)
private def box6006_13_gram3_run24 : Option (Grid 12) := box6006_13_gram3_run24Rows.map Grid.ofRows
private theorem box6006_13_gram3_run24_eq : (box6006_13_gram3_run16.bind (run row6006Orientation.signs 8 0x506260323210659295212130512032105062603242302130321032969286)) = box6006_13_gram3_run24 := by decide +kernel

private def box6006_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram3_run24.bind (run row6006Orientation.signs 7 0x5062603232106592952121305120))).map Grid.toRows)
private def box6006_13_gram3_run32 : Option (Grid 12) := box6006_13_gram3_run32Rows.map Grid.ofRows
private theorem box6006_13_gram3_run32_eq : (box6006_13_gram3_run24.bind (run row6006Orientation.signs 7 0x5062603232106592952121305120)) = box6006_13_gram3_run32 := by decide +kernel

private theorem box6006_13_gram3_run : box6006_13_gram1_right.bind (run row6006Orientation.signs 39 0x50626032321065929521213051203210506260324230213032103296928651a4a384a18442834083659280626032829121303210b48732969286a894748398738291213083963296928682939873) = box6006_13_gram3_run32 :=
  run_from_eq row6006Orientation.signs 8 31 0x50626032321065929521213051203210506260324230213032103296928651a4a384a18442834083659280626032829121303210b48732969286a894748398738291213083963296928682939873 box6006_13_gram3_run0_eq (run_from_eq row6006Orientation.signs 8 23 0x50626032321065929521213051203210506260324230213032103296928651a4a384a18442834083659280626032829121303210b48732969286a8947483 box6006_13_gram3_run8_eq (run_from_eq row6006Orientation.signs 8 15 0x50626032321065929521213051203210506260324230213032103296928651a4a384a18442834083659280626032 box6006_13_gram3_run16_eq (run_from_eq row6006Orientation.signs 8 7 0x506260323210659295212130512032105062603242302130321032969286 box6006_13_gram3_run24_eq (box6006_13_gram3_run32_eq))))

private def box6006_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_13_gram3_run32 0 0 3 4 (46514590666386) false).map Grid.toRows)
private def box6006_13_gram3_left : Option (Grid 12) := box6006_13_gram3_leftRows.map Grid.ofRows
private theorem box6006_13_gram3_left_eq : splitChild? row6006Orientation.signs box6006_13_gram3_run32 0 0 3 4 (46514590666386) false = box6006_13_gram3_left := by decide +kernel

private def box6006_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_13_gram3_run32 0 0 3 4 (46514590666386) true).map Grid.toRows)
private def box6006_13_gram3_right : Option (Grid 12) := box6006_13_gram3_rightRows.map Grid.ofRows
private theorem box6006_13_gram3_right_eq : splitChild? row6006Orientation.signs box6006_13_gram3_run32 0 0 3 4 (46514590666386) true = box6006_13_gram3_right := by decide +kernel

private def box6006_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram3_left.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543537454a3708340837543b24382438062b0525320507454a3548342837083b2438243b04353628062b05265218230423053b7b487b38751a4a394a18442838743b243824381437143804340315120))).map Grid.toRows)
private def box6006_13_gram4_run0 : Option (Grid 12) := box6006_13_gram4_run0Rows.map Grid.ofRows
private theorem box6006_13_gram4_run0_eq : (box6006_13_gram3_left.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543537454a3708340837543b24382438062b0525320507454a3548342837083b2438243b04353628062b05265218230423053b7b487b38751a4a394a18442838743b243824381437143804340315120)) = box6006_13_gram4_run0 := by decide +kernel

private def box6006_13_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram4_run0.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543537454a3708340837543b24382438062b0525320507454a3548342837083b2438243b04353628062b05265218230423053b7b487b38751a4a394a1844283))).map Grid.toRows)
private def box6006_13_gram4_run8 : Option (Grid 12) := box6006_13_gram4_run8Rows.map Grid.ofRows
private theorem box6006_13_gram4_run8_eq : (box6006_13_gram4_run0.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543537454a3708340837543b24382438062b0525320507454a3548342837083b2438243b04353628062b05265218230423053b7b487b38751a4a394a1844283)) = box6006_13_gram4_run8 := by decide +kernel

private def box6006_13_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram4_run8.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543537454a3708340837543b24382438062b0525320507454a3548342837083b2438243b04353628062b05265218230))).map Grid.toRows)
private def box6006_13_gram4_run16 : Option (Grid 12) := box6006_13_gram4_run16Rows.map Grid.ofRows
private theorem box6006_13_gram4_run16_eq : (box6006_13_gram4_run8.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543537454a3708340837543b24382438062b0525320507454a3548342837083b2438243b04353628062b05265218230)) = box6006_13_gram4_run16 := by decide +kernel

private def box6006_13_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram4_run16.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543537454a3708340837543b24382438062b0525320507454a3548342837083))).map Grid.toRows)
private def box6006_13_gram4_run24 : Option (Grid 12) := box6006_13_gram4_run24Rows.map Grid.ofRows
private theorem box6006_13_gram4_run24_eq : (box6006_13_gram4_run16.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543537454a3708340837543b24382438062b0525320507454a3548342837083)) = box6006_13_gram4_run24 := by decide +kernel

private def box6006_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram4_run24.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543537454a3708340837543b2438243))).map Grid.toRows)
private def box6006_13_gram4_run32 : Option (Grid 12) := box6006_13_gram4_run32Rows.map Grid.ofRows
private theorem box6006_13_gram4_run32_eq : (box6006_13_gram4_run24.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543537454a3708340837543b2438243)) = box6006_13_gram4_run32 := by decide +kernel

private def box6006_13_gram4_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram4_run32.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a3))).map Grid.toRows)
private def box6006_13_gram4_run40 : Option (Grid 12) := box6006_13_gram4_run40Rows.map Grid.ofRows
private theorem box6006_13_gram4_run40_eq : (box6006_13_gram4_run32.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a3)) = box6006_13_gram4_run40 := by decide +kernel

private def box6006_13_gram4_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram4_run40.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7))).map Grid.toRows)
private def box6006_13_gram4_run48 : Option (Grid 12) := box6006_13_gram4_run48Rows.map Grid.ofRows
private theorem box6006_13_gram4_run48_eq : (box6006_13_gram4_run40.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7)) = box6006_13_gram4_run48 := by decide +kernel

private def box6006_13_gram4_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram4_run48.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052))).map Grid.toRows)
private def box6006_13_gram4_run56 : Option (Grid 12) := box6006_13_gram4_run56Rows.map Grid.ofRows
private theorem box6006_13_gram4_run56_eq : (box6006_13_gram4_run48.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052)) = box6006_13_gram4_run56 := by decide +kernel

private def box6006_13_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram4_run56.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a3))).map Grid.toRows)
private def box6006_13_gram4_run64 : Option (Grid 12) := box6006_13_gram4_run64Rows.map Grid.ofRows
private theorem box6006_13_gram4_run64_eq : (box6006_13_gram4_run56.bind (run row6006Orientation.signs 8 0x50b7537454a37543b052534050b7537454a3)) = box6006_13_gram4_run64 := by decide +kernel

private def box6006_13_gram4_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram4_run64.bind (run row6006Orientation.signs 1 0x50b7))).map Grid.toRows)
private def box6006_13_gram4_run72 : Option (Grid 12) := box6006_13_gram4_run72Rows.map Grid.ofRows
private theorem box6006_13_gram4_run72_eq : (box6006_13_gram4_run64.bind (run row6006Orientation.signs 1 0x50b7)) = box6006_13_gram4_run72 := by decide +kernel

private theorem box6006_13_gram4_run : box6006_13_gram3_left.bind (run row6006Orientation.signs 73 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543537454a3708340837543b24382438062b0525320507454a3548342837083b2438243b04353628062b05265218230423053b7b487b38751a4a394a18442838743b243824381437143804340315120) = box6006_13_gram4_run72 :=
  run_from_eq row6006Orientation.signs 8 65 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543537454a3708340837543b24382438062b0525320507454a3548342837083b2438243b04353628062b05265218230423053b7b487b38751a4a394a18442838743b243824381437143804340315120 box6006_13_gram4_run0_eq (run_from_eq row6006Orientation.signs 8 57 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543537454a3708340837543b24382438062b0525320507454a3548342837083b2438243b04353628062b05265218230423053b7b487b38751a4a394a1844283 box6006_13_gram4_run8_eq (run_from_eq row6006Orientation.signs 8 49 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543537454a3708340837543b24382438062b0525320507454a3548342837083b2438243b04353628062b05265218230 box6006_13_gram4_run16_eq (run_from_eq row6006Orientation.signs 8 41 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543537454a3708340837543b24382438062b0525320507454a3548342837083 box6006_13_gram4_run24_eq (run_from_eq row6006Orientation.signs 8 33 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543537454a3708340837543b2438243 box6006_13_gram4_run32_eq (run_from_eq row6006Orientation.signs 8 25 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a3 box6006_13_gram4_run40_eq (run_from_eq row6006Orientation.signs 8 17 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7 box6006_13_gram4_run48_eq (run_from_eq row6006Orientation.signs 8 9 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052 box6006_13_gram4_run56_eq (run_from_eq row6006Orientation.signs 8 1 0x50b7537454a37543b052534050b7537454a3 box6006_13_gram4_run64_eq (box6006_13_gram4_run72_eq)))))))))

private def box6006_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_13_gram4_run72 0 0 3 9 (-148686240952020) false).map Grid.toRows)
private def box6006_13_gram4_left : Option (Grid 12) := box6006_13_gram4_leftRows.map Grid.ofRows
private theorem box6006_13_gram4_left_eq : splitChild? row6006Orientation.signs box6006_13_gram4_run72 0 0 3 9 (-148686240952020) false = box6006_13_gram4_left := by decide +kernel

private def box6006_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_13_gram4_run72 0 0 3 9 (-148686240952020) true).map Grid.toRows)
private def box6006_13_gram4_right : Option (Grid 12) := box6006_13_gram4_rightRows.map Grid.ofRows
private theorem box6006_13_gram4_right_eq : splitChild? row6006Orientation.signs box6006_13_gram4_run72 0 0 3 9 (-148686240952020) true = box6006_13_gram4_right := by decide +kernel

private def box6006_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram4_left.bind (run row6006Orientation.signs 8 0x329772b5b2a5a294ba8383969286a894a3949843))).map Grid.toRows)
private def box6006_13_gram5_run0 : Option (Grid 12) := box6006_13_gram5_run0Rows.map Grid.ofRows
private theorem box6006_13_gram5_run0_eq : (box6006_13_gram4_left.bind (run row6006Orientation.signs 8 0x329772b5b2a5a294ba8383969286a894a3949843)) = box6006_13_gram5_run0 := by decide +kernel

private def box6006_13_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram5_run0.bind (run row6006Orientation.signs 2 0x329772b5))).map Grid.toRows)
private def box6006_13_gram5_run8 : Option (Grid 12) := box6006_13_gram5_run8Rows.map Grid.ofRows
private theorem box6006_13_gram5_run8_eq : (box6006_13_gram5_run0.bind (run row6006Orientation.signs 2 0x329772b5)) = box6006_13_gram5_run8 := by decide +kernel

private theorem box6006_13_gram5_run : box6006_13_gram4_left.bind (run row6006Orientation.signs 10 0x329772b5b2a5a294ba8383969286a894a3949843) = box6006_13_gram5_run8 :=
  run_from_eq row6006Orientation.signs 8 2 0x329772b5b2a5a294ba8383969286a894a3949843 box6006_13_gram5_run0_eq (box6006_13_gram5_run8_eq)

def box6006_13_gram5 : Tree 12 := .close 10 0x329772b5b2a5a294ba8383969286a894a3949843
private theorem box6006_13_gram5_checked : box6006_13_gram5.checkToFrom row6006Orientation.signs (fun _ => false) box6006_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box6006_13_gram5_run (by decide +kernel)

private def box6006_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram4_right.bind (run row6006Orientation.signs 8 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187839632969286a3948294537454a37483428371839873754382438143816280625062914251429832853260328230423021305320a39850b7839632969286a894537454a3987385437543b05298325340))).map Grid.toRows)
private def box6006_13_gram6_run0 : Option (Grid 12) := box6006_13_gram6_run0Rows.map Grid.ofRows
private theorem box6006_13_gram6_run0_eq : (box6006_13_gram4_right.bind (run row6006Orientation.signs 8 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187839632969286a3948294537454a37483428371839873754382438143816280625062914251429832853260328230423021305320a39850b7839632969286a894537454a3987385437543b05298325340)) = box6006_13_gram6_run0 := by decide +kernel

private def box6006_13_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram6_run0.bind (run row6006Orientation.signs 8 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187839632969286a3948294537454a37483428371839873754382438143816280625062914251429832853260328230423021305320a39850b7839632969286a894))).map Grid.toRows)
private def box6006_13_gram6_run8 : Option (Grid 12) := box6006_13_gram6_run8Rows.map Grid.ofRows
private theorem box6006_13_gram6_run8_eq : (box6006_13_gram6_run0.bind (run row6006Orientation.signs 8 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187839632969286a3948294537454a37483428371839873754382438143816280625062914251429832853260328230423021305320a39850b7839632969286a894)) = box6006_13_gram6_run8 := by decide +kernel

private def box6006_13_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram6_run8.bind (run row6006Orientation.signs 8 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187839632969286a3948294537454a374834283718398737543824381438162806250629142514298328532603282304230))).map Grid.toRows)
private def box6006_13_gram6_run16 : Option (Grid 12) := box6006_13_gram6_run16Rows.map Grid.ofRows
private theorem box6006_13_gram6_run16_eq : (box6006_13_gram6_run8.bind (run row6006Orientation.signs 8 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187839632969286a3948294537454a374834283718398737543824381438162806250629142514298328532603282304230)) = box6006_13_gram6_run16 := by decide +kernel

private def box6006_13_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram6_run16.bind (run row6006Orientation.signs 8 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187839632969286a3948294537454a3748342837183987375438243814381628062))).map Grid.toRows)
private def box6006_13_gram6_run24 : Option (Grid 12) := box6006_13_gram6_run24Rows.map Grid.ofRows
private theorem box6006_13_gram6_run24_eq : (box6006_13_gram6_run16.bind (run row6006Orientation.signs 8 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187839632969286a3948294537454a3748342837183987375438243814381628062)) = box6006_13_gram6_run24 := by decide +kernel

private def box6006_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram6_run24.bind (run row6006Orientation.signs 8 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187839632969286a3948294537454a37483))).map Grid.toRows)
private def box6006_13_gram6_run32 : Option (Grid 12) := box6006_13_gram6_run32Rows.map Grid.ofRows
private theorem box6006_13_gram6_run32_eq : (box6006_13_gram6_run24.bind (run row6006Orientation.signs 8 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187839632969286a3948294537454a37483)) = box6006_13_gram6_run32 := by decide +kernel

private def box6006_13_gram6_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram6_run32.bind (run row6006Orientation.signs 8 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187))).map Grid.toRows)
private def box6006_13_gram6_run40 : Option (Grid 12) := box6006_13_gram6_run40Rows.map Grid.ofRows
private theorem box6006_13_gram6_run40_eq : (box6006_13_gram6_run32.bind (run row6006Orientation.signs 8 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187)) = box6006_13_gram6_run40 := by decide +kernel

private def box6006_13_gram6_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram6_run40.bind (run row6006Orientation.signs 8 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a3428340839873))).map Grid.toRows)
private def box6006_13_gram6_run48 : Option (Grid 12) := box6006_13_gram6_run48Rows.map Grid.ofRows
private theorem box6006_13_gram6_run48_eq : (box6006_13_gram6_run40.bind (run row6006Orientation.signs 8 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a3428340839873)) = box6006_13_gram6_run48 := by decide +kernel

private def box6006_13_gram6_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram6_run48.bind (run row6006Orientation.signs 8 0x50425032324140314321324042302130321054a953973296))).map Grid.toRows)
private def box6006_13_gram6_run56 : Option (Grid 12) := box6006_13_gram6_run56Rows.map Grid.ofRows
private theorem box6006_13_gram6_run56_eq : (box6006_13_gram6_run48.bind (run row6006Orientation.signs 8 0x50425032324140314321324042302130321054a953973296)) = box6006_13_gram6_run56 := by decide +kernel

private def box6006_13_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram6_run56.bind (run row6006Orientation.signs 4 0x5042503232414031))).map Grid.toRows)
private def box6006_13_gram6_run64 : Option (Grid 12) := box6006_13_gram6_run64Rows.map Grid.ofRows
private theorem box6006_13_gram6_run64_eq : (box6006_13_gram6_run56.bind (run row6006Orientation.signs 4 0x5042503232414031)) = box6006_13_gram6_run64 := by decide +kernel

private theorem box6006_13_gram6_run : box6006_13_gram4_right.bind (run row6006Orientation.signs 68 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187839632969286a3948294537454a37483428371839873754382438143816280625062914251429832853260328230423021305320a39850b7839632969286a894537454a3987385437543b05298325340) = box6006_13_gram6_run64 :=
  run_from_eq row6006Orientation.signs 8 60 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187839632969286a3948294537454a37483428371839873754382438143816280625062914251429832853260328230423021305320a39850b7839632969286a894537454a3987385437543b05298325340 box6006_13_gram6_run0_eq (run_from_eq row6006Orientation.signs 8 52 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187839632969286a3948294537454a37483428371839873754382438143816280625062914251429832853260328230423021305320a39850b7839632969286a894 box6006_13_gram6_run8_eq (run_from_eq row6006Orientation.signs 8 44 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187839632969286a3948294537454a374834283718398737543824381438162806250629142514298328532603282304230 box6006_13_gram6_run16_eq (run_from_eq row6006Orientation.signs 8 36 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187839632969286a3948294537454a3748342837183987375438243814381628062 box6006_13_gram6_run24_eq (run_from_eq row6006Orientation.signs 8 28 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187839632969286a3948294537454a37483 box6006_13_gram6_run32_eq (run_from_eq row6006Orientation.signs 8 20 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187 box6006_13_gram6_run40_eq (run_from_eq row6006Orientation.signs 8 12 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a3428340839873 box6006_13_gram6_run48_eq (run_from_eq row6006Orientation.signs 8 4 0x50425032324140314321324042302130321054a953973296 box6006_13_gram6_run56_eq (box6006_13_gram6_run64_eq))))))))

def box6006_13_gram6 : Tree 12 := .close 68 0x50425032324140314321324042302130321054a953973296928642a595a4a29454a342834083987382439832952142302130532032105187839632969286a3948294537454a37483428371839873754382438143816280625062914251429832853260328230423021305320a39850b7839632969286a894537454a3987385437543b05298325340
private theorem box6006_13_gram6_checked : box6006_13_gram6.checkToFrom row6006Orientation.signs (fun _ => false) box6006_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box6006_13_gram6_run (by decide +kernel)

def box6006_13_gram4 : Tree 12 := .split 73 0x50b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543b052534050b7537454a37543537454a3708340837543b24382438062b0525320507454a3548342837083b2438243b04353628062b05265218230423053b7b487b38751a4a394a18442838743b243824381437143804340315120 3 9 (-148686240952020) box6006_13_gram5 box6006_13_gram6
private theorem box6006_13_gram4_checked : box6006_13_gram4.checkToFrom row6006Orientation.signs (fun _ => false) box6006_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box6006_13_gram4_run box6006_13_gram4_left_eq box6006_13_gram4_right_eq box6006_13_gram5_checked box6006_13_gram6_checked

private def box6006_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram3_right.bind (run row6006Orientation.signs 1 0x3041))).map Grid.toRows)
private def box6006_13_gram7_run0 : Option (Grid 12) := box6006_13_gram7_run0Rows.map Grid.ofRows
private theorem box6006_13_gram7_run0_eq : (box6006_13_gram3_right.bind (run row6006Orientation.signs 1 0x3041)) = box6006_13_gram7_run0 := by decide +kernel

private theorem box6006_13_gram7_run : box6006_13_gram3_right.bind (run row6006Orientation.signs 1 0x3041) = box6006_13_gram7_run0 :=
  box6006_13_gram7_run0_eq

def box6006_13_gram7 : Tree 12 := .close 1 0x3041
private theorem box6006_13_gram7_checked : box6006_13_gram7.checkToFrom row6006Orientation.signs (fun _ => false) box6006_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box6006_13_gram7_run (by decide +kernel)

def box6006_13_gram3 : Tree 12 := .split 39 0x50626032321065929521213051203210506260324230213032103296928651a4a384a18442834083659280626032829121303210b48732969286a894748398738291213083963296928682939873 3 4 (46514590666386) box6006_13_gram4 box6006_13_gram7
private theorem box6006_13_gram3_checked : box6006_13_gram3.checkToFrom row6006Orientation.signs (fun _ => false) box6006_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box6006_13_gram3_run box6006_13_gram3_left_eq box6006_13_gram3_right_eq box6006_13_gram4_checked box6006_13_gram7_checked

def box6006_13_gram1 : Tree 12 := .split 13 0x9874748381438396938498747483603283969384321042a59843 3 9 (-163194128994649) box6006_13_gram2 box6006_13_gram3
private theorem box6006_13_gram1_checked : box6006_13_gram1.checkToFrom row6006Orientation.signs (fun _ => false) box6006_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box6006_13_gram1_run box6006_13_gram1_left_eq box6006_13_gram1_right_eq box6006_13_gram2_checked box6006_13_gram3_checked

private def box6006_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram0_right.bind (run row6006Orientation.signs 8 0x21a551a4a294a194918454834283536281629832913261326521432142302130512032103296928642a551a48294a18442836592506298326032829193214230213032103296a2869286428642a5a89482939873983282913261932121303210))).map Grid.toRows)
private def box6006_13_gram8_run0 : Option (Grid 12) := box6006_13_gram8_run0Rows.map Grid.ofRows
private theorem box6006_13_gram8_run0_eq : (box6006_13_gram0_right.bind (run row6006Orientation.signs 8 0x21a551a4a294a194918454834283536281629832913261326521432142302130512032103296928642a551a48294a18442836592506298326032829193214230213032103296a2869286428642a5a89482939873983282913261932121303210)) = box6006_13_gram8_run0 := by decide +kernel

private def box6006_13_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram8_run0.bind (run row6006Orientation.signs 8 0x21a551a4a294a194918454834283536281629832913261326521432142302130512032103296928642a551a48294a18442836592506298326032829193214230213032103296a2869286428642a5a894))).map Grid.toRows)
private def box6006_13_gram8_run8 : Option (Grid 12) := box6006_13_gram8_run8Rows.map Grid.ofRows
private theorem box6006_13_gram8_run8_eq : (box6006_13_gram8_run0.bind (run row6006Orientation.signs 8 0x21a551a4a294a194918454834283536281629832913261326521432142302130512032103296928642a551a48294a18442836592506298326032829193214230213032103296a2869286428642a5a894)) = box6006_13_gram8_run8 := by decide +kernel

private def box6006_13_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram8_run8.bind (run row6006Orientation.signs 8 0x21a551a4a294a194918454834283536281629832913261326521432142302130512032103296928642a551a48294a18442836592506298326032829193214230))).map Grid.toRows)
private def box6006_13_gram8_run16 : Option (Grid 12) := box6006_13_gram8_run16Rows.map Grid.ofRows
private theorem box6006_13_gram8_run16_eq : (box6006_13_gram8_run8.bind (run row6006Orientation.signs 8 0x21a551a4a294a194918454834283536281629832913261326521432142302130512032103296928642a551a48294a18442836592506298326032829193214230)) = box6006_13_gram8_run16 := by decide +kernel

private def box6006_13_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram8_run16.bind (run row6006Orientation.signs 8 0x21a551a4a294a194918454834283536281629832913261326521432142302130512032103296928642a551a48294a184))).map Grid.toRows)
private def box6006_13_gram8_run24 : Option (Grid 12) := box6006_13_gram8_run24Rows.map Grid.ofRows
private theorem box6006_13_gram8_run24_eq : (box6006_13_gram8_run16.bind (run row6006Orientation.signs 8 0x21a551a4a294a194918454834283536281629832913261326521432142302130512032103296928642a551a48294a184)) = box6006_13_gram8_run24 := by decide +kernel

private def box6006_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram8_run24.bind (run row6006Orientation.signs 8 0x21a551a4a294a194918454834283536281629832913261326521432142302130))).map Grid.toRows)
private def box6006_13_gram8_run32 : Option (Grid 12) := box6006_13_gram8_run32Rows.map Grid.ofRows
private theorem box6006_13_gram8_run32_eq : (box6006_13_gram8_run24.bind (run row6006Orientation.signs 8 0x21a551a4a294a194918454834283536281629832913261326521432142302130)) = box6006_13_gram8_run32 := by decide +kernel

private def box6006_13_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_13_gram8_run32.bind (run row6006Orientation.signs 8 0x21a551a4a294a1949184548342835362))).map Grid.toRows)
private def box6006_13_gram8_run40 : Option (Grid 12) := box6006_13_gram8_run40Rows.map Grid.ofRows
private theorem box6006_13_gram8_run40_eq : (box6006_13_gram8_run32.bind (run row6006Orientation.signs 8 0x21a551a4a294a1949184548342835362)) = box6006_13_gram8_run40 := by decide +kernel

private theorem box6006_13_gram8_run : box6006_13_gram0_right.bind (run row6006Orientation.signs 48 0x21a551a4a294a194918454834283536281629832913261326521432142302130512032103296928642a551a48294a18442836592506298326032829193214230213032103296a2869286428642a5a89482939873983282913261932121303210) = box6006_13_gram8_run40 :=
  run_from_eq row6006Orientation.signs 8 40 0x21a551a4a294a194918454834283536281629832913261326521432142302130512032103296928642a551a48294a18442836592506298326032829193214230213032103296a2869286428642a5a89482939873983282913261932121303210 box6006_13_gram8_run0_eq (run_from_eq row6006Orientation.signs 8 32 0x21a551a4a294a194918454834283536281629832913261326521432142302130512032103296928642a551a48294a18442836592506298326032829193214230213032103296a2869286428642a5a894 box6006_13_gram8_run8_eq (run_from_eq row6006Orientation.signs 8 24 0x21a551a4a294a194918454834283536281629832913261326521432142302130512032103296928642a551a48294a18442836592506298326032829193214230 box6006_13_gram8_run16_eq (run_from_eq row6006Orientation.signs 8 16 0x21a551a4a294a194918454834283536281629832913261326521432142302130512032103296928642a551a48294a184 box6006_13_gram8_run24_eq (run_from_eq row6006Orientation.signs 8 8 0x21a551a4a294a194918454834283536281629832913261326521432142302130 box6006_13_gram8_run32_eq (box6006_13_gram8_run40_eq)))))

def box6006_13_gram8 : Tree 12 := .close 48 0x21a551a4a294a194918454834283536281629832913261326521432142302130512032103296928642a551a48294a18442836592506298326032829193214230213032103296a2869286428642a5a89482939873983282913261932121303210
private theorem box6006_13_gram8_checked : box6006_13_gram8.checkToFrom row6006Orientation.signs (fun _ => false) box6006_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box6006_13_gram8_run (by decide +kernel)

def box6006_13_gram0 : Tree 12 := .split 38 0x326121303210b387a28675b49874b3748374b48374839843814382913261403193212130321043879874b3748374b48374838743814332612130321043872130321087434371326121303210 3 9 (-134178352909390) box6006_13_gram1 box6006_13_gram8
private theorem box6006_13_gram0_checked : box6006_13_gram0.checkToFrom row6006Orientation.signs (fun _ => false) box6006_13_start = true :=
  Tree.checkToFrom_split_eq box6006_13_gram0_run box6006_13_gram0_left_eq box6006_13_gram0_right_eq box6006_13_gram1_checked box6006_13_gram8_checked

def box6006_13 : CoherenceTree 12 := .box box6006_13_gram0

theorem box6006_13_checked : box6006_13.withAngles row6006Pattern row6006Orientation.signs row6006Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6006Pattern) (s := row6006Orientation.signs) (cuts := row6006Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box6006_13_gram0)
    box6006_13_start_eq box6006_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
