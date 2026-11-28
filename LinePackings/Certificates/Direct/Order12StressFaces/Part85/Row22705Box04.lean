module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22705 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22705_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22705Pattern row22705Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box22705_4_start : Option (Grid 12) := box22705_4_startRows.map Grid.ofRows
private theorem box22705_4_start_eq : (some (angleStart row22705Pattern row22705Cuts (206373934487043, 206743370393976))) = box22705_4_start := by decide +kernel

private def box22705_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_4_start.bind (run row22705Orientation.signs 28 0x53715031b2402130b064b08321533210b3a57385b57321535371805150218430213032107385b37521535371735132516490439021303210))).map Grid.toRows)
private def box22705_4_gram0_run0 : Option (Grid 12) := box22705_4_gram0_run0Rows.map Grid.ofRows
private theorem box22705_4_gram0_run0_eq : (box22705_4_start.bind (run row22705Orientation.signs 28 0x53715031b2402130b064b08321533210b3a57385b57321535371805150218430213032107385b37521535371735132516490439021303210)) = box22705_4_gram0_run0 := by decide +kernel

private theorem box22705_4_gram0_run : box22705_4_start.bind (run row22705Orientation.signs 28 0x53715031b2402130b064b08321533210b3a57385b57321535371805150218430213032107385b37521535371735132516490439021303210) = box22705_4_gram0_run0 :=
  box22705_4_gram0_run0_eq

private def box22705_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_4_gram0_run0 0 0 4 8 (-119091908588758) false).map Grid.toRows)
private def box22705_4_gram0_left : Option (Grid 12) := box22705_4_gram0_leftRows.map Grid.ofRows
private theorem box22705_4_gram0_left_eq : splitChild? row22705Orientation.signs box22705_4_gram0_run0 0 0 4 8 (-119091908588758) false = box22705_4_gram0_left := by decide +kernel

private def box22705_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_4_gram0_run0 0 0 4 8 (-119091908588758) true).map Grid.toRows)
private def box22705_4_gram0_right : Option (Grid 12) := box22705_4_gram0_rightRows.map Grid.ofRows
private theorem box22705_4_gram0_right_eq : splitChild? row22705Orientation.signs box22705_4_gram0_run0 0 0 4 8 (-119091908588758) true = box22705_4_gram0_right := by decide +kernel

private def box22705_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_4_gram0_left.bind (run row22705Orientation.signs 32 0x82ba80b9a3b843a84287b264a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b96082baa3b84287b264b083a253b3a28430321082ba80b9a3b84287b264a2532153b3a2b960b9402130321082baa3b84287b264b083a2532153b3a22130321082ba42b7b2642153213032104287a25321538271984021303210))).map Grid.toRows)
private def box22705_4_gram1_run0 : Option (Grid 12) := box22705_4_gram1_run0Rows.map Grid.ofRows
private theorem box22705_4_gram1_run0_eq : (box22705_4_gram0_left.bind (run row22705Orientation.signs 32 0x82ba80b9a3b843a84287b264a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b96082baa3b84287b264b083a253b3a28430321082ba80b9a3b84287b264a2532153b3a2b960b9402130321082baa3b84287b264b083a2532153b3a22130321082ba42b7b2642153213032104287a25321538271984021303210)) = box22705_4_gram1_run0 := by decide +kernel

private def box22705_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_4_gram1_run0.bind (run row22705Orientation.signs 32 0x82ba80b9a3b843a84287b264a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b96082baa3b84287b264b083a253b3a28430321082ba80b9a3b8))).map Grid.toRows)
private def box22705_4_gram1_run32 : Option (Grid 12) := box22705_4_gram1_run32Rows.map Grid.ofRows
private theorem box22705_4_gram1_run32_eq : (box22705_4_gram1_run0.bind (run row22705Orientation.signs 32 0x82ba80b9a3b843a84287b264a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b96082baa3b84287b264b083a253b3a28430321082ba80b9a3b8)) = box22705_4_gram1_run32 := by decide +kernel

private def box22705_4_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_4_gram1_run32.bind (run row22705Orientation.signs 32 0x82ba80b9a3b843a84287b264a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b9608430))).map Grid.toRows)
private def box22705_4_gram1_run64 : Option (Grid 12) := box22705_4_gram1_run64Rows.map Grid.ofRows
private theorem box22705_4_gram1_run64_eq : (box22705_4_gram1_run32.bind (run row22705Orientation.signs 32 0x82ba80b9a3b843a84287b264a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b9608430)) = box22705_4_gram1_run64 := by decide +kernel

private def box22705_4_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_4_gram1_run64.bind (run row22705Orientation.signs 21 0x82ba80b9a3b843a84287b264a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960b940))).map Grid.toRows)
private def box22705_4_gram1_run96 : Option (Grid 12) := box22705_4_gram1_run96Rows.map Grid.ofRows
private theorem box22705_4_gram1_run96_eq : (box22705_4_gram1_run64.bind (run row22705Orientation.signs 21 0x82ba80b9a3b843a84287b264a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960b940)) = box22705_4_gram1_run96 := by decide +kernel

private theorem box22705_4_gram1_run : box22705_4_gram0_left.bind (run row22705Orientation.signs 117 0x82ba80b9a3b843a84287b264a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b96082baa3b84287b264b083a253b3a28430321082ba80b9a3b84287b264a2532153b3a2b960b9402130321082baa3b84287b264b083a2532153b3a22130321082ba42b7b2642153213032104287a25321538271984021303210) = box22705_4_gram1_run96 :=
  run_from_eq row22705Orientation.signs 32 85 0x82ba80b9a3b843a84287b264a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b96082baa3b84287b264b083a253b3a28430321082ba80b9a3b84287b264a2532153b3a2b960b9402130321082baa3b84287b264b083a2532153b3a22130321082ba42b7b2642153213032104287a25321538271984021303210 box22705_4_gram1_run0_eq (run_from_eq row22705Orientation.signs 32 53 0x82ba80b9a3b843a84287b264a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b96082baa3b84287b264b083a253b3a28430321082ba80b9a3b8 box22705_4_gram1_run32_eq (run_from_eq row22705Orientation.signs 32 21 0x82ba80b9a3b843a84287b264a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b9608430 box22705_4_gram1_run64_eq (box22705_4_gram1_run96_eq)))

private def box22705_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_4_gram1_run96 0 0 3 4 (84824099921613) false).map Grid.toRows)
private def box22705_4_gram1_left : Option (Grid 12) := box22705_4_gram1_leftRows.map Grid.ofRows
private theorem box22705_4_gram1_left_eq : splitChild? row22705Orientation.signs box22705_4_gram1_run96 0 0 3 4 (84824099921613) false = box22705_4_gram1_left := by decide +kernel

private def box22705_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_4_gram1_run96 0 0 3 4 (84824099921613) true).map Grid.toRows)
private def box22705_4_gram1_right : Option (Grid 12) := box22705_4_gram1_rightRows.map Grid.ofRows
private theorem box22705_4_gram1_right_eq : splitChild? row22705Orientation.signs box22705_4_gram1_run96 0 0 3 4 (84824099921613) true = box22705_4_gram1_right := by decide +kernel

private def box22705_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_4_gram1_left.bind (run row22705Orientation.signs 32 0x321032b721b7b29671b4b19373b292a0b960b460b940a940b34032402130b7a8b4a87385a784b264b064b083a25342539143a0439043a042a73284514351a0514051534164b06490b3403240b064a15454a3904354314031))).map Grid.toRows)
private def box22705_4_gram2_run0 : Option (Grid 12) := box22705_4_gram2_run0Rows.map Grid.ofRows
private theorem box22705_4_gram2_run0_eq : (box22705_4_gram1_left.bind (run row22705Orientation.signs 32 0x321032b721b7b29671b4b19373b292a0b960b460b940a940b34032402130b7a8b4a87385a784b264b064b083a25342539143a0439043a042a73284514351a0514051534164b06490b3403240b064a15454a3904354314031)) = box22705_4_gram2_run0 := by decide +kernel

private def box22705_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_4_gram2_run0.bind (run row22705Orientation.signs 12 0x321032b721b7b29671b4b19373b292a0b960b460b940a940))).map Grid.toRows)
private def box22705_4_gram2_run32 : Option (Grid 12) := box22705_4_gram2_run32Rows.map Grid.ofRows
private theorem box22705_4_gram2_run32_eq : (box22705_4_gram2_run0.bind (run row22705Orientation.signs 12 0x321032b721b7b29671b4b19373b292a0b960b460b940a940)) = box22705_4_gram2_run32 := by decide +kernel

private theorem box22705_4_gram2_run : box22705_4_gram1_left.bind (run row22705Orientation.signs 44 0x321032b721b7b29671b4b19373b292a0b960b460b940a940b34032402130b7a8b4a87385a784b264b064b083a25342539143a0439043a042a73284514351a0514051534164b06490b3403240b064a15454a3904354314031) = box22705_4_gram2_run32 :=
  run_from_eq row22705Orientation.signs 32 12 0x321032b721b7b29671b4b19373b292a0b960b460b940a940b34032402130b7a8b4a87385a784b264b064b083a25342539143a0439043a042a73284514351a0514051534164b06490b3403240b064a15454a3904354314031 box22705_4_gram2_run0_eq (box22705_4_gram2_run32_eq)

def box22705_4_gram2 : Tree 12 := .close 44 0x321032b721b7b29671b4b19373b292a0b960b460b940a940b34032402130b7a8b4a87385a784b264b064b083a25342539143a0439043a042a73284514351a0514051534164b06490b3403240b064a15454a3904354314031
private theorem box22705_4_gram2_checked : box22705_4_gram2.checkToFrom row22705Orientation.signs (fun _ => false) box22705_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box22705_4_gram2_run (by decide +kernel)

private def box22705_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_4_gram1_right.bind (run row22705Orientation.signs 22 0xb064b083b3a26042403164b042b064903240a3b8b4a843a8428760b4b264b064b083a253b3a2604240318430))).map Grid.toRows)
private def box22705_4_gram3_run0 : Option (Grid 12) := box22705_4_gram3_run0Rows.map Grid.ofRows
private theorem box22705_4_gram3_run0_eq : (box22705_4_gram1_right.bind (run row22705Orientation.signs 22 0xb064b083b3a26042403164b042b064903240a3b8b4a843a8428760b4b264b064b083a253b3a2604240318430)) = box22705_4_gram3_run0 := by decide +kernel

private theorem box22705_4_gram3_run : box22705_4_gram1_right.bind (run row22705Orientation.signs 22 0xb064b083b3a26042403164b042b064903240a3b8b4a843a8428760b4b264b064b083a253b3a2604240318430) = box22705_4_gram3_run0 :=
  box22705_4_gram3_run0_eq

def box22705_4_gram3 : Tree 12 := .close 22 0xb064b083b3a26042403164b042b064903240a3b8b4a843a8428760b4b264b064b083a253b3a2604240318430
private theorem box22705_4_gram3_checked : box22705_4_gram3.checkToFrom row22705Orientation.signs (fun _ => false) box22705_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box22705_4_gram3_run (by decide +kernel)

def box22705_4_gram1 : Tree 12 := .split 117 0x82ba80b9a3b843a84287b264a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b960843082ba80b9a3b84287b264b083a253b3a2b960b940843082ba80b9a3b84287b264b083a253b3a2b96082baa3b84287b264b083a253b3a28430321082ba80b9a3b84287b264a2532153b3a2b960b9402130321082baa3b84287b264b083a2532153b3a22130321082ba42b7b2642153213032104287a25321538271984021303210 3 4 (84824099921613) box22705_4_gram2 box22705_4_gram3
private theorem box22705_4_gram1_checked : box22705_4_gram1.checkToFrom row22705Orientation.signs (fun _ => false) box22705_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box22705_4_gram1_run box22705_4_gram1_left_eq box22705_4_gram1_right_eq box22705_4_gram2_checked box22705_4_gram3_checked

private def box22705_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_4_gram0_right.bind (run row22705Orientation.signs 12 0x21303210a253215343a2213032105487a253215321303210))).map Grid.toRows)
private def box22705_4_gram4_run0 : Option (Grid 12) := box22705_4_gram4_run0Rows.map Grid.ofRows
private theorem box22705_4_gram4_run0_eq : (box22705_4_gram0_right.bind (run row22705Orientation.signs 12 0x21303210a253215343a2213032105487a253215321303210)) = box22705_4_gram4_run0 := by decide +kernel

private theorem box22705_4_gram4_run : box22705_4_gram0_right.bind (run row22705Orientation.signs 12 0x21303210a253215343a2213032105487a253215321303210) = box22705_4_gram4_run0 :=
  box22705_4_gram4_run0_eq

private def box22705_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_4_gram4_run0 0 0 3 4 (112994066887937) false).map Grid.toRows)
private def box22705_4_gram4_left : Option (Grid 12) := box22705_4_gram4_leftRows.map Grid.ofRows
private theorem box22705_4_gram4_left_eq : splitChild? row22705Orientation.signs box22705_4_gram4_run0 0 0 3 4 (112994066887937) false = box22705_4_gram4_left := by decide +kernel

private def box22705_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_4_gram4_run0 0 0 3 4 (112994066887937) true).map Grid.toRows)
private def box22705_4_gram4_right : Option (Grid 12) := box22705_4_gram4_rightRows.map Grid.ofRows
private theorem box22705_4_gram4_right_eq : splitChild? row22705Orientation.signs box22705_4_gram4_run0 0 0 3 4 (112994066887937) true = box22705_4_gram4_right := by decide +kernel

private def box22705_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_4_gram4_left.bind (run row22705Orientation.signs 7 0x76b4b083b34080b4b0835431b340))).map Grid.toRows)
private def box22705_4_gram5_run0 : Option (Grid 12) := box22705_4_gram5_run0Rows.map Grid.ofRows
private theorem box22705_4_gram5_run0_eq : (box22705_4_gram4_left.bind (run row22705Orientation.signs 7 0x76b4b083b34080b4b0835431b340)) = box22705_4_gram5_run0 := by decide +kernel

private theorem box22705_4_gram5_run : box22705_4_gram4_left.bind (run row22705Orientation.signs 7 0x76b4b083b34080b4b0835431b340) = box22705_4_gram5_run0 :=
  box22705_4_gram5_run0_eq

private def box22705_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_4_gram5_run0 0 0 3 4 (79595955839093) false).map Grid.toRows)
private def box22705_4_gram5_left : Option (Grid 12) := box22705_4_gram5_leftRows.map Grid.ofRows
private theorem box22705_4_gram5_left_eq : splitChild? row22705Orientation.signs box22705_4_gram5_run0 0 0 3 4 (79595955839093) false = box22705_4_gram5_left := by decide +kernel

private def box22705_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_4_gram5_run0 0 0 3 4 (79595955839093) true).map Grid.toRows)
private def box22705_4_gram5_right : Option (Grid 12) := box22705_4_gram5_rightRows.map Grid.ofRows
private theorem box22705_4_gram5_right_eq : splitChild? row22705Orientation.signs box22705_4_gram5_run0 0 0 3 4 (79595955839093) true = box22705_4_gram5_right := by decide +kernel

private def box22705_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_4_gram5_left.bind (run row22705Orientation.signs 24 0x40b6b48585b4b5a4b59384538543b043435195415341b490b960b940b340b4a88475b06454a39143b043904340515431))).map Grid.toRows)
private def box22705_4_gram6_run0 : Option (Grid 12) := box22705_4_gram6_run0Rows.map Grid.ofRows
private theorem box22705_4_gram6_run0_eq : (box22705_4_gram5_left.bind (run row22705Orientation.signs 24 0x40b6b48585b4b5a4b59384538543b043435195415341b490b960b940b340b4a88475b06454a39143b043904340515431)) = box22705_4_gram6_run0 := by decide +kernel

private theorem box22705_4_gram6_run : box22705_4_gram5_left.bind (run row22705Orientation.signs 24 0x40b6b48585b4b5a4b59384538543b043435195415341b490b960b940b340b4a88475b06454a39143b043904340515431) = box22705_4_gram6_run0 :=
  box22705_4_gram6_run0_eq

def box22705_4_gram6 : Tree 12 := .close 24 0x40b6b48585b4b5a4b59384538543b043435195415341b490b960b940b340b4a88475b06454a39143b043904340515431
private theorem box22705_4_gram6_checked : box22705_4_gram6.checkToFrom row22705Orientation.signs (fun _ => false) box22705_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box22705_4_gram6_run (by decide +kernel)

private def box22705_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_4_gram5_right.bind (run row22705Orientation.signs 27 0x8640642084ba42b786b460b4b264b08384b064b06490b4604260b34042b760b48674b264b064b0836490b340b24060b4b06442534031))).map Grid.toRows)
private def box22705_4_gram7_run0 : Option (Grid 12) := box22705_4_gram7_run0Rows.map Grid.ofRows
private theorem box22705_4_gram7_run0_eq : (box22705_4_gram5_right.bind (run row22705Orientation.signs 27 0x8640642084ba42b786b460b4b264b08384b064b06490b4604260b34042b760b48674b264b064b0836490b340b24060b4b06442534031)) = box22705_4_gram7_run0 := by decide +kernel

private theorem box22705_4_gram7_run : box22705_4_gram5_right.bind (run row22705Orientation.signs 27 0x8640642084ba42b786b460b4b264b08384b064b06490b4604260b34042b760b48674b264b064b0836490b340b24060b4b06442534031) = box22705_4_gram7_run0 :=
  box22705_4_gram7_run0_eq

def box22705_4_gram7 : Tree 12 := .close 27 0x8640642084ba42b786b460b4b264b08384b064b06490b4604260b34042b760b48674b264b064b0836490b340b24060b4b06442534031
private theorem box22705_4_gram7_checked : box22705_4_gram7.checkToFrom row22705Orientation.signs (fun _ => false) box22705_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box22705_4_gram7_run (by decide +kernel)

def box22705_4_gram5 : Tree 12 := .split 7 0x76b4b083b34080b4b0835431b340 3 4 (79595955839093) box22705_4_gram6 box22705_4_gram7
private theorem box22705_4_gram5_checked : box22705_4_gram5.checkToFrom row22705Orientation.signs (fun _ => false) box22705_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box22705_4_gram5_run box22705_4_gram5_left_eq box22705_4_gram5_right_eq box22705_4_gram6_checked box22705_4_gram7_checked

private def box22705_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_4_gram4_right.bind (run row22705Orientation.signs 32 0xb482b480b240824084ba82ba42b7b29680b4b0646042403164b06490b460b940b2409240b7a842b7b29660b4b064b083a253a74384a2b3a243a264b06490b460b940924082baa3b842b760b4b264b064b083b3a24031649042b780b4b26442a343a242314031))).map Grid.toRows)
private def box22705_4_gram8_run0 : Option (Grid 12) := box22705_4_gram8_run0Rows.map Grid.ofRows
private theorem box22705_4_gram8_run0_eq : (box22705_4_gram4_right.bind (run row22705Orientation.signs 32 0xb482b480b240824084ba82ba42b7b29680b4b0646042403164b06490b460b940b2409240b7a842b7b29660b4b064b083a253a74384a2b3a243a264b06490b460b940924082baa3b842b760b4b264b064b083b3a24031649042b780b4b26442a343a242314031)) = box22705_4_gram8_run0 := by decide +kernel

private def box22705_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_4_gram8_run0.bind (run row22705Orientation.signs 19 0xb482b480b240824084ba82ba42b7b29680b4b0646042403164b06490b460b940b2409240b7a8))).map Grid.toRows)
private def box22705_4_gram8_run32 : Option (Grid 12) := box22705_4_gram8_run32Rows.map Grid.ofRows
private theorem box22705_4_gram8_run32_eq : (box22705_4_gram8_run0.bind (run row22705Orientation.signs 19 0xb482b480b240824084ba82ba42b7b29680b4b0646042403164b06490b460b940b2409240b7a8)) = box22705_4_gram8_run32 := by decide +kernel

private theorem box22705_4_gram8_run : box22705_4_gram4_right.bind (run row22705Orientation.signs 51 0xb482b480b240824084ba82ba42b7b29680b4b0646042403164b06490b460b940b2409240b7a842b7b29660b4b064b083a253a74384a2b3a243a264b06490b460b940924082baa3b842b760b4b264b064b083b3a24031649042b780b4b26442a343a242314031) = box22705_4_gram8_run32 :=
  run_from_eq row22705Orientation.signs 32 19 0xb482b480b240824084ba82ba42b7b29680b4b0646042403164b06490b460b940b2409240b7a842b7b29660b4b064b083a253a74384a2b3a243a264b06490b460b940924082baa3b842b760b4b264b064b083b3a24031649042b780b4b26442a343a242314031 box22705_4_gram8_run0_eq (box22705_4_gram8_run32_eq)

def box22705_4_gram8 : Tree 12 := .close 51 0xb482b480b240824084ba82ba42b7b29680b4b0646042403164b06490b460b940b2409240b7a842b7b29660b4b064b083a253a74384a2b3a243a264b06490b460b940924082baa3b842b760b4b264b064b083b3a24031649042b780b4b26442a343a242314031
private theorem box22705_4_gram8_checked : box22705_4_gram8.checkToFrom row22705Orientation.signs (fun _ => false) box22705_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box22705_4_gram8_run (by decide +kernel)

def box22705_4_gram4 : Tree 12 := .split 12 0x21303210a253215343a2213032105487a253215321303210 3 4 (112994066887937) box22705_4_gram5 box22705_4_gram8
private theorem box22705_4_gram4_checked : box22705_4_gram4.checkToFrom row22705Orientation.signs (fun _ => false) box22705_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box22705_4_gram4_run box22705_4_gram4_left_eq box22705_4_gram4_right_eq box22705_4_gram5_checked box22705_4_gram8_checked

def box22705_4_gram0 : Tree 12 := .split 28 0x53715031b2402130b064b08321533210b3a57385b57321535371805150218430213032107385b37521535371735132516490439021303210 4 8 (-119091908588758) box22705_4_gram1 box22705_4_gram4
private theorem box22705_4_gram0_checked : box22705_4_gram0.checkToFrom row22705Orientation.signs (fun _ => false) box22705_4_start = true :=
  Tree.checkToFrom_split_eq box22705_4_gram0_run box22705_4_gram0_left_eq box22705_4_gram0_right_eq box22705_4_gram1_checked box22705_4_gram4_checked

def box22705_4 : CoherenceTree 12 := .box box22705_4_gram0

theorem box22705_4_checked : box22705_4.withAngles row22705Pattern row22705Orientation.signs row22705Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22705Pattern) (s := row22705Orientation.signs) (cuts := row22705Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box22705_4_gram0)
    box22705_4_start_eq box22705_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
