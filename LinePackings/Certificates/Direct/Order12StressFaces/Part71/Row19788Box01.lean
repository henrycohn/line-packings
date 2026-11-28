module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19788 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19788_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19788Pattern row19788Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box19788_1_start : Option (Grid 12) := box19788_1_startRows.map Grid.ofRows
private theorem box19788_1_start_eq : (some (angleStart row19788Pattern row19788Cuts (204157319045446, 204526754952379))) = box19788_1_start := by decide +kernel

private def box19788_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_start.bind (run row19788Orientation.signs 20 0x65716120215360526032502121303210215321303210215370515021213032106375617521303210))).map Grid.toRows)
private def box19788_1_gram0_run0 : Option (Grid 12) := box19788_1_gram0_run0Rows.map Grid.ofRows
private theorem box19788_1_gram0_run0_eq : (box19788_1_start.bind (run row19788Orientation.signs 20 0x65716120215360526032502121303210215321303210215370515021213032106375617521303210)) = box19788_1_gram0_run0 := by decide +kernel

private theorem box19788_1_gram0_run : box19788_1_start.bind (run row19788Orientation.signs 20 0x65716120215360526032502121303210215321303210215370515021213032106375617521303210) = box19788_1_gram0_run0 :=
  box19788_1_gram0_run0_eq

private def box19788_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram0_run0 0 0 3 10 (-104544354822263) false).map Grid.toRows)
private def box19788_1_gram0_left : Option (Grid 12) := box19788_1_gram0_leftRows.map Grid.ofRows
private theorem box19788_1_gram0_left_eq : splitChild? row19788Orientation.signs box19788_1_gram0_run0 0 0 3 10 (-104544354822263) false = box19788_1_gram0_left := by decide +kernel

private def box19788_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram0_run0 0 0 3 10 (-104544354822263) true).map Grid.toRows)
private def box19788_1_gram0_right : Option (Grid 12) := box19788_1_gram0_rightRows.map Grid.ofRows
private theorem box19788_1_gram0_right_eq : splitChild? row19788Orientation.signs box19788_1_gram0_run0 0 0 3 10 (-104544354822263) true = box19788_1_gram0_right := by decide +kernel

private def box19788_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram0_left.bind (run row19788Orientation.signs 30 0x5362532121303210215353622130321021535362213032102153536265322130321021a5a1322130321021a5a13221306320321021a5a13221303210))).map Grid.toRows)
private def box19788_1_gram1_run0 : Option (Grid 12) := box19788_1_gram1_run0Rows.map Grid.ofRows
private theorem box19788_1_gram1_run0_eq : (box19788_1_gram0_left.bind (run row19788Orientation.signs 30 0x5362532121303210215353622130321021535362213032102153536265322130321021a5a1322130321021a5a13221306320321021a5a13221303210)) = box19788_1_gram1_run0 := by decide +kernel

private theorem box19788_1_gram1_run : box19788_1_gram0_left.bind (run row19788Orientation.signs 30 0x5362532121303210215353622130321021535362213032102153536265322130321021a5a1322130321021a5a13221306320321021a5a13221303210) = box19788_1_gram1_run0 :=
  box19788_1_gram1_run0_eq

def box19788_1_gram1 : Tree 12 := .close 30 0x5362532121303210215353622130321021535362213032102153536265322130321021a5a1322130321021a5a13221306320321021a5a13221303210
private theorem box19788_1_gram1_checked : box19788_1_gram1.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box19788_1_gram1_run (by decide +kernel)

private def box19788_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram0_right.bind (run row19788Orientation.signs 4 0x3210823021303210))).map Grid.toRows)
private def box19788_1_gram2_run0 : Option (Grid 12) := box19788_1_gram2_run0Rows.map Grid.ofRows
private theorem box19788_1_gram2_run0_eq : (box19788_1_gram0_right.bind (run row19788Orientation.signs 4 0x3210823021303210)) = box19788_1_gram2_run0 := by decide +kernel

private theorem box19788_1_gram2_run : box19788_1_gram0_right.bind (run row19788Orientation.signs 4 0x3210823021303210) = box19788_1_gram2_run0 :=
  box19788_1_gram2_run0_eq

private def box19788_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram2_run0 0 0 1 10 (127972008168855) false).map Grid.toRows)
private def box19788_1_gram2_left : Option (Grid 12) := box19788_1_gram2_leftRows.map Grid.ofRows
private theorem box19788_1_gram2_left_eq : splitChild? row19788Orientation.signs box19788_1_gram2_run0 0 0 1 10 (127972008168855) false = box19788_1_gram2_left := by decide +kernel

private def box19788_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram2_run0 0 0 1 10 (127972008168855) true).map Grid.toRows)
private def box19788_1_gram2_right : Option (Grid 12) := box19788_1_gram2_rightRows.map Grid.ofRows
private theorem box19788_1_gram2_right_eq : splitChild? row19788Orientation.signs box19788_1_gram2_run0 0 0 1 10 (127972008168855) true = box19788_1_gram2_right := by decide +kernel

private def box19788_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram2_left.bind (run row19788Orientation.signs 14 0x536253212130321021535362321021535362653221306320321021a5))).map Grid.toRows)
private def box19788_1_gram3_run0 : Option (Grid 12) := box19788_1_gram3_run0Rows.map Grid.ofRows
private theorem box19788_1_gram3_run0_eq : (box19788_1_gram2_left.bind (run row19788Orientation.signs 14 0x536253212130321021535362321021535362653221306320321021a5)) = box19788_1_gram3_run0 := by decide +kernel

private theorem box19788_1_gram3_run : box19788_1_gram2_left.bind (run row19788Orientation.signs 14 0x536253212130321021535362321021535362653221306320321021a5) = box19788_1_gram3_run0 :=
  box19788_1_gram3_run0_eq

def box19788_1_gram3 : Tree 12 := .close 14 0x536253212130321021535362321021535362653221306320321021a5
private theorem box19788_1_gram3_checked : box19788_1_gram3.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box19788_1_gram3_run (by decide +kernel)

private theorem box19788_1_gram4_run : box19788_1_gram2_right.bind (run row19788Orientation.signs 0 0x0) = box19788_1_gram2_right :=
  run_from_zero row19788Orientation.signs 0 box19788_1_gram2_right

private def box19788_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram2_right 0 0 3 10 (-59612544525952) false).map Grid.toRows)
private def box19788_1_gram4_left : Option (Grid 12) := box19788_1_gram4_leftRows.map Grid.ofRows
private theorem box19788_1_gram4_left_eq : splitChild? row19788Orientation.signs box19788_1_gram2_right 0 0 3 10 (-59612544525952) false = box19788_1_gram4_left := by decide +kernel

private def box19788_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram2_right 0 0 3 10 (-59612544525952) true).map Grid.toRows)
private def box19788_1_gram4_right : Option (Grid 12) := box19788_1_gram4_rightRows.map Grid.ofRows
private theorem box19788_1_gram4_right_eq : splitChild? row19788Orientation.signs box19788_1_gram2_right 0 0 3 10 (-59612544525952) true = box19788_1_gram4_right := by decide +kernel

private theorem box19788_1_gram5_run : box19788_1_gram4_left.bind (run row19788Orientation.signs 0 0x0) = box19788_1_gram4_left :=
  run_from_zero row19788Orientation.signs 0 box19788_1_gram4_left

private def box19788_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram4_left 0 0 1 10 (155710351301681) false).map Grid.toRows)
private def box19788_1_gram5_left : Option (Grid 12) := box19788_1_gram5_leftRows.map Grid.ofRows
private theorem box19788_1_gram5_left_eq : splitChild? row19788Orientation.signs box19788_1_gram4_left 0 0 1 10 (155710351301681) false = box19788_1_gram5_left := by decide +kernel

private def box19788_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram4_left 0 0 1 10 (155710351301681) true).map Grid.toRows)
private def box19788_1_gram5_right : Option (Grid 12) := box19788_1_gram5_rightRows.map Grid.ofRows
private theorem box19788_1_gram5_right_eq : splitChild? row19788Orientation.signs box19788_1_gram4_left 0 0 1 10 (155710351301681) true = box19788_1_gram5_right := by decide +kernel

private def box19788_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram5_left.bind (run row19788Orientation.signs 5 0x84b0b052b251b1a5a051))).map Grid.toRows)
private def box19788_1_gram6_run0 : Option (Grid 12) := box19788_1_gram6_run0Rows.map Grid.ofRows
private theorem box19788_1_gram6_run0_eq : (box19788_1_gram5_left.bind (run row19788Orientation.signs 5 0x84b0b052b251b1a5a051)) = box19788_1_gram6_run0 := by decide +kernel

private theorem box19788_1_gram6_run : box19788_1_gram5_left.bind (run row19788Orientation.signs 5 0x84b0b052b251b1a5a051) = box19788_1_gram6_run0 :=
  box19788_1_gram6_run0_eq

private def box19788_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram6_run0 0 0 3 10 (-82078449674108) false).map Grid.toRows)
private def box19788_1_gram6_left : Option (Grid 12) := box19788_1_gram6_leftRows.map Grid.ofRows
private theorem box19788_1_gram6_left_eq : splitChild? row19788Orientation.signs box19788_1_gram6_run0 0 0 3 10 (-82078449674108) false = box19788_1_gram6_left := by decide +kernel

private def box19788_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram6_run0 0 0 3 10 (-82078449674108) true).map Grid.toRows)
private def box19788_1_gram6_right : Option (Grid 12) := box19788_1_gram6_rightRows.map Grid.ofRows
private theorem box19788_1_gram6_right_eq : splitChild? row19788Orientation.signs box19788_1_gram6_run0 0 0 3 10 (-82078449674108) true = box19788_1_gram6_right := by decide +kernel

private def box19788_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram6_left.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_1_gram7_run0 : Option (Grid 12) := box19788_1_gram7_run0Rows.map Grid.ofRows
private theorem box19788_1_gram7_run0_eq : (box19788_1_gram6_left.bind (run row19788Orientation.signs 1 0xa031)) = box19788_1_gram7_run0 := by decide +kernel

private theorem box19788_1_gram7_run : box19788_1_gram6_left.bind (run row19788Orientation.signs 1 0xa031) = box19788_1_gram7_run0 :=
  box19788_1_gram7_run0_eq

def box19788_1_gram7 : Tree 12 := .close 1 0xa031
private theorem box19788_1_gram7_checked : box19788_1_gram7.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box19788_1_gram7_run (by decide +kernel)

private def box19788_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram6_right.bind (run row19788Orientation.signs 11 0x65326320b0526052502121302153603232a0a840a073))).map Grid.toRows)
private def box19788_1_gram8_run0 : Option (Grid 12) := box19788_1_gram8_run0Rows.map Grid.ofRows
private theorem box19788_1_gram8_run0_eq : (box19788_1_gram6_right.bind (run row19788Orientation.signs 11 0x65326320b0526052502121302153603232a0a840a073)) = box19788_1_gram8_run0 := by decide +kernel

private theorem box19788_1_gram8_run : box19788_1_gram6_right.bind (run row19788Orientation.signs 11 0x65326320b0526052502121302153603232a0a840a073) = box19788_1_gram8_run0 :=
  box19788_1_gram8_run0_eq

private def box19788_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram8_run0 0 0 1 10 (141841179735268) false).map Grid.toRows)
private def box19788_1_gram8_left : Option (Grid 12) := box19788_1_gram8_leftRows.map Grid.ofRows
private theorem box19788_1_gram8_left_eq : splitChild? row19788Orientation.signs box19788_1_gram8_run0 0 0 1 10 (141841179735268) false = box19788_1_gram8_left := by decide +kernel

private def box19788_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram8_run0 0 0 1 10 (141841179735268) true).map Grid.toRows)
private def box19788_1_gram8_right : Option (Grid 12) := box19788_1_gram8_rightRows.map Grid.ofRows
private theorem box19788_1_gram8_right_eq : splitChild? row19788Orientation.signs box19788_1_gram8_run0 0 0 1 10 (141841179735268) true = box19788_1_gram8_right := by decide +kernel

private def box19788_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram8_left.bind (run row19788Orientation.signs 32 0x8640649886a78496a6b58675876560a4869487a385a380a3a6535362b6526052653285b164b140b1b0a1b251a0515031b6215021a8b084b084a021303210b2a581a5637561a4b05485a380a38173a253215353626152a632653264b140b1b0a1b671a0515031a8b021303210a6b5637561b4b054b7a387a380a321535362b6526152653264b140b1b0a1b671b251a0515031a8b021303210b3a56375b054b7a32153536261526532503121303210b3a563755362653240b1b4a1b0a15341213063203210b1a521a5b052605254a143a150a1a051))).map Grid.toRows)
private def box19788_1_gram9_run0 : Option (Grid 12) := box19788_1_gram9_run0Rows.map Grid.ofRows
private theorem box19788_1_gram9_run0_eq : (box19788_1_gram8_left.bind (run row19788Orientation.signs 32 0x8640649886a78496a6b58675876560a4869487a385a380a3a6535362b6526052653285b164b140b1b0a1b251a0515031b6215021a8b084b084a021303210b2a581a5637561a4b05485a380a38173a253215353626152a632653264b140b1b0a1b671a0515031a8b021303210a6b5637561b4b054b7a387a380a321535362b6526152653264b140b1b0a1b671b251a0515031a8b021303210b3a56375b054b7a32153536261526532503121303210b3a563755362653240b1b4a1b0a15341213063203210b1a521a5b052605254a143a150a1a051)) = box19788_1_gram9_run0 := by decide +kernel

private def box19788_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram9_run0.bind (run row19788Orientation.signs 32 0x8640649886a78496a6b58675876560a4869487a385a380a3a6535362b6526052653285b164b140b1b0a1b251a0515031b6215021a8b084b084a021303210b2a581a5637561a4b05485a380a38173a253215353626152a632653264b140b1b0a1b671a0515031a8b021303210a6b5637561b4b054b7a387a380a321535362b6526152653264b140b1b0a1b671b251a0515031a8b0))).map Grid.toRows)
private def box19788_1_gram9_run32 : Option (Grid 12) := box19788_1_gram9_run32Rows.map Grid.ofRows
private theorem box19788_1_gram9_run32_eq : (box19788_1_gram9_run0.bind (run row19788Orientation.signs 32 0x8640649886a78496a6b58675876560a4869487a385a380a3a6535362b6526052653285b164b140b1b0a1b251a0515031b6215021a8b084b084a021303210b2a581a5637561a4b05485a380a38173a253215353626152a632653264b140b1b0a1b671a0515031a8b021303210a6b5637561b4b054b7a387a380a321535362b6526152653264b140b1b0a1b671b251a0515031a8b0)) = box19788_1_gram9_run32 := by decide +kernel

private def box19788_1_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram9_run32.bind (run row19788Orientation.signs 32 0x8640649886a78496a6b58675876560a4869487a385a380a3a6535362b6526052653285b164b140b1b0a1b251a0515031b6215021a8b084b084a021303210b2a581a5637561a4b05485a380a38173a25321535362))).map Grid.toRows)
private def box19788_1_gram9_run64 : Option (Grid 12) := box19788_1_gram9_run64Rows.map Grid.ofRows
private theorem box19788_1_gram9_run64_eq : (box19788_1_gram9_run32.bind (run row19788Orientation.signs 32 0x8640649886a78496a6b58675876560a4869487a385a380a3a6535362b6526052653285b164b140b1b0a1b251a0515031b6215021a8b084b084a021303210b2a581a5637561a4b05485a380a38173a25321535362)) = box19788_1_gram9_run64 := by decide +kernel

private def box19788_1_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram9_run64.bind (run row19788Orientation.signs 10 0x8640649886a78496a6b58675876560a4869487a3))).map Grid.toRows)
private def box19788_1_gram9_run96 : Option (Grid 12) := box19788_1_gram9_run96Rows.map Grid.ofRows
private theorem box19788_1_gram9_run96_eq : (box19788_1_gram9_run64.bind (run row19788Orientation.signs 10 0x8640649886a78496a6b58675876560a4869487a3)) = box19788_1_gram9_run96 := by decide +kernel

private theorem box19788_1_gram9_run : box19788_1_gram8_left.bind (run row19788Orientation.signs 106 0x8640649886a78496a6b58675876560a4869487a385a380a3a6535362b6526052653285b164b140b1b0a1b251a0515031b6215021a8b084b084a021303210b2a581a5637561a4b05485a380a38173a253215353626152a632653264b140b1b0a1b671a0515031a8b021303210a6b5637561b4b054b7a387a380a321535362b6526152653264b140b1b0a1b671b251a0515031a8b021303210b3a56375b054b7a32153536261526532503121303210b3a563755362653240b1b4a1b0a15341213063203210b1a521a5b052605254a143a150a1a051) = box19788_1_gram9_run96 :=
  run_from_eq row19788Orientation.signs 32 74 0x8640649886a78496a6b58675876560a4869487a385a380a3a6535362b6526052653285b164b140b1b0a1b251a0515031b6215021a8b084b084a021303210b2a581a5637561a4b05485a380a38173a253215353626152a632653264b140b1b0a1b671a0515031a8b021303210a6b5637561b4b054b7a387a380a321535362b6526152653264b140b1b0a1b671b251a0515031a8b021303210b3a56375b054b7a32153536261526532503121303210b3a563755362653240b1b4a1b0a15341213063203210b1a521a5b052605254a143a150a1a051 box19788_1_gram9_run0_eq (run_from_eq row19788Orientation.signs 32 42 0x8640649886a78496a6b58675876560a4869487a385a380a3a6535362b6526052653285b164b140b1b0a1b251a0515031b6215021a8b084b084a021303210b2a581a5637561a4b05485a380a38173a253215353626152a632653264b140b1b0a1b671a0515031a8b021303210a6b5637561b4b054b7a387a380a321535362b6526152653264b140b1b0a1b671b251a0515031a8b0 box19788_1_gram9_run32_eq (run_from_eq row19788Orientation.signs 32 10 0x8640649886a78496a6b58675876560a4869487a385a380a3a6535362b6526052653285b164b140b1b0a1b251a0515031b6215021a8b084b084a021303210b2a581a5637561a4b05485a380a38173a25321535362 box19788_1_gram9_run64_eq (box19788_1_gram9_run96_eq)))

def box19788_1_gram9 : Tree 12 := .close 106 0x8640649886a78496a6b58675876560a4869487a385a380a3a6535362b6526052653285b164b140b1b0a1b251a0515031b6215021a8b084b084a021303210b2a581a5637561a4b05485a380a38173a253215353626152a632653264b140b1b0a1b671a0515031a8b021303210a6b5637561b4b054b7a387a380a321535362b6526152653264b140b1b0a1b671b251a0515031a8b021303210b3a56375b054b7a32153536261526532503121303210b3a563755362653240b1b4a1b0a15341213063203210b1a521a5b052605254a143a150a1a051
private theorem box19788_1_gram9_checked : box19788_1_gram9.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box19788_1_gram9_run (by decide +kernel)

private def box19788_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram8_right.bind (run row19788Orientation.signs 32 0x6480846086406498849660a4869480a386526052a632653285b164b140b1b671b051a051503184b084a06120b4a581a5637561b4b05485a382a381a380a321535362b6526532603264b154b140b1b7a1b4a1b0a1b6715341a8b032a063206120b1a56375b054605240b1b7a1b4a154a153a143a1b0a150a1a051a031))).map Grid.toRows)
private def box19788_1_gram10_run0 : Option (Grid 12) := box19788_1_gram10_run0Rows.map Grid.ofRows
private theorem box19788_1_gram10_run0_eq : (box19788_1_gram8_right.bind (run row19788Orientation.signs 32 0x6480846086406498849660a4869480a386526052a632653285b164b140b1b671b051a051503184b084a06120b4a581a5637561b4b05485a382a381a380a321535362b6526532603264b154b140b1b7a1b4a1b0a1b6715341a8b032a063206120b1a56375b054605240b1b7a1b4a154a153a143a1b0a150a1a051a031)) = box19788_1_gram10_run0 := by decide +kernel

private def box19788_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram10_run0.bind (run row19788Orientation.signs 30 0x6480846086406498849660a4869480a386526052a632653285b164b140b1b671b051a051503184b084a06120b4a581a5637561b4b05485a382a381a3))).map Grid.toRows)
private def box19788_1_gram10_run32 : Option (Grid 12) := box19788_1_gram10_run32Rows.map Grid.ofRows
private theorem box19788_1_gram10_run32_eq : (box19788_1_gram10_run0.bind (run row19788Orientation.signs 30 0x6480846086406498849660a4869480a386526052a632653285b164b140b1b671b051a051503184b084a06120b4a581a5637561b4b05485a382a381a3)) = box19788_1_gram10_run32 := by decide +kernel

private theorem box19788_1_gram10_run : box19788_1_gram8_right.bind (run row19788Orientation.signs 62 0x6480846086406498849660a4869480a386526052a632653285b164b140b1b671b051a051503184b084a06120b4a581a5637561b4b05485a382a381a380a321535362b6526532603264b154b140b1b7a1b4a1b0a1b6715341a8b032a063206120b1a56375b054605240b1b7a1b4a154a153a143a1b0a150a1a051a031) = box19788_1_gram10_run32 :=
  run_from_eq row19788Orientation.signs 32 30 0x6480846086406498849660a4869480a386526052a632653285b164b140b1b671b051a051503184b084a06120b4a581a5637561b4b05485a382a381a380a321535362b6526532603264b154b140b1b7a1b4a1b0a1b6715341a8b032a063206120b1a56375b054605240b1b7a1b4a154a153a143a1b0a150a1a051a031 box19788_1_gram10_run0_eq (box19788_1_gram10_run32_eq)

def box19788_1_gram10 : Tree 12 := .close 62 0x6480846086406498849660a4869480a386526052a632653285b164b140b1b671b051a051503184b084a06120b4a581a5637561b4b05485a382a381a380a321535362b6526532603264b154b140b1b7a1b4a1b0a1b6715341a8b032a063206120b1a56375b054605240b1b7a1b4a154a153a143a1b0a150a1a051a031
private theorem box19788_1_gram10_checked : box19788_1_gram10.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box19788_1_gram10_run (by decide +kernel)

def box19788_1_gram8 : Tree 12 := .split 11 0x65326320b0526052502121302153603232a0a840a073 1 10 (141841179735268) box19788_1_gram9 box19788_1_gram10
private theorem box19788_1_gram8_checked : box19788_1_gram8.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box19788_1_gram8_run box19788_1_gram8_left_eq box19788_1_gram8_right_eq box19788_1_gram9_checked box19788_1_gram10_checked

def box19788_1_gram6 : Tree 12 := .split 5 0x84b0b052b251b1a5a051 3 10 (-82078449674108) box19788_1_gram7 box19788_1_gram8
private theorem box19788_1_gram6_checked : box19788_1_gram6.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box19788_1_gram6_run box19788_1_gram6_left_eq box19788_1_gram6_right_eq box19788_1_gram7_checked box19788_1_gram8_checked

private def box19788_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram5_right.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_1_gram11_run0 : Option (Grid 12) := box19788_1_gram11_run0Rows.map Grid.ofRows
private theorem box19788_1_gram11_run0_eq : (box19788_1_gram5_right.bind (run row19788Orientation.signs 1 0xa031)) = box19788_1_gram11_run0 := by decide +kernel

private theorem box19788_1_gram11_run : box19788_1_gram5_right.bind (run row19788Orientation.signs 1 0xa031) = box19788_1_gram11_run0 :=
  box19788_1_gram11_run0_eq

def box19788_1_gram11 : Tree 12 := .close 1 0xa031
private theorem box19788_1_gram11_checked : box19788_1_gram11.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box19788_1_gram11_run (by decide +kernel)

def box19788_1_gram5 : Tree 12 := .split 0 0x0 1 10 (155710351301681) box19788_1_gram6 box19788_1_gram11
private theorem box19788_1_gram5_checked : box19788_1_gram5.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box19788_1_gram5_run box19788_1_gram5_left_eq box19788_1_gram5_right_eq box19788_1_gram6_checked box19788_1_gram11_checked

private theorem box19788_1_gram12_run : box19788_1_gram4_right.bind (run row19788Orientation.signs 0 0x0) = box19788_1_gram4_right :=
  run_from_zero row19788Orientation.signs 0 box19788_1_gram4_right

private def box19788_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram4_right 0 0 1 10 (166249381560617) false).map Grid.toRows)
private def box19788_1_gram12_left : Option (Grid 12) := box19788_1_gram12_leftRows.map Grid.ofRows
private theorem box19788_1_gram12_left_eq : splitChild? row19788Orientation.signs box19788_1_gram4_right 0 0 1 10 (166249381560617) false = box19788_1_gram12_left := by decide +kernel

private def box19788_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram4_right 0 0 1 10 (166249381560617) true).map Grid.toRows)
private def box19788_1_gram12_right : Option (Grid 12) := box19788_1_gram12_rightRows.map Grid.ofRows
private theorem box19788_1_gram12_right_eq : splitChild? row19788Orientation.signs box19788_1_gram4_right 0 0 1 10 (166249381560617) true = box19788_1_gram12_right := by decide +kernel

private def box19788_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram12_left.bind (run row19788Orientation.signs 5 0x54b1b1a591a454a1a051))).map Grid.toRows)
private def box19788_1_gram13_run0 : Option (Grid 12) := box19788_1_gram13_run0Rows.map Grid.ofRows
private theorem box19788_1_gram13_run0_eq : (box19788_1_gram12_left.bind (run row19788Orientation.signs 5 0x54b1b1a591a454a1a051)) = box19788_1_gram13_run0 := by decide +kernel

private theorem box19788_1_gram13_run : box19788_1_gram12_left.bind (run row19788Orientation.signs 5 0x54b1b1a591a454a1a051) = box19788_1_gram13_run0 :=
  box19788_1_gram13_run0_eq

private def box19788_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram13_run0 0 0 3 10 (-37146639377796) false).map Grid.toRows)
private def box19788_1_gram13_left : Option (Grid 12) := box19788_1_gram13_leftRows.map Grid.ofRows
private theorem box19788_1_gram13_left_eq : splitChild? row19788Orientation.signs box19788_1_gram13_run0 0 0 3 10 (-37146639377796) false = box19788_1_gram13_left := by decide +kernel

private def box19788_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram13_run0 0 0 3 10 (-37146639377796) true).map Grid.toRows)
private def box19788_1_gram13_right : Option (Grid 12) := box19788_1_gram13_rightRows.map Grid.ofRows
private theorem box19788_1_gram13_right_eq : splitChild? row19788Orientation.signs box19788_1_gram13_run0 0 0 3 10 (-37146639377796) true = box19788_1_gram13_right := by decide +kernel

private def box19788_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram13_left.bind (run row19788Orientation.signs 32 0xb6a763756152a632653263756532637561b4653264b1b6a76375a6326532637565326375b6526532b25121306375a25365326375653263756532632060524051502132a02130b7a3a253215332a0b3a5a073a253))).map Grid.toRows)
private def box19788_1_gram14_run0 : Option (Grid 12) := box19788_1_gram14_run0Rows.map Grid.ofRows
private theorem box19788_1_gram14_run0_eq : (box19788_1_gram13_left.bind (run row19788Orientation.signs 32 0xb6a763756152a632653263756532637561b4653264b1b6a76375a6326532637565326375b6526532b25121306375a25365326375653263756532632060524051502132a02130b7a3a253215332a0b3a5a073a253)) = box19788_1_gram14_run0 := by decide +kernel

private def box19788_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram14_run0.bind (run row19788Orientation.signs 10 0xb6a763756152a632653263756532637561b46532))).map Grid.toRows)
private def box19788_1_gram14_run32 : Option (Grid 12) := box19788_1_gram14_run32Rows.map Grid.ofRows
private theorem box19788_1_gram14_run32_eq : (box19788_1_gram14_run0.bind (run row19788Orientation.signs 10 0xb6a763756152a632653263756532637561b46532)) = box19788_1_gram14_run32 := by decide +kernel

private theorem box19788_1_gram14_run : box19788_1_gram13_left.bind (run row19788Orientation.signs 42 0xb6a763756152a632653263756532637561b4653264b1b6a76375a6326532637565326375b6526532b25121306375a25365326375653263756532632060524051502132a02130b7a3a253215332a0b3a5a073a253) = box19788_1_gram14_run32 :=
  run_from_eq row19788Orientation.signs 32 10 0xb6a763756152a632653263756532637561b4653264b1b6a76375a6326532637565326375b6526532b25121306375a25365326375653263756532632060524051502132a02130b7a3a253215332a0b3a5a073a253 box19788_1_gram14_run0_eq (box19788_1_gram14_run32_eq)

private def box19788_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram14_run32 0 0 1 10 (147110694864736) false).map Grid.toRows)
private def box19788_1_gram14_left : Option (Grid 12) := box19788_1_gram14_leftRows.map Grid.ofRows
private theorem box19788_1_gram14_left_eq : splitChild? row19788Orientation.signs box19788_1_gram14_run32 0 0 1 10 (147110694864736) false = box19788_1_gram14_left := by decide +kernel

private def box19788_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram14_run32 0 0 1 10 (147110694864736) true).map Grid.toRows)
private def box19788_1_gram14_right : Option (Grid 12) := box19788_1_gram14_rightRows.map Grid.ofRows
private theorem box19788_1_gram14_right_eq : splitChild? row19788Orientation.signs box19788_1_gram14_run32 0 0 1 10 (147110694864736) true = box19788_1_gram14_right := by decide +kernel

private def box19788_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram14_left.bind (run row19788Orientation.signs 32 0x904393a243a29062605260514051503143215021a9402130321093b84296b3a561a492a3a253215353629062605264b192a1b96160514051903150212130321093b8b6a7a6b5b4a5b3a521a561a4b964a964a2535362b6526152a632653264b154b1b25121303210b4a5b1a521a561a464b1b4a154a1))).map Grid.toRows)
private def box19788_1_gram15_run0 : Option (Grid 12) := box19788_1_gram15_run0Rows.map Grid.ofRows
private theorem box19788_1_gram15_run0_eq : (box19788_1_gram14_left.bind (run row19788Orientation.signs 32 0x904393a243a29062605260514051503143215021a9402130321093b84296b3a561a492a3a253215353629062605264b192a1b96160514051903150212130321093b8b6a7a6b5b4a5b3a521a561a4b964a964a2535362b6526152a632653264b154b1b25121303210b4a5b1a521a561a464b1b4a154a1)) = box19788_1_gram15_run0 := by decide +kernel

private def box19788_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram15_run0.bind (run row19788Orientation.signs 27 0x904393a243a29062605260514051503143215021a9402130321093b84296b3a561a492a3a253215353629062605264b192a1b9616051))).map Grid.toRows)
private def box19788_1_gram15_run32 : Option (Grid 12) := box19788_1_gram15_run32Rows.map Grid.ofRows
private theorem box19788_1_gram15_run32_eq : (box19788_1_gram15_run0.bind (run row19788Orientation.signs 27 0x904393a243a29062605260514051503143215021a9402130321093b84296b3a561a492a3a253215353629062605264b192a1b9616051)) = box19788_1_gram15_run32 := by decide +kernel

private theorem box19788_1_gram15_run : box19788_1_gram14_left.bind (run row19788Orientation.signs 59 0x904393a243a29062605260514051503143215021a9402130321093b84296b3a561a492a3a253215353629062605264b192a1b96160514051903150212130321093b8b6a7a6b5b4a5b3a521a561a4b964a964a2535362b6526152a632653264b154b1b25121303210b4a5b1a521a561a464b1b4a154a1) = box19788_1_gram15_run32 :=
  run_from_eq row19788Orientation.signs 32 27 0x904393a243a29062605260514051503143215021a9402130321093b84296b3a561a492a3a253215353629062605264b192a1b96160514051903150212130321093b8b6a7a6b5b4a5b3a521a561a4b964a964a2535362b6526152a632653264b154b1b25121303210b4a5b1a521a561a464b1b4a154a1 box19788_1_gram15_run0_eq (box19788_1_gram15_run32_eq)

def box19788_1_gram15 : Tree 12 := .close 59 0x904393a243a29062605260514051503143215021a9402130321093b84296b3a561a492a3a253215353629062605264b192a1b96160514051903150212130321093b8b6a7a6b5b4a5b3a521a561a4b964a964a2535362b6526152a632653264b154b1b25121303210b4a5b1a521a561a464b1b4a154a1
private theorem box19788_1_gram15_checked : box19788_1_gram15.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box19788_1_gram15_run (by decide +kernel)

private def box19788_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram14_right.bind (run row19788Orientation.signs 32 0x1093936290626052604264b142a19261b651605150314031432150212130321093b8b6a742962196b3a5637561b491a492a3a2535362b6526152a932a632653264b1b9614351b25132a0213093b8b6a7b4a5b3a5637561b4a964b7a3a2535362b6526152a632653264b154b1b961b251b341534143a032a0b6a7b4a5b1a5637561b491a4a9646152a632653264b1b4a154a143a1a051a031))).map Grid.toRows)
private def box19788_1_gram16_run0 : Option (Grid 12) := box19788_1_gram16_run0Rows.map Grid.ofRows
private theorem box19788_1_gram16_run0_eq : (box19788_1_gram14_right.bind (run row19788Orientation.signs 32 0x1093936290626052604264b142a19261b651605150314031432150212130321093b8b6a742962196b3a5637561b491a492a3a2535362b6526152a932a632653264b1b9614351b25132a0213093b8b6a7b4a5b3a5637561b4a964b7a3a2535362b6526152a632653264b154b1b961b251b341534143a032a0b6a7b4a5b1a5637561b491a4a9646152a632653264b1b4a154a143a1a051a031)) = box19788_1_gram16_run0 := by decide +kernel

private def box19788_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram16_run0.bind (run row19788Orientation.signs 32 0x1093936290626052604264b142a19261b651605150314031432150212130321093b8b6a742962196b3a5637561b491a492a3a2535362b6526152a932a632653264b1b9614351b25132a0213093b8b6a7b4a5b3a5637561b4))).map Grid.toRows)
private def box19788_1_gram16_run32 : Option (Grid 12) := box19788_1_gram16_run32Rows.map Grid.ofRows
private theorem box19788_1_gram16_run32_eq : (box19788_1_gram16_run0.bind (run row19788Orientation.signs 32 0x1093936290626052604264b142a19261b651605150314031432150212130321093b8b6a742962196b3a5637561b491a492a3a2535362b6526152a932a632653264b1b9614351b25132a0213093b8b6a7b4a5b3a5637561b4)) = box19788_1_gram16_run32 := by decide +kernel

private def box19788_1_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram16_run32.bind (run row19788Orientation.signs 12 0x1093936290626052604264b142a19261b651605150314031))).map Grid.toRows)
private def box19788_1_gram16_run64 : Option (Grid 12) := box19788_1_gram16_run64Rows.map Grid.ofRows
private theorem box19788_1_gram16_run64_eq : (box19788_1_gram16_run32.bind (run row19788Orientation.signs 12 0x1093936290626052604264b142a19261b651605150314031)) = box19788_1_gram16_run64 := by decide +kernel

private theorem box19788_1_gram16_run : box19788_1_gram14_right.bind (run row19788Orientation.signs 76 0x1093936290626052604264b142a19261b651605150314031432150212130321093b8b6a742962196b3a5637561b491a492a3a2535362b6526152a932a632653264b1b9614351b25132a0213093b8b6a7b4a5b3a5637561b4a964b7a3a2535362b6526152a632653264b154b1b961b251b341534143a032a0b6a7b4a5b1a5637561b491a4a9646152a632653264b1b4a154a143a1a051a031) = box19788_1_gram16_run64 :=
  run_from_eq row19788Orientation.signs 32 44 0x1093936290626052604264b142a19261b651605150314031432150212130321093b8b6a742962196b3a5637561b491a492a3a2535362b6526152a932a632653264b1b9614351b25132a0213093b8b6a7b4a5b3a5637561b4a964b7a3a2535362b6526152a632653264b154b1b961b251b341534143a032a0b6a7b4a5b1a5637561b491a4a9646152a632653264b1b4a154a143a1a051a031 box19788_1_gram16_run0_eq (run_from_eq row19788Orientation.signs 32 12 0x1093936290626052604264b142a19261b651605150314031432150212130321093b8b6a742962196b3a5637561b491a492a3a2535362b6526152a932a632653264b1b9614351b25132a0213093b8b6a7b4a5b3a5637561b4 box19788_1_gram16_run32_eq (box19788_1_gram16_run64_eq))

def box19788_1_gram16 : Tree 12 := .close 76 0x1093936290626052604264b142a19261b651605150314031432150212130321093b8b6a742962196b3a5637561b491a492a3a2535362b6526152a932a632653264b1b9614351b25132a0213093b8b6a7b4a5b3a5637561b4a964b7a3a2535362b6526152a632653264b154b1b961b251b341534143a032a0b6a7b4a5b1a5637561b491a4a9646152a632653264b1b4a154a143a1a051a031
private theorem box19788_1_gram16_checked : box19788_1_gram16.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box19788_1_gram16_run (by decide +kernel)

def box19788_1_gram14 : Tree 12 := .split 42 0xb6a763756152a632653263756532637561b4653264b1b6a76375a6326532637565326375b6526532b25121306375a25365326375653263756532632060524051502132a02130b7a3a253215332a0b3a5a073a253 1 10 (147110694864736) box19788_1_gram15 box19788_1_gram16
private theorem box19788_1_gram14_checked : box19788_1_gram14.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box19788_1_gram14_run box19788_1_gram14_left_eq box19788_1_gram14_right_eq box19788_1_gram15_checked box19788_1_gram16_checked

private def box19788_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram13_right.bind (run row19788Orientation.signs 32 0x206160516531503150212130612032106375617575a37153215353626052653260b1b67132a0213063206120321021a5637561b460b4b7a375a3a253b652b052605264b1b671b251b051a05140515031213061203210b3a753a7b7a5b3a5b2a521a56175b7a375a3a253))).map Grid.toRows)
private def box19788_1_gram17_run0 : Option (Grid 12) := box19788_1_gram17_run0Rows.map Grid.ofRows
private theorem box19788_1_gram17_run0_eq : (box19788_1_gram13_right.bind (run row19788Orientation.signs 32 0x206160516531503150212130612032106375617575a37153215353626052653260b1b67132a0213063206120321021a5637561b460b4b7a375a3a253b652b052605264b1b671b251b051a05140515031213061203210b3a753a7b7a5b3a5b2a521a56175b7a375a3a253)) = box19788_1_gram17_run0 := by decide +kernel

private def box19788_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram17_run0.bind (run row19788Orientation.signs 21 0x206160516531503150212130612032106375617575a37153215353626052653260b1b67132a021306320))).map Grid.toRows)
private def box19788_1_gram17_run32 : Option (Grid 12) := box19788_1_gram17_run32Rows.map Grid.ofRows
private theorem box19788_1_gram17_run32_eq : (box19788_1_gram17_run0.bind (run row19788Orientation.signs 21 0x206160516531503150212130612032106375617575a37153215353626052653260b1b67132a021306320)) = box19788_1_gram17_run32 := by decide +kernel

private theorem box19788_1_gram17_run : box19788_1_gram13_right.bind (run row19788Orientation.signs 53 0x206160516531503150212130612032106375617575a37153215353626052653260b1b67132a0213063206120321021a5637561b460b4b7a375a3a253b652b052605264b1b671b251b051a05140515031213061203210b3a753a7b7a5b3a5b2a521a56175b7a375a3a253) = box19788_1_gram17_run32 :=
  run_from_eq row19788Orientation.signs 32 21 0x206160516531503150212130612032106375617575a37153215353626052653260b1b67132a0213063206120321021a5637561b460b4b7a375a3a253b652b052605264b1b671b251b051a05140515031213061203210b3a753a7b7a5b3a5b2a521a56175b7a375a3a253 box19788_1_gram17_run0_eq (box19788_1_gram17_run32_eq)

def box19788_1_gram17 : Tree 12 := .close 53 0x206160516531503150212130612032106375617575a37153215353626052653260b1b67132a0213063206120321021a5637561b460b4b7a375a3a253b652b052605264b1b671b251b051a05140515031213061203210b3a753a7b7a5b3a5b2a521a56175b7a375a3a253
private theorem box19788_1_gram17_checked : box19788_1_gram17.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box19788_1_gram17_run (by decide +kernel)

def box19788_1_gram13 : Tree 12 := .split 5 0x54b1b1a591a454a1a051 3 10 (-37146639377796) box19788_1_gram14 box19788_1_gram17
private theorem box19788_1_gram13_checked : box19788_1_gram13.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box19788_1_gram13_run box19788_1_gram13_left_eq box19788_1_gram13_right_eq box19788_1_gram14_checked box19788_1_gram17_checked

private theorem box19788_1_gram18_run : box19788_1_gram12_right.bind (run row19788Orientation.signs 0 0x0) = box19788_1_gram12_right :=
  run_from_zero row19788Orientation.signs 0 box19788_1_gram12_right

private def box19788_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram12_right 0 0 3 10 (-37146639377796) false).map Grid.toRows)
private def box19788_1_gram18_left : Option (Grid 12) := box19788_1_gram18_leftRows.map Grid.ofRows
private theorem box19788_1_gram18_left_eq : splitChild? row19788Orientation.signs box19788_1_gram12_right 0 0 3 10 (-37146639377796) false = box19788_1_gram18_left := by decide +kernel

private def box19788_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_1_gram12_right 0 0 3 10 (-37146639377796) true).map Grid.toRows)
private def box19788_1_gram18_right : Option (Grid 12) := box19788_1_gram18_rightRows.map Grid.ofRows
private theorem box19788_1_gram18_right_eq : splitChild? row19788Orientation.signs box19788_1_gram12_right 0 0 3 10 (-37146639377796) true = box19788_1_gram18_right := by decide +kernel

private def box19788_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram18_left.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_1_gram19_run0 : Option (Grid 12) := box19788_1_gram19_run0Rows.map Grid.ofRows
private theorem box19788_1_gram19_run0_eq : (box19788_1_gram18_left.bind (run row19788Orientation.signs 1 0xa031)) = box19788_1_gram19_run0 := by decide +kernel

private theorem box19788_1_gram19_run : box19788_1_gram18_left.bind (run row19788Orientation.signs 1 0xa031) = box19788_1_gram19_run0 :=
  box19788_1_gram19_run0_eq

def box19788_1_gram19 : Tree 12 := .close 1 0xa031
private theorem box19788_1_gram19_checked : box19788_1_gram19.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box19788_1_gram19_run (by decide +kernel)

private def box19788_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_1_gram18_right.bind (run row19788Orientation.signs 18 0x5362321021535362321021535362653232a063203210637575a3a2532153a051503153a7))).map Grid.toRows)
private def box19788_1_gram20_run0 : Option (Grid 12) := box19788_1_gram20_run0Rows.map Grid.ofRows
private theorem box19788_1_gram20_run0_eq : (box19788_1_gram18_right.bind (run row19788Orientation.signs 18 0x5362321021535362321021535362653232a063203210637575a3a2532153a051503153a7)) = box19788_1_gram20_run0 := by decide +kernel

private theorem box19788_1_gram20_run : box19788_1_gram18_right.bind (run row19788Orientation.signs 18 0x5362321021535362321021535362653232a063203210637575a3a2532153a051503153a7) = box19788_1_gram20_run0 :=
  box19788_1_gram20_run0_eq

def box19788_1_gram20 : Tree 12 := .close 18 0x5362321021535362321021535362653232a063203210637575a3a2532153a051503153a7
private theorem box19788_1_gram20_checked : box19788_1_gram20.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box19788_1_gram20_run (by decide +kernel)

def box19788_1_gram18 : Tree 12 := .split 0 0x0 3 10 (-37146639377796) box19788_1_gram19 box19788_1_gram20
private theorem box19788_1_gram18_checked : box19788_1_gram18.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box19788_1_gram18_run box19788_1_gram18_left_eq box19788_1_gram18_right_eq box19788_1_gram19_checked box19788_1_gram20_checked

def box19788_1_gram12 : Tree 12 := .split 0 0x0 1 10 (166249381560617) box19788_1_gram13 box19788_1_gram18
private theorem box19788_1_gram12_checked : box19788_1_gram12.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box19788_1_gram12_run box19788_1_gram12_left_eq box19788_1_gram12_right_eq box19788_1_gram13_checked box19788_1_gram18_checked

def box19788_1_gram4 : Tree 12 := .split 0 0x0 3 10 (-59612544525952) box19788_1_gram5 box19788_1_gram12
private theorem box19788_1_gram4_checked : box19788_1_gram4.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box19788_1_gram4_run box19788_1_gram4_left_eq box19788_1_gram4_right_eq box19788_1_gram5_checked box19788_1_gram12_checked

def box19788_1_gram2 : Tree 12 := .split 4 0x3210823021303210 1 10 (127972008168855) box19788_1_gram3 box19788_1_gram4
private theorem box19788_1_gram2_checked : box19788_1_gram2.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box19788_1_gram2_run box19788_1_gram2_left_eq box19788_1_gram2_right_eq box19788_1_gram3_checked box19788_1_gram4_checked

def box19788_1_gram0 : Tree 12 := .split 20 0x65716120215360526032502121303210215321303210215370515021213032106375617521303210 3 10 (-104544354822263) box19788_1_gram1 box19788_1_gram2
private theorem box19788_1_gram0_checked : box19788_1_gram0.checkToFrom row19788Orientation.signs (fun _ => false) box19788_1_start = true :=
  Tree.checkToFrom_split_eq box19788_1_gram0_run box19788_1_gram0_left_eq box19788_1_gram0_right_eq box19788_1_gram1_checked box19788_1_gram2_checked

def box19788_1 : CoherenceTree 12 := .box box19788_1_gram0

theorem box19788_1_checked : box19788_1.withAngles row19788Pattern row19788Orientation.signs row19788Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19788Pattern) (s := row19788Orientation.signs) (cuts := row19788Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box19788_1_gram0)
    box19788_1_start_eq box19788_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
