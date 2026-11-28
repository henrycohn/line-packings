module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30378 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30378_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30378Pattern row30378Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box30378_3_start : Option (Grid 12) := box30378_3_startRows.map Grid.ofRows
private theorem box30378_3_start_eq : (some (angleStart row30378Pattern row30378Cuts (204896190859312, 205265626766245))) = box30378_3_start := by decide +kernel

private def box30378_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_start.bind (run row30378Orientation.signs 13 0xb7a9a9b7b7a9a9b7b7a9a9b775b9b7a9a697b286b395a9746082))).map Grid.toRows)
private def box30378_3_gram0_run0 : Option (Grid 12) := box30378_3_gram0_run0Rows.map Grid.ofRows
private theorem box30378_3_gram0_run0_eq : (box30378_3_start.bind (run row30378Orientation.signs 13 0xb7a9a9b7b7a9a9b7b7a9a9b775b9b7a9a697b286b395a9746082)) = box30378_3_gram0_run0 := by decide +kernel

private theorem box30378_3_gram0_run : box30378_3_start.bind (run row30378Orientation.signs 13 0xb7a9a9b7b7a9a9b7b7a9a9b775b9b7a9a697b286b395a9746082) = box30378_3_gram0_run0 :=
  box30378_3_gram0_run0_eq

private def box30378_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram0_run0 0 0 7 8 (118065963377714) false).map Grid.toRows)
private def box30378_3_gram0_left : Option (Grid 12) := box30378_3_gram0_leftRows.map Grid.ofRows
private theorem box30378_3_gram0_left_eq : splitChild? row30378Orientation.signs box30378_3_gram0_run0 0 0 7 8 (118065963377714) false = box30378_3_gram0_left := by decide +kernel

private def box30378_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram0_run0 0 0 7 8 (118065963377714) true).map Grid.toRows)
private def box30378_3_gram0_right : Option (Grid 12) := box30378_3_gram0_rightRows.map Grid.ofRows
private theorem box30378_3_gram0_right_eq : splitChild? row30378Orientation.signs box30378_3_gram0_run0 0 0 7 8 (118065963377714) true = box30378_3_gram0_right := by decide +kernel

private def box30378_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram0_left.bind (run row30378Orientation.signs 19 0x756292b6b2768762728682767280706396ba63a7a680a073a387708687627280726070869873))).map Grid.toRows)
private def box30378_3_gram1_run0 : Option (Grid 12) := box30378_3_gram1_run0Rows.map Grid.ofRows
private theorem box30378_3_gram1_run0_eq : (box30378_3_gram0_left.bind (run row30378Orientation.signs 19 0x756292b6b2768762728682767280706396ba63a7a680a073a387708687627280726070869873)) = box30378_3_gram1_run0 := by decide +kernel

private theorem box30378_3_gram1_run : box30378_3_gram0_left.bind (run row30378Orientation.signs 19 0x756292b6b2768762728682767280706396ba63a7a680a073a387708687627280726070869873) = box30378_3_gram1_run0 :=
  box30378_3_gram1_run0_eq

private def box30378_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram1_run0 0 0 7 11 (65910596293556) false).map Grid.toRows)
private def box30378_3_gram1_left : Option (Grid 12) := box30378_3_gram1_leftRows.map Grid.ofRows
private theorem box30378_3_gram1_left_eq : splitChild? row30378Orientation.signs box30378_3_gram1_run0 0 0 7 11 (65910596293556) false = box30378_3_gram1_left := by decide +kernel

private def box30378_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram1_run0 0 0 7 11 (65910596293556) true).map Grid.toRows)
private def box30378_3_gram1_right : Option (Grid 12) := box30378_3_gram1_rightRows.map Grid.ofRows
private theorem box30378_3_gram1_right_eq : splitChild? row30378Orientation.signs box30378_3_gram1_run0 0 0 7 11 (65910596293556) true = box30378_3_gram1_right := by decide +kernel

private def box30378_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram1_left.bind (run row30378Orientation.signs 10 0x92867562908665b275b892b8759898b796b7b276))).map Grid.toRows)
private def box30378_3_gram2_run0 : Option (Grid 12) := box30378_3_gram2_run0Rows.map Grid.ofRows
private theorem box30378_3_gram2_run0_eq : (box30378_3_gram1_left.bind (run row30378Orientation.signs 10 0x92867562908665b275b892b8759898b796b7b276)) = box30378_3_gram2_run0 := by decide +kernel

private theorem box30378_3_gram2_run : box30378_3_gram1_left.bind (run row30378Orientation.signs 10 0x92867562908665b275b892b8759898b796b7b276) = box30378_3_gram2_run0 :=
  box30378_3_gram2_run0_eq

private def box30378_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram2_run0 0 0 7 11 (41369430725099) false).map Grid.toRows)
private def box30378_3_gram2_left : Option (Grid 12) := box30378_3_gram2_leftRows.map Grid.ofRows
private theorem box30378_3_gram2_left_eq : splitChild? row30378Orientation.signs box30378_3_gram2_run0 0 0 7 11 (41369430725099) false = box30378_3_gram2_left := by decide +kernel

private def box30378_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram2_run0 0 0 7 11 (41369430725099) true).map Grid.toRows)
private def box30378_3_gram2_right : Option (Grid 12) := box30378_3_gram2_rightRows.map Grid.ofRows
private theorem box30378_3_gram2_right_eq : splitChild? row30378Orientation.signs box30378_3_gram2_run0 0 0 7 11 (41369430725099) true = box30378_3_gram2_right := by decide +kernel

private def box30378_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram2_left.bind (run row30378Orientation.signs 13 0x97529280923075b832b898b795b7b3a7b387a387b27687b5b375))).map Grid.toRows)
private def box30378_3_gram3_run0 : Option (Grid 12) := box30378_3_gram3_run0Rows.map Grid.ofRows
private theorem box30378_3_gram3_run0_eq : (box30378_3_gram2_left.bind (run row30378Orientation.signs 13 0x97529280923075b832b898b795b7b3a7b387a387b27687b5b375)) = box30378_3_gram3_run0 := by decide +kernel

private theorem box30378_3_gram3_run : box30378_3_gram2_left.bind (run row30378Orientation.signs 13 0x97529280923075b832b898b795b7b3a7b387a387b27687b5b375) = box30378_3_gram3_run0 :=
  box30378_3_gram3_run0_eq

def box30378_3_gram3 : Tree 12 := .close 13 0x97529280923075b832b898b795b7b3a7b387a387b27687b5b375
private theorem box30378_3_gram3_checked : box30378_3_gram3.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box30378_3_gram3_run (by decide +kernel)

private def box30378_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram2_right.bind (run row30378Orientation.signs 4 0x628782b672b6b276))).map Grid.toRows)
private def box30378_3_gram4_run0 : Option (Grid 12) := box30378_3_gram4_run0Rows.map Grid.ofRows
private theorem box30378_3_gram4_run0_eq : (box30378_3_gram2_right.bind (run row30378Orientation.signs 4 0x628782b672b6b276)) = box30378_3_gram4_run0 := by decide +kernel

private theorem box30378_3_gram4_run : box30378_3_gram2_right.bind (run row30378Orientation.signs 4 0x628782b672b6b276) = box30378_3_gram4_run0 :=
  box30378_3_gram4_run0_eq

def box30378_3_gram4 : Tree 12 := .close 4 0x628782b672b6b276
private theorem box30378_3_gram4_checked : box30378_3_gram4.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box30378_3_gram4_run (by decide +kernel)

def box30378_3_gram2 : Tree 12 := .split 10 0x92867562908665b275b892b8759898b796b7b276 7 11 (41369430725099) box30378_3_gram3 box30378_3_gram4
private theorem box30378_3_gram2_checked : box30378_3_gram2.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box30378_3_gram2_run box30378_3_gram2_left_eq box30378_3_gram2_right_eq box30378_3_gram3_checked box30378_3_gram4_checked

private def box30378_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram1_right.bind (run row30378Orientation.signs 2 0x52b6b276))).map Grid.toRows)
private def box30378_3_gram5_run0 : Option (Grid 12) := box30378_3_gram5_run0Rows.map Grid.ofRows
private theorem box30378_3_gram5_run0_eq : (box30378_3_gram1_right.bind (run row30378Orientation.signs 2 0x52b6b276)) = box30378_3_gram5_run0 := by decide +kernel

private theorem box30378_3_gram5_run : box30378_3_gram1_right.bind (run row30378Orientation.signs 2 0x52b6b276) = box30378_3_gram5_run0 :=
  box30378_3_gram5_run0_eq

def box30378_3_gram5 : Tree 12 := .close 2 0x52b6b276
private theorem box30378_3_gram5_checked : box30378_3_gram5.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box30378_3_gram5_run (by decide +kernel)

def box30378_3_gram1 : Tree 12 := .split 19 0x756292b6b2768762728682767280706396ba63a7a680a073a387708687627280726070869873 7 11 (65910596293556) box30378_3_gram2 box30378_3_gram5
private theorem box30378_3_gram1_checked : box30378_3_gram1.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30378_3_gram1_run box30378_3_gram1_left_eq box30378_3_gram1_right_eq box30378_3_gram2_checked box30378_3_gram5_checked

private theorem box30378_3_gram6_run : box30378_3_gram0_right.bind (run row30378Orientation.signs 0 0x0) = box30378_3_gram0_right :=
  run_from_zero row30378Orientation.signs 0 box30378_3_gram0_right

private def box30378_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram0_right 0 0 7 11 (67663346757093) false).map Grid.toRows)
private def box30378_3_gram6_left : Option (Grid 12) := box30378_3_gram6_leftRows.map Grid.ofRows
private theorem box30378_3_gram6_left_eq : splitChild? row30378Orientation.signs box30378_3_gram0_right 0 0 7 11 (67663346757093) false = box30378_3_gram6_left := by decide +kernel

private def box30378_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram0_right 0 0 7 11 (67663346757093) true).map Grid.toRows)
private def box30378_3_gram6_right : Option (Grid 12) := box30378_3_gram6_rightRows.map Grid.ofRows
private theorem box30378_3_gram6_right_eq : splitChild? row30378Orientation.signs box30378_3_gram0_right 0 0 7 11 (67663346757093) true = box30378_3_gram6_right := by decide +kernel

private theorem box30378_3_gram7_run : box30378_3_gram6_left.bind (run row30378Orientation.signs 0 0x0) = box30378_3_gram6_left :=
  run_from_zero row30378Orientation.signs 0 box30378_3_gram6_left

private def box30378_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram6_left 0 0 7 8 (161665795071979) false).map Grid.toRows)
private def box30378_3_gram7_left : Option (Grid 12) := box30378_3_gram7_leftRows.map Grid.ofRows
private theorem box30378_3_gram7_left_eq : splitChild? row30378Orientation.signs box30378_3_gram6_left 0 0 7 8 (161665795071979) false = box30378_3_gram7_left := by decide +kernel

private def box30378_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram6_left 0 0 7 8 (161665795071979) true).map Grid.toRows)
private def box30378_3_gram7_right : Option (Grid 12) := box30378_3_gram7_rightRows.map Grid.ofRows
private theorem box30378_3_gram7_right_eq : splitChild? row30378Orientation.signs box30378_3_gram6_left 0 0 7 8 (161665795071979) true = box30378_3_gram7_right := by decide +kernel

private def box30378_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram7_left.bind (run row30378Orientation.signs 2 0xa3877083))).map Grid.toRows)
private def box30378_3_gram8_run0 : Option (Grid 12) := box30378_3_gram8_run0Rows.map Grid.ofRows
private theorem box30378_3_gram8_run0_eq : (box30378_3_gram7_left.bind (run row30378Orientation.signs 2 0xa3877083)) = box30378_3_gram8_run0 := by decide +kernel

private theorem box30378_3_gram8_run : box30378_3_gram7_left.bind (run row30378Orientation.signs 2 0xa3877083) = box30378_3_gram8_run0 :=
  box30378_3_gram8_run0_eq

private def box30378_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram8_run0 0 0 7 11 (42245805956867) false).map Grid.toRows)
private def box30378_3_gram8_left : Option (Grid 12) := box30378_3_gram8_leftRows.map Grid.ofRows
private theorem box30378_3_gram8_left_eq : splitChild? row30378Orientation.signs box30378_3_gram8_run0 0 0 7 11 (42245805956867) false = box30378_3_gram8_left := by decide +kernel

private def box30378_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram8_run0 0 0 7 11 (42245805956867) true).map Grid.toRows)
private def box30378_3_gram8_right : Option (Grid 12) := box30378_3_gram8_rightRows.map Grid.ofRows
private theorem box30378_3_gram8_right_eq : splitChild? row30378Orientation.signs box30378_3_gram8_run0 0 0 7 11 (42245805956867) true = box30378_3_gram8_right := by decide +kernel

private def box30378_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram8_left.bind (run row30378Orientation.signs 1 0x96b7))).map Grid.toRows)
private def box30378_3_gram9_run0 : Option (Grid 12) := box30378_3_gram9_run0Rows.map Grid.ofRows
private theorem box30378_3_gram9_run0_eq : (box30378_3_gram8_left.bind (run row30378Orientation.signs 1 0x96b7)) = box30378_3_gram9_run0 := by decide +kernel

private theorem box30378_3_gram9_run : box30378_3_gram8_left.bind (run row30378Orientation.signs 1 0x96b7) = box30378_3_gram9_run0 :=
  box30378_3_gram9_run0_eq

private def box30378_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram9_run0 0 0 7 8 (139865879224846) false).map Grid.toRows)
private def box30378_3_gram9_left : Option (Grid 12) := box30378_3_gram9_leftRows.map Grid.ofRows
private theorem box30378_3_gram9_left_eq : splitChild? row30378Orientation.signs box30378_3_gram9_run0 0 0 7 8 (139865879224846) false = box30378_3_gram9_left := by decide +kernel

private def box30378_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram9_run0 0 0 7 8 (139865879224846) true).map Grid.toRows)
private def box30378_3_gram9_right : Option (Grid 12) := box30378_3_gram9_rightRows.map Grid.ofRows
private theorem box30378_3_gram9_right_eq : splitChild? row30378Orientation.signs box30378_3_gram9_run0 0 0 7 8 (139865879224846) true = box30378_3_gram9_right := by decide +kernel

private def box30378_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram9_left.bind (run row30378Orientation.signs 14 0xb0935093715353b8b38792b6908675b87598659898b7b3a7a3877083))).map Grid.toRows)
private def box30378_3_gram10_run0 : Option (Grid 12) := box30378_3_gram10_run0Rows.map Grid.ofRows
private theorem box30378_3_gram10_run0_eq : (box30378_3_gram9_left.bind (run row30378Orientation.signs 14 0xb0935093715353b8b38792b6908675b87598659898b7b3a7a3877083)) = box30378_3_gram10_run0 := by decide +kernel

private theorem box30378_3_gram10_run : box30378_3_gram9_left.bind (run row30378Orientation.signs 14 0xb0935093715353b8b38792b6908675b87598659898b7b3a7a3877083) = box30378_3_gram10_run0 :=
  box30378_3_gram10_run0_eq

private def box30378_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram10_run0 0 0 7 11 (29537035556754) false).map Grid.toRows)
private def box30378_3_gram10_left : Option (Grid 12) := box30378_3_gram10_leftRows.map Grid.ofRows
private theorem box30378_3_gram10_left_eq : splitChild? row30378Orientation.signs box30378_3_gram10_run0 0 0 7 11 (29537035556754) false = box30378_3_gram10_left := by decide +kernel

private def box30378_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram10_run0 0 0 7 11 (29537035556754) true).map Grid.toRows)
private def box30378_3_gram10_right : Option (Grid 12) := box30378_3_gram10_rightRows.map Grid.ofRows
private theorem box30378_3_gram10_right_eq : splitChild? row30378Orientation.signs box30378_3_gram10_run0 0 0 7 11 (29537035556754) true = box30378_3_gram10_right := by decide +kernel

private def box30378_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram10_left.bind (run row30378Orientation.signs 32 0x70527051502121b071ba75b821b7b27687b572959275b17550937063975375929752605271b0b2809280986021509230712070b850b896b795b7928632869086b07672b5b0935093978380737063985360529680b28071ba75b853b8709898b796b795b765b763b7b3a7ba87b387b076))).map Grid.toRows)
private def box30378_3_gram11_run0 : Option (Grid 12) := box30378_3_gram11_run0Rows.map Grid.ofRows
private theorem box30378_3_gram11_run0_eq : (box30378_3_gram10_left.bind (run row30378Orientation.signs 32 0x70527051502121b071ba75b821b7b27687b572959275b17550937063975375929752605271b0b2809280986021509230712070b850b896b795b7928632869086b07672b5b0935093978380737063985360529680b28071ba75b853b8709898b796b795b765b763b7b3a7ba87b387b076)) = box30378_3_gram11_run0 := by decide +kernel

private def box30378_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram11_run0.bind (run row30378Orientation.signs 24 0x70527051502121b071ba75b821b7b27687b572959275b17550937063975375929752605271b0b2809280986021509230))).map Grid.toRows)
private def box30378_3_gram11_run32 : Option (Grid 12) := box30378_3_gram11_run32Rows.map Grid.ofRows
private theorem box30378_3_gram11_run32_eq : (box30378_3_gram11_run0.bind (run row30378Orientation.signs 24 0x70527051502121b071ba75b821b7b27687b572959275b17550937063975375929752605271b0b2809280986021509230)) = box30378_3_gram11_run32 := by decide +kernel

private theorem box30378_3_gram11_run : box30378_3_gram10_left.bind (run row30378Orientation.signs 56 0x70527051502121b071ba75b821b7b27687b572959275b17550937063975375929752605271b0b2809280986021509230712070b850b896b795b7928632869086b07672b5b0935093978380737063985360529680b28071ba75b853b8709898b796b795b765b763b7b3a7ba87b387b076) = box30378_3_gram11_run32 :=
  run_from_eq row30378Orientation.signs 32 24 0x70527051502121b071ba75b821b7b27687b572959275b17550937063975375929752605271b0b2809280986021509230712070b850b896b795b7928632869086b07672b5b0935093978380737063985360529680b28071ba75b853b8709898b796b795b765b763b7b3a7ba87b387b076 box30378_3_gram11_run0_eq (box30378_3_gram11_run32_eq)

def box30378_3_gram11 : Tree 12 := .close 56 0x70527051502121b071ba75b821b7b27687b572959275b17550937063975375929752605271b0b2809280986021509230712070b850b896b795b7928632869086b07672b5b0935093978380737063985360529680b28071ba75b853b8709898b796b795b765b763b7b3a7ba87b387b076
private theorem box30378_3_gram11_checked : box30378_3_gram11.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box30378_3_gram11_run (by decide +kernel)

private def box30378_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram10_right.bind (run row30378Orientation.signs 14 0x609898b796b7869780969783605286909680986065b996b795b775b6))).map Grid.toRows)
private def box30378_3_gram12_run0 : Option (Grid 12) := box30378_3_gram12_run0Rows.map Grid.ofRows
private theorem box30378_3_gram12_run0_eq : (box30378_3_gram10_right.bind (run row30378Orientation.signs 14 0x609898b796b7869780969783605286909680986065b996b795b775b6)) = box30378_3_gram12_run0 := by decide +kernel

private theorem box30378_3_gram12_run : box30378_3_gram10_right.bind (run row30378Orientation.signs 14 0x609898b796b7869780969783605286909680986065b996b795b775b6) = box30378_3_gram12_run0 :=
  box30378_3_gram12_run0_eq

def box30378_3_gram12 : Tree 12 := .close 14 0x609898b796b7869780969783605286909680986065b996b795b775b6
private theorem box30378_3_gram12_checked : box30378_3_gram12.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box30378_3_gram12_run (by decide +kernel)

def box30378_3_gram10 : Tree 12 := .split 14 0xb0935093715353b8b38792b6908675b87598659898b7b3a7a3877083 7 11 (29537035556754) box30378_3_gram11 box30378_3_gram12
private theorem box30378_3_gram10_checked : box30378_3_gram10.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box30378_3_gram10_run box30378_3_gram10_left_eq box30378_3_gram10_right_eq box30378_3_gram11_checked box30378_3_gram12_checked

private def box30378_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram9_right.bind (run row30378Orientation.signs 6 0x98a790869783a07398b7a387))).map Grid.toRows)
private def box30378_3_gram13_run0 : Option (Grid 12) := box30378_3_gram13_run0Rows.map Grid.ofRows
private theorem box30378_3_gram13_run0_eq : (box30378_3_gram9_right.bind (run row30378Orientation.signs 6 0x98a790869783a07398b7a387)) = box30378_3_gram13_run0 := by decide +kernel

private theorem box30378_3_gram13_run : box30378_3_gram9_right.bind (run row30378Orientation.signs 6 0x98a790869783a07398b7a387) = box30378_3_gram13_run0 :=
  box30378_3_gram13_run0_eq

private def box30378_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram13_run0 0 0 7 11 (29537035556754) false).map Grid.toRows)
private def box30378_3_gram13_left : Option (Grid 12) := box30378_3_gram13_leftRows.map Grid.ofRows
private theorem box30378_3_gram13_left_eq : splitChild? row30378Orientation.signs box30378_3_gram13_run0 0 0 7 11 (29537035556754) false = box30378_3_gram13_left := by decide +kernel

private def box30378_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram13_run0 0 0 7 11 (29537035556754) true).map Grid.toRows)
private def box30378_3_gram13_right : Option (Grid 12) := box30378_3_gram13_rightRows.map Grid.ofRows
private theorem box30378_3_gram13_right_eq : splitChild? row30378Orientation.signs box30378_3_gram13_run0 0 0 7 11 (29537035556754) true = box30378_3_gram13_right := by decide +kernel

private def box30378_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram13_left.bind (run row30378Orientation.signs 32 0x961061ba61a990b8a9b798b796b7a1b791b7b076b17591a4a194978380737063715375926082705186b0a1b061b0ba80928098603160613071ba50b895b7a1b791b761b792869086b07682b57295b17550938073a06375926082a0b17051a1b09680928071ba95b7a1b7b29792869086b27682b5729571537592608271b0968092807130312021ba95b7a2b7b2979086b276a276b07672953295a09480937083a0637063759260824051928092309086b09380935093326053b895b763b763a7b38792869086927672b575b8759898b7a6b796b7b3a7))).map Grid.toRows)
private def box30378_3_gram14_run0 : Option (Grid 12) := box30378_3_gram14_run0Rows.map Grid.ofRows
private theorem box30378_3_gram14_run0_eq : (box30378_3_gram13_left.bind (run row30378Orientation.signs 32 0x961061ba61a990b8a9b798b796b7a1b791b7b076b17591a4a194978380737063715375926082705186b0a1b061b0ba80928098603160613071ba50b895b7a1b791b761b792869086b07682b57295b17550938073a06375926082a0b17051a1b09680928071ba95b7a1b7b29792869086b27682b5729571537592608271b0968092807130312021ba95b7a2b7b2979086b276a276b07672953295a09480937083a0637063759260824051928092309086b09380935093326053b895b763b763a7b38792869086927672b575b8759898b7a6b796b7b3a7)) = box30378_3_gram14_run0 := by decide +kernel

private def box30378_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram14_run0.bind (run row30378Orientation.signs 32 0x961061ba61a990b8a9b798b796b7a1b791b7b076b17591a4a194978380737063715375926082705186b0a1b061b0ba80928098603160613071ba50b895b7a1b791b761b792869086b07682b57295b17550938073a06375926082a0b17051a1b09680928071ba95b7a1b7b29792869086b27682b5729571537592608271b0968092807130312021ba95b7a2b7b2979086b276a276b076))).map Grid.toRows)
private def box30378_3_gram14_run32 : Option (Grid 12) := box30378_3_gram14_run32Rows.map Grid.ofRows
private theorem box30378_3_gram14_run32_eq : (box30378_3_gram14_run0.bind (run row30378Orientation.signs 32 0x961061ba61a990b8a9b798b796b7a1b791b7b076b17591a4a194978380737063715375926082705186b0a1b061b0ba80928098603160613071ba50b895b7a1b791b761b792869086b07682b57295b17550938073a06375926082a0b17051a1b09680928071ba95b7a1b7b29792869086b27682b5729571537592608271b0968092807130312021ba95b7a2b7b2979086b276a276b076)) = box30378_3_gram14_run32 := by decide +kernel

private def box30378_3_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram14_run32.bind (run row30378Orientation.signs 32 0x961061ba61a990b8a9b798b796b7a1b791b7b076b17591a4a194978380737063715375926082705186b0a1b061b0ba80928098603160613071ba50b895b7a1b791b761b792869086b07682b57295b17550938073a063))).map Grid.toRows)
private def box30378_3_gram14_run64 : Option (Grid 12) := box30378_3_gram14_run64Rows.map Grid.ofRows
private theorem box30378_3_gram14_run64_eq : (box30378_3_gram14_run32.bind (run row30378Orientation.signs 32 0x961061ba61a990b8a9b798b796b7a1b791b7b076b17591a4a194978380737063715375926082705186b0a1b061b0ba80928098603160613071ba50b895b7a1b791b761b792869086b07682b57295b17550938073a063)) = box30378_3_gram14_run64 := by decide +kernel

private def box30378_3_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram14_run64.bind (run row30378Orientation.signs 11 0x961061ba61a990b8a9b798b796b7a1b791b7b076b175))).map Grid.toRows)
private def box30378_3_gram14_run96 : Option (Grid 12) := box30378_3_gram14_run96Rows.map Grid.ofRows
private theorem box30378_3_gram14_run96_eq : (box30378_3_gram14_run64.bind (run row30378Orientation.signs 11 0x961061ba61a990b8a9b798b796b7a1b791b7b076b175)) = box30378_3_gram14_run96 := by decide +kernel

private theorem box30378_3_gram14_run : box30378_3_gram13_left.bind (run row30378Orientation.signs 107 0x961061ba61a990b8a9b798b796b7a1b791b7b076b17591a4a194978380737063715375926082705186b0a1b061b0ba80928098603160613071ba50b895b7a1b791b761b792869086b07682b57295b17550938073a06375926082a0b17051a1b09680928071ba95b7a1b7b29792869086b27682b5729571537592608271b0968092807130312021ba95b7a2b7b2979086b276a276b07672953295a09480937083a0637063759260824051928092309086b09380935093326053b895b763b763a7b38792869086927672b575b8759898b7a6b796b7b3a7) = box30378_3_gram14_run96 :=
  run_from_eq row30378Orientation.signs 32 75 0x961061ba61a990b8a9b798b796b7a1b791b7b076b17591a4a194978380737063715375926082705186b0a1b061b0ba80928098603160613071ba50b895b7a1b791b761b792869086b07682b57295b17550938073a06375926082a0b17051a1b09680928071ba95b7a1b7b29792869086b27682b5729571537592608271b0968092807130312021ba95b7a2b7b2979086b276a276b07672953295a09480937083a0637063759260824051928092309086b09380935093326053b895b763b763a7b38792869086927672b575b8759898b7a6b796b7b3a7 box30378_3_gram14_run0_eq (run_from_eq row30378Orientation.signs 32 43 0x961061ba61a990b8a9b798b796b7a1b791b7b076b17591a4a194978380737063715375926082705186b0a1b061b0ba80928098603160613071ba50b895b7a1b791b761b792869086b07682b57295b17550938073a06375926082a0b17051a1b09680928071ba95b7a1b7b29792869086b27682b5729571537592608271b0968092807130312021ba95b7a2b7b2979086b276a276b076 box30378_3_gram14_run32_eq (run_from_eq row30378Orientation.signs 32 11 0x961061ba61a990b8a9b798b796b7a1b791b7b076b17591a4a194978380737063715375926082705186b0a1b061b0ba80928098603160613071ba50b895b7a1b791b761b792869086b07682b57295b17550938073a063 box30378_3_gram14_run64_eq (box30378_3_gram14_run96_eq)))

def box30378_3_gram14 : Tree 12 := .close 107 0x961061ba61a990b8a9b798b796b7a1b791b7b076b17591a4a194978380737063715375926082705186b0a1b061b0ba80928098603160613071ba50b895b7a1b791b761b792869086b07682b57295b17550938073a06375926082a0b17051a1b09680928071ba95b7a1b7b29792869086b27682b5729571537592608271b0968092807130312021ba95b7a2b7b2979086b276a276b07672953295a09480937083a0637063759260824051928092309086b09380935093326053b895b763b763a7b38792869086927672b575b8759898b7a6b796b7b3a7
private theorem box30378_3_gram14_checked : box30378_3_gram14.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box30378_3_gram14_run (by decide +kernel)

private def box30378_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram13_right.bind (run row30378Orientation.signs 32 0xba10b097a196a094405161b0613070ba50b8b09770a6a0969086b07680939783708360826380318070a896b798a7a096a086b093809397839860a9b7a6b796b7))).map Grid.toRows)
private def box30378_3_gram15_run0 : Option (Grid 12) := box30378_3_gram15_run0Rows.map Grid.ofRows
private theorem box30378_3_gram15_run0_eq : (box30378_3_gram13_right.bind (run row30378Orientation.signs 32 0xba10b097a196a094405161b0613070ba50b8b09770a6a0969086b07680939783708360826380318070a896b798a7a096a086b093809397839860a9b7a6b796b7)) = box30378_3_gram15_run0 := by decide +kernel

private theorem box30378_3_gram15_run : box30378_3_gram13_right.bind (run row30378Orientation.signs 32 0xba10b097a196a094405161b0613070ba50b8b09770a6a0969086b07680939783708360826380318070a896b798a7a096a086b093809397839860a9b7a6b796b7) = box30378_3_gram15_run0 :=
  box30378_3_gram15_run0_eq

def box30378_3_gram15 : Tree 12 := .close 32 0xba10b097a196a094405161b0613070ba50b8b09770a6a0969086b07680939783708360826380318070a896b798a7a096a086b093809397839860a9b7a6b796b7
private theorem box30378_3_gram15_checked : box30378_3_gram15.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box30378_3_gram15_run (by decide +kernel)

def box30378_3_gram13 : Tree 12 := .split 6 0x98a790869783a07398b7a387 7 11 (29537035556754) box30378_3_gram14 box30378_3_gram15
private theorem box30378_3_gram13_checked : box30378_3_gram13.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box30378_3_gram13_run box30378_3_gram13_left_eq box30378_3_gram13_right_eq box30378_3_gram14_checked box30378_3_gram15_checked

def box30378_3_gram9 : Tree 12 := .split 1 0x96b7 7 8 (139865879224846) box30378_3_gram10 box30378_3_gram13
private theorem box30378_3_gram9_checked : box30378_3_gram9.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box30378_3_gram9_run box30378_3_gram9_left_eq box30378_3_gram9_right_eq box30378_3_gram10_checked box30378_3_gram13_checked

private def box30378_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram8_right.bind (run row30378Orientation.signs 32 0xb09770b6b0769076978370836052986070ba50b896b798a76597b097609775b670a6a0969086b076b09380939783986096ba70ba65b975a896b798a7a697a596a096a0869086b0769783a07370629860a9b7a6b796b7b3a772b6))).map Grid.toRows)
private def box30378_3_gram16_run0 : Option (Grid 12) := box30378_3_gram16_run0Rows.map Grid.ofRows
private theorem box30378_3_gram16_run0_eq : (box30378_3_gram8_right.bind (run row30378Orientation.signs 32 0xb09770b6b0769076978370836052986070ba50b896b798a76597b097609775b670a6a0969086b076b09380939783986096ba70ba65b975a896b798a7a697a596a096a0869086b0769783a07370629860a9b7a6b796b7b3a772b6)) = box30378_3_gram16_run0 := by decide +kernel

private def box30378_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram16_run0.bind (run row30378Orientation.signs 13 0xb09770b6b0769076978370836052986070ba50b896b798a76597))).map Grid.toRows)
private def box30378_3_gram16_run32 : Option (Grid 12) := box30378_3_gram16_run32Rows.map Grid.ofRows
private theorem box30378_3_gram16_run32_eq : (box30378_3_gram16_run0.bind (run row30378Orientation.signs 13 0xb09770b6b0769076978370836052986070ba50b896b798a76597)) = box30378_3_gram16_run32 := by decide +kernel

private theorem box30378_3_gram16_run : box30378_3_gram8_right.bind (run row30378Orientation.signs 45 0xb09770b6b0769076978370836052986070ba50b896b798a76597b097609775b670a6a0969086b076b09380939783986096ba70ba65b975a896b798a7a697a596a096a0869086b0769783a07370629860a9b7a6b796b7b3a772b6) = box30378_3_gram16_run32 :=
  run_from_eq row30378Orientation.signs 32 13 0xb09770b6b0769076978370836052986070ba50b896b798a76597b097609775b670a6a0969086b076b09380939783986096ba70ba65b975a896b798a7a697a596a096a0869086b0769783a07370629860a9b7a6b796b7b3a772b6 box30378_3_gram16_run0_eq (box30378_3_gram16_run32_eq)

def box30378_3_gram16 : Tree 12 := .close 45 0xb09770b6b0769076978370836052986070ba50b896b798a76597b097609775b670a6a0969086b076b09380939783986096ba70ba65b975a896b798a7a697a596a096a0869086b0769783a07370629860a9b7a6b796b7b3a772b6
private theorem box30378_3_gram16_checked : box30378_3_gram16.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box30378_3_gram16_run (by decide +kernel)

def box30378_3_gram8 : Tree 12 := .split 2 0xa3877083 7 11 (42245805956867) box30378_3_gram9 box30378_3_gram16
private theorem box30378_3_gram8_checked : box30378_3_gram8.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box30378_3_gram8_run box30378_3_gram8_left_eq box30378_3_gram8_right_eq box30378_3_gram9_checked box30378_3_gram16_checked

private def box30378_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram7_right.bind (run row30378Orientation.signs 1 0x98b7))).map Grid.toRows)
private def box30378_3_gram17_run0 : Option (Grid 12) := box30378_3_gram17_run0Rows.map Grid.ofRows
private theorem box30378_3_gram17_run0_eq : (box30378_3_gram7_right.bind (run row30378Orientation.signs 1 0x98b7)) = box30378_3_gram17_run0 := by decide +kernel

private theorem box30378_3_gram17_run : box30378_3_gram7_right.bind (run row30378Orientation.signs 1 0x98b7) = box30378_3_gram17_run0 :=
  box30378_3_gram17_run0_eq

private def box30378_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram17_run0 0 0 7 11 (42245805956867) false).map Grid.toRows)
private def box30378_3_gram17_left : Option (Grid 12) := box30378_3_gram17_leftRows.map Grid.ofRows
private theorem box30378_3_gram17_left_eq : splitChild? row30378Orientation.signs box30378_3_gram17_run0 0 0 7 11 (42245805956867) false = box30378_3_gram17_left := by decide +kernel

private def box30378_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram17_run0 0 0 7 11 (42245805956867) true).map Grid.toRows)
private def box30378_3_gram17_right : Option (Grid 12) := box30378_3_gram17_rightRows.map Grid.ofRows
private theorem box30378_3_gram17_right_eq : splitChild? row30378Orientation.signs box30378_3_gram17_run0 0 0 7 11 (42245805956867) true = box30378_3_gram17_right := by decide +kernel

private def box30378_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram17_left.bind (run row30378Orientation.signs 2 0x75b8a9b7))).map Grid.toRows)
private def box30378_3_gram18_run0 : Option (Grid 12) := box30378_3_gram18_run0Rows.map Grid.ofRows
private theorem box30378_3_gram18_run0_eq : (box30378_3_gram17_left.bind (run row30378Orientation.signs 2 0x75b8a9b7)) = box30378_3_gram18_run0 := by decide +kernel

private theorem box30378_3_gram18_run : box30378_3_gram17_left.bind (run row30378Orientation.signs 2 0x75b8a9b7) = box30378_3_gram18_run0 :=
  box30378_3_gram18_run0_eq

private def box30378_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram18_run0 0 0 7 8 (183465710919112) false).map Grid.toRows)
private def box30378_3_gram18_left : Option (Grid 12) := box30378_3_gram18_leftRows.map Grid.ofRows
private theorem box30378_3_gram18_left_eq : splitChild? row30378Orientation.signs box30378_3_gram18_run0 0 0 7 8 (183465710919112) false = box30378_3_gram18_left := by decide +kernel

private def box30378_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram18_run0 0 0 7 8 (183465710919112) true).map Grid.toRows)
private def box30378_3_gram18_right : Option (Grid 12) := box30378_3_gram18_rightRows.map Grid.ofRows
private theorem box30378_3_gram18_right_eq : splitChild? row30378Orientation.signs box30378_3_gram18_run0 0 0 7 8 (183465710919112) true = box30378_3_gram18_right := by decide +kernel

private def box30378_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram18_left.bind (run row30378Orientation.signs 13 0x75a8a5b775a8a5b79086a08375b875a8b3a896b7a597a3879783))).map Grid.toRows)
private def box30378_3_gram19_run0 : Option (Grid 12) := box30378_3_gram19_run0Rows.map Grid.ofRows
private theorem box30378_3_gram19_run0_eq : (box30378_3_gram18_left.bind (run row30378Orientation.signs 13 0x75a8a5b775a8a5b79086a08375b875a8b3a896b7a597a3879783)) = box30378_3_gram19_run0 := by decide +kernel

private theorem box30378_3_gram19_run : box30378_3_gram18_left.bind (run row30378Orientation.signs 13 0x75a8a5b775a8a5b79086a08375b875a8b3a896b7a597a3879783) = box30378_3_gram19_run0 :=
  box30378_3_gram19_run0_eq

private def box30378_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram19_run0 0 0 7 11 (29537035556754) false).map Grid.toRows)
private def box30378_3_gram19_left : Option (Grid 12) := box30378_3_gram19_leftRows.map Grid.ofRows
private theorem box30378_3_gram19_left_eq : splitChild? row30378Orientation.signs box30378_3_gram19_run0 0 0 7 11 (29537035556754) false = box30378_3_gram19_left := by decide +kernel

private def box30378_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram19_run0 0 0 7 11 (29537035556754) true).map Grid.toRows)
private def box30378_3_gram19_right : Option (Grid 12) := box30378_3_gram19_rightRows.map Grid.ofRows
private theorem box30378_3_gram19_right_eq : splitChild? row30378Orientation.signs box30378_3_gram19_run0 0 0 7 11 (29537035556754) true = box30378_3_gram19_right := by decide +kernel

private def box30378_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram19_left.bind (run row30378Orientation.signs 7 0x95b79753608275b8a6b786b795b7))).map Grid.toRows)
private def box30378_3_gram20_run0 : Option (Grid 12) := box30378_3_gram20_run0Rows.map Grid.ofRows
private theorem box30378_3_gram20_run0_eq : (box30378_3_gram19_left.bind (run row30378Orientation.signs 7 0x95b79753608275b8a6b786b795b7)) = box30378_3_gram20_run0 := by decide +kernel

private theorem box30378_3_gram20_run : box30378_3_gram19_left.bind (run row30378Orientation.signs 7 0x95b79753608275b8a6b786b795b7) = box30378_3_gram20_run0 :=
  box30378_3_gram20_run0_eq

private def box30378_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram20_run0 0 0 7 8 (172565752995545) false).map Grid.toRows)
private def box30378_3_gram20_left : Option (Grid 12) := box30378_3_gram20_leftRows.map Grid.ofRows
private theorem box30378_3_gram20_left_eq : splitChild? row30378Orientation.signs box30378_3_gram20_run0 0 0 7 8 (172565752995545) false = box30378_3_gram20_left := by decide +kernel

private def box30378_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram20_run0 0 0 7 8 (172565752995545) true).map Grid.toRows)
private def box30378_3_gram20_right : Option (Grid 12) := box30378_3_gram20_rightRows.map Grid.ofRows
private theorem box30378_3_gram20_right_eq : splitChild? row30378Orientation.signs box30378_3_gram20_run0 0 0 7 8 (172565752995545) true = box30378_3_gram20_right := by decide +kernel

private def box30378_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram20_left.bind (run row30378Orientation.signs 32 0xa194b0a360a3a0b1a051a1b0a1b791b77186a1947194a094405181b06130312074a9a9b791b754979086b076719497837083a0632153326074a991b798a7719450939783608274a9a9b796b795b791b798a771868093978371536130312098a721533260a9b79783608298b5809395b7978398b5a5b795b763b7b093975375b853b875a8b3a886b795b7b3a763a7a3879783))).map Grid.toRows)
private def box30378_3_gram21_run0 : Option (Grid 12) := box30378_3_gram21_run0Rows.map Grid.ofRows
private theorem box30378_3_gram21_run0_eq : (box30378_3_gram20_left.bind (run row30378Orientation.signs 32 0xa194b0a360a3a0b1a051a1b0a1b791b77186a1947194a094405181b06130312074a9a9b791b754979086b076719497837083a0632153326074a991b798a7719450939783608274a9a9b796b795b791b798a771868093978371536130312098a721533260a9b79783608298b5809395b7978398b5a5b795b763b7b093975375b853b875a8b3a886b795b7b3a763a7a3879783)) = box30378_3_gram21_run0 := by decide +kernel

private def box30378_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram21_run0.bind (run row30378Orientation.signs 32 0xa194b0a360a3a0b1a051a1b0a1b791b77186a1947194a094405181b06130312074a9a9b791b754979086b076719497837083a0632153326074a991b798a7719450939783608274a9a9b796b795b791b798a7))).map Grid.toRows)
private def box30378_3_gram21_run32 : Option (Grid 12) := box30378_3_gram21_run32Rows.map Grid.ofRows
private theorem box30378_3_gram21_run32_eq : (box30378_3_gram21_run0.bind (run row30378Orientation.signs 32 0xa194b0a360a3a0b1a051a1b0a1b791b77186a1947194a094405181b06130312074a9a9b791b754979086b076719497837083a0632153326074a991b798a7719450939783608274a9a9b796b795b791b798a7)) = box30378_3_gram21_run32 := by decide +kernel

private def box30378_3_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram21_run32.bind (run row30378Orientation.signs 9 0xa194b0a360a3a0b1a051a1b0a1b791b77186))).map Grid.toRows)
private def box30378_3_gram21_run64 : Option (Grid 12) := box30378_3_gram21_run64Rows.map Grid.ofRows
private theorem box30378_3_gram21_run64_eq : (box30378_3_gram21_run32.bind (run row30378Orientation.signs 9 0xa194b0a360a3a0b1a051a1b0a1b791b77186)) = box30378_3_gram21_run64 := by decide +kernel

private theorem box30378_3_gram21_run : box30378_3_gram20_left.bind (run row30378Orientation.signs 73 0xa194b0a360a3a0b1a051a1b0a1b791b77186a1947194a094405181b06130312074a9a9b791b754979086b076719497837083a0632153326074a991b798a7719450939783608274a9a9b796b795b791b798a771868093978371536130312098a721533260a9b79783608298b5809395b7978398b5a5b795b763b7b093975375b853b875a8b3a886b795b7b3a763a7a3879783) = box30378_3_gram21_run64 :=
  run_from_eq row30378Orientation.signs 32 41 0xa194b0a360a3a0b1a051a1b0a1b791b77186a1947194a094405181b06130312074a9a9b791b754979086b076719497837083a0632153326074a991b798a7719450939783608274a9a9b796b795b791b798a771868093978371536130312098a721533260a9b79783608298b5809395b7978398b5a5b795b763b7b093975375b853b875a8b3a886b795b7b3a763a7a3879783 box30378_3_gram21_run0_eq (run_from_eq row30378Orientation.signs 32 9 0xa194b0a360a3a0b1a051a1b0a1b791b77186a1947194a094405181b06130312074a9a9b791b754979086b076719497837083a0632153326074a991b798a7719450939783608274a9a9b796b795b791b798a7 box30378_3_gram21_run32_eq (box30378_3_gram21_run64_eq))

private def box30378_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram21_run64 0 0 7 11 (23182650356698) false).map Grid.toRows)
private def box30378_3_gram21_left : Option (Grid 12) := box30378_3_gram21_leftRows.map Grid.ofRows
private theorem box30378_3_gram21_left_eq : splitChild? row30378Orientation.signs box30378_3_gram21_run64 0 0 7 11 (23182650356698) false = box30378_3_gram21_left := by decide +kernel

private def box30378_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_3_gram21_run64 0 0 7 11 (23182650356698) true).map Grid.toRows)
private def box30378_3_gram21_right : Option (Grid 12) := box30378_3_gram21_rightRows.map Grid.ofRows
private theorem box30378_3_gram21_right_eq : splitChild? row30378Orientation.signs box30378_3_gram21_run64 0 0 7 11 (23182650356698) true = box30378_3_gram21_right := by decide +kernel

private def box30378_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram21_left.bind (run row30378Orientation.signs 4 0xa063a0b163a0a630))).map Grid.toRows)
private def box30378_3_gram22_run0 : Option (Grid 12) := box30378_3_gram22_run0Rows.map Grid.ofRows
private theorem box30378_3_gram22_run0_eq : (box30378_3_gram21_left.bind (run row30378Orientation.signs 4 0xa063a0b163a0a630)) = box30378_3_gram22_run0 := by decide +kernel

private theorem box30378_3_gram22_run : box30378_3_gram21_left.bind (run row30378Orientation.signs 4 0xa063a0b163a0a630) = box30378_3_gram22_run0 :=
  box30378_3_gram22_run0_eq

def box30378_3_gram22 : Tree 12 := .close 4 0xa063a0b163a0a630
private theorem box30378_3_gram22_checked : box30378_3_gram22.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box30378_3_gram22_run (by decide +kernel)

private def box30378_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram21_right.bind (run row30378Orientation.signs 4 0xa063a0b163a0a630))).map Grid.toRows)
private def box30378_3_gram23_run0 : Option (Grid 12) := box30378_3_gram23_run0Rows.map Grid.ofRows
private theorem box30378_3_gram23_run0_eq : (box30378_3_gram21_right.bind (run row30378Orientation.signs 4 0xa063a0b163a0a630)) = box30378_3_gram23_run0 := by decide +kernel

private theorem box30378_3_gram23_run : box30378_3_gram21_right.bind (run row30378Orientation.signs 4 0xa063a0b163a0a630) = box30378_3_gram23_run0 :=
  box30378_3_gram23_run0_eq

def box30378_3_gram23 : Tree 12 := .close 4 0xa063a0b163a0a630
private theorem box30378_3_gram23_checked : box30378_3_gram23.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box30378_3_gram23_run (by decide +kernel)

def box30378_3_gram21 : Tree 12 := .split 73 0xa194b0a360a3a0b1a051a1b0a1b791b77186a1947194a094405181b06130312074a9a9b791b754979086b076719497837083a0632153326074a991b798a7719450939783608274a9a9b796b795b791b798a771868093978371536130312098a721533260a9b79783608298b5809395b7978398b5a5b795b763b7b093975375b853b875a8b3a886b795b7b3a763a7a3879783 7 11 (23182650356698) box30378_3_gram22 box30378_3_gram23
private theorem box30378_3_gram21_checked : box30378_3_gram21.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box30378_3_gram21_run box30378_3_gram21_left_eq box30378_3_gram21_right_eq box30378_3_gram22_checked box30378_3_gram23_checked

private def box30378_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram20_right.bind (run row30378Orientation.signs 32 0x60a3608263b1a0b1a051a1b06130312031baa5b763b7a1b763a77186a086b076b093809370935093987397537153215360823260613031ba75b853b875a8b3a8a6b786b763a7ba87b387a387))).map Grid.toRows)
private def box30378_3_gram24_run0 : Option (Grid 12) := box30378_3_gram24_run0Rows.map Grid.ofRows
private theorem box30378_3_gram24_run0_eq : (box30378_3_gram20_right.bind (run row30378Orientation.signs 32 0x60a3608263b1a0b1a051a1b06130312031baa5b763b7a1b763a77186a086b076b093809370935093987397537153215360823260613031ba75b853b875a8b3a8a6b786b763a7ba87b387a387)) = box30378_3_gram24_run0 := by decide +kernel

private def box30378_3_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram24_run0.bind (run row30378Orientation.signs 6 0x60a3608263b1a0b1a051a1b0))).map Grid.toRows)
private def box30378_3_gram24_run32 : Option (Grid 12) := box30378_3_gram24_run32Rows.map Grid.ofRows
private theorem box30378_3_gram24_run32_eq : (box30378_3_gram24_run0.bind (run row30378Orientation.signs 6 0x60a3608263b1a0b1a051a1b0)) = box30378_3_gram24_run32 := by decide +kernel

private theorem box30378_3_gram24_run : box30378_3_gram20_right.bind (run row30378Orientation.signs 38 0x60a3608263b1a0b1a051a1b06130312031baa5b763b7a1b763a77186a086b076b093809370935093987397537153215360823260613031ba75b853b875a8b3a8a6b786b763a7ba87b387a387) = box30378_3_gram24_run32 :=
  run_from_eq row30378Orientation.signs 32 6 0x60a3608263b1a0b1a051a1b06130312031baa5b763b7a1b763a77186a086b076b093809370935093987397537153215360823260613031ba75b853b875a8b3a8a6b786b763a7ba87b387a387 box30378_3_gram24_run0_eq (box30378_3_gram24_run32_eq)

def box30378_3_gram24 : Tree 12 := .close 38 0x60a3608263b1a0b1a051a1b06130312031baa5b763b7a1b763a77186a086b076b093809370935093987397537153215360823260613031ba75b853b875a8b3a8a6b786b763a7ba87b387a387
private theorem box30378_3_gram24_checked : box30378_3_gram24.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box30378_3_gram24_run (by decide +kernel)

def box30378_3_gram20 : Tree 12 := .split 7 0x95b79753608275b8a6b786b795b7 7 8 (172565752995545) box30378_3_gram21 box30378_3_gram24
private theorem box30378_3_gram20_checked : box30378_3_gram20.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box30378_3_gram20_run box30378_3_gram20_left_eq box30378_3_gram20_right_eq box30378_3_gram21_checked box30378_3_gram24_checked

private def box30378_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram19_right.bind (run row30378Orientation.signs 32 0xa0b1a1b0b097a096a185a0946052405181b070ba50b86597b09770a6a0969086b07696b7a5b770a6a096a086b09350939753608275b853b8a9b798b7a6b796b786b7b3a7))).map Grid.toRows)
private def box30378_3_gram25_run0 : Option (Grid 12) := box30378_3_gram25_run0Rows.map Grid.ofRows
private theorem box30378_3_gram25_run0_eq : (box30378_3_gram19_right.bind (run row30378Orientation.signs 32 0xa0b1a1b0b097a096a185a0946052405181b070ba50b86597b09770a6a0969086b07696b7a5b770a6a096a086b09350939753608275b853b8a9b798b7a6b796b786b7b3a7)) = box30378_3_gram25_run0 := by decide +kernel

private def box30378_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram25_run0.bind (run row30378Orientation.signs 2 0xa0b1a1b0))).map Grid.toRows)
private def box30378_3_gram25_run32 : Option (Grid 12) := box30378_3_gram25_run32Rows.map Grid.ofRows
private theorem box30378_3_gram25_run32_eq : (box30378_3_gram25_run0.bind (run row30378Orientation.signs 2 0xa0b1a1b0)) = box30378_3_gram25_run32 := by decide +kernel

private theorem box30378_3_gram25_run : box30378_3_gram19_right.bind (run row30378Orientation.signs 34 0xa0b1a1b0b097a096a185a0946052405181b070ba50b86597b09770a6a0969086b07696b7a5b770a6a096a086b09350939753608275b853b8a9b798b7a6b796b786b7b3a7) = box30378_3_gram25_run32 :=
  run_from_eq row30378Orientation.signs 32 2 0xa0b1a1b0b097a096a185a0946052405181b070ba50b86597b09770a6a0969086b07696b7a5b770a6a096a086b09350939753608275b853b8a9b798b7a6b796b786b7b3a7 box30378_3_gram25_run0_eq (box30378_3_gram25_run32_eq)

def box30378_3_gram25 : Tree 12 := .close 34 0xa0b1a1b0b097a096a185a0946052405181b070ba50b86597b09770a6a0969086b07696b7a5b770a6a096a086b09350939753608275b853b8a9b798b7a6b796b786b7b3a7
private theorem box30378_3_gram25_checked : box30378_3_gram25.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box30378_3_gram25_run (by decide +kernel)

def box30378_3_gram19 : Tree 12 := .split 13 0x75a8a5b775a8a5b79086a08375b875a8b3a896b7a597a3879783 7 11 (29537035556754) box30378_3_gram20 box30378_3_gram25
private theorem box30378_3_gram19_checked : box30378_3_gram19.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box30378_3_gram19_run box30378_3_gram19_left_eq box30378_3_gram19_right_eq box30378_3_gram20_checked box30378_3_gram25_checked

private def box30378_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram18_right.bind (run row30378Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30378_3_gram26_run0 : Option (Grid 12) := box30378_3_gram26_run0Rows.map Grid.ofRows
private theorem box30378_3_gram26_run0_eq : (box30378_3_gram18_right.bind (run row30378Orientation.signs 1 0x8076)) = box30378_3_gram26_run0 := by decide +kernel

private theorem box30378_3_gram26_run : box30378_3_gram18_right.bind (run row30378Orientation.signs 1 0x8076) = box30378_3_gram26_run0 :=
  box30378_3_gram26_run0_eq

def box30378_3_gram26 : Tree 12 := .close 1 0x8076
private theorem box30378_3_gram26_checked : box30378_3_gram26.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box30378_3_gram26_run (by decide +kernel)

def box30378_3_gram18 : Tree 12 := .split 2 0x75b8a9b7 7 8 (183465710919112) box30378_3_gram19 box30378_3_gram26
private theorem box30378_3_gram18_checked : box30378_3_gram18.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box30378_3_gram18_run box30378_3_gram18_left_eq box30378_3_gram18_right_eq box30378_3_gram19_checked box30378_3_gram26_checked

private def box30378_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram17_right.bind (run row30378Orientation.signs 1 0xb087))).map Grid.toRows)
private def box30378_3_gram27_run0 : Option (Grid 12) := box30378_3_gram27_run0Rows.map Grid.ofRows
private theorem box30378_3_gram27_run0_eq : (box30378_3_gram17_right.bind (run row30378Orientation.signs 1 0xb087)) = box30378_3_gram27_run0 := by decide +kernel

private theorem box30378_3_gram27_run : box30378_3_gram17_right.bind (run row30378Orientation.signs 1 0xb087) = box30378_3_gram27_run0 :=
  box30378_3_gram27_run0_eq

def box30378_3_gram27 : Tree 12 := .close 1 0xb087
private theorem box30378_3_gram27_checked : box30378_3_gram27.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box30378_3_gram27_run (by decide +kernel)

def box30378_3_gram17 : Tree 12 := .split 1 0x98b7 7 11 (42245805956867) box30378_3_gram18 box30378_3_gram27
private theorem box30378_3_gram17_checked : box30378_3_gram17.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box30378_3_gram17_run box30378_3_gram17_left_eq box30378_3_gram17_right_eq box30378_3_gram18_checked box30378_3_gram27_checked

def box30378_3_gram7 : Tree 12 := .split 0 0x0 7 8 (161665795071979) box30378_3_gram8 box30378_3_gram17
private theorem box30378_3_gram7_checked : box30378_3_gram7.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box30378_3_gram7_run box30378_3_gram7_left_eq box30378_3_gram7_right_eq box30378_3_gram8_checked box30378_3_gram17_checked

private def box30378_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_3_gram6_right.bind (run row30378Orientation.signs 31 0xb097b0769076b093978387ba70baa0b9b7a9a9b796b798a7ba97a0869086b076b09397837083a0739073706297ba87ba98b7a6b796b7a3b7b3a7ba9772b6))).map Grid.toRows)
private def box30378_3_gram28_run0 : Option (Grid 12) := box30378_3_gram28_run0Rows.map Grid.ofRows
private theorem box30378_3_gram28_run0_eq : (box30378_3_gram6_right.bind (run row30378Orientation.signs 31 0xb097b0769076b093978387ba70baa0b9b7a9a9b796b798a7ba97a0869086b076b09397837083a0739073706297ba87ba98b7a6b796b7a3b7b3a7ba9772b6)) = box30378_3_gram28_run0 := by decide +kernel

private theorem box30378_3_gram28_run : box30378_3_gram6_right.bind (run row30378Orientation.signs 31 0xb097b0769076b093978387ba70baa0b9b7a9a9b796b798a7ba97a0869086b076b09397837083a0739073706297ba87ba98b7a6b796b7a3b7b3a7ba9772b6) = box30378_3_gram28_run0 :=
  box30378_3_gram28_run0_eq

def box30378_3_gram28 : Tree 12 := .close 31 0xb097b0769076b093978387ba70baa0b9b7a9a9b796b798a7ba97a0869086b076b09397837083a0739073706297ba87ba98b7a6b796b7a3b7b3a7ba9772b6
private theorem box30378_3_gram28_checked : box30378_3_gram28.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box30378_3_gram28_run (by decide +kernel)

def box30378_3_gram6 : Tree 12 := .split 0 0x0 7 11 (67663346757093) box30378_3_gram7 box30378_3_gram28
private theorem box30378_3_gram6_checked : box30378_3_gram6.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30378_3_gram6_run box30378_3_gram6_left_eq box30378_3_gram6_right_eq box30378_3_gram7_checked box30378_3_gram28_checked

def box30378_3_gram0 : Tree 12 := .split 13 0xb7a9a9b7b7a9a9b7b7a9a9b775b9b7a9a697b286b395a9746082 7 8 (118065963377714) box30378_3_gram1 box30378_3_gram6
private theorem box30378_3_gram0_checked : box30378_3_gram0.checkToFrom row30378Orientation.signs (fun _ => false) box30378_3_start = true :=
  Tree.checkToFrom_split_eq box30378_3_gram0_run box30378_3_gram0_left_eq box30378_3_gram0_right_eq box30378_3_gram1_checked box30378_3_gram6_checked

def box30378_3 : CoherenceTree 12 := .box box30378_3_gram0

theorem box30378_3_checked : box30378_3.withAngles row30378Pattern row30378Orientation.signs row30378Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30378Pattern) (s := row30378Orientation.signs) (cuts := row30378Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30378_3_gram0)
    box30378_3_start_eq box30378_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
