module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27087 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27087_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27087Pattern row27087Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27087_7_start : Option (Grid 12) := box27087_7_startRows.map Grid.ofRows
private theorem box27087_7_start_eq : (some (angleStart row27087Pattern row27087Cuts (206373934487043, 206743370393976))) = box27087_7_start := by decide +kernel

private def box27087_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_start.bind (run row27087Orientation.signs 6 0xa2533210a043615290412150))).map Grid.toRows)
private def box27087_7_gram0_run0 : Option (Grid 12) := box27087_7_gram0_run0Rows.map Grid.ofRows
private theorem box27087_7_gram0_run0_eq : (box27087_7_start.bind (run row27087Orientation.signs 6 0xa2533210a043615290412150)) = box27087_7_gram0_run0 := by decide +kernel

private theorem box27087_7_gram0_run : box27087_7_start.bind (run row27087Orientation.signs 6 0xa2533210a043615290412150) = box27087_7_gram0_run0 :=
  box27087_7_gram0_run0_eq

private def box27087_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram0_run0 0 0 3 7 (113944985933378) false).map Grid.toRows)
private def box27087_7_gram0_left : Option (Grid 12) := box27087_7_gram0_leftRows.map Grid.ofRows
private theorem box27087_7_gram0_left_eq : splitChild? row27087Orientation.signs box27087_7_gram0_run0 0 0 3 7 (113944985933378) false = box27087_7_gram0_left := by decide +kernel

private def box27087_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram0_run0 0 0 3 7 (113944985933378) true).map Grid.toRows)
private def box27087_7_gram0_right : Option (Grid 12) := box27087_7_gram0_rightRows.map Grid.ofRows
private theorem box27087_7_gram0_right_eq : splitChild? row27087Orientation.signs box27087_7_gram0_run0 0 0 3 7 (113944985933378) true = box27087_7_gram0_right := by decide +kernel

private theorem box27087_7_gram1_run : box27087_7_gram0_left.bind (run row27087Orientation.signs 0 0x0) = box27087_7_gram0_left :=
  run_from_zero row27087Orientation.signs 0 box27087_7_gram0_left

private def box27087_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram0_left 0 0 0 7 (109672292283769) false).map Grid.toRows)
private def box27087_7_gram1_left : Option (Grid 12) := box27087_7_gram1_leftRows.map Grid.ofRows
private theorem box27087_7_gram1_left_eq : splitChild? row27087Orientation.signs box27087_7_gram0_left 0 0 0 7 (109672292283769) false = box27087_7_gram1_left := by decide +kernel

private def box27087_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram0_left 0 0 0 7 (109672292283769) true).map Grid.toRows)
private def box27087_7_gram1_right : Option (Grid 12) := box27087_7_gram1_rightRows.map Grid.ofRows
private theorem box27087_7_gram1_right_eq : splitChild? row27087Orientation.signs box27087_7_gram0_left 0 0 0 7 (109672292283769) true = box27087_7_gram1_right := by decide +kernel

private theorem box27087_7_gram2_run : box27087_7_gram1_left.bind (run row27087Orientation.signs 0 0x0) = box27087_7_gram1_left :=
  run_from_zero row27087Orientation.signs 0 box27087_7_gram1_left

private def box27087_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram1_left 0 0 3 7 (67545793703079) false).map Grid.toRows)
private def box27087_7_gram2_left : Option (Grid 12) := box27087_7_gram2_leftRows.map Grid.ofRows
private theorem box27087_7_gram2_left_eq : splitChild? row27087Orientation.signs box27087_7_gram1_left 0 0 3 7 (67545793703079) false = box27087_7_gram2_left := by decide +kernel

private def box27087_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram1_left 0 0 3 7 (67545793703079) true).map Grid.toRows)
private def box27087_7_gram2_right : Option (Grid 12) := box27087_7_gram2_rightRows.map Grid.ofRows
private theorem box27087_7_gram2_right_eq : splitChild? row27087Orientation.signs box27087_7_gram1_left 0 0 3 7 (67545793703079) true = box27087_7_gram2_right := by decide +kernel

private def box27087_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram2_left.bind (run row27087Orientation.signs 6 0xa3723210a273a253213032a7))).map Grid.toRows)
private def box27087_7_gram3_run0 : Option (Grid 12) := box27087_7_gram3_run0Rows.map Grid.ofRows
private theorem box27087_7_gram3_run0_eq : (box27087_7_gram2_left.bind (run row27087Orientation.signs 6 0xa3723210a273a253213032a7)) = box27087_7_gram3_run0 := by decide +kernel

private theorem box27087_7_gram3_run : box27087_7_gram2_left.bind (run row27087Orientation.signs 6 0xa3723210a273a253213032a7) = box27087_7_gram3_run0 :=
  box27087_7_gram3_run0_eq

def box27087_7_gram3 : Tree 12 := .close 6 0xa3723210a273a253213032a7
private theorem box27087_7_gram3_checked : box27087_7_gram3.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27087_7_gram3_run (by decide +kernel)

private def box27087_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram2_right.bind (run row27087Orientation.signs 5 0x21304210321021303270))).map Grid.toRows)
private def box27087_7_gram4_run0 : Option (Grid 12) := box27087_7_gram4_run0Rows.map Grid.ofRows
private theorem box27087_7_gram4_run0_eq : (box27087_7_gram2_right.bind (run row27087Orientation.signs 5 0x21304210321021303270)) = box27087_7_gram4_run0 := by decide +kernel

private theorem box27087_7_gram4_run : box27087_7_gram2_right.bind (run row27087Orientation.signs 5 0x21304210321021303270) = box27087_7_gram4_run0 :=
  box27087_7_gram4_run0_eq

private def box27087_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram4_run0 0 0 0 7 (65409446878274) false).map Grid.toRows)
private def box27087_7_gram4_left : Option (Grid 12) := box27087_7_gram4_leftRows.map Grid.ofRows
private theorem box27087_7_gram4_left_eq : splitChild? row27087Orientation.signs box27087_7_gram4_run0 0 0 0 7 (65409446878274) false = box27087_7_gram4_left := by decide +kernel

private def box27087_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram4_run0 0 0 0 7 (65409446878274) true).map Grid.toRows)
private def box27087_7_gram4_right : Option (Grid 12) := box27087_7_gram4_rightRows.map Grid.ofRows
private theorem box27087_7_gram4_right_eq : splitChild? row27087Orientation.signs box27087_7_gram4_run0 0 0 0 7 (65409446878274) true = box27087_7_gram4_right := by decide +kernel

private def box27087_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270))).map Grid.toRows)
private def box27087_7_gram5_run0 : Option (Grid 12) := box27087_7_gram5_run0Rows.map Grid.ofRows
private theorem box27087_7_gram5_run0_eq : (box27087_7_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270)) = box27087_7_gram5_run0 := by decide +kernel

private theorem box27087_7_gram5_run : box27087_7_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270) = box27087_7_gram5_run0 :=
  box27087_7_gram5_run0_eq

def box27087_7_gram5 : Tree 12 := .close 9 0xa073a043a372a07270327320321021303270
private theorem box27087_7_gram5_checked : box27087_7_gram5.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27087_7_gram5_run (by decide +kernel)

private def box27087_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram4_right.bind (run row27087Orientation.signs 16 0x3210a5302130321021303210502174a09240a1302130a0724231327097407430))).map Grid.toRows)
private def box27087_7_gram6_run0 : Option (Grid 12) := box27087_7_gram6_run0Rows.map Grid.ofRows
private theorem box27087_7_gram6_run0_eq : (box27087_7_gram4_right.bind (run row27087Orientation.signs 16 0x3210a5302130321021303210502174a09240a1302130a0724231327097407430)) = box27087_7_gram6_run0 := by decide +kernel

private theorem box27087_7_gram6_run : box27087_7_gram4_right.bind (run row27087Orientation.signs 16 0x3210a5302130321021303210502174a09240a1302130a0724231327097407430) = box27087_7_gram6_run0 :=
  box27087_7_gram6_run0_eq

private def box27087_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram6_run0 0 0 3 7 (91368968180454) false).map Grid.toRows)
private def box27087_7_gram6_left : Option (Grid 12) := box27087_7_gram6_leftRows.map Grid.ofRows
private theorem box27087_7_gram6_left_eq : splitChild? row27087Orientation.signs box27087_7_gram6_run0 0 0 3 7 (91368968180454) false = box27087_7_gram6_left := by decide +kernel

private def box27087_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram6_run0 0 0 3 7 (91368968180454) true).map Grid.toRows)
private def box27087_7_gram6_right : Option (Grid 12) := box27087_7_gram6_rightRows.map Grid.ofRows
private theorem box27087_7_gram6_right_eq : splitChild? row27087Orientation.signs box27087_7_gram6_run0 0 0 3 7 (91368968180454) true = box27087_7_gram6_right := by decide +kernel

private def box27087_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram6_left.bind (run row27087Orientation.signs 3 0xa07470437430))).map Grid.toRows)
private def box27087_7_gram7_run0 : Option (Grid 12) := box27087_7_gram7_run0Rows.map Grid.ofRows
private theorem box27087_7_gram7_run0_eq : (box27087_7_gram6_left.bind (run row27087Orientation.signs 3 0xa07470437430)) = box27087_7_gram7_run0 := by decide +kernel

private theorem box27087_7_gram7_run : box27087_7_gram6_left.bind (run row27087Orientation.signs 3 0xa07470437430) = box27087_7_gram7_run0 :=
  box27087_7_gram7_run0_eq

def box27087_7_gram7 : Tree 12 := .close 3 0xa07470437430
private theorem box27087_7_gram7_checked : box27087_7_gram7.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27087_7_gram7_run (by decide +kernel)

private def box27087_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram6_right.bind (run row27087Orientation.signs 32 0x91629621967061a860a770a3a143a0439043a3726072764297819281908142318621932121308620321061a792b6b2a6a2738273ba538143804376a2a3726052a532532150217140213032108473a27384a074a0a140213032a7b374a0738073a253b352327074307130))).map Grid.toRows)
private def box27087_7_gram8_run0 : Option (Grid 12) := box27087_7_gram8_run0Rows.map Grid.ofRows
private theorem box27087_7_gram8_run0_eq : (box27087_7_gram6_right.bind (run row27087Orientation.signs 32 0x91629621967061a860a770a3a143a0439043a3726072764297819281908142318621932121308620321061a792b6b2a6a2738273ba538143804376a2a3726052a532532150217140213032108473a27384a074a0a140213032a7b374a0738073a253b352327074307130)) = box27087_7_gram8_run0 := by decide +kernel

private def box27087_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram8_run0.bind (run row27087Orientation.signs 21 0x91629621967061a860a770a3a143a0439043a37260727642978192819081423186219321213086203210))).map Grid.toRows)
private def box27087_7_gram8_run32 : Option (Grid 12) := box27087_7_gram8_run32Rows.map Grid.ofRows
private theorem box27087_7_gram8_run32_eq : (box27087_7_gram8_run0.bind (run row27087Orientation.signs 21 0x91629621967061a860a770a3a143a0439043a37260727642978192819081423186219321213086203210)) = box27087_7_gram8_run32 := by decide +kernel

private theorem box27087_7_gram8_run : box27087_7_gram6_right.bind (run row27087Orientation.signs 53 0x91629621967061a860a770a3a143a0439043a3726072764297819281908142318621932121308620321061a792b6b2a6a2738273ba538143804376a2a3726052a532532150217140213032108473a27384a074a0a140213032a7b374a0738073a253b352327074307130) = box27087_7_gram8_run32 :=
  run_from_eq row27087Orientation.signs 32 21 0x91629621967061a860a770a3a143a0439043a3726072764297819281908142318621932121308620321061a792b6b2a6a2738273ba538143804376a2a3726052a532532150217140213032108473a27384a074a0a140213032a7b374a0738073a253b352327074307130 box27087_7_gram8_run0_eq (box27087_7_gram8_run32_eq)

def box27087_7_gram8 : Tree 12 := .close 53 0x91629621967061a860a770a3a143a0439043a3726072764297819281908142318621932121308620321061a792b6b2a6a2738273ba538143804376a2a3726052a532532150217140213032108473a27384a074a0a140213032a7b374a0738073a253b352327074307130
private theorem box27087_7_gram8_checked : box27087_7_gram8.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box27087_7_gram8_run (by decide +kernel)

def box27087_7_gram6 : Tree 12 := .split 16 0x3210a5302130321021303210502174a09240a1302130a0724231327097407430 3 7 (91368968180454) box27087_7_gram7 box27087_7_gram8
private theorem box27087_7_gram6_checked : box27087_7_gram6.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27087_7_gram6_run box27087_7_gram6_left_eq box27087_7_gram6_right_eq box27087_7_gram7_checked box27087_7_gram8_checked

def box27087_7_gram4 : Tree 12 := .split 5 0x21304210321021303270 0 7 (65409446878274) box27087_7_gram5 box27087_7_gram6
private theorem box27087_7_gram4_checked : box27087_7_gram4.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27087_7_gram4_run box27087_7_gram4_left_eq box27087_7_gram4_right_eq box27087_7_gram5_checked box27087_7_gram6_checked

def box27087_7_gram2 : Tree 12 := .split 0 0x0 3 7 (67545793703079) box27087_7_gram3 box27087_7_gram4
private theorem box27087_7_gram2_checked : box27087_7_gram2.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27087_7_gram2_run box27087_7_gram2_left_eq box27087_7_gram2_right_eq box27087_7_gram3_checked box27087_7_gram4_checked

private def box27087_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram1_right.bind (run row27087Orientation.signs 2 0x70919740))).map Grid.toRows)
private def box27087_7_gram9_run0 : Option (Grid 12) := box27087_7_gram9_run0Rows.map Grid.ofRows
private theorem box27087_7_gram9_run0_eq : (box27087_7_gram1_right.bind (run row27087Orientation.signs 2 0x70919740)) = box27087_7_gram9_run0 := by decide +kernel

private theorem box27087_7_gram9_run : box27087_7_gram1_right.bind (run row27087Orientation.signs 2 0x70919740) = box27087_7_gram9_run0 :=
  box27087_7_gram9_run0_eq

private def box27087_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram9_run0 0 0 3 7 (67545793703079) false).map Grid.toRows)
private def box27087_7_gram9_left : Option (Grid 12) := box27087_7_gram9_leftRows.map Grid.ofRows
private theorem box27087_7_gram9_left_eq : splitChild? row27087Orientation.signs box27087_7_gram9_run0 0 0 3 7 (67545793703079) false = box27087_7_gram9_left := by decide +kernel

private def box27087_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram9_run0 0 0 3 7 (67545793703079) true).map Grid.toRows)
private def box27087_7_gram9_right : Option (Grid 12) := box27087_7_gram9_rightRows.map Grid.ofRows
private theorem box27087_7_gram9_right_eq : splitChild? row27087Orientation.signs box27087_7_gram9_run0 0 0 3 7 (67545793703079) true = box27087_7_gram9_right := by decide +kernel

private def box27087_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram9_left.bind (run row27087Orientation.signs 12 0x532032a750a770a3a083a5738073a253a072709132707130))).map Grid.toRows)
private def box27087_7_gram10_run0 : Option (Grid 12) := box27087_7_gram10_run0Rows.map Grid.ofRows
private theorem box27087_7_gram10_run0_eq : (box27087_7_gram9_left.bind (run row27087Orientation.signs 12 0x532032a750a770a3a083a5738073a253a072709132707130)) = box27087_7_gram10_run0 := by decide +kernel

private theorem box27087_7_gram10_run : box27087_7_gram9_left.bind (run row27087Orientation.signs 12 0x532032a750a770a3a083a5738073a253a072709132707130) = box27087_7_gram10_run0 :=
  box27087_7_gram10_run0_eq

def box27087_7_gram10 : Tree 12 := .close 12 0x532032a750a770a3a083a5738073a253a072709132707130
private theorem box27087_7_gram10_checked : box27087_7_gram10.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box27087_7_gram10_run (by decide +kernel)

private def box27087_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram9_right.bind (run row27087Orientation.signs 4 0xa2533270a5738073))).map Grid.toRows)
private def box27087_7_gram11_run0 : Option (Grid 12) := box27087_7_gram11_run0Rows.map Grid.ofRows
private theorem box27087_7_gram11_run0_eq : (box27087_7_gram9_right.bind (run row27087Orientation.signs 4 0xa2533270a5738073)) = box27087_7_gram11_run0 := by decide +kernel

private theorem box27087_7_gram11_run : box27087_7_gram9_right.bind (run row27087Orientation.signs 4 0xa2533270a5738073) = box27087_7_gram11_run0 :=
  box27087_7_gram11_run0_eq

private def box27087_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram11_run0 0 0 0 7 (151517848436427) false).map Grid.toRows)
private def box27087_7_gram11_left : Option (Grid 12) := box27087_7_gram11_leftRows.map Grid.ofRows
private theorem box27087_7_gram11_left_eq : splitChild? row27087Orientation.signs box27087_7_gram11_run0 0 0 0 7 (151517848436427) false = box27087_7_gram11_left := by decide +kernel

private def box27087_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram11_run0 0 0 0 7 (151517848436427) true).map Grid.toRows)
private def box27087_7_gram11_right : Option (Grid 12) := box27087_7_gram11_rightRows.map Grid.ofRows
private theorem box27087_7_gram11_right_eq : splitChild? row27087Orientation.signs box27087_7_gram11_run0 0 0 0 7 (151517848436427) true = box27087_7_gram11_right := by decide +kernel

private def box27087_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram11_left.bind (run row27087Orientation.signs 12 0x704174a07480741071a4a04184a0a140a13080a3a0727430))).map Grid.toRows)
private def box27087_7_gram12_run0 : Option (Grid 12) := box27087_7_gram12_run0Rows.map Grid.ofRows
private theorem box27087_7_gram12_run0_eq : (box27087_7_gram11_left.bind (run row27087Orientation.signs 12 0x704174a07480741071a4a04184a0a140a13080a3a0727430)) = box27087_7_gram12_run0 := by decide +kernel

private theorem box27087_7_gram12_run : box27087_7_gram11_left.bind (run row27087Orientation.signs 12 0x704174a07480741071a4a04184a0a140a13080a3a0727430) = box27087_7_gram12_run0 :=
  box27087_7_gram12_run0_eq

def box27087_7_gram12 : Tree 12 := .close 12 0x704174a07480741071a4a04184a0a140a13080a3a0727430
private theorem box27087_7_gram12_checked : box27087_7_gram12.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box27087_7_gram12_run (by decide +kernel)

private def box27087_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram11_right.bind (run row27087Orientation.signs 15 0x732032a7a2533250a5405410508785a380a38073a072a532709132709740))).map Grid.toRows)
private def box27087_7_gram13_run0 : Option (Grid 12) := box27087_7_gram13_run0Rows.map Grid.ofRows
private theorem box27087_7_gram13_run0_eq : (box27087_7_gram11_right.bind (run row27087Orientation.signs 15 0x732032a7a2533250a5405410508785a380a38073a072a532709132709740)) = box27087_7_gram13_run0 := by decide +kernel

private theorem box27087_7_gram13_run : box27087_7_gram11_right.bind (run row27087Orientation.signs 15 0x732032a7a2533250a5405410508785a380a38073a072a532709132709740) = box27087_7_gram13_run0 :=
  box27087_7_gram13_run0_eq

def box27087_7_gram13 : Tree 12 := .close 15 0x732032a7a2533250a5405410508785a380a38073a072a532709132709740
private theorem box27087_7_gram13_checked : box27087_7_gram13.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box27087_7_gram13_run (by decide +kernel)

def box27087_7_gram11 : Tree 12 := .split 4 0xa2533270a5738073 0 7 (151517848436427) box27087_7_gram12 box27087_7_gram13
private theorem box27087_7_gram11_checked : box27087_7_gram11.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box27087_7_gram11_run box27087_7_gram11_left_eq box27087_7_gram11_right_eq box27087_7_gram12_checked box27087_7_gram13_checked

def box27087_7_gram9 : Tree 12 := .split 2 0x70919740 3 7 (67545793703079) box27087_7_gram10 box27087_7_gram11
private theorem box27087_7_gram9_checked : box27087_7_gram9.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27087_7_gram9_run box27087_7_gram9_left_eq box27087_7_gram9_right_eq box27087_7_gram10_checked box27087_7_gram11_checked

def box27087_7_gram1 : Tree 12 := .split 0 0x0 0 7 (109672292283769) box27087_7_gram2 box27087_7_gram9
private theorem box27087_7_gram1_checked : box27087_7_gram1.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27087_7_gram1_run box27087_7_gram1_left_eq box27087_7_gram1_right_eq box27087_7_gram2_checked box27087_7_gram9_checked

private def box27087_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram0_right.bind (run row27087Orientation.signs 5 0x92414231421021303275))).map Grid.toRows)
private def box27087_7_gram14_run0 : Option (Grid 12) := box27087_7_gram14_run0Rows.map Grid.ofRows
private theorem box27087_7_gram14_run0_eq : (box27087_7_gram0_right.bind (run row27087Orientation.signs 5 0x92414231421021303275)) = box27087_7_gram14_run0 := by decide +kernel

private theorem box27087_7_gram14_run : box27087_7_gram0_right.bind (run row27087Orientation.signs 5 0x92414231421021303275) = box27087_7_gram14_run0 :=
  box27087_7_gram14_run0_eq

private def box27087_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram14_run0 0 0 0 7 (119197671964303) false).map Grid.toRows)
private def box27087_7_gram14_left : Option (Grid 12) := box27087_7_gram14_leftRows.map Grid.ofRows
private theorem box27087_7_gram14_left_eq : splitChild? row27087Orientation.signs box27087_7_gram14_run0 0 0 0 7 (119197671964303) false = box27087_7_gram14_left := by decide +kernel

private def box27087_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram14_run0 0 0 0 7 (119197671964303) true).map Grid.toRows)
private def box27087_7_gram14_right : Option (Grid 12) := box27087_7_gram14_rightRows.map Grid.ofRows
private theorem box27087_7_gram14_right_eq : splitChild? row27087Orientation.signs box27087_7_gram14_run0 0 0 0 7 (119197671964303) true = box27087_7_gram14_right := by decide +kernel

private def box27087_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram14_left.bind (run row27087Orientation.signs 10 0x7032213032103270213032107032327021303210))).map Grid.toRows)
private def box27087_7_gram15_run0 : Option (Grid 12) := box27087_7_gram15_run0Rows.map Grid.ofRows
private theorem box27087_7_gram15_run0_eq : (box27087_7_gram14_left.bind (run row27087Orientation.signs 10 0x7032213032103270213032107032327021303210)) = box27087_7_gram15_run0 := by decide +kernel

private theorem box27087_7_gram15_run : box27087_7_gram14_left.bind (run row27087Orientation.signs 10 0x7032213032103270213032107032327021303210) = box27087_7_gram15_run0 :=
  box27087_7_gram15_run0_eq

private def box27087_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram15_run0 0 0 0 7 (83719508259006) false).map Grid.toRows)
private def box27087_7_gram15_left : Option (Grid 12) := box27087_7_gram15_leftRows.map Grid.ofRows
private theorem box27087_7_gram15_left_eq : splitChild? row27087Orientation.signs box27087_7_gram15_run0 0 0 0 7 (83719508259006) false = box27087_7_gram15_left := by decide +kernel

private def box27087_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram15_run0 0 0 0 7 (83719508259006) true).map Grid.toRows)
private def box27087_7_gram15_right : Option (Grid 12) := box27087_7_gram15_rightRows.map Grid.ofRows
private theorem box27087_7_gram15_right_eq : splitChild? row27087Orientation.signs box27087_7_gram15_run0 0 0 0 7 (83719508259006) true = box27087_7_gram15_right := by decide +kernel

private def box27087_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram15_left.bind (run row27087Orientation.signs 5 0x31203270703232703210))).map Grid.toRows)
private def box27087_7_gram16_run0 : Option (Grid 12) := box27087_7_gram16_run0Rows.map Grid.ofRows
private theorem box27087_7_gram16_run0_eq : (box27087_7_gram15_left.bind (run row27087Orientation.signs 5 0x31203270703232703210)) = box27087_7_gram16_run0 := by decide +kernel

private theorem box27087_7_gram16_run : box27087_7_gram15_left.bind (run row27087Orientation.signs 5 0x31203270703232703210) = box27087_7_gram16_run0 :=
  box27087_7_gram16_run0_eq

def box27087_7_gram16 : Tree 12 := .close 5 0x31203270703232703210
private theorem box27087_7_gram16_checked : box27087_7_gram16.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box27087_7_gram16_run (by decide +kernel)

private def box27087_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram15_right.bind (run row27087Orientation.signs 20 0x63203210a174605274a02130321021303210a130213050a3a253a072327097407340743071303210))).map Grid.toRows)
private def box27087_7_gram17_run0 : Option (Grid 12) := box27087_7_gram17_run0Rows.map Grid.ofRows
private theorem box27087_7_gram17_run0_eq : (box27087_7_gram15_right.bind (run row27087Orientation.signs 20 0x63203210a174605274a02130321021303210a130213050a3a253a072327097407340743071303210)) = box27087_7_gram17_run0 := by decide +kernel

private theorem box27087_7_gram17_run : box27087_7_gram15_right.bind (run row27087Orientation.signs 20 0x63203210a174605274a02130321021303210a130213050a3a253a072327097407340743071303210) = box27087_7_gram17_run0 :=
  box27087_7_gram17_run0_eq

private def box27087_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram17_run0 0 0 3 7 (137749968894934) false).map Grid.toRows)
private def box27087_7_gram17_left : Option (Grid 12) := box27087_7_gram17_leftRows.map Grid.ofRows
private theorem box27087_7_gram17_left_eq : splitChild? row27087Orientation.signs box27087_7_gram17_run0 0 0 3 7 (137749968894934) false = box27087_7_gram17_left := by decide +kernel

private def box27087_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram17_run0 0 0 3 7 (137749968894934) true).map Grid.toRows)
private def box27087_7_gram17_right : Option (Grid 12) := box27087_7_gram17_rightRows.map Grid.ofRows
private theorem box27087_7_gram17_right_eq : splitChild? row27087Orientation.signs box27087_7_gram17_run0 0 0 3 7 (137749968894934) true = box27087_7_gram17_right := by decide +kernel

private def box27087_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram17_left.bind (run row27087Orientation.signs 11 0xa041a17484a074a0a1408620827380738271a0417130))).map Grid.toRows)
private def box27087_7_gram18_run0 : Option (Grid 12) := box27087_7_gram18_run0Rows.map Grid.ofRows
private theorem box27087_7_gram18_run0_eq : (box27087_7_gram17_left.bind (run row27087Orientation.signs 11 0xa041a17484a074a0a1408620827380738271a0417130)) = box27087_7_gram18_run0 := by decide +kernel

private theorem box27087_7_gram18_run : box27087_7_gram17_left.bind (run row27087Orientation.signs 11 0xa041a17484a074a0a1408620827380738271a0417130) = box27087_7_gram18_run0 :=
  box27087_7_gram18_run0_eq

private def box27087_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram18_run0 0 0 0 7 (101458590111654) false).map Grid.toRows)
private def box27087_7_gram18_left : Option (Grid 12) := box27087_7_gram18_leftRows.map Grid.ofRows
private theorem box27087_7_gram18_left_eq : splitChild? row27087Orientation.signs box27087_7_gram18_run0 0 0 0 7 (101458590111654) false = box27087_7_gram18_left := by decide +kernel

private def box27087_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram18_run0 0 0 0 7 (101458590111654) true).map Grid.toRows)
private def box27087_7_gram18_right : Option (Grid 12) := box27087_7_gram18_rightRows.map Grid.ofRows
private theorem box27087_7_gram18_right_eq : splitChild? row27087Orientation.signs box27087_7_gram18_run0 0 0 0 7 (101458590111654) true = box27087_7_gram18_right := by decide +kernel

private def box27087_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram18_left.bind (run row27087Orientation.signs 28 0x926196212130321061a89174617497819281967164718621762174a0a140213061a88273814376a2a072978182718470a270327074307130))).map Grid.toRows)
private def box27087_7_gram19_run0 : Option (Grid 12) := box27087_7_gram19_run0Rows.map Grid.ofRows
private theorem box27087_7_gram19_run0_eq : (box27087_7_gram18_left.bind (run row27087Orientation.signs 28 0x926196212130321061a89174617497819281967164718621762174a0a140213061a88273814376a2a072978182718470a270327074307130)) = box27087_7_gram19_run0 := by decide +kernel

private theorem box27087_7_gram19_run : box27087_7_gram18_left.bind (run row27087Orientation.signs 28 0x926196212130321061a89174617497819281967164718621762174a0a140213061a88273814376a2a072978182718470a270327074307130) = box27087_7_gram19_run0 :=
  box27087_7_gram19_run0_eq

def box27087_7_gram19 : Tree 12 := .close 28 0x926196212130321061a89174617497819281967164718621762174a0a140213061a88273814376a2a072978182718470a270327074307130
private theorem box27087_7_gram19_checked : box27087_7_gram19.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box27087_7_gram19_run (by decide +kernel)

private def box27087_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram18_right.bind (run row27087Orientation.signs 32 0x70647653647263726072746276427691978196716471762174a0427061a842a78143a041862184a074a08270a1402130862061a8a17480738143a072847032707130))).map Grid.toRows)
private def box27087_7_gram20_run0 : Option (Grid 12) := box27087_7_gram20_run0Rows.map Grid.ofRows
private theorem box27087_7_gram20_run0_eq : (box27087_7_gram18_right.bind (run row27087Orientation.signs 32 0x70647653647263726072746276427691978196716471762174a0427061a842a78143a041862184a074a08270a1402130862061a8a17480738143a072847032707130)) = box27087_7_gram20_run0 := by decide +kernel

private def box27087_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram20_run0.bind (run row27087Orientation.signs 1 0x7064))).map Grid.toRows)
private def box27087_7_gram20_run32 : Option (Grid 12) := box27087_7_gram20_run32Rows.map Grid.ofRows
private theorem box27087_7_gram20_run32_eq : (box27087_7_gram20_run0.bind (run row27087Orientation.signs 1 0x7064)) = box27087_7_gram20_run32 := by decide +kernel

private theorem box27087_7_gram20_run : box27087_7_gram18_right.bind (run row27087Orientation.signs 33 0x70647653647263726072746276427691978196716471762174a0427061a842a78143a041862184a074a08270a1402130862061a8a17480738143a072847032707130) = box27087_7_gram20_run32 :=
  run_from_eq row27087Orientation.signs 32 1 0x70647653647263726072746276427691978196716471762174a0427061a842a78143a041862184a074a08270a1402130862061a8a17480738143a072847032707130 box27087_7_gram20_run0_eq (box27087_7_gram20_run32_eq)

def box27087_7_gram20 : Tree 12 := .close 33 0x70647653647263726072746276427691978196716471762174a0427061a842a78143a041862184a074a08270a1402130862061a8a17480738143a072847032707130
private theorem box27087_7_gram20_checked : box27087_7_gram20.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box27087_7_gram20_run (by decide +kernel)

def box27087_7_gram18 : Tree 12 := .split 11 0xa041a17484a074a0a1408620827380738271a0417130 0 7 (101458590111654) box27087_7_gram19 box27087_7_gram20
private theorem box27087_7_gram18_checked : box27087_7_gram18.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box27087_7_gram18_run box27087_7_gram18_left_eq box27087_7_gram18_right_eq box27087_7_gram19_checked box27087_7_gram20_checked

private def box27087_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram17_right.bind (run row27087Orientation.signs 23 0x91626152928196717621213061a792b63275b265917465a3a5738273527376535372635297813270a14074307130))).map Grid.toRows)
private def box27087_7_gram21_run0 : Option (Grid 12) := box27087_7_gram21_run0Rows.map Grid.ofRows
private theorem box27087_7_gram21_run0_eq : (box27087_7_gram17_right.bind (run row27087Orientation.signs 23 0x91626152928196717621213061a792b63275b265917465a3a5738273527376535372635297813270a14074307130)) = box27087_7_gram21_run0 := by decide +kernel

private theorem box27087_7_gram21_run : box27087_7_gram17_right.bind (run row27087Orientation.signs 23 0x91626152928196717621213061a792b63275b265917465a3a5738273527376535372635297813270a14074307130) = box27087_7_gram21_run0 :=
  box27087_7_gram21_run0_eq

def box27087_7_gram21 : Tree 12 := .close 23 0x91626152928196717621213061a792b63275b265917465a3a5738273527376535372635297813270a14074307130
private theorem box27087_7_gram21_checked : box27087_7_gram21.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box27087_7_gram21_run (by decide +kernel)

def box27087_7_gram17 : Tree 12 := .split 20 0x63203210a174605274a02130321021303210a130213050a3a253a072327097407340743071303210 3 7 (137749968894934) box27087_7_gram18 box27087_7_gram21
private theorem box27087_7_gram17_checked : box27087_7_gram17.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box27087_7_gram17_run box27087_7_gram17_left_eq box27087_7_gram17_right_eq box27087_7_gram18_checked box27087_7_gram21_checked

def box27087_7_gram15 : Tree 12 := .split 10 0x7032213032103270213032107032327021303210 0 7 (83719508259006) box27087_7_gram16 box27087_7_gram17
private theorem box27087_7_gram15_checked : box27087_7_gram15.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box27087_7_gram15_run box27087_7_gram15_left_eq box27087_7_gram15_right_eq box27087_7_gram16_checked box27087_7_gram17_checked

private def box27087_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram14_right.bind (run row27087Orientation.signs 5 0x60727091978197407130))).map Grid.toRows)
private def box27087_7_gram22_run0 : Option (Grid 12) := box27087_7_gram22_run0Rows.map Grid.ofRows
private theorem box27087_7_gram22_run0_eq : (box27087_7_gram14_right.bind (run row27087Orientation.signs 5 0x60727091978197407130)) = box27087_7_gram22_run0 := by decide +kernel

private theorem box27087_7_gram22_run : box27087_7_gram14_right.bind (run row27087Orientation.signs 5 0x60727091978197407130) = box27087_7_gram22_run0 :=
  box27087_7_gram22_run0_eq

private def box27087_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram22_run0 0 0 0 7 (155227224285890) false).map Grid.toRows)
private def box27087_7_gram22_left : Option (Grid 12) := box27087_7_gram22_leftRows.map Grid.ofRows
private theorem box27087_7_gram22_left_eq : splitChild? row27087Orientation.signs box27087_7_gram22_run0 0 0 0 7 (155227224285890) false = box27087_7_gram22_left := by decide +kernel

private def box27087_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram22_run0 0 0 0 7 (155227224285890) true).map Grid.toRows)
private def box27087_7_gram22_right : Option (Grid 12) := box27087_7_gram22_rightRows.map Grid.ofRows
private theorem box27087_7_gram22_right_eq : splitChild? row27087Orientation.signs box27087_7_gram22_run0 0 0 0 7 (155227224285890) true = box27087_7_gram22_right := by decide +kernel

private def box27087_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram22_left.bind (run row27087Orientation.signs 11 0x605254a1a571a140a041a130a17480a3a07274307130))).map Grid.toRows)
private def box27087_7_gram23_run0 : Option (Grid 12) := box27087_7_gram23_run0Rows.map Grid.ofRows
private theorem box27087_7_gram23_run0_eq : (box27087_7_gram22_left.bind (run row27087Orientation.signs 11 0x605254a1a571a140a041a130a17480a3a07274307130)) = box27087_7_gram23_run0 := by decide +kernel

private theorem box27087_7_gram23_run : box27087_7_gram22_left.bind (run row27087Orientation.signs 11 0x605254a1a571a140a041a130a17480a3a07274307130) = box27087_7_gram23_run0 :=
  box27087_7_gram23_run0_eq

private def box27087_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram23_run0 0 0 3 7 (142832181484064) false).map Grid.toRows)
private def box27087_7_gram23_left : Option (Grid 12) := box27087_7_gram23_leftRows.map Grid.ofRows
private theorem box27087_7_gram23_left_eq : splitChild? row27087Orientation.signs box27087_7_gram23_run0 0 0 3 7 (142832181484064) false = box27087_7_gram23_left := by decide +kernel

private def box27087_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram23_run0 0 0 3 7 (142832181484064) true).map Grid.toRows)
private def box27087_7_gram23_right : Option (Grid 12) := box27087_7_gram23_rightRows.map Grid.ofRows
private theorem box27087_7_gram23_right_eq : splitChild? row27087Orientation.signs box27087_7_gram23_run0 0 0 3 7 (142832181484064) true = box27087_7_gram23_right := by decide +kernel

private def box27087_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram23_left.bind (run row27087Orientation.signs 29 0x61a88620814380436052a041504184a054a082708430a1748043a07284a074a0a28082708043a07284a0a0415087a1748073a253804384a074a0))).map Grid.toRows)
private def box27087_7_gram24_run0 : Option (Grid 12) := box27087_7_gram24_run0Rows.map Grid.ofRows
private theorem box27087_7_gram24_run0_eq : (box27087_7_gram23_left.bind (run row27087Orientation.signs 29 0x61a88620814380436052a041504184a054a082708430a1748043a07284a074a0a28082708043a07284a0a0415087a1748073a253804384a074a0)) = box27087_7_gram24_run0 := by decide +kernel

private theorem box27087_7_gram24_run : box27087_7_gram23_left.bind (run row27087Orientation.signs 29 0x61a88620814380436052a041504184a054a082708430a1748043a07284a074a0a28082708043a07284a0a0415087a1748073a253804384a074a0) = box27087_7_gram24_run0 :=
  box27087_7_gram24_run0_eq

private def box27087_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram24_run0 0 0 0 7 (137212448125096) false).map Grid.toRows)
private def box27087_7_gram24_left : Option (Grid 12) := box27087_7_gram24_leftRows.map Grid.ofRows
private theorem box27087_7_gram24_left_eq : splitChild? row27087Orientation.signs box27087_7_gram24_run0 0 0 0 7 (137212448125096) false = box27087_7_gram24_left := by decide +kernel

private def box27087_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_7_gram24_run0 0 0 0 7 (137212448125096) true).map Grid.toRows)
private def box27087_7_gram24_right : Option (Grid 12) := box27087_7_gram24_rightRows.map Grid.ofRows
private theorem box27087_7_gram24_right_eq : splitChild? row27087Orientation.signs box27087_7_gram24_run0 0 0 0 7 (137212448125096) true = box27087_7_gram24_right := by decide +kernel

private def box27087_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram24_left.bind (run row27087Orientation.signs 30 0x506465735473647263726072746276427691978164715041762174a054a04270714061a842a750878143a072862184a074a02180847082703270a140))).map Grid.toRows)
private def box27087_7_gram25_run0 : Option (Grid 12) := box27087_7_gram25_run0Rows.map Grid.ofRows
private theorem box27087_7_gram25_run0_eq : (box27087_7_gram24_left.bind (run row27087Orientation.signs 30 0x506465735473647263726072746276427691978164715041762174a054a04270714061a842a750878143a072862184a074a02180847082703270a140)) = box27087_7_gram25_run0 := by decide +kernel

private theorem box27087_7_gram25_run : box27087_7_gram24_left.bind (run row27087Orientation.signs 30 0x506465735473647263726072746276427691978164715041762174a054a04270714061a842a750878143a072862184a074a02180847082703270a140) = box27087_7_gram25_run0 :=
  box27087_7_gram25_run0_eq

def box27087_7_gram25 : Tree 12 := .close 30 0x506465735473647263726072746276427691978164715041762174a054a04270714061a842a750878143a072862184a074a02180847082703270a140
private theorem box27087_7_gram25_checked : box27087_7_gram25.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box27087_7_gram25_run (by decide +kernel)

private def box27087_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram24_right.bind (run row27087Orientation.signs 4 0x108771a4a1407430))).map Grid.toRows)
private def box27087_7_gram26_run0 : Option (Grid 12) := box27087_7_gram26_run0Rows.map Grid.ofRows
private theorem box27087_7_gram26_run0_eq : (box27087_7_gram24_right.bind (run row27087Orientation.signs 4 0x108771a4a1407430)) = box27087_7_gram26_run0 := by decide +kernel

private theorem box27087_7_gram26_run : box27087_7_gram24_right.bind (run row27087Orientation.signs 4 0x108771a4a1407430) = box27087_7_gram26_run0 :=
  box27087_7_gram26_run0_eq

def box27087_7_gram26 : Tree 12 := .close 4 0x108771a4a1407430
private theorem box27087_7_gram26_checked : box27087_7_gram26.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box27087_7_gram26_run (by decide +kernel)

def box27087_7_gram24 : Tree 12 := .split 29 0x61a88620814380436052a041504184a054a082708430a1748043a07284a074a0a28082708043a07284a0a0415087a1748073a253804384a074a0 0 7 (137212448125096) box27087_7_gram25 box27087_7_gram26
private theorem box27087_7_gram24_checked : box27087_7_gram24.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box27087_7_gram24_run box27087_7_gram24_left_eq box27087_7_gram24_right_eq box27087_7_gram25_checked box27087_7_gram26_checked

private def box27087_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram23_right.bind (run row27087Orientation.signs 25 0x916261529281967192718271527176212130321061a732756175917465a3a573635297813271218082707430713063203210))).map Grid.toRows)
private def box27087_7_gram27_run0 : Option (Grid 12) := box27087_7_gram27_run0Rows.map Grid.ofRows
private theorem box27087_7_gram27_run0_eq : (box27087_7_gram23_right.bind (run row27087Orientation.signs 25 0x916261529281967192718271527176212130321061a732756175917465a3a573635297813271218082707430713063203210)) = box27087_7_gram27_run0 := by decide +kernel

private theorem box27087_7_gram27_run : box27087_7_gram23_right.bind (run row27087Orientation.signs 25 0x916261529281967192718271527176212130321061a732756175917465a3a573635297813271218082707430713063203210) = box27087_7_gram27_run0 :=
  box27087_7_gram27_run0_eq

def box27087_7_gram27 : Tree 12 := .close 25 0x916261529281967192718271527176212130321061a732756175917465a3a573635297813271218082707430713063203210
private theorem box27087_7_gram27_checked : box27087_7_gram27.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box27087_7_gram27_run (by decide +kernel)

def box27087_7_gram23 : Tree 12 := .split 11 0x605254a1a571a140a041a130a17480a3a07274307130 3 7 (142832181484064) box27087_7_gram24 box27087_7_gram27
private theorem box27087_7_gram23_checked : box27087_7_gram23.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box27087_7_gram23_run box27087_7_gram23_left_eq box27087_7_gram23_right_eq box27087_7_gram24_checked box27087_7_gram27_checked

private def box27087_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_7_gram22_right.bind (run row27087Orientation.signs 7 0x742042a774314270743071307410))).map Grid.toRows)
private def box27087_7_gram28_run0 : Option (Grid 12) := box27087_7_gram28_run0Rows.map Grid.ofRows
private theorem box27087_7_gram28_run0_eq : (box27087_7_gram22_right.bind (run row27087Orientation.signs 7 0x742042a774314270743071307410)) = box27087_7_gram28_run0 := by decide +kernel

private theorem box27087_7_gram28_run : box27087_7_gram22_right.bind (run row27087Orientation.signs 7 0x742042a774314270743071307410) = box27087_7_gram28_run0 :=
  box27087_7_gram28_run0_eq

def box27087_7_gram28 : Tree 12 := .close 7 0x742042a774314270743071307410
private theorem box27087_7_gram28_checked : box27087_7_gram28.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box27087_7_gram28_run (by decide +kernel)

def box27087_7_gram22 : Tree 12 := .split 5 0x60727091978197407130 0 7 (155227224285890) box27087_7_gram23 box27087_7_gram28
private theorem box27087_7_gram22_checked : box27087_7_gram22.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box27087_7_gram22_run box27087_7_gram22_left_eq box27087_7_gram22_right_eq box27087_7_gram23_checked box27087_7_gram28_checked

def box27087_7_gram14 : Tree 12 := .split 5 0x92414231421021303275 0 7 (119197671964303) box27087_7_gram15 box27087_7_gram22
private theorem box27087_7_gram14_checked : box27087_7_gram14.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27087_7_gram14_run box27087_7_gram14_left_eq box27087_7_gram14_right_eq box27087_7_gram15_checked box27087_7_gram22_checked

def box27087_7_gram0 : Tree 12 := .split 6 0xa2533210a043615290412150 3 7 (113944985933378) box27087_7_gram1 box27087_7_gram14
private theorem box27087_7_gram0_checked : box27087_7_gram0.checkToFrom row27087Orientation.signs (fun _ => false) box27087_7_start = true :=
  Tree.checkToFrom_split_eq box27087_7_gram0_run box27087_7_gram0_left_eq box27087_7_gram0_right_eq box27087_7_gram1_checked box27087_7_gram14_checked

def box27087_7 : CoherenceTree 12 := .box box27087_7_gram0

theorem box27087_7_checked : box27087_7.withAngles row27087Pattern row27087Orientation.signs row27087Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27087Pattern) (s := row27087Orientation.signs) (cuts := row27087Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27087_7_gram0)
    box27087_7_start_eq box27087_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
