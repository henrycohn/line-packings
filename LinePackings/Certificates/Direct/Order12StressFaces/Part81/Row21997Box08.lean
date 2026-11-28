module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21997 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21997_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21997Pattern row21997Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box21997_8_start : Option (Grid 12) := box21997_8_startRows.map Grid.ofRows
private theorem box21997_8_start_eq : (some (angleStart row21997Pattern row21997Cuts (208221114021707, 208590549928640))) = box21997_8_start := by decide +kernel

private def box21997_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_start.bind (run row21997Orientation.signs 13 0x2153715221303210b295718595b3b09395839283215321303210))).map Grid.toRows)
private def box21997_8_gram0_run0 : Option (Grid 12) := box21997_8_gram0_run0Rows.map Grid.ofRows
private theorem box21997_8_gram0_run0_eq : (box21997_8_start.bind (run row21997Orientation.signs 13 0x2153715221303210b295718595b3b09395839283215321303210)) = box21997_8_gram0_run0 := by decide +kernel

private theorem box21997_8_gram0_run : box21997_8_start.bind (run row21997Orientation.signs 13 0x2153715221303210b295718595b3b09395839283215321303210) = box21997_8_gram0_run0 :=
  box21997_8_gram0_run0_eq

private def box21997_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_8_gram0_run0 0 0 1 11 (111699675427551) false).map Grid.toRows)
private def box21997_8_gram0_left : Option (Grid 12) := box21997_8_gram0_leftRows.map Grid.ofRows
private theorem box21997_8_gram0_left_eq : splitChild? row21997Orientation.signs box21997_8_gram0_run0 0 0 1 11 (111699675427551) false = box21997_8_gram0_left := by decide +kernel

private def box21997_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_8_gram0_run0 0 0 1 11 (111699675427551) true).map Grid.toRows)
private def box21997_8_gram0_right : Option (Grid 12) := box21997_8_gram0_rightRows.map Grid.ofRows
private theorem box21997_8_gram0_right_eq : splitChild? row21997Orientation.signs box21997_8_gram0_run0 0 0 1 11 (111699675427551) true = box21997_8_gram0_right := by decide +kernel

private def box21997_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram0_left.bind (run row21997Orientation.signs 7 0xb2312130321021b5b25321303210))).map Grid.toRows)
private def box21997_8_gram1_run0 : Option (Grid 12) := box21997_8_gram1_run0Rows.map Grid.ofRows
private theorem box21997_8_gram1_run0_eq : (box21997_8_gram0_left.bind (run row21997Orientation.signs 7 0xb2312130321021b5b25321303210)) = box21997_8_gram1_run0 := by decide +kernel

private theorem box21997_8_gram1_run : box21997_8_gram0_left.bind (run row21997Orientation.signs 7 0xb2312130321021b5b25321303210) = box21997_8_gram1_run0 :=
  box21997_8_gram1_run0_eq

def box21997_8_gram1 : Tree 12 := .close 7 0xb2312130321021b5b25321303210
private theorem box21997_8_gram1_checked : box21997_8_gram1.checkToFrom row21997Orientation.signs (fun _ => false) box21997_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box21997_8_gram1_run (by decide +kernel)

private def box21997_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram0_right.bind (run row21997Orientation.signs 4 0xb0838091502191b5))).map Grid.toRows)
private def box21997_8_gram2_run0 : Option (Grid 12) := box21997_8_gram2_run0Rows.map Grid.ofRows
private theorem box21997_8_gram2_run0_eq : (box21997_8_gram0_right.bind (run row21997Orientation.signs 4 0xb0838091502191b5)) = box21997_8_gram2_run0 := by decide +kernel

private theorem box21997_8_gram2_run : box21997_8_gram0_right.bind (run row21997Orientation.signs 4 0xb0838091502191b5) = box21997_8_gram2_run0 :=
  box21997_8_gram2_run0_eq

private def box21997_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_8_gram2_run0 0 0 1 11 (136920443080656) false).map Grid.toRows)
private def box21997_8_gram2_left : Option (Grid 12) := box21997_8_gram2_leftRows.map Grid.ofRows
private theorem box21997_8_gram2_left_eq : splitChild? row21997Orientation.signs box21997_8_gram2_run0 0 0 1 11 (136920443080656) false = box21997_8_gram2_left := by decide +kernel

private def box21997_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_8_gram2_run0 0 0 1 11 (136920443080656) true).map Grid.toRows)
private def box21997_8_gram2_right : Option (Grid 12) := box21997_8_gram2_rightRows.map Grid.ofRows
private theorem box21997_8_gram2_right_eq : splitChild? row21997Orientation.signs box21997_8_gram2_run0 0 0 1 11 (136920443080656) true = box21997_8_gram2_right := by decide +kernel

private def box21997_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram2_left.bind (run row21997Orientation.signs 27 0x21b5b2532130321021b5b2532130321021b5b25321303210a09721b5b253709171902130321021b59083b25370912130321080b3b051))).map Grid.toRows)
private def box21997_8_gram3_run0 : Option (Grid 12) := box21997_8_gram3_run0Rows.map Grid.ofRows
private theorem box21997_8_gram3_run0_eq : (box21997_8_gram2_left.bind (run row21997Orientation.signs 27 0x21b5b2532130321021b5b2532130321021b5b25321303210a09721b5b253709171902130321021b59083b25370912130321080b3b051)) = box21997_8_gram3_run0 := by decide +kernel

private theorem box21997_8_gram3_run : box21997_8_gram2_left.bind (run row21997Orientation.signs 27 0x21b5b2532130321021b5b2532130321021b5b25321303210a09721b5b253709171902130321021b59083b25370912130321080b3b051) = box21997_8_gram3_run0 :=
  box21997_8_gram3_run0_eq

private def box21997_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_8_gram3_run0 0 0 1 11 (124310059254103) false).map Grid.toRows)
private def box21997_8_gram3_left : Option (Grid 12) := box21997_8_gram3_leftRows.map Grid.ofRows
private theorem box21997_8_gram3_left_eq : splitChild? row21997Orientation.signs box21997_8_gram3_run0 0 0 1 11 (124310059254103) false = box21997_8_gram3_left := by decide +kernel

private def box21997_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_8_gram3_run0 0 0 1 11 (124310059254103) true).map Grid.toRows)
private def box21997_8_gram3_right : Option (Grid 12) := box21997_8_gram3_rightRows.map Grid.ofRows
private theorem box21997_8_gram3_right_eq : splitChild? row21997Orientation.signs box21997_8_gram3_run0 0 0 1 11 (124310059254103) true = box21997_8_gram3_right := by decide +kernel

private def box21997_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram3_left.bind (run row21997Orientation.signs 32 0x32b8329882a7a864b264a2649264a8b394b384b343b142b18691b4918491b251a341a6b0a3b043b0b4a0b6909460a64021303210a197a097429621b561a4a364a164a06492b39183b25361b260b270919781b2514031a9b0a6b094b043b0b4a0b69071902130321097b8a197a09721b5718591b381b39083b25360b27082b732a091b251403143b0b4a0b690a190719082309130813021308410321073b8a09721b582b390b380b370b3b253b732b491a091b251b03121303210a19791b521b5738595b385b3b25353b1b051502121303210))).map Grid.toRows)
private def box21997_8_gram4_run0 : Option (Grid 12) := box21997_8_gram4_run0Rows.map Grid.ofRows
private theorem box21997_8_gram4_run0_eq : (box21997_8_gram3_left.bind (run row21997Orientation.signs 32 0x32b8329882a7a864b264a2649264a8b394b384b343b142b18691b4918491b251a341a6b0a3b043b0b4a0b6909460a64021303210a197a097429621b561a4a364a164a06492b39183b25361b260b270919781b2514031a9b0a6b094b043b0b4a0b69071902130321097b8a197a09721b5718591b381b39083b25360b27082b732a091b251403143b0b4a0b690a190719082309130813021308410321073b8a09721b582b390b380b370b3b253b732b491a091b251b03121303210a19791b521b5738595b385b3b25353b1b051502121303210)) = box21997_8_gram4_run0 := by decide +kernel

private def box21997_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram4_run0.bind (run row21997Orientation.signs 32 0x32b8329882a7a864b264a2649264a8b394b384b343b142b18691b4918491b251a341a6b0a3b043b0b4a0b6909460a64021303210a197a097429621b561a4a364a164a06492b39183b25361b260b270919781b2514031a9b0a6b094b043b0b4a0b69071902130321097b8a197a09721b5718591b381b39083b25360b27082b732a091b251403143b0b4a0b690a19071908230))).map Grid.toRows)
private def box21997_8_gram4_run32 : Option (Grid 12) := box21997_8_gram4_run32Rows.map Grid.ofRows
private theorem box21997_8_gram4_run32_eq : (box21997_8_gram4_run0.bind (run row21997Orientation.signs 32 0x32b8329882a7a864b264a2649264a8b394b384b343b142b18691b4918491b251a341a6b0a3b043b0b4a0b6909460a64021303210a197a097429621b561a4a364a164a06492b39183b25361b260b270919781b2514031a9b0a6b094b043b0b4a0b69071902130321097b8a197a09721b5718591b381b39083b25360b27082b732a091b251403143b0b4a0b690a19071908230)) = box21997_8_gram4_run32 := by decide +kernel

private def box21997_8_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram4_run32.bind (run row21997Orientation.signs 32 0x32b8329882a7a864b264a2649264a8b394b384b343b142b18691b4918491b251a341a6b0a3b043b0b4a0b6909460a64021303210a197a097429621b561a4a364a164a06492b39183b25361b260b270919781))).map Grid.toRows)
private def box21997_8_gram4_run64 : Option (Grid 12) := box21997_8_gram4_run64Rows.map Grid.ofRows
private theorem box21997_8_gram4_run64_eq : (box21997_8_gram4_run32.bind (run row21997Orientation.signs 32 0x32b8329882a7a864b264a2649264a8b394b384b343b142b18691b4918491b251a341a6b0a3b043b0b4a0b6909460a64021303210a197a097429621b561a4a364a164a06492b39183b25361b260b270919781)) = box21997_8_gram4_run64 := by decide +kernel

private def box21997_8_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram4_run64.bind (run row21997Orientation.signs 9 0x32b8329882a7a864b264a2649264a8b394b3))).map Grid.toRows)
private def box21997_8_gram4_run96 : Option (Grid 12) := box21997_8_gram4_run96Rows.map Grid.ofRows
private theorem box21997_8_gram4_run96_eq : (box21997_8_gram4_run64.bind (run row21997Orientation.signs 9 0x32b8329882a7a864b264a2649264a8b394b3)) = box21997_8_gram4_run96 := by decide +kernel

private theorem box21997_8_gram4_run : box21997_8_gram3_left.bind (run row21997Orientation.signs 105 0x32b8329882a7a864b264a2649264a8b394b384b343b142b18691b4918491b251a341a6b0a3b043b0b4a0b6909460a64021303210a197a097429621b561a4a364a164a06492b39183b25361b260b270919781b2514031a9b0a6b094b043b0b4a0b69071902130321097b8a197a09721b5718591b381b39083b25360b27082b732a091b251403143b0b4a0b690a190719082309130813021308410321073b8a09721b582b390b380b370b3b253b732b491a091b251b03121303210a19791b521b5738595b385b3b25353b1b051502121303210) = box21997_8_gram4_run96 :=
  run_from_eq row21997Orientation.signs 32 73 0x32b8329882a7a864b264a2649264a8b394b384b343b142b18691b4918491b251a341a6b0a3b043b0b4a0b6909460a64021303210a197a097429621b561a4a364a164a06492b39183b25361b260b270919781b2514031a9b0a6b094b043b0b4a0b69071902130321097b8a197a09721b5718591b381b39083b25360b27082b732a091b251403143b0b4a0b690a190719082309130813021308410321073b8a09721b582b390b380b370b3b253b732b491a091b251b03121303210a19791b521b5738595b385b3b25353b1b051502121303210 box21997_8_gram4_run0_eq (run_from_eq row21997Orientation.signs 32 41 0x32b8329882a7a864b264a2649264a8b394b384b343b142b18691b4918491b251a341a6b0a3b043b0b4a0b6909460a64021303210a197a097429621b561a4a364a164a06492b39183b25361b260b270919781b2514031a9b0a6b094b043b0b4a0b69071902130321097b8a197a09721b5718591b381b39083b25360b27082b732a091b251403143b0b4a0b690a19071908230 box21997_8_gram4_run32_eq (run_from_eq row21997Orientation.signs 32 9 0x32b8329882a7a864b264a2649264a8b394b384b343b142b18691b4918491b251a341a6b0a3b043b0b4a0b6909460a64021303210a197a097429621b561a4a364a164a06492b39183b25361b260b270919781 box21997_8_gram4_run64_eq (box21997_8_gram4_run96_eq)))

def box21997_8_gram4 : Tree 12 := .close 105 0x32b8329882a7a864b264a2649264a8b394b384b343b142b18691b4918491b251a341a6b0a3b043b0b4a0b6909460a64021303210a197a097429621b561a4a364a164a06492b39183b25361b260b270919781b2514031a9b0a6b094b043b0b4a0b69071902130321097b8a197a09721b5718591b381b39083b25360b27082b732a091b251403143b0b4a0b690a190719082309130813021308410321073b8a09721b582b390b380b370b3b253b732b491a091b251b03121303210a19791b521b5738595b385b3b25353b1b051502121303210
private theorem box21997_8_gram4_checked : box21997_8_gram4.checkToFrom row21997Orientation.signs (fun _ => false) box21997_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box21997_8_gram4_run (by decide +kernel)

private def box21997_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram3_right.bind (run row21997Orientation.signs 1 0x50b1))).map Grid.toRows)
private def box21997_8_gram5_run0 : Option (Grid 12) := box21997_8_gram5_run0Rows.map Grid.ofRows
private theorem box21997_8_gram5_run0_eq : (box21997_8_gram3_right.bind (run row21997Orientation.signs 1 0x50b1)) = box21997_8_gram5_run0 := by decide +kernel

private theorem box21997_8_gram5_run : box21997_8_gram3_right.bind (run row21997Orientation.signs 1 0x50b1) = box21997_8_gram5_run0 :=
  box21997_8_gram5_run0_eq

private def box21997_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_8_gram5_run0 0 0 1 11 (130615251167379) false).map Grid.toRows)
private def box21997_8_gram5_left : Option (Grid 12) := box21997_8_gram5_leftRows.map Grid.ofRows
private theorem box21997_8_gram5_left_eq : splitChild? row21997Orientation.signs box21997_8_gram5_run0 0 0 1 11 (130615251167379) false = box21997_8_gram5_left := by decide +kernel

private def box21997_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_8_gram5_run0 0 0 1 11 (130615251167379) true).map Grid.toRows)
private def box21997_8_gram5_right : Option (Grid 12) := box21997_8_gram5_rightRows.map Grid.ofRows
private theorem box21997_8_gram5_right_eq : splitChild? row21997Orientation.signs box21997_8_gram5_run0 0 0 1 11 (130615251167379) true = box21997_8_gram5_right := by decide +kernel

private def box21997_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram5_left.bind (run row21997Orientation.signs 24 0x3210b253a19021303210a09721b59083b253a091709121303210a19791b521b5718595b385b380b3b25353b1b051b031))).map Grid.toRows)
private def box21997_8_gram6_run0 : Option (Grid 12) := box21997_8_gram6_run0Rows.map Grid.ofRows
private theorem box21997_8_gram6_run0_eq : (box21997_8_gram5_left.bind (run row21997Orientation.signs 24 0x3210b253a19021303210a09721b59083b253a091709121303210a19791b521b5718595b385b380b3b25353b1b051b031)) = box21997_8_gram6_run0 := by decide +kernel

private theorem box21997_8_gram6_run : box21997_8_gram5_left.bind (run row21997Orientation.signs 24 0x3210b253a19021303210a09721b59083b253a091709121303210a19791b521b5718595b385b380b3b25353b1b051b031) = box21997_8_gram6_run0 :=
  box21997_8_gram6_run0_eq

private def box21997_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_8_gram6_run0 0 0 1 11 (127462655210741) false).map Grid.toRows)
private def box21997_8_gram6_left : Option (Grid 12) := box21997_8_gram6_leftRows.map Grid.ofRows
private theorem box21997_8_gram6_left_eq : splitChild? row21997Orientation.signs box21997_8_gram6_run0 0 0 1 11 (127462655210741) false = box21997_8_gram6_left := by decide +kernel

private def box21997_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_8_gram6_run0 0 0 1 11 (127462655210741) true).map Grid.toRows)
private def box21997_8_gram6_right : Option (Grid 12) := box21997_8_gram6_rightRows.map Grid.ofRows
private theorem box21997_8_gram6_right_eq : splitChild? row21997Orientation.signs box21997_8_gram6_run0 0 0 1 11 (127462655210741) true = box21997_8_gram6_right := by decide +kernel

private def box21997_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram6_left.bind (run row21997Orientation.signs 25 0x60b2b690a1902130a0979083b253a0917091b4a0321091b521b57385718595b385b381b380b3b25360b253b1b051b031b690))).map Grid.toRows)
private def box21997_8_gram7_run0 : Option (Grid 12) := box21997_8_gram7_run0Rows.map Grid.ofRows
private theorem box21997_8_gram7_run0_eq : (box21997_8_gram6_left.bind (run row21997Orientation.signs 25 0x60b2b690a1902130a0979083b253a0917091b4a0321091b521b57385718595b385b381b380b3b25360b253b1b051b031b690)) = box21997_8_gram7_run0 := by decide +kernel

private theorem box21997_8_gram7_run : box21997_8_gram6_left.bind (run row21997Orientation.signs 25 0x60b2b690a1902130a0979083b253a0917091b4a0321091b521b57385718595b385b381b380b3b25360b253b1b051b031b690) = box21997_8_gram7_run0 :=
  box21997_8_gram7_run0_eq

private def box21997_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_8_gram7_run0 0 0 1 11 (125886357232422) false).map Grid.toRows)
private def box21997_8_gram7_left : Option (Grid 12) := box21997_8_gram7_leftRows.map Grid.ofRows
private theorem box21997_8_gram7_left_eq : splitChild? row21997Orientation.signs box21997_8_gram7_run0 0 0 1 11 (125886357232422) false = box21997_8_gram7_left := by decide +kernel

private def box21997_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_8_gram7_run0 0 0 1 11 (125886357232422) true).map Grid.toRows)
private def box21997_8_gram7_right : Option (Grid 12) := box21997_8_gram7_rightRows.map Grid.ofRows
private theorem box21997_8_gram7_right_eq : splitChild? row21997Orientation.signs box21997_8_gram7_run0 0 0 1 11 (125886357232422) true = box21997_8_gram7_right := by decide +kernel

private def box21997_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram7_left.bind (run row21997Orientation.signs 32 0x219661a4a694a16492b391b3b25361b2946242b1b491b251a9b0a6b094b032b0a1b0b4a0b6909460213092103210a09791b521b5978595b385b392b391b390b3b253705360b2753253b1a0b150b140b1b031b690))).map Grid.toRows)
private def box21997_8_gram8_run0 : Option (Grid 12) := box21997_8_gram8_run0Rows.map Grid.ofRows
private theorem box21997_8_gram8_run0_eq : (box21997_8_gram7_left.bind (run row21997Orientation.signs 32 0x219661a4a694a16492b391b3b25361b2946242b1b491b251a9b0a6b094b032b0a1b0b4a0b6909460213092103210a09791b521b5978595b385b392b391b390b3b253705360b2753253b1a0b150b140b1b031b690)) = box21997_8_gram8_run0 := by decide +kernel

private def box21997_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram8_run0.bind (run row21997Orientation.signs 10 0x219661a4a694a16492b391b3b25361b2946242b1))).map Grid.toRows)
private def box21997_8_gram8_run32 : Option (Grid 12) := box21997_8_gram8_run32Rows.map Grid.ofRows
private theorem box21997_8_gram8_run32_eq : (box21997_8_gram8_run0.bind (run row21997Orientation.signs 10 0x219661a4a694a16492b391b3b25361b2946242b1)) = box21997_8_gram8_run32 := by decide +kernel

private theorem box21997_8_gram8_run : box21997_8_gram7_left.bind (run row21997Orientation.signs 42 0x219661a4a694a16492b391b3b25361b2946242b1b491b251a9b0a6b094b032b0a1b0b4a0b6909460213092103210a09791b521b5978595b385b392b391b390b3b253705360b2753253b1a0b150b140b1b031b690) = box21997_8_gram8_run32 :=
  run_from_eq row21997Orientation.signs 32 10 0x219661a4a694a16492b391b3b25361b2946242b1b491b251a9b0a6b094b032b0a1b0b4a0b6909460213092103210a09791b521b5978595b385b392b391b390b3b253705360b2753253b1a0b150b140b1b031b690 box21997_8_gram8_run0_eq (box21997_8_gram8_run32_eq)

def box21997_8_gram8 : Tree 12 := .close 42 0x219661a4a694a16492b391b3b25361b2946242b1b491b251a9b0a6b094b032b0a1b0b4a0b6909460213092103210a09791b521b5978595b385b392b391b390b3b253705360b2753253b1a0b150b140b1b031b690
private theorem box21997_8_gram8_checked : box21997_8_gram8.checkToFrom row21997Orientation.signs (fun _ => false) box21997_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box21997_8_gram8_run (by decide +kernel)

private def box21997_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram7_right.bind (run row21997Orientation.signs 32 0xb1a7b7a471a4a194b7627462764242b17691978194a0b6907190b4609460213074ba71a970a9429661a4a194a094a16460b2b7324091a6b094b0b4a0b690a1906190b4609460b640a097a064b25360b240b170914091a6b0b4a0b6909460b6403210a097908360b240b1b4a0b69091b521b57385718595b385b392b391b381b380b3b25360b253b1a0b1b051b031b690))).map Grid.toRows)
private def box21997_8_gram9_run0 : Option (Grid 12) := box21997_8_gram9_run0Rows.map Grid.ofRows
private theorem box21997_8_gram9_run0_eq : (box21997_8_gram7_right.bind (run row21997Orientation.signs 32 0xb1a7b7a471a4a194b7627462764242b17691978194a0b6907190b4609460213074ba71a970a9429661a4a194a094a16460b2b7324091a6b094b0b4a0b690a1906190b4609460b640a097a064b25360b240b170914091a6b0b4a0b6909460b6403210a097908360b240b1b4a0b69091b521b57385718595b385b392b391b381b380b3b25360b253b1a0b1b051b031b690)) = box21997_8_gram9_run0 := by decide +kernel

private def box21997_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram9_run0.bind (run row21997Orientation.signs 32 0xb1a7b7a471a4a194b7627462764242b17691978194a0b6907190b4609460213074ba71a970a9429661a4a194a094a16460b2b7324091a6b094b0b4a0b690a1906190b4609460b640a097a064b25360b2))).map Grid.toRows)
private def box21997_8_gram9_run32 : Option (Grid 12) := box21997_8_gram9_run32Rows.map Grid.ofRows
private theorem box21997_8_gram9_run32_eq : (box21997_8_gram9_run0.bind (run row21997Orientation.signs 32 0xb1a7b7a471a4a194b7627462764242b17691978194a0b6907190b4609460213074ba71a970a9429661a4a194a094a16460b2b7324091a6b094b0b4a0b690a1906190b4609460b640a097a064b25360b2)) = box21997_8_gram9_run32 := by decide +kernel

private def box21997_8_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram9_run32.bind (run row21997Orientation.signs 8 0xb1a7b7a471a4a194b7627462764242b1))).map Grid.toRows)
private def box21997_8_gram9_run64 : Option (Grid 12) := box21997_8_gram9_run64Rows.map Grid.ofRows
private theorem box21997_8_gram9_run64_eq : (box21997_8_gram9_run32.bind (run row21997Orientation.signs 8 0xb1a7b7a471a4a194b7627462764242b1)) = box21997_8_gram9_run64 := by decide +kernel

private theorem box21997_8_gram9_run : box21997_8_gram7_right.bind (run row21997Orientation.signs 72 0xb1a7b7a471a4a194b7627462764242b17691978194a0b6907190b4609460213074ba71a970a9429661a4a194a094a16460b2b7324091a6b094b0b4a0b690a1906190b4609460b640a097a064b25360b240b170914091a6b0b4a0b6909460b6403210a097908360b240b1b4a0b69091b521b57385718595b385b392b391b381b380b3b25360b253b1a0b1b051b031b690) = box21997_8_gram9_run64 :=
  run_from_eq row21997Orientation.signs 32 40 0xb1a7b7a471a4a194b7627462764242b17691978194a0b6907190b4609460213074ba71a970a9429661a4a194a094a16460b2b7324091a6b094b0b4a0b690a1906190b4609460b640a097a064b25360b240b170914091a6b0b4a0b6909460b6403210a097908360b240b1b4a0b69091b521b57385718595b385b392b391b381b380b3b25360b253b1a0b1b051b031b690 box21997_8_gram9_run0_eq (run_from_eq row21997Orientation.signs 32 8 0xb1a7b7a471a4a194b7627462764242b17691978194a0b6907190b4609460213074ba71a970a9429661a4a194a094a16460b2b7324091a6b094b0b4a0b690a1906190b4609460b640a097a064b25360b2 box21997_8_gram9_run32_eq (box21997_8_gram9_run64_eq))

def box21997_8_gram9 : Tree 12 := .close 72 0xb1a7b7a471a4a194b7627462764242b17691978194a0b6907190b4609460213074ba71a970a9429661a4a194a094a16460b2b7324091a6b094b0b4a0b690a1906190b4609460b640a097a064b25360b240b170914091a6b0b4a0b6909460b6403210a097908360b240b1b4a0b69091b521b57385718595b385b392b391b381b380b3b25360b253b1a0b1b051b031b690
private theorem box21997_8_gram9_checked : box21997_8_gram9.checkToFrom row21997Orientation.signs (fun _ => false) box21997_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box21997_8_gram9_run (by decide +kernel)

def box21997_8_gram7 : Tree 12 := .split 25 0x60b2b690a1902130a0979083b253a0917091b4a0321091b521b57385718595b385b381b380b3b25360b253b1b051b031b690 1 11 (125886357232422) box21997_8_gram8 box21997_8_gram9
private theorem box21997_8_gram7_checked : box21997_8_gram7.checkToFrom row21997Orientation.signs (fun _ => false) box21997_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box21997_8_gram7_run box21997_8_gram7_left_eq box21997_8_gram7_right_eq box21997_8_gram8_checked box21997_8_gram9_checked

private def box21997_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram6_right.bind (run row21997Orientation.signs 32 0xa941a190a96094609160a640a09761a4a194a164a06460b240919781a6b094b0b4a0b690a19061909460b640a0977185a0649083b25360b2753240b1709140919781a6b032b0b4a0b690b4909460a0977385718585b391b381b390b380b3b25360b253b1a0b1b051b031b690))).map Grid.toRows)
private def box21997_8_gram10_run0 : Option (Grid 12) := box21997_8_gram10_run0Rows.map Grid.ofRows
private theorem box21997_8_gram10_run0_eq : (box21997_8_gram6_right.bind (run row21997Orientation.signs 32 0xa941a190a96094609160a640a09761a4a194a164a06460b240919781a6b094b0b4a0b690a19061909460b640a0977185a0649083b25360b2753240b1709140919781a6b032b0b4a0b690b4909460a0977385718585b391b381b390b380b3b25360b253b1a0b1b051b031b690)) = box21997_8_gram10_run0 := by decide +kernel

private def box21997_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram10_run0.bind (run row21997Orientation.signs 22 0xa941a190a96094609160a640a09761a4a194a164a06460b240919781a6b094b0b4a0b690a19061909460b640))).map Grid.toRows)
private def box21997_8_gram10_run32 : Option (Grid 12) := box21997_8_gram10_run32Rows.map Grid.ofRows
private theorem box21997_8_gram10_run32_eq : (box21997_8_gram10_run0.bind (run row21997Orientation.signs 22 0xa941a190a96094609160a640a09761a4a194a164a06460b240919781a6b094b0b4a0b690a19061909460b640)) = box21997_8_gram10_run32 := by decide +kernel

private theorem box21997_8_gram10_run : box21997_8_gram6_right.bind (run row21997Orientation.signs 54 0xa941a190a96094609160a640a09761a4a194a164a06460b240919781a6b094b0b4a0b690a19061909460b640a0977185a0649083b25360b2753240b1709140919781a6b032b0b4a0b690b4909460a0977385718585b391b381b390b380b3b25360b253b1a0b1b051b031b690) = box21997_8_gram10_run32 :=
  run_from_eq row21997Orientation.signs 32 22 0xa941a190a96094609160a640a09761a4a194a164a06460b240919781a6b094b0b4a0b690a19061909460b640a0977185a0649083b25360b2753240b1709140919781a6b032b0b4a0b690b4909460a0977385718585b391b381b390b380b3b25360b253b1a0b1b051b031b690 box21997_8_gram10_run0_eq (box21997_8_gram10_run32_eq)

def box21997_8_gram10 : Tree 12 := .close 54 0xa941a190a96094609160a640a09761a4a194a164a06460b240919781a6b094b0b4a0b690a19061909460b640a0977185a0649083b25360b2753240b1709140919781a6b032b0b4a0b690b4909460a0977385718585b391b381b390b380b3b25360b253b1a0b1b051b031b690
private theorem box21997_8_gram10_checked : box21997_8_gram10.checkToFrom row21997Orientation.signs (fun _ => false) box21997_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box21997_8_gram10_run (by decide +kernel)

def box21997_8_gram6 : Tree 12 := .split 24 0x3210b253a19021303210a09721b59083b253a091709121303210a19791b521b5718595b385b380b3b25353b1b051b031 1 11 (127462655210741) box21997_8_gram7 box21997_8_gram10
private theorem box21997_8_gram6_checked : box21997_8_gram6.checkToFrom row21997Orientation.signs (fun _ => false) box21997_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box21997_8_gram6_run box21997_8_gram6_left_eq box21997_8_gram6_right_eq box21997_8_gram7_checked box21997_8_gram10_checked

private def box21997_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram5_right.bind (run row21997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box21997_8_gram11_run0 : Option (Grid 12) := box21997_8_gram11_run0Rows.map Grid.ofRows
private theorem box21997_8_gram11_run0_eq : (box21997_8_gram5_right.bind (run row21997Orientation.signs 1 0xb031)) = box21997_8_gram11_run0 := by decide +kernel

private theorem box21997_8_gram11_run : box21997_8_gram5_right.bind (run row21997Orientation.signs 1 0xb031) = box21997_8_gram11_run0 :=
  box21997_8_gram11_run0_eq

def box21997_8_gram11 : Tree 12 := .close 1 0xb031
private theorem box21997_8_gram11_checked : box21997_8_gram11.checkToFrom row21997Orientation.signs (fun _ => false) box21997_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box21997_8_gram11_run (by decide +kernel)

def box21997_8_gram5 : Tree 12 := .split 1 0x50b1 1 11 (130615251167379) box21997_8_gram6 box21997_8_gram11
private theorem box21997_8_gram5_checked : box21997_8_gram5.checkToFrom row21997Orientation.signs (fun _ => false) box21997_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box21997_8_gram5_run box21997_8_gram5_left_eq box21997_8_gram5_right_eq box21997_8_gram6_checked box21997_8_gram11_checked

def box21997_8_gram3 : Tree 12 := .split 27 0x21b5b2532130321021b5b2532130321021b5b25321303210a09721b5b253709171902130321021b59083b25370912130321080b3b051 1 11 (124310059254103) box21997_8_gram4 box21997_8_gram5
private theorem box21997_8_gram3_checked : box21997_8_gram3.checkToFrom row21997Orientation.signs (fun _ => false) box21997_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box21997_8_gram3_run box21997_8_gram3_left_eq box21997_8_gram3_right_eq box21997_8_gram4_checked box21997_8_gram5_checked

private def box21997_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_8_gram2_right.bind (run row21997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box21997_8_gram12_run0 : Option (Grid 12) := box21997_8_gram12_run0Rows.map Grid.ofRows
private theorem box21997_8_gram12_run0_eq : (box21997_8_gram2_right.bind (run row21997Orientation.signs 1 0xb031)) = box21997_8_gram12_run0 := by decide +kernel

private theorem box21997_8_gram12_run : box21997_8_gram2_right.bind (run row21997Orientation.signs 1 0xb031) = box21997_8_gram12_run0 :=
  box21997_8_gram12_run0_eq

def box21997_8_gram12 : Tree 12 := .close 1 0xb031
private theorem box21997_8_gram12_checked : box21997_8_gram12.checkToFrom row21997Orientation.signs (fun _ => false) box21997_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box21997_8_gram12_run (by decide +kernel)

def box21997_8_gram2 : Tree 12 := .split 4 0xb0838091502191b5 1 11 (136920443080656) box21997_8_gram3 box21997_8_gram12
private theorem box21997_8_gram2_checked : box21997_8_gram2.checkToFrom row21997Orientation.signs (fun _ => false) box21997_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box21997_8_gram2_run box21997_8_gram2_left_eq box21997_8_gram2_right_eq box21997_8_gram3_checked box21997_8_gram12_checked

def box21997_8_gram0 : Tree 12 := .split 13 0x2153715221303210b295718595b3b09395839283215321303210 1 11 (111699675427551) box21997_8_gram1 box21997_8_gram2
private theorem box21997_8_gram0_checked : box21997_8_gram0.checkToFrom row21997Orientation.signs (fun _ => false) box21997_8_start = true :=
  Tree.checkToFrom_split_eq box21997_8_gram0_run box21997_8_gram0_left_eq box21997_8_gram0_right_eq box21997_8_gram1_checked box21997_8_gram2_checked

def box21997_8 : CoherenceTree 12 := .box box21997_8_gram0

theorem box21997_8_checked : box21997_8.withAngles row21997Pattern row21997Orientation.signs row21997Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21997Pattern) (s := row21997Orientation.signs) (cuts := row21997Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box21997_8_gram0)
    box21997_8_start_eq box21997_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
