module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23832 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23832_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23832Pattern row23832Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box23832_10_start : Option (Grid 12) := box23832_10_startRows.map Grid.ofRows
private theorem box23832_10_start_eq : (some (angleStart row23832Pattern row23832Cuts (208221114021707, 208590549928640))) = box23832_10_start := by decide +kernel

private def box23832_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_start.bind (run row23832Orientation.signs 12 0x215321303210b29595b36193b09395839283215321303210))).map Grid.toRows)
private def box23832_10_gram0_run0 : Option (Grid 12) := box23832_10_gram0_run0Rows.map Grid.ofRows
private theorem box23832_10_gram0_run0_eq : (box23832_10_start.bind (run row23832Orientation.signs 12 0x215321303210b29595b36193b09395839283215321303210)) = box23832_10_gram0_run0 := by decide +kernel

private theorem box23832_10_gram0_run : box23832_10_start.bind (run row23832Orientation.signs 12 0x215321303210b29595b36193b09395839283215321303210) = box23832_10_gram0_run0 :=
  box23832_10_gram0_run0_eq

private def box23832_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_10_gram0_run0 0 0 1 11 (111699675427551) false).map Grid.toRows)
private def box23832_10_gram0_left : Option (Grid 12) := box23832_10_gram0_leftRows.map Grid.ofRows
private theorem box23832_10_gram0_left_eq : splitChild? row23832Orientation.signs box23832_10_gram0_run0 0 0 1 11 (111699675427551) false = box23832_10_gram0_left := by decide +kernel

private def box23832_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_10_gram0_run0 0 0 1 11 (111699675427551) true).map Grid.toRows)
private def box23832_10_gram0_right : Option (Grid 12) := box23832_10_gram0_rightRows.map Grid.ofRows
private theorem box23832_10_gram0_right_eq : splitChild? row23832Orientation.signs box23832_10_gram0_run0 0 0 1 11 (111699675427551) true = box23832_10_gram0_right := by decide +kernel

private def box23832_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_gram0_left.bind (run row23832Orientation.signs 7 0xb2312130321021b5b25321303210))).map Grid.toRows)
private def box23832_10_gram1_run0 : Option (Grid 12) := box23832_10_gram1_run0Rows.map Grid.ofRows
private theorem box23832_10_gram1_run0_eq : (box23832_10_gram0_left.bind (run row23832Orientation.signs 7 0xb2312130321021b5b25321303210)) = box23832_10_gram1_run0 := by decide +kernel

private theorem box23832_10_gram1_run : box23832_10_gram0_left.bind (run row23832Orientation.signs 7 0xb2312130321021b5b25321303210) = box23832_10_gram1_run0 :=
  box23832_10_gram1_run0_eq

def box23832_10_gram1 : Tree 12 := .close 7 0xb2312130321021b5b25321303210
private theorem box23832_10_gram1_checked : box23832_10_gram1.checkToFrom row23832Orientation.signs (fun _ => false) box23832_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box23832_10_gram1_run (by decide +kernel)

private def box23832_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_gram0_right.bind (run row23832Orientation.signs 2 0x809191b5))).map Grid.toRows)
private def box23832_10_gram2_run0 : Option (Grid 12) := box23832_10_gram2_run0Rows.map Grid.ofRows
private theorem box23832_10_gram2_run0_eq : (box23832_10_gram0_right.bind (run row23832Orientation.signs 2 0x809191b5)) = box23832_10_gram2_run0 := by decide +kernel

private theorem box23832_10_gram2_run : box23832_10_gram0_right.bind (run row23832Orientation.signs 2 0x809191b5) = box23832_10_gram2_run0 :=
  box23832_10_gram2_run0_eq

private def box23832_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_10_gram2_run0 0 0 1 11 (136920443080656) false).map Grid.toRows)
private def box23832_10_gram2_left : Option (Grid 12) := box23832_10_gram2_leftRows.map Grid.ofRows
private theorem box23832_10_gram2_left_eq : splitChild? row23832Orientation.signs box23832_10_gram2_run0 0 0 1 11 (136920443080656) false = box23832_10_gram2_left := by decide +kernel

private def box23832_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_10_gram2_run0 0 0 1 11 (136920443080656) true).map Grid.toRows)
private def box23832_10_gram2_right : Option (Grid 12) := box23832_10_gram2_rightRows.map Grid.ofRows
private theorem box23832_10_gram2_right_eq : splitChild? row23832Orientation.signs box23832_10_gram2_run0 0 0 1 11 (136920443080656) true = box23832_10_gram2_right := by decide +kernel

private theorem box23832_10_gram3_run : box23832_10_gram2_left.bind (run row23832Orientation.signs 0 0x0) = box23832_10_gram2_left :=
  run_from_zero row23832Orientation.signs 0 box23832_10_gram2_left

private def box23832_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_10_gram2_left 0 0 1 11 (124310059254103) false).map Grid.toRows)
private def box23832_10_gram3_left : Option (Grid 12) := box23832_10_gram3_leftRows.map Grid.ofRows
private theorem box23832_10_gram3_left_eq : splitChild? row23832Orientation.signs box23832_10_gram2_left 0 0 1 11 (124310059254103) false = box23832_10_gram3_left := by decide +kernel

private def box23832_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_10_gram2_left 0 0 1 11 (124310059254103) true).map Grid.toRows)
private def box23832_10_gram3_right : Option (Grid 12) := box23832_10_gram3_rightRows.map Grid.ofRows
private theorem box23832_10_gram3_right_eq : splitChild? row23832Orientation.signs box23832_10_gram2_left 0 0 1 11 (124310059254103) true = box23832_10_gram3_right := by decide +kernel

private def box23832_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_gram3_left.bind (run row23832Orientation.signs 32 0x428774a676a484b376918491749143919781423194b064b0b6906490719061902130321021b57185709491b381b361b260b243b14251405143b0b690749082309130813090b380b3b253b031503171203210215354b153b150b1b051502121303210))).map Grid.toRows)
private def box23832_10_gram4_run0 : Option (Grid 12) := box23832_10_gram4_run0Rows.map Grid.ofRows
private theorem box23832_10_gram4_run0_eq : (box23832_10_gram3_left.bind (run row23832Orientation.signs 32 0x428774a676a484b376918491749143919781423194b064b0b6906490719061902130321021b57185709491b381b361b260b243b14251405143b0b690749082309130813090b380b3b253b031503171203210215354b153b150b1b051502121303210)) = box23832_10_gram4_run0 := by decide +kernel

private def box23832_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_gram4_run0.bind (run row23832Orientation.signs 17 0x428774a676a484b376918491749143919781423194b064b0b6906490719061902130))).map Grid.toRows)
private def box23832_10_gram4_run32 : Option (Grid 12) := box23832_10_gram4_run32Rows.map Grid.ofRows
private theorem box23832_10_gram4_run32_eq : (box23832_10_gram4_run0.bind (run row23832Orientation.signs 17 0x428774a676a484b376918491749143919781423194b064b0b6906490719061902130)) = box23832_10_gram4_run32 := by decide +kernel

private theorem box23832_10_gram4_run : box23832_10_gram3_left.bind (run row23832Orientation.signs 49 0x428774a676a484b376918491749143919781423194b064b0b6906490719061902130321021b57185709491b381b361b260b243b14251405143b0b690749082309130813090b380b3b253b031503171203210215354b153b150b1b051502121303210) = box23832_10_gram4_run32 :=
  run_from_eq row23832Orientation.signs 32 17 0x428774a676a484b376918491749143919781423194b064b0b6906490719061902130321021b57185709491b381b361b260b243b14251405143b0b690749082309130813090b380b3b253b031503171203210215354b153b150b1b051502121303210 box23832_10_gram4_run0_eq (box23832_10_gram4_run32_eq)

def box23832_10_gram4 : Tree 12 := .close 49 0x428774a676a484b376918491749143919781423194b064b0b6906490719061902130321021b57185709491b381b361b260b243b14251405143b0b690749082309130813090b380b3b253b031503171203210215354b153b150b1b051502121303210
private theorem box23832_10_gram4_checked : box23832_10_gram4.checkToFrom row23832Orientation.signs (fun _ => false) box23832_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box23832_10_gram4_run (by decide +kernel)

private def box23832_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_gram3_right.bind (run row23832Orientation.signs 10 0x321084912130321021b581b3b253502121303210))).map Grid.toRows)
private def box23832_10_gram5_run0 : Option (Grid 12) := box23832_10_gram5_run0Rows.map Grid.ofRows
private theorem box23832_10_gram5_run0_eq : (box23832_10_gram3_right.bind (run row23832Orientation.signs 10 0x321084912130321021b581b3b253502121303210)) = box23832_10_gram5_run0 := by decide +kernel

private theorem box23832_10_gram5_run : box23832_10_gram3_right.bind (run row23832Orientation.signs 10 0x321084912130321021b581b3b253502121303210) = box23832_10_gram5_run0 :=
  box23832_10_gram5_run0_eq

private def box23832_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_10_gram5_run0 0 0 1 11 (130615251167379) false).map Grid.toRows)
private def box23832_10_gram5_left : Option (Grid 12) := box23832_10_gram5_leftRows.map Grid.ofRows
private theorem box23832_10_gram5_left_eq : splitChild? row23832Orientation.signs box23832_10_gram5_run0 0 0 1 11 (130615251167379) false = box23832_10_gram5_left := by decide +kernel

private def box23832_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_10_gram5_run0 0 0 1 11 (130615251167379) true).map Grid.toRows)
private def box23832_10_gram5_right : Option (Grid 12) := box23832_10_gram5_rightRows.map Grid.ofRows
private theorem box23832_10_gram5_right_eq : splitChild? row23832Orientation.signs box23832_10_gram5_run0 0 0 1 11 (130615251167379) true = box23832_10_gram5_right := by decide +kernel

private def box23832_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_gram5_left.bind (run row23832Orientation.signs 31 0xa375a543a372321021b5a375b253a3722130321021b5213032107385a58485b384b3b2534351a541534121303210a29721b5a19492b3b25354b153b143b1))).map Grid.toRows)
private def box23832_10_gram6_run0 : Option (Grid 12) := box23832_10_gram6_run0Rows.map Grid.ofRows
private theorem box23832_10_gram6_run0_eq : (box23832_10_gram5_left.bind (run row23832Orientation.signs 31 0xa375a543a372321021b5a375b253a3722130321021b5213032107385a58485b384b3b2534351a541534121303210a29721b5a19492b3b25354b153b143b1)) = box23832_10_gram6_run0 := by decide +kernel

private theorem box23832_10_gram6_run : box23832_10_gram5_left.bind (run row23832Orientation.signs 31 0xa375a543a372321021b5a375b253a3722130321021b5213032107385a58485b384b3b2534351a541534121303210a29721b5a19492b3b25354b153b143b1) = box23832_10_gram6_run0 :=
  box23832_10_gram6_run0_eq

private def box23832_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_10_gram6_run0 0 0 1 11 (127462655210741) false).map Grid.toRows)
private def box23832_10_gram6_left : Option (Grid 12) := box23832_10_gram6_leftRows.map Grid.ofRows
private theorem box23832_10_gram6_left_eq : splitChild? row23832Orientation.signs box23832_10_gram6_run0 0 0 1 11 (127462655210741) false = box23832_10_gram6_left := by decide +kernel

private def box23832_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_10_gram6_run0 0 0 1 11 (127462655210741) true).map Grid.toRows)
private def box23832_10_gram6_right : Option (Grid 12) := box23832_10_gram6_rightRows.map Grid.ofRows
private theorem box23832_10_gram6_right_eq : splitChild? row23832Orientation.signs box23832_10_gram6_run0 0 0 1 11 (127462655210741) true = box23832_10_gram6_right := by decide +kernel

private def box23832_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_gram6_left.bind (run row23832Orientation.signs 32 0xa375a584a8b3a54360b2b690ba40a375a584a8b3a54360b2a072b690ba40a375a584a8b3a543a24360b2a372a072b690ba403210a375a584a8b34253a543a24360b2a372a072b690ba4021303210a375a584a8b3b2534253a543a243a372a072ba4021303210a375a5844253a543a24360b2a372a072749021303210a375ba94a8947094a5844253a543a243a37294b0b6907490213032107385a894709484b39083b2534253a243435140512130321021b585b394b380b3b253425354b153b143b150b1b051b031))).map Grid.toRows)
private def box23832_10_gram7_run0 : Option (Grid 12) := box23832_10_gram7_run0Rows.map Grid.ofRows
private theorem box23832_10_gram7_run0_eq : (box23832_10_gram6_left.bind (run row23832Orientation.signs 32 0xa375a584a8b3a54360b2b690ba40a375a584a8b3a54360b2a072b690ba40a375a584a8b3a543a24360b2a372a072b690ba403210a375a584a8b34253a543a24360b2a372a072b690ba4021303210a375a584a8b3b2534253a543a243a372a072ba4021303210a375a5844253a543a24360b2a372a072749021303210a375ba94a8947094a5844253a543a243a37294b0b6907490213032107385a894709484b39083b2534253a243435140512130321021b585b394b380b3b253425354b153b143b150b1b051b031)) = box23832_10_gram7_run0 := by decide +kernel

private def box23832_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_gram7_run0.bind (run row23832Orientation.signs 32 0xa375a584a8b3a54360b2b690ba40a375a584a8b3a54360b2a072b690ba40a375a584a8b3a543a24360b2a372a072b690ba403210a375a584a8b34253a543a24360b2a372a072b690ba4021303210a375a584a8b3b2534253a543a243a372a072ba4021303210a375a5844253a543a24360b2a372a072749021303210a375ba94a8947094a5844253))).map Grid.toRows)
private def box23832_10_gram7_run32 : Option (Grid 12) := box23832_10_gram7_run32Rows.map Grid.ofRows
private theorem box23832_10_gram7_run32_eq : (box23832_10_gram7_run0.bind (run row23832Orientation.signs 32 0xa375a584a8b3a54360b2b690ba40a375a584a8b3a54360b2a072b690ba40a375a584a8b3a543a24360b2a372a072b690ba403210a375a584a8b34253a543a24360b2a372a072b690ba4021303210a375a584a8b3b2534253a543a243a372a072ba4021303210a375a5844253a543a24360b2a372a072749021303210a375ba94a8947094a5844253)) = box23832_10_gram7_run32 := by decide +kernel

private def box23832_10_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_gram7_run32.bind (run row23832Orientation.signs 32 0xa375a584a8b3a54360b2b690ba40a375a584a8b3a54360b2a072b690ba40a375a584a8b3a543a24360b2a372a072b690ba403210a375a584a8b34253a543a24360b2a372a072b690))).map Grid.toRows)
private def box23832_10_gram7_run64 : Option (Grid 12) := box23832_10_gram7_run64Rows.map Grid.ofRows
private theorem box23832_10_gram7_run64_eq : (box23832_10_gram7_run32.bind (run row23832Orientation.signs 32 0xa375a584a8b3a54360b2b690ba40a375a584a8b3a54360b2a072b690ba40a375a584a8b3a543a24360b2a372a072b690ba403210a375a584a8b34253a543a24360b2a372a072b690)) = box23832_10_gram7_run64 := by decide +kernel

private def box23832_10_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_gram7_run64.bind (run row23832Orientation.signs 4 0xa375a584a8b3a543))).map Grid.toRows)
private def box23832_10_gram7_run96 : Option (Grid 12) := box23832_10_gram7_run96Rows.map Grid.ofRows
private theorem box23832_10_gram7_run96_eq : (box23832_10_gram7_run64.bind (run row23832Orientation.signs 4 0xa375a584a8b3a543)) = box23832_10_gram7_run96 := by decide +kernel

private theorem box23832_10_gram7_run : box23832_10_gram6_left.bind (run row23832Orientation.signs 100 0xa375a584a8b3a54360b2b690ba40a375a584a8b3a54360b2a072b690ba40a375a584a8b3a543a24360b2a372a072b690ba403210a375a584a8b34253a543a24360b2a372a072b690ba4021303210a375a584a8b3b2534253a543a243a372a072ba4021303210a375a5844253a543a24360b2a372a072749021303210a375ba94a8947094a5844253a543a243a37294b0b6907490213032107385a894709484b39083b2534253a243435140512130321021b585b394b380b3b253425354b153b143b150b1b051b031) = box23832_10_gram7_run96 :=
  run_from_eq row23832Orientation.signs 32 68 0xa375a584a8b3a54360b2b690ba40a375a584a8b3a54360b2a072b690ba40a375a584a8b3a543a24360b2a372a072b690ba403210a375a584a8b34253a543a24360b2a372a072b690ba4021303210a375a584a8b3b2534253a543a243a372a072ba4021303210a375a5844253a543a24360b2a372a072749021303210a375ba94a8947094a5844253a543a243a37294b0b6907490213032107385a894709484b39083b2534253a243435140512130321021b585b394b380b3b253425354b153b143b150b1b051b031 box23832_10_gram7_run0_eq (run_from_eq row23832Orientation.signs 32 36 0xa375a584a8b3a54360b2b690ba40a375a584a8b3a54360b2a072b690ba40a375a584a8b3a543a24360b2a372a072b690ba403210a375a584a8b34253a543a24360b2a372a072b690ba4021303210a375a584a8b3b2534253a543a243a372a072ba4021303210a375a5844253a543a24360b2a372a072749021303210a375ba94a8947094a5844253 box23832_10_gram7_run32_eq (run_from_eq row23832Orientation.signs 32 4 0xa375a584a8b3a54360b2b690ba40a375a584a8b3a54360b2a072b690ba40a375a584a8b3a543a24360b2a372a072b690ba403210a375a584a8b34253a543a24360b2a372a072b690 box23832_10_gram7_run64_eq (box23832_10_gram7_run96_eq)))

private def box23832_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_10_gram7_run96 0 0 1 11 (125886357232422) false).map Grid.toRows)
private def box23832_10_gram7_left : Option (Grid 12) := box23832_10_gram7_leftRows.map Grid.ofRows
private theorem box23832_10_gram7_left_eq : splitChild? row23832Orientation.signs box23832_10_gram7_run96 0 0 1 11 (125886357232422) false = box23832_10_gram7_left := by decide +kernel

private def box23832_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_10_gram7_run96 0 0 1 11 (125886357232422) true).map Grid.toRows)
private def box23832_10_gram7_right : Option (Grid 12) := box23832_10_gram7_rightRows.map Grid.ofRows
private theorem box23832_10_gram7_right_eq : splitChild? row23832Orientation.signs box23832_10_gram7_run96 0 0 1 11 (125886357232422) true = box23832_10_gram7_right := by decide +kernel

private def box23832_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_gram7_left.bind (run row23832Orientation.signs 24 0x9642924064a894a692a642a6a296a985a875a584a284a87495b385b384b392b382b3b2534253753254b153b143b16490))).map Grid.toRows)
private def box23832_10_gram8_run0 : Option (Grid 12) := box23832_10_gram8_run0Rows.map Grid.ofRows
private theorem box23832_10_gram8_run0_eq : (box23832_10_gram7_left.bind (run row23832Orientation.signs 24 0x9642924064a894a692a642a6a296a985a875a584a284a87495b385b384b392b382b3b2534253753254b153b143b16490)) = box23832_10_gram8_run0 := by decide +kernel

private theorem box23832_10_gram8_run : box23832_10_gram7_left.bind (run row23832Orientation.signs 24 0x9642924064a894a692a642a6a296a985a875a584a284a87495b385b384b392b382b3b2534253753254b153b143b16490) = box23832_10_gram8_run0 :=
  box23832_10_gram8_run0_eq

def box23832_10_gram8 : Tree 12 := .close 24 0x9642924064a894a692a642a6a296a985a875a584a284a87495b385b384b392b382b3b2534253753254b153b143b16490
private theorem box23832_10_gram8_checked : box23832_10_gram8.checkToFrom row23832Orientation.signs (fun _ => false) box23832_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box23832_10_gram8_run (by decide +kernel)

private def box23832_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_gram7_right.bind (run row23832Orientation.signs 32 0x40a6a096a08660a4a094a0726490a960a9b8a8757094a584a28494b384b382b39083b253425360b2a09143514051b690ba403240a9b891b5a875a1b4a584a8b395b385b384b391b380b3b2534253a54360b254b153b143b150b1b051b031b690))).map Grid.toRows)
private def box23832_10_gram9_run0 : Option (Grid 12) := box23832_10_gram9_run0Rows.map Grid.ofRows
private theorem box23832_10_gram9_run0_eq : (box23832_10_gram7_right.bind (run row23832Orientation.signs 32 0x40a6a096a08660a4a094a0726490a960a9b8a8757094a584a28494b384b382b39083b253425360b2a09143514051b690ba403240a9b891b5a875a1b4a584a8b395b385b384b391b380b3b2534253a54360b254b153b143b150b1b051b031b690)) = box23832_10_gram9_run0 := by decide +kernel

private def box23832_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_gram9_run0.bind (run row23832Orientation.signs 16 0x40a6a096a08660a4a094a0726490a960a9b8a8757094a584a28494b384b382b3))).map Grid.toRows)
private def box23832_10_gram9_run32 : Option (Grid 12) := box23832_10_gram9_run32Rows.map Grid.ofRows
private theorem box23832_10_gram9_run32_eq : (box23832_10_gram9_run0.bind (run row23832Orientation.signs 16 0x40a6a096a08660a4a094a0726490a960a9b8a8757094a584a28494b384b382b3)) = box23832_10_gram9_run32 := by decide +kernel

private theorem box23832_10_gram9_run : box23832_10_gram7_right.bind (run row23832Orientation.signs 48 0x40a6a096a08660a4a094a0726490a960a9b8a8757094a584a28494b384b382b39083b253425360b2a09143514051b690ba403240a9b891b5a875a1b4a584a8b395b385b384b391b380b3b2534253a54360b254b153b143b150b1b051b031b690) = box23832_10_gram9_run32 :=
  run_from_eq row23832Orientation.signs 32 16 0x40a6a096a08660a4a094a0726490a960a9b8a8757094a584a28494b384b382b39083b253425360b2a09143514051b690ba403240a9b891b5a875a1b4a584a8b395b385b384b391b380b3b2534253a54360b254b153b143b150b1b051b031b690 box23832_10_gram9_run0_eq (box23832_10_gram9_run32_eq)

def box23832_10_gram9 : Tree 12 := .close 48 0x40a6a096a08660a4a094a0726490a960a9b8a8757094a584a28494b384b382b39083b253425360b2a09143514051b690ba403240a9b891b5a875a1b4a584a8b395b385b384b391b380b3b2534253a54360b254b153b143b150b1b051b031b690
private theorem box23832_10_gram9_checked : box23832_10_gram9.checkToFrom row23832Orientation.signs (fun _ => false) box23832_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box23832_10_gram9_run (by decide +kernel)

def box23832_10_gram7 : Tree 12 := .split 100 0xa375a584a8b3a54360b2b690ba40a375a584a8b3a54360b2a072b690ba40a375a584a8b3a543a24360b2a372a072b690ba403210a375a584a8b34253a543a24360b2a372a072b690ba4021303210a375a584a8b3b2534253a543a243a372a072ba4021303210a375a5844253a543a24360b2a372a072749021303210a375ba94a8947094a5844253a543a243a37294b0b6907490213032107385a894709484b39083b2534253a243435140512130321021b585b394b380b3b253425354b153b143b150b1b051b031 1 11 (125886357232422) box23832_10_gram8 box23832_10_gram9
private theorem box23832_10_gram7_checked : box23832_10_gram7.checkToFrom row23832Orientation.signs (fun _ => false) box23832_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box23832_10_gram7_run box23832_10_gram7_left_eq box23832_10_gram7_right_eq box23832_10_gram8_checked box23832_10_gram9_checked

private def box23832_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_gram6_right.bind (run row23832Orientation.signs 32 0x60a4a043a0726490a296a985a385a8757094a584a28494b384b392b382b39083b2534253435140519541a875a894a58485b394b384b391b380b3a54354b153b143b150b1b051b031))).map Grid.toRows)
private def box23832_10_gram10_run0 : Option (Grid 12) := box23832_10_gram10_run0Rows.map Grid.ofRows
private theorem box23832_10_gram10_run0_eq : (box23832_10_gram6_right.bind (run row23832Orientation.signs 32 0x60a4a043a0726490a296a985a385a8757094a584a28494b384b392b382b39083b2534253435140519541a875a894a58485b394b384b391b380b3a54354b153b143b150b1b051b031)) = box23832_10_gram10_run0 := by decide +kernel

private def box23832_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_gram10_run0.bind (run row23832Orientation.signs 4 0x60a4a043a0726490))).map Grid.toRows)
private def box23832_10_gram10_run32 : Option (Grid 12) := box23832_10_gram10_run32Rows.map Grid.ofRows
private theorem box23832_10_gram10_run32_eq : (box23832_10_gram10_run0.bind (run row23832Orientation.signs 4 0x60a4a043a0726490)) = box23832_10_gram10_run32 := by decide +kernel

private theorem box23832_10_gram10_run : box23832_10_gram6_right.bind (run row23832Orientation.signs 36 0x60a4a043a0726490a296a985a385a8757094a584a28494b384b392b382b39083b2534253435140519541a875a894a58485b394b384b391b380b3a54354b153b143b150b1b051b031) = box23832_10_gram10_run32 :=
  run_from_eq row23832Orientation.signs 32 4 0x60a4a043a0726490a296a985a385a8757094a584a28494b384b392b382b39083b2534253435140519541a875a894a58485b394b384b391b380b3a54354b153b143b150b1b051b031 box23832_10_gram10_run0_eq (box23832_10_gram10_run32_eq)

def box23832_10_gram10 : Tree 12 := .close 36 0x60a4a043a0726490a296a985a385a8757094a584a28494b384b392b382b39083b2534253435140519541a875a894a58485b394b384b391b380b3a54354b153b143b150b1b051b031
private theorem box23832_10_gram10_checked : box23832_10_gram10.checkToFrom row23832Orientation.signs (fun _ => false) box23832_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box23832_10_gram10_run (by decide +kernel)

def box23832_10_gram6 : Tree 12 := .split 31 0xa375a543a372321021b5a375b253a3722130321021b5213032107385a58485b384b3b2534351a541534121303210a29721b5a19492b3b25354b153b143b1 1 11 (127462655210741) box23832_10_gram7 box23832_10_gram10
private theorem box23832_10_gram6_checked : box23832_10_gram6.checkToFrom row23832Orientation.signs (fun _ => false) box23832_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box23832_10_gram6_run box23832_10_gram6_left_eq box23832_10_gram6_right_eq box23832_10_gram7_checked box23832_10_gram10_checked

private def box23832_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_gram5_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_10_gram11_run0 : Option (Grid 12) := box23832_10_gram11_run0Rows.map Grid.ofRows
private theorem box23832_10_gram11_run0_eq : (box23832_10_gram5_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_10_gram11_run0 := by decide +kernel

private theorem box23832_10_gram11_run : box23832_10_gram5_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_10_gram11_run0 :=
  box23832_10_gram11_run0_eq

def box23832_10_gram11 : Tree 12 := .close 1 0xb031
private theorem box23832_10_gram11_checked : box23832_10_gram11.checkToFrom row23832Orientation.signs (fun _ => false) box23832_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box23832_10_gram11_run (by decide +kernel)

def box23832_10_gram5 : Tree 12 := .split 10 0x321084912130321021b581b3b253502121303210 1 11 (130615251167379) box23832_10_gram6 box23832_10_gram11
private theorem box23832_10_gram5_checked : box23832_10_gram5.checkToFrom row23832Orientation.signs (fun _ => false) box23832_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box23832_10_gram5_run box23832_10_gram5_left_eq box23832_10_gram5_right_eq box23832_10_gram6_checked box23832_10_gram11_checked

def box23832_10_gram3 : Tree 12 := .split 0 0x0 1 11 (124310059254103) box23832_10_gram4 box23832_10_gram5
private theorem box23832_10_gram3_checked : box23832_10_gram3.checkToFrom row23832Orientation.signs (fun _ => false) box23832_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box23832_10_gram3_run box23832_10_gram3_left_eq box23832_10_gram3_right_eq box23832_10_gram4_checked box23832_10_gram5_checked

private def box23832_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_10_gram2_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_10_gram12_run0 : Option (Grid 12) := box23832_10_gram12_run0Rows.map Grid.ofRows
private theorem box23832_10_gram12_run0_eq : (box23832_10_gram2_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_10_gram12_run0 := by decide +kernel

private theorem box23832_10_gram12_run : box23832_10_gram2_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_10_gram12_run0 :=
  box23832_10_gram12_run0_eq

def box23832_10_gram12 : Tree 12 := .close 1 0xb031
private theorem box23832_10_gram12_checked : box23832_10_gram12.checkToFrom row23832Orientation.signs (fun _ => false) box23832_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box23832_10_gram12_run (by decide +kernel)

def box23832_10_gram2 : Tree 12 := .split 2 0x809191b5 1 11 (136920443080656) box23832_10_gram3 box23832_10_gram12
private theorem box23832_10_gram2_checked : box23832_10_gram2.checkToFrom row23832Orientation.signs (fun _ => false) box23832_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box23832_10_gram2_run box23832_10_gram2_left_eq box23832_10_gram2_right_eq box23832_10_gram3_checked box23832_10_gram12_checked

def box23832_10_gram0 : Tree 12 := .split 12 0x215321303210b29595b36193b09395839283215321303210 1 11 (111699675427551) box23832_10_gram1 box23832_10_gram2
private theorem box23832_10_gram0_checked : box23832_10_gram0.checkToFrom row23832Orientation.signs (fun _ => false) box23832_10_start = true :=
  Tree.checkToFrom_split_eq box23832_10_gram0_run box23832_10_gram0_left_eq box23832_10_gram0_right_eq box23832_10_gram1_checked box23832_10_gram2_checked

def box23832_10 : CoherenceTree 12 := .box box23832_10_gram0

theorem box23832_10_checked : box23832_10.withAngles row23832Pattern row23832Orientation.signs row23832Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23832Pattern) (s := row23832Orientation.signs) (cuts := row23832Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box23832_10_gram0)
    box23832_10_start_eq box23832_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
