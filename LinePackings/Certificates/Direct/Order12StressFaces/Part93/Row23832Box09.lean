module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23832 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23832_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23832Pattern row23832Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box23832_9_start : Option (Grid 12) := box23832_9_startRows.map Grid.ofRows
private theorem box23832_9_start_eq : (some (angleStart row23832Pattern row23832Cuts (207851678114774, 208221114021707))) = box23832_9_start := by decide +kernel

private def box23832_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_9_start.bind (run row23832Orientation.signs 12 0x213032102153321021303210b295619495b3b09395832153))).map Grid.toRows)
private def box23832_9_gram0_run0 : Option (Grid 12) := box23832_9_gram0_run0Rows.map Grid.ofRows
private theorem box23832_9_gram0_run0_eq : (box23832_9_start.bind (run row23832Orientation.signs 12 0x213032102153321021303210b295619495b3b09395832153)) = box23832_9_gram0_run0 := by decide +kernel

private theorem box23832_9_gram0_run : box23832_9_start.bind (run row23832Orientation.signs 12 0x213032102153321021303210b295619495b3b09395832153) = box23832_9_gram0_run0 :=
  box23832_9_gram0_run0_eq

private def box23832_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_9_gram0_run0 0 0 1 11 (113958498727588) false).map Grid.toRows)
private def box23832_9_gram0_left : Option (Grid 12) := box23832_9_gram0_leftRows.map Grid.ofRows
private theorem box23832_9_gram0_left_eq : splitChild? row23832Orientation.signs box23832_9_gram0_run0 0 0 1 11 (113958498727588) false = box23832_9_gram0_left := by decide +kernel

private def box23832_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_9_gram0_run0 0 0 1 11 (113958498727588) true).map Grid.toRows)
private def box23832_9_gram0_right : Option (Grid 12) := box23832_9_gram0_rightRows.map Grid.ofRows
private theorem box23832_9_gram0_right_eq : splitChild? row23832Orientation.signs box23832_9_gram0_run0 0 0 1 11 (113958498727588) true = box23832_9_gram0_right := by decide +kernel

private def box23832_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_9_gram0_left.bind (run row23832Orientation.signs 7 0xb2312130321021b5b25321303210))).map Grid.toRows)
private def box23832_9_gram1_run0 : Option (Grid 12) := box23832_9_gram1_run0Rows.map Grid.ofRows
private theorem box23832_9_gram1_run0_eq : (box23832_9_gram0_left.bind (run row23832Orientation.signs 7 0xb2312130321021b5b25321303210)) = box23832_9_gram1_run0 := by decide +kernel

private theorem box23832_9_gram1_run : box23832_9_gram0_left.bind (run row23832Orientation.signs 7 0xb2312130321021b5b25321303210) = box23832_9_gram1_run0 :=
  box23832_9_gram1_run0_eq

def box23832_9_gram1 : Tree 12 := .close 7 0xb2312130321021b5b25321303210
private theorem box23832_9_gram1_checked : box23832_9_gram1.checkToFrom row23832Orientation.signs (fun _ => false) box23832_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box23832_9_gram1_run (by decide +kernel)

private def box23832_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_9_gram0_right.bind (run row23832Orientation.signs 2 0x809191b5))).map Grid.toRows)
private def box23832_9_gram2_run0 : Option (Grid 12) := box23832_9_gram2_run0Rows.map Grid.ofRows
private theorem box23832_9_gram2_run0_eq : (box23832_9_gram0_right.bind (run row23832Orientation.signs 2 0x809191b5)) = box23832_9_gram2_run0 := by decide +kernel

private theorem box23832_9_gram2_run : box23832_9_gram0_right.bind (run row23832Orientation.signs 2 0x809191b5) = box23832_9_gram2_run0 :=
  box23832_9_gram2_run0_eq

private def box23832_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_9_gram2_run0 0 0 1 11 (138741188247922) false).map Grid.toRows)
private def box23832_9_gram2_left : Option (Grid 12) := box23832_9_gram2_leftRows.map Grid.ofRows
private theorem box23832_9_gram2_left_eq : splitChild? row23832Orientation.signs box23832_9_gram2_run0 0 0 1 11 (138741188247922) false = box23832_9_gram2_left := by decide +kernel

private def box23832_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_9_gram2_run0 0 0 1 11 (138741188247922) true).map Grid.toRows)
private def box23832_9_gram2_right : Option (Grid 12) := box23832_9_gram2_rightRows.map Grid.ofRows
private theorem box23832_9_gram2_right_eq : splitChild? row23832Orientation.signs box23832_9_gram2_run0 0 0 1 11 (138741188247922) true = box23832_9_gram2_right := by decide +kernel

private theorem box23832_9_gram3_run : box23832_9_gram2_left.bind (run row23832Orientation.signs 0 0x0) = box23832_9_gram2_left :=
  run_from_zero row23832Orientation.signs 0 box23832_9_gram2_left

private def box23832_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_9_gram2_left 0 0 1 11 (126349843487755) false).map Grid.toRows)
private def box23832_9_gram3_left : Option (Grid 12) := box23832_9_gram3_leftRows.map Grid.ofRows
private theorem box23832_9_gram3_left_eq : splitChild? row23832Orientation.signs box23832_9_gram2_left 0 0 1 11 (126349843487755) false = box23832_9_gram3_left := by decide +kernel

private def box23832_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_9_gram2_left 0 0 1 11 (126349843487755) true).map Grid.toRows)
private def box23832_9_gram3_right : Option (Grid 12) := box23832_9_gram3_rightRows.map Grid.ofRows
private theorem box23832_9_gram3_right_eq : splitChild? row23832Orientation.signs box23832_9_gram2_left 0 0 1 11 (126349843487755) true = box23832_9_gram3_right := by decide +kernel

private def box23832_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_9_gram3_left.bind (run row23832Orientation.signs 32 0x428774a676a4769184917491978142316490719061902130321021b5718591b381b360b243b194b043b0b69082309130813021307120709490b380b3b25342514051b03150313210215354b153b150b1b051502121303210))).map Grid.toRows)
private def box23832_9_gram4_run0 : Option (Grid 12) := box23832_9_gram4_run0Rows.map Grid.ofRows
private theorem box23832_9_gram4_run0_eq : (box23832_9_gram3_left.bind (run row23832Orientation.signs 32 0x428774a676a4769184917491978142316490719061902130321021b5718591b381b360b243b194b043b0b69082309130813021307120709490b380b3b25342514051b03150313210215354b153b150b1b051502121303210)) = box23832_9_gram4_run0 := by decide +kernel

private def box23832_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_9_gram4_run0.bind (run row23832Orientation.signs 12 0x428774a676a4769184917491978142316490719061902130))).map Grid.toRows)
private def box23832_9_gram4_run32 : Option (Grid 12) := box23832_9_gram4_run32Rows.map Grid.ofRows
private theorem box23832_9_gram4_run32_eq : (box23832_9_gram4_run0.bind (run row23832Orientation.signs 12 0x428774a676a4769184917491978142316490719061902130)) = box23832_9_gram4_run32 := by decide +kernel

private theorem box23832_9_gram4_run : box23832_9_gram3_left.bind (run row23832Orientation.signs 44 0x428774a676a4769184917491978142316490719061902130321021b5718591b381b360b243b194b043b0b69082309130813021307120709490b380b3b25342514051b03150313210215354b153b150b1b051502121303210) = box23832_9_gram4_run32 :=
  run_from_eq row23832Orientation.signs 32 12 0x428774a676a4769184917491978142316490719061902130321021b5718591b381b360b243b194b043b0b69082309130813021307120709490b380b3b25342514051b03150313210215354b153b150b1b051502121303210 box23832_9_gram4_run0_eq (box23832_9_gram4_run32_eq)

def box23832_9_gram4 : Tree 12 := .close 44 0x428774a676a4769184917491978142316490719061902130321021b5718591b381b360b243b194b043b0b69082309130813021307120709490b380b3b25342514051b03150313210215354b153b150b1b051502121303210
private theorem box23832_9_gram4_checked : box23832_9_gram4.checkToFrom row23832Orientation.signs (fun _ => false) box23832_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box23832_9_gram4_run (by decide +kernel)

private def box23832_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_9_gram3_right.bind (run row23832Orientation.signs 7 0xa3948451a541a1b481b354b15021))).map Grid.toRows)
private def box23832_9_gram5_run0 : Option (Grid 12) := box23832_9_gram5_run0Rows.map Grid.ofRows
private theorem box23832_9_gram5_run0_eq : (box23832_9_gram3_right.bind (run row23832Orientation.signs 7 0xa3948451a541a1b481b354b15021)) = box23832_9_gram5_run0 := by decide +kernel

private theorem box23832_9_gram5_run : box23832_9_gram3_right.bind (run row23832Orientation.signs 7 0xa3948451a541a1b481b354b15021) = box23832_9_gram5_run0 :=
  box23832_9_gram5_run0_eq

private def box23832_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_9_gram5_run0 0 0 1 11 (132545515867838) false).map Grid.toRows)
private def box23832_9_gram5_left : Option (Grid 12) := box23832_9_gram5_leftRows.map Grid.ofRows
private theorem box23832_9_gram5_left_eq : splitChild? row23832Orientation.signs box23832_9_gram5_run0 0 0 1 11 (132545515867838) false = box23832_9_gram5_left := by decide +kernel

private def box23832_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_9_gram5_run0 0 0 1 11 (132545515867838) true).map Grid.toRows)
private def box23832_9_gram5_right : Option (Grid 12) := box23832_9_gram5_rightRows.map Grid.ofRows
private theorem box23832_9_gram5_right_eq : splitChild? row23832Orientation.signs box23832_9_gram5_run0 0 0 1 11 (132545515867838) true = box23832_9_gram5_right := by decide +kernel

private def box23832_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_9_gram5_left.bind (run row23832Orientation.signs 32 0xa37560b2a072a543a243a372b2534253a243a37261b0b6903210a3754253a543a24360b2a372b69074902130321021b5ba947094a584a874b253425394b074902130321021b57385709485b394b384b39083b25343514051534180b354b143b150b1b051b031))).map Grid.toRows)
private def box23832_9_gram6_run0 : Option (Grid 12) := box23832_9_gram6_run0Rows.map Grid.ofRows
private theorem box23832_9_gram6_run0_eq : (box23832_9_gram5_left.bind (run row23832Orientation.signs 32 0xa37560b2a072a543a243a372b2534253a243a37261b0b6903210a3754253a543a24360b2a372b69074902130321021b5ba947094a584a874b253425394b074902130321021b57385709485b394b384b39083b25343514051534180b354b143b150b1b051b031)) = box23832_9_gram6_run0 := by decide +kernel

private def box23832_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_9_gram6_run0.bind (run row23832Orientation.signs 19 0xa37560b2a072a543a243a372b2534253a243a37261b0b6903210a3754253a543a24360b2a372))).map Grid.toRows)
private def box23832_9_gram6_run32 : Option (Grid 12) := box23832_9_gram6_run32Rows.map Grid.ofRows
private theorem box23832_9_gram6_run32_eq : (box23832_9_gram6_run0.bind (run row23832Orientation.signs 19 0xa37560b2a072a543a243a372b2534253a243a37261b0b6903210a3754253a543a24360b2a372)) = box23832_9_gram6_run32 := by decide +kernel

private theorem box23832_9_gram6_run : box23832_9_gram5_left.bind (run row23832Orientation.signs 51 0xa37560b2a072a543a243a372b2534253a243a37261b0b6903210a3754253a543a24360b2a372b69074902130321021b5ba947094a584a874b253425394b074902130321021b57385709485b394b384b39083b25343514051534180b354b143b150b1b051b031) = box23832_9_gram6_run32 :=
  run_from_eq row23832Orientation.signs 32 19 0xa37560b2a072a543a243a372b2534253a243a37261b0b6903210a3754253a543a24360b2a372b69074902130321021b5ba947094a584a874b253425394b074902130321021b57385709485b394b384b39083b25343514051534180b354b143b150b1b051b031 box23832_9_gram6_run0_eq (box23832_9_gram6_run32_eq)

private def box23832_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_9_gram6_run32 0 0 1 11 (129447679677796) false).map Grid.toRows)
private def box23832_9_gram6_left : Option (Grid 12) := box23832_9_gram6_leftRows.map Grid.ofRows
private theorem box23832_9_gram6_left_eq : splitChild? row23832Orientation.signs box23832_9_gram6_run32 0 0 1 11 (129447679677796) false = box23832_9_gram6_left := by decide +kernel

private def box23832_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_9_gram6_run32 0 0 1 11 (129447679677796) true).map Grid.toRows)
private def box23832_9_gram6_right : Option (Grid 12) := box23832_9_gram6_rightRows.map Grid.ofRows
private theorem box23832_9_gram6_right_eq : splitChild? row23832Orientation.signs box23832_9_gram6_run32 0 0 1 11 (129447679677796) true = box23832_9_gram6_right := by decide +kernel

private def box23832_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_9_gram6_left.bind (run row23832Orientation.signs 32 0xa64164a0649061a8a18661b5a875a1b461a460a4a094a072a5416490ba60a96065a8a186a875a584a28484b382b39083b253425360b2a072a0b1a09143514051a54194b061b0b6906190ba403210a18691b521b5a875a194a584a874a96495b385b384b380b3b253a543a24360b254b153b143b150b1b051b031b69064906190))).map Grid.toRows)
private def box23832_9_gram7_run0 : Option (Grid 12) := box23832_9_gram7_run0Rows.map Grid.ofRows
private theorem box23832_9_gram7_run0_eq : (box23832_9_gram6_left.bind (run row23832Orientation.signs 32 0xa64164a0649061a8a18661b5a875a1b461a460a4a094a072a5416490ba60a96065a8a186a875a584a28484b382b39083b253425360b2a072a0b1a09143514051a54194b061b0b6906190ba403210a18691b521b5a875a194a584a874a96495b385b384b380b3b253a543a24360b254b153b143b150b1b051b031b69064906190)) = box23832_9_gram7_run0 := by decide +kernel

private def box23832_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_9_gram7_run0.bind (run row23832Orientation.signs 32 0xa64164a0649061a8a18661b5a875a1b461a460a4a094a072a5416490ba60a96065a8a186a875a584a28484b382b39083b253425360b2a072a0b1a09143514051))).map Grid.toRows)
private def box23832_9_gram7_run32 : Option (Grid 12) := box23832_9_gram7_run32Rows.map Grid.ofRows
private theorem box23832_9_gram7_run32_eq : (box23832_9_gram7_run0.bind (run row23832Orientation.signs 32 0xa64164a0649061a8a18661b5a875a1b461a460a4a094a072a5416490ba60a96065a8a186a875a584a28484b382b39083b253425360b2a072a0b1a09143514051)) = box23832_9_gram7_run32 := by decide +kernel

private theorem box23832_9_gram7_run : box23832_9_gram6_left.bind (run row23832Orientation.signs 64 0xa64164a0649061a8a18661b5a875a1b461a460a4a094a072a5416490ba60a96065a8a186a875a584a28484b382b39083b253425360b2a072a0b1a09143514051a54194b061b0b6906190ba403210a18691b521b5a875a194a584a874a96495b385b384b380b3b253a543a24360b254b153b143b150b1b051b031b69064906190) = box23832_9_gram7_run32 :=
  run_from_eq row23832Orientation.signs 32 32 0xa64164a0649061a8a18661b5a875a1b461a460a4a094a072a5416490ba60a96065a8a186a875a584a28484b382b39083b253425360b2a072a0b1a09143514051a54194b061b0b6906190ba403210a18691b521b5a875a194a584a874a96495b385b384b380b3b253a543a24360b254b153b143b150b1b051b031b69064906190 box23832_9_gram7_run0_eq (box23832_9_gram7_run32_eq)

def box23832_9_gram7 : Tree 12 := .close 64 0xa64164a0649061a8a18661b5a875a1b461a460a4a094a072a5416490ba60a96065a8a186a875a584a28484b382b39083b253425360b2a072a0b1a09143514051a54194b061b0b6906190ba403210a18691b521b5a875a194a584a874a96495b385b384b380b3b253a543a24360b254b153b143b150b1b051b031b69064906190
private theorem box23832_9_gram7_checked : box23832_9_gram7.checkToFrom row23832Orientation.signs (fun _ => false) box23832_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box23832_9_gram7_run (by decide +kernel)

private def box23832_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_9_gram6_right.bind (run row23832Orientation.signs 32 0x60a4a043a072a2b1a09143514051ba41a94164b021b0b690a186a385a875a1b4a584a87485b384b391b381b390b37453b253a54360b254b153b143b150b1b051b0316190))).map Grid.toRows)
private def box23832_9_gram8_run0 : Option (Grid 12) := box23832_9_gram8_run0Rows.map Grid.ofRows
private theorem box23832_9_gram8_run0_eq : (box23832_9_gram6_right.bind (run row23832Orientation.signs 32 0x60a4a043a072a2b1a09143514051ba41a94164b021b0b690a186a385a875a1b4a584a87485b384b391b381b390b37453b253a54360b254b153b143b150b1b051b0316190)) = box23832_9_gram8_run0 := by decide +kernel

private def box23832_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_9_gram8_run0.bind (run row23832Orientation.signs 2 0x60a4a043))).map Grid.toRows)
private def box23832_9_gram8_run32 : Option (Grid 12) := box23832_9_gram8_run32Rows.map Grid.ofRows
private theorem box23832_9_gram8_run32_eq : (box23832_9_gram8_run0.bind (run row23832Orientation.signs 2 0x60a4a043)) = box23832_9_gram8_run32 := by decide +kernel

private theorem box23832_9_gram8_run : box23832_9_gram6_right.bind (run row23832Orientation.signs 34 0x60a4a043a072a2b1a09143514051ba41a94164b021b0b690a186a385a875a1b4a584a87485b384b391b381b390b37453b253a54360b254b153b143b150b1b051b0316190) = box23832_9_gram8_run32 :=
  run_from_eq row23832Orientation.signs 32 2 0x60a4a043a072a2b1a09143514051ba41a94164b021b0b690a186a385a875a1b4a584a87485b384b391b381b390b37453b253a54360b254b153b143b150b1b051b0316190 box23832_9_gram8_run0_eq (box23832_9_gram8_run32_eq)

def box23832_9_gram8 : Tree 12 := .close 34 0x60a4a043a072a2b1a09143514051ba41a94164b021b0b690a186a385a875a1b4a584a87485b384b391b381b390b37453b253a54360b254b153b143b150b1b051b0316190
private theorem box23832_9_gram8_checked : box23832_9_gram8.checkToFrom row23832Orientation.signs (fun _ => false) box23832_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box23832_9_gram8_run (by decide +kernel)

def box23832_9_gram6 : Tree 12 := .split 51 0xa37560b2a072a543a243a372b2534253a243a37261b0b6903210a3754253a543a24360b2a372b69074902130321021b5ba947094a584a874b253425394b074902130321021b57385709485b394b384b39083b25343514051534180b354b143b150b1b051b031 1 11 (129447679677796) box23832_9_gram7 box23832_9_gram8
private theorem box23832_9_gram6_checked : box23832_9_gram6.checkToFrom row23832Orientation.signs (fun _ => false) box23832_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box23832_9_gram6_run box23832_9_gram6_left_eq box23832_9_gram6_right_eq box23832_9_gram7_checked box23832_9_gram8_checked

private def box23832_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_9_gram5_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_9_gram9_run0 : Option (Grid 12) := box23832_9_gram9_run0Rows.map Grid.ofRows
private theorem box23832_9_gram9_run0_eq : (box23832_9_gram5_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_9_gram9_run0 := by decide +kernel

private theorem box23832_9_gram9_run : box23832_9_gram5_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_9_gram9_run0 :=
  box23832_9_gram9_run0_eq

def box23832_9_gram9 : Tree 12 := .close 1 0xb031
private theorem box23832_9_gram9_checked : box23832_9_gram9.checkToFrom row23832Orientation.signs (fun _ => false) box23832_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box23832_9_gram9_run (by decide +kernel)

def box23832_9_gram5 : Tree 12 := .split 7 0xa3948451a541a1b481b354b15021 1 11 (132545515867838) box23832_9_gram6 box23832_9_gram9
private theorem box23832_9_gram5_checked : box23832_9_gram5.checkToFrom row23832Orientation.signs (fun _ => false) box23832_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box23832_9_gram5_run box23832_9_gram5_left_eq box23832_9_gram5_right_eq box23832_9_gram6_checked box23832_9_gram9_checked

def box23832_9_gram3 : Tree 12 := .split 0 0x0 1 11 (126349843487755) box23832_9_gram4 box23832_9_gram5
private theorem box23832_9_gram3_checked : box23832_9_gram3.checkToFrom row23832Orientation.signs (fun _ => false) box23832_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box23832_9_gram3_run box23832_9_gram3_left_eq box23832_9_gram3_right_eq box23832_9_gram4_checked box23832_9_gram5_checked

private def box23832_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_9_gram2_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_9_gram10_run0 : Option (Grid 12) := box23832_9_gram10_run0Rows.map Grid.ofRows
private theorem box23832_9_gram10_run0_eq : (box23832_9_gram2_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_9_gram10_run0 := by decide +kernel

private theorem box23832_9_gram10_run : box23832_9_gram2_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_9_gram10_run0 :=
  box23832_9_gram10_run0_eq

def box23832_9_gram10 : Tree 12 := .close 1 0xb031
private theorem box23832_9_gram10_checked : box23832_9_gram10.checkToFrom row23832Orientation.signs (fun _ => false) box23832_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box23832_9_gram10_run (by decide +kernel)

def box23832_9_gram2 : Tree 12 := .split 2 0x809191b5 1 11 (138741188247922) box23832_9_gram3 box23832_9_gram10
private theorem box23832_9_gram2_checked : box23832_9_gram2.checkToFrom row23832Orientation.signs (fun _ => false) box23832_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box23832_9_gram2_run box23832_9_gram2_left_eq box23832_9_gram2_right_eq box23832_9_gram3_checked box23832_9_gram10_checked

def box23832_9_gram0 : Tree 12 := .split 12 0x213032102153321021303210b295619495b3b09395832153 1 11 (113958498727588) box23832_9_gram1 box23832_9_gram2
private theorem box23832_9_gram0_checked : box23832_9_gram0.checkToFrom row23832Orientation.signs (fun _ => false) box23832_9_start = true :=
  Tree.checkToFrom_split_eq box23832_9_gram0_run box23832_9_gram0_left_eq box23832_9_gram0_right_eq box23832_9_gram1_checked box23832_9_gram2_checked

def box23832_9 : CoherenceTree 12 := .box box23832_9_gram0

theorem box23832_9_checked : box23832_9.withAngles row23832Pattern row23832Orientation.signs row23832Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23832Pattern) (s := row23832Orientation.signs) (cuts := row23832Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box23832_9_gram0)
    box23832_9_start_eq box23832_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
