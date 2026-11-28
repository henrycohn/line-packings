module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19788 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19788_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19788Pattern row19788Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box19788_4_start : Option (Grid 12) := box19788_4_startRows.map Grid.ofRows
private theorem box19788_4_start_eq : (some (angleStart row19788Pattern row19788Cuts (205265626766245, 205635062673177))) = box19788_4_start := by decide +kernel

private def box19788_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_4_start.bind (run row19788Orientation.signs 21 0x215365712130612032102153605260325021213032102153213032102153705150212130321063752153))).map Grid.toRows)
private def box19788_4_gram0_run0 : Option (Grid 12) := box19788_4_gram0_run0Rows.map Grid.ofRows
private theorem box19788_4_gram0_run0_eq : (box19788_4_start.bind (run row19788Orientation.signs 21 0x215365712130612032102153605260325021213032102153213032102153705150212130321063752153)) = box19788_4_gram0_run0 := by decide +kernel

private theorem box19788_4_gram0_run : box19788_4_start.bind (run row19788Orientation.signs 21 0x215365712130612032102153605260325021213032102153213032102153705150212130321063752153) = box19788_4_gram0_run0 :=
  box19788_4_gram0_run0_eq

private def box19788_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram0_run0 0 0 3 10 (-105646451096380) false).map Grid.toRows)
private def box19788_4_gram0_left : Option (Grid 12) := box19788_4_gram0_leftRows.map Grid.ofRows
private theorem box19788_4_gram0_left_eq : splitChild? row19788Orientation.signs box19788_4_gram0_run0 0 0 3 10 (-105646451096380) false = box19788_4_gram0_left := by decide +kernel

private def box19788_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram0_run0 0 0 3 10 (-105646451096380) true).map Grid.toRows)
private def box19788_4_gram0_right : Option (Grid 12) := box19788_4_gram0_rightRows.map Grid.ofRows
private theorem box19788_4_gram0_right_eq : splitChild? row19788Orientation.signs box19788_4_gram0_run0 0 0 3 10 (-105646451096380) true = box19788_4_gram0_right := by decide +kernel

private def box19788_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_4_gram0_left.bind (run row19788Orientation.signs 22 0x5362532121303210215353622130321021535362653221306320321021a5a1322130321021a5a13221303210))).map Grid.toRows)
private def box19788_4_gram1_run0 : Option (Grid 12) := box19788_4_gram1_run0Rows.map Grid.ofRows
private theorem box19788_4_gram1_run0_eq : (box19788_4_gram0_left.bind (run row19788Orientation.signs 22 0x5362532121303210215353622130321021535362653221306320321021a5a1322130321021a5a13221303210)) = box19788_4_gram1_run0 := by decide +kernel

private theorem box19788_4_gram1_run : box19788_4_gram0_left.bind (run row19788Orientation.signs 22 0x5362532121303210215353622130321021535362653221306320321021a5a1322130321021a5a13221303210) = box19788_4_gram1_run0 :=
  box19788_4_gram1_run0_eq

def box19788_4_gram1 : Tree 12 := .close 22 0x5362532121303210215353622130321021535362653221306320321021a5a1322130321021a5a13221303210
private theorem box19788_4_gram1_checked : box19788_4_gram1.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box19788_4_gram1_run (by decide +kernel)

private def box19788_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_4_gram0_right.bind (run row19788Orientation.signs 12 0x632060525021213032102153213032102153321021303210))).map Grid.toRows)
private def box19788_4_gram2_run0 : Option (Grid 12) := box19788_4_gram2_run0Rows.map Grid.ofRows
private theorem box19788_4_gram2_run0_eq : (box19788_4_gram0_right.bind (run row19788Orientation.signs 12 0x632060525021213032102153213032102153321021303210)) = box19788_4_gram2_run0 := by decide +kernel

private theorem box19788_4_gram2_run : box19788_4_gram0_right.bind (run row19788Orientation.signs 12 0x632060525021213032102153213032102153321021303210) = box19788_4_gram2_run0 :=
  box19788_4_gram2_run0_eq

private def box19788_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram2_run0 0 0 1 10 (127106557723942) false).map Grid.toRows)
private def box19788_4_gram2_left : Option (Grid 12) := box19788_4_gram2_leftRows.map Grid.ofRows
private theorem box19788_4_gram2_left_eq : splitChild? row19788Orientation.signs box19788_4_gram2_run0 0 0 1 10 (127106557723942) false = box19788_4_gram2_left := by decide +kernel

private def box19788_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram2_run0 0 0 1 10 (127106557723942) true).map Grid.toRows)
private def box19788_4_gram2_right : Option (Grid 12) := box19788_4_gram2_rightRows.map Grid.ofRows
private theorem box19788_4_gram2_right_eq : splitChild? row19788Orientation.signs box19788_4_gram2_run0 0 0 1 10 (127106557723942) true = box19788_4_gram2_right := by decide +kernel

private def box19788_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_4_gram2_left.bind (run row19788Orientation.signs 10 0x10535362502132102153536265322130321021a5))).map Grid.toRows)
private def box19788_4_gram3_run0 : Option (Grid 12) := box19788_4_gram3_run0Rows.map Grid.ofRows
private theorem box19788_4_gram3_run0_eq : (box19788_4_gram2_left.bind (run row19788Orientation.signs 10 0x10535362502132102153536265322130321021a5)) = box19788_4_gram3_run0 := by decide +kernel

private theorem box19788_4_gram3_run : box19788_4_gram2_left.bind (run row19788Orientation.signs 10 0x10535362502132102153536265322130321021a5) = box19788_4_gram3_run0 :=
  box19788_4_gram3_run0_eq

def box19788_4_gram3 : Tree 12 := .close 10 0x10535362502132102153536265322130321021a5
private theorem box19788_4_gram3_checked : box19788_4_gram3.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box19788_4_gram3_run (by decide +kernel)

private theorem box19788_4_gram4_run : box19788_4_gram2_right.bind (run row19788Orientation.signs 0 0x0) = box19788_4_gram2_right :=
  run_from_zero row19788Orientation.signs 0 box19788_4_gram2_right

private def box19788_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram2_right 0 0 3 10 (-61775695512145) false).map Grid.toRows)
private def box19788_4_gram4_left : Option (Grid 12) := box19788_4_gram4_leftRows.map Grid.ofRows
private theorem box19788_4_gram4_left_eq : splitChild? row19788Orientation.signs box19788_4_gram2_right 0 0 3 10 (-61775695512145) false = box19788_4_gram4_left := by decide +kernel

private def box19788_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram2_right 0 0 3 10 (-61775695512145) true).map Grid.toRows)
private def box19788_4_gram4_right : Option (Grid 12) := box19788_4_gram4_rightRows.map Grid.ofRows
private theorem box19788_4_gram4_right_eq : splitChild? row19788Orientation.signs box19788_4_gram2_right 0 0 3 10 (-61775695512145) true = box19788_4_gram4_right := by decide +kernel

private theorem box19788_4_gram5_run : box19788_4_gram4_left.bind (run row19788Orientation.signs 0 0x0) = box19788_4_gram4_left :=
  run_from_zero row19788Orientation.signs 0 box19788_4_gram4_left

private def box19788_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram4_left 0 0 1 10 (154930439706966) false).map Grid.toRows)
private def box19788_4_gram5_left : Option (Grid 12) := box19788_4_gram5_leftRows.map Grid.ofRows
private theorem box19788_4_gram5_left_eq : splitChild? row19788Orientation.signs box19788_4_gram4_left 0 0 1 10 (154930439706966) false = box19788_4_gram5_left := by decide +kernel

private def box19788_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram4_left 0 0 1 10 (154930439706966) true).map Grid.toRows)
private def box19788_4_gram5_right : Option (Grid 12) := box19788_4_gram5_rightRows.map Grid.ofRows
private theorem box19788_4_gram5_right_eq : splitChild? row19788Orientation.signs box19788_4_gram4_left 0 0 1 10 (154930439706966) true = box19788_4_gram5_right := by decide +kernel

private def box19788_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_4_gram5_left.bind (run row19788Orientation.signs 3 0xb052b251b1a5))).map Grid.toRows)
private def box19788_4_gram6_run0 : Option (Grid 12) := box19788_4_gram6_run0Rows.map Grid.ofRows
private theorem box19788_4_gram6_run0_eq : (box19788_4_gram5_left.bind (run row19788Orientation.signs 3 0xb052b251b1a5)) = box19788_4_gram6_run0 := by decide +kernel

private theorem box19788_4_gram6_run : box19788_4_gram5_left.bind (run row19788Orientation.signs 3 0xb052b251b1a5) = box19788_4_gram6_run0 :=
  box19788_4_gram6_run0_eq

private def box19788_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram6_run0 0 0 3 10 (-83711073304263) false).map Grid.toRows)
private def box19788_4_gram6_left : Option (Grid 12) := box19788_4_gram6_leftRows.map Grid.ofRows
private theorem box19788_4_gram6_left_eq : splitChild? row19788Orientation.signs box19788_4_gram6_run0 0 0 3 10 (-83711073304263) false = box19788_4_gram6_left := by decide +kernel

private def box19788_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram6_run0 0 0 3 10 (-83711073304263) true).map Grid.toRows)
private def box19788_4_gram6_right : Option (Grid 12) := box19788_4_gram6_rightRows.map Grid.ofRows
private theorem box19788_4_gram6_right_eq : splitChild? row19788Orientation.signs box19788_4_gram6_run0 0 0 3 10 (-83711073304263) true = box19788_4_gram6_right := by decide +kernel

private def box19788_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_4_gram6_left.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_4_gram7_run0 : Option (Grid 12) := box19788_4_gram7_run0Rows.map Grid.ofRows
private theorem box19788_4_gram7_run0_eq : (box19788_4_gram6_left.bind (run row19788Orientation.signs 1 0xa031)) = box19788_4_gram7_run0 := by decide +kernel

private theorem box19788_4_gram7_run : box19788_4_gram6_left.bind (run row19788Orientation.signs 1 0xa031) = box19788_4_gram7_run0 :=
  box19788_4_gram7_run0_eq

def box19788_4_gram7 : Tree 12 := .close 1 0xa031
private theorem box19788_4_gram7_checked : box19788_4_gram7.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box19788_4_gram7_run (by decide +kernel)

private theorem box19788_4_gram8_run : box19788_4_gram6_right.bind (run row19788Orientation.signs 0 0x0) = box19788_4_gram6_right :=
  run_from_zero row19788Orientation.signs 0 box19788_4_gram6_right

private def box19788_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram6_right 0 0 1 10 (141018498715454) false).map Grid.toRows)
private def box19788_4_gram8_left : Option (Grid 12) := box19788_4_gram8_leftRows.map Grid.ofRows
private theorem box19788_4_gram8_left_eq : splitChild? row19788Orientation.signs box19788_4_gram6_right 0 0 1 10 (141018498715454) false = box19788_4_gram8_left := by decide +kernel

private def box19788_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram6_right 0 0 1 10 (141018498715454) true).map Grid.toRows)
private def box19788_4_gram8_right : Option (Grid 12) := box19788_4_gram8_rightRows.map Grid.ofRows
private theorem box19788_4_gram8_right_eq : splitChild? row19788Orientation.signs box19788_4_gram6_right 0 0 1 10 (141018498715454) true = box19788_4_gram8_right := by decide +kernel

private def box19788_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_4_gram8_left.bind (run row19788Orientation.signs 17 0x3120215353623210215353623210637521535362653253412130321021a554a143a1))).map Grid.toRows)
private def box19788_4_gram9_run0 : Option (Grid 12) := box19788_4_gram9_run0Rows.map Grid.ofRows
private theorem box19788_4_gram9_run0_eq : (box19788_4_gram8_left.bind (run row19788Orientation.signs 17 0x3120215353623210215353623210637521535362653253412130321021a554a143a1)) = box19788_4_gram9_run0 := by decide +kernel

private theorem box19788_4_gram9_run : box19788_4_gram8_left.bind (run row19788Orientation.signs 17 0x3120215353623210215353623210637521535362653253412130321021a554a143a1) = box19788_4_gram9_run0 :=
  box19788_4_gram9_run0_eq

def box19788_4_gram9 : Tree 12 := .close 17 0x3120215353623210215353623210637521535362653253412130321021a554a143a1
private theorem box19788_4_gram9_checked : box19788_4_gram9.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box19788_4_gram9_run (by decide +kernel)

private def box19788_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_4_gram8_right.bind (run row19788Orientation.signs 32 0x431040988496907686759765869487a385a375a380a370a39753954353626052653240b1a3514351b051a051904154315031a8b084b064b06320321093b8b4a5b3a56375b05421535362b6526052653254b140b1b4a1b0a1b6719541534132a0213063203210b1a5637591a4b0542153605240b1b7a1b4a154a153a143a1b0a150a1a051a031))).map Grid.toRows)
private def box19788_4_gram10_run0 : Option (Grid 12) := box19788_4_gram10_run0Rows.map Grid.ofRows
private theorem box19788_4_gram10_run0_eq : (box19788_4_gram8_right.bind (run row19788Orientation.signs 32 0x431040988496907686759765869487a385a375a380a370a39753954353626052653240b1a3514351b051a051904154315031a8b084b064b06320321093b8b4a5b3a56375b05421535362b6526052653254b140b1b4a1b0a1b6719541534132a0213063203210b1a5637591a4b0542153605240b1b7a1b4a154a153a143a1b0a150a1a051a031)) = box19788_4_gram10_run0 := by decide +kernel

private def box19788_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_4_gram10_run0.bind (run row19788Orientation.signs 32 0x431040988496907686759765869487a385a375a380a370a39753954353626052653240b1a3514351b051a051904154315031a8b084b064b06320321093b8b4a5b3a56375b054))).map Grid.toRows)
private def box19788_4_gram10_run32 : Option (Grid 12) := box19788_4_gram10_run32Rows.map Grid.ofRows
private theorem box19788_4_gram10_run32_eq : (box19788_4_gram10_run0.bind (run row19788Orientation.signs 32 0x431040988496907686759765869487a385a375a380a370a39753954353626052653240b1a3514351b051a051904154315031a8b084b064b06320321093b8b4a5b3a56375b054)) = box19788_4_gram10_run32 := by decide +kernel

private def box19788_4_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_4_gram10_run32.bind (run row19788Orientation.signs 3 0x431040988496))).map Grid.toRows)
private def box19788_4_gram10_run64 : Option (Grid 12) := box19788_4_gram10_run64Rows.map Grid.ofRows
private theorem box19788_4_gram10_run64_eq : (box19788_4_gram10_run32.bind (run row19788Orientation.signs 3 0x431040988496)) = box19788_4_gram10_run64 := by decide +kernel

private theorem box19788_4_gram10_run : box19788_4_gram8_right.bind (run row19788Orientation.signs 67 0x431040988496907686759765869487a385a375a380a370a39753954353626052653240b1a3514351b051a051904154315031a8b084b064b06320321093b8b4a5b3a56375b05421535362b6526052653254b140b1b4a1b0a1b6719541534132a0213063203210b1a5637591a4b0542153605240b1b7a1b4a154a153a143a1b0a150a1a051a031) = box19788_4_gram10_run64 :=
  run_from_eq row19788Orientation.signs 32 35 0x431040988496907686759765869487a385a375a380a370a39753954353626052653240b1a3514351b051a051904154315031a8b084b064b06320321093b8b4a5b3a56375b05421535362b6526052653254b140b1b4a1b0a1b6719541534132a0213063203210b1a5637591a4b0542153605240b1b7a1b4a154a153a143a1b0a150a1a051a031 box19788_4_gram10_run0_eq (run_from_eq row19788Orientation.signs 32 3 0x431040988496907686759765869487a385a375a380a370a39753954353626052653240b1a3514351b051a051904154315031a8b084b064b06320321093b8b4a5b3a56375b054 box19788_4_gram10_run32_eq (box19788_4_gram10_run64_eq))

def box19788_4_gram10 : Tree 12 := .close 67 0x431040988496907686759765869487a385a375a380a370a39753954353626052653240b1a3514351b051a051904154315031a8b084b064b06320321093b8b4a5b3a56375b05421535362b6526052653254b140b1b4a1b0a1b6719541534132a0213063203210b1a5637591a4b0542153605240b1b7a1b4a154a153a143a1b0a150a1a051a031
private theorem box19788_4_gram10_checked : box19788_4_gram10.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box19788_4_gram10_run (by decide +kernel)

def box19788_4_gram8 : Tree 12 := .split 0 0x0 1 10 (141018498715454) box19788_4_gram9 box19788_4_gram10
private theorem box19788_4_gram8_checked : box19788_4_gram8.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box19788_4_gram8_run box19788_4_gram8_left_eq box19788_4_gram8_right_eq box19788_4_gram9_checked box19788_4_gram10_checked

def box19788_4_gram6 : Tree 12 := .split 3 0xb052b251b1a5 3 10 (-83711073304263) box19788_4_gram7 box19788_4_gram8
private theorem box19788_4_gram6_checked : box19788_4_gram6.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box19788_4_gram6_run box19788_4_gram6_left_eq box19788_4_gram6_right_eq box19788_4_gram7_checked box19788_4_gram8_checked

private def box19788_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_4_gram5_right.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_4_gram11_run0 : Option (Grid 12) := box19788_4_gram11_run0Rows.map Grid.ofRows
private theorem box19788_4_gram11_run0_eq : (box19788_4_gram5_right.bind (run row19788Orientation.signs 1 0xa031)) = box19788_4_gram11_run0 := by decide +kernel

private theorem box19788_4_gram11_run : box19788_4_gram5_right.bind (run row19788Orientation.signs 1 0xa031) = box19788_4_gram11_run0 :=
  box19788_4_gram11_run0_eq

def box19788_4_gram11 : Tree 12 := .close 1 0xa031
private theorem box19788_4_gram11_checked : box19788_4_gram11.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box19788_4_gram11_run (by decide +kernel)

def box19788_4_gram5 : Tree 12 := .split 0 0x0 1 10 (154930439706966) box19788_4_gram6 box19788_4_gram11
private theorem box19788_4_gram5_checked : box19788_4_gram5.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box19788_4_gram5_run box19788_4_gram5_left_eq box19788_4_gram5_right_eq box19788_4_gram6_checked box19788_4_gram11_checked

private theorem box19788_4_gram12_run : box19788_4_gram4_right.bind (run row19788Orientation.signs 0 0x0) = box19788_4_gram4_right :=
  run_from_zero row19788Orientation.signs 0 box19788_4_gram4_right

private def box19788_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram4_right 0 0 1 10 (166370810198559) false).map Grid.toRows)
private def box19788_4_gram12_left : Option (Grid 12) := box19788_4_gram12_leftRows.map Grid.ofRows
private theorem box19788_4_gram12_left_eq : splitChild? row19788Orientation.signs box19788_4_gram4_right 0 0 1 10 (166370810198559) false = box19788_4_gram12_left := by decide +kernel

private def box19788_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram4_right 0 0 1 10 (166370810198559) true).map Grid.toRows)
private def box19788_4_gram12_right : Option (Grid 12) := box19788_4_gram12_rightRows.map Grid.ofRows
private theorem box19788_4_gram12_right_eq : splitChild? row19788Orientation.signs box19788_4_gram4_right 0 0 1 10 (166370810198559) true = box19788_4_gram12_right := by decide +kernel

private theorem box19788_4_gram13_run : box19788_4_gram12_left.bind (run row19788Orientation.signs 0 0x0) = box19788_4_gram12_left :=
  run_from_zero row19788Orientation.signs 0 box19788_4_gram12_left

private def box19788_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram12_left 0 0 3 10 (-39840317720028) false).map Grid.toRows)
private def box19788_4_gram13_left : Option (Grid 12) := box19788_4_gram13_leftRows.map Grid.ofRows
private theorem box19788_4_gram13_left_eq : splitChild? row19788Orientation.signs box19788_4_gram12_left 0 0 3 10 (-39840317720028) false = box19788_4_gram13_left := by decide +kernel

private def box19788_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram12_left 0 0 3 10 (-39840317720028) true).map Grid.toRows)
private def box19788_4_gram13_right : Option (Grid 12) := box19788_4_gram13_rightRows.map Grid.ofRows
private theorem box19788_4_gram13_right_eq : splitChild? row19788Orientation.signs box19788_4_gram12_left 0 0 3 10 (-39840317720028) true = box19788_4_gram13_right := by decide +kernel

private def box19788_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_4_gram13_left.bind (run row19788Orientation.signs 1 0xa253))).map Grid.toRows)
private def box19788_4_gram14_run0 : Option (Grid 12) := box19788_4_gram14_run0Rows.map Grid.ofRows
private theorem box19788_4_gram14_run0_eq : (box19788_4_gram13_left.bind (run row19788Orientation.signs 1 0xa253)) = box19788_4_gram14_run0 := by decide +kernel

private theorem box19788_4_gram14_run : box19788_4_gram13_left.bind (run row19788Orientation.signs 1 0xa253) = box19788_4_gram14_run0 :=
  box19788_4_gram14_run0_eq

private def box19788_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram14_run0 0 0 1 10 (146738683961250) false).map Grid.toRows)
private def box19788_4_gram14_left : Option (Grid 12) := box19788_4_gram14_leftRows.map Grid.ofRows
private theorem box19788_4_gram14_left_eq : splitChild? row19788Orientation.signs box19788_4_gram14_run0 0 0 1 10 (146738683961250) false = box19788_4_gram14_left := by decide +kernel

private def box19788_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram14_run0 0 0 1 10 (146738683961250) true).map Grid.toRows)
private def box19788_4_gram14_right : Option (Grid 12) := box19788_4_gram14_rightRows.map Grid.ofRows
private theorem box19788_4_gram14_right_eq : splitChild? row19788Orientation.signs box19788_4_gram14_run0 0 0 1 10 (146738683961250) true = box19788_4_gram14_right := by decide +kernel

private def box19788_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_4_gram14_left.bind (run row19788Orientation.signs 20 0x10535362502121303210215353622130321021535362321021a5a2535362653221306320321021a5))).map Grid.toRows)
private def box19788_4_gram15_run0 : Option (Grid 12) := box19788_4_gram15_run0Rows.map Grid.ofRows
private theorem box19788_4_gram15_run0_eq : (box19788_4_gram14_left.bind (run row19788Orientation.signs 20 0x10535362502121303210215353622130321021535362321021a5a2535362653221306320321021a5)) = box19788_4_gram15_run0 := by decide +kernel

private theorem box19788_4_gram15_run : box19788_4_gram14_left.bind (run row19788Orientation.signs 20 0x10535362502121303210215353622130321021535362321021a5a2535362653221306320321021a5) = box19788_4_gram15_run0 :=
  box19788_4_gram15_run0_eq

def box19788_4_gram15 : Tree 12 := .close 20 0x10535362502121303210215353622130321021535362321021a5a2535362653221306320321021a5
private theorem box19788_4_gram15_checked : box19788_4_gram15.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box19788_4_gram15_run (by decide +kernel)

private def box19788_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_4_gram14_right.bind (run row19788Orientation.signs 27 0x105353625021213032102153536221303210215353622130321063752153536232a02130a25353626532534132a054a143a1a051a031))).map Grid.toRows)
private def box19788_4_gram16_run0 : Option (Grid 12) := box19788_4_gram16_run0Rows.map Grid.ofRows
private theorem box19788_4_gram16_run0_eq : (box19788_4_gram14_right.bind (run row19788Orientation.signs 27 0x105353625021213032102153536221303210215353622130321063752153536232a02130a25353626532534132a054a143a1a051a031)) = box19788_4_gram16_run0 := by decide +kernel

private theorem box19788_4_gram16_run : box19788_4_gram14_right.bind (run row19788Orientation.signs 27 0x105353625021213032102153536221303210215353622130321063752153536232a02130a25353626532534132a054a143a1a051a031) = box19788_4_gram16_run0 :=
  box19788_4_gram16_run0_eq

def box19788_4_gram16 : Tree 12 := .close 27 0x105353625021213032102153536221303210215353622130321063752153536232a02130a25353626532534132a054a143a1a051a031
private theorem box19788_4_gram16_checked : box19788_4_gram16.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box19788_4_gram16_run (by decide +kernel)

def box19788_4_gram14 : Tree 12 := .split 1 0xa253 1 10 (146738683961250) box19788_4_gram15 box19788_4_gram16
private theorem box19788_4_gram14_checked : box19788_4_gram14.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box19788_4_gram14_run box19788_4_gram14_left_eq box19788_4_gram14_right_eq box19788_4_gram15_checked box19788_4_gram16_checked

private def box19788_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_4_gram13_right.bind (run row19788Orientation.signs 16 0x53623210637575a321535362653232a06320637575a3a2536052a051503153a7))).map Grid.toRows)
private def box19788_4_gram17_run0 : Option (Grid 12) := box19788_4_gram17_run0Rows.map Grid.ofRows
private theorem box19788_4_gram17_run0_eq : (box19788_4_gram13_right.bind (run row19788Orientation.signs 16 0x53623210637575a321535362653232a06320637575a3a2536052a051503153a7)) = box19788_4_gram17_run0 := by decide +kernel

private theorem box19788_4_gram17_run : box19788_4_gram13_right.bind (run row19788Orientation.signs 16 0x53623210637575a321535362653232a06320637575a3a2536052a051503153a7) = box19788_4_gram17_run0 :=
  box19788_4_gram17_run0_eq

def box19788_4_gram17 : Tree 12 := .close 16 0x53623210637575a321535362653232a06320637575a3a2536052a051503153a7
private theorem box19788_4_gram17_checked : box19788_4_gram17.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box19788_4_gram17_run (by decide +kernel)

def box19788_4_gram13 : Tree 12 := .split 0 0x0 3 10 (-39840317720028) box19788_4_gram14 box19788_4_gram17
private theorem box19788_4_gram13_checked : box19788_4_gram13.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box19788_4_gram13_run box19788_4_gram13_left_eq box19788_4_gram13_right_eq box19788_4_gram14_checked box19788_4_gram17_checked

private theorem box19788_4_gram18_run : box19788_4_gram12_right.bind (run row19788Orientation.signs 0 0x0) = box19788_4_gram12_right :=
  run_from_zero row19788Orientation.signs 0 box19788_4_gram12_right

private def box19788_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram12_right 0 0 3 10 (-39840317720028) false).map Grid.toRows)
private def box19788_4_gram18_left : Option (Grid 12) := box19788_4_gram18_leftRows.map Grid.ofRows
private theorem box19788_4_gram18_left_eq : splitChild? row19788Orientation.signs box19788_4_gram12_right 0 0 3 10 (-39840317720028) false = box19788_4_gram18_left := by decide +kernel

private def box19788_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19788Orientation.signs box19788_4_gram12_right 0 0 3 10 (-39840317720028) true).map Grid.toRows)
private def box19788_4_gram18_right : Option (Grid 12) := box19788_4_gram18_rightRows.map Grid.ofRows
private theorem box19788_4_gram18_right_eq : splitChild? row19788Orientation.signs box19788_4_gram12_right 0 0 3 10 (-39840317720028) true = box19788_4_gram18_right := by decide +kernel

private def box19788_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_4_gram18_left.bind (run row19788Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19788_4_gram19_run0 : Option (Grid 12) := box19788_4_gram19_run0Rows.map Grid.ofRows
private theorem box19788_4_gram19_run0_eq : (box19788_4_gram18_left.bind (run row19788Orientation.signs 1 0xa031)) = box19788_4_gram19_run0 := by decide +kernel

private theorem box19788_4_gram19_run : box19788_4_gram18_left.bind (run row19788Orientation.signs 1 0xa031) = box19788_4_gram19_run0 :=
  box19788_4_gram19_run0_eq

def box19788_4_gram19 : Tree 12 := .close 1 0xa031
private theorem box19788_4_gram19_checked : box19788_4_gram19.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box19788_4_gram19_run (by decide +kernel)

private def box19788_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19788_4_gram18_right.bind (run row19788Orientation.signs 26 0x5362653263203210637575a32153536265323210637575a32153536221303210215353626571213061203210637575a3215353a7))).map Grid.toRows)
private def box19788_4_gram20_run0 : Option (Grid 12) := box19788_4_gram20_run0Rows.map Grid.ofRows
private theorem box19788_4_gram20_run0_eq : (box19788_4_gram18_right.bind (run row19788Orientation.signs 26 0x5362653263203210637575a32153536265323210637575a32153536221303210215353626571213061203210637575a3215353a7)) = box19788_4_gram20_run0 := by decide +kernel

private theorem box19788_4_gram20_run : box19788_4_gram18_right.bind (run row19788Orientation.signs 26 0x5362653263203210637575a32153536265323210637575a32153536221303210215353626571213061203210637575a3215353a7) = box19788_4_gram20_run0 :=
  box19788_4_gram20_run0_eq

def box19788_4_gram20 : Tree 12 := .close 26 0x5362653263203210637575a32153536265323210637575a32153536221303210215353626571213061203210637575a3215353a7
private theorem box19788_4_gram20_checked : box19788_4_gram20.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box19788_4_gram20_run (by decide +kernel)

def box19788_4_gram18 : Tree 12 := .split 0 0x0 3 10 (-39840317720028) box19788_4_gram19 box19788_4_gram20
private theorem box19788_4_gram18_checked : box19788_4_gram18.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box19788_4_gram18_run box19788_4_gram18_left_eq box19788_4_gram18_right_eq box19788_4_gram19_checked box19788_4_gram20_checked

def box19788_4_gram12 : Tree 12 := .split 0 0x0 1 10 (166370810198559) box19788_4_gram13 box19788_4_gram18
private theorem box19788_4_gram12_checked : box19788_4_gram12.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box19788_4_gram12_run box19788_4_gram12_left_eq box19788_4_gram12_right_eq box19788_4_gram13_checked box19788_4_gram18_checked

def box19788_4_gram4 : Tree 12 := .split 0 0x0 3 10 (-61775695512145) box19788_4_gram5 box19788_4_gram12
private theorem box19788_4_gram4_checked : box19788_4_gram4.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box19788_4_gram4_run box19788_4_gram4_left_eq box19788_4_gram4_right_eq box19788_4_gram5_checked box19788_4_gram12_checked

def box19788_4_gram2 : Tree 12 := .split 12 0x632060525021213032102153213032102153321021303210 1 10 (127106557723942) box19788_4_gram3 box19788_4_gram4
private theorem box19788_4_gram2_checked : box19788_4_gram2.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box19788_4_gram2_run box19788_4_gram2_left_eq box19788_4_gram2_right_eq box19788_4_gram3_checked box19788_4_gram4_checked

def box19788_4_gram0 : Tree 12 := .split 21 0x215365712130612032102153605260325021213032102153213032102153705150212130321063752153 3 10 (-105646451096380) box19788_4_gram1 box19788_4_gram2
private theorem box19788_4_gram0_checked : box19788_4_gram0.checkToFrom row19788Orientation.signs (fun _ => false) box19788_4_start = true :=
  Tree.checkToFrom_split_eq box19788_4_gram0_run box19788_4_gram0_left_eq box19788_4_gram0_right_eq box19788_4_gram1_checked box19788_4_gram2_checked

def box19788_4 : CoherenceTree 12 := .box box19788_4_gram0

theorem box19788_4_checked : box19788_4.withAngles row19788Pattern row19788Orientation.signs row19788Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19788Pattern) (s := row19788Orientation.signs) (cuts := row19788Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box19788_4_gram0)
    box19788_4_start_eq box19788_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
