module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

/-! # Gram checks for row 21995 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_11_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram177_right.bind (run row21995Orientation.signs 3 0x908380535310))).map Grid.toRows)
private def box21995_11_gram193_run0 : Option (Grid 12) := box21995_11_gram193_run0Rows.map Grid.ofRows
private theorem box21995_11_gram193_run0_eq : (box21995_11_gram177_right.bind (run row21995Orientation.signs 3 0x908380535310)) = box21995_11_gram193_run0 := by decide +kernel

private theorem box21995_11_gram193_run : box21995_11_gram177_right.bind (run row21995Orientation.signs 3 0x908380535310) = box21995_11_gram193_run0 :=
  box21995_11_gram193_run0_eq

private def box21995_11_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram193_run0 0 0 1 11 (109455238963109) false).map Grid.toRows)
private def box21995_11_gram193_left : Option (Grid 12) := box21995_11_gram193_leftRows.map Grid.ofRows
private theorem box21995_11_gram193_left_eq : splitChild? row21995Orientation.signs box21995_11_gram193_run0 0 0 1 11 (109455238963109) false = box21995_11_gram193_left := by decide +kernel

private def box21995_11_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram193_run0 0 0 1 11 (109455238963109) true).map Grid.toRows)
private def box21995_11_gram193_right : Option (Grid 12) := box21995_11_gram193_rightRows.map Grid.ofRows
private theorem box21995_11_gram193_right_eq : splitChild? row21995Orientation.signs box21995_11_gram193_run0 0 0 1 11 (109455238963109) true = box21995_11_gram193_right := by decide +kernel

private def box21995_11_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram193_left.bind (run row21995Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box21995_11_gram194_run0 : Option (Grid 12) := box21995_11_gram194_run0Rows.map Grid.ofRows
private theorem box21995_11_gram194_run0_eq : (box21995_11_gram193_left.bind (run row21995Orientation.signs 1 0x85b1)) = box21995_11_gram194_run0 := by decide +kernel

private theorem box21995_11_gram194_run : box21995_11_gram193_left.bind (run row21995Orientation.signs 1 0x85b1) = box21995_11_gram194_run0 :=
  box21995_11_gram194_run0_eq

private def box21995_11_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram194_run0 0 0 0 5 (202850237794067) false).map Grid.toRows)
private def box21995_11_gram194_left : Option (Grid 12) := box21995_11_gram194_leftRows.map Grid.ofRows
private theorem box21995_11_gram194_left_eq : splitChild? row21995Orientation.signs box21995_11_gram194_run0 0 0 0 5 (202850237794067) false = box21995_11_gram194_left := by decide +kernel

private def box21995_11_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram194_run0 0 0 0 5 (202850237794067) true).map Grid.toRows)
private def box21995_11_gram194_right : Option (Grid 12) := box21995_11_gram194_rightRows.map Grid.ofRows
private theorem box21995_11_gram194_right_eq : splitChild? row21995Orientation.signs box21995_11_gram194_run0 0 0 0 5 (202850237794067) true = box21995_11_gram194_right := by decide +kernel

private def box21995_11_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram194_left.bind (run row21995Orientation.signs 23 0x8493435143b0b460946054b140b1b46060b27032b690712032107385908380537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram195_run0 : Option (Grid 12) := box21995_11_gram195_run0Rows.map Grid.ofRows
private theorem box21995_11_gram195_run0_eq : (box21995_11_gram194_left.bind (run row21995Orientation.signs 23 0x8493435143b0b460946054b140b1b46060b27032b690712032107385908380537032b351b251b051325021505310)) = box21995_11_gram195_run0 := by decide +kernel

private theorem box21995_11_gram195_run : box21995_11_gram194_left.bind (run row21995Orientation.signs 23 0x8493435143b0b460946054b140b1b46060b27032b690712032107385908380537032b351b251b051325021505310) = box21995_11_gram195_run0 :=
  box21995_11_gram195_run0_eq

private def box21995_11_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram195_run0 0 0 1 11 (106656596677842) false).map Grid.toRows)
private def box21995_11_gram195_left : Option (Grid 12) := box21995_11_gram195_leftRows.map Grid.ofRows
private theorem box21995_11_gram195_left_eq : splitChild? row21995Orientation.signs box21995_11_gram195_run0 0 0 1 11 (106656596677842) false = box21995_11_gram195_left := by decide +kernel

private def box21995_11_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram195_run0 0 0 1 11 (106656596677842) true).map Grid.toRows)
private def box21995_11_gram195_right : Option (Grid 12) := box21995_11_gram195_rightRows.map Grid.ofRows
private theorem box21995_11_gram195_right_eq : splitChild? row21995Orientation.signs box21995_11_gram195_run0 0 0 1 11 (106656596677842) true = box21995_11_gram195_right := by decide +kernel

private def box21995_11_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram195_left.bind (run row21995Orientation.signs 32 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a0b3a89384b1a2b140b18491a3b0b4a0a690b4609460a3b8a094a854b732a5b154b1a0b140b18491a091b4a0b460946084baa1b57385a164a5b3a0b340b1a6b091b061b0b4a0b690b460a3b8a0b390838153a8b240b1b4a0b460a3b898b385b382b3a0b3a8b260b240b1b690b460b720b310a3b882b3a8b2a0b260b240b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram196_run0 : Option (Grid 12) := box21995_11_gram196_run0Rows.map Grid.ofRows
private theorem box21995_11_gram196_run0_eq : (box21995_11_gram195_left.bind (run row21995Orientation.signs 32 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a0b3a89384b1a2b140b18491a3b0b4a0a690b4609460a3b8a094a854b732a5b154b1a0b140b18491a091b4a0b460946084baa1b57385a164a5b3a0b340b1a6b091b061b0b4a0b690b460a3b8a0b390838153a8b240b1b4a0b460a3b898b385b382b3a0b3a8b260b240b1b690b460b720b310a3b882b3a8b2a0b260b240b1b351b251b051)) = box21995_11_gram196_run0 := by decide +kernel

private def box21995_11_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram196_run0.bind (run row21995Orientation.signs 32 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a0b3a89384b1a2b140b18491a3b0b4a0a690b4609460a3b8a094a854b732a5b154b1a0b140b18491a091b4a0b460946084baa1b57385a164a5b3a0b340b1a6b091b061b0))).map Grid.toRows)
private def box21995_11_gram196_run32 : Option (Grid 12) := box21995_11_gram196_run32Rows.map Grid.ofRows
private theorem box21995_11_gram196_run32_eq : (box21995_11_gram196_run0.bind (run row21995Orientation.signs 32 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a0b3a89384b1a2b140b18491a3b0b4a0a690b4609460a3b8a094a854b732a5b154b1a0b140b18491a091b4a0b460946084baa1b57385a164a5b3a0b340b1a6b091b061b0)) = box21995_11_gram196_run32 := by decide +kernel

private def box21995_11_gram196_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram196_run32.bind (run row21995Orientation.signs 17 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a0b3a893))).map Grid.toRows)
private def box21995_11_gram196_run64 : Option (Grid 12) := box21995_11_gram196_run64Rows.map Grid.ofRows
private theorem box21995_11_gram196_run64_eq : (box21995_11_gram196_run32.bind (run row21995Orientation.signs 17 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a0b3a893)) = box21995_11_gram196_run64 := by decide +kernel

private theorem box21995_11_gram196_run : box21995_11_gram195_left.bind (run row21995Orientation.signs 81 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a0b3a89384b1a2b140b18491a3b0b4a0a690b4609460a3b8a094a854b732a5b154b1a0b140b18491a091b4a0b460946084baa1b57385a164a5b3a0b340b1a6b091b061b0b4a0b690b460a3b8a0b390838153a8b240b1b4a0b460a3b898b385b382b3a0b3a8b260b240b1b690b460b720b310a3b882b3a8b2a0b260b240b1b351b251b051) = box21995_11_gram196_run64 :=
  run_from_eq row21995Orientation.signs 32 49 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a0b3a89384b1a2b140b18491a3b0b4a0a690b4609460a3b8a094a854b732a5b154b1a0b140b18491a091b4a0b460946084baa1b57385a164a5b3a0b340b1a6b091b061b0b4a0b690b460a3b8a0b390838153a8b240b1b4a0b460a3b898b385b382b3a0b3a8b260b240b1b690b460b720b310a3b882b3a8b2a0b260b240b1b351b251b051 box21995_11_gram196_run0_eq (run_from_eq row21995Orientation.signs 32 17 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a0b3a89384b1a2b140b18491a3b0b4a0a690b4609460a3b8a094a854b732a5b154b1a0b140b18491a091b4a0b460946084baa1b57385a164a5b3a0b340b1a6b091b061b0 box21995_11_gram196_run32_eq (box21995_11_gram196_run64_eq))

def box21995_11_gram196 : Tree 12 := .close 81 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a0b3a89384b1a2b140b18491a3b0b4a0a690b4609460a3b8a094a854b732a5b154b1a0b140b18491a091b4a0b460946084baa1b57385a164a5b3a0b340b1a6b091b061b0b4a0b690b460a3b8a0b390838153a8b240b1b4a0b460a3b898b385b382b3a0b3a8b260b240b1b690b460b720b310a3b882b3a8b2a0b260b240b1b351b251b051
private theorem box21995_11_gram196_checked : box21995_11_gram196.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram195_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram196_run (by decide +kernel)

private def box21995_11_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram195_right.bind (run row21995Orientation.signs 32 0x20a7a087a875a25370a2a072a5327532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164a893a3b0a1b0a6909460a094a0b140b1a091b4a0b460946074baa16440b1a6b0b4a0b460a1b5a5b3a2b3a0b340b1a09191b0b4a0b690b460a3b8a1b5a164a5b3a0b390838153a8b261b2b73274b140b1a6b0b690b460a3b8738598b385b382b3a0b3a8b260b240b1b690b460b720b310a3b882b3a8b2a0b260b2b351b251b051))).map Grid.toRows)
private def box21995_11_gram197_run0 : Option (Grid 12) := box21995_11_gram197_run0Rows.map Grid.ofRows
private theorem box21995_11_gram197_run0_eq : (box21995_11_gram195_right.bind (run row21995Orientation.signs 32 0x20a7a087a875a25370a2a072a5327532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164a893a3b0a1b0a6909460a094a0b140b1a091b4a0b460946074baa16440b1a6b0b4a0b460a1b5a5b3a2b3a0b340b1a09191b0b4a0b690b460a3b8a1b5a164a5b3a0b390838153a8b261b2b73274b140b1a6b0b690b460a3b8738598b385b382b3a0b3a8b260b240b1b690b460b720b310a3b882b3a8b2a0b260b2b351b251b051)) = box21995_11_gram197_run0 := by decide +kernel

private def box21995_11_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram197_run0.bind (run row21995Orientation.signs 32 0x20a7a087a875a25370a2a072a5327532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164a893a3b0a1b0a6909460a094a0b140b1a091b4a0b460946074baa16440b1a6b0b4a0b460a1b5a5b3a2b3a0b340b1a09191b0b4a0b690b460a3b8a1b5a164a5b3))).map Grid.toRows)
private def box21995_11_gram197_run32 : Option (Grid 12) := box21995_11_gram197_run32Rows.map Grid.ofRows
private theorem box21995_11_gram197_run32_eq : (box21995_11_gram197_run0.bind (run row21995Orientation.signs 32 0x20a7a087a875a25370a2a072a5327532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164a893a3b0a1b0a6909460a094a0b140b1a091b4a0b460946074baa16440b1a6b0b4a0b460a1b5a5b3a2b3a0b340b1a09191b0b4a0b690b460a3b8a1b5a164a5b3)) = box21995_11_gram197_run32 := by decide +kernel

private def box21995_11_gram197_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram197_run32.bind (run row21995Orientation.signs 20 0x20a7a087a875a25370a2a072a5327532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164))).map Grid.toRows)
private def box21995_11_gram197_run64 : Option (Grid 12) := box21995_11_gram197_run64Rows.map Grid.ofRows
private theorem box21995_11_gram197_run64_eq : (box21995_11_gram197_run32.bind (run row21995Orientation.signs 20 0x20a7a087a875a25370a2a072a5327532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164)) = box21995_11_gram197_run64 := by decide +kernel

private theorem box21995_11_gram197_run : box21995_11_gram195_right.bind (run row21995Orientation.signs 84 0x20a7a087a875a25370a2a072a5327532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164a893a3b0a1b0a6909460a094a0b140b1a091b4a0b460946074baa16440b1a6b0b4a0b460a1b5a5b3a2b3a0b340b1a09191b0b4a0b690b460a3b8a1b5a164a5b3a0b390838153a8b261b2b73274b140b1a6b0b690b460a3b8738598b385b382b3a0b3a8b260b240b1b690b460b720b310a3b882b3a8b2a0b260b2b351b251b051) = box21995_11_gram197_run64 :=
  run_from_eq row21995Orientation.signs 32 52 0x20a7a087a875a25370a2a072a5327532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164a893a3b0a1b0a6909460a094a0b140b1a091b4a0b460946074baa16440b1a6b0b4a0b460a1b5a5b3a2b3a0b340b1a09191b0b4a0b690b460a3b8a1b5a164a5b3a0b390838153a8b261b2b73274b140b1a6b0b690b460a3b8738598b385b382b3a0b3a8b260b240b1b690b460b720b310a3b882b3a8b2a0b260b2b351b251b051 box21995_11_gram197_run0_eq (run_from_eq row21995Orientation.signs 32 20 0x20a7a087a875a25370a2a072a5327532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164a893a3b0a1b0a6909460a094a0b140b1a091b4a0b460946074baa16440b1a6b0b4a0b460a1b5a5b3a2b3a0b340b1a09191b0b4a0b690b460a3b8a1b5a164a5b3 box21995_11_gram197_run32_eq (box21995_11_gram197_run64_eq))

def box21995_11_gram197 : Tree 12 := .close 84 0x20a7a087a875a25370a2a072a5327532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164a893a3b0a1b0a6909460a094a0b140b1a091b4a0b460946074baa16440b1a6b0b4a0b460a1b5a5b3a2b3a0b340b1a09191b0b4a0b690b460a3b8a1b5a164a5b3a0b390838153a8b261b2b73274b140b1a6b0b690b460a3b8738598b385b382b3a0b3a8b260b240b1b690b460b720b310a3b882b3a8b2a0b260b2b351b251b051
private theorem box21995_11_gram197_checked : box21995_11_gram197.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram195_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram197_run (by decide +kernel)

def box21995_11_gram195 : Tree 12 := .split 23 0x8493435143b0b460946054b140b1b46060b27032b690712032107385908380537032b351b251b051325021505310 1 11 (106656596677842) box21995_11_gram196 box21995_11_gram197
private theorem box21995_11_gram195_checked : box21995_11_gram195.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram194_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram195_run box21995_11_gram195_left_eq box21995_11_gram195_right_eq box21995_11_gram196_checked box21995_11_gram197_checked

private def box21995_11_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram194_right.bind (run row21995Orientation.signs 32 0x753240b1b460738584938153435143b0b690b490b460908360b254b140b1b690b490946071203210a3b885b380b39083b2538053a8b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram198_run0 : Option (Grid 12) := box21995_11_gram198_run0Rows.map Grid.ofRows
private theorem box21995_11_gram198_run0_eq : (box21995_11_gram194_right.bind (run row21995Orientation.signs 32 0x753240b1b460738584938153435143b0b690b490b460908360b254b140b1b690b490946071203210a3b885b380b39083b2538053a8b27032b351b251b051325021505310)) = box21995_11_gram198_run0 := by decide +kernel

private def box21995_11_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram198_run0.bind (run row21995Orientation.signs 2 0x753240b1))).map Grid.toRows)
private def box21995_11_gram198_run32 : Option (Grid 12) := box21995_11_gram198_run32Rows.map Grid.ofRows
private theorem box21995_11_gram198_run32_eq : (box21995_11_gram198_run0.bind (run row21995Orientation.signs 2 0x753240b1)) = box21995_11_gram198_run32 := by decide +kernel

private theorem box21995_11_gram198_run : box21995_11_gram194_right.bind (run row21995Orientation.signs 34 0x753240b1b460738584938153435143b0b690b490b460908360b254b140b1b690b490946071203210a3b885b380b39083b2538053a8b27032b351b251b051325021505310) = box21995_11_gram198_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0x753240b1b460738584938153435143b0b690b490b460908360b254b140b1b690b490946071203210a3b885b380b39083b2538053a8b27032b351b251b051325021505310 box21995_11_gram198_run0_eq (box21995_11_gram198_run32_eq)

private def box21995_11_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram198_run32 0 0 1 11 (106656596677842) false).map Grid.toRows)
private def box21995_11_gram198_left : Option (Grid 12) := box21995_11_gram198_leftRows.map Grid.ofRows
private theorem box21995_11_gram198_left_eq : splitChild? row21995Orientation.signs box21995_11_gram198_run32 0 0 1 11 (106656596677842) false = box21995_11_gram198_left := by decide +kernel

private def box21995_11_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram198_run32 0 0 1 11 (106656596677842) true).map Grid.toRows)
private def box21995_11_gram198_right : Option (Grid 12) := box21995_11_gram198_rightRows.map Grid.ofRows
private theorem box21995_11_gram198_right_eq : splitChild? row21995Orientation.signs box21995_11_gram198_run32 0 0 1 11 (106656596677842) true = box21995_11_gram198_right := by decide +kernel

private def box21995_11_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram198_left.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b8a194a164a854b7627652b732a5b184b154b1a6b094b091b061b0b4a0b690b490946084baa1b57385a164a5b3a2b3a0b3908360b285b140b18491b4a0b690a690b460a3b898b3a0b3b2538153a8b265b261b2a0b260b285b140b1b351b251b05191b0b490b460))).map Grid.toRows)
private def box21995_11_gram199_run0 : Option (Grid 12) := box21995_11_gram199_run0Rows.map Grid.ofRows
private theorem box21995_11_gram199_run0_eq : (box21995_11_gram198_left.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b8a194a164a854b7627652b732a5b184b154b1a6b094b091b061b0b4a0b690b490946084baa1b57385a164a5b3a2b3a0b3908360b285b140b18491b4a0b690a690b460a3b898b3a0b3b2538153a8b265b261b2a0b260b285b140b1b351b251b05191b0b490b460)) = box21995_11_gram199_run0 := by decide +kernel

private def box21995_11_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram199_run0.bind (run row21995Orientation.signs 24 0xa271a23171baa3b8a1b8a194a164a854b7627652b732a5b184b154b1a6b094b091b061b0b4a0b690b490946084baa1b5))).map Grid.toRows)
private def box21995_11_gram199_run32 : Option (Grid 12) := box21995_11_gram199_run32Rows.map Grid.ofRows
private theorem box21995_11_gram199_run32_eq : (box21995_11_gram199_run0.bind (run row21995Orientation.signs 24 0xa271a23171baa3b8a1b8a194a164a854b7627652b732a5b184b154b1a6b094b091b061b0b4a0b690b490946084baa1b5)) = box21995_11_gram199_run32 := by decide +kernel

private theorem box21995_11_gram199_run : box21995_11_gram198_left.bind (run row21995Orientation.signs 56 0xa271a23171baa3b8a1b8a194a164a854b7627652b732a5b184b154b1a6b094b091b061b0b4a0b690b490946084baa1b57385a164a5b3a2b3a0b3908360b285b140b18491b4a0b690a690b460a3b898b3a0b3b2538153a8b265b261b2a0b260b285b140b1b351b251b05191b0b490b460) = box21995_11_gram199_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0xa271a23171baa3b8a1b8a194a164a854b7627652b732a5b184b154b1a6b094b091b061b0b4a0b690b490946084baa1b57385a164a5b3a2b3a0b3908360b285b140b18491b4a0b690a690b460a3b898b3a0b3b2538153a8b265b261b2a0b260b285b140b1b351b251b05191b0b490b460 box21995_11_gram199_run0_eq (box21995_11_gram199_run32_eq)

def box21995_11_gram199 : Tree 12 := .close 56 0xa271a23171baa3b8a1b8a194a164a854b7627652b732a5b184b154b1a6b094b091b061b0b4a0b690b490946084baa1b57385a164a5b3a2b3a0b3908360b285b140b18491b4a0b690a690b460a3b898b3a0b3b2538153a8b265b261b2a0b260b285b140b1b351b251b05191b0b490b460
private theorem box21995_11_gram199_checked : box21995_11_gram199.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram198_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram199_run (by decide +kernel)

private def box21995_11_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram198_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b8a18771a4a194a164a854a5b184b174b154b1a6b091b061b0b4a0b690b490946084ba74baa1b5a164a5b3a2b3a0b390838153a8b261b260b2b73240b1849191b0b4a0b690a690b4909460b720a3b8738598b385b382b3a0b3b253a0b260b240b1b351b251b051b490b460))).map Grid.toRows)
private def box21995_11_gram200_run0 : Option (Grid 12) := box21995_11_gram200_run0Rows.map Grid.ofRows
private theorem box21995_11_gram200_run0_eq : (box21995_11_gram198_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b8a18771a4a194a164a854a5b184b174b154b1a6b091b061b0b4a0b690b490946084ba74baa1b5a164a5b3a2b3a0b390838153a8b261b260b2b73240b1849191b0b4a0b690a690b4909460b720a3b8738598b385b382b3a0b3b253a0b260b240b1b351b251b051b490b460)) = box21995_11_gram200_run0 := by decide +kernel

private def box21995_11_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram200_run0.bind (run row21995Orientation.signs 26 0xa271a23171baa3b8a1b8a18771a4a194a164a854a5b184b174b154b1a6b091b061b0b4a0b690b490946084ba74baa1b5a164a5b3))).map Grid.toRows)
private def box21995_11_gram200_run32 : Option (Grid 12) := box21995_11_gram200_run32Rows.map Grid.ofRows
private theorem box21995_11_gram200_run32_eq : (box21995_11_gram200_run0.bind (run row21995Orientation.signs 26 0xa271a23171baa3b8a1b8a18771a4a194a164a854a5b184b174b154b1a6b091b061b0b4a0b690b490946084ba74baa1b5a164a5b3)) = box21995_11_gram200_run32 := by decide +kernel

private theorem box21995_11_gram200_run : box21995_11_gram198_right.bind (run row21995Orientation.signs 58 0xa271a23171baa3b8a1b8a18771a4a194a164a854a5b184b174b154b1a6b091b061b0b4a0b690b490946084ba74baa1b5a164a5b3a2b3a0b390838153a8b261b260b2b73240b1849191b0b4a0b690a690b4909460b720a3b8738598b385b382b3a0b3b253a0b260b240b1b351b251b051b490b460) = box21995_11_gram200_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0xa271a23171baa3b8a1b8a18771a4a194a164a854a5b184b174b154b1a6b091b061b0b4a0b690b490946084ba74baa1b5a164a5b3a2b3a0b390838153a8b261b260b2b73240b1849191b0b4a0b690a690b4909460b720a3b8738598b385b382b3a0b3b253a0b260b240b1b351b251b051b490b460 box21995_11_gram200_run0_eq (box21995_11_gram200_run32_eq)

def box21995_11_gram200 : Tree 12 := .close 58 0xa271a23171baa3b8a1b8a18771a4a194a164a854a5b184b174b154b1a6b091b061b0b4a0b690b490946084ba74baa1b5a164a5b3a2b3a0b390838153a8b261b260b2b73240b1849191b0b4a0b690a690b4909460b720a3b8738598b385b382b3a0b3b253a0b260b240b1b351b251b051b490b460
private theorem box21995_11_gram200_checked : box21995_11_gram200.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram198_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram200_run (by decide +kernel)

def box21995_11_gram198 : Tree 12 := .split 34 0x753240b1b460738584938153435143b0b690b490b460908360b254b140b1b690b490946071203210a3b885b380b39083b2538053a8b27032b351b251b051325021505310 1 11 (106656596677842) box21995_11_gram199 box21995_11_gram200
private theorem box21995_11_gram198_checked : box21995_11_gram198.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram194_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram198_run box21995_11_gram198_left_eq box21995_11_gram198_right_eq box21995_11_gram199_checked box21995_11_gram200_checked

def box21995_11_gram194 : Tree 12 := .split 1 0x85b1 0 5 (202850237794067) box21995_11_gram195 box21995_11_gram198
private theorem box21995_11_gram194_checked : box21995_11_gram194.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram193_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram194_run box21995_11_gram194_left_eq box21995_11_gram194_right_eq box21995_11_gram195_checked box21995_11_gram198_checked

private def box21995_11_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram193_right.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_11_gram201_run0 : Option (Grid 12) := box21995_11_gram201_run0Rows.map Grid.ofRows
private theorem box21995_11_gram201_run0_eq : (box21995_11_gram193_right.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_11_gram201_run0 := by decide +kernel

private theorem box21995_11_gram201_run : box21995_11_gram193_right.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_11_gram201_run0 :=
  box21995_11_gram201_run0_eq

private def box21995_11_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram201_run0 0 0 0 5 (202850237794067) false).map Grid.toRows)
private def box21995_11_gram201_left : Option (Grid 12) := box21995_11_gram201_leftRows.map Grid.ofRows
private theorem box21995_11_gram201_left_eq : splitChild? row21995Orientation.signs box21995_11_gram201_run0 0 0 0 5 (202850237794067) false = box21995_11_gram201_left := by decide +kernel

private def box21995_11_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram201_run0 0 0 0 5 (202850237794067) true).map Grid.toRows)
private def box21995_11_gram201_right : Option (Grid 12) := box21995_11_gram201_rightRows.map Grid.ofRows
private theorem box21995_11_gram201_right_eq : splitChild? row21995Orientation.signs box21995_11_gram201_run0 0 0 0 5 (202850237794067) true = box21995_11_gram201_right := by decide +kernel

private def box21995_11_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram201_left.bind (run row21995Orientation.signs 14 0x7032b6907120321073859083805360b27032b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram202_run0 : Option (Grid 12) := box21995_11_gram202_run0Rows.map Grid.ofRows
private theorem box21995_11_gram202_run0_eq : (box21995_11_gram201_left.bind (run row21995Orientation.signs 14 0x7032b6907120321073859083805360b27032b251b051325021505310)) = box21995_11_gram202_run0 := by decide +kernel

private theorem box21995_11_gram202_run : box21995_11_gram201_left.bind (run row21995Orientation.signs 14 0x7032b6907120321073859083805360b27032b251b051325021505310) = box21995_11_gram202_run0 :=
  box21995_11_gram202_run0_eq

private def box21995_11_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram202_run0 0 0 1 11 (112253881248376) false).map Grid.toRows)
private def box21995_11_gram202_left : Option (Grid 12) := box21995_11_gram202_leftRows.map Grid.ofRows
private theorem box21995_11_gram202_left_eq : splitChild? row21995Orientation.signs box21995_11_gram202_run0 0 0 1 11 (112253881248376) false = box21995_11_gram202_left := by decide +kernel

private def box21995_11_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram202_run0 0 0 1 11 (112253881248376) true).map Grid.toRows)
private def box21995_11_gram202_right : Option (Grid 12) := box21995_11_gram202_rightRows.map Grid.ofRows
private theorem box21995_11_gram202_right_eq : splitChild? row21995Orientation.signs box21995_11_gram202_run0 0 0 1 11 (112253881248376) true = box21995_11_gram202_right := by decide +kernel

private def box21995_11_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram202_left.bind (run row21995Orientation.signs 32 0x20a7a087a875a25370a2a072a532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164a893a27374b1a9b0a3b0a1b0a690946074baa094a0b140b1a091b4609460a16440b1a690b46040b1a091a164a6b0b460a1b5a5b3a2b3a0b340b1a3b88153a8b261b2b732738598b385b382b360b291b0b690b460b720b310a0b260b2b251b051))).map Grid.toRows)
private def box21995_11_gram203_run0 : Option (Grid 12) := box21995_11_gram203_run0Rows.map Grid.ofRows
private theorem box21995_11_gram203_run0_eq : (box21995_11_gram202_left.bind (run row21995Orientation.signs 32 0x20a7a087a875a25370a2a072a532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164a893a27374b1a9b0a3b0a1b0a690946074baa094a0b140b1a091b4609460a16440b1a690b46040b1a091a164a6b0b460a1b5a5b3a2b3a0b340b1a3b88153a8b261b2b732738598b385b382b360b291b0b690b460b720b310a0b260b2b251b051)) = box21995_11_gram203_run0 := by decide +kernel

private def box21995_11_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram203_run0.bind (run row21995Orientation.signs 32 0x20a7a087a875a25370a2a072a532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164a893a27374b1a9b0a3b0a1b0a690946074baa094a0b140b1a091b4609460a164))).map Grid.toRows)
private def box21995_11_gram203_run32 : Option (Grid 12) := box21995_11_gram203_run32Rows.map Grid.ofRows
private theorem box21995_11_gram203_run32_eq : (box21995_11_gram203_run0.bind (run row21995Orientation.signs 32 0x20a7a087a875a25370a2a072a532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164a893a27374b1a9b0a3b0a1b0a690946074baa094a0b140b1a091b4609460a164)) = box21995_11_gram203_run32 := by decide +kernel

private def box21995_11_gram203_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram203_run32.bind (run row21995Orientation.signs 3 0x20a7a087a875))).map Grid.toRows)
private def box21995_11_gram203_run64 : Option (Grid 12) := box21995_11_gram203_run64Rows.map Grid.ofRows
private theorem box21995_11_gram203_run64_eq : (box21995_11_gram203_run32.bind (run row21995Orientation.signs 3 0x20a7a087a875)) = box21995_11_gram203_run64 := by decide +kernel

private theorem box21995_11_gram203_run : box21995_11_gram202_left.bind (run row21995Orientation.signs 67 0x20a7a087a875a25370a2a072a532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164a893a27374b1a9b0a3b0a1b0a690946074baa094a0b140b1a091b4609460a16440b1a690b46040b1a091a164a6b0b460a1b5a5b3a2b3a0b340b1a3b88153a8b261b2b732738598b385b382b360b291b0b690b460b720b310a0b260b2b251b051) = box21995_11_gram203_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0x20a7a087a875a25370a2a072a532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164a893a27374b1a9b0a3b0a1b0a690946074baa094a0b140b1a091b4609460a16440b1a690b46040b1a091a164a6b0b460a1b5a5b3a2b3a0b340b1a3b88153a8b261b2b732738598b385b382b360b291b0b690b460b720b310a0b260b2b251b051 box21995_11_gram203_run0_eq (run_from_eq row21995Orientation.signs 32 3 0x20a7a087a875a25370a2a072a532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164a893a27374b1a9b0a3b0a1b0a690946074baa094a0b140b1a091b4609460a164 box21995_11_gram203_run32_eq (box21995_11_gram203_run64_eq))

def box21995_11_gram203 : Tree 12 := .close 67 0x20a7a087a875a25370a2a072a532a5b1a2b1a0b1a271702171baa3b8a1b8a18771a4a194a164a893a27374b1a9b0a3b0a1b0a690946074baa094a0b140b1a091b4609460a16440b1a690b46040b1a091a164a6b0b460a1b5a5b3a2b3a0b340b1a3b88153a8b261b2b732738598b385b382b360b291b0b690b460b720b310a0b260b2b251b051
private theorem box21995_11_gram203_checked : box21995_11_gram203.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram202_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram203_run (by decide +kernel)

private def box21995_11_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram202_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa18771a4a194a8b0a1b0946074baa09440b17491a0919781b4609460a1b47194a2b3a0b340b1b460946074ba97b8a3b88153a8b2b73240b1b690b460738598b385b382b380b360b240b191b0b690b460b720b310a0b260b240b1b251b051b460))).map Grid.toRows)
private def box21995_11_gram204_run0 : Option (Grid 12) := box21995_11_gram204_run0Rows.map Grid.ofRows
private theorem box21995_11_gram204_run0_eq : (box21995_11_gram202_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa18771a4a194a8b0a1b0946074baa09440b17491a0919781b4609460a1b47194a2b3a0b340b1b460946074ba97b8a3b88153a8b2b73240b1b690b460738598b385b382b380b360b240b191b0b690b460b720b310a0b260b240b1b251b051b460)) = box21995_11_gram204_run0 := by decide +kernel

private def box21995_11_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram204_run0.bind (run row21995Orientation.signs 21 0xa072a2b1a0b1a27171baa18771a4a194a8b0a1b0946074baa09440b17491a0919781b4609460a1b47194))).map Grid.toRows)
private def box21995_11_gram204_run32 : Option (Grid 12) := box21995_11_gram204_run32Rows.map Grid.ofRows
private theorem box21995_11_gram204_run32_eq : (box21995_11_gram204_run0.bind (run row21995Orientation.signs 21 0xa072a2b1a0b1a27171baa18771a4a194a8b0a1b0946074baa09440b17491a0919781b4609460a1b47194)) = box21995_11_gram204_run32 := by decide +kernel

private theorem box21995_11_gram204_run : box21995_11_gram202_right.bind (run row21995Orientation.signs 53 0xa072a2b1a0b1a27171baa18771a4a194a8b0a1b0946074baa09440b17491a0919781b4609460a1b47194a2b3a0b340b1b460946074ba97b8a3b88153a8b2b73240b1b690b460738598b385b382b380b360b240b191b0b690b460b720b310a0b260b240b1b251b051b460) = box21995_11_gram204_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0xa072a2b1a0b1a27171baa18771a4a194a8b0a1b0946074baa09440b17491a0919781b4609460a1b47194a2b3a0b340b1b460946074ba97b8a3b88153a8b2b73240b1b690b460738598b385b382b380b360b240b191b0b690b460b720b310a0b260b240b1b251b051b460 box21995_11_gram204_run0_eq (box21995_11_gram204_run32_eq)

def box21995_11_gram204 : Tree 12 := .close 53 0xa072a2b1a0b1a27171baa18771a4a194a8b0a1b0946074baa09440b17491a0919781b4609460a1b47194a2b3a0b340b1b460946074ba97b8a3b88153a8b2b73240b1b690b460738598b385b382b380b360b240b191b0b690b460b720b310a0b260b240b1b251b051b460
private theorem box21995_11_gram204_checked : box21995_11_gram204.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram202_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram204_run (by decide +kernel)

def box21995_11_gram202 : Tree 12 := .split 14 0x7032b6907120321073859083805360b27032b251b051325021505310 1 11 (112253881248376) box21995_11_gram203 box21995_11_gram204
private theorem box21995_11_gram202_checked : box21995_11_gram202.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram201_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram202_run box21995_11_gram202_left_eq box21995_11_gram202_right_eq box21995_11_gram203_checked box21995_11_gram204_checked

private def box21995_11_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram201_right.bind (run row21995Orientation.signs 28 0x849340b1435143b0b690b460908360b254b1b690b490946071203210a3b880b39083b2538053a8b260b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram205_run0 : Option (Grid 12) := box21995_11_gram205_run0Rows.map Grid.ofRows
private theorem box21995_11_gram205_run0_eq : (box21995_11_gram201_right.bind (run row21995Orientation.signs 28 0x849340b1435143b0b690b460908360b254b1b690b490946071203210a3b880b39083b2538053a8b260b27032b351b251b051325021505310)) = box21995_11_gram205_run0 := by decide +kernel

private theorem box21995_11_gram205_run : box21995_11_gram201_right.bind (run row21995Orientation.signs 28 0x849340b1435143b0b690b460908360b254b1b690b490946071203210a3b880b39083b2538053a8b260b27032b351b251b051325021505310) = box21995_11_gram205_run0 :=
  box21995_11_gram205_run0_eq

private def box21995_11_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram205_run0 0 0 1 11 (112253881248376) false).map Grid.toRows)
private def box21995_11_gram205_left : Option (Grid 12) := box21995_11_gram205_leftRows.map Grid.ofRows
private theorem box21995_11_gram205_left_eq : splitChild? row21995Orientation.signs box21995_11_gram205_run0 0 0 1 11 (112253881248376) false = box21995_11_gram205_left := by decide +kernel

private def box21995_11_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram205_run0 0 0 1 11 (112253881248376) true).map Grid.toRows)
private def box21995_11_gram205_right : Option (Grid 12) := box21995_11_gram205_rightRows.map Grid.ofRows
private theorem box21995_11_gram205_right_eq : splitChild? row21995Orientation.signs box21995_11_gram205_run0 0 0 1 11 (112253881248376) true = box21995_11_gram205_right := by decide +kernel

private def box21995_11_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram205_left.bind (run row21995Orientation.signs 32 0xa751a531a53071baa3b8a1b8a18771a4a194a094a164a854a5b3a5b184b174b154b18491a09191b061b0b4a0b690b460946084ba74baa3b8a1b5a16490838153a8b2a3b260b2b73240b1b4a0b690a690b460b720738598b3a5b385b382b3a0b3b25361b2a0b260b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_11_gram206_run0 : Option (Grid 12) := box21995_11_gram206_run0Rows.map Grid.ofRows
private theorem box21995_11_gram206_run0_eq : (box21995_11_gram205_left.bind (run row21995Orientation.signs 32 0xa751a531a53071baa3b8a1b8a18771a4a194a094a164a854a5b3a5b184b174b154b18491a09191b061b0b4a0b690b460946084ba74baa3b8a1b5a16490838153a8b2a3b260b2b73240b1b4a0b690a690b460b720738598b3a5b385b382b3a0b3b25361b2a0b260b240b1b351b251b051b460)) = box21995_11_gram206_run0 := by decide +kernel

private def box21995_11_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram206_run0.bind (run row21995Orientation.signs 25 0xa751a531a53071baa3b8a1b8a18771a4a194a094a164a854a5b3a5b184b174b154b18491a09191b061b0b4a0b690b4609460))).map Grid.toRows)
private def box21995_11_gram206_run32 : Option (Grid 12) := box21995_11_gram206_run32Rows.map Grid.ofRows
private theorem box21995_11_gram206_run32_eq : (box21995_11_gram206_run0.bind (run row21995Orientation.signs 25 0xa751a531a53071baa3b8a1b8a18771a4a194a094a164a854a5b3a5b184b174b154b18491a09191b061b0b4a0b690b4609460)) = box21995_11_gram206_run32 := by decide +kernel

private theorem box21995_11_gram206_run : box21995_11_gram205_left.bind (run row21995Orientation.signs 57 0xa751a531a53071baa3b8a1b8a18771a4a194a094a164a854a5b3a5b184b174b154b18491a09191b061b0b4a0b690b460946084ba74baa3b8a1b5a16490838153a8b2a3b260b2b73240b1b4a0b690a690b460b720738598b3a5b385b382b3a0b3b25361b2a0b260b240b1b351b251b051b460) = box21995_11_gram206_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0xa751a531a53071baa3b8a1b8a18771a4a194a094a164a854a5b3a5b184b174b154b18491a09191b061b0b4a0b690b460946084ba74baa3b8a1b5a16490838153a8b2a3b260b2b73240b1b4a0b690a690b460b720738598b3a5b385b382b3a0b3b25361b2a0b260b240b1b351b251b051b460 box21995_11_gram206_run0_eq (box21995_11_gram206_run32_eq)

def box21995_11_gram206 : Tree 12 := .close 57 0xa751a531a53071baa3b8a1b8a18771a4a194a094a164a854a5b3a5b184b174b154b18491a09191b061b0b4a0b690b460946084ba74baa3b8a1b5a16490838153a8b2a3b260b2b73240b1b4a0b690a690b460b720738598b3a5b385b382b3a0b3b25361b2a0b260b240b1b351b251b051b460
private theorem box21995_11_gram206_checked : box21995_11_gram206.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram205_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram206_run (by decide +kernel)

private def box21995_11_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram205_right.bind (run row21995Orientation.signs 32 0xa751a531a3b071baa3b8a18771a4a194a094a164a854a5b154b184917491a09161b0b4a0b460946084ba74ba97b8a1b5a164a5b3a0b3815361b260b2b732713240b191b0b4a0b690a690b460b720a3b8738598b385b3a0b3b253a0b260b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_11_gram207_run0 : Option (Grid 12) := box21995_11_gram207_run0Rows.map Grid.ofRows
private theorem box21995_11_gram207_run0_eq : (box21995_11_gram205_right.bind (run row21995Orientation.signs 32 0xa751a531a3b071baa3b8a18771a4a194a094a164a854a5b154b184917491a09161b0b4a0b460946084ba74ba97b8a1b5a164a5b3a0b3815361b260b2b732713240b191b0b4a0b690a690b460b720a3b8738598b385b3a0b3b253a0b260b240b1b351b251b051b460)) = box21995_11_gram207_run0 := by decide +kernel

private def box21995_11_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram207_run0.bind (run row21995Orientation.signs 20 0xa751a531a3b071baa3b8a18771a4a194a094a164a854a5b154b184917491a09161b0b4a0b4609460))).map Grid.toRows)
private def box21995_11_gram207_run32 : Option (Grid 12) := box21995_11_gram207_run32Rows.map Grid.ofRows
private theorem box21995_11_gram207_run32_eq : (box21995_11_gram207_run0.bind (run row21995Orientation.signs 20 0xa751a531a3b071baa3b8a18771a4a194a094a164a854a5b154b184917491a09161b0b4a0b4609460)) = box21995_11_gram207_run32 := by decide +kernel

private theorem box21995_11_gram207_run : box21995_11_gram205_right.bind (run row21995Orientation.signs 52 0xa751a531a3b071baa3b8a18771a4a194a094a164a854a5b154b184917491a09161b0b4a0b460946084ba74ba97b8a1b5a164a5b3a0b3815361b260b2b732713240b191b0b4a0b690a690b460b720a3b8738598b385b3a0b3b253a0b260b240b1b351b251b051b460) = box21995_11_gram207_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0xa751a531a3b071baa3b8a18771a4a194a094a164a854a5b154b184917491a09161b0b4a0b460946084ba74ba97b8a1b5a164a5b3a0b3815361b260b2b732713240b191b0b4a0b690a690b460b720a3b8738598b385b3a0b3b253a0b260b240b1b351b251b051b460 box21995_11_gram207_run0_eq (box21995_11_gram207_run32_eq)

def box21995_11_gram207 : Tree 12 := .close 52 0xa751a531a3b071baa3b8a18771a4a194a094a164a854a5b154b184917491a09161b0b4a0b460946084ba74ba97b8a1b5a164a5b3a0b3815361b260b2b732713240b191b0b4a0b690a690b460b720a3b8738598b385b3a0b3b253a0b260b240b1b351b251b051b460
private theorem box21995_11_gram207_checked : box21995_11_gram207.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram205_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram207_run (by decide +kernel)

def box21995_11_gram205 : Tree 12 := .split 28 0x849340b1435143b0b690b460908360b254b1b690b490946071203210a3b880b39083b2538053a8b260b27032b351b251b051325021505310 1 11 (112253881248376) box21995_11_gram206 box21995_11_gram207
private theorem box21995_11_gram205_checked : box21995_11_gram205.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram201_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram205_run box21995_11_gram205_left_eq box21995_11_gram205_right_eq box21995_11_gram206_checked box21995_11_gram207_checked

def box21995_11_gram201 : Tree 12 := .split 2 0xb690b051 0 5 (202850237794067) box21995_11_gram202 box21995_11_gram205
private theorem box21995_11_gram201_checked : box21995_11_gram201.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram193_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram201_run box21995_11_gram201_left_eq box21995_11_gram201_right_eq box21995_11_gram202_checked box21995_11_gram205_checked

def box21995_11_gram193 : Tree 12 := .split 3 0x908380535310 1 11 (109455238963109) box21995_11_gram194 box21995_11_gram201
theorem box21995_11_gram193_checked : box21995_11_gram193.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram177_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram193_run box21995_11_gram193_left_eq box21995_11_gram193_right_eq box21995_11_gram194_checked box21995_11_gram201_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
