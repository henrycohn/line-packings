module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

/-! # Gram checks for row 21995 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_9_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram114_right.bind (run row21995Orientation.signs 6 0x908398b38053b35121505310))).map Grid.toRows)
private def box21995_9_gram126_run0 : Option (Grid 12) := box21995_9_gram126_run0Rows.map Grid.ofRows
private theorem box21995_9_gram126_run0_eq : (box21995_9_gram114_right.bind (run row21995Orientation.signs 6 0x908398b38053b35121505310)) = box21995_9_gram126_run0 := by decide +kernel

private theorem box21995_9_gram126_run : box21995_9_gram114_right.bind (run row21995Orientation.signs 6 0x908398b38053b35121505310) = box21995_9_gram126_run0 :=
  box21995_9_gram126_run0_eq

private def box21995_9_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram126_run0 0 0 1 11 (97705804151320) false).map Grid.toRows)
private def box21995_9_gram126_left : Option (Grid 12) := box21995_9_gram126_leftRows.map Grid.ofRows
private theorem box21995_9_gram126_left_eq : splitChild? row21995Orientation.signs box21995_9_gram126_run0 0 0 1 11 (97705804151320) false = box21995_9_gram126_left := by decide +kernel

private def box21995_9_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram126_run0 0 0 1 11 (97705804151320) true).map Grid.toRows)
private def box21995_9_gram126_right : Option (Grid 12) := box21995_9_gram126_rightRows.map Grid.ofRows
private theorem box21995_9_gram126_right_eq : splitChild? row21995Orientation.signs box21995_9_gram126_run0 0 0 1 11 (97705804151320) true = box21995_9_gram126_right := by decide +kernel

private def box21995_9_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram126_left.bind (run row21995Orientation.signs 12 0x54b143b0b460b6909460a3b89083a8b298b3b351b251b051))).map Grid.toRows)
private def box21995_9_gram127_run0 : Option (Grid 12) := box21995_9_gram127_run0Rows.map Grid.ofRows
private theorem box21995_9_gram127_run0_eq : (box21995_9_gram126_left.bind (run row21995Orientation.signs 12 0x54b143b0b460b6909460a3b89083a8b298b3b351b251b051)) = box21995_9_gram127_run0 := by decide +kernel

private theorem box21995_9_gram127_run : box21995_9_gram126_left.bind (run row21995Orientation.signs 12 0x54b143b0b460b6909460a3b89083a8b298b3b351b251b051) = box21995_9_gram127_run0 :=
  box21995_9_gram127_run0_eq

private def box21995_9_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram127_run0 0 0 0 5 (202109003272358) false).map Grid.toRows)
private def box21995_9_gram127_left : Option (Grid 12) := box21995_9_gram127_leftRows.map Grid.ofRows
private theorem box21995_9_gram127_left_eq : splitChild? row21995Orientation.signs box21995_9_gram127_run0 0 0 0 5 (202109003272358) false = box21995_9_gram127_left := by decide +kernel

private def box21995_9_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram127_run0 0 0 0 5 (202109003272358) true).map Grid.toRows)
private def box21995_9_gram127_right : Option (Grid 12) := box21995_9_gram127_rightRows.map Grid.ofRows
private theorem box21995_9_gram127_right_eq : splitChild? row21995Orientation.signs box21995_9_gram127_run0 0 0 0 5 (202109003272358) true = box21995_9_gram127_right := by decide +kernel

private def box21995_9_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram127_left.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a164a893a3b0a1b0a690a094a0b1a0919460a1644091b781a6b091b061b0b6909460a2b3a0b390837120a3b898b38053a8b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram128_run0 : Option (Grid 12) := box21995_9_gram128_run0Rows.map Grid.ofRows
private theorem box21995_9_gram128_run0_eq : (box21995_9_gram127_left.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a164a893a3b0a1b0a690a094a0b1a0919460a1644091b781a6b091b061b0b6909460a2b3a0b390837120a3b898b38053a8b2a0b27032b351b251b051325021505310)) = box21995_9_gram128_run0 := by decide +kernel

private def box21995_9_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram128_run0.bind (run row21995Orientation.signs 8 0xa072a0b1a271a23171baa3b8a1b8a164))).map Grid.toRows)
private def box21995_9_gram128_run32 : Option (Grid 12) := box21995_9_gram128_run32Rows.map Grid.ofRows
private theorem box21995_9_gram128_run32_eq : (box21995_9_gram128_run0.bind (run row21995Orientation.signs 8 0xa072a0b1a271a23171baa3b8a1b8a164)) = box21995_9_gram128_run32 := by decide +kernel

private theorem box21995_9_gram128_run : box21995_9_gram127_left.bind (run row21995Orientation.signs 40 0xa072a0b1a271a23171baa3b8a1b8a164a893a3b0a1b0a690a094a0b1a0919460a1644091b781a6b091b061b0b6909460a2b3a0b390837120a3b898b38053a8b2a0b27032b351b251b051325021505310) = box21995_9_gram128_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0xa072a0b1a271a23171baa3b8a1b8a164a893a3b0a1b0a690a094a0b1a0919460a1644091b781a6b091b061b0b6909460a2b3a0b390837120a3b898b38053a8b2a0b27032b351b251b051325021505310 box21995_9_gram128_run0_eq (box21995_9_gram128_run32_eq)

def box21995_9_gram128 : Tree 12 := .close 40 0xa072a0b1a271a23171baa3b8a1b8a164a893a3b0a1b0a690a094a0b1a0919460a1644091b781a6b091b061b0b6909460a2b3a0b390837120a3b898b38053a8b2a0b27032b351b251b051325021505310
private theorem box21995_9_gram128_checked : box21995_9_gram128.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram127_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram128_run (by decide +kernel)

private def box21995_9_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram127_right.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a194a164a854a5b184b154b1a1b091b061b0b4a0b690a690b490946084baa1b5a164a5b3a2b3a0b3908340b18491b78191b061b0b690a690b4909460b7207120a3b898b3a0b38493908381538053a8b2a0b2703240b1b3514351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram129_run0 : Option (Grid 12) := box21995_9_gram129_run0Rows.map Grid.ofRows
private theorem box21995_9_gram129_run0_eq : (box21995_9_gram127_right.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a194a164a854a5b184b154b1a1b091b061b0b4a0b690a690b490946084baa1b5a164a5b3a2b3a0b3908340b18491b78191b061b0b690a690b4909460b7207120a3b898b3a0b38493908381538053a8b2a0b2703240b1b3514351b251b051325021505310)) = box21995_9_gram129_run0 := by decide +kernel

private def box21995_9_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram129_run0.bind (run row21995Orientation.signs 25 0xa072a0b1a271a23171baa3b8a1b8a194a164a854a5b184b154b1a1b091b061b0b4a0b690a690b490946084baa1b5a164a5b3))).map Grid.toRows)
private def box21995_9_gram129_run32 : Option (Grid 12) := box21995_9_gram129_run32Rows.map Grid.ofRows
private theorem box21995_9_gram129_run32_eq : (box21995_9_gram129_run0.bind (run row21995Orientation.signs 25 0xa072a0b1a271a23171baa3b8a1b8a194a164a854a5b184b154b1a1b091b061b0b4a0b690a690b490946084baa1b5a164a5b3)) = box21995_9_gram129_run32 := by decide +kernel

private theorem box21995_9_gram129_run : box21995_9_gram127_right.bind (run row21995Orientation.signs 57 0xa072a0b1a271a23171baa3b8a1b8a194a164a854a5b184b154b1a1b091b061b0b4a0b690a690b490946084baa1b5a164a5b3a2b3a0b3908340b18491b78191b061b0b690a690b4909460b7207120a3b898b3a0b38493908381538053a8b2a0b2703240b1b3514351b251b051325021505310) = box21995_9_gram129_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0xa072a0b1a271a23171baa3b8a1b8a194a164a854a5b184b154b1a1b091b061b0b4a0b690a690b490946084baa1b5a164a5b3a2b3a0b3908340b18491b78191b061b0b690a690b4909460b7207120a3b898b3a0b38493908381538053a8b2a0b2703240b1b3514351b251b051325021505310 box21995_9_gram129_run0_eq (box21995_9_gram129_run32_eq)

def box21995_9_gram129 : Tree 12 := .close 57 0xa072a0b1a271a23171baa3b8a1b8a194a164a854a5b184b154b1a1b091b061b0b4a0b690a690b490946084baa1b5a164a5b3a2b3a0b3908340b18491b78191b061b0b690a690b4909460b7207120a3b898b3a0b38493908381538053a8b2a0b2703240b1b3514351b251b051325021505310
private theorem box21995_9_gram129_checked : box21995_9_gram129.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram127_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram129_run (by decide +kernel)

def box21995_9_gram127 : Tree 12 := .split 12 0x54b143b0b460b6909460a3b89083a8b298b3b351b251b051 0 5 (202109003272358) box21995_9_gram128 box21995_9_gram129
private theorem box21995_9_gram127_checked : box21995_9_gram127.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram126_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram127_run box21995_9_gram127_left_eq box21995_9_gram127_right_eq box21995_9_gram128_checked box21995_9_gram129_checked

private def box21995_9_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram126_right.bind (run row21995Orientation.signs 4 0x54b1b460b690b051))).map Grid.toRows)
private def box21995_9_gram130_run0 : Option (Grid 12) := box21995_9_gram130_run0Rows.map Grid.ofRows
private theorem box21995_9_gram130_run0_eq : (box21995_9_gram126_right.bind (run row21995Orientation.signs 4 0x54b1b460b690b051)) = box21995_9_gram130_run0 := by decide +kernel

private theorem box21995_9_gram130_run : box21995_9_gram126_right.bind (run row21995Orientation.signs 4 0x54b1b460b690b051) = box21995_9_gram130_run0 :=
  box21995_9_gram130_run0_eq

private def box21995_9_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram130_run0 0 0 0 5 (202109003272358) false).map Grid.toRows)
private def box21995_9_gram130_left : Option (Grid 12) := box21995_9_gram130_leftRows.map Grid.ofRows
private theorem box21995_9_gram130_left_eq : splitChild? row21995Orientation.signs box21995_9_gram130_run0 0 0 0 5 (202109003272358) false = box21995_9_gram130_left := by decide +kernel

private def box21995_9_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram130_run0 0 0 0 5 (202109003272358) true).map Grid.toRows)
private def box21995_9_gram130_right : Option (Grid 12) := box21995_9_gram130_rightRows.map Grid.ofRows
private theorem box21995_9_gram130_right_eq : splitChild? row21995Orientation.signs box21995_9_gram130_run0 0 0 0 5 (202109003272358) true = box21995_9_gram130_right := by decide +kernel

private def box21995_9_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram130_left.bind (run row21995Orientation.signs 27 0x84938253753285b140b1435143b0b690b46094609083b69071203210a3b8738598b390838053a8b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram131_run0 : Option (Grid 12) := box21995_9_gram131_run0Rows.map Grid.ofRows
private theorem box21995_9_gram131_run0_eq : (box21995_9_gram130_left.bind (run row21995Orientation.signs 27 0x84938253753285b140b1435143b0b690b46094609083b69071203210a3b8738598b390838053a8b27032b351b251b051325021505310)) = box21995_9_gram131_run0 := by decide +kernel

private theorem box21995_9_gram131_run : box21995_9_gram130_left.bind (run row21995Orientation.signs 27 0x84938253753285b140b1435143b0b690b46094609083b69071203210a3b8738598b390838053a8b27032b351b251b051325021505310) = box21995_9_gram131_run0 :=
  box21995_9_gram131_run0_eq

private def box21995_9_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram131_run0 0 0 1 11 (100566896354759) false).map Grid.toRows)
private def box21995_9_gram131_left : Option (Grid 12) := box21995_9_gram131_leftRows.map Grid.ofRows
private theorem box21995_9_gram131_left_eq : splitChild? row21995Orientation.signs box21995_9_gram131_run0 0 0 1 11 (100566896354759) false = box21995_9_gram131_left := by decide +kernel

private def box21995_9_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram131_run0 0 0 1 11 (100566896354759) true).map Grid.toRows)
private def box21995_9_gram131_right : Option (Grid 12) := box21995_9_gram131_rightRows.map Grid.ofRows
private theorem box21995_9_gram131_right_eq : splitChild? row21995Orientation.signs box21995_9_gram131_run0 0 0 1 11 (100566896354759) true = box21995_9_gram131_right := by decide +kernel

private def box21995_9_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram131_left.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a18771a4a194a164a854b732a132a5b184b174b154b1a3b18491a6b091b0b4a0b690b490946084ba74baa3b8a1b57385a164a5b3a2b3a0b390838153a8b261b2b7627652b73285b14091a6b091b0b690b4609460b310a3b898b3a0b382538153a8b265b2a0b285b140b1b351b251b051b460))).map Grid.toRows)
private def box21995_9_gram132_run0 : Option (Grid 12) := box21995_9_gram132_run0Rows.map Grid.ofRows
private theorem box21995_9_gram132_run0_eq : (box21995_9_gram131_left.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a18771a4a194a164a854b732a132a5b184b174b154b1a3b18491a6b091b0b4a0b690b490946084ba74baa3b8a1b57385a164a5b3a2b3a0b390838153a8b261b2b7627652b73285b14091a6b091b0b690b4609460b310a3b898b3a0b382538153a8b265b2a0b285b140b1b351b251b051b460)) = box21995_9_gram132_run0 := by decide +kernel

private def box21995_9_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram132_run0.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a18771a4a194a164a854b732a132a5b184b174b154b1a3b18491a6b091b0b4a0b690b490946084ba74baa3b8a1b57385a164))).map Grid.toRows)
private def box21995_9_gram132_run32 : Option (Grid 12) := box21995_9_gram132_run32Rows.map Grid.ofRows
private theorem box21995_9_gram132_run32_eq : (box21995_9_gram132_run0.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a18771a4a194a164a854b732a132a5b184b174b154b1a3b18491a6b091b0b4a0b690b490946084ba74baa3b8a1b57385a164)) = box21995_9_gram132_run32 := by decide +kernel

private theorem box21995_9_gram132_run : box21995_9_gram131_left.bind (run row21995Orientation.signs 64 0xa072a0b1a271a23171baa3b8a1b8a18771a4a194a164a854b732a132a5b184b174b154b1a3b18491a6b091b0b4a0b690b490946084ba74baa3b8a1b57385a164a5b3a2b3a0b390838153a8b261b2b7627652b73285b14091a6b091b0b690b4609460b310a3b898b3a0b382538153a8b265b2a0b285b140b1b351b251b051b460) = box21995_9_gram132_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0xa072a0b1a271a23171baa3b8a1b8a18771a4a194a164a854b732a132a5b184b174b154b1a3b18491a6b091b0b4a0b690b490946084ba74baa3b8a1b57385a164a5b3a2b3a0b390838153a8b261b2b7627652b73285b14091a6b091b0b690b4609460b310a3b898b3a0b382538153a8b265b2a0b285b140b1b351b251b051b460 box21995_9_gram132_run0_eq (box21995_9_gram132_run32_eq)

def box21995_9_gram132 : Tree 12 := .close 64 0xa072a0b1a271a23171baa3b8a1b8a18771a4a194a164a854b732a132a5b184b174b154b1a3b18491a6b091b0b4a0b690b490946084ba74baa3b8a1b57385a164a5b3a2b3a0b390838153a8b261b2b7627652b73285b14091a6b091b0b690b4609460b310a3b898b3a0b382538153a8b265b2a0b285b140b1b351b251b051b460
private theorem box21995_9_gram132_checked : box21995_9_gram132.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram131_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram132_run (by decide +kernel)

private def box21995_9_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram131_right.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a18771a4a194a164a854b732a132a5b174b154b1a3b18491a6b091b0b4a0b690b460946084ba74baa3b8a1b57385a16498b3a5b3a2b3a0b39083a8b261b260b2b73285b14091a6b091b0b690b4609460b720b310a3b8738598b382b3a0b38153a8b2a0b260b285b140b1b351b251b051b460))).map Grid.toRows)
private def box21995_9_gram133_run0 : Option (Grid 12) := box21995_9_gram133_run0Rows.map Grid.ofRows
private theorem box21995_9_gram133_run0_eq : (box21995_9_gram131_right.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a18771a4a194a164a854b732a132a5b174b154b1a3b18491a6b091b0b4a0b690b460946084ba74baa3b8a1b57385a16498b3a5b3a2b3a0b39083a8b261b260b2b73285b14091a6b091b0b690b4609460b720b310a3b8738598b382b3a0b38153a8b2a0b260b285b140b1b351b251b051b460)) = box21995_9_gram133_run0 := by decide +kernel

private def box21995_9_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram133_run0.bind (run row21995Orientation.signs 31 0xa072a0b1a271a23171baa3b8a18771a4a194a164a854b732a132a5b174b154b1a3b18491a6b091b0b4a0b690b460946084ba74baa3b8a1b57385a16498b3))).map Grid.toRows)
private def box21995_9_gram133_run32 : Option (Grid 12) := box21995_9_gram133_run32Rows.map Grid.ofRows
private theorem box21995_9_gram133_run32_eq : (box21995_9_gram133_run0.bind (run row21995Orientation.signs 31 0xa072a0b1a271a23171baa3b8a18771a4a194a164a854b732a132a5b174b154b1a3b18491a6b091b0b4a0b690b460946084ba74baa3b8a1b57385a16498b3)) = box21995_9_gram133_run32 := by decide +kernel

private theorem box21995_9_gram133_run : box21995_9_gram131_right.bind (run row21995Orientation.signs 63 0xa072a0b1a271a23171baa3b8a18771a4a194a164a854b732a132a5b174b154b1a3b18491a6b091b0b4a0b690b460946084ba74baa3b8a1b57385a16498b3a5b3a2b3a0b39083a8b261b260b2b73285b14091a6b091b0b690b4609460b720b310a3b8738598b382b3a0b38153a8b2a0b260b285b140b1b351b251b051b460) = box21995_9_gram133_run32 :=
  run_from_eq row21995Orientation.signs 32 31 0xa072a0b1a271a23171baa3b8a18771a4a194a164a854b732a132a5b174b154b1a3b18491a6b091b0b4a0b690b460946084ba74baa3b8a1b57385a16498b3a5b3a2b3a0b39083a8b261b260b2b73285b14091a6b091b0b690b4609460b720b310a3b8738598b382b3a0b38153a8b2a0b260b285b140b1b351b251b051b460 box21995_9_gram133_run0_eq (box21995_9_gram133_run32_eq)

def box21995_9_gram133 : Tree 12 := .close 63 0xa072a0b1a271a23171baa3b8a18771a4a194a164a854b732a132a5b174b154b1a3b18491a6b091b0b4a0b690b460946084ba74baa3b8a1b57385a16498b3a5b3a2b3a0b39083a8b261b260b2b73285b14091a6b091b0b690b4609460b720b310a3b8738598b382b3a0b38153a8b2a0b260b285b140b1b351b251b051b460
private theorem box21995_9_gram133_checked : box21995_9_gram133.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram131_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram133_run (by decide +kernel)

def box21995_9_gram131 : Tree 12 := .split 27 0x84938253753285b140b1435143b0b690b46094609083b69071203210a3b8738598b390838053a8b27032b351b251b051325021505310 1 11 (100566896354759) box21995_9_gram132 box21995_9_gram133
private theorem box21995_9_gram131_checked : box21995_9_gram131.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram130_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram131_run box21995_9_gram131_left_eq box21995_9_gram131_right_eq box21995_9_gram132_checked box21995_9_gram133_checked

private def box21995_9_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram130_right.bind (run row21995Orientation.signs 32 0xa875a5b485a4a594a854a5b3753284b154b1b481a9b0b4909460a53084baa3b87385a094a85481537532a5b185b184b154b140b18491a091b4a0b4909460951084ba7385a164815385b1409191b061b0b690a690b4909460a1b5a5b3a0b38493908381534091435143b091b094603210a3b898b385b390838053a8b2a0b240b1b351b251b05121505310))).map Grid.toRows)
private def box21995_9_gram134_run0 : Option (Grid 12) := box21995_9_gram134_run0Rows.map Grid.ofRows
private theorem box21995_9_gram134_run0_eq : (box21995_9_gram130_right.bind (run row21995Orientation.signs 32 0xa875a5b485a4a594a854a5b3753284b154b1b481a9b0b4909460a53084baa3b87385a094a85481537532a5b185b184b154b140b18491a091b4a0b4909460951084ba7385a164815385b1409191b061b0b690a690b4909460a1b5a5b3a0b38493908381534091435143b091b094603210a3b898b385b390838053a8b2a0b240b1b351b251b05121505310)) = box21995_9_gram134_run0 := by decide +kernel

private def box21995_9_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram134_run0.bind (run row21995Orientation.signs 32 0xa875a5b485a4a594a854a5b3753284b154b1b481a9b0b4909460a53084baa3b87385a094a85481537532a5b185b184b154b140b18491a091b4a0b4909460951084ba7385a164815385b1))).map Grid.toRows)
private def box21995_9_gram134_run32 : Option (Grid 12) := box21995_9_gram134_run32Rows.map Grid.ofRows
private theorem box21995_9_gram134_run32_eq : (box21995_9_gram134_run0.bind (run row21995Orientation.signs 32 0xa875a5b485a4a594a854a5b3753284b154b1b481a9b0b4909460a53084baa3b87385a094a85481537532a5b185b184b154b140b18491a091b4a0b4909460951084ba7385a164815385b1)) = box21995_9_gram134_run32 := by decide +kernel

private def box21995_9_gram134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram134_run32.bind (run row21995Orientation.signs 5 0xa875a5b485a4a594a854))).map Grid.toRows)
private def box21995_9_gram134_run64 : Option (Grid 12) := box21995_9_gram134_run64Rows.map Grid.ofRows
private theorem box21995_9_gram134_run64_eq : (box21995_9_gram134_run32.bind (run row21995Orientation.signs 5 0xa875a5b485a4a594a854)) = box21995_9_gram134_run64 := by decide +kernel

private theorem box21995_9_gram134_run : box21995_9_gram130_right.bind (run row21995Orientation.signs 69 0xa875a5b485a4a594a854a5b3753284b154b1b481a9b0b4909460a53084baa3b87385a094a85481537532a5b185b184b154b140b18491a091b4a0b4909460951084ba7385a164815385b1409191b061b0b690a690b4909460a1b5a5b3a0b38493908381534091435143b091b094603210a3b898b385b390838053a8b2a0b240b1b351b251b05121505310) = box21995_9_gram134_run64 :=
  run_from_eq row21995Orientation.signs 32 37 0xa875a5b485a4a594a854a5b3753284b154b1b481a9b0b4909460a53084baa3b87385a094a85481537532a5b185b184b154b140b18491a091b4a0b4909460951084ba7385a164815385b1409191b061b0b690a690b4909460a1b5a5b3a0b38493908381534091435143b091b094603210a3b898b385b390838053a8b2a0b240b1b351b251b05121505310 box21995_9_gram134_run0_eq (run_from_eq row21995Orientation.signs 32 5 0xa875a5b485a4a594a854a5b3753284b154b1b481a9b0b4909460a53084baa3b87385a094a85481537532a5b185b184b154b140b18491a091b4a0b4909460951084ba7385a164815385b1 box21995_9_gram134_run32_eq (box21995_9_gram134_run64_eq))

def box21995_9_gram134 : Tree 12 := .close 69 0xa875a5b485a4a594a854a5b3753284b154b1b481a9b0b4909460a53084baa3b87385a094a85481537532a5b185b184b154b140b18491a091b4a0b4909460951084ba7385a164815385b1409191b061b0b690a690b4909460a1b5a5b3a0b38493908381534091435143b091b094603210a3b898b385b390838053a8b2a0b240b1b351b251b05121505310
private theorem box21995_9_gram134_checked : box21995_9_gram134.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram130_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram134_run (by decide +kernel)

def box21995_9_gram130 : Tree 12 := .split 4 0x54b1b460b690b051 0 5 (202109003272358) box21995_9_gram131 box21995_9_gram134
private theorem box21995_9_gram130_checked : box21995_9_gram130.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram126_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram130_run box21995_9_gram130_left_eq box21995_9_gram130_right_eq box21995_9_gram131_checked box21995_9_gram134_checked

def box21995_9_gram126 : Tree 12 := .split 6 0x908398b38053b35121505310 1 11 (97705804151320) box21995_9_gram127 box21995_9_gram130
theorem box21995_9_gram126_checked : box21995_9_gram126.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram114_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram126_run box21995_9_gram126_left_eq box21995_9_gram126_right_eq box21995_9_gram127_checked box21995_9_gram130_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
