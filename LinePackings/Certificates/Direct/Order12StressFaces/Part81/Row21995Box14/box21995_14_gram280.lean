module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_14_gram280_run : box21995_14_gram279_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram279_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram279_left

private def box21995_14_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram279_left 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box21995_14_gram280_left : Option (Grid 12) := box21995_14_gram280_leftRows.map Grid.ofRows
private theorem box21995_14_gram280_left_eq : splitChild? row21995Orientation.signs box21995_14_gram279_left 0 0 0 5 (193216745072153) false = box21995_14_gram280_left := by decide +kernel

private def box21995_14_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram279_left 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box21995_14_gram280_right : Option (Grid 12) := box21995_14_gram280_rightRows.map Grid.ofRows
private theorem box21995_14_gram280_right_eq : splitChild? row21995Orientation.signs box21995_14_gram279_left 0 0 0 5 (193216745072153) true = box21995_14_gram280_right := by decide +kernel

private def box21995_14_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram280_left.bind (run row21995Orientation.signs 11 0x82537132703271203210738580537032325021505310))).map Grid.toRows)
private def box21995_14_gram281_run0 : Option (Grid 12) := box21995_14_gram281_run0Rows.map Grid.ofRows
private theorem box21995_14_gram281_run0_eq : (box21995_14_gram280_left.bind (run row21995Orientation.signs 11 0x82537132703271203210738580537032325021505310)) = box21995_14_gram281_run0 := by decide +kernel

private theorem box21995_14_gram281_run : box21995_14_gram280_left.bind (run row21995Orientation.signs 11 0x82537132703271203210738580537032325021505310) = box21995_14_gram281_run0 :=
  box21995_14_gram281_run0_eq

private def box21995_14_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram281_run0 0 0 1 11 (96357926399402) false).map Grid.toRows)
private def box21995_14_gram281_left : Option (Grid 12) := box21995_14_gram281_leftRows.map Grid.ofRows
private theorem box21995_14_gram281_left_eq : splitChild? row21995Orientation.signs box21995_14_gram281_run0 0 0 1 11 (96357926399402) false = box21995_14_gram281_left := by decide +kernel

private def box21995_14_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram281_run0 0 0 1 11 (96357926399402) true).map Grid.toRows)
private def box21995_14_gram281_right : Option (Grid 12) := box21995_14_gram281_rightRows.map Grid.ofRows
private theorem box21995_14_gram281_right_eq : splitChild? row21995Orientation.signs box21995_14_gram281_run0 0 0 1 11 (96357926399402) true = box21995_14_gram281_right := by decide +kernel

private def box21995_14_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram281_left.bind (run row21995Orientation.signs 32 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a1b8a164a0b3a832a132a0b140b1a6b0a3b0b4a0b460a3b8a164a2b3a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0b4a0b460a164a0b140b1a6b0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1a6b0a1b0b690a3b8a0b39083a8b2a3b898b382b3b310a187a8b2a0b285b1b251b051))).map Grid.toRows)
private def box21995_14_gram282_run0 : Option (Grid 12) := box21995_14_gram282_run0Rows.map Grid.ofRows
private theorem box21995_14_gram282_run0_eq : (box21995_14_gram281_left.bind (run row21995Orientation.signs 32 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a1b8a164a0b3a832a132a0b140b1a6b0a3b0b4a0b460a3b8a164a2b3a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0b4a0b460a164a0b140b1a6b0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1a6b0a1b0b690a3b8a0b39083a8b2a3b898b382b3b310a187a8b2a0b285b1b251b051)) = box21995_14_gram282_run0 := by decide +kernel

private def box21995_14_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram282_run0.bind (run row21995Orientation.signs 32 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a1b8a164a0b3a832a132a0b140b1a6b0a3b0b4a0b460a3b8a164a2b3a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0b4a0b460))).map Grid.toRows)
private def box21995_14_gram282_run32 : Option (Grid 12) := box21995_14_gram282_run32Rows.map Grid.ofRows
private theorem box21995_14_gram282_run32_eq : (box21995_14_gram282_run0.bind (run row21995Orientation.signs 32 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a1b8a164a0b3a832a132a0b140b1a6b0a3b0b4a0b460a3b8a164a2b3a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0b4a0b460)) = box21995_14_gram282_run32 := by decide +kernel

private def box21995_14_gram282_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram282_run32.bind (run row21995Orientation.signs 21 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a832a0b140b1a6b0a3b0b4a0b460))).map Grid.toRows)
private def box21995_14_gram282_run64 : Option (Grid 12) := box21995_14_gram282_run64Rows.map Grid.ofRows
private theorem box21995_14_gram282_run64_eq : (box21995_14_gram282_run32.bind (run row21995Orientation.signs 21 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a832a0b140b1a6b0a3b0b4a0b460)) = box21995_14_gram282_run64 := by decide +kernel

private theorem box21995_14_gram282_run : box21995_14_gram281_left.bind (run row21995Orientation.signs 85 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a1b8a164a0b3a832a132a0b140b1a6b0a3b0b4a0b460a3b8a164a2b3a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0b4a0b460a164a0b140b1a6b0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1a6b0a1b0b690a3b8a0b39083a8b2a3b898b382b3b310a187a8b2a0b285b1b251b051) = box21995_14_gram282_run64 :=
  run_from_eq row21995Orientation.signs 32 53 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a1b8a164a0b3a832a132a0b140b1a6b0a3b0b4a0b460a3b8a164a2b3a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0b4a0b460a164a0b140b1a6b0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1a6b0a1b0b690a3b8a0b39083a8b2a3b898b382b3b310a187a8b2a0b285b1b251b051 box21995_14_gram282_run0_eq (run_from_eq row21995Orientation.signs 32 21 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a1b8a164a0b3a832a132a0b140b1a6b0a3b0b4a0b460a3b8a164a2b3a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0b4a0b460 box21995_14_gram282_run32_eq (box21995_14_gram282_run64_eq))

private def box21995_14_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram282_run64 0 0 0 5 (190531298960428) false).map Grid.toRows)
private def box21995_14_gram282_left : Option (Grid 12) := box21995_14_gram282_leftRows.map Grid.ofRows
private theorem box21995_14_gram282_left_eq : splitChild? row21995Orientation.signs box21995_14_gram282_run64 0 0 0 5 (190531298960428) false = box21995_14_gram282_left := by decide +kernel

private def box21995_14_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram282_run64 0 0 0 5 (190531298960428) true).map Grid.toRows)
private def box21995_14_gram282_right : Option (Grid 12) := box21995_14_gram282_rightRows.map Grid.ofRows
private theorem box21995_14_gram282_right_eq : splitChild? row21995Orientation.signs box21995_14_gram282_run64 0 0 0 5 (190531298960428) true = box21995_14_gram282_right := by decide +kernel

private def box21995_14_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram282_left.bind (run row21995Orientation.signs 32 0x21a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a6b0a3b0b4a0b690b4909460b7207120b3103210a3b8a1b8a287a16482b3a0b390838153805361b260b2a8b1a0b1b351b251b051a6b0325021505310))).map Grid.toRows)
private def box21995_14_gram283_run0 : Option (Grid 12) := box21995_14_gram283_run0Rows.map Grid.ofRows
private theorem box21995_14_gram283_run0_eq : (box21995_14_gram282_left.bind (run row21995Orientation.signs 32 0x21a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a6b0a3b0b4a0b690b4909460b7207120b3103210a3b8a1b8a287a16482b3a0b390838153805361b260b2a8b1a0b1b351b251b051a6b0325021505310)) = box21995_14_gram283_run0 := by decide +kernel

private def box21995_14_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram283_run0.bind (run row21995Orientation.signs 12 0x21a7a28771a4a16482b3825361b274a2a132a8b174b1a2b1))).map Grid.toRows)
private def box21995_14_gram283_run32 : Option (Grid 12) := box21995_14_gram283_run32Rows.map Grid.ofRows
private theorem box21995_14_gram283_run32_eq : (box21995_14_gram283_run0.bind (run row21995Orientation.signs 12 0x21a7a28771a4a16482b3825361b274a2a132a8b174b1a2b1)) = box21995_14_gram283_run32 := by decide +kernel

private theorem box21995_14_gram283_run : box21995_14_gram282_left.bind (run row21995Orientation.signs 44 0x21a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a6b0a3b0b4a0b690b4909460b7207120b3103210a3b8a1b8a287a16482b3a0b390838153805361b260b2a8b1a0b1b351b251b051a6b0325021505310) = box21995_14_gram283_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0x21a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a6b0a3b0b4a0b690b4909460b7207120b3103210a3b8a1b8a287a16482b3a0b390838153805361b260b2a8b1a0b1b351b251b051a6b0325021505310 box21995_14_gram283_run0_eq (box21995_14_gram283_run32_eq)

def box21995_14_gram283 : Tree 12 := .close 44 0x21a7a28771a4a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a6b0a3b0b4a0b690b4909460b7207120b3103210a3b8a1b8a287a16482b3a0b390838153805361b260b2a8b1a0b1b351b251b051a6b0325021505310
private theorem box21995_14_gram283_checked : box21995_14_gram283.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram282_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram283_run (by decide +kernel)

private def box21995_14_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram282_right.bind (run row21995Orientation.signs 32 0x21a7a28771a4a264a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a271a6b0a3b0b4a0b690b490946081307120b310321071baa3b8a1b8a164a0b380b390838153805361b260b2b732a0b140b1b351b251b0517321a6b0b4a0b460325021505310))).map Grid.toRows)
private def box21995_14_gram284_run0 : Option (Grid 12) := box21995_14_gram284_run0Rows.map Grid.ofRows
private theorem box21995_14_gram284_run0_eq : (box21995_14_gram282_right.bind (run row21995Orientation.signs 32 0x21a7a28771a4a264a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a271a6b0a3b0b4a0b690b490946081307120b310321071baa3b8a1b8a164a0b380b390838153805361b260b2b732a0b140b1b351b251b0517321a6b0b4a0b460325021505310)) = box21995_14_gram284_run0 := by decide +kernel

private def box21995_14_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram284_run0.bind (run row21995Orientation.signs 18 0x21a7a28771a4a264a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a271a6b0a3b0))).map Grid.toRows)
private def box21995_14_gram284_run32 : Option (Grid 12) := box21995_14_gram284_run32Rows.map Grid.ofRows
private theorem box21995_14_gram284_run32_eq : (box21995_14_gram284_run0.bind (run row21995Orientation.signs 18 0x21a7a28771a4a264a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a271a6b0a3b0)) = box21995_14_gram284_run32 := by decide +kernel

private theorem box21995_14_gram284_run : box21995_14_gram282_right.bind (run row21995Orientation.signs 50 0x21a7a28771a4a264a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a271a6b0a3b0b4a0b690b490946081307120b310321071baa3b8a1b8a164a0b380b390838153805361b260b2b732a0b140b1b351b251b0517321a6b0b4a0b460325021505310) = box21995_14_gram284_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x21a7a28771a4a264a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a271a6b0a3b0b4a0b690b490946081307120b310321071baa3b8a1b8a164a0b380b390838153805361b260b2b732a0b140b1b351b251b0517321a6b0b4a0b460325021505310 box21995_14_gram284_run0_eq (box21995_14_gram284_run32_eq)

def box21995_14_gram284 : Tree 12 := .close 50 0x21a7a28771a4a264a16482b3825361b274a2a132a8b174b1a2b142b1b7a1a271a6b0a3b0b4a0b690b490946081307120b310321071baa3b8a1b8a164a0b380b390838153805361b260b2b732a0b140b1b351b251b0517321a6b0b4a0b460325021505310
private theorem box21995_14_gram284_checked : box21995_14_gram284.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram282_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram284_run (by decide +kernel)

def box21995_14_gram282 : Tree 12 := .split 85 0xa164a0b140b1a6b0b4a0b460a164a0b140b1a6b0b4a0b460a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a1b8a164a0b3a832a132a0b140b1a6b0a3b0b4a0b460a3b8a164a2b3a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0b4a0b460a164a0b140b1a6b0b460a164a0b140b1a6b0b460a164a2b3a0b361b2a0b1a6b0a1b0b690a3b8a0b39083a8b2a3b898b382b3b310a187a8b2a0b285b1b251b051 0 5 (190531298960428) box21995_14_gram283 box21995_14_gram284
private theorem box21995_14_gram282_checked : box21995_14_gram282.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram281_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram282_run box21995_14_gram282_left_eq box21995_14_gram282_right_eq box21995_14_gram283_checked box21995_14_gram284_checked

private def box21995_14_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram281_right.bind (run row21995Orientation.signs 32 0xa0b3a0b1a3b8a164a832a6b0a3b0a0b1a164a6b0a0b1a164a6b0a0b1a16461b2a6b0a1b0b690a2b3a0b360b2b690a3b89083a8b298b382b3b310a187a8b2a0b2b251b051))).map Grid.toRows)
private def box21995_14_gram285_run0 : Option (Grid 12) := box21995_14_gram285_run0Rows.map Grid.ofRows
private theorem box21995_14_gram285_run0_eq : (box21995_14_gram281_right.bind (run row21995Orientation.signs 32 0xa0b3a0b1a3b8a164a832a6b0a3b0a0b1a164a6b0a0b1a164a6b0a0b1a16461b2a6b0a1b0b690a2b3a0b360b2b690a3b89083a8b298b382b3b310a187a8b2a0b2b251b051)) = box21995_14_gram285_run0 := by decide +kernel

private def box21995_14_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram285_run0.bind (run row21995Orientation.signs 2 0xa0b3a0b1))).map Grid.toRows)
private def box21995_14_gram285_run32 : Option (Grid 12) := box21995_14_gram285_run32Rows.map Grid.ofRows
private theorem box21995_14_gram285_run32_eq : (box21995_14_gram285_run0.bind (run row21995Orientation.signs 2 0xa0b3a0b1)) = box21995_14_gram285_run32 := by decide +kernel

private theorem box21995_14_gram285_run : box21995_14_gram281_right.bind (run row21995Orientation.signs 34 0xa0b3a0b1a3b8a164a832a6b0a3b0a0b1a164a6b0a0b1a164a6b0a0b1a16461b2a6b0a1b0b690a2b3a0b360b2b690a3b89083a8b298b382b3b310a187a8b2a0b2b251b051) = box21995_14_gram285_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0xa0b3a0b1a3b8a164a832a6b0a3b0a0b1a164a6b0a0b1a164a6b0a0b1a16461b2a6b0a1b0b690a2b3a0b360b2b690a3b89083a8b298b382b3b310a187a8b2a0b2b251b051 box21995_14_gram285_run0_eq (box21995_14_gram285_run32_eq)

private def box21995_14_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram285_run32 0 0 0 5 (190531298960428) false).map Grid.toRows)
private def box21995_14_gram285_left : Option (Grid 12) := box21995_14_gram285_leftRows.map Grid.ofRows
private theorem box21995_14_gram285_left_eq : splitChild? row21995Orientation.signs box21995_14_gram285_run32 0 0 0 5 (190531298960428) false = box21995_14_gram285_left := by decide +kernel

private def box21995_14_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram285_run32 0 0 0 5 (190531298960428) true).map Grid.toRows)
private def box21995_14_gram285_right : Option (Grid 12) := box21995_14_gram285_rightRows.map Grid.ofRows
private theorem box21995_14_gram285_right_eq : splitChild? row21995Orientation.signs box21995_14_gram285_run32 0 0 0 5 (190531298960428) true = box21995_14_gram285_right := by decide +kernel

private def box21995_14_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram285_left.bind (run row21995Orientation.signs 32 0x753275b1b7a173a1a371a321732171baa3b8a1b87385a16485b3815361b2b762a832b73275328132a6b076b0a3b0b690b7207120b3103210a087738585b3a2b382b380b390838253805360b27052a8327532a2b1a0b1b351b251b051a3b0a1b0325021505310))).map Grid.toRows)
private def box21995_14_gram286_run0 : Option (Grid 12) := box21995_14_gram286_run0Rows.map Grid.ofRows
private theorem box21995_14_gram286_run0_eq : (box21995_14_gram285_left.bind (run row21995Orientation.signs 32 0x753275b1b7a173a1a371a321732171baa3b8a1b87385a16485b3815361b2b762a832b73275328132a6b076b0a3b0b690b7207120b3103210a087738585b3a2b382b380b390838253805360b27052a8327532a2b1a0b1b351b251b051a3b0a1b0325021505310)) = box21995_14_gram286_run0 := by decide +kernel

private def box21995_14_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram286_run0.bind (run row21995Orientation.signs 19 0x753275b1b7a173a1a371a321732171baa3b8a1b87385a16485b3815361b2b762a832b7327532))).map Grid.toRows)
private def box21995_14_gram286_run32 : Option (Grid 12) := box21995_14_gram286_run32Rows.map Grid.ofRows
private theorem box21995_14_gram286_run32_eq : (box21995_14_gram286_run0.bind (run row21995Orientation.signs 19 0x753275b1b7a173a1a371a321732171baa3b8a1b87385a16485b3815361b2b762a832b7327532)) = box21995_14_gram286_run32 := by decide +kernel

private theorem box21995_14_gram286_run : box21995_14_gram285_left.bind (run row21995Orientation.signs 51 0x753275b1b7a173a1a371a321732171baa3b8a1b87385a16485b3815361b2b762a832b73275328132a6b076b0a3b0b690b7207120b3103210a087738585b3a2b382b380b390838253805360b27052a8327532a2b1a0b1b351b251b051a3b0a1b0325021505310) = box21995_14_gram286_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0x753275b1b7a173a1a371a321732171baa3b8a1b87385a16485b3815361b2b762a832b73275328132a6b076b0a3b0b690b7207120b3103210a087738585b3a2b382b380b390838253805360b27052a8327532a2b1a0b1b351b251b051a3b0a1b0325021505310 box21995_14_gram286_run0_eq (box21995_14_gram286_run32_eq)

def box21995_14_gram286 : Tree 12 := .close 51 0x753275b1b7a173a1a371a321732171baa3b8a1b87385a16485b3815361b2b762a832b73275328132a6b076b0a3b0b690b7207120b3103210a087738585b3a2b382b380b390838253805360b27052a8327532a2b1a0b1b351b251b051a3b0a1b0325021505310
private theorem box21995_14_gram286_checked : box21995_14_gram286.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram285_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram286_run (by decide +kernel)

private def box21995_14_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram285_right.bind (run row21995Orientation.signs 29 0xa072a2b1a0b1a27171baa1b8a164815361b2a832b732a6b0a3b0b690b72071203210738585b3a2b3a0b39083805360b2b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram287_run0 : Option (Grid 12) := box21995_14_gram287_run0Rows.map Grid.ofRows
private theorem box21995_14_gram287_run0_eq : (box21995_14_gram285_right.bind (run row21995Orientation.signs 29 0xa072a2b1a0b1a27171baa1b8a164815361b2a832b732a6b0a3b0b690b72071203210738585b3a2b3a0b39083805360b2b351b251b05121505310)) = box21995_14_gram287_run0 := by decide +kernel

private theorem box21995_14_gram287_run : box21995_14_gram285_right.bind (run row21995Orientation.signs 29 0xa072a2b1a0b1a27171baa1b8a164815361b2a832b732a6b0a3b0b690b72071203210738585b3a2b3a0b39083805360b2b351b251b05121505310) = box21995_14_gram287_run0 :=
  box21995_14_gram287_run0_eq

def box21995_14_gram287 : Tree 12 := .close 29 0xa072a2b1a0b1a27171baa1b8a164815361b2a832b732a6b0a3b0b690b72071203210738585b3a2b3a0b39083805360b2b351b251b05121505310
private theorem box21995_14_gram287_checked : box21995_14_gram287.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram285_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram287_run (by decide +kernel)

def box21995_14_gram285 : Tree 12 := .split 34 0xa0b3a0b1a3b8a164a832a6b0a3b0a0b1a164a6b0a0b1a164a6b0a0b1a16461b2a6b0a1b0b690a2b3a0b360b2b690a3b89083a8b298b382b3b310a187a8b2a0b2b251b051 0 5 (190531298960428) box21995_14_gram286 box21995_14_gram287
private theorem box21995_14_gram285_checked : box21995_14_gram285.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram281_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram285_run box21995_14_gram285_left_eq box21995_14_gram285_right_eq box21995_14_gram286_checked box21995_14_gram287_checked

def box21995_14_gram281 : Tree 12 := .split 11 0x82537132703271203210738580537032325021505310 1 11 (96357926399402) box21995_14_gram282 box21995_14_gram285
private theorem box21995_14_gram281_checked : box21995_14_gram281.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram280_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram281_run box21995_14_gram281_left_eq box21995_14_gram281_right_eq box21995_14_gram282_checked box21995_14_gram285_checked

private def box21995_14_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram280_right.bind (run row21995Orientation.signs 14 0xa132a2b382533210a3b88053a8b2a3b27032b351b251325021505310))).map Grid.toRows)
private def box21995_14_gram288_run0 : Option (Grid 12) := box21995_14_gram288_run0Rows.map Grid.ofRows
private theorem box21995_14_gram288_run0_eq : (box21995_14_gram280_right.bind (run row21995Orientation.signs 14 0xa132a2b382533210a3b88053a8b2a3b27032b351b251325021505310)) = box21995_14_gram288_run0 := by decide +kernel

private theorem box21995_14_gram288_run : box21995_14_gram280_right.bind (run row21995Orientation.signs 14 0xa132a2b382533210a3b88053a8b2a3b27032b351b251325021505310) = box21995_14_gram288_run0 :=
  box21995_14_gram288_run0_eq

private def box21995_14_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram288_run0 0 0 1 11 (96357926399402) false).map Grid.toRows)
private def box21995_14_gram288_left : Option (Grid 12) := box21995_14_gram288_leftRows.map Grid.ofRows
private theorem box21995_14_gram288_left_eq : splitChild? row21995Orientation.signs box21995_14_gram288_run0 0 0 1 11 (96357926399402) false = box21995_14_gram288_left := by decide +kernel

private def box21995_14_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram288_run0 0 0 1 11 (96357926399402) true).map Grid.toRows)
private def box21995_14_gram288_right : Option (Grid 12) := box21995_14_gram288_rightRows.map Grid.ofRows
private theorem box21995_14_gram288_right_eq : splitChild? row21995Orientation.signs box21995_14_gram288_run0 0 0 1 11 (96357926399402) true = box21995_14_gram288_right := by decide +kernel

private def box21995_14_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram288_left.bind (run row21995Orientation.signs 32 0xa0b140b1b4a0b460a1b440b1b4a0b46040b1b4a0a0b3a3b8a83240b1a3b0b4a0b460a0b140b1b4a0b4607385a16440b1a6b0b4a0b46061b285b154b1a0b140b1a1b0b4a0b690b460a164a2b3a0b39083815361b240b1a6b0b4a0b690b460a3b898b3a0b39083b310a3b898b3a8b2a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_14_gram289_run0 : Option (Grid 12) := box21995_14_gram289_run0Rows.map Grid.ofRows
private theorem box21995_14_gram289_run0_eq : (box21995_14_gram288_left.bind (run row21995Orientation.signs 32 0xa0b140b1b4a0b460a1b440b1b4a0b46040b1b4a0a0b3a3b8a83240b1a3b0b4a0b460a0b140b1b4a0b4607385a16440b1a6b0b4a0b46061b285b154b1a0b140b1a1b0b4a0b690b460a164a2b3a0b39083815361b240b1a6b0b4a0b690b460a3b898b3a0b39083b310a3b898b3a8b2a0b285b1b351b251b051)) = box21995_14_gram289_run0 := by decide +kernel

private def box21995_14_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram289_run0.bind (run row21995Orientation.signs 28 0xa0b140b1b4a0b460a1b440b1b4a0b46040b1b4a0a0b3a3b8a83240b1a3b0b4a0b460a0b140b1b4a0b4607385a16440b1a6b0b4a0b46061b2))).map Grid.toRows)
private def box21995_14_gram289_run32 : Option (Grid 12) := box21995_14_gram289_run32Rows.map Grid.ofRows
private theorem box21995_14_gram289_run32_eq : (box21995_14_gram289_run0.bind (run row21995Orientation.signs 28 0xa0b140b1b4a0b460a1b440b1b4a0b46040b1b4a0a0b3a3b8a83240b1a3b0b4a0b460a0b140b1b4a0b4607385a16440b1a6b0b4a0b46061b2)) = box21995_14_gram289_run32 := by decide +kernel

private theorem box21995_14_gram289_run : box21995_14_gram288_left.bind (run row21995Orientation.signs 60 0xa0b140b1b4a0b460a1b440b1b4a0b46040b1b4a0a0b3a3b8a83240b1a3b0b4a0b460a0b140b1b4a0b4607385a16440b1a6b0b4a0b46061b285b154b1a0b140b1a1b0b4a0b690b460a164a2b3a0b39083815361b240b1a6b0b4a0b690b460a3b898b3a0b39083b310a3b898b3a8b2a0b285b1b351b251b051) = box21995_14_gram289_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0xa0b140b1b4a0b460a1b440b1b4a0b46040b1b4a0a0b3a3b8a83240b1a3b0b4a0b460a0b140b1b4a0b4607385a16440b1a6b0b4a0b46061b285b154b1a0b140b1a1b0b4a0b690b460a164a2b3a0b39083815361b240b1a6b0b4a0b690b460a3b898b3a0b39083b310a3b898b3a8b2a0b285b1b351b251b051 box21995_14_gram289_run0_eq (box21995_14_gram289_run32_eq)

private def box21995_14_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram289_run32 0 0 0 5 (195902191183878) false).map Grid.toRows)
private def box21995_14_gram289_left : Option (Grid 12) := box21995_14_gram289_leftRows.map Grid.ofRows
private theorem box21995_14_gram289_left_eq : splitChild? row21995Orientation.signs box21995_14_gram289_run32 0 0 0 5 (195902191183878) false = box21995_14_gram289_left := by decide +kernel

private def box21995_14_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram289_run32 0 0 0 5 (195902191183878) true).map Grid.toRows)
private def box21995_14_gram289_right : Option (Grid 12) := box21995_14_gram289_rightRows.map Grid.ofRows
private theorem box21995_14_gram289_right_eq : splitChild? row21995Orientation.signs box21995_14_gram289_run32 0 0 0 5 (195902191183878) true = box21995_14_gram289_right := by decide +kernel

private def box21995_14_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram289_left.bind (run row21995Orientation.signs 32 0xb4a343a2a342a2b142b1a2714321b4a0b49094607120b310321071baa3b8a1b84296a164a0b39283908382538153805361b260b2b73240b1b3514351b251b051a6b094b0b4a0b490946032502150b6405310))).map Grid.toRows)
private def box21995_14_gram290_run0 : Option (Grid 12) := box21995_14_gram290_run0Rows.map Grid.ofRows
private theorem box21995_14_gram290_run0_eq : (box21995_14_gram289_left.bind (run row21995Orientation.signs 32 0xb4a343a2a342a2b142b1a2714321b4a0b49094607120b310321071baa3b8a1b84296a164a0b39283908382538153805361b260b2b73240b1b3514351b251b051a6b094b0b4a0b490946032502150b6405310)) = box21995_14_gram290_run0 := by decide +kernel

private def box21995_14_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram290_run0.bind (run row21995Orientation.signs 9 0xb4a343a2a342a2b142b1a2714321b4a0b490))).map Grid.toRows)
private def box21995_14_gram290_run32 : Option (Grid 12) := box21995_14_gram290_run32Rows.map Grid.ofRows
private theorem box21995_14_gram290_run32_eq : (box21995_14_gram290_run0.bind (run row21995Orientation.signs 9 0xb4a343a2a342a2b142b1a2714321b4a0b490)) = box21995_14_gram290_run32 := by decide +kernel

private theorem box21995_14_gram290_run : box21995_14_gram289_left.bind (run row21995Orientation.signs 41 0xb4a343a2a342a2b142b1a2714321b4a0b49094607120b310321071baa3b8a1b84296a164a0b39283908382538153805361b260b2b73240b1b3514351b251b051a6b094b0b4a0b490946032502150b6405310) = box21995_14_gram290_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xb4a343a2a342a2b142b1a2714321b4a0b49094607120b310321071baa3b8a1b84296a164a0b39283908382538153805361b260b2b73240b1b3514351b251b051a6b094b0b4a0b490946032502150b6405310 box21995_14_gram290_run0_eq (box21995_14_gram290_run32_eq)

def box21995_14_gram290 : Tree 12 := .close 41 0xb4a343a2a342a2b142b1a2714321b4a0b49094607120b310321071baa3b8a1b84296a164a0b39283908382538153805361b260b2b73240b1b3514351b251b051a6b094b0b4a0b490946032502150b6405310
private theorem box21995_14_gram290_checked : box21995_14_gram290.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram289_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram290_run (by decide +kernel)

private def box21995_14_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram289_right.bind (run row21995Orientation.signs 20 0xa243a2b142b14321a3b8a1b84296a1649283825361b2b3514351b251a6b094b0b4a0325021505310))).map Grid.toRows)
private def box21995_14_gram291_run0 : Option (Grid 12) := box21995_14_gram291_run0Rows.map Grid.ofRows
private theorem box21995_14_gram291_run0_eq : (box21995_14_gram289_right.bind (run row21995Orientation.signs 20 0xa243a2b142b14321a3b8a1b84296a1649283825361b2b3514351b251a6b094b0b4a0325021505310)) = box21995_14_gram291_run0 := by decide +kernel

private theorem box21995_14_gram291_run : box21995_14_gram289_right.bind (run row21995Orientation.signs 20 0xa243a2b142b14321a3b8a1b84296a1649283825361b2b3514351b251a6b094b0b4a0325021505310) = box21995_14_gram291_run0 :=
  box21995_14_gram291_run0_eq

def box21995_14_gram291 : Tree 12 := .close 20 0xa243a2b142b14321a3b8a1b84296a1649283825361b2b3514351b251a6b094b0b4a0325021505310
private theorem box21995_14_gram291_checked : box21995_14_gram291.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram289_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram291_run (by decide +kernel)

def box21995_14_gram289 : Tree 12 := .split 60 0xa0b140b1b4a0b460a1b440b1b4a0b46040b1b4a0a0b3a3b8a83240b1a3b0b4a0b460a0b140b1b4a0b4607385a16440b1a6b0b4a0b46061b285b154b1a0b140b1a1b0b4a0b690b460a164a2b3a0b39083815361b240b1a6b0b4a0b690b460a3b898b3a0b39083b310a3b898b3a8b2a0b285b1b351b251b051 0 5 (195902191183878) box21995_14_gram290 box21995_14_gram291
private theorem box21995_14_gram289_checked : box21995_14_gram289.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram288_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram289_run box21995_14_gram289_left_eq box21995_14_gram289_right_eq box21995_14_gram290_checked box21995_14_gram291_checked

private def box21995_14_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram288_right.bind (run row21995Orientation.signs 32 0xa3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b87385a164a2b3a0b3a832a0b140b1a6b0a3b0a3b8a164a2b3a0b3a832a0b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0a16485b1a0b1a6b0b4a0b460a164a0b1a6b0a164a0b140b1a6b0b460a16461b2a0b1a6b0a1b0b690a2b3a0b39083a3b898b3b310a0b2b251b051))).map Grid.toRows)
private def box21995_14_gram292_run0 : Option (Grid 12) := box21995_14_gram292_run0Rows.map Grid.ofRows
private theorem box21995_14_gram292_run0_eq : (box21995_14_gram288_right.bind (run row21995Orientation.signs 32 0xa3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b87385a164a2b3a0b3a832a0b140b1a6b0a3b0a3b8a164a2b3a0b3a832a0b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0a16485b1a0b1a6b0b4a0b460a164a0b1a6b0a164a0b140b1a6b0b460a16461b2a0b1a6b0a1b0b690a2b3a0b39083a3b898b3b310a0b2b251b051)) = box21995_14_gram292_run0 := by decide +kernel

private def box21995_14_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram292_run0.bind (run row21995Orientation.signs 32 0xa3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b87385a164a2b3a0b3a832a0b140b1a6b0a3b0a3b8a164a2b3a0b3a832a0b1a6b0a3b0b4a0b460a3b8a164a832a0b1))).map Grid.toRows)
private def box21995_14_gram292_run32 : Option (Grid 12) := box21995_14_gram292_run32Rows.map Grid.ofRows
private theorem box21995_14_gram292_run32_eq : (box21995_14_gram292_run0.bind (run row21995Orientation.signs 32 0xa3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b87385a164a2b3a0b3a832a0b140b1a6b0a3b0a3b8a164a2b3a0b3a832a0b1a6b0a3b0b4a0b460a3b8a164a832a0b1)) = box21995_14_gram292_run32 := by decide +kernel

private def box21995_14_gram292_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram292_run32.bind (run row21995Orientation.signs 12 0xa3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164))).map Grid.toRows)
private def box21995_14_gram292_run64 : Option (Grid 12) := box21995_14_gram292_run64Rows.map Grid.ofRows
private theorem box21995_14_gram292_run64_eq : (box21995_14_gram292_run32.bind (run row21995Orientation.signs 12 0xa3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164)) = box21995_14_gram292_run64 := by decide +kernel

private theorem box21995_14_gram292_run : box21995_14_gram288_right.bind (run row21995Orientation.signs 76 0xa3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b87385a164a2b3a0b3a832a0b140b1a6b0a3b0a3b8a164a2b3a0b3a832a0b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0a16485b1a0b1a6b0b4a0b460a164a0b1a6b0a164a0b140b1a6b0b460a16461b2a0b1a6b0a1b0b690a2b3a0b39083a3b898b3b310a0b2b251b051) = box21995_14_gram292_run64 :=
  run_from_eq row21995Orientation.signs 32 44 0xa3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b87385a164a2b3a0b3a832a0b140b1a6b0a3b0a3b8a164a2b3a0b3a832a0b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0a16485b1a0b1a6b0b4a0b460a164a0b1a6b0a164a0b140b1a6b0b460a16461b2a0b1a6b0a1b0b690a2b3a0b39083a3b898b3b310a0b2b251b051 box21995_14_gram292_run0_eq (run_from_eq row21995Orientation.signs 32 12 0xa3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b87385a164a2b3a0b3a832a0b140b1a6b0a3b0a3b8a164a2b3a0b3a832a0b1a6b0a3b0b4a0b460a3b8a164a832a0b1 box21995_14_gram292_run32_eq (box21995_14_gram292_run64_eq))

private def box21995_14_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram292_run64 0 0 0 5 (195902191183878) false).map Grid.toRows)
private def box21995_14_gram292_left : Option (Grid 12) := box21995_14_gram292_leftRows.map Grid.ofRows
private theorem box21995_14_gram292_left_eq : splitChild? row21995Orientation.signs box21995_14_gram292_run64 0 0 0 5 (195902191183878) false = box21995_14_gram292_left := by decide +kernel

private def box21995_14_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram292_run64 0 0 0 5 (195902191183878) true).map Grid.toRows)
private def box21995_14_gram292_right : Option (Grid 12) := box21995_14_gram292_rightRows.map Grid.ofRows
private theorem box21995_14_gram292_right_eq : splitChild? row21995Orientation.signs box21995_14_gram292_run64 0 0 0 5 (195902191183878) true = box21995_14_gram292_right := by decide +kernel

private def box21995_14_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram292_left.bind (run row21995Orientation.signs 23 0xa271a231712071baa3b8a16461b2b762b732a132a6b0a3b0b690a0b39083805360b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram293_run0 : Option (Grid 12) := box21995_14_gram293_run0Rows.map Grid.ofRows
private theorem box21995_14_gram293_run0_eq : (box21995_14_gram292_left.bind (run row21995Orientation.signs 23 0xa271a231712071baa3b8a16461b2b762b732a132a6b0a3b0b690a0b39083805360b2b351b251b051325021505310)) = box21995_14_gram293_run0 := by decide +kernel

private theorem box21995_14_gram293_run : box21995_14_gram292_left.bind (run row21995Orientation.signs 23 0xa271a231712071baa3b8a16461b2b762b732a132a6b0a3b0b690a0b39083805360b2b351b251b051325021505310) = box21995_14_gram293_run0 :=
  box21995_14_gram293_run0_eq

def box21995_14_gram293 : Tree 12 := .close 23 0xa271a231712071baa3b8a16461b2b762b732a132a6b0a3b0b690a0b39083805360b2b351b251b051325021505310
private theorem box21995_14_gram293_checked : box21995_14_gram293.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram292_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram293_run (by decide +kernel)

private def box21995_14_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram292_right.bind (run row21995Orientation.signs 32 0x642121a7a287429661a4a264a16482b39283825361b2a1327132a8b1a2b142b1a321a6b094b0b4a0b690b49094607120b3103210a3b8a1b87385a16498b3a2b3a0b390838153805361b260b27532a0b140b1b351b251b051a6b0b4a0b460325021505310))).map Grid.toRows)
private def box21995_14_gram294_run0 : Option (Grid 12) := box21995_14_gram294_run0Rows.map Grid.ofRows
private theorem box21995_14_gram294_run0_eq : (box21995_14_gram292_right.bind (run row21995Orientation.signs 32 0x642121a7a287429661a4a264a16482b39283825361b2a1327132a8b1a2b142b1a321a6b094b0b4a0b690b49094607120b3103210a3b8a1b87385a16498b3a2b3a0b390838153805361b260b27532a0b140b1b351b251b051a6b0b4a0b460325021505310)) = box21995_14_gram294_run0 := by decide +kernel

private def box21995_14_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram294_run0.bind (run row21995Orientation.signs 18 0x642121a7a287429661a4a264a16482b39283825361b2a1327132a8b1a2b142b1a321a6b0))).map Grid.toRows)
private def box21995_14_gram294_run32 : Option (Grid 12) := box21995_14_gram294_run32Rows.map Grid.ofRows
private theorem box21995_14_gram294_run32_eq : (box21995_14_gram294_run0.bind (run row21995Orientation.signs 18 0x642121a7a287429661a4a264a16482b39283825361b2a1327132a8b1a2b142b1a321a6b0)) = box21995_14_gram294_run32 := by decide +kernel

private theorem box21995_14_gram294_run : box21995_14_gram292_right.bind (run row21995Orientation.signs 50 0x642121a7a287429661a4a264a16482b39283825361b2a1327132a8b1a2b142b1a321a6b094b0b4a0b690b49094607120b3103210a3b8a1b87385a16498b3a2b3a0b390838153805361b260b27532a0b140b1b351b251b051a6b0b4a0b460325021505310) = box21995_14_gram294_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x642121a7a287429661a4a264a16482b39283825361b2a1327132a8b1a2b142b1a321a6b094b0b4a0b690b49094607120b3103210a3b8a1b87385a16498b3a2b3a0b390838153805361b260b27532a0b140b1b351b251b051a6b0b4a0b460325021505310 box21995_14_gram294_run0_eq (box21995_14_gram294_run32_eq)

def box21995_14_gram294 : Tree 12 := .close 50 0x642121a7a287429661a4a264a16482b39283825361b2a1327132a8b1a2b142b1a321a6b094b0b4a0b690b49094607120b3103210a3b8a1b87385a16498b3a2b3a0b390838153805361b260b27532a0b140b1b351b251b051a6b0b4a0b460325021505310
private theorem box21995_14_gram294_checked : box21995_14_gram294.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram292_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram294_run (by decide +kernel)

def box21995_14_gram292 : Tree 12 := .split 76 0xa3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b8a164a0b3a832a0b140b1a6b0a3b0b4a0b460a3b87385a164a2b3a0b3a832a0b140b1a6b0a3b0a3b8a164a2b3a0b3a832a0b1a6b0a3b0b4a0b460a3b8a164a832a0b140b1a6b0a3b0a16485b1a0b1a6b0b4a0b460a164a0b1a6b0a164a0b140b1a6b0b460a16461b2a0b1a6b0a1b0b690a2b3a0b39083a3b898b3b310a0b2b251b051 0 5 (195902191183878) box21995_14_gram293 box21995_14_gram294
private theorem box21995_14_gram292_checked : box21995_14_gram292.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram288_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram292_run box21995_14_gram292_left_eq box21995_14_gram292_right_eq box21995_14_gram293_checked box21995_14_gram294_checked

def box21995_14_gram288 : Tree 12 := .split 14 0xa132a2b382533210a3b88053a8b2a3b27032b351b251325021505310 1 11 (96357926399402) box21995_14_gram289 box21995_14_gram292
private theorem box21995_14_gram288_checked : box21995_14_gram288.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram280_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram288_run box21995_14_gram288_left_eq box21995_14_gram288_right_eq box21995_14_gram289_checked box21995_14_gram292_checked

def box21995_14_gram280 : Tree 12 := .split 0 0x0 0 5 (193216745072153) box21995_14_gram281 box21995_14_gram288
theorem box21995_14_gram280_checked : box21995_14_gram280.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram279_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram280_run box21995_14_gram280_left_eq box21995_14_gram280_right_eq box21995_14_gram281_checked box21995_14_gram288_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
