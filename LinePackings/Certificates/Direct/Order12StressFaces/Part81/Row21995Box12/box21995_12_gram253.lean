module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

/-! # Gram checks for row 21995 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_12_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram221_right.bind (run row21995Orientation.signs 1 0x5310))).map Grid.toRows)
private def box21995_12_gram253_run0 : Option (Grid 12) := box21995_12_gram253_run0Rows.map Grid.ofRows
private theorem box21995_12_gram253_run0_eq : (box21995_12_gram221_right.bind (run row21995Orientation.signs 1 0x5310)) = box21995_12_gram253_run0 := by decide +kernel

private theorem box21995_12_gram253_run : box21995_12_gram221_right.bind (run row21995Orientation.signs 1 0x5310) = box21995_12_gram253_run0 :=
  box21995_12_gram253_run0_eq

private def box21995_12_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram253_run0 0 0 1 11 (109600109298412) false).map Grid.toRows)
private def box21995_12_gram253_left : Option (Grid 12) := box21995_12_gram253_leftRows.map Grid.ofRows
private theorem box21995_12_gram253_left_eq : splitChild? row21995Orientation.signs box21995_12_gram253_run0 0 0 1 11 (109600109298412) false = box21995_12_gram253_left := by decide +kernel

private def box21995_12_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram253_run0 0 0 1 11 (109600109298412) true).map Grid.toRows)
private def box21995_12_gram253_right : Option (Grid 12) := box21995_12_gram253_rightRows.map Grid.ofRows
private theorem box21995_12_gram253_right_eq : splitChild? row21995Orientation.signs box21995_12_gram253_run0 0 0 1 11 (109600109298412) true = box21995_12_gram253_right := by decide +kernel

private def box21995_12_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram253_left.bind (run row21995Orientation.signs 7 0xb6909083738598b38053b351b051))).map Grid.toRows)
private def box21995_12_gram254_run0 : Option (Grid 12) := box21995_12_gram254_run0Rows.map Grid.ofRows
private theorem box21995_12_gram254_run0_eq : (box21995_12_gram253_left.bind (run row21995Orientation.signs 7 0xb6909083738598b38053b351b051)) = box21995_12_gram254_run0 := by decide +kernel

private theorem box21995_12_gram254_run : box21995_12_gram253_left.bind (run row21995Orientation.signs 7 0xb6909083738598b38053b351b051) = box21995_12_gram254_run0 :=
  box21995_12_gram254_run0_eq

private def box21995_12_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram254_run0 0 0 0 5 (203220157994468) false).map Grid.toRows)
private def box21995_12_gram254_left : Option (Grid 12) := box21995_12_gram254_leftRows.map Grid.ofRows
private theorem box21995_12_gram254_left_eq : splitChild? row21995Orientation.signs box21995_12_gram254_run0 0 0 0 5 (203220157994468) false = box21995_12_gram254_left := by decide +kernel

private def box21995_12_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram254_run0 0 0 0 5 (203220157994468) true).map Grid.toRows)
private def box21995_12_gram254_right : Option (Grid 12) := box21995_12_gram254_rightRows.map Grid.ofRows
private theorem box21995_12_gram254_right_eq : splitChild? row21995Orientation.signs box21995_12_gram254_run0 0 0 0 5 (203220157994468) true = box21995_12_gram254_right := by decide +kernel

private def box21995_12_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram254_left.bind (run row21995Orientation.signs 25 0x8493435143b0b46054b140b1b460946040b1b690b46060b2b690712032109083805360b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram255_run0 : Option (Grid 12) := box21995_12_gram255_run0Rows.map Grid.ofRows
private theorem box21995_12_gram255_run0_eq : (box21995_12_gram254_left.bind (run row21995Orientation.signs 25 0x8493435143b0b46054b140b1b460946040b1b690b46060b2b690712032109083805360b27032b351b251b051325021505310)) = box21995_12_gram255_run0 := by decide +kernel

private theorem box21995_12_gram255_run : box21995_12_gram254_left.bind (run row21995Orientation.signs 25 0x8493435143b0b46054b140b1b460946040b1b690b46060b2b690712032109083805360b27032b351b251b051325021505310) = box21995_12_gram255_run0 :=
  box21995_12_gram255_run0_eq

private def box21995_12_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram255_run0 0 0 1 11 (106833044371280) false).map Grid.toRows)
private def box21995_12_gram255_left : Option (Grid 12) := box21995_12_gram255_leftRows.map Grid.ofRows
private theorem box21995_12_gram255_left_eq : splitChild? row21995Orientation.signs box21995_12_gram255_run0 0 0 1 11 (106833044371280) false = box21995_12_gram255_left := by decide +kernel

private def box21995_12_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram255_run0 0 0 1 11 (106833044371280) true).map Grid.toRows)
private def box21995_12_gram255_right : Option (Grid 12) := box21995_12_gram255_rightRows.map Grid.ofRows
private theorem box21995_12_gram255_right_eq : splitChild? row21995Orientation.signs box21995_12_gram255_run0 0 0 1 11 (106833044371280) true = box21995_12_gram255_right := by decide +kernel

private def box21995_12_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram255_left.bind (run row21995Orientation.signs 32 0x906460a2a072a642a2b142b1a0b140b1a271b26194b0b4a071ba429661a4a1949283a072a13240b1b781a271b721a3b0b4a094a0a690b460946071baa1b882a7a194a2b3a0b3a2538153a8b1a5b185b1a0b140b1b7a1b781b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a164a0b3a893815385b140b1a9b0a3b0a1b0b4a0a690b4609460a3b8a094a8548153a5b185b154b1a0b140b18491a091b781b4a0b460946084baa1b440b1b4a0b46040b1b4a0b46040b1b4a0b460a0b3815340b191b061b0b4a0b690b460a3b8a1b5a0b39083a8b240b1b4a0b690b460a3b898b3a5b382b3a0b360b240b1b690b460b720b310a3b8a8b2a0b260b285b140b1b351b251b051))).map Grid.toRows)
private def box21995_12_gram256_run0 : Option (Grid 12) := box21995_12_gram256_run0Rows.map Grid.ofRows
private theorem box21995_12_gram256_run0_eq : (box21995_12_gram255_left.bind (run row21995Orientation.signs 32 0x906460a2a072a642a2b142b1a0b140b1a271b26194b0b4a071ba429661a4a1949283a072a13240b1b781a271b721a3b0b4a094a0a690b460946071baa1b882a7a194a2b3a0b3a2538153a8b1a5b185b1a0b140b1b7a1b781b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a164a0b3a893815385b140b1a9b0a3b0a1b0b4a0a690b4609460a3b8a094a8548153a5b185b154b1a0b140b18491a091b781b4a0b460946084baa1b440b1b4a0b46040b1b4a0b46040b1b4a0b460a0b3815340b191b061b0b4a0b690b460a3b8a1b5a0b39083a8b240b1b4a0b690b460a3b898b3a5b382b3a0b360b240b1b690b460b720b310a3b8a8b2a0b260b285b140b1b351b251b051)) = box21995_12_gram256_run0 := by decide +kernel

private def box21995_12_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram256_run0.bind (run row21995Orientation.signs 32 0x906460a2a072a642a2b142b1a0b140b1a271b26194b0b4a071ba429661a4a1949283a072a13240b1b781a271b721a3b0b4a094a0a690b460946071baa1b882a7a194a2b3a0b3a2538153a8b1a5b185b1a0b140b1b7a1b781b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a164a0b3a893815385b140b1a9b0a3b0a1b0b4a0a690b4609460a3b8a094a8548153a5b185b154b1a0b140b18491a091b781b4a0b460946084baa1b440b1b4a0b46040b1b4a0b46040b1b4a0b460a0b3815340b191b061b0))).map Grid.toRows)
private def box21995_12_gram256_run32 : Option (Grid 12) := box21995_12_gram256_run32Rows.map Grid.ofRows
private theorem box21995_12_gram256_run32_eq : (box21995_12_gram256_run0.bind (run row21995Orientation.signs 32 0x906460a2a072a642a2b142b1a0b140b1a271b26194b0b4a071ba429661a4a1949283a072a13240b1b781a271b721a3b0b4a094a0a690b460946071baa1b882a7a194a2b3a0b3a2538153a8b1a5b185b1a0b140b1b7a1b781b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a164a0b3a893815385b140b1a9b0a3b0a1b0b4a0a690b4609460a3b8a094a8548153a5b185b154b1a0b140b18491a091b781b4a0b460946084baa1b440b1b4a0b46040b1b4a0b46040b1b4a0b460a0b3815340b191b061b0)) = box21995_12_gram256_run32 := by decide +kernel

private def box21995_12_gram256_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram256_run32.bind (run row21995Orientation.signs 32 0x906460a2a072a642a2b142b1a0b140b1a271b26194b0b4a071ba429661a4a1949283a072a13240b1b781a271b721a3b0b4a094a0a690b460946071baa1b882a7a194a2b3a0b3a2538153a8b1a5b185b1a0b140b1b7a1b781b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a164a0b3a893815385b140b1a9b0a3b0a1b0b4a0a690b460))).map Grid.toRows)
private def box21995_12_gram256_run64 : Option (Grid 12) := box21995_12_gram256_run64Rows.map Grid.ofRows
private theorem box21995_12_gram256_run64_eq : (box21995_12_gram256_run32.bind (run row21995Orientation.signs 32 0x906460a2a072a642a2b142b1a0b140b1a271b26194b0b4a071ba429661a4a1949283a072a13240b1b781a271b721a3b0b4a094a0a690b460946071baa1b882a7a194a2b3a0b3a2538153a8b1a5b185b1a0b140b1b7a1b781b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a164a0b3a893815385b140b1a9b0a3b0a1b0b4a0a690b460)) = box21995_12_gram256_run64 := by decide +kernel

private def box21995_12_gram256_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram256_run64.bind (run row21995Orientation.signs 32 0x906460a2a072a642a2b142b1a0b140b1a271b26194b0b4a071ba429661a4a1949283a072a13240b1b781a271b721a3b0b4a094a0a690b460946071baa1b882a7a194a2b3a0b3))).map Grid.toRows)
private def box21995_12_gram256_run96 : Option (Grid 12) := box21995_12_gram256_run96Rows.map Grid.ofRows
private theorem box21995_12_gram256_run96_eq : (box21995_12_gram256_run64.bind (run row21995Orientation.signs 32 0x906460a2a072a642a2b142b1a0b140b1a271b26194b0b4a071ba429661a4a1949283a072a13240b1b781a271b721a3b0b4a094a0a690b460946071baa1b882a7a194a2b3a0b3)) = box21995_12_gram256_run96 := by decide +kernel

private def box21995_12_gram256_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram256_run96.bind (run row21995Orientation.signs 3 0x906460a2a072))).map Grid.toRows)
private def box21995_12_gram256_run128 : Option (Grid 12) := box21995_12_gram256_run128Rows.map Grid.ofRows
private theorem box21995_12_gram256_run128_eq : (box21995_12_gram256_run96.bind (run row21995Orientation.signs 3 0x906460a2a072)) = box21995_12_gram256_run128 := by decide +kernel

private theorem box21995_12_gram256_run : box21995_12_gram255_left.bind (run row21995Orientation.signs 131 0x906460a2a072a642a2b142b1a0b140b1a271b26194b0b4a071ba429661a4a1949283a072a13240b1b781a271b721a3b0b4a094a0a690b460946071baa1b882a7a194a2b3a0b3a2538153a8b1a5b185b1a0b140b1b7a1b781b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a164a0b3a893815385b140b1a9b0a3b0a1b0b4a0a690b4609460a3b8a094a8548153a5b185b154b1a0b140b18491a091b781b4a0b460946084baa1b440b1b4a0b46040b1b4a0b46040b1b4a0b460a0b3815340b191b061b0b4a0b690b460a3b8a1b5a0b39083a8b240b1b4a0b690b460a3b898b3a5b382b3a0b360b240b1b690b460b720b310a3b8a8b2a0b260b285b140b1b351b251b051) = box21995_12_gram256_run128 :=
  run_from_eq row21995Orientation.signs 32 99 0x906460a2a072a642a2b142b1a0b140b1a271b26194b0b4a071ba429661a4a1949283a072a13240b1b781a271b721a3b0b4a094a0a690b460946071baa1b882a7a194a2b3a0b3a2538153a8b1a5b185b1a0b140b1b7a1b781b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a164a0b3a893815385b140b1a9b0a3b0a1b0b4a0a690b4609460a3b8a094a8548153a5b185b154b1a0b140b18491a091b781b4a0b460946084baa1b440b1b4a0b46040b1b4a0b46040b1b4a0b460a0b3815340b191b061b0b4a0b690b460a3b8a1b5a0b39083a8b240b1b4a0b690b460a3b898b3a5b382b3a0b360b240b1b690b460b720b310a3b8a8b2a0b260b285b140b1b351b251b051 box21995_12_gram256_run0_eq (run_from_eq row21995Orientation.signs 32 67 0x906460a2a072a642a2b142b1a0b140b1a271b26194b0b4a071ba429661a4a1949283a072a13240b1b781a271b721a3b0b4a094a0a690b460946071baa1b882a7a194a2b3a0b3a2538153a8b1a5b185b1a0b140b1b7a1b781b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a164a0b3a893815385b140b1a9b0a3b0a1b0b4a0a690b4609460a3b8a094a8548153a5b185b154b1a0b140b18491a091b781b4a0b460946084baa1b440b1b4a0b46040b1b4a0b46040b1b4a0b460a0b3815340b191b061b0 box21995_12_gram256_run32_eq (run_from_eq row21995Orientation.signs 32 35 0x906460a2a072a642a2b142b1a0b140b1a271b26194b0b4a071ba429661a4a1949283a072a13240b1b781a271b721a3b0b4a094a0a690b460946071baa1b882a7a194a2b3a0b3a2538153a8b1a5b185b1a0b140b1b7a1b781b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a164a0b3a893815385b140b1a9b0a3b0a1b0b4a0a690b460 box21995_12_gram256_run64_eq (run_from_eq row21995Orientation.signs 32 3 0x906460a2a072a642a2b142b1a0b140b1a271b26194b0b4a071ba429661a4a1949283a072a13240b1b781a271b721a3b0b4a094a0a690b460946071baa1b882a7a194a2b3a0b3 box21995_12_gram256_run96_eq (box21995_12_gram256_run128_eq))))

def box21995_12_gram256 : Tree 12 := .close 131 0x906460a2a072a642a2b142b1a0b140b1a271b26194b0b4a071ba429661a4a1949283a072a13240b1b781a271b721a3b0b4a094a0a690b460946071baa1b882a7a194a2b3a0b3a2538153a8b1a5b185b1a0b140b1b7a1b781b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a164a0b3a893815385b140b1a9b0a3b0a1b0b4a0a690b4609460a3b8a094a8548153a5b185b154b1a0b140b18491a091b781b4a0b460946084baa1b440b1b4a0b46040b1b4a0b46040b1b4a0b460a0b3815340b191b061b0b4a0b690b460a3b8a1b5a0b39083a8b240b1b4a0b690b460a3b898b3a5b382b3a0b360b240b1b690b460b720b310a3b8a8b2a0b260b285b140b1b351b251b051
private theorem box21995_12_gram256_checked : box21995_12_gram256.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram255_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram256_run (by decide +kernel)

private def box21995_12_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram255_right.bind (run row21995Orientation.signs 16 0xa3b8a8b240b1b690b460738585b382b360b240b1b690b460b31040b1b251b051))).map Grid.toRows)
private def box21995_12_gram257_run0 : Option (Grid 12) := box21995_12_gram257_run0Rows.map Grid.ofRows
private theorem box21995_12_gram257_run0_eq : (box21995_12_gram255_right.bind (run row21995Orientation.signs 16 0xa3b8a8b240b1b690b460738585b382b360b240b1b690b460b31040b1b251b051)) = box21995_12_gram257_run0 := by decide +kernel

private theorem box21995_12_gram257_run : box21995_12_gram255_right.bind (run row21995Orientation.signs 16 0xa3b8a8b240b1b690b460738585b382b360b240b1b690b460b31040b1b251b051) = box21995_12_gram257_run0 :=
  box21995_12_gram257_run0_eq

private def box21995_12_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram257_run0 0 0 0 5 (200534962027382) false).map Grid.toRows)
private def box21995_12_gram257_left : Option (Grid 12) := box21995_12_gram257_leftRows.map Grid.ofRows
private theorem box21995_12_gram257_left_eq : splitChild? row21995Orientation.signs box21995_12_gram257_run0 0 0 0 5 (200534962027382) false = box21995_12_gram257_left := by decide +kernel

private def box21995_12_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram257_run0 0 0 0 5 (200534962027382) true).map Grid.toRows)
private def box21995_12_gram257_right : Option (Grid 12) := box21995_12_gram257_rightRows.map Grid.ofRows
private theorem box21995_12_gram257_right_eq : splitChild? row21995Orientation.signs box21995_12_gram257_run0 0 0 0 5 (200534962027382) true = box21995_12_gram257_right := by decide +kernel

private def box21995_12_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram257_left.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a194a164815361b2b73274b1a1b091b0b4a0a690b4909460b7207120321074baa087a1b57385a5b385b380b390838053a8b2a0b260b27052b732753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_12_gram258_run0 : Option (Grid 12) := box21995_12_gram258_run0Rows.map Grid.ofRows
private theorem box21995_12_gram258_run0_eq : (box21995_12_gram257_left.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a194a164815361b2b73274b1a1b091b0b4a0a690b4909460b7207120321074baa087a1b57385a5b385b380b390838053a8b2a0b260b27052b732753240b1b351b251b051b460325021505310)) = box21995_12_gram258_run0 := by decide +kernel

private def box21995_12_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram258_run0.bind (run row21995Orientation.signs 9 0xb1a7a18771a4a194a164815361b2b73274b1))).map Grid.toRows)
private def box21995_12_gram258_run32 : Option (Grid 12) := box21995_12_gram258_run32Rows.map Grid.ofRows
private theorem box21995_12_gram258_run32_eq : (box21995_12_gram258_run0.bind (run row21995Orientation.signs 9 0xb1a7a18771a4a194a164815361b2b73274b1)) = box21995_12_gram258_run32 := by decide +kernel

private theorem box21995_12_gram258_run : box21995_12_gram257_left.bind (run row21995Orientation.signs 41 0xb1a7a18771a4a194a164815361b2b73274b1a1b091b0b4a0a690b4909460b7207120321074baa087a1b57385a5b385b380b390838053a8b2a0b260b27052b732753240b1b351b251b051b460325021505310) = box21995_12_gram258_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xb1a7a18771a4a194a164815361b2b73274b1a1b091b0b4a0a690b4909460b7207120321074baa087a1b57385a5b385b380b390838053a8b2a0b260b27052b732753240b1b351b251b051b460325021505310 box21995_12_gram258_run0_eq (box21995_12_gram258_run32_eq)

def box21995_12_gram258 : Tree 12 := .close 41 0xb1a7a18771a4a194a164815361b2b73274b1a1b091b0b4a0a690b4909460b7207120321074baa087a1b57385a5b385b380b390838053a8b2a0b260b27052b732753240b1b351b251b051b460325021505310
private theorem box21995_12_gram258_checked : box21995_12_gram258.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram257_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram258_run (by decide +kernel)

private def box21995_12_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram257_right.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a194a164815361b2b7627652b73274b1a1b091b0b4a0b690a690b4909460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b265b2a0b260b27052b7327532713240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_12_gram259_run0 : Option (Grid 12) := box21995_12_gram259_run0Rows.map Grid.ofRows
private theorem box21995_12_gram259_run0_eq : (box21995_12_gram257_right.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a194a164815361b2b7627652b73274b1a1b091b0b4a0b690a690b4909460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b265b2a0b260b27052b7327532713240b1b351b251b051b460325021505310)) = box21995_12_gram259_run0 := by decide +kernel

private def box21995_12_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram259_run0.bind (run row21995Orientation.signs 15 0xb1a7a18771a4a194a164815361b2b7627652b73274b1a1b091b0b4a0b690))).map Grid.toRows)
private def box21995_12_gram259_run32 : Option (Grid 12) := box21995_12_gram259_run32Rows.map Grid.ofRows
private theorem box21995_12_gram259_run32_eq : (box21995_12_gram259_run0.bind (run row21995Orientation.signs 15 0xb1a7a18771a4a194a164815361b2b7627652b73274b1a1b091b0b4a0b690)) = box21995_12_gram259_run32 := by decide +kernel

private theorem box21995_12_gram259_run : box21995_12_gram257_right.bind (run row21995Orientation.signs 47 0xb1a7a18771a4a194a164815361b2b7627652b73274b1a1b091b0b4a0b690a690b4909460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b265b2a0b260b27052b7327532713240b1b351b251b051b460325021505310) = box21995_12_gram259_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xb1a7a18771a4a194a164815361b2b7627652b73274b1a1b091b0b4a0b690a690b4909460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b265b2a0b260b27052b7327532713240b1b351b251b051b460325021505310 box21995_12_gram259_run0_eq (box21995_12_gram259_run32_eq)

def box21995_12_gram259 : Tree 12 := .close 47 0xb1a7a18771a4a194a164815361b2b7627652b73274b1a1b091b0b4a0b690a690b4909460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b265b2a0b260b27052b7327532713240b1b351b251b051b460325021505310
private theorem box21995_12_gram259_checked : box21995_12_gram259.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram257_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram259_run (by decide +kernel)

def box21995_12_gram257 : Tree 12 := .split 16 0xa3b8a8b240b1b690b460738585b382b360b240b1b690b460b31040b1b251b051 0 5 (200534962027382) box21995_12_gram258 box21995_12_gram259
private theorem box21995_12_gram257_checked : box21995_12_gram257.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram255_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram257_run box21995_12_gram257_left_eq box21995_12_gram257_right_eq box21995_12_gram258_checked box21995_12_gram259_checked

def box21995_12_gram255 : Tree 12 := .split 25 0x8493435143b0b46054b140b1b460946040b1b690b46060b2b690712032109083805360b27032b351b251b051325021505310 1 11 (106833044371280) box21995_12_gram256 box21995_12_gram257
private theorem box21995_12_gram255_checked : box21995_12_gram255.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram254_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram255_run box21995_12_gram255_left_eq box21995_12_gram255_right_eq box21995_12_gram256_checked box21995_12_gram257_checked

private def box21995_12_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram254_right.bind (run row21995Orientation.signs 21 0x40b1b690b490b4609460908360b2b6907120a3b880b390838053a8b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram260_run0 : Option (Grid 12) := box21995_12_gram260_run0Rows.map Grid.ofRows
private theorem box21995_12_gram260_run0_eq : (box21995_12_gram254_right.bind (run row21995Orientation.signs 21 0x40b1b690b490b4609460908360b2b6907120a3b880b390838053a8b27032b351b251b051325021505310)) = box21995_12_gram260_run0 := by decide +kernel

private theorem box21995_12_gram260_run : box21995_12_gram254_right.bind (run row21995Orientation.signs 21 0x40b1b690b490b4609460908360b2b6907120a3b880b390838053a8b27032b351b251b051325021505310) = box21995_12_gram260_run0 :=
  box21995_12_gram260_run0_eq

private def box21995_12_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram260_run0 0 0 1 11 (106833044371280) false).map Grid.toRows)
private def box21995_12_gram260_left : Option (Grid 12) := box21995_12_gram260_leftRows.map Grid.ofRows
private theorem box21995_12_gram260_left_eq : splitChild? row21995Orientation.signs box21995_12_gram260_run0 0 0 1 11 (106833044371280) false = box21995_12_gram260_left := by decide +kernel

private def box21995_12_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram260_run0 0 0 1 11 (106833044371280) true).map Grid.toRows)
private def box21995_12_gram260_right : Option (Grid 12) := box21995_12_gram260_rightRows.map Grid.ofRows
private theorem box21995_12_gram260_right_eq : splitChild? row21995Orientation.signs box21995_12_gram260_run0 0 0 1 11 (106833044371280) true = box21995_12_gram260_right := by decide +kernel

private def box21995_12_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram260_left.bind (run row21995Orientation.signs 32 0xa53232a1a271a531a231a3b0a2b0a53071baa3b8a1b8a18771a4a194a09474b1a891a09194b0b4a0946074baa1b4815340b1b781a1b091b0b4a0b4909460a0b3908360b285b140b1b4a0b690b460b720a3b8a1b598b3a5b3a0b3b2538153a8b2a0b260b285b140b1b351b251b051b490b460))).map Grid.toRows)
private def box21995_12_gram261_run0 : Option (Grid 12) := box21995_12_gram261_run0Rows.map Grid.ofRows
private theorem box21995_12_gram261_run0_eq : (box21995_12_gram260_left.bind (run row21995Orientation.signs 32 0xa53232a1a271a531a231a3b0a2b0a53071baa3b8a1b8a18771a4a194a09474b1a891a09194b0b4a0946074baa1b4815340b1b781a1b091b0b4a0b4909460a0b3908360b285b140b1b4a0b690b460b720a3b8a1b598b3a5b3a0b3b2538153a8b2a0b260b285b140b1b351b251b051b490b460)) = box21995_12_gram261_run0 := by decide +kernel

private def box21995_12_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram261_run0.bind (run row21995Orientation.signs 25 0xa53232a1a271a531a231a3b0a2b0a53071baa3b8a1b8a18771a4a194a09474b1a891a09194b0b4a0946074baa1b4815340b1))).map Grid.toRows)
private def box21995_12_gram261_run32 : Option (Grid 12) := box21995_12_gram261_run32Rows.map Grid.ofRows
private theorem box21995_12_gram261_run32_eq : (box21995_12_gram261_run0.bind (run row21995Orientation.signs 25 0xa53232a1a271a531a231a3b0a2b0a53071baa3b8a1b8a18771a4a194a09474b1a891a09194b0b4a0946074baa1b4815340b1)) = box21995_12_gram261_run32 := by decide +kernel

private theorem box21995_12_gram261_run : box21995_12_gram260_left.bind (run row21995Orientation.signs 57 0xa53232a1a271a531a231a3b0a2b0a53071baa3b8a1b8a18771a4a194a09474b1a891a09194b0b4a0946074baa1b4815340b1b781a1b091b0b4a0b4909460a0b3908360b285b140b1b4a0b690b460b720a3b8a1b598b3a5b3a0b3b2538153a8b2a0b260b285b140b1b351b251b051b490b460) = box21995_12_gram261_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0xa53232a1a271a531a231a3b0a2b0a53071baa3b8a1b8a18771a4a194a09474b1a891a09194b0b4a0946074baa1b4815340b1b781a1b091b0b4a0b4909460a0b3908360b285b140b1b4a0b690b460b720a3b8a1b598b3a5b3a0b3b2538153a8b2a0b260b285b140b1b351b251b051b490b460 box21995_12_gram261_run0_eq (box21995_12_gram261_run32_eq)

def box21995_12_gram261 : Tree 12 := .close 57 0xa53232a1a271a531a231a3b0a2b0a53071baa3b8a1b8a18771a4a194a09474b1a891a09194b0b4a0946074baa1b4815340b1b781a1b091b0b4a0b4909460a0b3908360b285b140b1b4a0b690b460b720a3b8a1b598b3a5b3a0b3b2538153a8b2a0b260b285b140b1b351b251b051b490b460
private theorem box21995_12_gram261_checked : box21995_12_gram261.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram260_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram261_run (by decide +kernel)

private def box21995_12_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram260_right.bind (run row21995Orientation.signs 32 0xa072a0b1a271a231a2b071baa3b8a1b5a194a094a5b3a891a0919460a1b440b191b0b4a0b4909460a0b39083815360b240b1b781b4a0b690b4909460b720a3b8a1b598b3a5b385b3a0b3b2538153a8b2a0b260b285b140b1b351b251b051b490b460))).map Grid.toRows)
private def box21995_12_gram262_run0 : Option (Grid 12) := box21995_12_gram262_run0Rows.map Grid.ofRows
private theorem box21995_12_gram262_run0_eq : (box21995_12_gram260_right.bind (run row21995Orientation.signs 32 0xa072a0b1a271a231a2b071baa3b8a1b5a194a094a5b3a891a0919460a1b440b191b0b4a0b4909460a0b39083815360b240b1b781b4a0b690b4909460b720a3b8a1b598b3a5b385b3a0b3b2538153a8b2a0b260b285b140b1b351b251b051b490b460)) = box21995_12_gram262_run0 := by decide +kernel

private def box21995_12_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram262_run0.bind (run row21995Orientation.signs 17 0xa072a0b1a271a231a2b071baa3b8a1b5a194a094a5b3a891a0919460a1b440b191b0))).map Grid.toRows)
private def box21995_12_gram262_run32 : Option (Grid 12) := box21995_12_gram262_run32Rows.map Grid.ofRows
private theorem box21995_12_gram262_run32_eq : (box21995_12_gram262_run0.bind (run row21995Orientation.signs 17 0xa072a0b1a271a231a2b071baa3b8a1b5a194a094a5b3a891a0919460a1b440b191b0)) = box21995_12_gram262_run32 := by decide +kernel

private theorem box21995_12_gram262_run : box21995_12_gram260_right.bind (run row21995Orientation.signs 49 0xa072a0b1a271a231a2b071baa3b8a1b5a194a094a5b3a891a0919460a1b440b191b0b4a0b4909460a0b39083815360b240b1b781b4a0b690b4909460b720a3b8a1b598b3a5b385b3a0b3b2538153a8b2a0b260b285b140b1b351b251b051b490b460) = box21995_12_gram262_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xa072a0b1a271a231a2b071baa3b8a1b5a194a094a5b3a891a0919460a1b440b191b0b4a0b4909460a0b39083815360b240b1b781b4a0b690b4909460b720a3b8a1b598b3a5b385b3a0b3b2538153a8b2a0b260b285b140b1b351b251b051b490b460 box21995_12_gram262_run0_eq (box21995_12_gram262_run32_eq)

def box21995_12_gram262 : Tree 12 := .close 49 0xa072a0b1a271a231a2b071baa3b8a1b5a194a094a5b3a891a0919460a1b440b191b0b4a0b4909460a0b39083815360b240b1b781b4a0b690b4909460b720a3b8a1b598b3a5b385b3a0b3b2538153a8b2a0b260b285b140b1b351b251b051b490b460
private theorem box21995_12_gram262_checked : box21995_12_gram262.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram260_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram262_run (by decide +kernel)

def box21995_12_gram260 : Tree 12 := .split 21 0x40b1b690b490b4609460908360b2b6907120a3b880b390838053a8b27032b351b251b051325021505310 1 11 (106833044371280) box21995_12_gram261 box21995_12_gram262
private theorem box21995_12_gram260_checked : box21995_12_gram260.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram254_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram260_run box21995_12_gram260_left_eq box21995_12_gram260_right_eq box21995_12_gram261_checked box21995_12_gram262_checked

def box21995_12_gram254 : Tree 12 := .split 7 0xb6909083738598b38053b351b051 0 5 (203220157994468) box21995_12_gram255 box21995_12_gram260
private theorem box21995_12_gram254_checked : box21995_12_gram254.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram253_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram254_run box21995_12_gram254_left_eq box21995_12_gram254_right_eq box21995_12_gram255_checked box21995_12_gram260_checked

private def box21995_12_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram253_right.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
private def box21995_12_gram263_run0 : Option (Grid 12) := box21995_12_gram263_run0Rows.map Grid.ofRows
private theorem box21995_12_gram263_run0_eq : (box21995_12_gram253_right.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_12_gram263_run0 := by decide +kernel

private theorem box21995_12_gram263_run : box21995_12_gram253_right.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_12_gram263_run0 :=
  box21995_12_gram263_run0_eq

private def box21995_12_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram263_run0 0 0 0 5 (203220157994468) false).map Grid.toRows)
private def box21995_12_gram263_left : Option (Grid 12) := box21995_12_gram263_leftRows.map Grid.ofRows
private theorem box21995_12_gram263_left_eq : splitChild? row21995Orientation.signs box21995_12_gram263_run0 0 0 0 5 (203220157994468) false = box21995_12_gram263_left := by decide +kernel

private def box21995_12_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram263_run0 0 0 0 5 (203220157994468) true).map Grid.toRows)
private def box21995_12_gram263_right : Option (Grid 12) := box21995_12_gram263_rightRows.map Grid.ofRows
private theorem box21995_12_gram263_right_eq : splitChild? row21995Orientation.signs box21995_12_gram263_run0 0 0 0 5 (203220157994468) true = box21995_12_gram263_right := by decide +kernel

private def box21995_12_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram263_left.bind (run row21995Orientation.signs 4 0x9083805321505310))).map Grid.toRows)
private def box21995_12_gram264_run0 : Option (Grid 12) := box21995_12_gram264_run0Rows.map Grid.ofRows
private theorem box21995_12_gram264_run0_eq : (box21995_12_gram263_left.bind (run row21995Orientation.signs 4 0x9083805321505310)) = box21995_12_gram264_run0 := by decide +kernel

private theorem box21995_12_gram264_run : box21995_12_gram263_left.bind (run row21995Orientation.signs 4 0x9083805321505310) = box21995_12_gram264_run0 :=
  box21995_12_gram264_run0_eq

private def box21995_12_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram264_run0 0 0 1 11 (112367174225544) false).map Grid.toRows)
private def box21995_12_gram264_left : Option (Grid 12) := box21995_12_gram264_leftRows.map Grid.ofRows
private theorem box21995_12_gram264_left_eq : splitChild? row21995Orientation.signs box21995_12_gram264_run0 0 0 1 11 (112367174225544) false = box21995_12_gram264_left := by decide +kernel

private def box21995_12_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram264_run0 0 0 1 11 (112367174225544) true).map Grid.toRows)
private def box21995_12_gram264_right : Option (Grid 12) := box21995_12_gram264_rightRows.map Grid.ofRows
private theorem box21995_12_gram264_right_eq : splitChild? row21995Orientation.signs box21995_12_gram264_run0 0 0 1 11 (112367174225544) true = box21995_12_gram264_right := by decide +kernel

private def box21995_12_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram264_left.bind (run row21995Orientation.signs 14 0x40b1b46040b1a3b8a8b2b690b460738585b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_12_gram265_run0 : Option (Grid 12) := box21995_12_gram265_run0Rows.map Grid.ofRows
private theorem box21995_12_gram265_run0_eq : (box21995_12_gram264_left.bind (run row21995Orientation.signs 14 0x40b1b46040b1a3b8a8b2b690b460738585b360b2b690b310b251b051)) = box21995_12_gram265_run0 := by decide +kernel

private theorem box21995_12_gram265_run : box21995_12_gram264_left.bind (run row21995Orientation.signs 14 0x40b1b46040b1a3b8a8b2b690b460738585b360b2b690b310b251b051) = box21995_12_gram265_run0 :=
  box21995_12_gram265_run0_eq

private def box21995_12_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram265_run0 0 0 0 5 (200534962027382) false).map Grid.toRows)
private def box21995_12_gram265_left : Option (Grid 12) := box21995_12_gram265_leftRows.map Grid.ofRows
private theorem box21995_12_gram265_left_eq : splitChild? row21995Orientation.signs box21995_12_gram265_run0 0 0 0 5 (200534962027382) false = box21995_12_gram265_left := by decide +kernel

private def box21995_12_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram265_run0 0 0 0 5 (200534962027382) true).map Grid.toRows)
private def box21995_12_gram265_right : Option (Grid 12) := box21995_12_gram265_rightRows.map Grid.ofRows
private theorem box21995_12_gram265_right_eq : splitChild? row21995Orientation.signs box21995_12_gram265_run0 0 0 0 5 (200534962027382) true = box21995_12_gram265_right := by decide +kernel

private def box21995_12_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram265_left.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a194a164815361b2b7627652b732a13274b191b0b4a0b690a690b4909460b7207120321074baa3b8a087738585b3a2b380b390838053a8b265b2a3b2a0b260b2b7327532703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_12_gram266_run0 : Option (Grid 12) := box21995_12_gram266_run0Rows.map Grid.ofRows
private theorem box21995_12_gram266_run0_eq : (box21995_12_gram265_left.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a194a164815361b2b7627652b732a13274b191b0b4a0b690a690b4909460b7207120321074baa3b8a087738585b3a2b380b390838053a8b265b2a3b2a0b260b2b7327532703240b1b351b251b051b460325021505310)) = box21995_12_gram266_run0 := by decide +kernel

private def box21995_12_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram266_run0.bind (run row21995Orientation.signs 14 0xb1a7a18771a4a194a164815361b2b7627652b732a13274b191b0b4a0))).map Grid.toRows)
private def box21995_12_gram266_run32 : Option (Grid 12) := box21995_12_gram266_run32Rows.map Grid.ofRows
private theorem box21995_12_gram266_run32_eq : (box21995_12_gram266_run0.bind (run row21995Orientation.signs 14 0xb1a7a18771a4a194a164815361b2b7627652b732a13274b191b0b4a0)) = box21995_12_gram266_run32 := by decide +kernel

private theorem box21995_12_gram266_run : box21995_12_gram265_left.bind (run row21995Orientation.signs 46 0xb1a7a18771a4a194a164815361b2b7627652b732a13274b191b0b4a0b690a690b4909460b7207120321074baa3b8a087738585b3a2b380b390838053a8b265b2a3b2a0b260b2b7327532703240b1b351b251b051b460325021505310) = box21995_12_gram266_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xb1a7a18771a4a194a164815361b2b7627652b732a13274b191b0b4a0b690a690b4909460b7207120321074baa3b8a087738585b3a2b380b390838053a8b265b2a3b2a0b260b2b7327532703240b1b351b251b051b460325021505310 box21995_12_gram266_run0_eq (box21995_12_gram266_run32_eq)

def box21995_12_gram266 : Tree 12 := .close 46 0xb1a7a18771a4a194a164815361b2b7627652b732a13274b191b0b4a0b690a690b4909460b7207120321074baa3b8a087738585b3a2b380b390838053a8b265b2a3b2a0b260b2b7327532703240b1b351b251b051b460325021505310
private theorem box21995_12_gram266_checked : box21995_12_gram266.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram265_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram266_run (by decide +kernel)

private def box21995_12_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram265_right.bind (run row21995Orientation.signs 32 0xb1a7a187b7a471a4a194a1648153b73274b191b061b0b4a0a690b4909460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b2a0b260b27052b7327532703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_12_gram267_run0 : Option (Grid 12) := box21995_12_gram267_run0Rows.map Grid.ofRows
private theorem box21995_12_gram267_run0_eq : (box21995_12_gram265_right.bind (run row21995Orientation.signs 32 0xb1a7a187b7a471a4a194a1648153b73274b191b061b0b4a0a690b4909460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b2a0b260b27052b7327532703240b1b351b251b051b460325021505310)) = box21995_12_gram267_run0 := by decide +kernel

private def box21995_12_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram267_run0.bind (run row21995Orientation.signs 11 0xb1a7a187b7a471a4a194a1648153b73274b191b061b0))).map Grid.toRows)
private def box21995_12_gram267_run32 : Option (Grid 12) := box21995_12_gram267_run32Rows.map Grid.ofRows
private theorem box21995_12_gram267_run32_eq : (box21995_12_gram267_run0.bind (run row21995Orientation.signs 11 0xb1a7a187b7a471a4a194a1648153b73274b191b061b0)) = box21995_12_gram267_run32 := by decide +kernel

private theorem box21995_12_gram267_run : box21995_12_gram265_right.bind (run row21995Orientation.signs 43 0xb1a7a187b7a471a4a194a1648153b73274b191b061b0b4a0a690b4909460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b2a0b260b27052b7327532703240b1b351b251b051b460325021505310) = box21995_12_gram267_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xb1a7a187b7a471a4a194a1648153b73274b191b061b0b4a0a690b4909460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b2a0b260b27052b7327532703240b1b351b251b051b460325021505310 box21995_12_gram267_run0_eq (box21995_12_gram267_run32_eq)

def box21995_12_gram267 : Tree 12 := .close 43 0xb1a7a187b7a471a4a194a1648153b73274b191b061b0b4a0a690b4909460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b2a0b260b27052b7327532703240b1b351b251b051b460325021505310
private theorem box21995_12_gram267_checked : box21995_12_gram267.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram265_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram267_run (by decide +kernel)

def box21995_12_gram265 : Tree 12 := .split 14 0x40b1b46040b1a3b8a8b2b690b460738585b360b2b690b310b251b051 0 5 (200534962027382) box21995_12_gram266 box21995_12_gram267
private theorem box21995_12_gram265_checked : box21995_12_gram265.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram264_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram265_run box21995_12_gram265_left_eq box21995_12_gram265_right_eq box21995_12_gram266_checked box21995_12_gram267_checked

private def box21995_12_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram264_right.bind (run row21995Orientation.signs 20 0x40b1b46040b1b690b46060b240b1b690b46060b240b1b690b460738585b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_12_gram268_run0 : Option (Grid 12) := box21995_12_gram268_run0Rows.map Grid.ofRows
private theorem box21995_12_gram268_run0_eq : (box21995_12_gram264_right.bind (run row21995Orientation.signs 20 0x40b1b46040b1b690b46060b240b1b690b46060b240b1b690b460738585b360b2b690b310b251b051)) = box21995_12_gram268_run0 := by decide +kernel

private theorem box21995_12_gram268_run : box21995_12_gram264_right.bind (run row21995Orientation.signs 20 0x40b1b46040b1b690b46060b240b1b690b46060b240b1b690b460738585b360b2b690b310b251b051) = box21995_12_gram268_run0 :=
  box21995_12_gram268_run0_eq

private def box21995_12_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram268_run0 0 0 0 5 (200534962027382) false).map Grid.toRows)
private def box21995_12_gram268_left : Option (Grid 12) := box21995_12_gram268_leftRows.map Grid.ofRows
private theorem box21995_12_gram268_left_eq : splitChild? row21995Orientation.signs box21995_12_gram268_run0 0 0 0 5 (200534962027382) false = box21995_12_gram268_left := by decide +kernel

private def box21995_12_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram268_run0 0 0 0 5 (200534962027382) true).map Grid.toRows)
private def box21995_12_gram268_right : Option (Grid 12) := box21995_12_gram268_rightRows.map Grid.ofRows
private theorem box21995_12_gram268_right_eq : splitChild? row21995Orientation.signs box21995_12_gram268_run0 0 0 0 5 (200534962027382) true = box21995_12_gram268_right := by decide +kernel

private def box21995_12_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram268_left.bind (run row21995Orientation.signs 32 0x91a797a4a1947194a164749197819741a6b091b061b0b6909460712074ba97b8a08798b3908381538053a8b260b2b7327132703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_12_gram269_run0 : Option (Grid 12) := box21995_12_gram269_run0Rows.map Grid.ofRows
private theorem box21995_12_gram269_run0_eq : (box21995_12_gram268_left.bind (run row21995Orientation.signs 32 0x91a797a4a1947194a164749197819741a6b091b061b0b6909460712074ba97b8a08798b3908381538053a8b260b2b7327132703240b1b351b251b051b460325021505310)) = box21995_12_gram269_run0 := by decide +kernel

private def box21995_12_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram269_run0.bind (run row21995Orientation.signs 2 0x91a797a4))).map Grid.toRows)
private def box21995_12_gram269_run32 : Option (Grid 12) := box21995_12_gram269_run32Rows.map Grid.ofRows
private theorem box21995_12_gram269_run32_eq : (box21995_12_gram269_run0.bind (run row21995Orientation.signs 2 0x91a797a4)) = box21995_12_gram269_run32 := by decide +kernel

private theorem box21995_12_gram269_run : box21995_12_gram268_left.bind (run row21995Orientation.signs 34 0x91a797a4a1947194a164749197819741a6b091b061b0b6909460712074ba97b8a08798b3908381538053a8b260b2b7327132703240b1b351b251b051b460325021505310) = box21995_12_gram269_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0x91a797a4a1947194a164749197819741a6b091b061b0b6909460712074ba97b8a08798b3908381538053a8b260b2b7327132703240b1b351b251b051b460325021505310 box21995_12_gram269_run0_eq (box21995_12_gram269_run32_eq)

def box21995_12_gram269 : Tree 12 := .close 34 0x91a797a4a1947194a164749197819741a6b091b061b0b6909460712074ba97b8a08798b3908381538053a8b260b2b7327132703240b1b351b251b051b460325021505310
private theorem box21995_12_gram269_checked : box21995_12_gram269.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram268_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram269_run (by decide +kernel)

private def box21995_12_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram268_right.bind (run row21995Orientation.signs 32 0xb1a7a187a1947194a1648153b73291b061b0a6909460b7207120321074ba97b8a087738598b385b380b390838053a8b260b2b7627052b73275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram270_run0 : Option (Grid 12) := box21995_12_gram270_run0Rows.map Grid.ofRows
private theorem box21995_12_gram270_run0_eq : (box21995_12_gram268_right.bind (run row21995Orientation.signs 32 0xb1a7a187a1947194a1648153b73291b061b0a6909460b7207120321074ba97b8a087738598b385b380b390838053a8b260b2b7627052b73275327032b351b251b051325021505310)) = box21995_12_gram270_run0 := by decide +kernel

private def box21995_12_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram270_run0.bind (run row21995Orientation.signs 4 0xb1a7a187a1947194))).map Grid.toRows)
private def box21995_12_gram270_run32 : Option (Grid 12) := box21995_12_gram270_run32Rows.map Grid.ofRows
private theorem box21995_12_gram270_run32_eq : (box21995_12_gram270_run0.bind (run row21995Orientation.signs 4 0xb1a7a187a1947194)) = box21995_12_gram270_run32 := by decide +kernel

private theorem box21995_12_gram270_run : box21995_12_gram268_right.bind (run row21995Orientation.signs 36 0xb1a7a187a1947194a1648153b73291b061b0a6909460b7207120321074ba97b8a087738598b385b380b390838053a8b260b2b7627052b73275327032b351b251b051325021505310) = box21995_12_gram270_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xb1a7a187a1947194a1648153b73291b061b0a6909460b7207120321074ba97b8a087738598b385b380b390838053a8b260b2b7627052b73275327032b351b251b051325021505310 box21995_12_gram270_run0_eq (box21995_12_gram270_run32_eq)

def box21995_12_gram270 : Tree 12 := .close 36 0xb1a7a187a1947194a1648153b73291b061b0a6909460b7207120321074ba97b8a087738598b385b380b390838053a8b260b2b7627052b73275327032b351b251b051325021505310
private theorem box21995_12_gram270_checked : box21995_12_gram270.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram268_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram270_run (by decide +kernel)

def box21995_12_gram268 : Tree 12 := .split 20 0x40b1b46040b1b690b46060b240b1b690b46060b240b1b690b460738585b360b2b690b310b251b051 0 5 (200534962027382) box21995_12_gram269 box21995_12_gram270
private theorem box21995_12_gram268_checked : box21995_12_gram268.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram264_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram268_run box21995_12_gram268_left_eq box21995_12_gram268_right_eq box21995_12_gram269_checked box21995_12_gram270_checked

def box21995_12_gram264 : Tree 12 := .split 4 0x9083805321505310 1 11 (112367174225544) box21995_12_gram265 box21995_12_gram268
private theorem box21995_12_gram264_checked : box21995_12_gram264.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram263_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram264_run box21995_12_gram264_left_eq box21995_12_gram264_right_eq box21995_12_gram265_checked box21995_12_gram268_checked

private def box21995_12_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram263_right.bind (run row21995Orientation.signs 27 0x71328493435154b143b0b690b4609460908360b2b69071203210a3b8738580b39083b2538053a8b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram271_run0 : Option (Grid 12) := box21995_12_gram271_run0Rows.map Grid.ofRows
private theorem box21995_12_gram271_run0_eq : (box21995_12_gram263_right.bind (run row21995Orientation.signs 27 0x71328493435154b143b0b690b4609460908360b2b69071203210a3b8738580b39083b2538053a8b27032b351b251b051325021505310)) = box21995_12_gram271_run0 := by decide +kernel

private theorem box21995_12_gram271_run : box21995_12_gram263_right.bind (run row21995Orientation.signs 27 0x71328493435154b143b0b690b4609460908360b2b69071203210a3b8738580b39083b2538053a8b27032b351b251b051325021505310) = box21995_12_gram271_run0 :=
  box21995_12_gram271_run0_eq

private def box21995_12_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram271_run0 0 0 1 11 (112367174225544) false).map Grid.toRows)
private def box21995_12_gram271_left : Option (Grid 12) := box21995_12_gram271_leftRows.map Grid.ofRows
private theorem box21995_12_gram271_left_eq : splitChild? row21995Orientation.signs box21995_12_gram271_run0 0 0 1 11 (112367174225544) false = box21995_12_gram271_left := by decide +kernel

private def box21995_12_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram271_run0 0 0 1 11 (112367174225544) true).map Grid.toRows)
private def box21995_12_gram271_right : Option (Grid 12) := box21995_12_gram271_rightRows.map Grid.ofRows
private theorem box21995_12_gram271_right_eq : splitChild? row21995Orientation.signs box21995_12_gram271_run0 0 0 1 11 (112367174225544) true = box21995_12_gram271_right := by decide +kernel

private def box21995_12_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram271_left.bind (run row21995Orientation.signs 32 0xa271a231712071baa3b8a18771a470a4a194b7a3a13274b1a2b1a8b0a3b0a1b0b4a094a0b460946074baa3b8a094a854a5b154b1a0b140b18491a091b4a0b460946084baa1b5a164a5b3a2b3a0b3815360b2b73240b191b061b0b4a0b690a690b460b720a3b8738585b3a0b3b253a8b2a0b260b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_12_gram272_run0 : Option (Grid 12) := box21995_12_gram272_run0Rows.map Grid.ofRows
private theorem box21995_12_gram272_run0_eq : (box21995_12_gram271_left.bind (run row21995Orientation.signs 32 0xa271a231712071baa3b8a18771a470a4a194b7a3a13274b1a2b1a8b0a3b0a1b0b4a094a0b460946074baa3b8a094a854a5b154b1a0b140b18491a091b4a0b460946084baa1b5a164a5b3a2b3a0b3815360b2b73240b191b061b0b4a0b690a690b460b720a3b8738585b3a0b3b253a8b2a0b260b240b1b351b251b051b460)) = box21995_12_gram272_run0 := by decide +kernel

private def box21995_12_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram272_run0.bind (run row21995Orientation.signs 31 0xa271a231712071baa3b8a18771a470a4a194b7a3a13274b1a2b1a8b0a3b0a1b0b4a094a0b460946074baa3b8a094a854a5b154b1a0b140b18491a091b4a0))).map Grid.toRows)
private def box21995_12_gram272_run32 : Option (Grid 12) := box21995_12_gram272_run32Rows.map Grid.ofRows
private theorem box21995_12_gram272_run32_eq : (box21995_12_gram272_run0.bind (run row21995Orientation.signs 31 0xa271a231712071baa3b8a18771a470a4a194b7a3a13274b1a2b1a8b0a3b0a1b0b4a094a0b460946074baa3b8a094a854a5b154b1a0b140b18491a091b4a0)) = box21995_12_gram272_run32 := by decide +kernel

private theorem box21995_12_gram272_run : box21995_12_gram271_left.bind (run row21995Orientation.signs 63 0xa271a231712071baa3b8a18771a470a4a194b7a3a13274b1a2b1a8b0a3b0a1b0b4a094a0b460946074baa3b8a094a854a5b154b1a0b140b18491a091b4a0b460946084baa1b5a164a5b3a2b3a0b3815360b2b73240b191b061b0b4a0b690a690b460b720a3b8738585b3a0b3b253a8b2a0b260b240b1b351b251b051b460) = box21995_12_gram272_run32 :=
  run_from_eq row21995Orientation.signs 32 31 0xa271a231712071baa3b8a18771a470a4a194b7a3a13274b1a2b1a8b0a3b0a1b0b4a094a0b460946074baa3b8a094a854a5b154b1a0b140b18491a091b4a0b460946084baa1b5a164a5b3a2b3a0b3815360b2b73240b191b061b0b4a0b690a690b460b720a3b8738585b3a0b3b253a8b2a0b260b240b1b351b251b051b460 box21995_12_gram272_run0_eq (box21995_12_gram272_run32_eq)

def box21995_12_gram272 : Tree 12 := .close 63 0xa271a231712071baa3b8a18771a470a4a194b7a3a13274b1a2b1a8b0a3b0a1b0b4a094a0b460946074baa3b8a094a854a5b154b1a0b140b18491a091b4a0b460946084baa1b5a164a5b3a2b3a0b3815360b2b73240b191b061b0b4a0b690a690b460b720a3b8738585b3a0b3b253a8b2a0b260b240b1b351b251b051b460
private theorem box21995_12_gram272_checked : box21995_12_gram272.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram271_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram272_run (by decide +kernel)

private def box21995_12_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram271_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b8a18771a4a194a854a5b184b154b1849174919781b4a0b460946084ba74baa1b5a164a5b3a2b3a0b340b161b0b4a0b690a690b460a3b8a0b38153a8b2a0b260b2b73240b191b0b690b460b72097b8a3b8738585b382b3b753b253a8b260b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_12_gram273_run0 : Option (Grid 12) := box21995_12_gram273_run0Rows.map Grid.ofRows
private theorem box21995_12_gram273_run0_eq : (box21995_12_gram271_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b8a18771a4a194a854a5b184b154b1849174919781b4a0b460946084ba74baa1b5a164a5b3a2b3a0b340b161b0b4a0b690a690b460a3b8a0b38153a8b2a0b260b2b73240b191b0b690b460b72097b8a3b8738585b382b3b753b253a8b260b240b1b351b251b051b460)) = box21995_12_gram273_run0 := by decide +kernel

private def box21995_12_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram273_run0.bind (run row21995Orientation.signs 25 0xa271a23171baa3b8a1b8a18771a4a194a854a5b184b154b1849174919781b4a0b460946084ba74baa1b5a164a5b3a2b3a0b3))).map Grid.toRows)
private def box21995_12_gram273_run32 : Option (Grid 12) := box21995_12_gram273_run32Rows.map Grid.ofRows
private theorem box21995_12_gram273_run32_eq : (box21995_12_gram273_run0.bind (run row21995Orientation.signs 25 0xa271a23171baa3b8a1b8a18771a4a194a854a5b184b154b1849174919781b4a0b460946084ba74baa1b5a164a5b3a2b3a0b3)) = box21995_12_gram273_run32 := by decide +kernel

private theorem box21995_12_gram273_run : box21995_12_gram271_right.bind (run row21995Orientation.signs 57 0xa271a23171baa3b8a1b8a18771a4a194a854a5b184b154b1849174919781b4a0b460946084ba74baa1b5a164a5b3a2b3a0b340b161b0b4a0b690a690b460a3b8a0b38153a8b2a0b260b2b73240b191b0b690b460b72097b8a3b8738585b382b3b753b253a8b260b240b1b351b251b051b460) = box21995_12_gram273_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0xa271a23171baa3b8a1b8a18771a4a194a854a5b184b154b1849174919781b4a0b460946084ba74baa1b5a164a5b3a2b3a0b340b161b0b4a0b690a690b460a3b8a0b38153a8b2a0b260b2b73240b191b0b690b460b72097b8a3b8738585b382b3b753b253a8b260b240b1b351b251b051b460 box21995_12_gram273_run0_eq (box21995_12_gram273_run32_eq)

def box21995_12_gram273 : Tree 12 := .close 57 0xa271a23171baa3b8a1b8a18771a4a194a854a5b184b154b1849174919781b4a0b460946084ba74baa1b5a164a5b3a2b3a0b340b161b0b4a0b690a690b460a3b8a0b38153a8b2a0b260b2b73240b191b0b690b460b72097b8a3b8738585b382b3b753b253a8b260b240b1b351b251b051b460
private theorem box21995_12_gram273_checked : box21995_12_gram273.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram271_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram273_run (by decide +kernel)

def box21995_12_gram271 : Tree 12 := .split 27 0x71328493435154b143b0b690b4609460908360b2b69071203210a3b8738580b39083b2538053a8b27032b351b251b051325021505310 1 11 (112367174225544) box21995_12_gram272 box21995_12_gram273
private theorem box21995_12_gram271_checked : box21995_12_gram271.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram263_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram271_run box21995_12_gram271_left_eq box21995_12_gram271_right_eq box21995_12_gram272_checked box21995_12_gram273_checked

def box21995_12_gram263 : Tree 12 := .split 2 0x98b3b351 0 5 (203220157994468) box21995_12_gram264 box21995_12_gram271
private theorem box21995_12_gram263_checked : box21995_12_gram263.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram253_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram263_run box21995_12_gram263_left_eq box21995_12_gram263_right_eq box21995_12_gram264_checked box21995_12_gram271_checked

def box21995_12_gram253 : Tree 12 := .split 1 0x5310 1 11 (109600109298412) box21995_12_gram254 box21995_12_gram263
theorem box21995_12_gram253_checked : box21995_12_gram253.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram221_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram253_run box21995_12_gram253_left_eq box21995_12_gram253_right_eq box21995_12_gram254_checked box21995_12_gram263_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
