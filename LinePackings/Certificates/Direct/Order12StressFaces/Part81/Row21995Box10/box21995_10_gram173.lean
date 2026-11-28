module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

/-! # Gram checks for row 21995 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_10_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram157_right.bind (run row21995Orientation.signs 3 0x738580535310))).map Grid.toRows)
private def box21995_10_gram173_run0 : Option (Grid 12) := box21995_10_gram173_run0Rows.map Grid.ofRows
private theorem box21995_10_gram173_run0_eq : (box21995_10_gram157_right.bind (run row21995Orientation.signs 3 0x738580535310)) = box21995_10_gram173_run0 := by decide +kernel

private theorem box21995_10_gram173_run : box21995_10_gram157_right.bind (run row21995Orientation.signs 3 0x738580535310) = box21995_10_gram173_run0 :=
  box21995_10_gram173_run0_eq

private def box21995_10_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram173_run0 0 0 1 11 (109305216437151) false).map Grid.toRows)
private def box21995_10_gram173_left : Option (Grid 12) := box21995_10_gram173_leftRows.map Grid.ofRows
private theorem box21995_10_gram173_left_eq : splitChild? row21995Orientation.signs box21995_10_gram173_run0 0 0 1 11 (109305216437151) false = box21995_10_gram173_left := by decide +kernel

private def box21995_10_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram173_run0 0 0 1 11 (109305216437151) true).map Grid.toRows)
private def box21995_10_gram173_right : Option (Grid 12) := box21995_10_gram173_rightRows.map Grid.ofRows
private theorem box21995_10_gram173_right_eq : splitChild? row21995Orientation.signs box21995_10_gram173_run0 0 0 1 11 (109305216437151) true = box21995_10_gram173_right := by decide +kernel

private def box21995_10_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram173_left.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
private def box21995_10_gram174_run0 : Option (Grid 12) := box21995_10_gram174_run0Rows.map Grid.ofRows
private theorem box21995_10_gram174_run0_eq : (box21995_10_gram173_left.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_10_gram174_run0 := by decide +kernel

private theorem box21995_10_gram174_run : box21995_10_gram173_left.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_10_gram174_run0 :=
  box21995_10_gram174_run0_eq

private def box21995_10_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram174_run0 0 0 0 5 (202479848235281) false).map Grid.toRows)
private def box21995_10_gram174_left : Option (Grid 12) := box21995_10_gram174_leftRows.map Grid.ofRows
private theorem box21995_10_gram174_left_eq : splitChild? row21995Orientation.signs box21995_10_gram174_run0 0 0 0 5 (202479848235281) false = box21995_10_gram174_left := by decide +kernel

private def box21995_10_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram174_run0 0 0 0 5 (202479848235281) true).map Grid.toRows)
private def box21995_10_gram174_right : Option (Grid 12) := box21995_10_gram174_rightRows.map Grid.ofRows
private theorem box21995_10_gram174_right_eq : splitChild? row21995Orientation.signs box21995_10_gram174_run0 0 0 0 5 (202479848235281) true = box21995_10_gram174_right := by decide +kernel

private def box21995_10_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram174_left.bind (run row21995Orientation.signs 18 0x40b1b690b46060b2b69071203210a3b890838053a8b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram175_run0 : Option (Grid 12) := box21995_10_gram175_run0Rows.map Grid.ofRows
private theorem box21995_10_gram175_run0_eq : (box21995_10_gram174_left.bind (run row21995Orientation.signs 18 0x40b1b690b46060b2b69071203210a3b890838053a8b27032b351b251b051325021505310)) = box21995_10_gram175_run0 := by decide +kernel

private theorem box21995_10_gram175_run : box21995_10_gram174_left.bind (run row21995Orientation.signs 18 0x40b1b690b46060b2b69071203210a3b890838053a8b27032b351b251b051325021505310) = box21995_10_gram175_run0 :=
  box21995_10_gram175_run0_eq

private def box21995_10_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram175_run0 0 0 1 11 (106475233184721) false).map Grid.toRows)
private def box21995_10_gram175_left : Option (Grid 12) := box21995_10_gram175_leftRows.map Grid.ofRows
private theorem box21995_10_gram175_left_eq : splitChild? row21995Orientation.signs box21995_10_gram175_run0 0 0 1 11 (106475233184721) false = box21995_10_gram175_left := by decide +kernel

private def box21995_10_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram175_run0 0 0 1 11 (106475233184721) true).map Grid.toRows)
private def box21995_10_gram175_right : Option (Grid 12) := box21995_10_gram175_rightRows.map Grid.ofRows
private theorem box21995_10_gram175_right_eq : splitChild? row21995Orientation.signs box21995_10_gram175_run0 0 0 1 11 (106475233184721) true = box21995_10_gram175_right := by decide +kernel

private def box21995_10_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram175_left.bind (run row21995Orientation.signs 32 0x90a4a072a2b140b1a271a1b0b4a0b460946071baa194a164a2b3a0b361b240b1a091a6b091b0b4a0b690b4609460a3b8a1b5a164a5b3a0b39083a8b2b73240b1a09191b0b4a0b690a690b460a3b8a1b57385a16498b3a5b385b382b3a0b39083a8b261b260b240b1a6b0b690b460b720b310a3b898b382b3a0b3a8b2a0b260b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_10_gram176_run0 : Option (Grid 12) := box21995_10_gram176_run0Rows.map Grid.ofRows
private theorem box21995_10_gram176_run0_eq : (box21995_10_gram175_left.bind (run row21995Orientation.signs 32 0x90a4a072a2b140b1a271a1b0b4a0b460946071baa194a164a2b3a0b361b240b1a091a6b091b0b4a0b690b4609460a3b8a1b5a164a5b3a0b39083a8b2b73240b1a09191b0b4a0b690a690b460a3b8a1b57385a16498b3a5b385b382b3a0b39083a8b261b260b240b1a6b0b690b460b720b310a3b898b382b3a0b3a8b2a0b260b240b1b351b251b051b460)) = box21995_10_gram176_run0 := by decide +kernel

private def box21995_10_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram176_run0.bind (run row21995Orientation.signs 32 0x90a4a072a2b140b1a271a1b0b4a0b460946071baa194a164a2b3a0b361b240b1a091a6b091b0b4a0b690b4609460a3b8a1b5a164a5b3a0b39083a8b2b73240b1a09191b0b4a0b690a690))).map Grid.toRows)
private def box21995_10_gram176_run32 : Option (Grid 12) := box21995_10_gram176_run32Rows.map Grid.ofRows
private theorem box21995_10_gram176_run32_eq : (box21995_10_gram176_run0.bind (run row21995Orientation.signs 32 0x90a4a072a2b140b1a271a1b0b4a0b460946071baa194a164a2b3a0b361b240b1a091a6b091b0b4a0b690b4609460a3b8a1b5a164a5b3a0b39083a8b2b73240b1a09191b0b4a0b690a690)) = box21995_10_gram176_run32 := by decide +kernel

private def box21995_10_gram176_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram176_run32.bind (run row21995Orientation.signs 5 0x90a4a072a2b140b1a271))).map Grid.toRows)
private def box21995_10_gram176_run64 : Option (Grid 12) := box21995_10_gram176_run64Rows.map Grid.ofRows
private theorem box21995_10_gram176_run64_eq : (box21995_10_gram176_run32.bind (run row21995Orientation.signs 5 0x90a4a072a2b140b1a271)) = box21995_10_gram176_run64 := by decide +kernel

private theorem box21995_10_gram176_run : box21995_10_gram175_left.bind (run row21995Orientation.signs 69 0x90a4a072a2b140b1a271a1b0b4a0b460946071baa194a164a2b3a0b361b240b1a091a6b091b0b4a0b690b4609460a3b8a1b5a164a5b3a0b39083a8b2b73240b1a09191b0b4a0b690a690b460a3b8a1b57385a16498b3a5b385b382b3a0b39083a8b261b260b240b1a6b0b690b460b720b310a3b898b382b3a0b3a8b2a0b260b240b1b351b251b051b460) = box21995_10_gram176_run64 :=
  run_from_eq row21995Orientation.signs 32 37 0x90a4a072a2b140b1a271a1b0b4a0b460946071baa194a164a2b3a0b361b240b1a091a6b091b0b4a0b690b4609460a3b8a1b5a164a5b3a0b39083a8b2b73240b1a09191b0b4a0b690a690b460a3b8a1b57385a16498b3a5b385b382b3a0b39083a8b261b260b240b1a6b0b690b460b720b310a3b898b382b3a0b3a8b2a0b260b240b1b351b251b051b460 box21995_10_gram176_run0_eq (run_from_eq row21995Orientation.signs 32 5 0x90a4a072a2b140b1a271a1b0b4a0b460946071baa194a164a2b3a0b361b240b1a091a6b091b0b4a0b690b4609460a3b8a1b5a164a5b3a0b39083a8b2b73240b1a09191b0b4a0b690a690 box21995_10_gram176_run32_eq (box21995_10_gram176_run64_eq))

def box21995_10_gram176 : Tree 12 := .close 69 0x90a4a072a2b140b1a271a1b0b4a0b460946071baa194a164a2b3a0b361b240b1a091a6b091b0b4a0b690b4609460a3b8a1b5a164a5b3a0b39083a8b2b73240b1a09191b0b4a0b690a690b460a3b8a1b57385a16498b3a5b385b382b3a0b39083a8b261b260b240b1a6b0b690b460b720b310a3b898b382b3a0b3a8b2a0b260b240b1b351b251b051b460
private theorem box21995_10_gram176_checked : box21995_10_gram176.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram175_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram176_run (by decide +kernel)

private def box21995_10_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram175_right.bind (run row21995Orientation.signs 32 0xa532a5b132a1a271a23171baa3b8a18771a4a164a893a3b0a1b0a69074baa094a2b3a0b361b274b1a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a0b390838153a8b261b2b73240b1a6b0b460a3b8738598b385b382b3a0b3a8b260b2b690b720b310a3b882b3a0b260b240b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram177_run0 : Option (Grid 12) := box21995_10_gram177_run0Rows.map Grid.ofRows
private theorem box21995_10_gram177_run0_eq : (box21995_10_gram175_right.bind (run row21995Orientation.signs 32 0xa532a5b132a1a271a23171baa3b8a18771a4a164a893a3b0a1b0a69074baa094a2b3a0b361b274b1a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a0b390838153a8b261b2b73240b1a6b0b460a3b8738598b385b382b3a0b3a8b260b2b690b720b310a3b882b3a0b260b240b1b351b251b051)) = box21995_10_gram177_run0 := by decide +kernel

private def box21995_10_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram177_run0.bind (run row21995Orientation.signs 28 0xa532a5b132a1a271a23171baa3b8a18771a4a164a893a3b0a1b0a69074baa094a2b3a0b361b274b1a0b140b1a09191b0b4a0b690b4609460))).map Grid.toRows)
private def box21995_10_gram177_run32 : Option (Grid 12) := box21995_10_gram177_run32Rows.map Grid.ofRows
private theorem box21995_10_gram177_run32_eq : (box21995_10_gram177_run0.bind (run row21995Orientation.signs 28 0xa532a5b132a1a271a23171baa3b8a18771a4a164a893a3b0a1b0a69074baa094a2b3a0b361b274b1a0b140b1a09191b0b4a0b690b4609460)) = box21995_10_gram177_run32 := by decide +kernel

private theorem box21995_10_gram177_run : box21995_10_gram175_right.bind (run row21995Orientation.signs 60 0xa532a5b132a1a271a23171baa3b8a18771a4a164a893a3b0a1b0a69074baa094a2b3a0b361b274b1a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a0b390838153a8b261b2b73240b1a6b0b460a3b8738598b385b382b3a0b3a8b260b2b690b720b310a3b882b3a0b260b240b1b351b251b051) = box21995_10_gram177_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0xa532a5b132a1a271a23171baa3b8a18771a4a164a893a3b0a1b0a69074baa094a2b3a0b361b274b1a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a0b390838153a8b261b2b73240b1a6b0b460a3b8738598b385b382b3a0b3a8b260b2b690b720b310a3b882b3a0b260b240b1b351b251b051 box21995_10_gram177_run0_eq (box21995_10_gram177_run32_eq)

def box21995_10_gram177 : Tree 12 := .close 60 0xa532a5b132a1a271a23171baa3b8a18771a4a164a893a3b0a1b0a69074baa094a2b3a0b361b274b1a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a0b390838153a8b261b2b73240b1a6b0b460a3b8738598b385b382b3a0b3a8b260b2b690b720b310a3b882b3a0b260b240b1b351b251b051
private theorem box21995_10_gram177_checked : box21995_10_gram177.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram175_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram177_run (by decide +kernel)

def box21995_10_gram175 : Tree 12 := .split 18 0x40b1b690b46060b2b69071203210a3b890838053a8b27032b351b251b051325021505310 1 11 (106475233184721) box21995_10_gram176 box21995_10_gram177
private theorem box21995_10_gram175_checked : box21995_10_gram175.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram174_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram175_run box21995_10_gram175_left_eq box21995_10_gram175_right_eq box21995_10_gram176_checked box21995_10_gram177_checked

private def box21995_10_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram174_right.bind (run row21995Orientation.signs 32 0x40919460a3b88253a8b2753285b14091946073858493409143b091b0b690a690b4609460a0b3908382538153a0b260b2753240b1b690b490946071203210a3b898b385b380b39083b2538053a8b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram178_run0 : Option (Grid 12) := box21995_10_gram178_run0Rows.map Grid.ofRows
private theorem box21995_10_gram178_run0_eq : (box21995_10_gram174_right.bind (run row21995Orientation.signs 32 0x40919460a3b88253a8b2753285b14091946073858493409143b091b0b690a690b4609460a0b3908382538153a0b260b2753240b1b690b490946071203210a3b898b385b380b39083b2538053a8b2b351b251b051325021505310)) = box21995_10_gram178_run0 := by decide +kernel

private def box21995_10_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram178_run0.bind (run row21995Orientation.signs 13 0x40919460a3b88253a8b2753285b14091946073858493409143b0))).map Grid.toRows)
private def box21995_10_gram178_run32 : Option (Grid 12) := box21995_10_gram178_run32Rows.map Grid.ofRows
private theorem box21995_10_gram178_run32_eq : (box21995_10_gram178_run0.bind (run row21995Orientation.signs 13 0x40919460a3b88253a8b2753285b14091946073858493409143b0)) = box21995_10_gram178_run32 := by decide +kernel

private theorem box21995_10_gram178_run : box21995_10_gram174_right.bind (run row21995Orientation.signs 45 0x40919460a3b88253a8b2753285b14091946073858493409143b091b0b690a690b4609460a0b3908382538153a0b260b2753240b1b690b490946071203210a3b898b385b380b39083b2538053a8b2b351b251b051325021505310) = box21995_10_gram178_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0x40919460a3b88253a8b2753285b14091946073858493409143b091b0b690a690b4609460a0b3908382538153a0b260b2753240b1b690b490946071203210a3b898b385b380b39083b2538053a8b2b351b251b051325021505310 box21995_10_gram178_run0_eq (box21995_10_gram178_run32_eq)

private def box21995_10_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram178_run32 0 0 1 11 (106475233184721) false).map Grid.toRows)
private def box21995_10_gram178_left : Option (Grid 12) := box21995_10_gram178_leftRows.map Grid.ofRows
private theorem box21995_10_gram178_left_eq : splitChild? row21995Orientation.signs box21995_10_gram178_run32 0 0 1 11 (106475233184721) false = box21995_10_gram178_left := by decide +kernel

private def box21995_10_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram178_run32 0 0 1 11 (106475233184721) true).map Grid.toRows)
private def box21995_10_gram178_right : Option (Grid 12) := box21995_10_gram178_rightRows.map Grid.ofRows
private theorem box21995_10_gram178_right_eq : splitChild? row21995Orientation.signs box21995_10_gram178_run32 0 0 1 11 (106475233184721) true = box21995_10_gram178_right := by decide +kernel

private def box21995_10_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram178_left.bind (run row21995Orientation.signs 32 0x41baa1b881a771a4a194a164a854815385b174b154b1849194b0a1b091b0b4a0a690b490946084ba74baa0b39083815360b2b7627652b7327132a5b140b1a09191b0b4a0b690b460a3b8a1b57385a16498b3a5b385b3a0b3b253a8b265b261b260b240b1b351b251b051b490b460))).map Grid.toRows)
private def box21995_10_gram179_run0 : Option (Grid 12) := box21995_10_gram179_run0Rows.map Grid.ofRows
private theorem box21995_10_gram179_run0_eq : (box21995_10_gram178_left.bind (run row21995Orientation.signs 32 0x41baa1b881a771a4a194a164a854815385b174b154b1849194b0a1b091b0b4a0a690b490946084ba74baa0b39083815360b2b7627652b7327132a5b140b1a09191b0b4a0b690b460a3b8a1b57385a16498b3a5b385b3a0b3b253a8b265b261b260b240b1b351b251b051b490b460)) = box21995_10_gram179_run0 := by decide +kernel

private def box21995_10_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram179_run0.bind (run row21995Orientation.signs 23 0x41baa1b881a771a4a194a164a854815385b174b154b1849194b0a1b091b0b4a0a690b490946084ba74baa0b39083))).map Grid.toRows)
private def box21995_10_gram179_run32 : Option (Grid 12) := box21995_10_gram179_run32Rows.map Grid.ofRows
private theorem box21995_10_gram179_run32_eq : (box21995_10_gram179_run0.bind (run row21995Orientation.signs 23 0x41baa1b881a771a4a194a164a854815385b174b154b1849194b0a1b091b0b4a0a690b490946084ba74baa0b39083)) = box21995_10_gram179_run32 := by decide +kernel

private theorem box21995_10_gram179_run : box21995_10_gram178_left.bind (run row21995Orientation.signs 55 0x41baa1b881a771a4a194a164a854815385b174b154b1849194b0a1b091b0b4a0a690b490946084ba74baa0b39083815360b2b7627652b7327132a5b140b1a09191b0b4a0b690b460a3b8a1b57385a16498b3a5b385b3a0b3b253a8b265b261b260b240b1b351b251b051b490b460) = box21995_10_gram179_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0x41baa1b881a771a4a194a164a854815385b174b154b1849194b0a1b091b0b4a0a690b490946084ba74baa0b39083815360b2b7627652b7327132a5b140b1a09191b0b4a0b690b460a3b8a1b57385a16498b3a5b385b3a0b3b253a8b265b261b260b240b1b351b251b051b490b460 box21995_10_gram179_run0_eq (box21995_10_gram179_run32_eq)

def box21995_10_gram179 : Tree 12 := .close 55 0x41baa1b881a771a4a194a164a854815385b174b154b1849194b0a1b091b0b4a0a690b490946084ba74baa0b39083815360b2b7627652b7327132a5b140b1a09191b0b4a0b690b460a3b8a1b57385a16498b3a5b385b3a0b3b253a8b265b261b260b240b1b351b251b051b490b460
private theorem box21995_10_gram179_checked : box21995_10_gram179.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram178_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram179_run (by decide +kernel)

private def box21995_10_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram178_right.bind (run row21995Orientation.signs 32 0xb1a7a187b7a471a4a19474b194b0a1b091b0b4a0b490946074baa1b5a164a5b3a0b390838153a8b260b2b732713240b1a09191b061b0b4a0b690a690b4909460b720a3b8a1b57385a16498b3a5b385b382b3a0b3b253a8b261b260b240b1b351b251b051b490b460))).map Grid.toRows)
private def box21995_10_gram180_run0 : Option (Grid 12) := box21995_10_gram180_run0Rows.map Grid.ofRows
private theorem box21995_10_gram180_run0_eq : (box21995_10_gram178_right.bind (run row21995Orientation.signs 32 0xb1a7a187b7a471a4a19474b194b0a1b091b0b4a0b490946074baa1b5a164a5b3a0b390838153a8b260b2b732713240b1a09191b061b0b4a0b690a690b4909460b720a3b8a1b57385a16498b3a5b385b382b3a0b3b253a8b261b260b240b1b351b251b051b490b460)) = box21995_10_gram180_run0 := by decide +kernel

private def box21995_10_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram180_run0.bind (run row21995Orientation.signs 20 0xb1a7a187b7a471a4a19474b194b0a1b091b0b4a0b490946074baa1b5a164a5b3a0b390838153a8b2))).map Grid.toRows)
private def box21995_10_gram180_run32 : Option (Grid 12) := box21995_10_gram180_run32Rows.map Grid.ofRows
private theorem box21995_10_gram180_run32_eq : (box21995_10_gram180_run0.bind (run row21995Orientation.signs 20 0xb1a7a187b7a471a4a19474b194b0a1b091b0b4a0b490946074baa1b5a164a5b3a0b390838153a8b2)) = box21995_10_gram180_run32 := by decide +kernel

private theorem box21995_10_gram180_run : box21995_10_gram178_right.bind (run row21995Orientation.signs 52 0xb1a7a187b7a471a4a19474b194b0a1b091b0b4a0b490946074baa1b5a164a5b3a0b390838153a8b260b2b732713240b1a09191b061b0b4a0b690a690b4909460b720a3b8a1b57385a16498b3a5b385b382b3a0b3b253a8b261b260b240b1b351b251b051b490b460) = box21995_10_gram180_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0xb1a7a187b7a471a4a19474b194b0a1b091b0b4a0b490946074baa1b5a164a5b3a0b390838153a8b260b2b732713240b1a09191b061b0b4a0b690a690b4909460b720a3b8a1b57385a16498b3a5b385b382b3a0b3b253a8b261b260b240b1b351b251b051b490b460 box21995_10_gram180_run0_eq (box21995_10_gram180_run32_eq)

def box21995_10_gram180 : Tree 12 := .close 52 0xb1a7a187b7a471a4a19474b194b0a1b091b0b4a0b490946074baa1b5a164a5b3a0b390838153a8b260b2b732713240b1a09191b061b0b4a0b690a690b4909460b720a3b8a1b57385a16498b3a5b385b382b3a0b3b253a8b261b260b240b1b351b251b051b490b460
private theorem box21995_10_gram180_checked : box21995_10_gram180.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram178_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram180_run (by decide +kernel)

def box21995_10_gram178 : Tree 12 := .split 45 0x40919460a3b88253a8b2753285b14091946073858493409143b091b0b690a690b4609460a0b3908382538153a0b260b2753240b1b690b490946071203210a3b898b385b380b39083b2538053a8b2b351b251b051325021505310 1 11 (106475233184721) box21995_10_gram179 box21995_10_gram180
private theorem box21995_10_gram178_checked : box21995_10_gram178.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram174_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram178_run box21995_10_gram178_left_eq box21995_10_gram178_right_eq box21995_10_gram179_checked box21995_10_gram180_checked

def box21995_10_gram174 : Tree 12 := .split 2 0x98b3b351 0 5 (202479848235281) box21995_10_gram175 box21995_10_gram178
private theorem box21995_10_gram174_checked : box21995_10_gram174.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram173_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram174_run box21995_10_gram174_left_eq box21995_10_gram174_right_eq box21995_10_gram175_checked box21995_10_gram178_checked

private def box21995_10_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram173_right.bind (run row21995Orientation.signs 4 0x98b380b3b351b051))).map Grid.toRows)
private def box21995_10_gram181_run0 : Option (Grid 12) := box21995_10_gram181_run0Rows.map Grid.ofRows
private theorem box21995_10_gram181_run0_eq : (box21995_10_gram173_right.bind (run row21995Orientation.signs 4 0x98b380b3b351b051)) = box21995_10_gram181_run0 := by decide +kernel

private theorem box21995_10_gram181_run : box21995_10_gram173_right.bind (run row21995Orientation.signs 4 0x98b380b3b351b051) = box21995_10_gram181_run0 :=
  box21995_10_gram181_run0_eq

private def box21995_10_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram181_run0 0 0 0 5 (202479848235281) false).map Grid.toRows)
private def box21995_10_gram181_left : Option (Grid 12) := box21995_10_gram181_leftRows.map Grid.ofRows
private theorem box21995_10_gram181_left_eq : splitChild? row21995Orientation.signs box21995_10_gram181_run0 0 0 0 5 (202479848235281) false = box21995_10_gram181_left := by decide +kernel

private def box21995_10_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram181_run0 0 0 0 5 (202479848235281) true).map Grid.toRows)
private def box21995_10_gram181_right : Option (Grid 12) := box21995_10_gram181_rightRows.map Grid.ofRows
private theorem box21995_10_gram181_right_eq : splitChild? row21995Orientation.signs box21995_10_gram181_run0 0 0 0 5 (202479848235281) true = box21995_10_gram181_right := by decide +kernel

private def box21995_10_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram181_left.bind (run row21995Orientation.signs 22 0x40b1b460b69060b270527532b69071203210a3b8738590838053a8b275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram182_run0 : Option (Grid 12) := box21995_10_gram182_run0Rows.map Grid.ofRows
private theorem box21995_10_gram182_run0_eq : (box21995_10_gram181_left.bind (run row21995Orientation.signs 22 0x40b1b460b69060b270527532b69071203210a3b8738590838053a8b275327032b351b251b051325021505310)) = box21995_10_gram182_run0 := by decide +kernel

private theorem box21995_10_gram182_run : box21995_10_gram181_left.bind (run row21995Orientation.signs 22 0x40b1b460b69060b270527532b69071203210a3b8738590838053a8b275327032b351b251b051325021505310) = box21995_10_gram182_run0 :=
  box21995_10_gram182_run0_eq

private def box21995_10_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram182_run0 0 0 1 11 (112135199689581) false).map Grid.toRows)
private def box21995_10_gram182_left : Option (Grid 12) := box21995_10_gram182_leftRows.map Grid.ofRows
private theorem box21995_10_gram182_left_eq : splitChild? row21995Orientation.signs box21995_10_gram182_run0 0 0 1 11 (112135199689581) false = box21995_10_gram182_left := by decide +kernel

private def box21995_10_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram182_run0 0 0 1 11 (112135199689581) true).map Grid.toRows)
private def box21995_10_gram182_right : Option (Grid 12) := box21995_10_gram182_rightRows.map Grid.ofRows
private theorem box21995_10_gram182_right_eq : splitChild? row21995Orientation.signs box21995_10_gram182_run0 0 0 1 11 (112135199689581) true = box21995_10_gram182_right := by decide +kernel

private def box21995_10_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram182_left.bind (run row21995Orientation.signs 32 0x97a1974194a0946074ba71baa087a194a094a164a8548453a5b140b1a091b78154714351b741b7217021b4a0a690b460946074baa18784757194a164a5b3a0b354b140b1a0919781a690b460946074baa3b87194a164a0b38153a8b2b73274b140b1a091b690a690b460946084ba74ba97b8a3b8a1b57385a16498b3a5b385b382b3a0b380b3a8b260b2b73240b191b061b0b690a690b460b720b310a3b8738585b382b3a0b3a0b260b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_10_gram183_run0 : Option (Grid 12) := box21995_10_gram183_run0Rows.map Grid.ofRows
private theorem box21995_10_gram183_run0_eq : (box21995_10_gram182_left.bind (run row21995Orientation.signs 32 0x97a1974194a0946074ba71baa087a194a094a164a8548453a5b140b1a091b78154714351b741b7217021b4a0a690b460946074baa18784757194a164a5b3a0b354b140b1a0919781a690b460946074baa3b87194a164a0b38153a8b2b73274b140b1a091b690a690b460946084ba74ba97b8a3b8a1b57385a16498b3a5b385b382b3a0b380b3a8b260b2b73240b191b061b0b690a690b460b720b310a3b8738585b382b3a0b3a0b260b240b1b351b251b051b460)) = box21995_10_gram183_run0 := by decide +kernel

private def box21995_10_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram183_run0.bind (run row21995Orientation.signs 32 0x97a1974194a0946074ba71baa087a194a094a164a8548453a5b140b1a091b78154714351b741b7217021b4a0a690b460946074baa18784757194a164a5b3a0b354b140b1a0919781a690b460946074baa3b87194a164a0b38153a8b2b73274b140b1a091b690a690b460946084ba74ba97b8a3b8))).map Grid.toRows)
private def box21995_10_gram183_run32 : Option (Grid 12) := box21995_10_gram183_run32Rows.map Grid.ofRows
private theorem box21995_10_gram183_run32_eq : (box21995_10_gram183_run0.bind (run row21995Orientation.signs 32 0x97a1974194a0946074ba71baa087a194a094a164a8548453a5b140b1a091b78154714351b741b7217021b4a0a690b460946074baa18784757194a164a5b3a0b354b140b1a0919781a690b460946074baa3b87194a164a0b38153a8b2b73274b140b1a091b690a690b460946084ba74ba97b8a3b8)) = box21995_10_gram183_run32 := by decide +kernel

private def box21995_10_gram183_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram183_run32.bind (run row21995Orientation.signs 26 0x97a1974194a0946074ba71baa087a194a094a164a8548453a5b140b1a091b78154714351b741b7217021b4a0a690b460946074ba))).map Grid.toRows)
private def box21995_10_gram183_run64 : Option (Grid 12) := box21995_10_gram183_run64Rows.map Grid.ofRows
private theorem box21995_10_gram183_run64_eq : (box21995_10_gram183_run32.bind (run row21995Orientation.signs 26 0x97a1974194a0946074ba71baa087a194a094a164a8548453a5b140b1a091b78154714351b741b7217021b4a0a690b460946074ba)) = box21995_10_gram183_run64 := by decide +kernel

private theorem box21995_10_gram183_run : box21995_10_gram182_left.bind (run row21995Orientation.signs 90 0x97a1974194a0946074ba71baa087a194a094a164a8548453a5b140b1a091b78154714351b741b7217021b4a0a690b460946074baa18784757194a164a5b3a0b354b140b1a0919781a690b460946074baa3b87194a164a0b38153a8b2b73274b140b1a091b690a690b460946084ba74ba97b8a3b8a1b57385a16498b3a5b385b382b3a0b380b3a8b260b2b73240b191b061b0b690a690b460b720b310a3b8738585b382b3a0b3a0b260b240b1b351b251b051b460) = box21995_10_gram183_run64 :=
  run_from_eq row21995Orientation.signs 32 58 0x97a1974194a0946074ba71baa087a194a094a164a8548453a5b140b1a091b78154714351b741b7217021b4a0a690b460946074baa18784757194a164a5b3a0b354b140b1a0919781a690b460946074baa3b87194a164a0b38153a8b2b73274b140b1a091b690a690b460946084ba74ba97b8a3b8a1b57385a16498b3a5b385b382b3a0b380b3a8b260b2b73240b191b061b0b690a690b460b720b310a3b8738585b382b3a0b3a0b260b240b1b351b251b051b460 box21995_10_gram183_run0_eq (run_from_eq row21995Orientation.signs 32 26 0x97a1974194a0946074ba71baa087a194a094a164a8548453a5b140b1a091b78154714351b741b7217021b4a0a690b460946074baa18784757194a164a5b3a0b354b140b1a0919781a690b460946074baa3b87194a164a0b38153a8b2b73274b140b1a091b690a690b460946084ba74ba97b8a3b8 box21995_10_gram183_run32_eq (box21995_10_gram183_run64_eq))

def box21995_10_gram183 : Tree 12 := .close 90 0x97a1974194a0946074ba71baa087a194a094a164a8548453a5b140b1a091b78154714351b741b7217021b4a0a690b460946074baa18784757194a164a5b3a0b354b140b1a0919781a690b460946074baa3b87194a164a0b38153a8b2b73274b140b1a091b690a690b460946084ba74ba97b8a3b8a1b57385a16498b3a5b385b382b3a0b380b3a8b260b2b73240b191b061b0b690a690b460b720b310a3b8738585b382b3a0b3a0b260b240b1b351b251b051b460
private theorem box21995_10_gram183_checked : box21995_10_gram183.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram182_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram183_run (by decide +kernel)

private def box21995_10_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram182_right.bind (run row21995Orientation.signs 32 0xb1a7a187a1947194a164a893b741a3b09460a64074ba97b8a094b73274b140b1a091b4609460a1b57385a164a5b385b360b240b191b061b0b690a690b460b720b310a0b3a0b260b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_10_gram184_run0 : Option (Grid 12) := box21995_10_gram184_run0Rows.map Grid.ofRows
private theorem box21995_10_gram184_run0_eq : (box21995_10_gram182_right.bind (run row21995Orientation.signs 32 0xb1a7a187a1947194a164a893b741a3b09460a64074ba97b8a094b73274b140b1a091b4609460a1b57385a164a5b385b360b240b191b061b0b690a690b460b720b310a0b3a0b260b240b1b351b251b051b460)) = box21995_10_gram184_run0 := by decide +kernel

private def box21995_10_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram184_run0.bind (run row21995Orientation.signs 9 0xb1a7a187a1947194a164a893b741a3b09460))).map Grid.toRows)
private def box21995_10_gram184_run32 : Option (Grid 12) := box21995_10_gram184_run32Rows.map Grid.ofRows
private theorem box21995_10_gram184_run32_eq : (box21995_10_gram184_run0.bind (run row21995Orientation.signs 9 0xb1a7a187a1947194a164a893b741a3b09460)) = box21995_10_gram184_run32 := by decide +kernel

private theorem box21995_10_gram184_run : box21995_10_gram182_right.bind (run row21995Orientation.signs 41 0xb1a7a187a1947194a164a893b741a3b09460a64074ba97b8a094b73274b140b1a091b4609460a1b57385a164a5b385b360b240b191b061b0b690a690b460b720b310a0b3a0b260b240b1b351b251b051b460) = box21995_10_gram184_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xb1a7a187a1947194a164a893b741a3b09460a64074ba97b8a094b73274b140b1a091b4609460a1b57385a164a5b385b360b240b191b061b0b690a690b460b720b310a0b3a0b260b240b1b351b251b051b460 box21995_10_gram184_run0_eq (box21995_10_gram184_run32_eq)

def box21995_10_gram184 : Tree 12 := .close 41 0xb1a7a187a1947194a164a893b741a3b09460a64074ba97b8a094b73274b140b1a091b4609460a1b57385a164a5b385b360b240b191b061b0b690a690b460b720b310a0b3a0b260b240b1b351b251b051b460
private theorem box21995_10_gram184_checked : box21995_10_gram184.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram182_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram184_run (by decide +kernel)

def box21995_10_gram182 : Tree 12 := .split 22 0x40b1b460b69060b270527532b69071203210a3b8738590838053a8b275327032b351b251b051325021505310 1 11 (112135199689581) box21995_10_gram183 box21995_10_gram184
private theorem box21995_10_gram182_checked : box21995_10_gram182.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram181_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram182_run box21995_10_gram182_left_eq box21995_10_gram182_right_eq box21995_10_gram183_checked box21995_10_gram184_checked

private def box21995_10_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram181_right.bind (run row21995Orientation.signs 32 0xa18771a5a87571a4a164a5327532a1328132a5b1a2b174919781a27182717321a8b0a3b0a1b0a69074ba71baa194a094a164a0649783b73240b1a6b0a690b4609460b720a2b3a0b340b1a091b460a3b8a1b57385a164a8b2409161b0b690a6909460a5b3a0b38253a0b260b291b0b69071203210a3b885b380b39083b25381538053a8b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram185_run0 : Option (Grid 12) := box21995_10_gram185_run0Rows.map Grid.ofRows
private theorem box21995_10_gram185_run0_eq : (box21995_10_gram181_right.bind (run row21995Orientation.signs 32 0xa18771a5a87571a4a164a5327532a1328132a5b1a2b174919781a27182717321a8b0a3b0a1b0a69074ba71baa194a094a164a0649783b73240b1a6b0a690b4609460b720a2b3a0b340b1a091b460a3b8a1b57385a164a8b2409161b0b690a6909460a5b3a0b38253a0b260b291b0b69071203210a3b885b380b39083b25381538053a8b27032b351b251b051325021505310)) = box21995_10_gram185_run0 := by decide +kernel

private def box21995_10_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram185_run0.bind (run row21995Orientation.signs 32 0xa18771a5a87571a4a164a5327532a1328132a5b1a2b174919781a27182717321a8b0a3b0a1b0a69074ba71baa194a094a164a0649783b73240b1a6b0a690b4609460b720a2b3a0b340b1a091b460a3b8a1b5))).map Grid.toRows)
private def box21995_10_gram185_run32 : Option (Grid 12) := box21995_10_gram185_run32Rows.map Grid.ofRows
private theorem box21995_10_gram185_run32_eq : (box21995_10_gram185_run0.bind (run row21995Orientation.signs 32 0xa18771a5a87571a4a164a5327532a1328132a5b1a2b174919781a27182717321a8b0a3b0a1b0a69074ba71baa194a094a164a0649783b73240b1a6b0a690b4609460b720a2b3a0b340b1a091b460a3b8a1b5)) = box21995_10_gram185_run32 := by decide +kernel

private def box21995_10_gram185_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram185_run32.bind (run row21995Orientation.signs 9 0xa18771a5a87571a4a164a5327532a1328132))).map Grid.toRows)
private def box21995_10_gram185_run64 : Option (Grid 12) := box21995_10_gram185_run64Rows.map Grid.ofRows
private theorem box21995_10_gram185_run64_eq : (box21995_10_gram185_run32.bind (run row21995Orientation.signs 9 0xa18771a5a87571a4a164a5327532a1328132)) = box21995_10_gram185_run64 := by decide +kernel

private theorem box21995_10_gram185_run : box21995_10_gram181_right.bind (run row21995Orientation.signs 73 0xa18771a5a87571a4a164a5327532a1328132a5b1a2b174919781a27182717321a8b0a3b0a1b0a69074ba71baa194a094a164a0649783b73240b1a6b0a690b4609460b720a2b3a0b340b1a091b460a3b8a1b57385a164a8b2409161b0b690a6909460a5b3a0b38253a0b260b291b0b69071203210a3b885b380b39083b25381538053a8b27032b351b251b051325021505310) = box21995_10_gram185_run64 :=
  run_from_eq row21995Orientation.signs 32 41 0xa18771a5a87571a4a164a5327532a1328132a5b1a2b174919781a27182717321a8b0a3b0a1b0a69074ba71baa194a094a164a0649783b73240b1a6b0a690b4609460b720a2b3a0b340b1a091b460a3b8a1b57385a164a8b2409161b0b690a6909460a5b3a0b38253a0b260b291b0b69071203210a3b885b380b39083b25381538053a8b27032b351b251b051325021505310 box21995_10_gram185_run0_eq (run_from_eq row21995Orientation.signs 32 9 0xa18771a5a87571a4a164a5327532a1328132a5b1a2b174919781a27182717321a8b0a3b0a1b0a69074ba71baa194a094a164a0649783b73240b1a6b0a690b4609460b720a2b3a0b340b1a091b460a3b8a1b5 box21995_10_gram185_run32_eq (box21995_10_gram185_run64_eq))

def box21995_10_gram185 : Tree 12 := .close 73 0xa18771a5a87571a4a164a5327532a1328132a5b1a2b174919781a27182717321a8b0a3b0a1b0a69074ba71baa194a094a164a0649783b73240b1a6b0a690b4609460b720a2b3a0b340b1a091b460a3b8a1b57385a164a8b2409161b0b690a6909460a5b3a0b38253a0b260b291b0b69071203210a3b885b380b39083b25381538053a8b27032b351b251b051325021505310
private theorem box21995_10_gram185_checked : box21995_10_gram185.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram181_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram185_run (by decide +kernel)

def box21995_10_gram181 : Tree 12 := .split 4 0x98b380b3b351b051 0 5 (202479848235281) box21995_10_gram182 box21995_10_gram185
private theorem box21995_10_gram181_checked : box21995_10_gram181.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram173_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram181_run box21995_10_gram181_left_eq box21995_10_gram181_right_eq box21995_10_gram182_checked box21995_10_gram185_checked

def box21995_10_gram173 : Tree 12 := .split 3 0x738580535310 1 11 (109305216437151) box21995_10_gram174 box21995_10_gram181
theorem box21995_10_gram173_checked : box21995_10_gram173.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram157_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram173_run box21995_10_gram173_left_eq box21995_10_gram173_right_eq box21995_10_gram174_checked box21995_10_gram181_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
