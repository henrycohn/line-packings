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
private def box21995_14_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram361_right.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
private def box21995_14_gram373_run0 : Option (Grid 12) := box21995_14_gram373_run0Rows.map Grid.ofRows
private theorem box21995_14_gram373_run0_eq : (box21995_14_gram361_right.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_14_gram373_run0 := by decide +kernel

private theorem box21995_14_gram373_run : box21995_14_gram361_right.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_14_gram373_run0 :=
  box21995_14_gram373_run0_eq

private def box21995_14_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram373_run0 0 0 0 5 (203958529519055) false).map Grid.toRows)
private def box21995_14_gram373_left : Option (Grid 12) := box21995_14_gram373_leftRows.map Grid.ofRows
private theorem box21995_14_gram373_left_eq : splitChild? row21995Orientation.signs box21995_14_gram373_run0 0 0 0 5 (203958529519055) false = box21995_14_gram373_left := by decide +kernel

private def box21995_14_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram373_run0 0 0 0 5 (203958529519055) true).map Grid.toRows)
private def box21995_14_gram373_right : Option (Grid 12) := box21995_14_gram373_rightRows.map Grid.ofRows
private theorem box21995_14_gram373_right_eq : splitChild? row21995Orientation.signs box21995_14_gram373_run0 0 0 0 5 (203958529519055) true = box21995_14_gram373_right := by decide +kernel

private def box21995_14_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram373_left.bind (run row21995Orientation.signs 10 0xb69060b2b690908380b38053b251b05121505310))).map Grid.toRows)
private def box21995_14_gram374_run0 : Option (Grid 12) := box21995_14_gram374_run0Rows.map Grid.ofRows
private theorem box21995_14_gram374_run0_eq : (box21995_14_gram373_left.bind (run row21995Orientation.signs 10 0xb69060b2b690908380b38053b251b05121505310)) = box21995_14_gram374_run0 := by decide +kernel

private theorem box21995_14_gram374_run : box21995_14_gram373_left.bind (run row21995Orientation.signs 10 0xb69060b2b690908380b38053b251b05121505310) = box21995_14_gram374_run0 :=
  box21995_14_gram374_run0_eq

private def box21995_14_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram374_run0 0 0 1 11 (112577021793169) false).map Grid.toRows)
private def box21995_14_gram374_left : Option (Grid 12) := box21995_14_gram374_leftRows.map Grid.ofRows
private theorem box21995_14_gram374_left_eq : splitChild? row21995Orientation.signs box21995_14_gram374_run0 0 0 1 11 (112577021793169) false = box21995_14_gram374_left := by decide +kernel

private def box21995_14_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram374_run0 0 0 1 11 (112577021793169) true).map Grid.toRows)
private def box21995_14_gram374_right : Option (Grid 12) := box21995_14_gram374_rightRows.map Grid.ofRows
private theorem box21995_14_gram374_right_eq : splitChild? row21995Orientation.signs box21995_14_gram374_run0 0 0 1 11 (112577021793169) true = box21995_14_gram374_right := by decide +kernel

private def box21995_14_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram374_left.bind (run row21995Orientation.signs 23 0x40b1b690b46060b240b1b690b460a3b8738585b3849360b240b14351b690b310a8b260b254b1b251b051b4609460))).map Grid.toRows)
private def box21995_14_gram375_run0 : Option (Grid 12) := box21995_14_gram375_run0Rows.map Grid.ofRows
private theorem box21995_14_gram375_run0_eq : (box21995_14_gram374_left.bind (run row21995Orientation.signs 23 0x40b1b690b46060b240b1b690b460a3b8738585b3849360b240b14351b690b310a8b260b254b1b251b051b4609460)) = box21995_14_gram375_run0 := by decide +kernel

private theorem box21995_14_gram375_run : box21995_14_gram374_left.bind (run row21995Orientation.signs 23 0x40b1b690b46060b240b1b690b460a3b8738585b3849360b240b14351b690b310a8b260b254b1b251b051b4609460) = box21995_14_gram375_run0 :=
  box21995_14_gram375_run0_eq

private def box21995_14_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram375_run0 0 0 0 5 (201273083407329) false).map Grid.toRows)
private def box21995_14_gram375_left : Option (Grid 12) := box21995_14_gram375_leftRows.map Grid.ofRows
private theorem box21995_14_gram375_left_eq : splitChild? row21995Orientation.signs box21995_14_gram375_run0 0 0 0 5 (201273083407329) false = box21995_14_gram375_left := by decide +kernel

private def box21995_14_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram375_run0 0 0 0 5 (201273083407329) true).map Grid.toRows)
private def box21995_14_gram375_right : Option (Grid 12) := box21995_14_gram375_rightRows.map Grid.ofRows
private theorem box21995_14_gram375_right_eq : splitChild? row21995Orientation.signs box21995_14_gram375_run0 0 0 0 5 (201273083407329) true = box21995_14_gram375_right := by decide +kernel

private def box21995_14_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram375_left.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271a1b0b4a0a690b46071baa087a194a094a164a06480b361b260b2b76276527052a842b732753242b140b18491a6b091b0b4a0b690b49094607120b310321084baa087a1b5738598b3a5b385b3a2b382b380b39083825381538053a8b265b2a0b260b270527532703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram376_run0 : Option (Grid 12) := box21995_14_gram376_run0Rows.map Grid.ofRows
private theorem box21995_14_gram376_run0_eq : (box21995_14_gram375_left.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271a1b0b4a0a690b46071baa087a194a094a164a06480b361b260b2b76276527052a842b732753242b140b18491a6b091b0b4a0b690b49094607120b310321084baa087a1b5738598b3a5b385b3a2b382b380b39083825381538053a8b265b2a0b260b270527532703240b1b351b251b051b460325021505310)) = box21995_14_gram376_run0 := by decide +kernel

private def box21995_14_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram376_run0.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271a1b0b4a0a690b46071baa087a194a094a164a06480b361b260b2b76276527052a842b732753242b140b18491a6b091b0b4a0b690b4909460))).map Grid.toRows)
private def box21995_14_gram376_run32 : Option (Grid 12) := box21995_14_gram376_run32Rows.map Grid.ofRows
private theorem box21995_14_gram376_run32_eq : (box21995_14_gram376_run0.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271a1b0b4a0a690b46071baa087a194a094a164a06480b361b260b2b76276527052a842b732753242b140b18491a6b091b0b4a0b690b4909460)) = box21995_14_gram376_run32 := by decide +kernel

private def box21995_14_gram376_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram376_run32.bind (run row21995Orientation.signs 5 0xa06460a2a072a642a2b1))).map Grid.toRows)
private def box21995_14_gram376_run64 : Option (Grid 12) := box21995_14_gram376_run64Rows.map Grid.ofRows
private theorem box21995_14_gram376_run64_eq : (box21995_14_gram376_run32.bind (run row21995Orientation.signs 5 0xa06460a2a072a642a2b1)) = box21995_14_gram376_run64 := by decide +kernel

private theorem box21995_14_gram376_run : box21995_14_gram375_left.bind (run row21995Orientation.signs 69 0xa06460a2a072a642a2b142b1a0b140b1a271a1b0b4a0a690b46071baa087a194a094a164a06480b361b260b2b76276527052a842b732753242b140b18491a6b091b0b4a0b690b49094607120b310321084baa087a1b5738598b3a5b385b3a2b382b380b39083825381538053a8b265b2a0b260b270527532703240b1b351b251b051b460325021505310) = box21995_14_gram376_run64 :=
  run_from_eq row21995Orientation.signs 32 37 0xa06460a2a072a642a2b142b1a0b140b1a271a1b0b4a0a690b46071baa087a194a094a164a06480b361b260b2b76276527052a842b732753242b140b18491a6b091b0b4a0b690b49094607120b310321084baa087a1b5738598b3a5b385b3a2b382b380b39083825381538053a8b265b2a0b260b270527532703240b1b351b251b051b460325021505310 box21995_14_gram376_run0_eq (run_from_eq row21995Orientation.signs 32 5 0xa06460a2a072a642a2b142b1a0b140b1a271a1b0b4a0a690b46071baa087a194a094a164a06480b361b260b2b76276527052a842b732753242b140b18491a6b091b0b4a0b690b4909460 box21995_14_gram376_run32_eq (box21995_14_gram376_run64_eq))

def box21995_14_gram376 : Tree 12 := .close 69 0xa06460a2a072a642a2b142b1a0b140b1a271a1b0b4a0a690b46071baa087a194a094a164a06480b361b260b2b76276527052a842b732753242b140b18491a6b091b0b4a0b690b49094607120b310321084baa087a1b5738598b3a5b385b3a2b382b380b39083825381538053a8b265b2a0b260b270527532703240b1b351b251b051b460325021505310
private theorem box21995_14_gram376_checked : box21995_14_gram376.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram375_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram376_run (by decide +kernel)

private def box21995_14_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram375_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a2b0a1b071baa087a1b5a194a16491b061b0a6909460b7207120a5b3a0b380b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram377_run0 : Option (Grid 12) := box21995_14_gram377_run0Rows.map Grid.ofRows
private theorem box21995_14_gram377_run0_eq : (box21995_14_gram375_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a2b0a1b071baa087a1b5a194a16491b061b0a6909460b7207120a5b3a0b380b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310)) = box21995_14_gram377_run0 := by decide +kernel

private def box21995_14_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram377_run0.bind (run row21995Orientation.signs 4 0xa072a2b1a0b1a271))).map Grid.toRows)
private def box21995_14_gram377_run32 : Option (Grid 12) := box21995_14_gram377_run32Rows.map Grid.ofRows
private theorem box21995_14_gram377_run32_eq : (box21995_14_gram377_run0.bind (run row21995Orientation.signs 4 0xa072a2b1a0b1a271)) = box21995_14_gram377_run32 := by decide +kernel

private theorem box21995_14_gram377_run : box21995_14_gram375_right.bind (run row21995Orientation.signs 36 0xa072a2b1a0b1a271a2b0a1b071baa087a1b5a194a16491b061b0a6909460b7207120a5b3a0b380b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310) = box21995_14_gram377_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xa072a2b1a0b1a271a2b0a1b071baa087a1b5a194a16491b061b0a6909460b7207120a5b3a0b380b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310 box21995_14_gram377_run0_eq (box21995_14_gram377_run32_eq)

def box21995_14_gram377 : Tree 12 := .close 36 0xa072a2b1a0b1a271a2b0a1b071baa087a1b5a194a16491b061b0a6909460b7207120a5b3a0b380b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310
private theorem box21995_14_gram377_checked : box21995_14_gram377.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram375_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram377_run (by decide +kernel)

def box21995_14_gram375 : Tree 12 := .split 23 0x40b1b690b46060b240b1b690b460a3b8738585b3849360b240b14351b690b310a8b260b254b1b251b051b4609460 0 5 (201273083407329) box21995_14_gram376 box21995_14_gram377
private theorem box21995_14_gram375_checked : box21995_14_gram375.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram374_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram375_run box21995_14_gram375_left_eq box21995_14_gram375_right_eq box21995_14_gram376_checked box21995_14_gram377_checked

private def box21995_14_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram374_right.bind (run row21995Orientation.signs 22 0x40b1b690b460a3b8738580b3849360b240b1435143b0b690b460a8b260b254b140b1b351b251b051b4609460))).map Grid.toRows)
private def box21995_14_gram378_run0 : Option (Grid 12) := box21995_14_gram378_run0Rows.map Grid.ofRows
private theorem box21995_14_gram378_run0_eq : (box21995_14_gram374_right.bind (run row21995Orientation.signs 22 0x40b1b690b460a3b8738580b3849360b240b1435143b0b690b460a8b260b254b140b1b351b251b051b4609460)) = box21995_14_gram378_run0 := by decide +kernel

private theorem box21995_14_gram378_run : box21995_14_gram374_right.bind (run row21995Orientation.signs 22 0x40b1b690b460a3b8738580b3849360b240b1435143b0b690b460a8b260b254b140b1b351b251b051b4609460) = box21995_14_gram378_run0 :=
  box21995_14_gram378_run0_eq

private def box21995_14_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram378_run0 0 0 0 5 (201273083407329) false).map Grid.toRows)
private def box21995_14_gram378_left : Option (Grid 12) := box21995_14_gram378_leftRows.map Grid.ofRows
private theorem box21995_14_gram378_left_eq : splitChild? row21995Orientation.signs box21995_14_gram378_run0 0 0 0 5 (201273083407329) false = box21995_14_gram378_left := by decide +kernel

private def box21995_14_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram378_run0 0 0 0 5 (201273083407329) true).map Grid.toRows)
private def box21995_14_gram378_right : Option (Grid 12) := box21995_14_gram378_rightRows.map Grid.ofRows
private theorem box21995_14_gram378_right_eq : splitChild? row21995Orientation.signs box21995_14_gram378_run0 0 0 0 5 (201273083407329) true = box21995_14_gram378_right := by decide +kernel

private def box21995_14_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram378_left.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a19071baa187a087a194a164a2b391b0a6909460b7207120a0b380b390838053a8b261b2a0b260b2705275327132703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram379_run0 : Option (Grid 12) := box21995_14_gram379_run0Rows.map Grid.ofRows
private theorem box21995_14_gram379_run0_eq : (box21995_14_gram378_left.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a19071baa187a087a194a164a2b391b0a6909460b7207120a0b380b390838053a8b261b2a0b260b2705275327132703240b1b351b251b051b460325021505310)) = box21995_14_gram379_run0 := by decide +kernel

private def box21995_14_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram379_run0.bind (run row21995Orientation.signs 4 0xa072a2b1a0b1a271))).map Grid.toRows)
private def box21995_14_gram379_run32 : Option (Grid 12) := box21995_14_gram379_run32Rows.map Grid.ofRows
private theorem box21995_14_gram379_run32_eq : (box21995_14_gram379_run0.bind (run row21995Orientation.signs 4 0xa072a2b1a0b1a271)) = box21995_14_gram379_run32 := by decide +kernel

private theorem box21995_14_gram379_run : box21995_14_gram378_left.bind (run row21995Orientation.signs 36 0xa072a2b1a0b1a271a19071baa187a087a194a164a2b391b0a6909460b7207120a0b380b390838053a8b261b2a0b260b2705275327132703240b1b351b251b051b460325021505310) = box21995_14_gram379_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xa072a2b1a0b1a271a19071baa187a087a194a164a2b391b0a6909460b7207120a0b380b390838053a8b261b2a0b260b2705275327132703240b1b351b251b051b460325021505310 box21995_14_gram379_run0_eq (box21995_14_gram379_run32_eq)

def box21995_14_gram379 : Tree 12 := .close 36 0xa072a2b1a0b1a271a19071baa187a087a194a164a2b391b0a6909460b7207120a0b380b390838053a8b261b2a0b260b2705275327132703240b1b351b251b051b460325021505310
private theorem box21995_14_gram379_checked : box21995_14_gram379.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram378_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram379_run (by decide +kernel)

private def box21995_14_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram378_right.bind (run row21995Orientation.signs 32 0xa7b1b7a1b751a1b071baa087a1b5a194a094a164a064a5b380b3b76276527052a842b732753242b18491a6b091b061b0b4a0b690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b265b2a0b260b270527532703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram380_run0 : Option (Grid 12) := box21995_14_gram380_run0Rows.map Grid.ofRows
private theorem box21995_14_gram380_run0_eq : (box21995_14_gram378_right.bind (run row21995Orientation.signs 32 0xa7b1b7a1b751a1b071baa087a1b5a194a094a164a064a5b380b3b76276527052a842b732753242b18491a6b091b061b0b4a0b690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b265b2a0b260b270527532703240b1b351b251b051b460325021505310)) = box21995_14_gram380_run0 := by decide +kernel

private def box21995_14_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram380_run0.bind (run row21995Orientation.signs 26 0xa7b1b7a1b751a1b071baa087a1b5a194a094a164a064a5b380b3b76276527052a842b732753242b18491a6b091b061b0b4a0b690))).map Grid.toRows)
private def box21995_14_gram380_run32 : Option (Grid 12) := box21995_14_gram380_run32Rows.map Grid.ofRows
private theorem box21995_14_gram380_run32_eq : (box21995_14_gram380_run0.bind (run row21995Orientation.signs 26 0xa7b1b7a1b751a1b071baa087a1b5a194a094a164a064a5b380b3b76276527052a842b732753242b18491a6b091b061b0b4a0b690)) = box21995_14_gram380_run32 := by decide +kernel

private theorem box21995_14_gram380_run : box21995_14_gram378_right.bind (run row21995Orientation.signs 58 0xa7b1b7a1b751a1b071baa087a1b5a194a094a164a064a5b380b3b76276527052a842b732753242b18491a6b091b061b0b4a0b690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b265b2a0b260b270527532703240b1b351b251b051b460325021505310) = box21995_14_gram380_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0xa7b1b7a1b751a1b071baa087a1b5a194a094a164a064a5b380b3b76276527052a842b732753242b18491a6b091b061b0b4a0b690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b265b2a0b260b270527532703240b1b351b251b051b460325021505310 box21995_14_gram380_run0_eq (box21995_14_gram380_run32_eq)

def box21995_14_gram380 : Tree 12 := .close 58 0xa7b1b7a1b751a1b071baa087a1b5a194a094a164a064a5b380b3b76276527052a842b732753242b18491a6b091b061b0b4a0b690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b265b2a0b260b270527532703240b1b351b251b051b460325021505310
private theorem box21995_14_gram380_checked : box21995_14_gram380.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram378_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram380_run (by decide +kernel)

def box21995_14_gram378 : Tree 12 := .split 22 0x40b1b690b460a3b8738580b3849360b240b1435143b0b690b460a8b260b254b140b1b351b251b051b4609460 0 5 (201273083407329) box21995_14_gram379 box21995_14_gram380
private theorem box21995_14_gram378_checked : box21995_14_gram378.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram374_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram378_run box21995_14_gram378_left_eq box21995_14_gram378_right_eq box21995_14_gram379_checked box21995_14_gram380_checked

def box21995_14_gram374 : Tree 12 := .split 10 0xb69060b2b690908380b38053b251b05121505310 1 11 (112577021793169) box21995_14_gram375 box21995_14_gram378
private theorem box21995_14_gram374_checked : box21995_14_gram374.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram373_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram374_run box21995_14_gram374_left_eq box21995_14_gram374_right_eq box21995_14_gram375_checked box21995_14_gram378_checked

private def box21995_14_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram373_right.bind (run row21995Orientation.signs 32 0x60b2b690849360b27052753240b1435143b0b690b46060b254b140b1b4609460b690908360b2b6907120321080b39083b25380537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram381_run0 : Option (Grid 12) := box21995_14_gram381_run0Rows.map Grid.ofRows
private theorem box21995_14_gram381_run0_eq : (box21995_14_gram373_right.bind (run row21995Orientation.signs 32 0x60b2b690849360b27052753240b1435143b0b690b46060b254b140b1b4609460b690908360b2b6907120321080b39083b25380537032b351b251b051325021505310)) = box21995_14_gram381_run0 := by decide +kernel

private def box21995_14_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram381_run0.bind (run row21995Orientation.signs 1 0x60b2))).map Grid.toRows)
private def box21995_14_gram381_run32 : Option (Grid 12) := box21995_14_gram381_run32Rows.map Grid.ofRows
private theorem box21995_14_gram381_run32_eq : (box21995_14_gram381_run0.bind (run row21995Orientation.signs 1 0x60b2)) = box21995_14_gram381_run32 := by decide +kernel

private theorem box21995_14_gram381_run : box21995_14_gram373_right.bind (run row21995Orientation.signs 33 0x60b2b690849360b27052753240b1435143b0b690b46060b254b140b1b4609460b690908360b2b6907120321080b39083b25380537032b351b251b051325021505310) = box21995_14_gram381_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0x60b2b690849360b27052753240b1435143b0b690b46060b254b140b1b4609460b690908360b2b6907120321080b39083b25380537032b351b251b051325021505310 box21995_14_gram381_run0_eq (box21995_14_gram381_run32_eq)

private def box21995_14_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram381_run32 0 0 1 11 (112577021793169) false).map Grid.toRows)
private def box21995_14_gram381_left : Option (Grid 12) := box21995_14_gram381_leftRows.map Grid.ofRows
private theorem box21995_14_gram381_left_eq : splitChild? row21995Orientation.signs box21995_14_gram381_run32 0 0 1 11 (112577021793169) false = box21995_14_gram381_left := by decide +kernel

private def box21995_14_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram381_run32 0 0 1 11 (112577021793169) true).map Grid.toRows)
private def box21995_14_gram381_right : Option (Grid 12) := box21995_14_gram381_rightRows.map Grid.ofRows
private theorem box21995_14_gram381_right_eq : splitChild? row21995Orientation.signs box21995_14_gram381_run32 0 0 1 11 (112577021793169) true = box21995_14_gram381_right := by decide +kernel

private def box21995_14_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram381_left.bind (run row21995Orientation.signs 32 0x20a7a087a875a094a25370a2a072a5b1a0b140b170919781a271a3519721a9b0b4a094a0b490946071baa587a194a253a072a132a8b1a5b1a2b1a0b140b1b7a1b781a271b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a0b3a89340b1a9b0a3b0a1b0b4a094a0b4609460a3b8a094a854a5b184b154b1a0b140b1a091b4a0b460946084baa1b440b18491b4a0b690b460946060b240b1b781b4a0b690b460a1b5a5b3a2b3a0b38153a0b260b240b191b0b690b490b4609460b720a3b885b3b253a8b260b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_14_gram382_run0 : Option (Grid 12) := box21995_14_gram382_run0Rows.map Grid.ofRows
private theorem box21995_14_gram382_run0_eq : (box21995_14_gram381_left.bind (run row21995Orientation.signs 32 0x20a7a087a875a094a25370a2a072a5b1a0b140b170919781a271a3519721a9b0b4a094a0b490946071baa587a194a253a072a132a8b1a5b1a2b1a0b140b1b7a1b781a271b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a0b3a89340b1a9b0a3b0a1b0b4a094a0b4609460a3b8a094a854a5b184b154b1a0b140b1a091b4a0b460946084baa1b440b18491b4a0b690b460946060b240b1b781b4a0b690b460a1b5a5b3a2b3a0b38153a0b260b240b191b0b690b490b4609460b720a3b885b3b253a8b260b240b1b351b251b051b460)) = box21995_14_gram382_run0 := by decide +kernel

private def box21995_14_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram382_run0.bind (run row21995Orientation.signs 32 0x20a7a087a875a094a25370a2a072a5b1a0b140b170919781a271a3519721a9b0b4a094a0b490946071baa587a194a253a072a132a8b1a5b1a2b1a0b140b1b7a1b781a271b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a0b3a89340b1a9b0a3b0a1b0b4a094a0b4609460a3b8a094a854a5b184b154b1a0b140b1a091b4a0b460946084baa1b440b18491b4a0b690))).map Grid.toRows)
private def box21995_14_gram382_run32 : Option (Grid 12) := box21995_14_gram382_run32Rows.map Grid.ofRows
private theorem box21995_14_gram382_run32_eq : (box21995_14_gram382_run0.bind (run row21995Orientation.signs 32 0x20a7a087a875a094a25370a2a072a5b1a0b140b170919781a271a3519721a9b0b4a094a0b490946071baa587a194a253a072a132a8b1a5b1a2b1a0b140b1b7a1b781a271b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a0b3a89340b1a9b0a3b0a1b0b4a094a0b4609460a3b8a094a854a5b184b154b1a0b140b1a091b4a0b460946084baa1b440b18491b4a0b690)) = box21995_14_gram382_run32 := by decide +kernel

private def box21995_14_gram382_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram382_run32.bind (run row21995Orientation.signs 32 0x20a7a087a875a094a25370a2a072a5b1a0b140b170919781a271a3519721a9b0b4a094a0b490946071baa587a194a253a072a132a8b1a5b1a2b1a0b140b1b7a1b781a271b721a3b0b4a094a0b460946071ba))).map Grid.toRows)
private def box21995_14_gram382_run64 : Option (Grid 12) := box21995_14_gram382_run64Rows.map Grid.ofRows
private theorem box21995_14_gram382_run64_eq : (box21995_14_gram382_run32.bind (run row21995Orientation.signs 32 0x20a7a087a875a094a25370a2a072a5b1a0b140b170919781a271a3519721a9b0b4a094a0b490946071baa587a194a253a072a132a8b1a5b1a2b1a0b140b1b7a1b781a271b721a3b0b4a094a0b460946071ba)) = box21995_14_gram382_run64 := by decide +kernel

private def box21995_14_gram382_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram382_run64.bind (run row21995Orientation.signs 9 0x20a7a087a875a094a25370a2a072a5b1a0b1))).map Grid.toRows)
private def box21995_14_gram382_run96 : Option (Grid 12) := box21995_14_gram382_run96Rows.map Grid.ofRows
private theorem box21995_14_gram382_run96_eq : (box21995_14_gram382_run64.bind (run row21995Orientation.signs 9 0x20a7a087a875a094a25370a2a072a5b1a0b1)) = box21995_14_gram382_run96 := by decide +kernel

private theorem box21995_14_gram382_run : box21995_14_gram381_left.bind (run row21995Orientation.signs 105 0x20a7a087a875a094a25370a2a072a5b1a0b140b170919781a271a3519721a9b0b4a094a0b490946071baa587a194a253a072a132a8b1a5b1a2b1a0b140b1b7a1b781a271b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a0b3a89340b1a9b0a3b0a1b0b4a094a0b4609460a3b8a094a854a5b184b154b1a0b140b1a091b4a0b460946084baa1b440b18491b4a0b690b460946060b240b1b781b4a0b690b460a1b5a5b3a2b3a0b38153a0b260b240b191b0b690b490b4609460b720a3b885b3b253a8b260b240b1b351b251b051b460) = box21995_14_gram382_run96 :=
  run_from_eq row21995Orientation.signs 32 73 0x20a7a087a875a094a25370a2a072a5b1a0b140b170919781a271a3519721a9b0b4a094a0b490946071baa587a194a253a072a132a8b1a5b1a2b1a0b140b1b7a1b781a271b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a0b3a89340b1a9b0a3b0a1b0b4a094a0b4609460a3b8a094a854a5b184b154b1a0b140b1a091b4a0b460946084baa1b440b18491b4a0b690b460946060b240b1b781b4a0b690b460a1b5a5b3a2b3a0b38153a0b260b240b191b0b690b490b4609460b720a3b885b3b253a8b260b240b1b351b251b051b460 box21995_14_gram382_run0_eq (run_from_eq row21995Orientation.signs 32 41 0x20a7a087a875a094a25370a2a072a5b1a0b140b170919781a271a3519721a9b0b4a094a0b490946071baa587a194a253a072a132a8b1a5b1a2b1a0b140b1b7a1b781a271b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a0b3a89340b1a9b0a3b0a1b0b4a094a0b4609460a3b8a094a854a5b184b154b1a0b140b1a091b4a0b460946084baa1b440b18491b4a0b690 box21995_14_gram382_run32_eq (run_from_eq row21995Orientation.signs 32 9 0x20a7a087a875a094a25370a2a072a5b1a0b140b170919781a271a3519721a9b0b4a094a0b490946071baa587a194a253a072a132a8b1a5b1a2b1a0b140b1b7a1b781a271b721a3b0b4a094a0b460946071ba box21995_14_gram382_run64_eq (box21995_14_gram382_run96_eq)))

def box21995_14_gram382 : Tree 12 := .close 105 0x20a7a087a875a094a25370a2a072a5b1a0b140b170919781a271a3519721a9b0b4a094a0b490946071baa587a194a253a072a132a8b1a5b1a2b1a0b140b1b7a1b781a271b721a3b0b4a094a0b460946071baa3b8a1b8a194a094a0b3a89340b1a9b0a3b0a1b0b4a094a0b4609460a3b8a094a854a5b184b154b1a0b140b1a091b4a0b460946084baa1b440b18491b4a0b690b460946060b240b1b781b4a0b690b460a1b5a5b3a2b3a0b38153a0b260b240b191b0b690b490b4609460b720a3b885b3b253a8b260b240b1b351b251b051b460
private theorem box21995_14_gram382_checked : box21995_14_gram382.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram381_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram382_run (by decide +kernel)

private def box21995_14_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram381_right.bind (run row21995Orientation.signs 32 0xa751a53171baa3b8b7a8a587a187a875a194a532a8b1a5b1a271946071baa3b8a1b8a194a89340b1a3b0a1b0b4a0b4609460a094a0b140b1a091b4a0b690b4609460a1b440b1b4a0b46060b240b1b4a0b690b46060b240b1b781b690b460a1b5a5b3a2b3a0b38153a0b260b240b191b0b690b460b720a3b885b3b253a8b260b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_14_gram383_run0 : Option (Grid 12) := box21995_14_gram383_run0Rows.map Grid.ofRows
private theorem box21995_14_gram383_run0_eq : (box21995_14_gram381_right.bind (run row21995Orientation.signs 32 0xa751a53171baa3b8b7a8a587a187a875a194a532a8b1a5b1a271946071baa3b8a1b8a194a89340b1a3b0a1b0b4a0b4609460a094a0b140b1a091b4a0b690b4609460a1b440b1b4a0b46060b240b1b4a0b690b46060b240b1b781b690b460a1b5a5b3a2b3a0b38153a0b260b240b191b0b690b460b720a3b885b3b253a8b260b240b1b351b251b051b460)) = box21995_14_gram383_run0 := by decide +kernel

private def box21995_14_gram383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram383_run0.bind (run row21995Orientation.signs 32 0xa751a53171baa3b8b7a8a587a187a875a194a532a8b1a5b1a271946071baa3b8a1b8a194a89340b1a3b0a1b0b4a0b4609460a094a0b140b1a091b4a0b690b4609460a1b440b1b4a0b460))).map Grid.toRows)
private def box21995_14_gram383_run32 : Option (Grid 12) := box21995_14_gram383_run32Rows.map Grid.ofRows
private theorem box21995_14_gram383_run32_eq : (box21995_14_gram383_run0.bind (run row21995Orientation.signs 32 0xa751a53171baa3b8b7a8a587a187a875a194a532a8b1a5b1a271946071baa3b8a1b8a194a89340b1a3b0a1b0b4a0b4609460a094a0b140b1a091b4a0b690b4609460a1b440b1b4a0b460)) = box21995_14_gram383_run32 := by decide +kernel

private def box21995_14_gram383_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram383_run32.bind (run row21995Orientation.signs 5 0xa751a53171baa3b8b7a8))).map Grid.toRows)
private def box21995_14_gram383_run64 : Option (Grid 12) := box21995_14_gram383_run64Rows.map Grid.ofRows
private theorem box21995_14_gram383_run64_eq : (box21995_14_gram383_run32.bind (run row21995Orientation.signs 5 0xa751a53171baa3b8b7a8)) = box21995_14_gram383_run64 := by decide +kernel

private theorem box21995_14_gram383_run : box21995_14_gram381_right.bind (run row21995Orientation.signs 69 0xa751a53171baa3b8b7a8a587a187a875a194a532a8b1a5b1a271946071baa3b8a1b8a194a89340b1a3b0a1b0b4a0b4609460a094a0b140b1a091b4a0b690b4609460a1b440b1b4a0b46060b240b1b4a0b690b46060b240b1b781b690b460a1b5a5b3a2b3a0b38153a0b260b240b191b0b690b460b720a3b885b3b253a8b260b240b1b351b251b051b460) = box21995_14_gram383_run64 :=
  run_from_eq row21995Orientation.signs 32 37 0xa751a53171baa3b8b7a8a587a187a875a194a532a8b1a5b1a271946071baa3b8a1b8a194a89340b1a3b0a1b0b4a0b4609460a094a0b140b1a091b4a0b690b4609460a1b440b1b4a0b46060b240b1b4a0b690b46060b240b1b781b690b460a1b5a5b3a2b3a0b38153a0b260b240b191b0b690b460b720a3b885b3b253a8b260b240b1b351b251b051b460 box21995_14_gram383_run0_eq (run_from_eq row21995Orientation.signs 32 5 0xa751a53171baa3b8b7a8a587a187a875a194a532a8b1a5b1a271946071baa3b8a1b8a194a89340b1a3b0a1b0b4a0b4609460a094a0b140b1a091b4a0b690b4609460a1b440b1b4a0b460 box21995_14_gram383_run32_eq (box21995_14_gram383_run64_eq))

def box21995_14_gram383 : Tree 12 := .close 69 0xa751a53171baa3b8b7a8a587a187a875a194a532a8b1a5b1a271946071baa3b8a1b8a194a89340b1a3b0a1b0b4a0b4609460a094a0b140b1a091b4a0b690b4609460a1b440b1b4a0b46060b240b1b4a0b690b46060b240b1b781b690b460a1b5a5b3a2b3a0b38153a0b260b240b191b0b690b460b720a3b885b3b253a8b260b240b1b351b251b051b460
private theorem box21995_14_gram383_checked : box21995_14_gram383.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram381_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram383_run (by decide +kernel)

def box21995_14_gram381 : Tree 12 := .split 33 0x60b2b690849360b27052753240b1435143b0b690b46060b254b140b1b4609460b690908360b2b6907120321080b39083b25380537032b351b251b051325021505310 1 11 (112577021793169) box21995_14_gram382 box21995_14_gram383
private theorem box21995_14_gram381_checked : box21995_14_gram381.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram373_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram381_run box21995_14_gram381_left_eq box21995_14_gram381_right_eq box21995_14_gram382_checked box21995_14_gram383_checked

def box21995_14_gram373 : Tree 12 := .split 2 0x98b3b351 0 5 (203958529519055) box21995_14_gram374 box21995_14_gram381
theorem box21995_14_gram373_checked : box21995_14_gram373.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram361_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram373_run box21995_14_gram373_left_eq box21995_14_gram373_right_eq box21995_14_gram374_checked box21995_14_gram381_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
