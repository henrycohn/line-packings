module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

/-! # Gram checks for row 21995 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_15_gram421_run : box21995_15_gram420_left.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram420_left :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram420_left

private def box21995_15_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram420_left 0 0 0 5 (204326947865867) false).map Grid.toRows)
private def box21995_15_gram421_left : Option (Grid 12) := box21995_15_gram421_leftRows.map Grid.ofRows
private theorem box21995_15_gram421_left_eq : splitChild? row21995Orientation.signs box21995_15_gram420_left 0 0 0 5 (204326947865867) false = box21995_15_gram421_left := by decide +kernel

private def box21995_15_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram420_left 0 0 0 5 (204326947865867) true).map Grid.toRows)
private def box21995_15_gram421_right : Option (Grid 12) := box21995_15_gram421_rightRows.map Grid.ofRows
private theorem box21995_15_gram421_right_eq : splitChild? row21995Orientation.signs box21995_15_gram420_left 0 0 0 5 (204326947865867) true = box21995_15_gram421_right := by decide +kernel

private def box21995_15_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram421_left.bind (run row21995Orientation.signs 7 0x7385753232107385805321505310))).map Grid.toRows)
private def box21995_15_gram422_run0 : Option (Grid 12) := box21995_15_gram422_run0Rows.map Grid.ofRows
private theorem box21995_15_gram422_run0_eq : (box21995_15_gram421_left.bind (run row21995Orientation.signs 7 0x7385753232107385805321505310)) = box21995_15_gram422_run0 := by decide +kernel

private theorem box21995_15_gram422_run : box21995_15_gram421_left.bind (run row21995Orientation.signs 7 0x7385753232107385805321505310) = box21995_15_gram422_run0 :=
  box21995_15_gram422_run0_eq

private def box21995_15_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram422_run0 0 0 1 11 (120685877188632) false).map Grid.toRows)
private def box21995_15_gram422_left : Option (Grid 12) := box21995_15_gram422_leftRows.map Grid.ofRows
private theorem box21995_15_gram422_left_eq : splitChild? row21995Orientation.signs box21995_15_gram422_run0 0 0 1 11 (120685877188632) false = box21995_15_gram422_left := by decide +kernel

private def box21995_15_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram422_run0 0 0 1 11 (120685877188632) true).map Grid.toRows)
private def box21995_15_gram422_right : Option (Grid 12) := box21995_15_gram422_rightRows.map Grid.ofRows
private theorem box21995_15_gram422_right_eq : splitChild? row21995Orientation.signs box21995_15_gram422_run0 0 0 1 11 (120685877188632) true = box21995_15_gram422_right := by decide +kernel

private def box21995_15_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram422_left.bind (run row21995Orientation.signs 15 0x40b1b690b46060b2b69060b2b690908360b2b69098b380b3b351b251b051))).map Grid.toRows)
private def box21995_15_gram423_run0 : Option (Grid 12) := box21995_15_gram423_run0Rows.map Grid.ofRows
private theorem box21995_15_gram423_run0_eq : (box21995_15_gram422_left.bind (run row21995Orientation.signs 15 0x40b1b690b46060b2b69060b2b690908360b2b69098b380b3b351b251b051)) = box21995_15_gram423_run0 := by decide +kernel

private theorem box21995_15_gram423_run : box21995_15_gram422_left.bind (run row21995Orientation.signs 15 0x40b1b690b46060b2b69060b2b690908360b2b69098b380b3b351b251b051) = box21995_15_gram423_run0 :=
  box21995_15_gram423_run0_eq

private def box21995_15_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram423_run0 0 0 0 5 (201640992974081) false).map Grid.toRows)
private def box21995_15_gram423_left : Option (Grid 12) := box21995_15_gram423_leftRows.map Grid.ofRows
private theorem box21995_15_gram423_left_eq : splitChild? row21995Orientation.signs box21995_15_gram423_run0 0 0 0 5 (201640992974081) false = box21995_15_gram423_left := by decide +kernel

private def box21995_15_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram423_run0 0 0 0 5 (201640992974081) true).map Grid.toRows)
private def box21995_15_gram423_right : Option (Grid 12) := box21995_15_gram423_rightRows.map Grid.ofRows
private theorem box21995_15_gram423_right_eq : splitChild? row21995Orientation.signs box21995_15_gram423_run0 0 0 0 5 (201640992974081) true = box21995_15_gram423_right := by decide +kernel

private def box21995_15_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram423_left.bind (run row21995Orientation.signs 32 0x20a770a2a072a2b1a0b1a271a1b071baa087a194a094a1647052a8327532a3b0a6909460b7207385a094a0b140b1a091b4609460a187a164a2b38253815361b260b27052753240b191b0b690a690b490b460946071203210a3b8a087738590838053a8b2a0b260b2705275327132703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_15_gram424_run0 : Option (Grid 12) := box21995_15_gram424_run0Rows.map Grid.ofRows
private theorem box21995_15_gram424_run0_eq : (box21995_15_gram423_left.bind (run row21995Orientation.signs 32 0x20a770a2a072a2b1a0b1a271a1b071baa087a194a094a1647052a8327532a3b0a6909460b7207385a094a0b140b1a091b4609460a187a164a2b38253815361b260b27052753240b191b0b690a690b490b460946071203210a3b8a087738590838053a8b2a0b260b2705275327132703240b1b351b251b051b460325021505310)) = box21995_15_gram424_run0 := by decide +kernel

private def box21995_15_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram424_run0.bind (run row21995Orientation.signs 32 0x20a770a2a072a2b1a0b1a271a1b071baa087a194a094a1647052a8327532a3b0a6909460b7207385a094a0b140b1a091b4609460a187a164a2b38253815361b2))).map Grid.toRows)
private def box21995_15_gram424_run32 : Option (Grid 12) := box21995_15_gram424_run32Rows.map Grid.ofRows
private theorem box21995_15_gram424_run32_eq : (box21995_15_gram424_run0.bind (run row21995Orientation.signs 32 0x20a770a2a072a2b1a0b1a271a1b071baa087a194a094a1647052a8327532a3b0a6909460b7207385a094a0b140b1a091b4609460a187a164a2b38253815361b2)) = box21995_15_gram424_run32 := by decide +kernel

private theorem box21995_15_gram424_run : box21995_15_gram423_left.bind (run row21995Orientation.signs 64 0x20a770a2a072a2b1a0b1a271a1b071baa087a194a094a1647052a8327532a3b0a6909460b7207385a094a0b140b1a091b4609460a187a164a2b38253815361b260b27052753240b191b0b690a690b490b460946071203210a3b8a087738590838053a8b2a0b260b2705275327132703240b1b351b251b051b460325021505310) = box21995_15_gram424_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0x20a770a2a072a2b1a0b1a271a1b071baa087a194a094a1647052a8327532a3b0a6909460b7207385a094a0b140b1a091b4609460a187a164a2b38253815361b260b27052753240b191b0b690a690b490b460946071203210a3b8a087738590838053a8b2a0b260b2705275327132703240b1b351b251b051b460325021505310 box21995_15_gram424_run0_eq (box21995_15_gram424_run32_eq)

def box21995_15_gram424 : Tree 12 := .close 64 0x20a770a2a072a2b1a0b1a271a1b071baa087a194a094a1647052a8327532a3b0a6909460b7207385a094a0b140b1a091b4609460a187a164a2b38253815361b260b27052753240b191b0b690a690b490b460946071203210a3b8a087738590838053a8b2a0b260b2705275327132703240b1b351b251b051b460325021505310
private theorem box21995_15_gram424_checked : box21995_15_gram424.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram423_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram424_run (by decide +kernel)

private def box21995_15_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram423_right.bind (run row21995Orientation.signs 32 0xb7a1b741b4a074ba71baa187a194a0728132a2b1a271a821b721b460946071baa194a16461b260b240b1b690a690b4609460b720a197a097a087a2b3825360b27052753240b1978191b0b690b490b460946081307120321097b8a3b8738598b380b390838053a8b260b275327132703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_15_gram425_run0 : Option (Grid 12) := box21995_15_gram425_run0Rows.map Grid.ofRows
private theorem box21995_15_gram425_run0_eq : (box21995_15_gram423_right.bind (run row21995Orientation.signs 32 0xb7a1b741b4a074ba71baa187a194a0728132a2b1a271a821b721b460946071baa194a16461b260b240b1b690a690b4609460b720a197a097a087a2b3825360b27052753240b1978191b0b690b490b460946081307120321097b8a3b8738598b380b390838053a8b260b275327132703240b1b351b251b051b460325021505310)) = box21995_15_gram425_run0 := by decide +kernel

private def box21995_15_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram425_run0.bind (run row21995Orientation.signs 32 0xb7a1b741b4a074ba71baa187a194a0728132a2b1a271a821b721b460946071baa194a16461b260b240b1b690a690b4609460b720a197a097a087a2b3825360b2))).map Grid.toRows)
private def box21995_15_gram425_run32 : Option (Grid 12) := box21995_15_gram425_run32Rows.map Grid.ofRows
private theorem box21995_15_gram425_run32_eq : (box21995_15_gram425_run0.bind (run row21995Orientation.signs 32 0xb7a1b741b4a074ba71baa187a194a0728132a2b1a271a821b721b460946071baa194a16461b260b240b1b690a690b4609460b720a197a097a087a2b3825360b2)) = box21995_15_gram425_run32 := by decide +kernel

private theorem box21995_15_gram425_run : box21995_15_gram423_right.bind (run row21995Orientation.signs 64 0xb7a1b741b4a074ba71baa187a194a0728132a2b1a271a821b721b460946071baa194a16461b260b240b1b690a690b4609460b720a197a097a087a2b3825360b27052753240b1978191b0b690b490b460946081307120321097b8a3b8738598b380b390838053a8b260b275327132703240b1b351b251b051b460325021505310) = box21995_15_gram425_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0xb7a1b741b4a074ba71baa187a194a0728132a2b1a271a821b721b460946071baa194a16461b260b240b1b690a690b4609460b720a197a097a087a2b3825360b27052753240b1978191b0b690b490b460946081307120321097b8a3b8738598b380b390838053a8b260b275327132703240b1b351b251b051b460325021505310 box21995_15_gram425_run0_eq (box21995_15_gram425_run32_eq)

def box21995_15_gram425 : Tree 12 := .close 64 0xb7a1b741b4a074ba71baa187a194a0728132a2b1a271a821b721b460946071baa194a16461b260b240b1b690a690b4609460b720a197a097a087a2b3825360b27052753240b1978191b0b690b490b460946081307120321097b8a3b8738598b380b390838053a8b260b275327132703240b1b351b251b051b460325021505310
private theorem box21995_15_gram425_checked : box21995_15_gram425.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram423_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram425_run (by decide +kernel)

def box21995_15_gram423 : Tree 12 := .split 15 0x40b1b690b46060b2b69060b2b690908360b2b69098b380b3b351b251b051 0 5 (201640992974081) box21995_15_gram424 box21995_15_gram425
private theorem box21995_15_gram423_checked : box21995_15_gram423.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram422_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram423_run box21995_15_gram423_left_eq box21995_15_gram423_right_eq box21995_15_gram424_checked box21995_15_gram425_checked

private def box21995_15_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram422_right.bind (run row21995Orientation.signs 11 0xb69060b2b690908360b2b69098b380b3b351b251b051))).map Grid.toRows)
private def box21995_15_gram426_run0 : Option (Grid 12) := box21995_15_gram426_run0Rows.map Grid.ofRows
private theorem box21995_15_gram426_run0_eq : (box21995_15_gram422_right.bind (run row21995Orientation.signs 11 0xb69060b2b690908360b2b69098b380b3b351b251b051)) = box21995_15_gram426_run0 := by decide +kernel

private theorem box21995_15_gram426_run : box21995_15_gram422_right.bind (run row21995Orientation.signs 11 0xb69060b2b690908360b2b69098b380b3b351b251b051) = box21995_15_gram426_run0 :=
  box21995_15_gram426_run0_eq

private def box21995_15_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram426_run0 0 0 0 5 (201640992974081) false).map Grid.toRows)
private def box21995_15_gram426_left : Option (Grid 12) := box21995_15_gram426_leftRows.map Grid.ofRows
private theorem box21995_15_gram426_left_eq : splitChild? row21995Orientation.signs box21995_15_gram426_run0 0 0 0 5 (201640992974081) false = box21995_15_gram426_left := by decide +kernel

private def box21995_15_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram426_run0 0 0 0 5 (201640992974081) true).map Grid.toRows)
private def box21995_15_gram426_right : Option (Grid 12) := box21995_15_gram426_rightRows.map Grid.ofRows
private theorem box21995_15_gram426_right_eq : splitChild? row21995Orientation.signs box21995_15_gram426_run0 0 0 0 5 (201640992974081) true = box21995_15_gram426_right := by decide +kernel

private def box21995_15_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram426_left.bind (run row21995Orientation.signs 32 0x90a4a072a2b140b1b471a271b721b460946074ba71baa197a194a16461b260b240919781b690a690b4609460b720a097a087a2b3815360b270527532713274914091978191b0b690946071203210a3b997b8738598b385b39083805360b27132703240b1b351b251b051b46021505310))).map Grid.toRows)
private def box21995_15_gram427_run0 : Option (Grid 12) := box21995_15_gram427_run0Rows.map Grid.ofRows
private theorem box21995_15_gram427_run0_eq : (box21995_15_gram426_left.bind (run row21995Orientation.signs 32 0x90a4a072a2b140b1b471a271b721b460946074ba71baa197a194a16461b260b240919781b690a690b4609460b720a097a087a2b3815360b270527532713274914091978191b0b690946071203210a3b997b8738598b385b39083805360b27132703240b1b351b251b051b46021505310)) = box21995_15_gram427_run0 := by decide +kernel

private def box21995_15_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram427_run0.bind (run row21995Orientation.signs 24 0x90a4a072a2b140b1b471a271b721b460946074ba71baa197a194a16461b260b240919781b690a690b4609460b720a097))).map Grid.toRows)
private def box21995_15_gram427_run32 : Option (Grid 12) := box21995_15_gram427_run32Rows.map Grid.ofRows
private theorem box21995_15_gram427_run32_eq : (box21995_15_gram427_run0.bind (run row21995Orientation.signs 24 0x90a4a072a2b140b1b471a271b721b460946074ba71baa197a194a16461b260b240919781b690a690b4609460b720a097)) = box21995_15_gram427_run32 := by decide +kernel

private theorem box21995_15_gram427_run : box21995_15_gram426_left.bind (run row21995Orientation.signs 56 0x90a4a072a2b140b1b471a271b721b460946074ba71baa197a194a16461b260b240919781b690a690b4609460b720a097a087a2b3815360b270527532713274914091978191b0b690946071203210a3b997b8738598b385b39083805360b27132703240b1b351b251b051b46021505310) = box21995_15_gram427_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0x90a4a072a2b140b1b471a271b721b460946074ba71baa197a194a16461b260b240919781b690a690b4609460b720a097a087a2b3815360b270527532713274914091978191b0b690946071203210a3b997b8738598b385b39083805360b27132703240b1b351b251b051b46021505310 box21995_15_gram427_run0_eq (box21995_15_gram427_run32_eq)

def box21995_15_gram427 : Tree 12 := .close 56 0x90a4a072a2b140b1b471a271b721b460946074ba71baa197a194a16461b260b240919781b690a690b4609460b720a097a087a2b3815360b270527532713274914091978191b0b690946071203210a3b997b8738598b385b39083805360b27132703240b1b351b251b051b46021505310
private theorem box21995_15_gram427_checked : box21995_15_gram427.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram426_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram427_run (by decide +kernel)

private def box21995_15_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram426_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa19771a4a194a16474919781a6909460b72074baa197a097a087815361b260b27052753271324091978191b0b690b49094608130b7207120321097b8738598b385b39083805360b27052753271327032a2b140b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_15_gram428_run0 : Option (Grid 12) := box21995_15_gram428_run0Rows.map Grid.ofRows
private theorem box21995_15_gram428_run0_eq : (box21995_15_gram426_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa19771a4a194a16474919781a6909460b72074baa197a097a087815361b260b27052753271324091978191b0b690b49094608130b7207120321097b8738598b385b39083805360b27052753271327032a2b140b1b351b251b051b460325021505310)) = box21995_15_gram428_run0 := by decide +kernel

private def box21995_15_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram428_run0.bind (run row21995Orientation.signs 22 0xa072a2b1a0b1a27171baa19771a4a194a16474919781a6909460b72074baa197a097a087815361b260b27052))).map Grid.toRows)
private def box21995_15_gram428_run32 : Option (Grid 12) := box21995_15_gram428_run32Rows.map Grid.ofRows
private theorem box21995_15_gram428_run32_eq : (box21995_15_gram428_run0.bind (run row21995Orientation.signs 22 0xa072a2b1a0b1a27171baa19771a4a194a16474919781a6909460b72074baa197a097a087815361b260b27052)) = box21995_15_gram428_run32 := by decide +kernel

private theorem box21995_15_gram428_run : box21995_15_gram426_right.bind (run row21995Orientation.signs 54 0xa072a2b1a0b1a27171baa19771a4a194a16474919781a6909460b72074baa197a097a087815361b260b27052753271324091978191b0b690b49094608130b7207120321097b8738598b385b39083805360b27052753271327032a2b140b1b351b251b051b460325021505310) = box21995_15_gram428_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0xa072a2b1a0b1a27171baa19771a4a194a16474919781a6909460b72074baa197a097a087815361b260b27052753271324091978191b0b690b49094608130b7207120321097b8738598b385b39083805360b27052753271327032a2b140b1b351b251b051b460325021505310 box21995_15_gram428_run0_eq (box21995_15_gram428_run32_eq)

def box21995_15_gram428 : Tree 12 := .close 54 0xa072a2b1a0b1a27171baa19771a4a194a16474919781a6909460b72074baa197a097a087815361b260b27052753271324091978191b0b690b49094608130b7207120321097b8738598b385b39083805360b27052753271327032a2b140b1b351b251b051b460325021505310
private theorem box21995_15_gram428_checked : box21995_15_gram428.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram426_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram428_run (by decide +kernel)

def box21995_15_gram426 : Tree 12 := .split 11 0xb69060b2b690908360b2b69098b380b3b351b251b051 0 5 (201640992974081) box21995_15_gram427 box21995_15_gram428
private theorem box21995_15_gram426_checked : box21995_15_gram426.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram422_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram426_run box21995_15_gram426_left_eq box21995_15_gram426_right_eq box21995_15_gram427_checked box21995_15_gram428_checked

def box21995_15_gram422 : Tree 12 := .split 7 0x7385753232107385805321505310 1 11 (120685877188632) box21995_15_gram423 box21995_15_gram426
private theorem box21995_15_gram422_checked : box21995_15_gram422.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram421_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram422_run box21995_15_gram422_left_eq box21995_15_gram422_right_eq box21995_15_gram423_checked box21995_15_gram426_checked

private def box21995_15_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram421_right.bind (run row21995Orientation.signs 9 0x90837532738598b38053b351325021505310))).map Grid.toRows)
private def box21995_15_gram429_run0 : Option (Grid 12) := box21995_15_gram429_run0Rows.map Grid.ofRows
private theorem box21995_15_gram429_run0_eq : (box21995_15_gram421_right.bind (run row21995Orientation.signs 9 0x90837532738598b38053b351325021505310)) = box21995_15_gram429_run0 := by decide +kernel

private theorem box21995_15_gram429_run : box21995_15_gram421_right.bind (run row21995Orientation.signs 9 0x90837532738598b38053b351325021505310) = box21995_15_gram429_run0 :=
  box21995_15_gram429_run0_eq

private def box21995_15_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram429_run0 0 0 1 11 (120685877188632) false).map Grid.toRows)
private def box21995_15_gram429_left : Option (Grid 12) := box21995_15_gram429_leftRows.map Grid.ofRows
private theorem box21995_15_gram429_left_eq : splitChild? row21995Orientation.signs box21995_15_gram429_run0 0 0 1 11 (120685877188632) false = box21995_15_gram429_left := by decide +kernel

private def box21995_15_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram429_run0 0 0 1 11 (120685877188632) true).map Grid.toRows)
private def box21995_15_gram429_right : Option (Grid 12) := box21995_15_gram429_rightRows.map Grid.ofRows
private theorem box21995_15_gram429_right_eq : splitChild? row21995Orientation.signs box21995_15_gram429_run0 0 0 1 11 (120685877188632) true = box21995_15_gram429_right := by decide +kernel

private def box21995_15_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram429_left.bind (run row21995Orientation.signs 28 0xb69060b240b1b460849340b143b0b690b460946060b240b1b690b46060b240b1b690b490b4609460908360b2b69080b3b253b351b251b051))).map Grid.toRows)
private def box21995_15_gram430_run0 : Option (Grid 12) := box21995_15_gram430_run0Rows.map Grid.ofRows
private theorem box21995_15_gram430_run0_eq : (box21995_15_gram429_left.bind (run row21995Orientation.signs 28 0xb69060b240b1b460849340b143b0b690b460946060b240b1b690b46060b240b1b690b490b4609460908360b2b69080b3b253b351b251b051)) = box21995_15_gram430_run0 := by decide +kernel

private theorem box21995_15_gram430_run : box21995_15_gram429_left.bind (run row21995Orientation.signs 28 0xb69060b240b1b460849340b143b0b690b460946060b240b1b690b46060b240b1b690b490b4609460908360b2b69080b3b253b351b251b051) = box21995_15_gram430_run0 :=
  box21995_15_gram430_run0_eq

private def box21995_15_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram430_run0 0 0 0 5 (207012902757653) false).map Grid.toRows)
private def box21995_15_gram430_left : Option (Grid 12) := box21995_15_gram430_leftRows.map Grid.ofRows
private theorem box21995_15_gram430_left_eq : splitChild? row21995Orientation.signs box21995_15_gram430_run0 0 0 0 5 (207012902757653) false = box21995_15_gram430_left := by decide +kernel

private def box21995_15_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram430_run0 0 0 0 5 (207012902757653) true).map Grid.toRows)
private def box21995_15_gram430_right : Option (Grid 12) := box21995_15_gram430_rightRows.map Grid.ofRows
private theorem box21995_15_gram430_right_eq : splitChild? row21995Orientation.signs box21995_15_gram430_run0 0 0 0 5 (207012902757653) true = box21995_15_gram430_right := by decide +kernel

private def box21995_15_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram430_left.bind (run row21995Orientation.signs 32 0x90a4a072a2b140b1a271a1b0b4a0b460946071baa087a194a094a85460b270527532a5b154b140b18491a09191b0b4a0b690a190b4609460b72084baa0877385a164a5b3a2b39083815361b260b27052753240b191b0b690a690b490b460946071203210a3b8a087738598b385b380b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_15_gram431_run0 : Option (Grid 12) := box21995_15_gram431_run0Rows.map Grid.ofRows
private theorem box21995_15_gram431_run0_eq : (box21995_15_gram430_left.bind (run row21995Orientation.signs 32 0x90a4a072a2b140b1a271a1b0b4a0b460946071baa087a194a094a85460b270527532a5b154b140b18491a09191b0b4a0b690a190b4609460b72084baa0877385a164a5b3a2b39083815361b260b27052753240b191b0b690a690b490b460946071203210a3b8a087738598b385b380b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310)) = box21995_15_gram431_run0 := by decide +kernel

private def box21995_15_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram431_run0.bind (run row21995Orientation.signs 32 0x90a4a072a2b140b1a271a1b0b4a0b460946071baa087a194a094a85460b270527532a5b154b140b18491a09191b0b4a0b690a190b4609460b72084baa0877385a164a5b3a2b39083815361b260b27052))).map Grid.toRows)
private def box21995_15_gram431_run32 : Option (Grid 12) := box21995_15_gram431_run32Rows.map Grid.ofRows
private theorem box21995_15_gram431_run32_eq : (box21995_15_gram431_run0.bind (run row21995Orientation.signs 32 0x90a4a072a2b140b1a271a1b0b4a0b460946071baa087a194a094a85460b270527532a5b154b140b18491a09191b0b4a0b690a190b4609460b72084baa0877385a164a5b3a2b39083815361b260b27052)) = box21995_15_gram431_run32 := by decide +kernel

private def box21995_15_gram431_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram431_run32.bind (run row21995Orientation.signs 8 0x90a4a072a2b140b1a271a1b0b4a0b460))).map Grid.toRows)
private def box21995_15_gram431_run64 : Option (Grid 12) := box21995_15_gram431_run64Rows.map Grid.ofRows
private theorem box21995_15_gram431_run64_eq : (box21995_15_gram431_run32.bind (run row21995Orientation.signs 8 0x90a4a072a2b140b1a271a1b0b4a0b460)) = box21995_15_gram431_run64 := by decide +kernel

private theorem box21995_15_gram431_run : box21995_15_gram430_left.bind (run row21995Orientation.signs 72 0x90a4a072a2b140b1a271a1b0b4a0b460946071baa087a194a094a85460b270527532a5b154b140b18491a09191b0b4a0b690a190b4609460b72084baa0877385a164a5b3a2b39083815361b260b27052753240b191b0b690a690b490b460946071203210a3b8a087738598b385b380b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310) = box21995_15_gram431_run64 :=
  run_from_eq row21995Orientation.signs 32 40 0x90a4a072a2b140b1a271a1b0b4a0b460946071baa087a194a094a85460b270527532a5b154b140b18491a09191b0b4a0b690a190b4609460b72084baa0877385a164a5b3a2b39083815361b260b27052753240b191b0b690a690b490b460946071203210a3b8a087738598b385b380b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310 box21995_15_gram431_run0_eq (run_from_eq row21995Orientation.signs 32 8 0x90a4a072a2b140b1a271a1b0b4a0b460946071baa087a194a094a85460b270527532a5b154b140b18491a09191b0b4a0b690a190b4609460b72084baa0877385a164a5b3a2b39083815361b260b27052 box21995_15_gram431_run32_eq (box21995_15_gram431_run64_eq))

def box21995_15_gram431 : Tree 12 := .close 72 0x90a4a072a2b140b1a271a1b0b4a0b460946071baa087a194a094a85460b270527532a5b154b140b18491a09191b0b4a0b690a190b4609460b72084baa0877385a164a5b3a2b39083815361b260b27052753240b191b0b690a690b490b460946071203210a3b8a087738598b385b380b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310
private theorem box21995_15_gram431_checked : box21995_15_gram431.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram430_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram431_run (by decide +kernel)

private def box21995_15_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram430_right.bind (run row21995Orientation.signs 32 0xb7a1b75171baa187a194a821b72191b0946071baa194a164a2b39083825361b260b240b1b78191b0b4a0b690a690b490a19094608130b7207120a3b8a08780b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_15_gram432_run0 : Option (Grid 12) := box21995_15_gram432_run0Rows.map Grid.ofRows
private theorem box21995_15_gram432_run0_eq : (box21995_15_gram430_right.bind (run row21995Orientation.signs 32 0xb7a1b75171baa187a194a821b72191b0946071baa194a164a2b39083825361b260b240b1b78191b0b4a0b690a690b490a19094608130b7207120a3b8a08780b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310)) = box21995_15_gram432_run0 := by decide +kernel

private def box21995_15_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram432_run0.bind (run row21995Orientation.signs 16 0xb7a1b75171baa187a194a821b72191b0946071baa194a164a2b39083825361b2))).map Grid.toRows)
private def box21995_15_gram432_run32 : Option (Grid 12) := box21995_15_gram432_run32Rows.map Grid.ofRows
private theorem box21995_15_gram432_run32_eq : (box21995_15_gram432_run0.bind (run row21995Orientation.signs 16 0xb7a1b75171baa187a194a821b72191b0946071baa194a164a2b39083825361b2)) = box21995_15_gram432_run32 := by decide +kernel

private theorem box21995_15_gram432_run : box21995_15_gram430_right.bind (run row21995Orientation.signs 48 0xb7a1b75171baa187a194a821b72191b0946071baa194a164a2b39083825361b260b240b1b78191b0b4a0b690a690b490a19094608130b7207120a3b8a08780b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310) = box21995_15_gram432_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xb7a1b75171baa187a194a821b72191b0946071baa194a164a2b39083825361b260b240b1b78191b0b4a0b690a690b490a19094608130b7207120a3b8a08780b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310 box21995_15_gram432_run0_eq (box21995_15_gram432_run32_eq)

def box21995_15_gram432 : Tree 12 := .close 48 0xb7a1b75171baa187a194a821b72191b0946071baa194a164a2b39083825361b260b240b1b78191b0b4a0b690a690b490a19094608130b7207120a3b8a08780b390838053a8b2a0b260b270527532703240b1b351b251b051b460325021505310
private theorem box21995_15_gram432_checked : box21995_15_gram432.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram430_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram432_run (by decide +kernel)

def box21995_15_gram430 : Tree 12 := .split 28 0xb69060b240b1b460849340b143b0b690b460946060b240b1b690b46060b240b1b690b490b4609460908360b2b69080b3b253b351b251b051 0 5 (207012902757653) box21995_15_gram431 box21995_15_gram432
private theorem box21995_15_gram430_checked : box21995_15_gram430.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram429_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram430_run box21995_15_gram430_left_eq box21995_15_gram430_right_eq box21995_15_gram431_checked box21995_15_gram432_checked

private def box21995_15_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram429_right.bind (run row21995Orientation.signs 32 0x40919460409194604091a6b0946060b24091b690946060b2409184b6b690b460946060b2409191b0b690946086b9a0b9908360b2b69097b8a3b8738585b380b3b253a8b2b351b251b051))).map Grid.toRows)
private def box21995_15_gram433_run0 : Option (Grid 12) := box21995_15_gram433_run0Rows.map Grid.ofRows
private theorem box21995_15_gram433_run0_eq : (box21995_15_gram429_right.bind (run row21995Orientation.signs 32 0x40919460409194604091a6b0946060b24091b690946060b2409184b6b690b460946060b2409191b0b690946086b9a0b9908360b2b69097b8a3b8738585b380b3b253a8b2b351b251b051)) = box21995_15_gram433_run0 := by decide +kernel

private def box21995_15_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram433_run0.bind (run row21995Orientation.signs 5 0x40919460409194604091))).map Grid.toRows)
private def box21995_15_gram433_run32 : Option (Grid 12) := box21995_15_gram433_run32Rows.map Grid.ofRows
private theorem box21995_15_gram433_run32_eq : (box21995_15_gram433_run0.bind (run row21995Orientation.signs 5 0x40919460409194604091)) = box21995_15_gram433_run32 := by decide +kernel

private theorem box21995_15_gram433_run : box21995_15_gram429_right.bind (run row21995Orientation.signs 37 0x40919460409194604091a6b0946060b24091b690946060b2409184b6b690b460946060b2409191b0b690946086b9a0b9908360b2b69097b8a3b8738585b380b3b253a8b2b351b251b051) = box21995_15_gram433_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0x40919460409194604091a6b0946060b24091b690946060b2409184b6b690b460946060b2409191b0b690946086b9a0b9908360b2b69097b8a3b8738585b380b3b253a8b2b351b251b051 box21995_15_gram433_run0_eq (box21995_15_gram433_run32_eq)

private def box21995_15_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram433_run32 0 0 0 5 (207012902757653) false).map Grid.toRows)
private def box21995_15_gram433_left : Option (Grid 12) := box21995_15_gram433_leftRows.map Grid.ofRows
private theorem box21995_15_gram433_left_eq : splitChild? row21995Orientation.signs box21995_15_gram433_run32 0 0 0 5 (207012902757653) false = box21995_15_gram433_left := by decide +kernel

private def box21995_15_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram433_run32 0 0 0 5 (207012902757653) true).map Grid.toRows)
private def box21995_15_gram433_right : Option (Grid 12) := box21995_15_gram433_rightRows.map Grid.ofRows
private theorem box21995_15_gram433_right_eq : splitChild? row21995Orientation.signs box21995_15_gram433_run32 0 0 0 5 (207012902757653) true = box21995_15_gram433_right := by decide +kernel

private def box21995_15_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram433_left.bind (run row21995Orientation.signs 32 0x90a4a072a2b1a0b140b1a271b4a0b460946071baa197a097a194a164a2b3908361b260b271324091978191b0b690a6909460b72071203210738598b380b3908381538053a0b260b270527532713270324091b351b251b0519460325021505310))).map Grid.toRows)
private def box21995_15_gram434_run0 : Option (Grid 12) := box21995_15_gram434_run0Rows.map Grid.ofRows
private theorem box21995_15_gram434_run0_eq : (box21995_15_gram433_left.bind (run row21995Orientation.signs 32 0x90a4a072a2b1a0b140b1a271b4a0b460946071baa197a097a194a164a2b3908361b260b271324091978191b0b690a6909460b72071203210738598b380b3908381538053a0b260b270527532713270324091b351b251b0519460325021505310)) = box21995_15_gram434_run0 := by decide +kernel

private def box21995_15_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram434_run0.bind (run row21995Orientation.signs 16 0x90a4a072a2b1a0b140b1a271b4a0b460946071baa197a097a194a164a2b39083))).map Grid.toRows)
private def box21995_15_gram434_run32 : Option (Grid 12) := box21995_15_gram434_run32Rows.map Grid.ofRows
private theorem box21995_15_gram434_run32_eq : (box21995_15_gram434_run0.bind (run row21995Orientation.signs 16 0x90a4a072a2b1a0b140b1a271b4a0b460946071baa197a097a194a164a2b39083)) = box21995_15_gram434_run32 := by decide +kernel

private theorem box21995_15_gram434_run : box21995_15_gram433_left.bind (run row21995Orientation.signs 48 0x90a4a072a2b1a0b140b1a271b4a0b460946071baa197a097a194a164a2b3908361b260b271324091978191b0b690a6909460b72071203210738598b380b3908381538053a0b260b270527532713270324091b351b251b0519460325021505310) = box21995_15_gram434_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0x90a4a072a2b1a0b140b1a271b4a0b460946071baa197a097a194a164a2b3908361b260b271324091978191b0b690a6909460b72071203210738598b380b3908381538053a0b260b270527532713270324091b351b251b0519460325021505310 box21995_15_gram434_run0_eq (box21995_15_gram434_run32_eq)

def box21995_15_gram434 : Tree 12 := .close 48 0x90a4a072a2b1a0b140b1a271b4a0b460946071baa197a097a194a164a2b3908361b260b271324091978191b0b690a6909460b72071203210738598b380b3908381538053a0b260b270527532713270324091b351b251b0519460325021505310
private theorem box21995_15_gram434_checked : box21995_15_gram434.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram433_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram434_run (by decide +kernel)

private def box21995_15_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram433_right.bind (run row21995Orientation.signs 32 0xa094a072a2b140b1a271a9b0a1b0b4a094a0b460946071baa197a087a194a094a164a064908361b260b27052a842b7327532713242b184914091978191b0b4a0b690a690b4909460a640b7207120321084baa0b997b8738598b385b3a2b380b39083b253825381538053a0b260b27532703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_15_gram435_run0 : Option (Grid 12) := box21995_15_gram435_run0Rows.map Grid.ofRows
private theorem box21995_15_gram435_run0_eq : (box21995_15_gram433_right.bind (run row21995Orientation.signs 32 0xa094a072a2b140b1a271a9b0a1b0b4a094a0b460946071baa197a087a194a094a164a064908361b260b27052a842b7327532713242b184914091978191b0b4a0b690a690b4909460a640b7207120321084baa0b997b8738598b385b3a2b380b39083b253825381538053a0b260b27532703240b1b351b251b051b460325021505310)) = box21995_15_gram435_run0 := by decide +kernel

private def box21995_15_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram435_run0.bind (run row21995Orientation.signs 32 0xa094a072a2b140b1a271a9b0a1b0b4a094a0b460946071baa197a087a194a094a164a064908361b260b27052a842b7327532713242b184914091978191b0b4a0b690))).map Grid.toRows)
private def box21995_15_gram435_run32 : Option (Grid 12) := box21995_15_gram435_run32Rows.map Grid.ofRows
private theorem box21995_15_gram435_run32_eq : (box21995_15_gram435_run0.bind (run row21995Orientation.signs 32 0xa094a072a2b140b1a271a9b0a1b0b4a094a0b460946071baa197a087a194a094a164a064908361b260b27052a842b7327532713242b184914091978191b0b4a0b690)) = box21995_15_gram435_run32 := by decide +kernel

private def box21995_15_gram435_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram435_run32.bind (run row21995Orientation.signs 1 0xa094))).map Grid.toRows)
private def box21995_15_gram435_run64 : Option (Grid 12) := box21995_15_gram435_run64Rows.map Grid.ofRows
private theorem box21995_15_gram435_run64_eq : (box21995_15_gram435_run32.bind (run row21995Orientation.signs 1 0xa094)) = box21995_15_gram435_run64 := by decide +kernel

private theorem box21995_15_gram435_run : box21995_15_gram433_right.bind (run row21995Orientation.signs 65 0xa094a072a2b140b1a271a9b0a1b0b4a094a0b460946071baa197a087a194a094a164a064908361b260b27052a842b7327532713242b184914091978191b0b4a0b690a690b4909460a640b7207120321084baa0b997b8738598b385b3a2b380b39083b253825381538053a0b260b27532703240b1b351b251b051b460325021505310) = box21995_15_gram435_run64 :=
  run_from_eq row21995Orientation.signs 32 33 0xa094a072a2b140b1a271a9b0a1b0b4a094a0b460946071baa197a087a194a094a164a064908361b260b27052a842b7327532713242b184914091978191b0b4a0b690a690b4909460a640b7207120321084baa0b997b8738598b385b3a2b380b39083b253825381538053a0b260b27532703240b1b351b251b051b460325021505310 box21995_15_gram435_run0_eq (run_from_eq row21995Orientation.signs 32 1 0xa094a072a2b140b1a271a9b0a1b0b4a094a0b460946071baa197a087a194a094a164a064908361b260b27052a842b7327532713242b184914091978191b0b4a0b690 box21995_15_gram435_run32_eq (box21995_15_gram435_run64_eq))

def box21995_15_gram435 : Tree 12 := .close 65 0xa094a072a2b140b1a271a9b0a1b0b4a094a0b460946071baa197a087a194a094a164a064908361b260b27052a842b7327532713242b184914091978191b0b4a0b690a690b4909460a640b7207120321084baa0b997b8738598b385b3a2b380b39083b253825381538053a0b260b27532703240b1b351b251b051b460325021505310
private theorem box21995_15_gram435_checked : box21995_15_gram435.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram433_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram435_run (by decide +kernel)

def box21995_15_gram433 : Tree 12 := .split 37 0x40919460409194604091a6b0946060b24091b690946060b2409184b6b690b460946060b2409191b0b690946086b9a0b9908360b2b69097b8a3b8738585b380b3b253a8b2b351b251b051 0 5 (207012902757653) box21995_15_gram434 box21995_15_gram435
private theorem box21995_15_gram433_checked : box21995_15_gram433.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram429_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram433_run box21995_15_gram433_left_eq box21995_15_gram433_right_eq box21995_15_gram434_checked box21995_15_gram435_checked

def box21995_15_gram429 : Tree 12 := .split 9 0x90837532738598b38053b351325021505310 1 11 (120685877188632) box21995_15_gram430 box21995_15_gram433
private theorem box21995_15_gram429_checked : box21995_15_gram429.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram421_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram429_run box21995_15_gram429_left_eq box21995_15_gram429_right_eq box21995_15_gram430_checked box21995_15_gram433_checked

def box21995_15_gram421 : Tree 12 := .split 0 0x0 0 5 (204326947865867) box21995_15_gram422 box21995_15_gram429
theorem box21995_15_gram421_checked : box21995_15_gram421.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram420_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram421_run box21995_15_gram421_left_eq box21995_15_gram421_right_eq box21995_15_gram422_checked box21995_15_gram429_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
