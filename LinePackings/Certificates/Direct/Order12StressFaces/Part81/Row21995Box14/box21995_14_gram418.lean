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
private def box21995_14_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram402_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_14_gram418_run0 : Option (Grid 12) := box21995_14_gram418_run0Rows.map Grid.ofRows
private theorem box21995_14_gram418_run0_eq : (box21995_14_gram402_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_14_gram418_run0 := by decide +kernel

private theorem box21995_14_gram418_run : box21995_14_gram402_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_14_gram418_run0 :=
  box21995_14_gram418_run0_eq

private def box21995_14_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram418_run0 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box21995_14_gram418_left : Option (Grid 12) := box21995_14_gram418_leftRows.map Grid.ofRows
private theorem box21995_14_gram418_left_eq : splitChild? row21995Orientation.signs box21995_14_gram418_run0 0 0 0 5 (182474960625252) false = box21995_14_gram418_left := by decide +kernel

private def box21995_14_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram418_run0 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box21995_14_gram418_right : Option (Grid 12) := box21995_14_gram418_rightRows.map Grid.ofRows
private theorem box21995_14_gram418_right_eq : splitChild? row21995Orientation.signs box21995_14_gram418_run0 0 0 0 5 (182474960625252) true = box21995_14_gram418_right := by decide +kernel

private def box21995_14_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram418_left.bind (run row21995Orientation.signs 20 0xb6907385705275327132a08773857532703271203210738590838053a8b27032b051325021505310))).map Grid.toRows)
private def box21995_14_gram419_run0 : Option (Grid 12) := box21995_14_gram419_run0Rows.map Grid.ofRows
private theorem box21995_14_gram419_run0_eq : (box21995_14_gram418_left.bind (run row21995Orientation.signs 20 0xb6907385705275327132a08773857532703271203210738590838053a8b27032b051325021505310)) = box21995_14_gram419_run0 := by decide +kernel

private theorem box21995_14_gram419_run : box21995_14_gram418_left.bind (run row21995Orientation.signs 20 0xb6907385705275327132a08773857532703271203210738590838053a8b27032b051325021505310) = box21995_14_gram419_run0 :=
  box21995_14_gram419_run0_eq

private def box21995_14_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram419_run0 0 0 1 11 (123389752055680) false).map Grid.toRows)
private def box21995_14_gram419_left : Option (Grid 12) := box21995_14_gram419_leftRows.map Grid.ofRows
private theorem box21995_14_gram419_left_eq : splitChild? row21995Orientation.signs box21995_14_gram419_run0 0 0 1 11 (123389752055680) false = box21995_14_gram419_left := by decide +kernel

private def box21995_14_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram419_run0 0 0 1 11 (123389752055680) true).map Grid.toRows)
private def box21995_14_gram419_right : Option (Grid 12) := box21995_14_gram419_rightRows.map Grid.ofRows
private theorem box21995_14_gram419_right_eq : splitChild? row21995Orientation.signs box21995_14_gram419_run0 0 0 1 11 (123389752055680) true = box21995_14_gram419_right := by decide +kernel

private def box21995_14_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram419_left.bind (run row21995Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0b460a16461b2a0b17491a6b0b6909460a164a0b1a6b0a164a0b1a6b0a16461b260b2a0b1a6b0b690a164a06461b260b2a6b0b690a197a097a06460b2a6b0b69097b8a097a06460b29781a6b0b690b72097b8a09798b3b25360b2978191b0b690b720b31097b898b360b290b1b351b251b051))).map Grid.toRows)
private def box21995_14_gram420_run0 : Option (Grid 12) := box21995_14_gram420_run0Rows.map Grid.ofRows
private theorem box21995_14_gram420_run0_eq : (box21995_14_gram419_left.bind (run row21995Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0b460a16461b2a0b17491a6b0b6909460a164a0b1a6b0a164a0b1a6b0a16461b260b2a0b1a6b0b690a164a06461b260b2a6b0b690a197a097a06460b2a6b0b69097b8a097a06460b29781a6b0b690b72097b8a09798b3b25360b2978191b0b690b720b31097b898b360b290b1b351b251b051)) = box21995_14_gram420_run0 := by decide +kernel

private def box21995_14_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram420_run0.bind (run row21995Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0b460a16461b2a0b17491a6b0b6909460a164a0b1a6b0a164a0b1a6b0a16461b260b2a0b1a6b0b690a164a06461b260b2a6b0))).map Grid.toRows)
private def box21995_14_gram420_run32 : Option (Grid 12) := box21995_14_gram420_run32Rows.map Grid.ofRows
private theorem box21995_14_gram420_run32_eq : (box21995_14_gram420_run0.bind (run row21995Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0b460a16461b2a0b17491a6b0b6909460a164a0b1a6b0a164a0b1a6b0a16461b260b2a0b1a6b0b690a164a06461b260b2a6b0)) = box21995_14_gram420_run32 := by decide +kernel

private def box21995_14_gram420_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram420_run32.bind (run row21995Orientation.signs 2 0xa164a0b1))).map Grid.toRows)
private def box21995_14_gram420_run64 : Option (Grid 12) := box21995_14_gram420_run64Rows.map Grid.ofRows
private theorem box21995_14_gram420_run64_eq : (box21995_14_gram420_run32.bind (run row21995Orientation.signs 2 0xa164a0b1)) = box21995_14_gram420_run64 := by decide +kernel

private theorem box21995_14_gram420_run : box21995_14_gram419_left.bind (run row21995Orientation.signs 66 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0b460a16461b2a0b17491a6b0b6909460a164a0b1a6b0a164a0b1a6b0a16461b260b2a0b1a6b0b690a164a06461b260b2a6b0b690a197a097a06460b2a6b0b69097b8a097a06460b29781a6b0b690b72097b8a09798b3b25360b2978191b0b690b720b31097b898b360b290b1b351b251b051) = box21995_14_gram420_run64 :=
  run_from_eq row21995Orientation.signs 32 34 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0b460a16461b2a0b17491a6b0b6909460a164a0b1a6b0a164a0b1a6b0a16461b260b2a0b1a6b0b690a164a06461b260b2a6b0b690a197a097a06460b2a6b0b69097b8a097a06460b29781a6b0b690b72097b8a09798b3b25360b2978191b0b690b720b31097b898b360b290b1b351b251b051 box21995_14_gram420_run0_eq (run_from_eq row21995Orientation.signs 32 2 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0b460a16461b2a0b17491a6b0b6909460a164a0b1a6b0a164a0b1a6b0a16461b260b2a0b1a6b0b690a164a06461b260b2a6b0 box21995_14_gram420_run32_eq (box21995_14_gram420_run64_eq))

private def box21995_14_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram420_run64 0 0 0 5 (179789514513526) false).map Grid.toRows)
private def box21995_14_gram420_left : Option (Grid 12) := box21995_14_gram420_leftRows.map Grid.ofRows
private theorem box21995_14_gram420_left_eq : splitChild? row21995Orientation.signs box21995_14_gram420_run64 0 0 0 5 (179789514513526) false = box21995_14_gram420_left := by decide +kernel

private def box21995_14_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram420_run64 0 0 0 5 (179789514513526) true).map Grid.toRows)
private def box21995_14_gram420_right : Option (Grid 12) := box21995_14_gram420_rightRows.map Grid.ofRows
private theorem box21995_14_gram420_right_eq : splitChild? row21995Orientation.signs box21995_14_gram420_run64 0 0 0 5 (179789514513526) true = box21995_14_gram420_right := by decide +kernel

private def box21995_14_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram420_left.bind (run row21995Orientation.signs 32 0x90649083607240727462803242b140b1769197819871b47194718271976170517641b721752161b0b690b46074ba71baa19771a4a16482b361b260b2b762976276427532813292b142b17691749140919781b4719741b7217321a6b091b061b0b690b46094608130b7207120b310321074ba71baa197a097a16498b382b380b3928390838253805361b260b2b7327132a0b190b1b351b251b0517321a6b0325021505310))).map Grid.toRows)
private def box21995_14_gram421_run0 : Option (Grid 12) := box21995_14_gram421_run0Rows.map Grid.ofRows
private theorem box21995_14_gram421_run0_eq : (box21995_14_gram420_left.bind (run row21995Orientation.signs 32 0x90649083607240727462803242b140b1769197819871b47194718271976170517641b721752161b0b690b46074ba71baa19771a4a16482b361b260b2b762976276427532813292b142b17691749140919781b4719741b7217321a6b091b061b0b690b46094608130b7207120b310321074ba71baa197a097a16498b382b380b3928390838253805361b260b2b7327132a0b190b1b351b251b0517321a6b0325021505310)) = box21995_14_gram421_run0 := by decide +kernel

private def box21995_14_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram421_run0.bind (run row21995Orientation.signs 32 0x90649083607240727462803242b140b1769197819871b47194718271976170517641b721752161b0b690b46074ba71baa19771a4a16482b361b260b2b762976276427532813292b142b17691749140919781b4719741b7217321a6b091b061b0b690b460))).map Grid.toRows)
private def box21995_14_gram421_run32 : Option (Grid 12) := box21995_14_gram421_run32Rows.map Grid.ofRows
private theorem box21995_14_gram421_run32_eq : (box21995_14_gram421_run0.bind (run row21995Orientation.signs 32 0x90649083607240727462803242b140b1769197819871b47194718271976170517641b721752161b0b690b46074ba71baa19771a4a16482b361b260b2b762976276427532813292b142b17691749140919781b4719741b7217321a6b091b061b0b690b460)) = box21995_14_gram421_run32 := by decide +kernel

private def box21995_14_gram421_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram421_run32.bind (run row21995Orientation.signs 18 0x90649083607240727462803242b140b1769197819871b47194718271976170517641b721))).map Grid.toRows)
private def box21995_14_gram421_run64 : Option (Grid 12) := box21995_14_gram421_run64Rows.map Grid.ofRows
private theorem box21995_14_gram421_run64_eq : (box21995_14_gram421_run32.bind (run row21995Orientation.signs 18 0x90649083607240727462803242b140b1769197819871b47194718271976170517641b721)) = box21995_14_gram421_run64 := by decide +kernel

private theorem box21995_14_gram421_run : box21995_14_gram420_left.bind (run row21995Orientation.signs 82 0x90649083607240727462803242b140b1769197819871b47194718271976170517641b721752161b0b690b46074ba71baa19771a4a16482b361b260b2b762976276427532813292b142b17691749140919781b4719741b7217321a6b091b061b0b690b46094608130b7207120b310321074ba71baa197a097a16498b382b380b3928390838253805361b260b2b7327132a0b190b1b351b251b0517321a6b0325021505310) = box21995_14_gram421_run64 :=
  run_from_eq row21995Orientation.signs 32 50 0x90649083607240727462803242b140b1769197819871b47194718271976170517641b721752161b0b690b46074ba71baa19771a4a16482b361b260b2b762976276427532813292b142b17691749140919781b4719741b7217321a6b091b061b0b690b46094608130b7207120b310321074ba71baa197a097a16498b382b380b3928390838253805361b260b2b7327132a0b190b1b351b251b0517321a6b0325021505310 box21995_14_gram421_run0_eq (run_from_eq row21995Orientation.signs 32 18 0x90649083607240727462803242b140b1769197819871b47194718271976170517641b721752161b0b690b46074ba71baa19771a4a16482b361b260b2b762976276427532813292b142b17691749140919781b4719741b7217321a6b091b061b0b690b460 box21995_14_gram421_run32_eq (box21995_14_gram421_run64_eq))

def box21995_14_gram421 : Tree 12 := .close 82 0x90649083607240727462803242b140b1769197819871b47194718271976170517641b721752161b0b690b46074ba71baa19771a4a16482b361b260b2b762976276427532813292b142b17691749140919781b4719741b7217321a6b091b061b0b690b46094608130b7207120b310321074ba71baa197a097a16498b382b380b3928390838253805361b260b2b7327132a0b190b1b351b251b0517321a6b0325021505310
private theorem box21995_14_gram421_checked : box21995_14_gram421.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram420_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram421_run (by decide +kernel)

private def box21995_14_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram420_right.bind (run row21995Orientation.signs 32 0x978198719761764161b0b69074ba71baa197a16461b260b27642813242b174919781b721a6b091b0b690b460b7207120321074ba71baa097a16482b390838253805361b260b2b732b351b251b0517321a6b0325021505310))).map Grid.toRows)
private def box21995_14_gram422_run0 : Option (Grid 12) := box21995_14_gram422_run0Rows.map Grid.ofRows
private theorem box21995_14_gram422_run0_eq : (box21995_14_gram420_right.bind (run row21995Orientation.signs 32 0x978198719761764161b0b69074ba71baa197a16461b260b27642813242b174919781b721a6b091b0b690b460b7207120321074ba71baa097a16482b390838253805361b260b2b732b351b251b0517321a6b0325021505310)) = box21995_14_gram422_run0 := by decide +kernel

private def box21995_14_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram422_run0.bind (run row21995Orientation.signs 12 0x978198719761764161b0b69074ba71baa197a16461b260b2))).map Grid.toRows)
private def box21995_14_gram422_run32 : Option (Grid 12) := box21995_14_gram422_run32Rows.map Grid.ofRows
private theorem box21995_14_gram422_run32_eq : (box21995_14_gram422_run0.bind (run row21995Orientation.signs 12 0x978198719761764161b0b69074ba71baa197a16461b260b2)) = box21995_14_gram422_run32 := by decide +kernel

private theorem box21995_14_gram422_run : box21995_14_gram420_right.bind (run row21995Orientation.signs 44 0x978198719761764161b0b69074ba71baa197a16461b260b27642813242b174919781b721a6b091b0b690b460b7207120321074ba71baa097a16482b390838253805361b260b2b732b351b251b0517321a6b0325021505310) = box21995_14_gram422_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0x978198719761764161b0b69074ba71baa197a16461b260b27642813242b174919781b721a6b091b0b690b460b7207120321074ba71baa097a16482b390838253805361b260b2b732b351b251b0517321a6b0325021505310 box21995_14_gram422_run0_eq (box21995_14_gram422_run32_eq)

def box21995_14_gram422 : Tree 12 := .close 44 0x978198719761764161b0b69074ba71baa197a16461b260b27642813242b174919781b721a6b091b0b690b460b7207120321074ba71baa097a16482b390838253805361b260b2b732b351b251b0517321a6b0325021505310
private theorem box21995_14_gram422_checked : box21995_14_gram422.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram420_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram422_run (by decide +kernel)

def box21995_14_gram420 : Tree 12 := .split 66 0xa164a0b1a6b0a164a0b1a6b0a164a0b1a6b0b460a16461b2a0b17491a6b0b6909460a164a0b1a6b0a164a0b1a6b0a16461b260b2a0b1a6b0b690a164a06461b260b2a6b0b690a197a097a06460b2a6b0b69097b8a097a06460b29781a6b0b690b72097b8a09798b3b25360b2978191b0b690b720b31097b898b360b290b1b351b251b051 0 5 (179789514513526) box21995_14_gram421 box21995_14_gram422
private theorem box21995_14_gram420_checked : box21995_14_gram420.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram419_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram420_run box21995_14_gram420_left_eq box21995_14_gram420_right_eq box21995_14_gram421_checked box21995_14_gram422_checked

private def box21995_14_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram419_right.bind (run row21995Orientation.signs 32 0x71baa164a6b0a0b1b460a097a16461b2a6b0b690a06460b2a6b0b69097b8a197a097a06460b2a6b0b690b72097b8a09798b3b25360b2978191b0b690b720b31098b360b290b1b351b251b051))).map Grid.toRows)
private def box21995_14_gram423_run0 : Option (Grid 12) := box21995_14_gram423_run0Rows.map Grid.ofRows
private theorem box21995_14_gram423_run0_eq : (box21995_14_gram419_right.bind (run row21995Orientation.signs 32 0x71baa164a6b0a0b1b460a097a16461b2a6b0b690a06460b2a6b0b69097b8a197a097a06460b2a6b0b690b72097b8a09798b3b25360b2978191b0b690b720b31098b360b290b1b351b251b051)) = box21995_14_gram423_run0 := by decide +kernel

private def box21995_14_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram423_run0.bind (run row21995Orientation.signs 6 0x71baa164a6b0a0b1b460a097))).map Grid.toRows)
private def box21995_14_gram423_run32 : Option (Grid 12) := box21995_14_gram423_run32Rows.map Grid.ofRows
private theorem box21995_14_gram423_run32_eq : (box21995_14_gram423_run0.bind (run row21995Orientation.signs 6 0x71baa164a6b0a0b1b460a097)) = box21995_14_gram423_run32 := by decide +kernel

private theorem box21995_14_gram423_run : box21995_14_gram419_right.bind (run row21995Orientation.signs 38 0x71baa164a6b0a0b1b460a097a16461b2a6b0b690a06460b2a6b0b69097b8a197a097a06460b2a6b0b690b72097b8a09798b3b25360b2978191b0b690b720b31098b360b290b1b351b251b051) = box21995_14_gram423_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x71baa164a6b0a0b1b460a097a16461b2a6b0b690a06460b2a6b0b69097b8a197a097a06460b2a6b0b690b72097b8a09798b3b25360b2978191b0b690b720b31098b360b290b1b351b251b051 box21995_14_gram423_run0_eq (box21995_14_gram423_run32_eq)

private def box21995_14_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram423_run32 0 0 0 5 (179789514513526) false).map Grid.toRows)
private def box21995_14_gram423_left : Option (Grid 12) := box21995_14_gram423_leftRows.map Grid.ofRows
private theorem box21995_14_gram423_left_eq : splitChild? row21995Orientation.signs box21995_14_gram423_run32 0 0 0 5 (179789514513526) false = box21995_14_gram423_left := by decide +kernel

private def box21995_14_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram423_run32 0 0 0 5 (179789514513526) true).map Grid.toRows)
private def box21995_14_gram423_right : Option (Grid 12) := box21995_14_gram423_rightRows.map Grid.ofRows
private theorem box21995_14_gram423_right_eq : splitChild? row21995Orientation.signs box21995_14_gram423_run32 0 0 0 5 (179789514513526) true = box21995_14_gram423_right := by decide +kernel

private def box21995_14_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram423_left.bind (run row21995Orientation.signs 32 0x219661a4a174928361b27491978182719741a6b091b0b69094607120321074ba71baa197a097a1649083805361b260b2b732a0b1b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram424_run0 : Option (Grid 12) := box21995_14_gram424_run0Rows.map Grid.ofRows
private theorem box21995_14_gram424_run0_eq : (box21995_14_gram423_left.bind (run row21995Orientation.signs 32 0x219661a4a174928361b27491978182719741a6b091b0b69094607120321074ba71baa197a097a1649083805361b260b2b732a0b1b351b251b0517321325021505310)) = box21995_14_gram424_run0 := by decide +kernel

private def box21995_14_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram424_run0.bind (run row21995Orientation.signs 1 0x2196))).map Grid.toRows)
private def box21995_14_gram424_run32 : Option (Grid 12) := box21995_14_gram424_run32Rows.map Grid.ofRows
private theorem box21995_14_gram424_run32_eq : (box21995_14_gram424_run0.bind (run row21995Orientation.signs 1 0x2196)) = box21995_14_gram424_run32 := by decide +kernel

private theorem box21995_14_gram424_run : box21995_14_gram423_left.bind (run row21995Orientation.signs 33 0x219661a4a174928361b27491978182719741a6b091b0b69094607120321074ba71baa197a097a1649083805361b260b2b732a0b1b351b251b0517321325021505310) = box21995_14_gram424_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0x219661a4a174928361b27491978182719741a6b091b0b69094607120321074ba71baa197a097a1649083805361b260b2b732a0b1b351b251b0517321325021505310 box21995_14_gram424_run0_eq (box21995_14_gram424_run32_eq)

def box21995_14_gram424 : Tree 12 := .close 33 0x219661a4a174928361b27491978182719741a6b091b0b69094607120321074ba71baa197a097a1649083805361b260b2b732a0b1b351b251b0517321325021505310
private theorem box21995_14_gram424_checked : box21995_14_gram424.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram423_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram424_run (by decide +kernel)

private def box21995_14_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram423_right.bind (run row21995Orientation.signs 32 0x219661a4a1749283749197818271a6b091b0b690946081307120321074ba71baa197a097a16480b39083805361b260b2b732a0b19781b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram425_run0 : Option (Grid 12) := box21995_14_gram425_run0Rows.map Grid.ofRows
private theorem box21995_14_gram425_run0_eq : (box21995_14_gram423_right.bind (run row21995Orientation.signs 32 0x219661a4a1749283749197818271a6b091b0b690946081307120321074ba71baa197a097a16480b39083805361b260b2b732a0b19781b351b251b0517321325021505310)) = box21995_14_gram425_run0 := by decide +kernel

private def box21995_14_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram425_run0.bind (run row21995Orientation.signs 2 0x219661a4))).map Grid.toRows)
private def box21995_14_gram425_run32 : Option (Grid 12) := box21995_14_gram425_run32Rows.map Grid.ofRows
private theorem box21995_14_gram425_run32_eq : (box21995_14_gram425_run0.bind (run row21995Orientation.signs 2 0x219661a4)) = box21995_14_gram425_run32 := by decide +kernel

private theorem box21995_14_gram425_run : box21995_14_gram423_right.bind (run row21995Orientation.signs 34 0x219661a4a1749283749197818271a6b091b0b690946081307120321074ba71baa197a097a16480b39083805361b260b2b732a0b19781b351b251b0517321325021505310) = box21995_14_gram425_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0x219661a4a1749283749197818271a6b091b0b690946081307120321074ba71baa197a097a16480b39083805361b260b2b732a0b19781b351b251b0517321325021505310 box21995_14_gram425_run0_eq (box21995_14_gram425_run32_eq)

def box21995_14_gram425 : Tree 12 := .close 34 0x219661a4a1749283749197818271a6b091b0b690946081307120321074ba71baa197a097a16480b39083805361b260b2b732a0b19781b351b251b0517321325021505310
private theorem box21995_14_gram425_checked : box21995_14_gram425.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram423_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram425_run (by decide +kernel)

def box21995_14_gram423 : Tree 12 := .split 38 0x71baa164a6b0a0b1b460a097a16461b2a6b0b690a06460b2a6b0b69097b8a197a097a06460b2a6b0b690b72097b8a09798b3b25360b2978191b0b690b720b31098b360b290b1b351b251b051 0 5 (179789514513526) box21995_14_gram424 box21995_14_gram425
private theorem box21995_14_gram423_checked : box21995_14_gram423.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram419_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram423_run box21995_14_gram423_left_eq box21995_14_gram423_right_eq box21995_14_gram424_checked box21995_14_gram425_checked

def box21995_14_gram419 : Tree 12 := .split 20 0xb6907385705275327132a08773857532703271203210738590838053a8b27032b051325021505310 1 11 (123389752055680) box21995_14_gram420 box21995_14_gram423
private theorem box21995_14_gram419_checked : box21995_14_gram419.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram418_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram419_run box21995_14_gram419_left_eq box21995_14_gram419_right_eq box21995_14_gram420_checked box21995_14_gram423_checked

private def box21995_14_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram418_right.bind (run row21995Orientation.signs 14 0x70527532703271203210a0b97385908380537032b051325021505310))).map Grid.toRows)
private def box21995_14_gram426_run0 : Option (Grid 12) := box21995_14_gram426_run0Rows.map Grid.ofRows
private theorem box21995_14_gram426_run0_eq : (box21995_14_gram418_right.bind (run row21995Orientation.signs 14 0x70527532703271203210a0b97385908380537032b051325021505310)) = box21995_14_gram426_run0 := by decide +kernel

private theorem box21995_14_gram426_run : box21995_14_gram418_right.bind (run row21995Orientation.signs 14 0x70527532703271203210a0b97385908380537032b051325021505310) = box21995_14_gram426_run0 :=
  box21995_14_gram426_run0_eq

private def box21995_14_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram426_run0 0 0 1 11 (123389752055680) false).map Grid.toRows)
private def box21995_14_gram426_left : Option (Grid 12) := box21995_14_gram426_leftRows.map Grid.ofRows
private theorem box21995_14_gram426_left_eq : splitChild? row21995Orientation.signs box21995_14_gram426_run0 0 0 1 11 (123389752055680) false = box21995_14_gram426_left := by decide +kernel

private def box21995_14_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram426_run0 0 0 1 11 (123389752055680) true).map Grid.toRows)
private def box21995_14_gram426_right : Option (Grid 12) := box21995_14_gram426_rightRows.map Grid.ofRows
private theorem box21995_14_gram426_right_eq : splitChild? row21995Orientation.signs box21995_14_gram426_run0 0 0 1 11 (123389752055680) true = box21995_14_gram426_right := by decide +kernel

private def box21995_14_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram426_left.bind (run row21995Orientation.signs 16 0xb690b46060b2b690908360b2b69097b898b380b360b2b690b720b310b251b051))).map Grid.toRows)
private def box21995_14_gram427_run0 : Option (Grid 12) := box21995_14_gram427_run0Rows.map Grid.ofRows
private theorem box21995_14_gram427_run0_eq : (box21995_14_gram426_left.bind (run row21995Orientation.signs 16 0xb690b46060b2b690908360b2b69097b898b380b360b2b690b720b310b251b051)) = box21995_14_gram427_run0 := by decide +kernel

private theorem box21995_14_gram427_run : box21995_14_gram426_left.bind (run row21995Orientation.signs 16 0xb690b46060b2b690908360b2b69097b898b380b360b2b690b720b310b251b051) = box21995_14_gram427_run0 :=
  box21995_14_gram427_run0_eq

private def box21995_14_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram427_run0 0 0 0 5 (185160406736977) false).map Grid.toRows)
private def box21995_14_gram427_left : Option (Grid 12) := box21995_14_gram427_leftRows.map Grid.ofRows
private theorem box21995_14_gram427_left_eq : splitChild? row21995Orientation.signs box21995_14_gram427_run0 0 0 0 5 (185160406736977) false = box21995_14_gram427_left := by decide +kernel

private def box21995_14_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram427_run0 0 0 0 5 (185160406736977) true).map Grid.toRows)
private def box21995_14_gram427_right : Option (Grid 12) := box21995_14_gram427_rightRows.map Grid.ofRows
private theorem box21995_14_gram427_right_eq : splitChild? row21995Orientation.signs box21995_14_gram427_run0 0 0 0 5 (185160406736977) true = box21995_14_gram427_right := by decide +kernel

private def box21995_14_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram427_left.bind (run row21995Orientation.signs 32 0x71a4a174a164749197819741a6b091b0946074ba71baa197a097a094a164a064908361b24091a6b091b0b690b46094608130b720712097b8a09798b380b39083805360b27052b7327532b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram428_run0 : Option (Grid 12) := box21995_14_gram428_run0Rows.map Grid.ofRows
private theorem box21995_14_gram428_run0_eq : (box21995_14_gram427_left.bind (run row21995Orientation.signs 32 0x71a4a174a164749197819741a6b091b0946074ba71baa197a097a094a164a064908361b24091a6b091b0b690b46094608130b720712097b8a09798b380b39083805360b27052b7327532b351b251b0517321325021505310)) = box21995_14_gram428_run0 := by decide +kernel

private def box21995_14_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram428_run0.bind (run row21995Orientation.signs 12 0x71a4a174a164749197819741a6b091b0946074ba71baa197))).map Grid.toRows)
private def box21995_14_gram428_run32 : Option (Grid 12) := box21995_14_gram428_run32Rows.map Grid.ofRows
private theorem box21995_14_gram428_run32_eq : (box21995_14_gram428_run0.bind (run row21995Orientation.signs 12 0x71a4a174a164749197819741a6b091b0946074ba71baa197)) = box21995_14_gram428_run32 := by decide +kernel

private theorem box21995_14_gram428_run : box21995_14_gram427_left.bind (run row21995Orientation.signs 44 0x71a4a174a164749197819741a6b091b0946074ba71baa197a097a094a164a064908361b24091a6b091b0b690b46094608130b720712097b8a09798b380b39083805360b27052b7327532b351b251b0517321325021505310) = box21995_14_gram428_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0x71a4a174a164749197819741a6b091b0946074ba71baa197a097a094a164a064908361b24091a6b091b0b690b46094608130b720712097b8a09798b380b39083805360b27052b7327532b351b251b0517321325021505310 box21995_14_gram428_run0_eq (box21995_14_gram428_run32_eq)

def box21995_14_gram428 : Tree 12 := .close 44 0x71a4a174a164749197819741a6b091b0946074ba71baa197a097a094a164a064908361b24091a6b091b0b690b46094608130b720712097b8a09798b380b39083805360b27052b7327532b351b251b0517321325021505310
private theorem box21995_14_gram428_checked : box21995_14_gram428.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram427_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram428_run (by decide +kernel)

private def box21995_14_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram427_right.bind (run row21995Orientation.signs 32 0xa174a16461b2749197819741a6b0b690946074ba71baa197a097a194a094a164a064815361b260b281324091a6b091b0b690b4609460b7207120321097b8a09798b385b382b390838253805360b27052b732753240b1b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram429_run0 : Option (Grid 12) := box21995_14_gram429_run0Rows.map Grid.ofRows
private theorem box21995_14_gram429_run0_eq : (box21995_14_gram427_right.bind (run row21995Orientation.signs 32 0xa174a16461b2749197819741a6b0b690946074ba71baa197a097a194a094a164a064815361b260b281324091a6b091b0b690b4609460b7207120321097b8a09798b385b382b390838253805360b27052b732753240b1b351b251b0517321325021505310)) = box21995_14_gram429_run0 := by decide +kernel

private def box21995_14_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram429_run0.bind (run row21995Orientation.signs 18 0xa174a16461b2749197819741a6b0b690946074ba71baa197a097a194a094a164a0648153))).map Grid.toRows)
private def box21995_14_gram429_run32 : Option (Grid 12) := box21995_14_gram429_run32Rows.map Grid.ofRows
private theorem box21995_14_gram429_run32_eq : (box21995_14_gram429_run0.bind (run row21995Orientation.signs 18 0xa174a16461b2749197819741a6b0b690946074ba71baa197a097a194a094a164a0648153)) = box21995_14_gram429_run32 := by decide +kernel

private theorem box21995_14_gram429_run : box21995_14_gram427_right.bind (run row21995Orientation.signs 50 0xa174a16461b2749197819741a6b0b690946074ba71baa197a097a194a094a164a064815361b260b281324091a6b091b0b690b4609460b7207120321097b8a09798b385b382b390838253805360b27052b732753240b1b351b251b0517321325021505310) = box21995_14_gram429_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xa174a16461b2749197819741a6b0b690946074ba71baa197a097a194a094a164a064815361b260b281324091a6b091b0b690b4609460b7207120321097b8a09798b385b382b390838253805360b27052b732753240b1b351b251b0517321325021505310 box21995_14_gram429_run0_eq (box21995_14_gram429_run32_eq)

def box21995_14_gram429 : Tree 12 := .close 50 0xa174a16461b2749197819741a6b0b690946074ba71baa197a097a194a094a164a064815361b260b281324091a6b091b0b690b4609460b7207120321097b8a09798b385b382b390838253805360b27052b732753240b1b351b251b0517321325021505310
private theorem box21995_14_gram429_checked : box21995_14_gram429.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram427_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram429_run (by decide +kernel)

def box21995_14_gram427 : Tree 12 := .split 16 0xb690b46060b2b690908360b2b69097b898b380b360b2b690b720b310b251b051 0 5 (185160406736977) box21995_14_gram428 box21995_14_gram429
private theorem box21995_14_gram427_checked : box21995_14_gram427.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram426_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram427_run box21995_14_gram427_left_eq box21995_14_gram427_right_eq box21995_14_gram428_checked box21995_14_gram429_checked

private def box21995_14_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram426_right.bind (run row21995Orientation.signs 32 0xa197a0b171baa164a6b074baa0b1b690b4609460a164a6b0a06461b260b2a6b0b690a09760b2b69097b898b3b25360b291b0b690b720b310a1b990b1b251b05191b0))).map Grid.toRows)
private def box21995_14_gram430_run0 : Option (Grid 12) := box21995_14_gram430_run0Rows.map Grid.ofRows
private theorem box21995_14_gram430_run0_eq : (box21995_14_gram426_right.bind (run row21995Orientation.signs 32 0xa197a0b171baa164a6b074baa0b1b690b4609460a164a6b0a06461b260b2a6b0b690a09760b2b69097b898b3b25360b291b0b690b720b310a1b990b1b251b05191b0)) = box21995_14_gram430_run0 := by decide +kernel

private def box21995_14_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram430_run0.bind (run row21995Orientation.signs 1 0xa197))).map Grid.toRows)
private def box21995_14_gram430_run32 : Option (Grid 12) := box21995_14_gram430_run32Rows.map Grid.ofRows
private theorem box21995_14_gram430_run32_eq : (box21995_14_gram430_run0.bind (run row21995Orientation.signs 1 0xa197)) = box21995_14_gram430_run32 := by decide +kernel

private theorem box21995_14_gram430_run : box21995_14_gram426_right.bind (run row21995Orientation.signs 33 0xa197a0b171baa164a6b074baa0b1b690b4609460a164a6b0a06461b260b2a6b0b690a09760b2b69097b898b3b25360b291b0b690b720b310a1b990b1b251b05191b0) = box21995_14_gram430_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xa197a0b171baa164a6b074baa0b1b690b4609460a164a6b0a06461b260b2a6b0b690a09760b2b69097b898b3b25360b291b0b690b720b310a1b990b1b251b05191b0 box21995_14_gram430_run0_eq (box21995_14_gram430_run32_eq)

private def box21995_14_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram430_run32 0 0 0 5 (185160406736977) false).map Grid.toRows)
private def box21995_14_gram430_left : Option (Grid 12) := box21995_14_gram430_leftRows.map Grid.ofRows
private theorem box21995_14_gram430_left_eq : splitChild? row21995Orientation.signs box21995_14_gram430_run32 0 0 0 5 (185160406736977) false = box21995_14_gram430_left := by decide +kernel

private def box21995_14_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram430_run32 0 0 0 5 (185160406736977) true).map Grid.toRows)
private def box21995_14_gram430_right : Option (Grid 12) := box21995_14_gram430_rightRows.map Grid.ofRows
private theorem box21995_14_gram430_right_eq : splitChild? row21995Orientation.signs box21995_14_gram430_run32 0 0 0 5 (185160406736977) true = box21995_14_gram430_right := by decide +kernel

private def box21995_14_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram430_left.bind (run row21995Orientation.signs 32 0x21a771a4a274a174a16461b2a172a2b142b174919781a6b091b0b69094608130712074ba71baa16498b380b39083805361b260b2b732b351b251b0517321a6b0325021505310))).map Grid.toRows)
private def box21995_14_gram431_run0 : Option (Grid 12) := box21995_14_gram431_run0Rows.map Grid.ofRows
private theorem box21995_14_gram431_run0_eq : (box21995_14_gram430_left.bind (run row21995Orientation.signs 32 0x21a771a4a274a174a16461b2a172a2b142b174919781a6b091b0b69094608130712074ba71baa16498b380b39083805361b260b2b732b351b251b0517321a6b0325021505310)) = box21995_14_gram431_run0 := by decide +kernel

private def box21995_14_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram431_run0.bind (run row21995Orientation.signs 3 0x21a771a4a274))).map Grid.toRows)
private def box21995_14_gram431_run32 : Option (Grid 12) := box21995_14_gram431_run32Rows.map Grid.ofRows
private theorem box21995_14_gram431_run32_eq : (box21995_14_gram431_run0.bind (run row21995Orientation.signs 3 0x21a771a4a274)) = box21995_14_gram431_run32 := by decide +kernel

private theorem box21995_14_gram431_run : box21995_14_gram430_left.bind (run row21995Orientation.signs 35 0x21a771a4a274a174a16461b2a172a2b142b174919781a6b091b0b69094608130712074ba71baa16498b380b39083805361b260b2b732b351b251b0517321a6b0325021505310) = box21995_14_gram431_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0x21a771a4a274a174a16461b2a172a2b142b174919781a6b091b0b69094608130712074ba71baa16498b380b39083805361b260b2b732b351b251b0517321a6b0325021505310 box21995_14_gram431_run0_eq (box21995_14_gram431_run32_eq)

def box21995_14_gram431 : Tree 12 := .close 35 0x21a771a4a274a174a16461b2a172a2b142b174919781a6b091b0b69094608130712074ba71baa16498b380b39083805361b260b2b732b351b251b0517321a6b0325021505310
private theorem box21995_14_gram431_checked : box21995_14_gram431.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram430_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram431_run (by decide +kernel)

private def box21995_14_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram430_right.bind (run row21995Orientation.signs 32 0x21a771a4a274a174a16461b2a172a2b174919781a6b091b0b69094608130712074ba71baa197a09771a4a16480b39083805361b260b2b73242b140b17491b351b251b0517321a6b0325021505310))).map Grid.toRows)
private def box21995_14_gram432_run0 : Option (Grid 12) := box21995_14_gram432_run0Rows.map Grid.ofRows
private theorem box21995_14_gram432_run0_eq : (box21995_14_gram430_right.bind (run row21995Orientation.signs 32 0x21a771a4a274a174a16461b2a172a2b174919781a6b091b0b69094608130712074ba71baa197a09771a4a16480b39083805361b260b2b73242b140b17491b351b251b0517321a6b0325021505310)) = box21995_14_gram432_run0 := by decide +kernel

private def box21995_14_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram432_run0.bind (run row21995Orientation.signs 7 0x21a771a4a274a174a16461b2a172))).map Grid.toRows)
private def box21995_14_gram432_run32 : Option (Grid 12) := box21995_14_gram432_run32Rows.map Grid.ofRows
private theorem box21995_14_gram432_run32_eq : (box21995_14_gram432_run0.bind (run row21995Orientation.signs 7 0x21a771a4a274a174a16461b2a172)) = box21995_14_gram432_run32 := by decide +kernel

private theorem box21995_14_gram432_run : box21995_14_gram430_right.bind (run row21995Orientation.signs 39 0x21a771a4a274a174a16461b2a172a2b174919781a6b091b0b69094608130712074ba71baa197a09771a4a16480b39083805361b260b2b73242b140b17491b351b251b0517321a6b0325021505310) = box21995_14_gram432_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0x21a771a4a274a174a16461b2a172a2b174919781a6b091b0b69094608130712074ba71baa197a09771a4a16480b39083805361b260b2b73242b140b17491b351b251b0517321a6b0325021505310 box21995_14_gram432_run0_eq (box21995_14_gram432_run32_eq)

def box21995_14_gram432 : Tree 12 := .close 39 0x21a771a4a274a174a16461b2a172a2b174919781a6b091b0b69094608130712074ba71baa197a09771a4a16480b39083805361b260b2b73242b140b17491b351b251b0517321a6b0325021505310
private theorem box21995_14_gram432_checked : box21995_14_gram432.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram430_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram432_run (by decide +kernel)

def box21995_14_gram430 : Tree 12 := .split 33 0xa197a0b171baa164a6b074baa0b1b690b4609460a164a6b0a06461b260b2a6b0b690a09760b2b69097b898b3b25360b291b0b690b720b310a1b990b1b251b05191b0 0 5 (185160406736977) box21995_14_gram431 box21995_14_gram432
private theorem box21995_14_gram430_checked : box21995_14_gram430.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram426_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram430_run box21995_14_gram430_left_eq box21995_14_gram430_right_eq box21995_14_gram431_checked box21995_14_gram432_checked

def box21995_14_gram426 : Tree 12 := .split 14 0x70527532703271203210a0b97385908380537032b051325021505310 1 11 (123389752055680) box21995_14_gram427 box21995_14_gram430
private theorem box21995_14_gram426_checked : box21995_14_gram426.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram418_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram426_run box21995_14_gram426_left_eq box21995_14_gram426_right_eq box21995_14_gram427_checked box21995_14_gram430_checked

def box21995_14_gram418 : Tree 12 := .split 1 0x98b1 0 5 (182474960625252) box21995_14_gram419 box21995_14_gram426
theorem box21995_14_gram418_checked : box21995_14_gram418.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram402_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram418_run box21995_14_gram418_left_eq box21995_14_gram418_right_eq box21995_14_gram419_checked box21995_14_gram426_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
