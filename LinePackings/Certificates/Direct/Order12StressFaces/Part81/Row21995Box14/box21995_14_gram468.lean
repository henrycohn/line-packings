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
private def box21995_14_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram452_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_14_gram468_run0 : Option (Grid 12) := box21995_14_gram468_run0Rows.map Grid.ofRows
private theorem box21995_14_gram468_run0_eq : (box21995_14_gram452_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_14_gram468_run0 := by decide +kernel

private theorem box21995_14_gram468_run : box21995_14_gram452_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_14_gram468_run0 :=
  box21995_14_gram468_run0_eq

private def box21995_14_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram468_run0 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box21995_14_gram468_left : Option (Grid 12) := box21995_14_gram468_leftRows.map Grid.ofRows
private theorem box21995_14_gram468_left_eq : splitChild? row21995Orientation.signs box21995_14_gram468_run0 0 0 0 5 (193216745072153) false = box21995_14_gram468_left := by decide +kernel

private def box21995_14_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram468_run0 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box21995_14_gram468_right : Option (Grid 12) := box21995_14_gram468_rightRows.map Grid.ofRows
private theorem box21995_14_gram468_right_eq : splitChild? row21995Orientation.signs box21995_14_gram468_run0 0 0 0 5 (193216745072153) true = box21995_14_gram468_right := by decide +kernel

private def box21995_14_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram468_left.bind (run row21995Orientation.signs 19 0x7052753271327032b69071203210a0b997b8738598b3908380537032b351b051325021505310))).map Grid.toRows)
private def box21995_14_gram469_run0 : Option (Grid 12) := box21995_14_gram469_run0Rows.map Grid.ofRows
private theorem box21995_14_gram469_run0_eq : (box21995_14_gram468_left.bind (run row21995Orientation.signs 19 0x7052753271327032b69071203210a0b997b8738598b3908380537032b351b051325021505310)) = box21995_14_gram469_run0 := by decide +kernel

private theorem box21995_14_gram469_run : box21995_14_gram468_left.bind (run row21995Orientation.signs 19 0x7052753271327032b69071203210a0b997b8738598b3908380537032b351b051325021505310) = box21995_14_gram469_run0 :=
  box21995_14_gram469_run0_eq

private def box21995_14_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram469_run0 0 0 1 11 (123389752055680) false).map Grid.toRows)
private def box21995_14_gram469_left : Option (Grid 12) := box21995_14_gram469_leftRows.map Grid.ofRows
private theorem box21995_14_gram469_left_eq : splitChild? row21995Orientation.signs box21995_14_gram469_run0 0 0 1 11 (123389752055680) false = box21995_14_gram469_left := by decide +kernel

private def box21995_14_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram469_run0 0 0 1 11 (123389752055680) true).map Grid.toRows)
private def box21995_14_gram469_right : Option (Grid 12) := box21995_14_gram469_rightRows.map Grid.ofRows
private theorem box21995_14_gram469_right_eq : splitChild? row21995Orientation.signs box21995_14_gram469_run0 0 0 1 11 (123389752055680) true = box21995_14_gram469_right := by decide +kernel

private def box21995_14_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram469_left.bind (run row21995Orientation.signs 23 0x40b1b46040b1b46040b1b46040b1b46040b1b690b46060b2b690738585b360b2978191b0b69060b2b351b251b051))).map Grid.toRows)
private def box21995_14_gram470_run0 : Option (Grid 12) := box21995_14_gram470_run0Rows.map Grid.ofRows
private theorem box21995_14_gram470_run0_eq : (box21995_14_gram469_left.bind (run row21995Orientation.signs 23 0x40b1b46040b1b46040b1b46040b1b46040b1b690b46060b2b690738585b360b2978191b0b69060b2b351b251b051)) = box21995_14_gram470_run0 := by decide +kernel

private theorem box21995_14_gram470_run : box21995_14_gram469_left.bind (run row21995Orientation.signs 23 0x40b1b46040b1b46040b1b46040b1b46040b1b690b46060b2b690738585b360b2978191b0b69060b2b351b251b051) = box21995_14_gram470_run0 :=
  box21995_14_gram470_run0_eq

private def box21995_14_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram470_run0 0 0 0 5 (190531298960428) false).map Grid.toRows)
private def box21995_14_gram470_left : Option (Grid 12) := box21995_14_gram470_leftRows.map Grid.ofRows
private theorem box21995_14_gram470_left_eq : splitChild? row21995Orientation.signs box21995_14_gram470_run0 0 0 0 5 (190531298960428) false = box21995_14_gram470_left := by decide +kernel

private def box21995_14_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram470_run0 0 0 0 5 (190531298960428) true).map Grid.toRows)
private def box21995_14_gram470_right : Option (Grid 12) := box21995_14_gram470_rightRows.map Grid.ofRows
private theorem box21995_14_gram470_right_eq : splitChild? row21995Orientation.signs box21995_14_gram470_run0 0 0 0 5 (190531298960428) true = box21995_14_gram470_right := by decide +kernel

private def box21995_14_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram470_left.bind (run row21995Orientation.signs 32 0xa7b1b7a1b741b721b4a0b46074ba71baa197a097a1947194a16460b2409197819741a6b091b061b0b690b46094608130b720712074baa09780b390838153805360b27052b7327532713240b1b351b251b0517321b460325021505310))).map Grid.toRows)
private def box21995_14_gram471_run0 : Option (Grid 12) := box21995_14_gram471_run0Rows.map Grid.ofRows
private theorem box21995_14_gram471_run0_eq : (box21995_14_gram470_left.bind (run row21995Orientation.signs 32 0xa7b1b7a1b741b721b4a0b46074ba71baa197a097a1947194a16460b2409197819741a6b091b061b0b690b46094608130b720712074baa09780b390838153805360b27052b7327532713240b1b351b251b0517321b460325021505310)) = box21995_14_gram471_run0 := by decide +kernel

private def box21995_14_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram471_run0.bind (run row21995Orientation.signs 14 0xa7b1b7a1b741b721b4a0b46074ba71baa197a097a1947194a16460b2))).map Grid.toRows)
private def box21995_14_gram471_run32 : Option (Grid 12) := box21995_14_gram471_run32Rows.map Grid.ofRows
private theorem box21995_14_gram471_run32_eq : (box21995_14_gram471_run0.bind (run row21995Orientation.signs 14 0xa7b1b7a1b741b721b4a0b46074ba71baa197a097a1947194a16460b2)) = box21995_14_gram471_run32 := by decide +kernel

private theorem box21995_14_gram471_run : box21995_14_gram470_left.bind (run row21995Orientation.signs 46 0xa7b1b7a1b741b721b4a0b46074ba71baa197a097a1947194a16460b2409197819741a6b091b061b0b690b46094608130b720712074baa09780b390838153805360b27052b7327532713240b1b351b251b0517321b460325021505310) = box21995_14_gram471_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xa7b1b7a1b741b721b4a0b46074ba71baa197a097a1947194a16460b2409197819741a6b091b061b0b690b46094608130b720712074baa09780b390838153805360b27052b7327532713240b1b351b251b0517321b460325021505310 box21995_14_gram471_run0_eq (box21995_14_gram471_run32_eq)

def box21995_14_gram471 : Tree 12 := .close 46 0xa7b1b7a1b741b721b4a0b46074ba71baa197a097a1947194a16460b2409197819741a6b091b061b0b690b46094608130b720712074baa09780b390838153805360b27052b7327532713240b1b351b251b0517321b460325021505310
private theorem box21995_14_gram471_checked : box21995_14_gram471.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram470_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram471_run (by decide +kernel)

private def box21995_14_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram470_right.bind (run row21995Orientation.signs 29 0xa9719741946074ba71baa194a1644091a6b091b061b0b690b4609460b7207120a197a0979083805360b27052753240b1b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram472_run0 : Option (Grid 12) := box21995_14_gram472_run0Rows.map Grid.ofRows
private theorem box21995_14_gram472_run0_eq : (box21995_14_gram470_right.bind (run row21995Orientation.signs 29 0xa9719741946074ba71baa194a1644091a6b091b061b0b690b4609460b7207120a197a0979083805360b27052753240b1b251b051325021505310)) = box21995_14_gram472_run0 := by decide +kernel

private theorem box21995_14_gram472_run : box21995_14_gram470_right.bind (run row21995Orientation.signs 29 0xa9719741946074ba71baa194a1644091a6b091b061b0b690b4609460b7207120a197a0979083805360b27052753240b1b251b051325021505310) = box21995_14_gram472_run0 :=
  box21995_14_gram472_run0_eq

def box21995_14_gram472 : Tree 12 := .close 29 0xa9719741946074ba71baa194a1644091a6b091b061b0b690b4609460b7207120a197a0979083805360b27052753240b1b251b051325021505310
private theorem box21995_14_gram472_checked : box21995_14_gram472.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram470_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram472_run (by decide +kernel)

def box21995_14_gram470 : Tree 12 := .split 23 0x40b1b46040b1b46040b1b46040b1b46040b1b690b46060b2b690738585b360b2978191b0b69060b2b351b251b051 0 5 (190531298960428) box21995_14_gram471 box21995_14_gram472
private theorem box21995_14_gram470_checked : box21995_14_gram470.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram469_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram470_run box21995_14_gram470_left_eq box21995_14_gram470_right_eq box21995_14_gram471_checked box21995_14_gram472_checked

private def box21995_14_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram469_right.bind (run row21995Orientation.signs 32 0x71baa0b140b1a164a6b0b460a0b140b1a097a16460b29781a6b061b0b690b460a0b140b1a16460b2a6b061b0b690b460a06460b240b1a6b091b0b690b460a197a097908360b240b19781b690b46097b8738598b385b380b3b25360b2a09191b0b690b720b310a1b9a09760b29781b251b05191b0))).map Grid.toRows)
private def box21995_14_gram473_run0 : Option (Grid 12) := box21995_14_gram473_run0Rows.map Grid.ofRows
private theorem box21995_14_gram473_run0_eq : (box21995_14_gram469_right.bind (run row21995Orientation.signs 32 0x71baa0b140b1a164a6b0b460a0b140b1a097a16460b29781a6b061b0b690b460a0b140b1a16460b2a6b061b0b690b460a06460b240b1a6b091b0b690b460a197a097908360b240b19781b690b46097b8738598b385b380b3b25360b2a09191b0b690b720b310a1b9a09760b29781b251b05191b0)) = box21995_14_gram473_run0 := by decide +kernel

private def box21995_14_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram473_run0.bind (run row21995Orientation.signs 26 0x71baa0b140b1a164a6b0b460a0b140b1a097a16460b29781a6b061b0b690b460a0b140b1a16460b2a6b061b0b690b460a06460b2))).map Grid.toRows)
private def box21995_14_gram473_run32 : Option (Grid 12) := box21995_14_gram473_run32Rows.map Grid.ofRows
private theorem box21995_14_gram473_run32_eq : (box21995_14_gram473_run0.bind (run row21995Orientation.signs 26 0x71baa0b140b1a164a6b0b460a0b140b1a097a16460b29781a6b061b0b690b460a0b140b1a16460b2a6b061b0b690b460a06460b2)) = box21995_14_gram473_run32 := by decide +kernel

private theorem box21995_14_gram473_run : box21995_14_gram469_right.bind (run row21995Orientation.signs 58 0x71baa0b140b1a164a6b0b460a0b140b1a097a16460b29781a6b061b0b690b460a0b140b1a16460b2a6b061b0b690b460a06460b240b1a6b091b0b690b460a197a097908360b240b19781b690b46097b8738598b385b380b3b25360b2a09191b0b690b720b310a1b9a09760b29781b251b05191b0) = box21995_14_gram473_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0x71baa0b140b1a164a6b0b460a0b140b1a097a16460b29781a6b061b0b690b460a0b140b1a16460b2a6b061b0b690b460a06460b240b1a6b091b0b690b460a197a097908360b240b19781b690b46097b8738598b385b380b3b25360b2a09191b0b690b720b310a1b9a09760b29781b251b05191b0 box21995_14_gram473_run0_eq (box21995_14_gram473_run32_eq)

private def box21995_14_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram473_run32 0 0 0 5 (190531298960428) false).map Grid.toRows)
private def box21995_14_gram473_left : Option (Grid 12) := box21995_14_gram473_leftRows.map Grid.ofRows
private theorem box21995_14_gram473_left_eq : splitChild? row21995Orientation.signs box21995_14_gram473_run32 0 0 0 5 (190531298960428) false = box21995_14_gram473_left := by decide +kernel

private def box21995_14_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram473_run32 0 0 0 5 (190531298960428) true).map Grid.toRows)
private def box21995_14_gram473_right : Option (Grid 12) := box21995_14_gram473_rightRows.map Grid.ofRows
private theorem box21995_14_gram473_right_eq : splitChild? row21995Orientation.signs box21995_14_gram473_run32 0 0 0 5 (190531298960428) true = box21995_14_gram473_right := by decide +kernel

private def box21995_14_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram473_left.bind (run row21995Orientation.signs 32 0x21a7a19771a4a274a16461b2a172a2b142b174919781b4719741a6b0a1b091b0b690b4609460712074ba71baa097a16490838153805361b260b2b73274919781b351b251b05173219460325021505310))).map Grid.toRows)
private def box21995_14_gram474_run0 : Option (Grid 12) := box21995_14_gram474_run0Rows.map Grid.ofRows
private theorem box21995_14_gram474_run0_eq : (box21995_14_gram473_left.bind (run row21995Orientation.signs 32 0x21a7a19771a4a274a16461b2a172a2b142b174919781b4719741a6b0a1b091b0b690b4609460712074ba71baa097a16490838153805361b260b2b73274919781b351b251b05173219460325021505310)) = box21995_14_gram474_run0 := by decide +kernel

private def box21995_14_gram474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram474_run0.bind (run row21995Orientation.signs 8 0x21a7a19771a4a274a16461b2a172a2b1))).map Grid.toRows)
private def box21995_14_gram474_run32 : Option (Grid 12) := box21995_14_gram474_run32Rows.map Grid.ofRows
private theorem box21995_14_gram474_run32_eq : (box21995_14_gram474_run0.bind (run row21995Orientation.signs 8 0x21a7a19771a4a274a16461b2a172a2b1)) = box21995_14_gram474_run32 := by decide +kernel

private theorem box21995_14_gram474_run : box21995_14_gram473_left.bind (run row21995Orientation.signs 40 0x21a7a19771a4a274a16461b2a172a2b142b174919781b4719741a6b0a1b091b0b690b4609460712074ba71baa097a16490838153805361b260b2b73274919781b351b251b05173219460325021505310) = box21995_14_gram474_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0x21a7a19771a4a274a16461b2a172a2b142b174919781b4719741a6b0a1b091b0b690b4609460712074ba71baa097a16490838153805361b260b2b73274919781b351b251b05173219460325021505310 box21995_14_gram474_run0_eq (box21995_14_gram474_run32_eq)

def box21995_14_gram474 : Tree 12 := .close 40 0x21a7a19771a4a274a16461b2a172a2b142b174919781b4719741a6b0a1b091b0b690b4609460712074ba71baa097a16490838153805361b260b2b73274919781b351b251b05173219460325021505310
private theorem box21995_14_gram474_checked : box21995_14_gram474.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram473_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram474_run (by decide +kernel)

private def box21995_14_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram473_right.bind (run row21995Orientation.signs 32 0x21a7a18771a4a274a16461b2a1728132a2b142b1a8917491978182719741a6b0a1b091b0b4a0b690b46094607120321074ba71baa197a097a16498b382b390838153805361b260b2b732a0b140b19781b351b251b0517321a6b0b460325021505310))).map Grid.toRows)
private def box21995_14_gram475_run0 : Option (Grid 12) := box21995_14_gram475_run0Rows.map Grid.ofRows
private theorem box21995_14_gram475_run0_eq : (box21995_14_gram473_right.bind (run row21995Orientation.signs 32 0x21a7a18771a4a274a16461b2a1728132a2b142b1a8917491978182719741a6b0a1b091b0b4a0b690b46094607120321074ba71baa197a097a16498b382b390838153805361b260b2b732a0b140b19781b351b251b0517321a6b0b460325021505310)) = box21995_14_gram475_run0 := by decide +kernel

private def box21995_14_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram475_run0.bind (run row21995Orientation.signs 17 0x21a7a18771a4a274a16461b2a1728132a2b142b1a8917491978182719741a6b0a1b0))).map Grid.toRows)
private def box21995_14_gram475_run32 : Option (Grid 12) := box21995_14_gram475_run32Rows.map Grid.ofRows
private theorem box21995_14_gram475_run32_eq : (box21995_14_gram475_run0.bind (run row21995Orientation.signs 17 0x21a7a18771a4a274a16461b2a1728132a2b142b1a8917491978182719741a6b0a1b0)) = box21995_14_gram475_run32 := by decide +kernel

private theorem box21995_14_gram475_run : box21995_14_gram473_right.bind (run row21995Orientation.signs 49 0x21a7a18771a4a274a16461b2a1728132a2b142b1a8917491978182719741a6b0a1b091b0b4a0b690b46094607120321074ba71baa197a097a16498b382b390838153805361b260b2b732a0b140b19781b351b251b0517321a6b0b460325021505310) = box21995_14_gram475_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0x21a7a18771a4a274a16461b2a1728132a2b142b1a8917491978182719741a6b0a1b091b0b4a0b690b46094607120321074ba71baa197a097a16498b382b390838153805361b260b2b732a0b140b19781b351b251b0517321a6b0b460325021505310 box21995_14_gram475_run0_eq (box21995_14_gram475_run32_eq)

def box21995_14_gram475 : Tree 12 := .close 49 0x21a7a18771a4a274a16461b2a1728132a2b142b1a8917491978182719741a6b0a1b091b0b4a0b690b46094607120321074ba71baa197a097a16498b382b390838153805361b260b2b732a0b140b19781b351b251b0517321a6b0b460325021505310
private theorem box21995_14_gram475_checked : box21995_14_gram475.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram473_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram475_run (by decide +kernel)

def box21995_14_gram473 : Tree 12 := .split 58 0x71baa0b140b1a164a6b0b460a0b140b1a097a16460b29781a6b061b0b690b460a0b140b1a16460b2a6b061b0b690b460a06460b240b1a6b091b0b690b460a197a097908360b240b19781b690b46097b8738598b385b380b3b25360b2a09191b0b690b720b310a1b9a09760b29781b251b05191b0 0 5 (190531298960428) box21995_14_gram474 box21995_14_gram475
private theorem box21995_14_gram473_checked : box21995_14_gram473.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram469_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram473_run box21995_14_gram473_left_eq box21995_14_gram473_right_eq box21995_14_gram474_checked box21995_14_gram475_checked

def box21995_14_gram469 : Tree 12 := .split 19 0x7052753271327032b69071203210a0b997b8738598b3908380537032b351b051325021505310 1 11 (123389752055680) box21995_14_gram470 box21995_14_gram473
private theorem box21995_14_gram469_checked : box21995_14_gram469.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram468_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram469_run box21995_14_gram469_left_eq box21995_14_gram469_right_eq box21995_14_gram470_checked box21995_14_gram473_checked

private def box21995_14_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram468_right.bind (run row21995Orientation.signs 18 0x705275327132b69073857532703271203210738590838053a0b27032b251325021505310))).map Grid.toRows)
private def box21995_14_gram476_run0 : Option (Grid 12) := box21995_14_gram476_run0Rows.map Grid.ofRows
private theorem box21995_14_gram476_run0_eq : (box21995_14_gram468_right.bind (run row21995Orientation.signs 18 0x705275327132b69073857532703271203210738590838053a0b27032b251325021505310)) = box21995_14_gram476_run0 := by decide +kernel

private theorem box21995_14_gram476_run : box21995_14_gram468_right.bind (run row21995Orientation.signs 18 0x705275327132b69073857532703271203210738590838053a0b27032b251325021505310) = box21995_14_gram476_run0 :=
  box21995_14_gram476_run0_eq

private def box21995_14_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram476_run0 0 0 1 11 (123389752055680) false).map Grid.toRows)
private def box21995_14_gram476_left : Option (Grid 12) := box21995_14_gram476_leftRows.map Grid.ofRows
private theorem box21995_14_gram476_left_eq : splitChild? row21995Orientation.signs box21995_14_gram476_run0 0 0 1 11 (123389752055680) false = box21995_14_gram476_left := by decide +kernel

private def box21995_14_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram476_run0 0 0 1 11 (123389752055680) true).map Grid.toRows)
private def box21995_14_gram476_right : Option (Grid 12) := box21995_14_gram476_rightRows.map Grid.ofRows
private theorem box21995_14_gram476_right_eq : splitChild? row21995Orientation.signs box21995_14_gram476_run0 0 0 1 11 (123389752055680) true = box21995_14_gram476_right := by decide +kernel

private def box21995_14_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram476_left.bind (run row21995Orientation.signs 20 0x40b1b46040b1b46040b1b46060b240b1b690b46060b2b69060b2b690738585b360b2b351b251b051))).map Grid.toRows)
private def box21995_14_gram477_run0 : Option (Grid 12) := box21995_14_gram477_run0Rows.map Grid.ofRows
private theorem box21995_14_gram477_run0_eq : (box21995_14_gram476_left.bind (run row21995Orientation.signs 20 0x40b1b46040b1b46040b1b46060b240b1b690b46060b2b69060b2b690738585b360b2b351b251b051)) = box21995_14_gram477_run0 := by decide +kernel

private theorem box21995_14_gram477_run : box21995_14_gram476_left.bind (run row21995Orientation.signs 20 0x40b1b46040b1b46040b1b46060b240b1b690b46060b2b69060b2b690738585b360b2b351b251b051) = box21995_14_gram477_run0 :=
  box21995_14_gram477_run0_eq

private def box21995_14_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram477_run0 0 0 0 5 (195902191183878) false).map Grid.toRows)
private def box21995_14_gram477_left : Option (Grid 12) := box21995_14_gram477_leftRows.map Grid.ofRows
private theorem box21995_14_gram477_left_eq : splitChild? row21995Orientation.signs box21995_14_gram477_run0 0 0 0 5 (195902191183878) false = box21995_14_gram477_left := by decide +kernel

private def box21995_14_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram477_run0 0 0 0 5 (195902191183878) true).map Grid.toRows)
private def box21995_14_gram477_right : Option (Grid 12) := box21995_14_gram477_rightRows.map Grid.ofRows
private theorem box21995_14_gram477_right_eq : splitChild? row21995Orientation.signs box21995_14_gram477_run0 0 0 0 5 (195902191183878) true = box21995_14_gram477_right := by decide +kernel

private def box21995_14_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram477_left.bind (run row21995Orientation.signs 32 0xa67176417621a6b061b0b690a64074ba71baa197a097a1947194a164a064908361b260b27642b73242b174919781a6b091b0b690b4609460b7207120b310321074ba97b8a087738598b385b380b3908381538053a8b2a0b260b27052b7327532713240b1b351b251b0517321b460325021505310))).map Grid.toRows)
private def box21995_14_gram478_run0 : Option (Grid 12) := box21995_14_gram478_run0Rows.map Grid.ofRows
private theorem box21995_14_gram478_run0_eq : (box21995_14_gram477_left.bind (run row21995Orientation.signs 32 0xa67176417621a6b061b0b690a64074ba71baa197a097a1947194a164a064908361b260b27642b73242b174919781a6b091b0b690b4609460b7207120b310321074ba97b8a087738598b385b380b3908381538053a8b2a0b260b27052b7327532713240b1b351b251b0517321b460325021505310)) = box21995_14_gram478_run0 := by decide +kernel

private def box21995_14_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram478_run0.bind (run row21995Orientation.signs 26 0xa67176417621a6b061b0b690a64074ba71baa197a097a1947194a164a064908361b260b27642b73242b174919781a6b091b0b690))).map Grid.toRows)
private def box21995_14_gram478_run32 : Option (Grid 12) := box21995_14_gram478_run32Rows.map Grid.ofRows
private theorem box21995_14_gram478_run32_eq : (box21995_14_gram478_run0.bind (run row21995Orientation.signs 26 0xa67176417621a6b061b0b690a64074ba71baa197a097a1947194a164a064908361b260b27642b73242b174919781a6b091b0b690)) = box21995_14_gram478_run32 := by decide +kernel

private theorem box21995_14_gram478_run : box21995_14_gram477_left.bind (run row21995Orientation.signs 58 0xa67176417621a6b061b0b690a64074ba71baa197a097a1947194a164a064908361b260b27642b73242b174919781a6b091b0b690b4609460b7207120b310321074ba97b8a087738598b385b380b3908381538053a8b2a0b260b27052b7327532713240b1b351b251b0517321b460325021505310) = box21995_14_gram478_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0xa67176417621a6b061b0b690a64074ba71baa197a097a1947194a164a064908361b260b27642b73242b174919781a6b091b0b690b4609460b7207120b310321074ba97b8a087738598b385b380b3908381538053a8b2a0b260b27052b7327532713240b1b351b251b0517321b460325021505310 box21995_14_gram478_run0_eq (box21995_14_gram478_run32_eq)

def box21995_14_gram478 : Tree 12 := .close 58 0xa67176417621a6b061b0b690a64074ba71baa197a097a1947194a164a064908361b260b27642b73242b174919781a6b091b0b690b4609460b7207120b310321074ba97b8a087738598b385b380b3908381538053a8b2a0b260b27052b7327532713240b1b351b251b0517321b460325021505310
private theorem box21995_14_gram478_checked : box21995_14_gram478.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram477_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram478_run (by decide +kernel)

private def box21995_14_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram477_right.bind (run row21995Orientation.signs 27 0xa971974174ba71ba97b8a194a16491b061b0a690b4609460b7207120a08790838053a8b2a0b260b270527532b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram479_run0 : Option (Grid 12) := box21995_14_gram479_run0Rows.map Grid.ofRows
private theorem box21995_14_gram479_run0_eq : (box21995_14_gram477_right.bind (run row21995Orientation.signs 27 0xa971974174ba71ba97b8a194a16491b061b0a690b4609460b7207120a08790838053a8b2a0b260b270527532b251b051325021505310)) = box21995_14_gram479_run0 := by decide +kernel

private theorem box21995_14_gram479_run : box21995_14_gram477_right.bind (run row21995Orientation.signs 27 0xa971974174ba71ba97b8a194a16491b061b0a690b4609460b7207120a08790838053a8b2a0b260b270527532b251b051325021505310) = box21995_14_gram479_run0 :=
  box21995_14_gram479_run0_eq

def box21995_14_gram479 : Tree 12 := .close 27 0xa971974174ba71ba97b8a194a16491b061b0a690b4609460b7207120a08790838053a8b2a0b260b270527532b251b051325021505310
private theorem box21995_14_gram479_checked : box21995_14_gram479.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram477_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram479_run (by decide +kernel)

def box21995_14_gram477 : Tree 12 := .split 20 0x40b1b46040b1b46040b1b46060b240b1b690b46060b2b69060b2b690738585b360b2b351b251b051 0 5 (195902191183878) box21995_14_gram478 box21995_14_gram479
private theorem box21995_14_gram477_checked : box21995_14_gram477.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram476_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram477_run box21995_14_gram477_left_eq box21995_14_gram477_right_eq box21995_14_gram478_checked box21995_14_gram479_checked

private def box21995_14_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram476_right.bind (run row21995Orientation.signs 32 0x74ba71baa197a097a0b19781b72171baa194a164a6909460a094a0b140b1b4609460a164a06440b1a6b0b46040b1a091a16460b2a6b0b690b46060b240b1a091a164a6b061b0b690b460a09760b240b19781b690b460815360b2b690b720a1b998b385b3b25360b2a09191b0b690b310a1b997b860b2b251b051))).map Grid.toRows)
private def box21995_14_gram480_run0 : Option (Grid 12) := box21995_14_gram480_run0Rows.map Grid.ofRows
private theorem box21995_14_gram480_run0_eq : (box21995_14_gram476_right.bind (run row21995Orientation.signs 32 0x74ba71baa197a097a0b19781b72171baa194a164a6909460a094a0b140b1b4609460a164a06440b1a6b0b46040b1a091a16460b2a6b0b690b46060b240b1a091a164a6b061b0b690b460a09760b240b19781b690b460815360b2b690b720a1b998b385b3b25360b2a09191b0b690b310a1b997b860b2b251b051)) = box21995_14_gram480_run0 := by decide +kernel

private def box21995_14_gram480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram480_run0.bind (run row21995Orientation.signs 29 0x74ba71baa197a097a0b19781b72171baa194a164a6909460a094a0b140b1b4609460a164a06440b1a6b0b46040b1a091a16460b2a6b0b690b460))).map Grid.toRows)
private def box21995_14_gram480_run32 : Option (Grid 12) := box21995_14_gram480_run32Rows.map Grid.ofRows
private theorem box21995_14_gram480_run32_eq : (box21995_14_gram480_run0.bind (run row21995Orientation.signs 29 0x74ba71baa197a097a0b19781b72171baa194a164a6909460a094a0b140b1b4609460a164a06440b1a6b0b46040b1a091a16460b2a6b0b690b460)) = box21995_14_gram480_run32 := by decide +kernel

private theorem box21995_14_gram480_run : box21995_14_gram476_right.bind (run row21995Orientation.signs 61 0x74ba71baa197a097a0b19781b72171baa194a164a6909460a094a0b140b1b4609460a164a06440b1a6b0b46040b1a091a16460b2a6b0b690b46060b240b1a091a164a6b061b0b690b460a09760b240b19781b690b460815360b2b690b720a1b998b385b3b25360b2a09191b0b690b310a1b997b860b2b251b051) = box21995_14_gram480_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0x74ba71baa197a097a0b19781b72171baa194a164a6909460a094a0b140b1b4609460a164a06440b1a6b0b46040b1a091a16460b2a6b0b690b46060b240b1a091a164a6b061b0b690b460a09760b240b19781b690b460815360b2b690b720a1b998b385b3b25360b2a09191b0b690b310a1b997b860b2b251b051 box21995_14_gram480_run0_eq (box21995_14_gram480_run32_eq)

private def box21995_14_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram480_run32 0 0 0 5 (195902191183878) false).map Grid.toRows)
private def box21995_14_gram480_left : Option (Grid 12) := box21995_14_gram480_leftRows.map Grid.ofRows
private theorem box21995_14_gram480_left_eq : splitChild? row21995Orientation.signs box21995_14_gram480_run32 0 0 0 5 (195902191183878) false = box21995_14_gram480_left := by decide +kernel

private def box21995_14_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram480_run32 0 0 0 5 (195902191183878) true).map Grid.toRows)
private def box21995_14_gram480_right : Option (Grid 12) := box21995_14_gram480_rightRows.map Grid.ofRows
private theorem box21995_14_gram480_right_eq : splitChild? row21995Orientation.signs box21995_14_gram480_run32 0 0 0 5 (195902191183878) true = box21995_14_gram480_right := by decide +kernel

private def box21995_14_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram480_left.bind (run row21995Orientation.signs 29 0xa072a2b1a0b1a271a1b0712071baa187b7a471a4a16461b2a172a0728132a2b1a0b1a891749197818271b251b051b721b4a0a690b46032502150))).map Grid.toRows)
private def box21995_14_gram481_run0 : Option (Grid 12) := box21995_14_gram481_run0Rows.map Grid.ofRows
private theorem box21995_14_gram481_run0_eq : (box21995_14_gram480_left.bind (run row21995Orientation.signs 29 0xa072a2b1a0b1a271a1b0712071baa187b7a471a4a16461b2a172a0728132a2b1a0b1a891749197818271b251b051b721b4a0a690b46032502150)) = box21995_14_gram481_run0 := by decide +kernel

private theorem box21995_14_gram481_run : box21995_14_gram480_left.bind (run row21995Orientation.signs 29 0xa072a2b1a0b1a271a1b0712071baa187b7a471a4a16461b2a172a0728132a2b1a0b1a891749197818271b251b051b721b4a0a690b46032502150) = box21995_14_gram481_run0 :=
  box21995_14_gram481_run0_eq

def box21995_14_gram481 : Tree 12 := .close 29 0xa072a2b1a0b1a271a1b0712071baa187b7a471a4a16461b2a172a0728132a2b1a0b1a891749197818271b251b051b721b4a0a690b46032502150
private theorem box21995_14_gram481_checked : box21995_14_gram481.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram480_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram481_run (by decide +kernel)

private def box21995_14_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram480_right.bind (run row21995Orientation.signs 24 0xa072a2b1a0b1a271712071baa18771a4a16461b2a172b7628132a2b1a8917691749197818271b251a690325021505310))).map Grid.toRows)
private def box21995_14_gram482_run0 : Option (Grid 12) := box21995_14_gram482_run0Rows.map Grid.ofRows
private theorem box21995_14_gram482_run0_eq : (box21995_14_gram480_right.bind (run row21995Orientation.signs 24 0xa072a2b1a0b1a271712071baa18771a4a16461b2a172b7628132a2b1a8917691749197818271b251a690325021505310)) = box21995_14_gram482_run0 := by decide +kernel

private theorem box21995_14_gram482_run : box21995_14_gram480_right.bind (run row21995Orientation.signs 24 0xa072a2b1a0b1a271712071baa18771a4a16461b2a172b7628132a2b1a8917691749197818271b251a690325021505310) = box21995_14_gram482_run0 :=
  box21995_14_gram482_run0_eq

def box21995_14_gram482 : Tree 12 := .close 24 0xa072a2b1a0b1a271712071baa18771a4a16461b2a172b7628132a2b1a8917691749197818271b251a690325021505310
private theorem box21995_14_gram482_checked : box21995_14_gram482.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram480_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram482_run (by decide +kernel)

def box21995_14_gram480 : Tree 12 := .split 61 0x74ba71baa197a097a0b19781b72171baa194a164a6909460a094a0b140b1b4609460a164a06440b1a6b0b46040b1a091a16460b2a6b0b690b46060b240b1a091a164a6b061b0b690b460a09760b240b19781b690b460815360b2b690b720a1b998b385b3b25360b2a09191b0b690b310a1b997b860b2b251b051 0 5 (195902191183878) box21995_14_gram481 box21995_14_gram482
private theorem box21995_14_gram480_checked : box21995_14_gram480.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram476_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram480_run box21995_14_gram480_left_eq box21995_14_gram480_right_eq box21995_14_gram481_checked box21995_14_gram482_checked

def box21995_14_gram476 : Tree 12 := .split 18 0x705275327132b69073857532703271203210738590838053a0b27032b251325021505310 1 11 (123389752055680) box21995_14_gram477 box21995_14_gram480
private theorem box21995_14_gram476_checked : box21995_14_gram476.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram468_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram476_run box21995_14_gram476_left_eq box21995_14_gram476_right_eq box21995_14_gram477_checked box21995_14_gram480_checked

def box21995_14_gram468 : Tree 12 := .split 1 0x98b1 0 5 (193216745072153) box21995_14_gram469 box21995_14_gram476
theorem box21995_14_gram468_checked : box21995_14_gram468.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram452_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram468_run box21995_14_gram468_left_eq box21995_14_gram468_right_eq box21995_14_gram469_checked box21995_14_gram476_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
