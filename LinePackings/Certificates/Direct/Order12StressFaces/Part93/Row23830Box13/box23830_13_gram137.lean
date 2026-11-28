module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.Bounds

/-! # Gram checks for row 23830 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram111_right.bind (run row23830Orientation.signs 6 0x61b9b690b398a1b498b1b051))).map Grid.toRows)
private def box23830_13_gram137_run0 : Option (Grid 12) := box23830_13_gram137_run0Rows.map Grid.ofRows
private theorem box23830_13_gram137_run0_eq : (box23830_13_gram111_right.bind (run row23830Orientation.signs 6 0x61b9b690b398a1b498b1b051)) = box23830_13_gram137_run0 := by decide +kernel

private theorem box23830_13_gram137_run : box23830_13_gram111_right.bind (run row23830Orientation.signs 6 0x61b9b690b398a1b498b1b051) = box23830_13_gram137_run0 :=
  box23830_13_gram137_run0_eq

private def box23830_13_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram137_run0 0 0 0 5 (187478418084601) false).map Grid.toRows)
private def box23830_13_gram137_left : Option (Grid 12) := box23830_13_gram137_leftRows.map Grid.ofRows
private theorem box23830_13_gram137_left_eq : splitChild? row23830Orientation.signs box23830_13_gram137_run0 0 0 0 5 (187478418084601) false = box23830_13_gram137_left := by decide +kernel

private def box23830_13_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram137_run0 0 0 0 5 (187478418084601) true).map Grid.toRows)
private def box23830_13_gram137_right : Option (Grid 12) := box23830_13_gram137_rightRows.map Grid.ofRows
private theorem box23830_13_gram137_right_eq : splitChild? row23830Orientation.signs box23830_13_gram137_run0 0 0 0 5 (187478418084601) true = box23830_13_gram137_right := by decide +kernel

private def box23830_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram137_left.bind (run row23830Orientation.signs 5 0x32107385805121505310))).map Grid.toRows)
private def box23830_13_gram138_run0 : Option (Grid 12) := box23830_13_gram138_run0Rows.map Grid.ofRows
private theorem box23830_13_gram138_run0_eq : (box23830_13_gram137_left.bind (run row23830Orientation.signs 5 0x32107385805121505310)) = box23830_13_gram138_run0 := by decide +kernel

private theorem box23830_13_gram138_run : box23830_13_gram137_left.bind (run row23830Orientation.signs 5 0x32107385805121505310) = box23830_13_gram138_run0 :=
  box23830_13_gram138_run0_eq

private def box23830_13_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram138_run0 0 0 1 11 (146105068286568) false).map Grid.toRows)
private def box23830_13_gram138_left : Option (Grid 12) := box23830_13_gram138_leftRows.map Grid.ofRows
private theorem box23830_13_gram138_left_eq : splitChild? row23830Orientation.signs box23830_13_gram138_run0 0 0 1 11 (146105068286568) false = box23830_13_gram138_left := by decide +kernel

private def box23830_13_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram138_run0 0 0 1 11 (146105068286568) true).map Grid.toRows)
private def box23830_13_gram138_right : Option (Grid 12) := box23830_13_gram138_rightRows.map Grid.ofRows
private theorem box23830_13_gram138_right_eq : splitChild? row23830Orientation.signs box23830_13_gram138_run0 0 0 1 11 (146105068286568) true = box23830_13_gram138_right := by decide +kernel

private def box23830_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram138_left.bind (run row23830Orientation.signs 13 0xa243a37242b0b69043904250a39443514251405154b190b1b051))).map Grid.toRows)
private def box23830_13_gram139_run0 : Option (Grid 12) := box23830_13_gram139_run0Rows.map Grid.ofRows
private theorem box23830_13_gram139_run0_eq : (box23830_13_gram138_left.bind (run row23830Orientation.signs 13 0xa243a37242b0b69043904250a39443514251405154b190b1b051)) = box23830_13_gram139_run0 := by decide +kernel

private theorem box23830_13_gram139_run : box23830_13_gram138_left.bind (run row23830Orientation.signs 13 0xa243a37242b0b69043904250a39443514251405154b190b1b051) = box23830_13_gram139_run0 :=
  box23830_13_gram139_run0_eq

private def box23830_13_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram139_run0 0 0 0 5 (176737634209115) false).map Grid.toRows)
private def box23830_13_gram139_left : Option (Grid 12) := box23830_13_gram139_leftRows.map Grid.ofRows
private theorem box23830_13_gram139_left_eq : splitChild? row23830Orientation.signs box23830_13_gram139_run0 0 0 0 5 (176737634209115) false = box23830_13_gram139_left := by decide +kernel

private def box23830_13_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram139_run0 0 0 0 5 (176737634209115) true).map Grid.toRows)
private def box23830_13_gram139_right : Option (Grid 12) := box23830_13_gram139_rightRows.map Grid.ofRows
private theorem box23830_13_gram139_right_eq : splitChild? row23830Orientation.signs box23830_13_gram139_run0 0 0 0 5 (176737634209115) true = box23830_13_gram139_right := by decide +kernel

private def box23830_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram139_left.bind (run row23830Orientation.signs 5 0x98b18130809390b1b051))).map Grid.toRows)
private def box23830_13_gram140_run0 : Option (Grid 12) := box23830_13_gram140_run0Rows.map Grid.ofRows
private theorem box23830_13_gram140_run0_eq : (box23830_13_gram139_left.bind (run row23830Orientation.signs 5 0x98b18130809390b1b051)) = box23830_13_gram140_run0 := by decide +kernel

private theorem box23830_13_gram140_run : box23830_13_gram139_left.bind (run row23830Orientation.signs 5 0x98b18130809390b1b051) = box23830_13_gram140_run0 :=
  box23830_13_gram140_run0_eq

def box23830_13_gram140 : Tree 12 := .close 5 0x98b18130809390b1b051
private theorem box23830_13_gram140_checked : box23830_13_gram140.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram139_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram140_run (by decide +kernel)

private def box23830_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram139_right.bind (run row23830Orientation.signs 32 0xa960a940a0b694a660a4a064a072a2b1a09164b064a0b690a960ba40a94021303210a164b25360b2a072a091a96164b061b0b6906490619021303210b398a19498b3b253a24360b2a372a072703294b042b091b0b6904390425021303210b398738598b3b253a24360b2a372b3514351b251b05140514250325021505310))).map Grid.toRows)
private def box23830_13_gram141_run0 : Option (Grid 12) := box23830_13_gram141_run0Rows.map Grid.ofRows
private theorem box23830_13_gram141_run0_eq : (box23830_13_gram139_right.bind (run row23830Orientation.signs 32 0xa960a940a0b694a660a4a064a072a2b1a09164b064a0b690a960ba40a94021303210a164b25360b2a072a091a96164b061b0b6906490619021303210b398a19498b3b253a24360b2a372a072703294b042b091b0b6904390425021303210b398738598b3b253a24360b2a372b3514351b251b05140514250325021505310)) = box23830_13_gram141_run0 := by decide +kernel

private def box23830_13_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram141_run0.bind (run row23830Orientation.signs 31 0xa960a940a0b694a660a4a064a072a2b1a09164b064a0b690a960ba40a94021303210a164b25360b2a072a091a96164b061b0b6906490619021303210b398))).map Grid.toRows)
private def box23830_13_gram141_run32 : Option (Grid 12) := box23830_13_gram141_run32Rows.map Grid.ofRows
private theorem box23830_13_gram141_run32_eq : (box23830_13_gram141_run0.bind (run row23830Orientation.signs 31 0xa960a940a0b694a660a4a064a072a2b1a09164b064a0b690a960ba40a94021303210a164b25360b2a072a091a96164b061b0b6906490619021303210b398)) = box23830_13_gram141_run32 := by decide +kernel

private theorem box23830_13_gram141_run : box23830_13_gram139_right.bind (run row23830Orientation.signs 63 0xa960a940a0b694a660a4a064a072a2b1a09164b064a0b690a960ba40a94021303210a164b25360b2a072a091a96164b061b0b6906490619021303210b398a19498b3b253a24360b2a372a072703294b042b091b0b6904390425021303210b398738598b3b253a24360b2a372b3514351b251b05140514250325021505310) = box23830_13_gram141_run32 :=
  run_from_eq row23830Orientation.signs 32 31 0xa960a940a0b694a660a4a064a072a2b1a09164b064a0b690a960ba40a94021303210a164b25360b2a072a091a96164b061b0b6906490619021303210b398a19498b3b253a24360b2a372a072703294b042b091b0b6904390425021303210b398738598b3b253a24360b2a372b3514351b251b05140514250325021505310 box23830_13_gram141_run0_eq (box23830_13_gram141_run32_eq)

def box23830_13_gram141 : Tree 12 := .close 63 0xa960a940a0b694a660a4a064a072a2b1a09164b064a0b690a960ba40a94021303210a164b25360b2a072a091a96164b061b0b6906490619021303210b398a19498b3b253a24360b2a372a072703294b042b091b0b6904390425021303210b398738598b3b253a24360b2a372b3514351b251b05140514250325021505310
private theorem box23830_13_gram141_checked : box23830_13_gram141.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram139_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram141_run (by decide +kernel)

def box23830_13_gram139 : Tree 12 := .split 13 0xa243a37242b0b69043904250a39443514251405154b190b1b051 0 5 (176737634209115) box23830_13_gram140 box23830_13_gram141
private theorem box23830_13_gram139_checked : box23830_13_gram139.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram138_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram139_run box23830_13_gram139_left_eq box23830_13_gram139_right_eq box23830_13_gram140_checked box23830_13_gram141_checked

private def box23830_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram138_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_13_gram142_run0 : Option (Grid 12) := box23830_13_gram142_run0Rows.map Grid.ofRows
private theorem box23830_13_gram142_run0_eq : (box23830_13_gram138_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_13_gram142_run0 := by decide +kernel

private theorem box23830_13_gram142_run : box23830_13_gram138_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_13_gram142_run0 :=
  box23830_13_gram142_run0_eq

def box23830_13_gram142 : Tree 12 := .close 1 0x98b1
private theorem box23830_13_gram142_checked : box23830_13_gram142.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram138_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram142_run (by decide +kernel)

def box23830_13_gram138 : Tree 12 := .split 5 0x32107385805121505310 1 11 (146105068286568) box23830_13_gram139 box23830_13_gram142
private theorem box23830_13_gram138_checked : box23830_13_gram138.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram137_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram138_run box23830_13_gram138_left_eq box23830_13_gram138_right_eq box23830_13_gram139_checked box23830_13_gram142_checked

private theorem box23830_13_gram143_run : box23830_13_gram137_right.bind (run row23830Orientation.signs 0 0x0) = box23830_13_gram137_right :=
  run_from_zero row23830Orientation.signs 0 box23830_13_gram137_right

private def box23830_13_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram137_right 0 0 1 11 (146105068286568) false).map Grid.toRows)
private def box23830_13_gram143_left : Option (Grid 12) := box23830_13_gram143_leftRows.map Grid.ofRows
private theorem box23830_13_gram143_left_eq : splitChild? row23830Orientation.signs box23830_13_gram137_right 0 0 1 11 (146105068286568) false = box23830_13_gram143_left := by decide +kernel

private def box23830_13_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram137_right 0 0 1 11 (146105068286568) true).map Grid.toRows)
private def box23830_13_gram143_right : Option (Grid 12) := box23830_13_gram143_rightRows.map Grid.ofRows
private theorem box23830_13_gram143_right_eq : splitChild? row23830Orientation.signs box23830_13_gram137_right 0 0 1 11 (146105068286568) true = box23830_13_gram143_right := by decide +kernel

private def box23830_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram143_left.bind (run row23830Orientation.signs 2 0x80b954b1))).map Grid.toRows)
private def box23830_13_gram144_run0 : Option (Grid 12) := box23830_13_gram144_run0Rows.map Grid.ofRows
private theorem box23830_13_gram144_run0_eq : (box23830_13_gram143_left.bind (run row23830Orientation.signs 2 0x80b954b1)) = box23830_13_gram144_run0 := by decide +kernel

private theorem box23830_13_gram144_run : box23830_13_gram143_left.bind (run row23830Orientation.signs 2 0x80b954b1) = box23830_13_gram144_run0 :=
  box23830_13_gram144_run0_eq

private def box23830_13_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram144_run0 0 0 0 5 (198219201960087) false).map Grid.toRows)
private def box23830_13_gram144_left : Option (Grid 12) := box23830_13_gram144_leftRows.map Grid.ofRows
private theorem box23830_13_gram144_left_eq : splitChild? row23830Orientation.signs box23830_13_gram144_run0 0 0 0 5 (198219201960087) false = box23830_13_gram144_left := by decide +kernel

private def box23830_13_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram144_run0 0 0 0 5 (198219201960087) true).map Grid.toRows)
private def box23830_13_gram144_right : Option (Grid 12) := box23830_13_gram144_rightRows.map Grid.ofRows
private theorem box23830_13_gram144_right_eq : splitChild? row23830Orientation.signs box23830_13_gram144_run0 0 0 0 5 (198219201960087) true = box23830_13_gram144_right := by decide +kernel

private def box23830_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram144_left.bind (run row23830Orientation.signs 22 0xa372a072ba94a243a3727032a041425032107385a3949083b25342538053b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_13_gram145_run0 : Option (Grid 12) := box23830_13_gram145_run0Rows.map Grid.ofRows
private theorem box23830_13_gram145_run0_eq : (box23830_13_gram144_left.bind (run row23830Orientation.signs 22 0xa372a072ba94a243a3727032a041425032107385a3949083b25342538053b3514351b0514051325021505310)) = box23830_13_gram145_run0 := by decide +kernel

private theorem box23830_13_gram145_run : box23830_13_gram144_left.bind (run row23830Orientation.signs 22 0xa372a072ba94a243a3727032a041425032107385a3949083b25342538053b3514351b0514051325021505310) = box23830_13_gram145_run0 :=
  box23830_13_gram145_run0_eq

private def box23830_13_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram145_run0 0 0 1 11 (140722214823648) false).map Grid.toRows)
private def box23830_13_gram145_left : Option (Grid 12) := box23830_13_gram145_leftRows.map Grid.ofRows
private theorem box23830_13_gram145_left_eq : splitChild? row23830Orientation.signs box23830_13_gram145_run0 0 0 1 11 (140722214823648) false = box23830_13_gram145_left := by decide +kernel

private def box23830_13_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram145_run0 0 0 1 11 (140722214823648) true).map Grid.toRows)
private def box23830_13_gram145_right : Option (Grid 12) := box23830_13_gram145_rightRows.map Grid.ofRows
private theorem box23830_13_gram145_right_eq : splitChild? row23830Orientation.signs box23830_13_gram145_run0 0 0 1 11 (140722214823648) true = box23830_13_gram145_right := by decide +kernel

private def box23830_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram145_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a964a04360b2a072a09164b0a3b064a0b690a960a940a24360b2a372a072a0b1a091a04194b091b0b6904250ba40a194a964b2534253a243904360b24351405194b064b0b6904250b310b253425360b254b190b1b351b051b690))).map Grid.toRows)
private def box23830_13_gram146_run0 : Option (Grid 12) := box23830_13_gram146_run0Rows.map Grid.ofRows
private theorem box23830_13_gram146_run0_eq : (box23830_13_gram145_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a964a04360b2a072a09164b0a3b064a0b690a960a940a24360b2a372a072a0b1a091a04194b091b0b6904250ba40a194a964b2534253a243904360b24351405194b064b0b6904250b310b253425360b254b190b1b351b051b690)) = box23830_13_gram146_run0 := by decide +kernel

private def box23830_13_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram146_run0.bind (run row23830Orientation.signs 16 0x40a6a09660a4a964a04360b2a072a09164b0a3b064a0b690a960a940a24360b2))).map Grid.toRows)
private def box23830_13_gram146_run32 : Option (Grid 12) := box23830_13_gram146_run32Rows.map Grid.ofRows
private theorem box23830_13_gram146_run32_eq : (box23830_13_gram146_run0.bind (run row23830Orientation.signs 16 0x40a6a09660a4a964a04360b2a072a09164b0a3b064a0b690a960a940a24360b2)) = box23830_13_gram146_run32 := by decide +kernel

private theorem box23830_13_gram146_run : box23830_13_gram145_left.bind (run row23830Orientation.signs 48 0x40a6a09660a4a964a04360b2a072a09164b0a3b064a0b690a960a940a24360b2a372a072a0b1a091a04194b091b0b6904250ba40a194a964b2534253a243904360b24351405194b064b0b6904250b310b253425360b254b190b1b351b051b690) = box23830_13_gram146_run32 :=
  run_from_eq row23830Orientation.signs 32 16 0x40a6a09660a4a964a04360b2a072a09164b0a3b064a0b690a960a940a24360b2a372a072a0b1a091a04194b091b0b6904250ba40a194a964b2534253a243904360b24351405194b064b0b6904250b310b253425360b254b190b1b351b051b690 box23830_13_gram146_run0_eq (box23830_13_gram146_run32_eq)

def box23830_13_gram146 : Tree 12 := .close 48 0x40a6a09660a4a964a04360b2a072a09164b0a3b064a0b690a960a940a24360b2a372a072a0b1a091a04194b091b0b6904250ba40a194a964b2534253a243904360b24351405194b064b0b6904250b310b253425360b254b190b1b351b051b690
private theorem box23830_13_gram146_checked : box23830_13_gram146.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram145_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram146_run (by decide +kernel)

private def box23830_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram145_right.bind (run row23830Orientation.signs 6 0xb031b39898b3b39898b1b351))).map Grid.toRows)
private def box23830_13_gram147_run0 : Option (Grid 12) := box23830_13_gram147_run0Rows.map Grid.ofRows
private theorem box23830_13_gram147_run0_eq : (box23830_13_gram145_right.bind (run row23830Orientation.signs 6 0xb031b39898b3b39898b1b351)) = box23830_13_gram147_run0 := by decide +kernel

private theorem box23830_13_gram147_run : box23830_13_gram145_right.bind (run row23830Orientation.signs 6 0xb031b39898b3b39898b1b351) = box23830_13_gram147_run0 :=
  box23830_13_gram147_run0_eq

def box23830_13_gram147 : Tree 12 := .close 6 0xb031b39898b3b39898b1b351
private theorem box23830_13_gram147_checked : box23830_13_gram147.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram145_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram147_run (by decide +kernel)

def box23830_13_gram145 : Tree 12 := .split 22 0xa372a072ba94a243a3727032a041425032107385a3949083b25342538053b3514351b0514051325021505310 1 11 (140722214823648) box23830_13_gram146 box23830_13_gram147
private theorem box23830_13_gram145_checked : box23830_13_gram145.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram144_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram145_run box23830_13_gram145_left_eq box23830_13_gram145_right_eq box23830_13_gram146_checked box23830_13_gram147_checked

private def box23830_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram144_right.bind (run row23830Orientation.signs 32 0x80b942a6a24360b2a37264b0b69064909083b2534253a24360b2a372b690321080b9b39898b39083b2532153a24360b2a3727032b690321080b9b398a39498b39083b25342532153321080b9b398738598b39083215380539043b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_13_gram148_run0 : Option (Grid 12) := box23830_13_gram148_run0Rows.map Grid.ofRows
private theorem box23830_13_gram148_run0_eq : (box23830_13_gram144_right.bind (run row23830Orientation.signs 32 0x80b942a6a24360b2a37264b0b69064909083b2534253a24360b2a372b690321080b9b39898b39083b2532153a24360b2a3727032b690321080b9b398a39498b39083b25342532153321080b9b398738598b39083215380539043b3514351b0514051325021505310)) = box23830_13_gram148_run0 := by decide +kernel

private def box23830_13_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram148_run0.bind (run row23830Orientation.signs 20 0x80b942a6a24360b2a37264b0b69064909083b2534253a24360b2a372b690321080b9b39898b39083))).map Grid.toRows)
private def box23830_13_gram148_run32 : Option (Grid 12) := box23830_13_gram148_run32Rows.map Grid.ofRows
private theorem box23830_13_gram148_run32_eq : (box23830_13_gram148_run0.bind (run row23830Orientation.signs 20 0x80b942a6a24360b2a37264b0b69064909083b2534253a24360b2a372b690321080b9b39898b39083)) = box23830_13_gram148_run32 := by decide +kernel

private theorem box23830_13_gram148_run : box23830_13_gram144_right.bind (run row23830Orientation.signs 52 0x80b942a6a24360b2a37264b0b69064909083b2534253a24360b2a372b690321080b9b39898b39083b2532153a24360b2a3727032b690321080b9b398a39498b39083b25342532153321080b9b398738598b39083215380539043b3514351b0514051325021505310) = box23830_13_gram148_run32 :=
  run_from_eq row23830Orientation.signs 32 20 0x80b942a6a24360b2a37264b0b69064909083b2534253a24360b2a372b690321080b9b39898b39083b2532153a24360b2a3727032b690321080b9b398a39498b39083b25342532153321080b9b398738598b39083215380539043b3514351b0514051325021505310 box23830_13_gram148_run0_eq (box23830_13_gram148_run32_eq)

private def box23830_13_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram148_run32 0 0 1 11 (140722214823648) false).map Grid.toRows)
private def box23830_13_gram148_left : Option (Grid 12) := box23830_13_gram148_leftRows.map Grid.ofRows
private theorem box23830_13_gram148_left_eq : splitChild? row23830Orientation.signs box23830_13_gram148_run32 0 0 1 11 (140722214823648) false = box23830_13_gram148_left := by decide +kernel

private def box23830_13_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram148_run32 0 0 1 11 (140722214823648) true).map Grid.toRows)
private def box23830_13_gram148_right : Option (Grid 12) := box23830_13_gram148_rightRows.map Grid.ofRows
private theorem box23830_13_gram148_right_eq : splitChild? row23830Orientation.signs box23830_13_gram148_run32 0 0 1 11 (140722214823648) true = box23830_13_gram148_right := by decide +kernel

private def box23830_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram148_left.bind (run row23830Orientation.signs 32 0x64a0649094a660a4a072a091a96164b091b061b0b6906190a940a194a1649083a243904360b2a372a0724351405194b064b091b061b0b690619080b99083b2534253a24360b2a37254b1b351b05191b0b690))).map Grid.toRows)
private def box23830_13_gram149_run0 : Option (Grid 12) := box23830_13_gram149_run0Rows.map Grid.ofRows
private theorem box23830_13_gram149_run0_eq : (box23830_13_gram148_left.bind (run row23830Orientation.signs 32 0x64a0649094a660a4a072a091a96164b091b061b0b6906190a940a194a1649083a243904360b2a372a0724351405194b064b091b061b0b690619080b99083b2534253a24360b2a37254b1b351b05191b0b690)) = box23830_13_gram149_run0 := by decide +kernel

private def box23830_13_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram149_run0.bind (run row23830Orientation.signs 9 0x64a0649094a660a4a072a091a96164b091b0))).map Grid.toRows)
private def box23830_13_gram149_run32 : Option (Grid 12) := box23830_13_gram149_run32Rows.map Grid.ofRows
private theorem box23830_13_gram149_run32_eq : (box23830_13_gram149_run0.bind (run row23830Orientation.signs 9 0x64a0649094a660a4a072a091a96164b091b0)) = box23830_13_gram149_run32 := by decide +kernel

private theorem box23830_13_gram149_run : box23830_13_gram148_left.bind (run row23830Orientation.signs 41 0x64a0649094a660a4a072a091a96164b091b061b0b6906190a940a194a1649083a243904360b2a372a0724351405194b064b091b061b0b690619080b99083b2534253a24360b2a37254b1b351b05191b0b690) = box23830_13_gram149_run32 :=
  run_from_eq row23830Orientation.signs 32 9 0x64a0649094a660a4a072a091a96164b091b061b0b6906190a940a194a1649083a243904360b2a372a0724351405194b064b091b061b0b690619080b99083b2534253a24360b2a37254b1b351b05191b0b690 box23830_13_gram149_run0_eq (box23830_13_gram149_run32_eq)

def box23830_13_gram149 : Tree 12 := .close 41 0x64a0649094a660a4a072a091a96164b091b061b0b6906190a940a194a1649083a243904360b2a372a0724351405194b064b091b061b0b690619080b99083b2534253a24360b2a37254b1b351b05191b0b690
private theorem box23830_13_gram149_checked : box23830_13_gram149.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram148_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram149_run (by decide +kernel)

private def box23830_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram148_right.bind (run row23830Orientation.signs 4 0xb031b39898b3b351))).map Grid.toRows)
private def box23830_13_gram150_run0 : Option (Grid 12) := box23830_13_gram150_run0Rows.map Grid.ofRows
private theorem box23830_13_gram150_run0_eq : (box23830_13_gram148_right.bind (run row23830Orientation.signs 4 0xb031b39898b3b351)) = box23830_13_gram150_run0 := by decide +kernel

private theorem box23830_13_gram150_run : box23830_13_gram148_right.bind (run row23830Orientation.signs 4 0xb031b39898b3b351) = box23830_13_gram150_run0 :=
  box23830_13_gram150_run0_eq

def box23830_13_gram150 : Tree 12 := .close 4 0xb031b39898b3b351
private theorem box23830_13_gram150_checked : box23830_13_gram150.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram148_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram150_run (by decide +kernel)

def box23830_13_gram148 : Tree 12 := .split 52 0x80b942a6a24360b2a37264b0b69064909083b2534253a24360b2a372b690321080b9b39898b39083b2532153a24360b2a3727032b690321080b9b398a39498b39083b25342532153321080b9b398738598b39083215380539043b3514351b0514051325021505310 1 11 (140722214823648) box23830_13_gram149 box23830_13_gram150
private theorem box23830_13_gram148_checked : box23830_13_gram148.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram144_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram148_run box23830_13_gram148_left_eq box23830_13_gram148_right_eq box23830_13_gram149_checked box23830_13_gram150_checked

def box23830_13_gram144 : Tree 12 := .split 2 0x80b954b1 0 5 (198219201960087) box23830_13_gram145 box23830_13_gram148
private theorem box23830_13_gram144_checked : box23830_13_gram144.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram143_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram144_run box23830_13_gram144_left_eq box23830_13_gram144_right_eq box23830_13_gram145_checked box23830_13_gram148_checked

private def box23830_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram143_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_13_gram151_run0 : Option (Grid 12) := box23830_13_gram151_run0Rows.map Grid.ofRows
private theorem box23830_13_gram151_run0_eq : (box23830_13_gram143_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_13_gram151_run0 := by decide +kernel

private theorem box23830_13_gram151_run : box23830_13_gram143_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_13_gram151_run0 :=
  box23830_13_gram151_run0_eq

def box23830_13_gram151 : Tree 12 := .close 1 0x98b1
private theorem box23830_13_gram151_checked : box23830_13_gram151.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram143_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram151_run (by decide +kernel)

def box23830_13_gram143 : Tree 12 := .split 0 0x0 1 11 (146105068286568) box23830_13_gram144 box23830_13_gram151
private theorem box23830_13_gram143_checked : box23830_13_gram143.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram137_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram143_run box23830_13_gram143_left_eq box23830_13_gram143_right_eq box23830_13_gram144_checked box23830_13_gram151_checked

def box23830_13_gram137 : Tree 12 := .split 6 0x61b9b690b398a1b498b1b051 0 5 (187478418084601) box23830_13_gram138 box23830_13_gram143
theorem box23830_13_gram137_checked : box23830_13_gram137.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram111_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram137_run box23830_13_gram137_left_eq box23830_13_gram137_right_eq box23830_13_gram138_checked box23830_13_gram143_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
