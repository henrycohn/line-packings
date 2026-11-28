module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box10.Bounds

/-! # Gram checks for row 23830 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram0_right.bind (run row23830Orientation.signs 12 0x502121303210215321303210215321303210215332102153))).map Grid.toRows)
private def box23830_10_gram60_run0 : Option (Grid 12) := box23830_10_gram60_run0Rows.map Grid.ofRows
private theorem box23830_10_gram60_run0_eq : (box23830_10_gram0_right.bind (run row23830Orientation.signs 12 0x502121303210215321303210215321303210215332102153)) = box23830_10_gram60_run0 := by decide +kernel

private theorem box23830_10_gram60_run : box23830_10_gram0_right.bind (run row23830Orientation.signs 12 0x502121303210215321303210215321303210215332102153) = box23830_10_gram60_run0 :=
  box23830_10_gram60_run0_eq

private def box23830_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram60_run0 0 0 1 11 (158082319052708) false).map Grid.toRows)
private def box23830_10_gram60_left : Option (Grid 12) := box23830_10_gram60_leftRows.map Grid.ofRows
private theorem box23830_10_gram60_left_eq : splitChild? row23830Orientation.signs box23830_10_gram60_run0 0 0 1 11 (158082319052708) false = box23830_10_gram60_left := by decide +kernel

private def box23830_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram60_run0 0 0 1 11 (158082319052708) true).map Grid.toRows)
private def box23830_10_gram60_right : Option (Grid 12) := box23830_10_gram60_rightRows.map Grid.ofRows
private theorem box23830_10_gram60_right_eq : splitChild? row23830Orientation.signs box23830_10_gram60_run0 0 0 1 11 (158082319052708) true = box23830_10_gram60_right := by decide +kernel

private theorem box23830_10_gram61_run : box23830_10_gram60_left.bind (run row23830Orientation.signs 0 0x0) = box23830_10_gram60_left :=
  run_from_zero row23830Orientation.signs 0 box23830_10_gram60_left

private def box23830_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram60_left 0 0 0 5 (164877039078830) false).map Grid.toRows)
private def box23830_10_gram61_left : Option (Grid 12) := box23830_10_gram61_leftRows.map Grid.ofRows
private theorem box23830_10_gram61_left_eq : splitChild? row23830Orientation.signs box23830_10_gram60_left 0 0 0 5 (164877039078830) false = box23830_10_gram61_left := by decide +kernel

private def box23830_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram60_left 0 0 0 5 (164877039078830) true).map Grid.toRows)
private def box23830_10_gram61_right : Option (Grid 12) := box23830_10_gram61_rightRows.map Grid.ofRows
private theorem box23830_10_gram61_right_eq : splitChild? row23830Orientation.signs box23830_10_gram60_left 0 0 0 5 (164877039078830) true = box23830_10_gram61_right := by decide +kernel

private def box23830_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram61_left.bind (run row23830Orientation.signs 20 0x31202153325153212150213053203210502121502130321021535021215021305320321050212150))).map Grid.toRows)
private def box23830_10_gram62_run0 : Option (Grid 12) := box23830_10_gram62_run0Rows.map Grid.ofRows
private theorem box23830_10_gram62_run0_eq : (box23830_10_gram61_left.bind (run row23830Orientation.signs 20 0x31202153325153212150213053203210502121502130321021535021215021305320321050212150)) = box23830_10_gram62_run0 := by decide +kernel

private theorem box23830_10_gram62_run : box23830_10_gram61_left.bind (run row23830Orientation.signs 20 0x31202153325153212150213053203210502121502130321021535021215021305320321050212150) = box23830_10_gram62_run0 :=
  box23830_10_gram62_run0_eq

def box23830_10_gram62 : Tree 12 := .close 20 0x31202153325153212150213053203210502121502130321021535021215021305320321050212150
private theorem box23830_10_gram62_checked : box23830_10_gram62.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram61_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram62_run (by decide +kernel)

private theorem box23830_10_gram63_run : box23830_10_gram61_right.bind (run row23830Orientation.signs 0 0x0) = box23830_10_gram61_right :=
  run_from_zero row23830Orientation.signs 0 box23830_10_gram61_right

private def box23830_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram61_right 0 0 1 11 (135802885687965) false).map Grid.toRows)
private def box23830_10_gram63_left : Option (Grid 12) := box23830_10_gram63_leftRows.map Grid.ofRows
private theorem box23830_10_gram63_left_eq : splitChild? row23830Orientation.signs box23830_10_gram61_right 0 0 1 11 (135802885687965) false = box23830_10_gram63_left := by decide +kernel

private def box23830_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram61_right 0 0 1 11 (135802885687965) true).map Grid.toRows)
private def box23830_10_gram63_right : Option (Grid 12) := box23830_10_gram63_rightRows.map Grid.ofRows
private theorem box23830_10_gram63_right_eq : splitChild? row23830Orientation.signs box23830_10_gram61_right 0 0 1 11 (135802885687965) true = box23830_10_gram63_right := by decide +kernel

private theorem box23830_10_gram64_run : box23830_10_gram63_left.bind (run row23830Orientation.signs 0 0x0) = box23830_10_gram63_left :=
  run_from_zero row23830Orientation.signs 0 box23830_10_gram63_left

private def box23830_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram63_left 0 0 0 5 (186364358596802) false).map Grid.toRows)
private def box23830_10_gram64_left : Option (Grid 12) := box23830_10_gram64_leftRows.map Grid.ofRows
private theorem box23830_10_gram64_left_eq : splitChild? row23830Orientation.signs box23830_10_gram63_left 0 0 0 5 (186364358596802) false = box23830_10_gram64_left := by decide +kernel

private def box23830_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram63_left 0 0 0 5 (186364358596802) true).map Grid.toRows)
private def box23830_10_gram64_right : Option (Grid 12) := box23830_10_gram64_rightRows.map Grid.ofRows
private theorem box23830_10_gram64_right_eq : splitChild? row23830Orientation.signs box23830_10_gram63_left 0 0 0 5 (186364358596802) true = box23830_10_gram64_right := by decide +kernel

private def box23830_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram64_left.bind (run row23830Orientation.signs 11 0x21303210213032102130321073857032325021505310))).map Grid.toRows)
private def box23830_10_gram65_run0 : Option (Grid 12) := box23830_10_gram65_run0Rows.map Grid.ofRows
private theorem box23830_10_gram65_run0_eq : (box23830_10_gram64_left.bind (run row23830Orientation.signs 11 0x21303210213032102130321073857032325021505310)) = box23830_10_gram65_run0 := by decide +kernel

private theorem box23830_10_gram65_run : box23830_10_gram64_left.bind (run row23830Orientation.signs 11 0x21303210213032102130321073857032325021505310) = box23830_10_gram65_run0 :=
  box23830_10_gram65_run0_eq

private def box23830_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram65_run0 0 0 1 11 (124663169005593) false).map Grid.toRows)
private def box23830_10_gram65_left : Option (Grid 12) := box23830_10_gram65_leftRows.map Grid.ofRows
private theorem box23830_10_gram65_left_eq : splitChild? row23830Orientation.signs box23830_10_gram65_run0 0 0 1 11 (124663169005593) false = box23830_10_gram65_left := by decide +kernel

private def box23830_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram65_run0 0 0 1 11 (124663169005593) true).map Grid.toRows)
private def box23830_10_gram65_right : Option (Grid 12) := box23830_10_gram65_rightRows.map Grid.ofRows
private theorem box23830_10_gram65_right_eq : splitChild? row23830Orientation.signs box23830_10_gram65_run0 0 0 1 11 (124663169005593) true = box23830_10_gram65_right := by decide +kernel

private def box23830_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram65_left.bind (run row23830Orientation.signs 7 0xa394435142514051b69054b1b051))).map Grid.toRows)
private def box23830_10_gram66_run0 : Option (Grid 12) := box23830_10_gram66_run0Rows.map Grid.ofRows
private theorem box23830_10_gram66_run0_eq : (box23830_10_gram65_left.bind (run row23830Orientation.signs 7 0xa394435142514051b69054b1b051)) = box23830_10_gram66_run0 := by decide +kernel

private theorem box23830_10_gram66_run : box23830_10_gram65_left.bind (run row23830Orientation.signs 7 0xa394435142514051b69054b1b051) = box23830_10_gram66_run0 :=
  box23830_10_gram66_run0_eq

private def box23830_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram66_run0 0 0 0 5 (175620698837816) false).map Grid.toRows)
private def box23830_10_gram66_left : Option (Grid 12) := box23830_10_gram66_leftRows.map Grid.ofRows
private theorem box23830_10_gram66_left_eq : splitChild? row23830Orientation.signs box23830_10_gram66_run0 0 0 0 5 (175620698837816) false = box23830_10_gram66_left := by decide +kernel

private def box23830_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram66_run0 0 0 0 5 (175620698837816) true).map Grid.toRows)
private def box23830_10_gram66_right : Option (Grid 12) := box23830_10_gram66_rightRows.map Grid.ofRows
private theorem box23830_10_gram66_right_eq : splitChild? row23830Orientation.signs box23830_10_gram66_run0 0 0 0 5 (175620698837816) true = box23830_10_gram66_right := by decide +kernel

private def box23830_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram66_left.bind (run row23830Orientation.signs 32 0x60a4a094a964a072a2b164b064a0b690ba4021303210a1b4a16461b260b26172a072a091b251a04164b0b690ba4021307120321076a4ba94a194a964a164a24361b260b2a372a072b251425194b064b091b061b0b6902130742032107385a3947053a243a37243514251b0514051325021505310))).map Grid.toRows)
private def box23830_10_gram67_run0 : Option (Grid 12) := box23830_10_gram67_run0Rows.map Grid.ofRows
private theorem box23830_10_gram67_run0_eq : (box23830_10_gram66_left.bind (run row23830Orientation.signs 32 0x60a4a094a964a072a2b164b064a0b690ba4021303210a1b4a16461b260b26172a072a091b251a04164b0b690ba4021307120321076a4ba94a194a964a164a24361b260b2a372a072b251425194b064b091b061b0b6902130742032107385a3947053a243a37243514251b0514051325021505310)) = box23830_10_gram67_run0 := by decide +kernel

private def box23830_10_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram67_run0.bind (run row23830Orientation.signs 26 0x60a4a094a964a072a2b164b064a0b690ba4021303210a1b4a16461b260b26172a072a091b251a04164b0b690ba40213071203210))).map Grid.toRows)
private def box23830_10_gram67_run32 : Option (Grid 12) := box23830_10_gram67_run32Rows.map Grid.ofRows
private theorem box23830_10_gram67_run32_eq : (box23830_10_gram67_run0.bind (run row23830Orientation.signs 26 0x60a4a094a964a072a2b164b064a0b690ba4021303210a1b4a16461b260b26172a072a091b251a04164b0b690ba40213071203210)) = box23830_10_gram67_run32 := by decide +kernel

private theorem box23830_10_gram67_run : box23830_10_gram66_left.bind (run row23830Orientation.signs 58 0x60a4a094a964a072a2b164b064a0b690ba4021303210a1b4a16461b260b26172a072a091b251a04164b0b690ba4021307120321076a4ba94a194a964a164a24361b260b2a372a072b251425194b064b091b061b0b6902130742032107385a3947053a243a37243514251b0514051325021505310) = box23830_10_gram67_run32 :=
  run_from_eq row23830Orientation.signs 32 26 0x60a4a094a964a072a2b164b064a0b690ba4021303210a1b4a16461b260b26172a072a091b251a04164b0b690ba4021307120321076a4ba94a194a964a164a24361b260b2a372a072b251425194b064b091b061b0b6902130742032107385a3947053a243a37243514251b0514051325021505310 box23830_10_gram67_run0_eq (box23830_10_gram67_run32_eq)

def box23830_10_gram67 : Tree 12 := .close 58 0x60a4a094a964a072a2b164b064a0b690ba4021303210a1b4a16461b260b26172a072a091b251a04164b0b690ba4021307120321076a4ba94a194a964a164a24361b260b2a372a072b251425194b064b091b061b0b6902130742032107385a3947053a243a37243514251b0514051325021505310
private theorem box23830_10_gram67_checked : box23830_10_gram67.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram66_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram67_run (by decide +kernel)

private def box23830_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram66_right.bind (run row23830Orientation.signs 17 0x94a6a940a0727053a243a37294b064b032107385a243a3724351b051425021505310))).map Grid.toRows)
private def box23830_10_gram68_run0 : Option (Grid 12) := box23830_10_gram68_run0Rows.map Grid.ofRows
private theorem box23830_10_gram68_run0_eq : (box23830_10_gram66_right.bind (run row23830Orientation.signs 17 0x94a6a940a0727053a243a37294b064b032107385a243a3724351b051425021505310)) = box23830_10_gram68_run0 := by decide +kernel

private theorem box23830_10_gram68_run : box23830_10_gram66_right.bind (run row23830Orientation.signs 17 0x94a6a940a0727053a243a37294b064b032107385a243a3724351b051425021505310) = box23830_10_gram68_run0 :=
  box23830_10_gram68_run0_eq

def box23830_10_gram68 : Tree 12 := .close 17 0x94a6a940a0727053a243a37294b064b032107385a243a3724351b051425021505310
private theorem box23830_10_gram68_checked : box23830_10_gram68.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram66_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram68_run (by decide +kernel)

def box23830_10_gram66 : Tree 12 := .split 7 0xa394435142514051b69054b1b051 0 5 (175620698837816) box23830_10_gram67 box23830_10_gram68
private theorem box23830_10_gram66_checked : box23830_10_gram66.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram65_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram66_run box23830_10_gram66_left_eq box23830_10_gram66_right_eq box23830_10_gram67_checked box23830_10_gram68_checked

private def box23830_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram65_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_10_gram69_run0 : Option (Grid 12) := box23830_10_gram69_run0Rows.map Grid.ofRows
private theorem box23830_10_gram69_run0_eq : (box23830_10_gram65_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_10_gram69_run0 := by decide +kernel

private theorem box23830_10_gram69_run : box23830_10_gram65_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_10_gram69_run0 :=
  box23830_10_gram69_run0_eq

private def box23830_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram69_run0 0 0 0 5 (175620698837816) false).map Grid.toRows)
private def box23830_10_gram69_left : Option (Grid 12) := box23830_10_gram69_leftRows.map Grid.ofRows
private theorem box23830_10_gram69_left_eq : splitChild? row23830Orientation.signs box23830_10_gram69_run0 0 0 0 5 (175620698837816) false = box23830_10_gram69_left := by decide +kernel

private def box23830_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram69_run0 0 0 0 5 (175620698837816) true).map Grid.toRows)
private def box23830_10_gram69_right : Option (Grid 12) := box23830_10_gram69_rightRows.map Grid.ofRows
private theorem box23830_10_gram69_right_eq : splitChild? row23830Orientation.signs box23830_10_gram69_run0 0 0 0 5 (175620698837816) true = box23830_10_gram69_right := by decide +kernel

private def box23830_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram69_left.bind (run row23830Orientation.signs 29 0x60a4a072a091a961a04164b0b690a1647053a24361b260b2a372b251425164b091b061b0b6904390425021303210a3944351b051405121505310))).map Grid.toRows)
private def box23830_10_gram70_run0 : Option (Grid 12) := box23830_10_gram70_run0Rows.map Grid.ofRows
private theorem box23830_10_gram70_run0_eq : (box23830_10_gram69_left.bind (run row23830Orientation.signs 29 0x60a4a072a091a961a04164b0b690a1647053a24361b260b2a372b251425164b091b061b0b6904390425021303210a3944351b051405121505310)) = box23830_10_gram70_run0 := by decide +kernel

private theorem box23830_10_gram70_run : box23830_10_gram69_left.bind (run row23830Orientation.signs 29 0x60a4a072a091a961a04164b0b690a1647053a24361b260b2a372b251425164b091b061b0b6904390425021303210a3944351b051405121505310) = box23830_10_gram70_run0 :=
  box23830_10_gram70_run0_eq

def box23830_10_gram70 : Tree 12 := .close 29 0x60a4a072a091a961a04164b0b690a1647053a24361b260b2a372b251425164b091b061b0b6904390425021303210a3944351b051405121505310
private theorem box23830_10_gram70_checked : box23830_10_gram70.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram69_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram70_run (by decide +kernel)

private def box23830_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram69_right.bind (run row23830Orientation.signs 22 0x94a664b0b690a94060b2a072b6907053a243a37294b032107385a394b2534253b3514351b051405121505310))).map Grid.toRows)
private def box23830_10_gram71_run0 : Option (Grid 12) := box23830_10_gram71_run0Rows.map Grid.ofRows
private theorem box23830_10_gram71_run0_eq : (box23830_10_gram69_right.bind (run row23830Orientation.signs 22 0x94a664b0b690a94060b2a072b6907053a243a37294b032107385a394b2534253b3514351b051405121505310)) = box23830_10_gram71_run0 := by decide +kernel

private theorem box23830_10_gram71_run : box23830_10_gram69_right.bind (run row23830Orientation.signs 22 0x94a664b0b690a94060b2a072b6907053a243a37294b032107385a394b2534253b3514351b051405121505310) = box23830_10_gram71_run0 :=
  box23830_10_gram71_run0_eq

def box23830_10_gram71 : Tree 12 := .close 22 0x94a664b0b690a94060b2a072b6907053a243a37294b032107385a394b2534253b3514351b051405121505310
private theorem box23830_10_gram71_checked : box23830_10_gram71.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram69_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram71_run (by decide +kernel)

def box23830_10_gram69 : Tree 12 := .split 1 0x54b1 0 5 (175620698837816) box23830_10_gram70 box23830_10_gram71
private theorem box23830_10_gram69_checked : box23830_10_gram69.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram65_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram69_run box23830_10_gram69_left_eq box23830_10_gram69_right_eq box23830_10_gram70_checked box23830_10_gram71_checked

def box23830_10_gram65 : Tree 12 := .split 11 0x21303210213032102130321073857032325021505310 1 11 (124663169005593) box23830_10_gram66 box23830_10_gram69
private theorem box23830_10_gram65_checked : box23830_10_gram65.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram64_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram65_run box23830_10_gram65_left_eq box23830_10_gram65_right_eq box23830_10_gram66_checked box23830_10_gram69_checked

private def box23830_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram64_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_10_gram72_run0 : Option (Grid 12) := box23830_10_gram72_run0Rows.map Grid.ofRows
private theorem box23830_10_gram72_run0_eq : (box23830_10_gram64_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_10_gram72_run0 := by decide +kernel

private theorem box23830_10_gram72_run : box23830_10_gram64_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_10_gram72_run0 :=
  box23830_10_gram72_run0_eq

private def box23830_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram72_run0 0 0 1 11 (124663169005593) false).map Grid.toRows)
private def box23830_10_gram72_left : Option (Grid 12) := box23830_10_gram72_leftRows.map Grid.ofRows
private theorem box23830_10_gram72_left_eq : splitChild? row23830Orientation.signs box23830_10_gram72_run0 0 0 1 11 (124663169005593) false = box23830_10_gram72_left := by decide +kernel

private def box23830_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram72_run0 0 0 1 11 (124663169005593) true).map Grid.toRows)
private def box23830_10_gram72_right : Option (Grid 12) := box23830_10_gram72_rightRows.map Grid.ofRows
private theorem box23830_10_gram72_right_eq : splitChild? row23830Orientation.signs box23830_10_gram72_run0 0 0 1 11 (124663169005593) true = box23830_10_gram72_right := by decide +kernel

private def box23830_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram72_left.bind (run row23830Orientation.signs 4 0x405198b354b1b351))).map Grid.toRows)
private def box23830_10_gram73_run0 : Option (Grid 12) := box23830_10_gram73_run0Rows.map Grid.ofRows
private theorem box23830_10_gram73_run0_eq : (box23830_10_gram72_left.bind (run row23830Orientation.signs 4 0x405198b354b1b351)) = box23830_10_gram73_run0 := by decide +kernel

private theorem box23830_10_gram73_run : box23830_10_gram72_left.bind (run row23830Orientation.signs 4 0x405198b354b1b351) = box23830_10_gram73_run0 :=
  box23830_10_gram73_run0_eq

private def box23830_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram73_run0 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box23830_10_gram73_left : Option (Grid 12) := box23830_10_gram73_leftRows.map Grid.ofRows
private theorem box23830_10_gram73_left_eq : splitChild? row23830Orientation.signs box23830_10_gram73_run0 0 0 0 5 (197108018355788) false = box23830_10_gram73_left := by decide +kernel

private def box23830_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram73_run0 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box23830_10_gram73_right : Option (Grid 12) := box23830_10_gram73_rightRows.map Grid.ofRows
private theorem box23830_10_gram73_right_eq : splitChild? row23830Orientation.signs box23830_10_gram73_run0 0 0 0 5 (197108018355788) true = box23830_10_gram73_right := by decide +kernel

private def box23830_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram73_left.bind (run row23830Orientation.signs 18 0xa372a072a243a372ba944253a243a372703232107385a394425343514051325021505310))).map Grid.toRows)
private def box23830_10_gram74_run0 : Option (Grid 12) := box23830_10_gram74_run0Rows.map Grid.ofRows
private theorem box23830_10_gram74_run0_eq : (box23830_10_gram73_left.bind (run row23830Orientation.signs 18 0xa372a072a243a372ba944253a243a372703232107385a394425343514051325021505310)) = box23830_10_gram74_run0 := by decide +kernel

private theorem box23830_10_gram74_run : box23830_10_gram73_left.bind (run row23830Orientation.signs 18 0xa372a072a243a372ba944253a243a372703232107385a394425343514051325021505310) = box23830_10_gram74_run0 :=
  box23830_10_gram74_run0_eq

private def box23830_10_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram74_run0 0 0 1 11 (119093310664407) false).map Grid.toRows)
private def box23830_10_gram74_left : Option (Grid 12) := box23830_10_gram74_leftRows.map Grid.ofRows
private theorem box23830_10_gram74_left_eq : splitChild? row23830Orientation.signs box23830_10_gram74_run0 0 0 1 11 (119093310664407) false = box23830_10_gram74_left := by decide +kernel

private def box23830_10_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram74_run0 0 0 1 11 (119093310664407) true).map Grid.toRows)
private def box23830_10_gram74_right : Option (Grid 12) := box23830_10_gram74_rightRows.map Grid.ofRows
private theorem box23830_10_gram74_right_eq : splitChild? row23830Orientation.signs box23830_10_gram74_run0 0 0 1 11 (119093310664407) true = box23830_10_gram74_right := by decide +kernel

private def box23830_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram74_left.bind (run row23830Orientation.signs 11 0x94a6a940a07294b064b0b690a2434351405154b1b051))).map Grid.toRows)
private def box23830_10_gram75_run0 : Option (Grid 12) := box23830_10_gram75_run0Rows.map Grid.ofRows
private theorem box23830_10_gram75_run0_eq : (box23830_10_gram74_left.bind (run row23830Orientation.signs 11 0x94a6a940a07294b064b0b690a2434351405154b1b051)) = box23830_10_gram75_run0 := by decide +kernel

private theorem box23830_10_gram75_run : box23830_10_gram74_left.bind (run row23830Orientation.signs 11 0x94a6a940a07294b064b0b690a2434351405154b1b051) = box23830_10_gram75_run0 :=
  box23830_10_gram75_run0_eq

def box23830_10_gram75 : Tree 12 := .close 11 0x94a6a940a07294b064b0b690a2434351405154b1b051
private theorem box23830_10_gram75_checked : box23830_10_gram75.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram74_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram75_run (by decide +kernel)

private def box23830_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram74_right.bind (run row23830Orientation.signs 28 0x40a6a09660a4a072a0b1ba40a940a296a1b4a964a243a372a07294b064b0b690ba40a94092404253a24390434351405194b0425354b1b051))).map Grid.toRows)
private def box23830_10_gram76_run0 : Option (Grid 12) := box23830_10_gram76_run0Rows.map Grid.ofRows
private theorem box23830_10_gram76_run0_eq : (box23830_10_gram74_right.bind (run row23830Orientation.signs 28 0x40a6a09660a4a072a0b1ba40a940a296a1b4a964a243a372a07294b064b0b690ba40a94092404253a24390434351405194b0425354b1b051)) = box23830_10_gram76_run0 := by decide +kernel

private theorem box23830_10_gram76_run : box23830_10_gram74_right.bind (run row23830Orientation.signs 28 0x40a6a09660a4a072a0b1ba40a940a296a1b4a964a243a372a07294b064b0b690ba40a94092404253a24390434351405194b0425354b1b051) = box23830_10_gram76_run0 :=
  box23830_10_gram76_run0_eq

def box23830_10_gram76 : Tree 12 := .close 28 0x40a6a09660a4a072a0b1ba40a940a296a1b4a964a243a372a07294b064b0b690ba40a94092404253a24390434351405194b0425354b1b051
private theorem box23830_10_gram76_checked : box23830_10_gram76.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram74_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram76_run (by decide +kernel)

def box23830_10_gram74 : Tree 12 := .split 18 0xa372a072a243a372ba944253a243a372703232107385a394425343514051325021505310 1 11 (119093310664407) box23830_10_gram75 box23830_10_gram76
private theorem box23830_10_gram74_checked : box23830_10_gram74.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram73_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram74_run box23830_10_gram74_left_eq box23830_10_gram74_right_eq box23830_10_gram75_checked box23830_10_gram76_checked

private def box23830_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram73_right.bind (run row23830Orientation.signs 26 0xa372a07232102153a243a3723210ba9442532153a243a372703294b032107385a39490834253215380534351b051325021505310))).map Grid.toRows)
private def box23830_10_gram77_run0 : Option (Grid 12) := box23830_10_gram77_run0Rows.map Grid.ofRows
private theorem box23830_10_gram77_run0_eq : (box23830_10_gram73_right.bind (run row23830Orientation.signs 26 0xa372a07232102153a243a3723210ba9442532153a243a372703294b032107385a39490834253215380534351b051325021505310)) = box23830_10_gram77_run0 := by decide +kernel

private theorem box23830_10_gram77_run : box23830_10_gram73_right.bind (run row23830Orientation.signs 26 0xa372a07232102153a243a3723210ba9442532153a243a372703294b032107385a39490834253215380534351b051325021505310) = box23830_10_gram77_run0 :=
  box23830_10_gram77_run0_eq

private def box23830_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram77_run0 0 0 1 11 (119093310664407) false).map Grid.toRows)
private def box23830_10_gram77_left : Option (Grid 12) := box23830_10_gram77_leftRows.map Grid.ofRows
private theorem box23830_10_gram77_left_eq : splitChild? row23830Orientation.signs box23830_10_gram77_run0 0 0 1 11 (119093310664407) false = box23830_10_gram77_left := by decide +kernel

private def box23830_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram77_run0 0 0 1 11 (119093310664407) true).map Grid.toRows)
private def box23830_10_gram77_right : Option (Grid 12) := box23830_10_gram77_rightRows.map Grid.ofRows
private theorem box23830_10_gram77_right_eq : splitChild? row23830Orientation.signs box23830_10_gram77_run0 0 0 1 11 (119093310664407) true = box23830_10_gram77_right := by decide +kernel

private def box23830_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram77_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a072a962a0b1ba40a940a296a1b4a164a243a372a072703264b06490ba40a94092403240a0544253a543a24343514051a54194b061b0b690a1b4425354b1b051))).map Grid.toRows)
private def box23830_10_gram78_run0 : Option (Grid 12) := box23830_10_gram78_run0Rows.map Grid.ofRows
private theorem box23830_10_gram78_run0_eq : (box23830_10_gram77_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a072a962a0b1ba40a940a296a1b4a164a243a372a072703264b06490ba40a94092403240a0544253a543a24343514051a54194b061b0b690a1b4425354b1b051)) = box23830_10_gram78_run0 := by decide +kernel

private def box23830_10_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram78_run0.bind (run row23830Orientation.signs 3 0x40a6a09660a4))).map Grid.toRows)
private def box23830_10_gram78_run32 : Option (Grid 12) := box23830_10_gram78_run32Rows.map Grid.ofRows
private theorem box23830_10_gram78_run32_eq : (box23830_10_gram78_run0.bind (run row23830Orientation.signs 3 0x40a6a09660a4)) = box23830_10_gram78_run32 := by decide +kernel

private theorem box23830_10_gram78_run : box23830_10_gram77_left.bind (run row23830Orientation.signs 35 0x40a6a09660a4a072a962a0b1ba40a940a296a1b4a164a243a372a072703264b06490ba40a94092403240a0544253a543a24343514051a54194b061b0b690a1b4425354b1b051) = box23830_10_gram78_run32 :=
  run_from_eq row23830Orientation.signs 32 3 0x40a6a09660a4a072a962a0b1ba40a940a296a1b4a164a243a372a072703264b06490ba40a94092403240a0544253a543a24343514051a54194b061b0b690a1b4425354b1b051 box23830_10_gram78_run0_eq (box23830_10_gram78_run32_eq)

def box23830_10_gram78 : Tree 12 := .close 35 0x40a6a09660a4a072a962a0b1ba40a940a296a1b4a164a243a372a072703264b06490ba40a94092403240a0544253a543a24343514051a54194b061b0b690a1b4425354b1b051
private theorem box23830_10_gram78_checked : box23830_10_gram78.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram77_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram78_run (by decide +kernel)

private def box23830_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram77_right.bind (run row23830Orientation.signs 28 0x60a4a072a0b1ba40a296a1b4a164a07264b061b0b6906490ba40a9409240a243904360b24351405194b0b690b253425354b1b351b251b051))).map Grid.toRows)
private def box23830_10_gram79_run0 : Option (Grid 12) := box23830_10_gram79_run0Rows.map Grid.ofRows
private theorem box23830_10_gram79_run0_eq : (box23830_10_gram77_right.bind (run row23830Orientation.signs 28 0x60a4a072a0b1ba40a296a1b4a164a07264b061b0b6906490ba40a9409240a243904360b24351405194b0b690b253425354b1b351b251b051)) = box23830_10_gram79_run0 := by decide +kernel

private theorem box23830_10_gram79_run : box23830_10_gram77_right.bind (run row23830Orientation.signs 28 0x60a4a072a0b1ba40a296a1b4a164a07264b061b0b6906490ba40a9409240a243904360b24351405194b0b690b253425354b1b351b251b051) = box23830_10_gram79_run0 :=
  box23830_10_gram79_run0_eq

def box23830_10_gram79 : Tree 12 := .close 28 0x60a4a072a0b1ba40a296a1b4a164a07264b061b0b6906490ba40a9409240a243904360b24351405194b0b690b253425354b1b351b251b051
private theorem box23830_10_gram79_checked : box23830_10_gram79.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram77_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram79_run (by decide +kernel)

def box23830_10_gram77 : Tree 12 := .split 26 0xa372a07232102153a243a3723210ba9442532153a243a372703294b032107385a39490834253215380534351b051325021505310 1 11 (119093310664407) box23830_10_gram78 box23830_10_gram79
private theorem box23830_10_gram77_checked : box23830_10_gram77.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram73_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram77_run box23830_10_gram77_left_eq box23830_10_gram77_right_eq box23830_10_gram78_checked box23830_10_gram79_checked

def box23830_10_gram73 : Tree 12 := .split 4 0x405198b354b1b351 0 5 (197108018355788) box23830_10_gram74 box23830_10_gram77
private theorem box23830_10_gram73_checked : box23830_10_gram73.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram73_run box23830_10_gram73_left_eq box23830_10_gram73_right_eq box23830_10_gram74_checked box23830_10_gram77_checked

private def box23830_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram72_right.bind (run row23830Orientation.signs 6 0xa39442534351405198b154b1))).map Grid.toRows)
private def box23830_10_gram80_run0 : Option (Grid 12) := box23830_10_gram80_run0Rows.map Grid.ofRows
private theorem box23830_10_gram80_run0_eq : (box23830_10_gram72_right.bind (run row23830Orientation.signs 6 0xa39442534351405198b154b1)) = box23830_10_gram80_run0 := by decide +kernel

private theorem box23830_10_gram80_run : box23830_10_gram72_right.bind (run row23830Orientation.signs 6 0xa39442534351405198b154b1) = box23830_10_gram80_run0 :=
  box23830_10_gram80_run0_eq

private def box23830_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram80_run0 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box23830_10_gram80_left : Option (Grid 12) := box23830_10_gram80_leftRows.map Grid.ofRows
private theorem box23830_10_gram80_left_eq : splitChild? row23830Orientation.signs box23830_10_gram80_run0 0 0 0 5 (197108018355788) false = box23830_10_gram80_left := by decide +kernel

private def box23830_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram80_run0 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box23830_10_gram80_right : Option (Grid 12) := box23830_10_gram80_rightRows.map Grid.ofRows
private theorem box23830_10_gram80_right_eq : splitChild? row23830Orientation.signs box23830_10_gram80_run0 0 0 0 5 (197108018355788) true = box23830_10_gram80_right := by decide +kernel

private def box23830_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram80_left.bind (run row23830Orientation.signs 27 0x94a66490a94094a6a072a940a243a372a072a243a3724253a243a372703294b064b0b69042503210738542534351b051405121505310))).map Grid.toRows)
private def box23830_10_gram81_run0 : Option (Grid 12) := box23830_10_gram81_run0Rows.map Grid.ofRows
private theorem box23830_10_gram81_run0_eq : (box23830_10_gram80_left.bind (run row23830Orientation.signs 27 0x94a66490a94094a6a072a940a243a372a072a243a3724253a243a372703294b064b0b69042503210738542534351b051405121505310)) = box23830_10_gram81_run0 := by decide +kernel

private theorem box23830_10_gram81_run : box23830_10_gram80_left.bind (run row23830Orientation.signs 27 0x94a66490a94094a6a072a940a243a372a072a243a3724253a243a372703294b064b0b69042503210738542534351b051405121505310) = box23830_10_gram81_run0 :=
  box23830_10_gram81_run0_eq

def box23830_10_gram81 : Tree 12 := .close 27 0x94a66490a94094a6a072a940a243a372a072a243a3724253a243a372703294b064b0b69042503210738542534351b051405121505310
private theorem box23830_10_gram81_checked : box23830_10_gram81.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram80_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram81_run (by decide +kernel)

private def box23830_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram80_right.bind (run row23830Orientation.signs 32 0x94a66490a94094a6a07264b0b690a940a24360b2a372a0727032b2514253a243a37294b0b690321073859083b253425321538053a243a372b3514351b05140514250325021505310))).map Grid.toRows)
private def box23830_10_gram82_run0 : Option (Grid 12) := box23830_10_gram82_run0Rows.map Grid.ofRows
private theorem box23830_10_gram82_run0_eq : (box23830_10_gram80_right.bind (run row23830Orientation.signs 32 0x94a66490a94094a6a07264b0b690a940a24360b2a372a0727032b2514253a243a37294b0b690321073859083b253425321538053a243a372b3514351b05140514250325021505310)) = box23830_10_gram82_run0 := by decide +kernel

private def box23830_10_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram82_run0.bind (run row23830Orientation.signs 4 0x94a66490a94094a6))).map Grid.toRows)
private def box23830_10_gram82_run32 : Option (Grid 12) := box23830_10_gram82_run32Rows.map Grid.ofRows
private theorem box23830_10_gram82_run32_eq : (box23830_10_gram82_run0.bind (run row23830Orientation.signs 4 0x94a66490a94094a6)) = box23830_10_gram82_run32 := by decide +kernel

private theorem box23830_10_gram82_run : box23830_10_gram80_right.bind (run row23830Orientation.signs 36 0x94a66490a94094a6a07264b0b690a940a24360b2a372a0727032b2514253a243a37294b0b690321073859083b253425321538053a243a372b3514351b05140514250325021505310) = box23830_10_gram82_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0x94a66490a94094a6a07264b0b690a940a24360b2a372a0727032b2514253a243a37294b0b690321073859083b253425321538053a243a372b3514351b05140514250325021505310 box23830_10_gram82_run0_eq (box23830_10_gram82_run32_eq)

def box23830_10_gram82 : Tree 12 := .close 36 0x94a66490a94094a6a07264b0b690a940a24360b2a372a0727032b2514253a243a37294b0b690321073859083b253425321538053a243a372b3514351b05140514250325021505310
private theorem box23830_10_gram82_checked : box23830_10_gram82.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram80_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram82_run (by decide +kernel)

def box23830_10_gram80 : Tree 12 := .split 6 0xa39442534351405198b154b1 0 5 (197108018355788) box23830_10_gram81 box23830_10_gram82
private theorem box23830_10_gram80_checked : box23830_10_gram80.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram72_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram80_run box23830_10_gram80_left_eq box23830_10_gram80_right_eq box23830_10_gram81_checked box23830_10_gram82_checked

def box23830_10_gram72 : Tree 12 := .split 2 0x73855310 1 11 (124663169005593) box23830_10_gram73 box23830_10_gram80
private theorem box23830_10_gram72_checked : box23830_10_gram72.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram64_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram72_run box23830_10_gram72_left_eq box23830_10_gram72_right_eq box23830_10_gram73_checked box23830_10_gram80_checked

def box23830_10_gram64 : Tree 12 := .split 0 0x0 0 5 (186364358596802) box23830_10_gram65 box23830_10_gram72
private theorem box23830_10_gram64_checked : box23830_10_gram64.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram63_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram64_run box23830_10_gram64_left_eq box23830_10_gram64_right_eq box23830_10_gram65_checked box23830_10_gram72_checked

private def box23830_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram63_right.bind (run row23830Orientation.signs 5 0x61b9b690a1b498b1b051))).map Grid.toRows)
private def box23830_10_gram83_run0 : Option (Grid 12) := box23830_10_gram83_run0Rows.map Grid.ofRows
private theorem box23830_10_gram83_run0_eq : (box23830_10_gram63_right.bind (run row23830Orientation.signs 5 0x61b9b690a1b498b1b051)) = box23830_10_gram83_run0 := by decide +kernel

private theorem box23830_10_gram83_run : box23830_10_gram63_right.bind (run row23830Orientation.signs 5 0x61b9b690a1b498b1b051) = box23830_10_gram83_run0 :=
  box23830_10_gram83_run0_eq

private def box23830_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram83_run0 0 0 0 5 (186364358596802) false).map Grid.toRows)
private def box23830_10_gram83_left : Option (Grid 12) := box23830_10_gram83_leftRows.map Grid.ofRows
private theorem box23830_10_gram83_left_eq : splitChild? row23830Orientation.signs box23830_10_gram83_run0 0 0 0 5 (186364358596802) false = box23830_10_gram83_left := by decide +kernel

private def box23830_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram83_run0 0 0 0 5 (186364358596802) true).map Grid.toRows)
private def box23830_10_gram83_right : Option (Grid 12) := box23830_10_gram83_rightRows.map Grid.ofRows
private theorem box23830_10_gram83_right_eq : splitChild? row23830Orientation.signs box23830_10_gram83_run0 0 0 0 5 (186364358596802) true = box23830_10_gram83_right := by decide +kernel

private def box23830_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram83_left.bind (run row23830Orientation.signs 6 0x32107385b251b05121505310))).map Grid.toRows)
private def box23830_10_gram84_run0 : Option (Grid 12) := box23830_10_gram84_run0Rows.map Grid.ofRows
private theorem box23830_10_gram84_run0_eq : (box23830_10_gram83_left.bind (run row23830Orientation.signs 6 0x32107385b251b05121505310)) = box23830_10_gram84_run0 := by decide +kernel

private theorem box23830_10_gram84_run : box23830_10_gram83_left.bind (run row23830Orientation.signs 6 0x32107385b251b05121505310) = box23830_10_gram84_run0 :=
  box23830_10_gram84_run0_eq

private def box23830_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram84_run0 0 0 1 11 (146942602370336) false).map Grid.toRows)
private def box23830_10_gram84_left : Option (Grid 12) := box23830_10_gram84_leftRows.map Grid.ofRows
private theorem box23830_10_gram84_left_eq : splitChild? row23830Orientation.signs box23830_10_gram84_run0 0 0 1 11 (146942602370336) false = box23830_10_gram84_left := by decide +kernel

private def box23830_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram84_run0 0 0 1 11 (146942602370336) true).map Grid.toRows)
private def box23830_10_gram84_right : Option (Grid 12) := box23830_10_gram84_rightRows.map Grid.ofRows
private theorem box23830_10_gram84_right_eq : splitChild? row23830Orientation.signs box23830_10_gram84_run0 0 0 1 11 (146942602370336) true = box23830_10_gram84_right := by decide +kernel

private def box23830_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram84_left.bind (run row23830Orientation.signs 15 0xa3947094a04194b042b0b69043514251405197b8b73254b190b1b351b051))).map Grid.toRows)
private def box23830_10_gram85_run0 : Option (Grid 12) := box23830_10_gram85_run0Rows.map Grid.ofRows
private theorem box23830_10_gram85_run0_eq : (box23830_10_gram84_left.bind (run row23830Orientation.signs 15 0xa3947094a04194b042b0b69043514251405197b8b73254b190b1b351b051)) = box23830_10_gram85_run0 := by decide +kernel

private theorem box23830_10_gram85_run : box23830_10_gram84_left.bind (run row23830Orientation.signs 15 0xa3947094a04194b042b0b69043514251405197b8b73254b190b1b351b051) = box23830_10_gram85_run0 :=
  box23830_10_gram85_run0_eq

private def box23830_10_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram85_run0 0 0 0 5 (175620698837816) false).map Grid.toRows)
private def box23830_10_gram85_left : Option (Grid 12) := box23830_10_gram85_leftRows.map Grid.ofRows
private theorem box23830_10_gram85_left_eq : splitChild? row23830Orientation.signs box23830_10_gram85_run0 0 0 0 5 (175620698837816) false = box23830_10_gram85_left := by decide +kernel

private def box23830_10_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram85_run0 0 0 0 5 (175620698837816) true).map Grid.toRows)
private def box23830_10_gram85_right : Option (Grid 12) := box23830_10_gram85_rightRows.map Grid.ofRows
private theorem box23830_10_gram85_right_eq : splitChild? row23830Orientation.signs box23830_10_gram85_run0 0 0 0 5 (175620698837816) true = box23830_10_gram85_right := by decide +kernel

private def box23830_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram85_left.bind (run row23830Orientation.signs 30 0x428774a676a476918491978194b064b061b0b6906490619042508430823081307420712091b580937153705360b290b14351b251b051215095405310))).map Grid.toRows)
private def box23830_10_gram86_run0 : Option (Grid 12) := box23830_10_gram86_run0Rows.map Grid.ofRows
private theorem box23830_10_gram86_run0_eq : (box23830_10_gram85_left.bind (run row23830Orientation.signs 30 0x428774a676a476918491978194b064b061b0b6906490619042508430823081307420712091b580937153705360b290b14351b251b051215095405310)) = box23830_10_gram86_run0 := by decide +kernel

private theorem box23830_10_gram86_run : box23830_10_gram85_left.bind (run row23830Orientation.signs 30 0x428774a676a476918491978194b064b061b0b6906490619042508430823081307420712091b580937153705360b290b14351b251b051215095405310) = box23830_10_gram86_run0 :=
  box23830_10_gram86_run0_eq

def box23830_10_gram86 : Tree 12 := .close 30 0x428774a676a476918491978194b064b061b0b6906490619042508430823081307420712091b580937153705360b290b14351b251b051215095405310
private theorem box23830_10_gram86_checked : box23830_10_gram86.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram85_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram86_run (by decide +kernel)

private def box23830_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram85_right.bind (run row23830Orientation.signs 32 0x60a460b2a072a09164b0b6907053a24360b2a372a96161b0b690439061904250321091b57385b253a24360b2a372b3514351b251b05140513250215095405310))).map Grid.toRows)
private def box23830_10_gram87_run0 : Option (Grid 12) := box23830_10_gram87_run0Rows.map Grid.ofRows
private theorem box23830_10_gram87_run0_eq : (box23830_10_gram85_right.bind (run row23830Orientation.signs 32 0x60a460b2a072a09164b0b6907053a24360b2a372a96161b0b690439061904250321091b57385b253a24360b2a372b3514351b251b05140513250215095405310)) = box23830_10_gram87_run0 := by decide +kernel

private theorem box23830_10_gram87_run : box23830_10_gram85_right.bind (run row23830Orientation.signs 32 0x60a460b2a072a09164b0b6907053a24360b2a372a96161b0b690439061904250321091b57385b253a24360b2a372b3514351b251b05140513250215095405310) = box23830_10_gram87_run0 :=
  box23830_10_gram87_run0_eq

def box23830_10_gram87 : Tree 12 := .close 32 0x60a460b2a072a09164b0b6907053a24360b2a372a96161b0b690439061904250321091b57385b253a24360b2a372b3514351b251b05140513250215095405310
private theorem box23830_10_gram87_checked : box23830_10_gram87.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram85_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram87_run (by decide +kernel)

def box23830_10_gram85 : Tree 12 := .split 15 0xa3947094a04194b042b0b69043514251405197b8b73254b190b1b351b051 0 5 (175620698837816) box23830_10_gram86 box23830_10_gram87
private theorem box23830_10_gram85_checked : box23830_10_gram85.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram84_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram85_run box23830_10_gram85_left_eq box23830_10_gram85_right_eq box23830_10_gram86_checked box23830_10_gram87_checked

private def box23830_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram84_right.bind (run row23830Orientation.signs 6 0x10b8809390b1b091b05191b0))).map Grid.toRows)
private def box23830_10_gram88_run0 : Option (Grid 12) := box23830_10_gram88_run0Rows.map Grid.ofRows
private theorem box23830_10_gram88_run0_eq : (box23830_10_gram84_right.bind (run row23830Orientation.signs 6 0x10b8809390b1b091b05191b0)) = box23830_10_gram88_run0 := by decide +kernel

private theorem box23830_10_gram88_run : box23830_10_gram84_right.bind (run row23830Orientation.signs 6 0x10b8809390b1b091b05191b0) = box23830_10_gram88_run0 :=
  box23830_10_gram88_run0_eq

def box23830_10_gram88 : Tree 12 := .close 6 0x10b8809390b1b091b05191b0
private theorem box23830_10_gram88_checked : box23830_10_gram88.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram84_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram88_run (by decide +kernel)

def box23830_10_gram84 : Tree 12 := .split 6 0x32107385b251b05121505310 1 11 (146942602370336) box23830_10_gram85 box23830_10_gram88
private theorem box23830_10_gram84_checked : box23830_10_gram84.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram83_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram84_run box23830_10_gram84_left_eq box23830_10_gram84_right_eq box23830_10_gram85_checked box23830_10_gram88_checked

private theorem box23830_10_gram89_run : box23830_10_gram83_right.bind (run row23830Orientation.signs 0 0x0) = box23830_10_gram83_right :=
  run_from_zero row23830Orientation.signs 0 box23830_10_gram83_right

private def box23830_10_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram83_right 0 0 1 11 (146942602370336) false).map Grid.toRows)
private def box23830_10_gram89_left : Option (Grid 12) := box23830_10_gram89_leftRows.map Grid.ofRows
private theorem box23830_10_gram89_left_eq : splitChild? row23830Orientation.signs box23830_10_gram83_right 0 0 1 11 (146942602370336) false = box23830_10_gram89_left := by decide +kernel

private def box23830_10_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram83_right 0 0 1 11 (146942602370336) true).map Grid.toRows)
private def box23830_10_gram89_right : Option (Grid 12) := box23830_10_gram89_rightRows.map Grid.ofRows
private theorem box23830_10_gram89_right_eq : splitChild? row23830Orientation.signs box23830_10_gram83_right 0 0 1 11 (146942602370336) true = box23830_10_gram89_right := by decide +kernel

private def box23830_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram89_left.bind (run row23830Orientation.signs 5 0xa39494b0435154b1b051))).map Grid.toRows)
private def box23830_10_gram90_run0 : Option (Grid 12) := box23830_10_gram90_run0Rows.map Grid.ofRows
private theorem box23830_10_gram90_run0_eq : (box23830_10_gram89_left.bind (run row23830Orientation.signs 5 0xa39494b0435154b1b051)) = box23830_10_gram90_run0 := by decide +kernel

private theorem box23830_10_gram90_run : box23830_10_gram89_left.bind (run row23830Orientation.signs 5 0xa39494b0435154b1b051) = box23830_10_gram90_run0 :=
  box23830_10_gram90_run0_eq

private def box23830_10_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram90_run0 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box23830_10_gram90_left : Option (Grid 12) := box23830_10_gram90_leftRows.map Grid.ofRows
private theorem box23830_10_gram90_left_eq : splitChild? row23830Orientation.signs box23830_10_gram90_run0 0 0 0 5 (197108018355788) false = box23830_10_gram90_left := by decide +kernel

private def box23830_10_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram90_run0 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box23830_10_gram90_right : Option (Grid 12) := box23830_10_gram90_rightRows.map Grid.ofRows
private theorem box23830_10_gram90_right_eq : splitChild? row23830Orientation.signs box23830_10_gram90_run0 0 0 0 5 (197108018355788) true = box23830_10_gram90_right := by decide +kernel

private def box23830_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram90_left.bind (run row23830Orientation.signs 29 0x94a664b0b690a94060b2a072a2b1b690ba40a072ba94a194a243a372703294b042b032107385a394b2534253b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_10_gram91_run0 : Option (Grid 12) := box23830_10_gram91_run0Rows.map Grid.ofRows
private theorem box23830_10_gram91_run0_eq : (box23830_10_gram90_left.bind (run row23830Orientation.signs 29 0x94a664b0b690a94060b2a072a2b1b690ba40a072ba94a194a243a372703294b042b032107385a394b2534253b3514351b0514051325021505310)) = box23830_10_gram91_run0 := by decide +kernel

private theorem box23830_10_gram91_run : box23830_10_gram90_left.bind (run row23830Orientation.signs 29 0x94a664b0b690a94060b2a072a2b1b690ba40a072ba94a194a243a372703294b042b032107385a394b2534253b3514351b0514051325021505310) = box23830_10_gram91_run0 :=
  box23830_10_gram91_run0_eq

def box23830_10_gram91 : Tree 12 := .close 29 0x94a664b0b690a94060b2a072a2b1b690ba40a072ba94a194a243a372703294b042b032107385a394b2534253b3514351b0514051325021505310
private theorem box23830_10_gram91_checked : box23830_10_gram91.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram90_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram91_run (by decide +kernel)

private def box23830_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram90_right.bind (run row23830Orientation.signs 32 0x60a4a072a2b1a091a0416490ba4094a6a194a964a1642153a072a04164b061b0b6906190a940a24360b2a372a072b69042a6ba944253a24360b2a372703294b064b091b0b6906490321073859083b253425321538053b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_10_gram92_run0 : Option (Grid 12) := box23830_10_gram92_run0Rows.map Grid.ofRows
private theorem box23830_10_gram92_run0_eq : (box23830_10_gram90_right.bind (run row23830Orientation.signs 32 0x60a4a072a2b1a091a0416490ba4094a6a194a964a1642153a072a04164b061b0b6906190a940a24360b2a372a072b69042a6ba944253a24360b2a372703294b064b091b0b6906490321073859083b253425321538053b3514351b0514051325021505310)) = box23830_10_gram92_run0 := by decide +kernel

private def box23830_10_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram92_run0.bind (run row23830Orientation.signs 18 0x60a4a072a2b1a091a0416490ba4094a6a194a964a1642153a072a04164b061b0b6906190))).map Grid.toRows)
private def box23830_10_gram92_run32 : Option (Grid 12) := box23830_10_gram92_run32Rows.map Grid.ofRows
private theorem box23830_10_gram92_run32_eq : (box23830_10_gram92_run0.bind (run row23830Orientation.signs 18 0x60a4a072a2b1a091a0416490ba4094a6a194a964a1642153a072a04164b061b0b6906190)) = box23830_10_gram92_run32 := by decide +kernel

private theorem box23830_10_gram92_run : box23830_10_gram90_right.bind (run row23830Orientation.signs 50 0x60a4a072a2b1a091a0416490ba4094a6a194a964a1642153a072a04164b061b0b6906190a940a24360b2a372a072b69042a6ba944253a24360b2a372703294b064b091b0b6906490321073859083b253425321538053b3514351b0514051325021505310) = box23830_10_gram92_run32 :=
  run_from_eq row23830Orientation.signs 32 18 0x60a4a072a2b1a091a0416490ba4094a6a194a964a1642153a072a04164b061b0b6906190a940a24360b2a372a072b69042a6ba944253a24360b2a372703294b064b091b0b6906490321073859083b253425321538053b3514351b0514051325021505310 box23830_10_gram92_run0_eq (box23830_10_gram92_run32_eq)

def box23830_10_gram92 : Tree 12 := .close 50 0x60a4a072a2b1a091a0416490ba4094a6a194a964a1642153a072a04164b061b0b6906190a940a24360b2a372a072b69042a6ba944253a24360b2a372703294b064b091b0b6906490321073859083b253425321538053b3514351b0514051325021505310
private theorem box23830_10_gram92_checked : box23830_10_gram92.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram90_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram92_run (by decide +kernel)

def box23830_10_gram90 : Tree 12 := .split 5 0xa39494b0435154b1b051 0 5 (197108018355788) box23830_10_gram91 box23830_10_gram92
private theorem box23830_10_gram90_checked : box23830_10_gram90.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram89_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram90_run box23830_10_gram90_left_eq box23830_10_gram90_right_eq box23830_10_gram91_checked box23830_10_gram92_checked

private def box23830_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram89_right.bind (run row23830Orientation.signs 3 0xb031b39898b1))).map Grid.toRows)
private def box23830_10_gram93_run0 : Option (Grid 12) := box23830_10_gram93_run0Rows.map Grid.ofRows
private theorem box23830_10_gram93_run0_eq : (box23830_10_gram89_right.bind (run row23830Orientation.signs 3 0xb031b39898b1)) = box23830_10_gram93_run0 := by decide +kernel

private theorem box23830_10_gram93_run : box23830_10_gram89_right.bind (run row23830Orientation.signs 3 0xb031b39898b1) = box23830_10_gram93_run0 :=
  box23830_10_gram93_run0_eq

def box23830_10_gram93 : Tree 12 := .close 3 0xb031b39898b1
private theorem box23830_10_gram93_checked : box23830_10_gram93.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram89_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram93_run (by decide +kernel)

def box23830_10_gram89 : Tree 12 := .split 0 0x0 1 11 (146942602370336) box23830_10_gram90 box23830_10_gram93
private theorem box23830_10_gram89_checked : box23830_10_gram89.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram83_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram89_run box23830_10_gram89_left_eq box23830_10_gram89_right_eq box23830_10_gram90_checked box23830_10_gram93_checked

def box23830_10_gram83 : Tree 12 := .split 5 0x61b9b690a1b498b1b051 0 5 (186364358596802) box23830_10_gram84 box23830_10_gram89
private theorem box23830_10_gram83_checked : box23830_10_gram83.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram63_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram83_run box23830_10_gram83_left_eq box23830_10_gram83_right_eq box23830_10_gram84_checked box23830_10_gram89_checked

def box23830_10_gram63 : Tree 12 := .split 0 0x0 1 11 (135802885687965) box23830_10_gram64 box23830_10_gram83
private theorem box23830_10_gram63_checked : box23830_10_gram63.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram61_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram63_run box23830_10_gram63_left_eq box23830_10_gram63_right_eq box23830_10_gram64_checked box23830_10_gram83_checked

def box23830_10_gram61 : Tree 12 := .split 0 0x0 0 5 (164877039078830) box23830_10_gram62 box23830_10_gram63
private theorem box23830_10_gram61_checked : box23830_10_gram61.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram61_run box23830_10_gram61_left_eq box23830_10_gram61_right_eq box23830_10_gram62_checked box23830_10_gram63_checked

private def box23830_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram60_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_10_gram94_run0 : Option (Grid 12) := box23830_10_gram94_run0Rows.map Grid.ofRows
private theorem box23830_10_gram94_run0_eq : (box23830_10_gram60_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_10_gram94_run0 := by decide +kernel

private theorem box23830_10_gram94_run : box23830_10_gram60_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_10_gram94_run0 :=
  box23830_10_gram94_run0_eq

def box23830_10_gram94 : Tree 12 := .close 1 0x98b1
private theorem box23830_10_gram94_checked : box23830_10_gram94.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram94_run (by decide +kernel)

def box23830_10_gram60 : Tree 12 := .split 12 0x502121303210215321303210215321303210215332102153 1 11 (158082319052708) box23830_10_gram61 box23830_10_gram94
theorem box23830_10_gram60_checked : box23830_10_gram60.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram60_run box23830_10_gram60_left_eq box23830_10_gram60_right_eq box23830_10_gram61_checked box23830_10_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
