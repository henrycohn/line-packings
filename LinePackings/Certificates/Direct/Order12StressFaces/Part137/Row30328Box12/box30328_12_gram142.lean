module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_12_gram142_run : box30328_12_gram124_right.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram124_right :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram124_right

private def box30328_12_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram124_right 0 0 5 7 (-184144349647361) false).map Grid.toRows)
private def box30328_12_gram142_left : Option (Grid 12) := box30328_12_gram142_leftRows.map Grid.ofRows
private theorem box30328_12_gram142_left_eq : splitChild? row30328Orientation.signs box30328_12_gram124_right 0 0 5 7 (-184144349647361) false = box30328_12_gram142_left := by decide +kernel

private def box30328_12_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram124_right 0 0 5 7 (-184144349647361) true).map Grid.toRows)
private def box30328_12_gram142_right : Option (Grid 12) := box30328_12_gram142_rightRows.map Grid.ofRows
private theorem box30328_12_gram142_right_eq : splitChild? row30328Orientation.signs box30328_12_gram124_right 0 0 5 7 (-184144349647361) true = box30328_12_gram142_right := by decide +kernel

private def box30328_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram142_left.bind (run row30328Orientation.signs 14 0xb3a0a0b5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram143_run0 : Option (Grid 12) := box30328_12_gram143_run0Rows.map Grid.ofRows
private theorem box30328_12_gram143_run0_eq : (box30328_12_gram142_left.bind (run row30328Orientation.signs 14 0xb3a0a0b5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_12_gram143_run0 := by decide +kernel

private theorem box30328_12_gram143_run : box30328_12_gram142_left.bind (run row30328Orientation.signs 14 0xb3a0a0b5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b5b2a5ba75) = box30328_12_gram143_run0 :=
  box30328_12_gram143_run0_eq

private def box30328_12_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram143_run0 0 0 0 5 (148025120143701) false).map Grid.toRows)
private def box30328_12_gram143_left : Option (Grid 12) := box30328_12_gram143_leftRows.map Grid.ofRows
private theorem box30328_12_gram143_left_eq : splitChild? row30328Orientation.signs box30328_12_gram143_run0 0 0 0 5 (148025120143701) false = box30328_12_gram143_left := by decide +kernel

private def box30328_12_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram143_run0 0 0 0 5 (148025120143701) true).map Grid.toRows)
private def box30328_12_gram143_right : Option (Grid 12) := box30328_12_gram143_rightRows.map Grid.ofRows
private theorem box30328_12_gram143_right_eq : splitChild? row30328Orientation.signs box30328_12_gram143_run0 0 0 0 5 (148025120143701) true = box30328_12_gram143_right := by decide +kernel

private def box30328_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram143_left.bind (run row30328Orientation.signs 21 0x6052a6b065b032a0a372605265b032a072b571a5a3726052a1b0b2a072a032a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_12_gram144_run0 : Option (Grid 12) := box30328_12_gram144_run0Rows.map Grid.ofRows
private theorem box30328_12_gram144_run0_eq : (box30328_12_gram143_left.bind (run row30328Orientation.signs 21 0x6052a6b065b032a0a372605265b032a072b571a5a3726052a1b0b2a072a032a0a0b5b0a5b052a0512150)) = box30328_12_gram144_run0 := by decide +kernel

private theorem box30328_12_gram144_run : box30328_12_gram143_left.bind (run row30328Orientation.signs 21 0x6052a6b065b032a0a372605265b032a072b571a5a3726052a1b0b2a072a032a0a0b5b0a5b052a0512150) = box30328_12_gram144_run0 :=
  box30328_12_gram144_run0_eq

private def box30328_12_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram144_run0 0 0 0 7 (101493843031802) false).map Grid.toRows)
private def box30328_12_gram144_left : Option (Grid 12) := box30328_12_gram144_leftRows.map Grid.ofRows
private theorem box30328_12_gram144_left_eq : splitChild? row30328Orientation.signs box30328_12_gram144_run0 0 0 0 7 (101493843031802) false = box30328_12_gram144_left := by decide +kernel

private def box30328_12_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram144_run0 0 0 0 7 (101493843031802) true).map Grid.toRows)
private def box30328_12_gram144_right : Option (Grid 12) := box30328_12_gram144_rightRows.map Grid.ofRows
private theorem box30328_12_gram144_right_eq : splitChild? row30328Orientation.signs box30328_12_gram144_run0 0 0 0 7 (101493843031802) true = box30328_12_gram144_right := by decide +kernel

private def box30328_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram144_left.bind (run row30328Orientation.signs 32 0xa096a085908480736073a65390a25382a872987280526052408187b065b087308130652063b882b692a66073865397a28052a632653263b882b68073a2538672a3726372876272a082b6a253825386a0823032108073a8538753a372315053103210a8b753b792a687b3a67272a0b37031703120))).map Grid.toRows)
private def box30328_12_gram145_run0 : Option (Grid 12) := box30328_12_gram145_run0Rows.map Grid.ofRows
private theorem box30328_12_gram145_run0_eq : (box30328_12_gram144_left.bind (run row30328Orientation.signs 32 0xa096a085908480736073a65390a25382a872987280526052408187b065b087308130652063b882b692a66073865397a28052a632653263b882b68073a2538672a3726372876272a082b6a253825386a0823032108073a8538753a372315053103210a8b753b792a687b3a67272a0b37031703120)) = box30328_12_gram145_run0 := by decide +kernel

private def box30328_12_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram145_run0.bind (run row30328Orientation.signs 26 0xa096a085908480736073a65390a25382a872987280526052408187b065b087308130652063b882b692a66073865397a28052a632))).map Grid.toRows)
private def box30328_12_gram145_run32 : Option (Grid 12) := box30328_12_gram145_run32Rows.map Grid.ofRows
private theorem box30328_12_gram145_run32_eq : (box30328_12_gram145_run0.bind (run row30328Orientation.signs 26 0xa096a085908480736073a65390a25382a872987280526052408187b065b087308130652063b882b692a66073865397a28052a632)) = box30328_12_gram145_run32 := by decide +kernel

private theorem box30328_12_gram145_run : box30328_12_gram144_left.bind (run row30328Orientation.signs 58 0xa096a085908480736073a65390a25382a872987280526052408187b065b087308130652063b882b692a66073865397a28052a632653263b882b68073a2538672a3726372876272a082b6a253825386a0823032108073a8538753a372315053103210a8b753b792a687b3a67272a0b37031703120) = box30328_12_gram145_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0xa096a085908480736073a65390a25382a872987280526052408187b065b087308130652063b882b692a66073865397a28052a632653263b882b68073a2538672a3726372876272a082b6a253825386a0823032108073a8538753a372315053103210a8b753b792a687b3a67272a0b37031703120 box30328_12_gram145_run0_eq (box30328_12_gram145_run32_eq)

def box30328_12_gram145 : Tree 12 := .close 58 0xa096a085908480736073a65390a25382a872987280526052408187b065b087308130652063b882b692a66073865397a28052a632653263b882b68073a2538672a3726372876272a082b6a253825386a0823032108073a8538753a372315053103210a8b753b792a687b3a67272a0b37031703120
private theorem box30328_12_gram145_checked : box30328_12_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram144_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram145_run (by decide +kernel)

private def box30328_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram144_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_12_gram146_run0 : Option (Grid 12) := box30328_12_gram146_run0Rows.map Grid.ofRows
private theorem box30328_12_gram146_run0_eq : (box30328_12_gram144_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_12_gram146_run0 := by decide +kernel

private theorem box30328_12_gram146_run : box30328_12_gram144_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_12_gram146_run0 :=
  box30328_12_gram146_run0_eq

def box30328_12_gram146 : Tree 12 := .close 1 0x7150
private theorem box30328_12_gram146_checked : box30328_12_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram144_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram146_run (by decide +kernel)

def box30328_12_gram144 : Tree 12 := .split 21 0x6052a6b065b032a0a372605265b032a072b571a5a3726052a1b0b2a072a032a0a0b5b0a5b052a0512150 0 7 (101493843031802) box30328_12_gram145 box30328_12_gram146
private theorem box30328_12_gram144_checked : box30328_12_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram143_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram144_run box30328_12_gram144_left_eq box30328_12_gram144_right_eq box30328_12_gram145_checked box30328_12_gram146_checked

private def box30328_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram143_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_12_gram147_run0 : Option (Grid 12) := box30328_12_gram147_run0Rows.map Grid.ofRows
private theorem box30328_12_gram147_run0_eq : (box30328_12_gram143_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_12_gram147_run0 := by decide +kernel

private theorem box30328_12_gram147_run : box30328_12_gram143_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_12_gram147_run0 :=
  box30328_12_gram147_run0_eq

def box30328_12_gram147 : Tree 12 := .close 1 0x7150
private theorem box30328_12_gram147_checked : box30328_12_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram143_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram147_run (by decide +kernel)

def box30328_12_gram143 : Tree 12 := .split 14 0xb3a0a0b5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b5b2a5ba75 0 5 (148025120143701) box30328_12_gram144 box30328_12_gram147
private theorem box30328_12_gram143_checked : box30328_12_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram142_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram143_run box30328_12_gram143_left_eq box30328_12_gram143_right_eq box30328_12_gram144_checked box30328_12_gram147_checked

private def box30328_12_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram142_right.bind (run row30328Orientation.signs 32 0xa372a051a1b071b072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram148_run0 : Option (Grid 12) := box30328_12_gram148_run0Rows.map Grid.ofRows
private theorem box30328_12_gram148_run0_eq : (box30328_12_gram142_right.bind (run row30328Orientation.signs 32 0xa372a051a1b071b072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_12_gram148_run0 := by decide +kernel

private def box30328_12_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram148_run0.bind (run row30328Orientation.signs 24 0xa372a051a1b071b072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a0))).map Grid.toRows)
private def box30328_12_gram148_run32 : Option (Grid 12) := box30328_12_gram148_run32Rows.map Grid.ofRows
private theorem box30328_12_gram148_run32_eq : (box30328_12_gram148_run0.bind (run row30328Orientation.signs 24 0xa372a051a1b071b072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a0)) = box30328_12_gram148_run32 := by decide +kernel

private theorem box30328_12_gram148_run : box30328_12_gram142_right.bind (run row30328Orientation.signs 56 0xa372a051a1b071b072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_12_gram148_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0xa372a051a1b071b072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_12_gram148_run0_eq (box30328_12_gram148_run32_eq)

private def box30328_12_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram148_run32 0 0 0 5 (148025120143701) false).map Grid.toRows)
private def box30328_12_gram148_left : Option (Grid 12) := box30328_12_gram148_leftRows.map Grid.ofRows
private theorem box30328_12_gram148_left_eq : splitChild? row30328Orientation.signs box30328_12_gram148_run32 0 0 0 5 (148025120143701) false = box30328_12_gram148_left := by decide +kernel

private def box30328_12_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram148_run32 0 0 0 5 (148025120143701) true).map Grid.toRows)
private def box30328_12_gram148_right : Option (Grid 12) := box30328_12_gram148_rightRows.map Grid.ofRows
private theorem box30328_12_gram148_right_eq : splitChild? row30328Orientation.signs box30328_12_gram148_run32 0 0 0 5 (148025120143701) true = box30328_12_gram148_right := by decide +kernel

private def box30328_12_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram148_left.bind (run row30328Orientation.signs 15 0x3210875365b0317053b7a6723172607272a0b3703120a0b5b052a0512150))).map Grid.toRows)
private def box30328_12_gram149_run0 : Option (Grid 12) := box30328_12_gram149_run0Rows.map Grid.ofRows
private theorem box30328_12_gram149_run0_eq : (box30328_12_gram148_left.bind (run row30328Orientation.signs 15 0x3210875365b0317053b7a6723172607272a0b3703120a0b5b052a0512150)) = box30328_12_gram149_run0 := by decide +kernel

private theorem box30328_12_gram149_run : box30328_12_gram148_left.bind (run row30328Orientation.signs 15 0x3210875365b0317053b7a6723172607272a0b3703120a0b5b052a0512150) = box30328_12_gram149_run0 :=
  box30328_12_gram149_run0_eq

private def box30328_12_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram149_run0 0 0 0 7 (101493843031802) false).map Grid.toRows)
private def box30328_12_gram149_left : Option (Grid 12) := box30328_12_gram149_leftRows.map Grid.ofRows
private theorem box30328_12_gram149_left_eq : splitChild? row30328Orientation.signs box30328_12_gram149_run0 0 0 0 7 (101493843031802) false = box30328_12_gram149_left := by decide +kernel

private def box30328_12_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram149_run0 0 0 0 7 (101493843031802) true).map Grid.toRows)
private def box30328_12_gram149_right : Option (Grid 12) := box30328_12_gram149_rightRows.map Grid.ofRows
private theorem box30328_12_gram149_right_eq : splitChild? row30328Orientation.signs box30328_12_gram149_run0 0 0 0 7 (101493843031802) true = box30328_12_gram149_right := by decide +kernel

private def box30328_12_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram149_left.bind (run row30328Orientation.signs 32 0x82b6b2656583865382536372653272a032a063b853b7867382738753a253a372637272a0b3705310321053b731b787b3a253a372a072b07171b072a0b3703170))).map Grid.toRows)
private def box30328_12_gram150_run0 : Option (Grid 12) := box30328_12_gram150_run0Rows.map Grid.ofRows
private theorem box30328_12_gram150_run0_eq : (box30328_12_gram149_left.bind (run row30328Orientation.signs 32 0x82b6b2656583865382536372653272a032a063b853b7867382738753a253a372637272a0b3705310321053b731b787b3a253a372a072b07171b072a0b3703170)) = box30328_12_gram150_run0 := by decide +kernel

private theorem box30328_12_gram150_run : box30328_12_gram149_left.bind (run row30328Orientation.signs 32 0x82b6b2656583865382536372653272a032a063b853b7867382738753a253a372637272a0b3705310321053b731b787b3a253a372a072b07171b072a0b3703170) = box30328_12_gram150_run0 :=
  box30328_12_gram150_run0_eq

def box30328_12_gram150 : Tree 12 := .close 32 0x82b6b2656583865382536372653272a032a063b853b7867382738753a253a372637272a0b3705310321053b731b787b3a253a372a072b07171b072a0b3703170
private theorem box30328_12_gram150_checked : box30328_12_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram149_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram150_run (by decide +kernel)

private def box30328_12_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram149_right.bind (run row30328Orientation.signs 29 0x605260b880b6658386738073876286a072a063b882b686738073a8538753a2538253a3726372823053103210a8b753b787b3b0738073b3703170))).map Grid.toRows)
private def box30328_12_gram151_run0 : Option (Grid 12) := box30328_12_gram151_run0Rows.map Grid.ofRows
private theorem box30328_12_gram151_run0_eq : (box30328_12_gram149_right.bind (run row30328Orientation.signs 29 0x605260b880b6658386738073876286a072a063b882b686738073a8538753a2538253a3726372823053103210a8b753b787b3b0738073b3703170)) = box30328_12_gram151_run0 := by decide +kernel

private theorem box30328_12_gram151_run : box30328_12_gram149_right.bind (run row30328Orientation.signs 29 0x605260b880b6658386738073876286a072a063b882b686738073a8538753a2538253a3726372823053103210a8b753b787b3b0738073b3703170) = box30328_12_gram151_run0 :=
  box30328_12_gram151_run0_eq

def box30328_12_gram151 : Tree 12 := .close 29 0x605260b880b6658386738073876286a072a063b882b686738073a8538753a2538253a3726372823053103210a8b753b787b3b0738073b3703170
private theorem box30328_12_gram151_checked : box30328_12_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram149_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram151_run (by decide +kernel)

def box30328_12_gram149 : Tree 12 := .split 15 0x3210875365b0317053b7a6723172607272a0b3703120a0b5b052a0512150 0 7 (101493843031802) box30328_12_gram150 box30328_12_gram151
private theorem box30328_12_gram149_checked : box30328_12_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram148_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram149_run box30328_12_gram149_left_eq box30328_12_gram149_right_eq box30328_12_gram150_checked box30328_12_gram151_checked

private def box30328_12_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram148_right.bind (run row30328Orientation.signs 32 0x63b882b6867363b886736372805232a0823063b882b68673a372637232a063b886a072a0a0b58073a8538753a672a3726072b052a051a1b0b2a072a032a0a8b753b7b0a58753a3725310a051a1b072a032a0b3703170a0b5b0a53172b052b271a05132a02150))).map Grid.toRows)
private def box30328_12_gram152_run0 : Option (Grid 12) := box30328_12_gram152_run0Rows.map Grid.ofRows
private theorem box30328_12_gram152_run0_eq : (box30328_12_gram148_right.bind (run row30328Orientation.signs 32 0x63b882b6867363b886736372805232a0823063b882b68673a372637232a063b886a072a0a0b58073a8538753a672a3726072b052a051a1b0b2a072a032a0a8b753b7b0a58753a3725310a051a1b072a032a0b3703170a0b5b0a53172b052b271a05132a02150)) = box30328_12_gram152_run0 := by decide +kernel

private def box30328_12_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram152_run0.bind (run row30328Orientation.signs 19 0x63b882b6867363b886736372805232a0823063b882b68673a372637232a063b886a072a0a0b5))).map Grid.toRows)
private def box30328_12_gram152_run32 : Option (Grid 12) := box30328_12_gram152_run32Rows.map Grid.ofRows
private theorem box30328_12_gram152_run32_eq : (box30328_12_gram152_run0.bind (run row30328Orientation.signs 19 0x63b882b6867363b886736372805232a0823063b882b68673a372637232a063b886a072a0a0b5)) = box30328_12_gram152_run32 := by decide +kernel

private theorem box30328_12_gram152_run : box30328_12_gram148_right.bind (run row30328Orientation.signs 51 0x63b882b6867363b886736372805232a0823063b882b68673a372637232a063b886a072a0a0b58073a8538753a672a3726072b052a051a1b0b2a072a032a0a8b753b7b0a58753a3725310a051a1b072a032a0b3703170a0b5b0a53172b052b271a05132a02150) = box30328_12_gram152_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x63b882b6867363b886736372805232a0823063b882b68673a372637232a063b886a072a0a0b58073a8538753a672a3726072b052a051a1b0b2a072a032a0a8b753b7b0a58753a3725310a051a1b072a032a0b3703170a0b5b0a53172b052b271a05132a02150 box30328_12_gram152_run0_eq (box30328_12_gram152_run32_eq)

private def box30328_12_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram152_run32 0 0 0 7 (101493843031802) false).map Grid.toRows)
private def box30328_12_gram152_left : Option (Grid 12) := box30328_12_gram152_leftRows.map Grid.ofRows
private theorem box30328_12_gram152_left_eq : splitChild? row30328Orientation.signs box30328_12_gram152_run32 0 0 0 7 (101493843031802) false = box30328_12_gram152_left := by decide +kernel

private def box30328_12_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram152_run32 0 0 0 7 (101493843031802) true).map Grid.toRows)
private def box30328_12_gram152_right : Option (Grid 12) := box30328_12_gram152_rightRows.map Grid.ofRows
private theorem box30328_12_gram152_right_eq : splitChild? row30328Orientation.signs box30328_12_gram152_run32 0 0 0 7 (101493843031802) true = box30328_12_gram152_right := by decide +kernel

private def box30328_12_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram152_left.bind (run row30328Orientation.signs 22 0x8562853232a082b665838653a2538253a3726532657163705310321053b731b76172607271b072a0b3703170))).map Grid.toRows)
private def box30328_12_gram153_run0 : Option (Grid 12) := box30328_12_gram153_run0Rows.map Grid.ofRows
private theorem box30328_12_gram153_run0_eq : (box30328_12_gram152_left.bind (run row30328Orientation.signs 22 0x8562853232a082b665838653a2538253a3726532657163705310321053b731b76172607271b072a0b3703170)) = box30328_12_gram153_run0 := by decide +kernel

private theorem box30328_12_gram153_run : box30328_12_gram152_left.bind (run row30328Orientation.signs 22 0x8562853232a082b665838653a2538253a3726532657163705310321053b731b76172607271b072a0b3703170) = box30328_12_gram153_run0 :=
  box30328_12_gram153_run0_eq

def box30328_12_gram153 : Tree 12 := .close 22 0x8562853232a082b665838653a2538253a3726532657163705310321053b731b76172607271b072a0b3703170
private theorem box30328_12_gram153_checked : box30328_12_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram152_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram153_run (by decide +kernel)

private def box30328_12_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram152_right.bind (run row30328Orientation.signs 20 0x80738762805282b6825386728732825087308230531053b782b6867380738052b370637031708730))).map Grid.toRows)
private def box30328_12_gram154_run0 : Option (Grid 12) := box30328_12_gram154_run0Rows.map Grid.ofRows
private theorem box30328_12_gram154_run0_eq : (box30328_12_gram152_right.bind (run row30328Orientation.signs 20 0x80738762805282b6825386728732825087308230531053b782b6867380738052b370637031708730)) = box30328_12_gram154_run0 := by decide +kernel

private theorem box30328_12_gram154_run : box30328_12_gram152_right.bind (run row30328Orientation.signs 20 0x80738762805282b6825386728732825087308230531053b782b6867380738052b370637031708730) = box30328_12_gram154_run0 :=
  box30328_12_gram154_run0_eq

def box30328_12_gram154 : Tree 12 := .close 20 0x80738762805282b6825386728732825087308230531053b782b6867380738052b370637031708730
private theorem box30328_12_gram154_checked : box30328_12_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram152_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram154_run (by decide +kernel)

def box30328_12_gram152 : Tree 12 := .split 51 0x63b882b6867363b886736372805232a0823063b882b68673a372637232a063b886a072a0a0b58073a8538753a672a3726072b052a051a1b0b2a072a032a0a8b753b7b0a58753a3725310a051a1b072a032a0b3703170a0b5b0a53172b052b271a05132a02150 0 7 (101493843031802) box30328_12_gram153 box30328_12_gram154
private theorem box30328_12_gram152_checked : box30328_12_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram148_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram152_run box30328_12_gram152_left_eq box30328_12_gram152_right_eq box30328_12_gram153_checked box30328_12_gram154_checked

def box30328_12_gram148 : Tree 12 := .split 56 0xa372a051a1b071b072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032a0a37072b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (148025120143701) box30328_12_gram149 box30328_12_gram152
private theorem box30328_12_gram148_checked : box30328_12_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram142_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram148_run box30328_12_gram148_left_eq box30328_12_gram148_right_eq box30328_12_gram149_checked box30328_12_gram152_checked

def box30328_12_gram142 : Tree 12 := .split 0 0x0 5 7 (-184144349647361) box30328_12_gram143 box30328_12_gram148
theorem box30328_12_gram142_checked : box30328_12_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram124_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram142_run box30328_12_gram142_left_eq box30328_12_gram142_right_eq box30328_12_gram143_checked box30328_12_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
