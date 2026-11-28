module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_24_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram279_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_24_gram280_run0 : Option (Grid 12) := box30328_24_gram280_run0Rows.map Grid.ofRows
private theorem box30328_24_gram280_run0_eq : (box30328_24_gram279_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_24_gram280_run0 := by decide +kernel

private theorem box30328_24_gram280_run : box30328_24_gram279_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_24_gram280_run0 :=
  box30328_24_gram280_run0_eq

private def box30328_24_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram280_run0 0 0 0 7 (94769787918475) false).map Grid.toRows)
private def box30328_24_gram280_left : Option (Grid 12) := box30328_24_gram280_leftRows.map Grid.ofRows
private theorem box30328_24_gram280_left_eq : splitChild? row30328Orientation.signs box30328_24_gram280_run0 0 0 0 7 (94769787918475) false = box30328_24_gram280_left := by decide +kernel

private def box30328_24_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram280_run0 0 0 0 7 (94769787918475) true).map Grid.toRows)
private def box30328_24_gram280_right : Option (Grid 12) := box30328_24_gram280_rightRows.map Grid.ofRows
private theorem box30328_24_gram280_right_eq : splitChild? row30328Orientation.signs box30328_24_gram280_run0 0 0 0 7 (94769787918475) true = box30328_24_gram280_right := by decide +kernel

private theorem box30328_24_gram281_run : box30328_24_gram280_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram280_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram280_left

private def box30328_24_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram280_left 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram281_left : Option (Grid 12) := box30328_24_gram281_leftRows.map Grid.ofRows
private theorem box30328_24_gram281_left_eq : splitChild? row30328Orientation.signs box30328_24_gram280_left 0 0 5 7 (-146494155052863) false = box30328_24_gram281_left := by decide +kernel

private def box30328_24_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram280_left 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram281_right : Option (Grid 12) := box30328_24_gram281_rightRows.map Grid.ofRows
private theorem box30328_24_gram281_right_eq : splitChild? row30328Orientation.signs box30328_24_gram280_left 0 0 5 7 (-146494155052863) true = box30328_24_gram281_right := by decide +kernel

private def box30328_24_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram281_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram282_run0 : Option (Grid 12) := box30328_24_gram282_run0Rows.map Grid.ofRows
private theorem box30328_24_gram282_run0_eq : (box30328_24_gram281_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_24_gram282_run0 := by decide +kernel

private theorem box30328_24_gram282_run : box30328_24_gram281_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_24_gram282_run0 :=
  box30328_24_gram282_run0_eq

def box30328_24_gram282 : Tree 12 := .close 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_24_gram282_checked : box30328_24_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram281_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram282_run (by decide +kernel)

private def box30328_24_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram281_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75))).map Grid.toRows)
private def box30328_24_gram283_run0 : Option (Grid 12) := box30328_24_gram283_run0Rows.map Grid.ofRows
private theorem box30328_24_gram283_run0_eq : (box30328_24_gram281_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75)) = box30328_24_gram283_run0 := by decide +kernel

private theorem box30328_24_gram283_run : box30328_24_gram281_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75) = box30328_24_gram283_run0 :=
  box30328_24_gram283_run0_eq

def box30328_24_gram283 : Tree 12 := .close 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75
private theorem box30328_24_gram283_checked : box30328_24_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram281_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram283_run (by decide +kernel)

def box30328_24_gram281 : Tree 12 := .split 0 0x0 5 7 (-146494155052863) box30328_24_gram282 box30328_24_gram283
private theorem box30328_24_gram281_checked : box30328_24_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram280_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram281_run box30328_24_gram281_left_eq box30328_24_gram281_right_eq box30328_24_gram282_checked box30328_24_gram283_checked

private def box30328_24_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram280_right.bind (run row30328Orientation.signs 11 0x72a6a67272a6a67272a6a67272a6a073a67272507230))).map Grid.toRows)
private def box30328_24_gram284_run0 : Option (Grid 12) := box30328_24_gram284_run0Rows.map Grid.ofRows
private theorem box30328_24_gram284_run0_eq : (box30328_24_gram280_right.bind (run row30328Orientation.signs 11 0x72a6a67272a6a67272a6a67272a6a073a67272507230)) = box30328_24_gram284_run0 := by decide +kernel

private theorem box30328_24_gram284_run : box30328_24_gram280_right.bind (run row30328Orientation.signs 11 0x72a6a67272a6a67272a6a67272a6a073a67272507230) = box30328_24_gram284_run0 :=
  box30328_24_gram284_run0_eq

private def box30328_24_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram284_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram284_left : Option (Grid 12) := box30328_24_gram284_leftRows.map Grid.ofRows
private theorem box30328_24_gram284_left_eq : splitChild? row30328Orientation.signs box30328_24_gram284_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram284_left := by decide +kernel

private def box30328_24_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram284_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram284_right : Option (Grid 12) := box30328_24_gram284_rightRows.map Grid.ofRows
private theorem box30328_24_gram284_right_eq : splitChild? row30328Orientation.signs box30328_24_gram284_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram284_right := by decide +kernel

private def box30328_24_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram284_left.bind (run row30328Orientation.signs 5 0x71a5a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram285_run0 : Option (Grid 12) := box30328_24_gram285_run0Rows.map Grid.ofRows
private theorem box30328_24_gram285_run0_eq : (box30328_24_gram284_left.bind (run row30328Orientation.signs 5 0x71a5a051a1b5b2a5ba75)) = box30328_24_gram285_run0 := by decide +kernel

private theorem box30328_24_gram285_run : box30328_24_gram284_left.bind (run row30328Orientation.signs 5 0x71a5a051a1b5b2a5ba75) = box30328_24_gram285_run0 :=
  box30328_24_gram285_run0_eq

private def box30328_24_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram285_run0 0 0 0 7 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram285_left : Option (Grid 12) := box30328_24_gram285_leftRows.map Grid.ofRows
private theorem box30328_24_gram285_left_eq : splitChild? row30328Orientation.signs box30328_24_gram285_run0 0 0 0 7 (106133392324145) false = box30328_24_gram285_left := by decide +kernel

private def box30328_24_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram285_run0 0 0 0 7 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram285_right : Option (Grid 12) := box30328_24_gram285_rightRows.map Grid.ofRows
private theorem box30328_24_gram285_right_eq : splitChild? row30328Orientation.signs box30328_24_gram285_run0 0 0 0 7 (106133392324145) true = box30328_24_gram285_right := by decide +kernel

private def box30328_24_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram285_left.bind (run row30328Orientation.signs 4 0x72a0a07271207210))).map Grid.toRows)
private def box30328_24_gram286_run0 : Option (Grid 12) := box30328_24_gram286_run0Rows.map Grid.ofRows
private theorem box30328_24_gram286_run0_eq : (box30328_24_gram285_left.bind (run row30328Orientation.signs 4 0x72a0a07271207210)) = box30328_24_gram286_run0 := by decide +kernel

private theorem box30328_24_gram286_run : box30328_24_gram285_left.bind (run row30328Orientation.signs 4 0x72a0a07271207210) = box30328_24_gram286_run0 :=
  box30328_24_gram286_run0_eq

private def box30328_24_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram286_run0 0 0 0 5 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram286_left : Option (Grid 12) := box30328_24_gram286_leftRows.map Grid.ofRows
private theorem box30328_24_gram286_left_eq : splitChild? row30328Orientation.signs box30328_24_gram286_run0 0 0 0 5 (128860601135484) false = box30328_24_gram286_left := by decide +kernel

private def box30328_24_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram286_run0 0 0 0 5 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram286_right : Option (Grid 12) := box30328_24_gram286_rightRows.map Grid.ofRows
private theorem box30328_24_gram286_right_eq : splitChild? row30328Orientation.signs box30328_24_gram286_run0 0 0 0 5 (128860601135484) true = box30328_24_gram286_right := by decide +kernel

private def box30328_24_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram286_left.bind (run row30328Orientation.signs 12 0xb0a7b075a075b052b271a051a12071207210a0b7b0522150))).map Grid.toRows)
private def box30328_24_gram287_run0 : Option (Grid 12) := box30328_24_gram287_run0Rows.map Grid.ofRows
private theorem box30328_24_gram287_run0_eq : (box30328_24_gram286_left.bind (run row30328Orientation.signs 12 0xb0a7b075a075b052b271a051a12071207210a0b7b0522150)) = box30328_24_gram287_run0 := by decide +kernel

private theorem box30328_24_gram287_run : box30328_24_gram286_left.bind (run row30328Orientation.signs 12 0xb0a7b075a075b052b271a051a12071207210a0b7b0522150) = box30328_24_gram287_run0 :=
  box30328_24_gram287_run0_eq

def box30328_24_gram287 : Tree 12 := .close 12 0xb0a7b075a075b052b271a051a12071207210a0b7b0522150
private theorem box30328_24_gram287_checked : box30328_24_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram286_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram287_run (by decide +kernel)

private def box30328_24_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram286_right.bind (run row30328Orientation.signs 32 0x856353626352653263b86583867363725310321063b8867587656572b3703170b3107210b0a772b5b1a571a5a1753172b052b271a0513270a120712031207210a0b772b571a5a172b052b2717120721071a5a1722150))).map Grid.toRows)
private def box30328_24_gram288_run0 : Option (Grid 12) := box30328_24_gram288_run0Rows.map Grid.ofRows
private theorem box30328_24_gram288_run0_eq : (box30328_24_gram286_right.bind (run row30328Orientation.signs 32 0x856353626352653263b86583867363725310321063b8867587656572b3703170b3107210b0a772b5b1a571a5a1753172b052b271a0513270a120712031207210a0b772b571a5a172b052b2717120721071a5a1722150)) = box30328_24_gram288_run0 := by decide +kernel

private def box30328_24_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram288_run0.bind (run row30328Orientation.signs 11 0x856353626352653263b86583867363725310321063b8))).map Grid.toRows)
private def box30328_24_gram288_run32 : Option (Grid 12) := box30328_24_gram288_run32Rows.map Grid.ofRows
private theorem box30328_24_gram288_run32_eq : (box30328_24_gram288_run0.bind (run row30328Orientation.signs 11 0x856353626352653263b86583867363725310321063b8)) = box30328_24_gram288_run32 := by decide +kernel

private theorem box30328_24_gram288_run : box30328_24_gram286_right.bind (run row30328Orientation.signs 43 0x856353626352653263b86583867363725310321063b8867587656572b3703170b3107210b0a772b5b1a571a5a1753172b052b271a0513270a120712031207210a0b772b571a5a172b052b2717120721071a5a1722150) = box30328_24_gram288_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x856353626352653263b86583867363725310321063b8867587656572b3703170b3107210b0a772b5b1a571a5a1753172b052b271a0513270a120712031207210a0b772b571a5a172b052b2717120721071a5a1722150 box30328_24_gram288_run0_eq (box30328_24_gram288_run32_eq)

def box30328_24_gram288 : Tree 12 := .close 43 0x856353626352653263b86583867363725310321063b8867587656572b3703170b3107210b0a772b5b1a571a5a1753172b052b271a0513270a120712031207210a0b772b571a5a172b052b2717120721071a5a1722150
private theorem box30328_24_gram288_checked : box30328_24_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram286_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram288_run (by decide +kernel)

def box30328_24_gram286 : Tree 12 := .split 4 0x72a0a07271207210 0 5 (128860601135484) box30328_24_gram287 box30328_24_gram288
private theorem box30328_24_gram286_checked : box30328_24_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram285_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram286_run box30328_24_gram286_left_eq box30328_24_gram286_right_eq box30328_24_gram287_checked box30328_24_gram288_checked

private def box30328_24_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram285_right.bind (run row30328Orientation.signs 12 0x71a5a120a07272a0a07272a0a07272a07120a073a0727230))).map Grid.toRows)
private def box30328_24_gram289_run0 : Option (Grid 12) := box30328_24_gram289_run0Rows.map Grid.ofRows
private theorem box30328_24_gram289_run0_eq : (box30328_24_gram285_right.bind (run row30328Orientation.signs 12 0x71a5a120a07272a0a07272a0a07272a07120a073a0727230)) = box30328_24_gram289_run0 := by decide +kernel

private theorem box30328_24_gram289_run : box30328_24_gram285_right.bind (run row30328Orientation.signs 12 0x71a5a120a07272a0a07272a0a07272a07120a073a0727230) = box30328_24_gram289_run0 :=
  box30328_24_gram289_run0_eq

private def box30328_24_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram289_run0 0 0 0 5 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram289_left : Option (Grid 12) := box30328_24_gram289_leftRows.map Grid.ofRows
private theorem box30328_24_gram289_left_eq : splitChild? row30328Orientation.signs box30328_24_gram289_run0 0 0 0 5 (128860601135484) false = box30328_24_gram289_left := by decide +kernel

private def box30328_24_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram289_run0 0 0 0 5 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram289_right : Option (Grid 12) := box30328_24_gram289_rightRows.map Grid.ofRows
private theorem box30328_24_gram289_right_eq : splitChild? row30328Orientation.signs box30328_24_gram289_run0 0 0 0 5 (128860601135484) true = box30328_24_gram289_right := by decide +kernel

private def box30328_24_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram289_left.bind (run row30328Orientation.signs 32 0x7683867387536372876286a063b882b6867587a380a3a853825372536572a37265b0823053203210a8b753b7b07380738753b3703170b310531053b731726072b052b271b071b3a032707210b0a7b1a571a5a175a672a372a072b052b271a0513270a12071203120721071a5a1722150))).map Grid.toRows)
private def box30328_24_gram290_run0 : Option (Grid 12) := box30328_24_gram290_run0Rows.map Grid.ofRows
private theorem box30328_24_gram290_run0_eq : (box30328_24_gram289_left.bind (run row30328Orientation.signs 32 0x7683867387536372876286a063b882b6867587a380a3a853825372536572a37265b0823053203210a8b753b7b07380738753b3703170b310531053b731726072b052b271b071b3a032707210b0a7b1a571a5a175a672a372a072b052b271a0513270a12071203120721071a5a1722150)) = box30328_24_gram290_run0 := by decide +kernel

private def box30328_24_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram290_run0.bind (run row30328Orientation.signs 24 0x7683867387536372876286a063b882b6867587a380a3a853825372536572a37265b0823053203210a8b753b7b0738073))).map Grid.toRows)
private def box30328_24_gram290_run32 : Option (Grid 12) := box30328_24_gram290_run32Rows.map Grid.ofRows
private theorem box30328_24_gram290_run32_eq : (box30328_24_gram290_run0.bind (run row30328Orientation.signs 24 0x7683867387536372876286a063b882b6867587a380a3a853825372536572a37265b0823053203210a8b753b7b0738073)) = box30328_24_gram290_run32 := by decide +kernel

private theorem box30328_24_gram290_run : box30328_24_gram289_left.bind (run row30328Orientation.signs 56 0x7683867387536372876286a063b882b6867587a380a3a853825372536572a37265b0823053203210a8b753b7b07380738753b3703170b310531053b731726072b052b271b071b3a032707210b0a7b1a571a5a175a672a372a072b052b271a0513270a12071203120721071a5a1722150) = box30328_24_gram290_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x7683867387536372876286a063b882b6867587a380a3a853825372536572a37265b0823053203210a8b753b7b07380738753b3703170b310531053b731726072b052b271b071b3a032707210b0a7b1a571a5a175a672a372a072b052b271a0513270a12071203120721071a5a1722150 box30328_24_gram290_run0_eq (box30328_24_gram290_run32_eq)

def box30328_24_gram290 : Tree 12 := .close 56 0x7683867387536372876286a063b882b6867587a380a3a853825372536572a37265b0823053203210a8b753b7b07380738753b3703170b310531053b731726072b052b271b071b3a032707210b0a7b1a571a5a175a672a372a072b052b271a0513270a12071203120721071a5a1722150
private theorem box30328_24_gram290_checked : box30328_24_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram289_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram290_run (by decide +kernel)

private def box30328_24_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram289_right.bind (run row30328Orientation.signs 32 0x806565838073865353828762856263526052652060b882b680b66583867380736372876286a072a063b882b68673a853a25363a2a672a3726372a0726072805272a0a8b78753a2538253823053103210a3b753b7b07380738753a072b3703170531053b7b0733172b3a072a032a0a372a072b052b271b071a0513270721071a5a172721071a5a17271203120721071a5b0a5a1722150))).map Grid.toRows)
private def box30328_24_gram291_run0 : Option (Grid 12) := box30328_24_gram291_run0Rows.map Grid.ofRows
private theorem box30328_24_gram291_run0_eq : (box30328_24_gram289_right.bind (run row30328Orientation.signs 32 0x806565838073865353828762856263526052652060b882b680b66583867380736372876286a072a063b882b68673a853a25363a2a672a3726372a0726072805272a0a8b78753a2538253823053103210a3b753b7b07380738753a072b3703170531053b7b0733172b3a072a032a0a372a072b052b271b071a0513270721071a5a172721071a5a17271203120721071a5b0a5a1722150)) = box30328_24_gram291_run0 := by decide +kernel

private def box30328_24_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram291_run0.bind (run row30328Orientation.signs 32 0x806565838073865353828762856263526052652060b882b680b66583867380736372876286a072a063b882b68673a853a25363a2a672a3726372a0726072805272a0a8b78753a2538253823053103210a3b753b7b073))).map Grid.toRows)
private def box30328_24_gram291_run32 : Option (Grid 12) := box30328_24_gram291_run32Rows.map Grid.ofRows
private theorem box30328_24_gram291_run32_eq : (box30328_24_gram291_run0.bind (run row30328Orientation.signs 32 0x806565838073865353828762856263526052652060b882b680b66583867380736372876286a072a063b882b68673a853a25363a2a672a3726372a0726072805272a0a8b78753a2538253823053103210a3b753b7b073)) = box30328_24_gram291_run32 := by decide +kernel

private def box30328_24_gram291_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram291_run32.bind (run row30328Orientation.signs 11 0x806565838073865353828762856263526052652060b8))).map Grid.toRows)
private def box30328_24_gram291_run64 : Option (Grid 12) := box30328_24_gram291_run64Rows.map Grid.ofRows
private theorem box30328_24_gram291_run64_eq : (box30328_24_gram291_run32.bind (run row30328Orientation.signs 11 0x806565838073865353828762856263526052652060b8)) = box30328_24_gram291_run64 := by decide +kernel

private theorem box30328_24_gram291_run : box30328_24_gram289_right.bind (run row30328Orientation.signs 75 0x806565838073865353828762856263526052652060b882b680b66583867380736372876286a072a063b882b68673a853a25363a2a672a3726372a0726072805272a0a8b78753a2538253823053103210a3b753b7b07380738753a072b3703170531053b7b0733172b3a072a032a0a372a072b052b271b071a0513270721071a5a172721071a5a17271203120721071a5b0a5a1722150) = box30328_24_gram291_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x806565838073865353828762856263526052652060b882b680b66583867380736372876286a072a063b882b68673a853a25363a2a672a3726372a0726072805272a0a8b78753a2538253823053103210a3b753b7b07380738753a072b3703170531053b7b0733172b3a072a032a0a372a072b052b271b071a0513270721071a5a172721071a5a17271203120721071a5b0a5a1722150 box30328_24_gram291_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x806565838073865353828762856263526052652060b882b680b66583867380736372876286a072a063b882b68673a853a25363a2a672a3726372a0726072805272a0a8b78753a2538253823053103210a3b753b7b073 box30328_24_gram291_run32_eq (box30328_24_gram291_run64_eq))

def box30328_24_gram291 : Tree 12 := .close 75 0x806565838073865353828762856263526052652060b882b680b66583867380736372876286a072a063b882b68673a853a25363a2a672a3726372a0726072805272a0a8b78753a2538253823053103210a3b753b7b07380738753a072b3703170531053b7b0733172b3a072a032a0a372a072b052b271b071a0513270721071a5a172721071a5a17271203120721071a5b0a5a1722150
private theorem box30328_24_gram291_checked : box30328_24_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram289_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram291_run (by decide +kernel)

def box30328_24_gram289 : Tree 12 := .split 12 0x71a5a120a07272a0a07272a0a07272a07120a073a0727230 0 5 (128860601135484) box30328_24_gram290 box30328_24_gram291
private theorem box30328_24_gram289_checked : box30328_24_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram285_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram289_run box30328_24_gram289_left_eq box30328_24_gram289_right_eq box30328_24_gram290_checked box30328_24_gram291_checked

def box30328_24_gram285 : Tree 12 := .split 5 0x71a5a051a1b5b2a5ba75 0 7 (106133392324145) box30328_24_gram286 box30328_24_gram289
private theorem box30328_24_gram285_checked : box30328_24_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram284_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram285_run box30328_24_gram285_left_eq box30328_24_gram285_right_eq box30328_24_gram286_checked box30328_24_gram289_checked

private def box30328_24_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram284_right.bind (run row30328Orientation.signs 32 0x6583856386535382637276328532653272a032a0825063b853a782b680b6a2b5b275807386536572a372637253726072b3a053a072a032a0532063b8a0b753a7a2b572b58675b27587656572a372b052a051b3a072a032a0a370a120b210a0b7b3a7b0a772b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0a0b7b2a6a672b05272a065b7b2a6a0b5ba75a672))).map Grid.toRows)
private def box30328_24_gram292_run0 : Option (Grid 12) := box30328_24_gram292_run0Rows.map Grid.ofRows
private theorem box30328_24_gram292_run0_eq : (box30328_24_gram284_right.bind (run row30328Orientation.signs 32 0x6583856386535382637276328532653272a032a0825063b853a782b680b6a2b5b275807386536572a372637253726072b3a053a072a032a0532063b8a0b753a7a2b572b58675b27587656572a372b052a051b3a072a032a0a370a120b210a0b7b3a7b0a772b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0a0b7b2a6a672b05272a065b7b2a6a0b5ba75a672)) = box30328_24_gram292_run0 := by decide +kernel

private def box30328_24_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram292_run0.bind (run row30328Orientation.signs 32 0x6583856386535382637276328532653272a032a0825063b853a782b680b6a2b5b275807386536572a372637253726072b3a053a072a032a0532063b8a0b753a7a2b572b58675b27587656572a372b052a051b3a072a032a0a370a120b210a0b7b3a7b0a772b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120))).map Grid.toRows)
private def box30328_24_gram292_run32 : Option (Grid 12) := box30328_24_gram292_run32Rows.map Grid.ofRows
private theorem box30328_24_gram292_run32_eq : (box30328_24_gram292_run0.bind (run row30328Orientation.signs 32 0x6583856386535382637276328532653272a032a0825063b853a782b680b6a2b5b275807386536572a372637253726072b3a053a072a032a0532063b8a0b753a7a2b572b58675b27587656572a372b052a051b3a072a032a0a370a120b210a0b7b3a7b0a772b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120)) = box30328_24_gram292_run32 := by decide +kernel

private def box30328_24_gram292_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram292_run32.bind (run row30328Orientation.signs 32 0x6583856386535382637276328532653272a032a0825063b853a782b680b6a2b5b275807386536572a372637253726072b3a053a072a032a0532063b8a0b753a7a2b572b5))).map Grid.toRows)
private def box30328_24_gram292_run64 : Option (Grid 12) := box30328_24_gram292_run64Rows.map Grid.ofRows
private theorem box30328_24_gram292_run64_eq : (box30328_24_gram292_run32.bind (run row30328Orientation.signs 32 0x6583856386535382637276328532653272a032a0825063b853a782b680b6a2b5b275807386536572a372637253726072b3a053a072a032a0532063b8a0b753a7a2b572b5)) = box30328_24_gram292_run64 := by decide +kernel

private def box30328_24_gram292_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram292_run64.bind (run row30328Orientation.signs 2 0x65838563))).map Grid.toRows)
private def box30328_24_gram292_run96 : Option (Grid 12) := box30328_24_gram292_run96Rows.map Grid.ofRows
private theorem box30328_24_gram292_run96_eq : (box30328_24_gram292_run64.bind (run row30328Orientation.signs 2 0x65838563)) = box30328_24_gram292_run96 := by decide +kernel

private theorem box30328_24_gram292_run : box30328_24_gram284_right.bind (run row30328Orientation.signs 98 0x6583856386535382637276328532653272a032a0825063b853a782b680b6a2b5b275807386536572a372637253726072b3a053a072a032a0532063b8a0b753a7a2b572b58675b27587656572a372b052a051b3a072a032a0a370a120b210a0b7b3a7b0a772b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0a0b7b2a6a672b05272a065b7b2a6a0b5ba75a672) = box30328_24_gram292_run96 :=
  run_from_eq row30328Orientation.signs 32 66 0x6583856386535382637276328532653272a032a0825063b853a782b680b6a2b5b275807386536572a372637253726072b3a053a072a032a0532063b8a0b753a7a2b572b58675b27587656572a372b052a051b3a072a032a0a370a120b210a0b7b3a7b0a772b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0a0b7b2a6a672b05272a065b7b2a6a0b5ba75a672 box30328_24_gram292_run0_eq (run_from_eq row30328Orientation.signs 32 34 0x6583856386535382637276328532653272a032a0825063b853a782b680b6a2b5b275807386536572a372637253726072b3a053a072a032a0532063b8a0b753a7a2b572b58675b27587656572a372b052a051b3a072a032a0a370a120b210a0b7b3a7b0a772b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120 box30328_24_gram292_run32_eq (run_from_eq row30328Orientation.signs 32 2 0x6583856386535382637276328532653272a032a0825063b853a782b680b6a2b5b275807386536572a372637253726072b3a053a072a032a0532063b8a0b753a7a2b572b5 box30328_24_gram292_run64_eq (box30328_24_gram292_run96_eq)))

def box30328_24_gram292 : Tree 12 := .close 98 0x6583856386535382637276328532653272a032a0825063b853a782b680b6a2b5b275807386536572a372637253726072b3a053a072a032a0532063b8a0b753a7a2b572b58675b27587656572a372b052a051b3a072a032a0a370a120b210a0b7b3a7b0a772b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0a0b7b2a6a672b05272a065b7b2a6a0b5ba75a672
private theorem box30328_24_gram292_checked : box30328_24_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram284_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram292_run (by decide +kernel)

def box30328_24_gram284 : Tree 12 := .split 11 0x72a6a67272a6a67272a6a67272a6a073a67272507230 5 7 (-146494155052863) box30328_24_gram285 box30328_24_gram292
private theorem box30328_24_gram284_checked : box30328_24_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram280_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram284_run box30328_24_gram284_left_eq box30328_24_gram284_right_eq box30328_24_gram285_checked box30328_24_gram292_checked

def box30328_24_gram280 : Tree 12 := .split 2 0xb0522150 0 7 (94769787918475) box30328_24_gram281 box30328_24_gram284
theorem box30328_24_gram280_checked : box30328_24_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram279_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram280_run box30328_24_gram280_left_eq box30328_24_gram280_right_eq box30328_24_gram281_checked box30328_24_gram284_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
