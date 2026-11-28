module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box01.Bounds

/-! # Gram checks for row 30654 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30654_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram0_right.bind (run row30654Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box30654_1_gram56_run0 : Option (Grid 12) := box30654_1_gram56_run0Rows.map Grid.ofRows
private theorem box30654_1_gram56_run0_eq : (box30654_1_gram0_right.bind (run row30654Orientation.signs 1 0x64a7)) = box30654_1_gram56_run0 := by decide +kernel

private theorem box30654_1_gram56_run : box30654_1_gram0_right.bind (run row30654Orientation.signs 1 0x64a7) = box30654_1_gram56_run0 :=
  box30654_1_gram56_run0_eq

private def box30654_1_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram56_run0 0 0 6 8 (-82113814793140) false).map Grid.toRows)
private def box30654_1_gram56_left : Option (Grid 12) := box30654_1_gram56_leftRows.map Grid.ofRows
private theorem box30654_1_gram56_left_eq : splitChild? row30654Orientation.signs box30654_1_gram56_run0 0 0 6 8 (-82113814793140) false = box30654_1_gram56_left := by decide +kernel

private def box30654_1_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram56_run0 0 0 6 8 (-82113814793140) true).map Grid.toRows)
private def box30654_1_gram56_right : Option (Grid 12) := box30654_1_gram56_rightRows.map Grid.ofRows
private theorem box30654_1_gram56_right_eq : splitChild? row30654Orientation.signs box30654_1_gram56_run0 0 0 6 8 (-82113814793140) true = box30654_1_gram56_right := by decide +kernel

private def box30654_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram56_left.bind (run row30654Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30654_1_gram57_run0 : Option (Grid 12) := box30654_1_gram57_run0Rows.map Grid.ofRows
private theorem box30654_1_gram57_run0_eq : (box30654_1_gram56_left.bind (run row30654Orientation.signs 1 0x63b8)) = box30654_1_gram57_run0 := by decide +kernel

private theorem box30654_1_gram57_run : box30654_1_gram56_left.bind (run row30654Orientation.signs 1 0x63b8) = box30654_1_gram57_run0 :=
  box30654_1_gram57_run0_eq

private def box30654_1_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram57_run0 0 0 6 7 (146486031589157) false).map Grid.toRows)
private def box30654_1_gram57_left : Option (Grid 12) := box30654_1_gram57_leftRows.map Grid.ofRows
private theorem box30654_1_gram57_left_eq : splitChild? row30654Orientation.signs box30654_1_gram57_run0 0 0 6 7 (146486031589157) false = box30654_1_gram57_left := by decide +kernel

private def box30654_1_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram57_run0 0 0 6 7 (146486031589157) true).map Grid.toRows)
private def box30654_1_gram57_right : Option (Grid 12) := box30654_1_gram57_rightRows.map Grid.ofRows
private theorem box30654_1_gram57_right_eq : splitChild? row30654Orientation.signs box30654_1_gram57_run0 0 0 6 7 (146486031589157) true = box30654_1_gram57_right := by decide +kernel

private def box30654_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram57_left.bind (run row30654Orientation.signs 15 0xa3644387738663a8a3b663a8a3b68476ba4263a864b7a384b4a286b7b276))).map Grid.toRows)
private def box30654_1_gram58_run0 : Option (Grid 12) := box30654_1_gram58_run0Rows.map Grid.ofRows
private theorem box30654_1_gram58_run0_eq : (box30654_1_gram57_left.bind (run row30654Orientation.signs 15 0xa3644387738663a8a3b663a8a3b68476ba4263a864b7a384b4a286b7b276)) = box30654_1_gram58_run0 := by decide +kernel

private theorem box30654_1_gram58_run : box30654_1_gram57_left.bind (run row30654Orientation.signs 15 0xa3644387738663a8a3b663a8a3b68476ba4263a864b7a384b4a286b7b276) = box30654_1_gram58_run0 :=
  box30654_1_gram58_run0_eq

private def box30654_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram58_run0 0 0 6 8 (-115826688092537) false).map Grid.toRows)
private def box30654_1_gram58_left : Option (Grid 12) := box30654_1_gram58_leftRows.map Grid.ofRows
private theorem box30654_1_gram58_left_eq : splitChild? row30654Orientation.signs box30654_1_gram58_run0 0 0 6 8 (-115826688092537) false = box30654_1_gram58_left := by decide +kernel

private def box30654_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram58_run0 0 0 6 8 (-115826688092537) true).map Grid.toRows)
private def box30654_1_gram58_right : Option (Grid 12) := box30654_1_gram58_rightRows.map Grid.ofRows
private theorem box30654_1_gram58_right_eq : splitChild? row30654Orientation.signs box30654_1_gram58_run0 0 0 6 8 (-115826688092537) true = box30654_1_gram58_right := by decide +kernel

private def box30654_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram58_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_1_gram59_run0 : Option (Grid 12) := box30654_1_gram59_run0Rows.map Grid.ofRows
private theorem box30654_1_gram59_run0_eq : (box30654_1_gram58_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_1_gram59_run0 := by decide +kernel

private theorem box30654_1_gram59_run : box30654_1_gram58_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_1_gram59_run0 :=
  box30654_1_gram59_run0_eq

def box30654_1_gram59 : Tree 12 := .close 1 0x8076
private theorem box30654_1_gram59_checked : box30654_1_gram59.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram58_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram59_run (by decide +kernel)

private def box30654_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram58_right.bind (run row30654Orientation.signs 3 0x63a853a8a586))).map Grid.toRows)
private def box30654_1_gram60_run0 : Option (Grid 12) := box30654_1_gram60_run0Rows.map Grid.ofRows
private theorem box30654_1_gram60_run0_eq : (box30654_1_gram58_right.bind (run row30654Orientation.signs 3 0x63a853a8a586)) = box30654_1_gram60_run0 := by decide +kernel

private theorem box30654_1_gram60_run : box30654_1_gram58_right.bind (run row30654Orientation.signs 3 0x63a853a8a586) = box30654_1_gram60_run0 :=
  box30654_1_gram60_run0_eq

private def box30654_1_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram60_run0 0 0 6 7 (128044888090083) false).map Grid.toRows)
private def box30654_1_gram60_left : Option (Grid 12) := box30654_1_gram60_leftRows.map Grid.ofRows
private theorem box30654_1_gram60_left_eq : splitChild? row30654Orientation.signs box30654_1_gram60_run0 0 0 6 7 (128044888090083) false = box30654_1_gram60_left := by decide +kernel

private def box30654_1_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram60_run0 0 0 6 7 (128044888090083) true).map Grid.toRows)
private def box30654_1_gram60_right : Option (Grid 12) := box30654_1_gram60_rightRows.map Grid.ofRows
private theorem box30654_1_gram60_right_eq : splitChild? row30654Orientation.signs box30654_1_gram60_run0 0 0 6 7 (128044888090083) true = box30654_1_gram60_right := by decide +kernel

private def box30654_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram60_left.bind (run row30654Orientation.signs 25 0x60436042405150b3b062b3a9a3646043ba72405150414387a2b654a68476ba42a4b964b742b7a2b6b5a67386ba76b476b276))).map Grid.toRows)
private def box30654_1_gram61_run0 : Option (Grid 12) := box30654_1_gram61_run0Rows.map Grid.ofRows
private theorem box30654_1_gram61_run0_eq : (box30654_1_gram60_left.bind (run row30654Orientation.signs 25 0x60436042405150b3b062b3a9a3646043ba72405150414387a2b654a68476ba42a4b964b742b7a2b6b5a67386ba76b476b276)) = box30654_1_gram61_run0 := by decide +kernel

private theorem box30654_1_gram61_run : box30654_1_gram60_left.bind (run row30654Orientation.signs 25 0x60436042405150b3b062b3a9a3646043ba72405150414387a2b654a68476ba42a4b964b742b7a2b6b5a67386ba76b476b276) = box30654_1_gram61_run0 :=
  box30654_1_gram61_run0_eq

def box30654_1_gram61 : Tree 12 := .close 25 0x60436042405150b3b062b3a9a3646043ba72405150414387a2b654a68476ba42a4b964b742b7a2b6b5a67386ba76b476b276
private theorem box30654_1_gram61_checked : box30654_1_gram61.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram60_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram61_run (by decide +kernel)

private def box30654_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram60_right.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_1_gram62_run0 : Option (Grid 12) := box30654_1_gram62_run0Rows.map Grid.ofRows
private theorem box30654_1_gram62_run0_eq : (box30654_1_gram60_right.bind (run row30654Orientation.signs 1 0x8076)) = box30654_1_gram62_run0 := by decide +kernel

private theorem box30654_1_gram62_run : box30654_1_gram60_right.bind (run row30654Orientation.signs 1 0x8076) = box30654_1_gram62_run0 :=
  box30654_1_gram62_run0_eq

def box30654_1_gram62 : Tree 12 := .close 1 0x8076
private theorem box30654_1_gram62_checked : box30654_1_gram62.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram60_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram62_run (by decide +kernel)

def box30654_1_gram60 : Tree 12 := .split 3 0x63a853a8a586 6 7 (128044888090083) box30654_1_gram61 box30654_1_gram62
private theorem box30654_1_gram60_checked : box30654_1_gram60.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram58_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram60_run box30654_1_gram60_left_eq box30654_1_gram60_right_eq box30654_1_gram61_checked box30654_1_gram62_checked

def box30654_1_gram58 : Tree 12 := .split 15 0xa3644387738663a8a3b663a8a3b68476ba4263a864b7a384b4a286b7b276 6 8 (-115826688092537) box30654_1_gram59 box30654_1_gram60
private theorem box30654_1_gram58_checked : box30654_1_gram58.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram57_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram58_run box30654_1_gram58_left_eq box30654_1_gram58_right_eq box30654_1_gram59_checked box30654_1_gram60_checked

private def box30654_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram57_right.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_1_gram63_run0 : Option (Grid 12) := box30654_1_gram63_run0Rows.map Grid.ofRows
private theorem box30654_1_gram63_run0_eq : (box30654_1_gram57_right.bind (run row30654Orientation.signs 1 0x8076)) = box30654_1_gram63_run0 := by decide +kernel

private theorem box30654_1_gram63_run : box30654_1_gram57_right.bind (run row30654Orientation.signs 1 0x8076) = box30654_1_gram63_run0 :=
  box30654_1_gram63_run0_eq

def box30654_1_gram63 : Tree 12 := .close 1 0x8076
private theorem box30654_1_gram63_checked : box30654_1_gram63.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram57_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram63_run (by decide +kernel)

def box30654_1_gram57 : Tree 12 := .split 1 0x63b8 6 7 (146486031589157) box30654_1_gram58 box30654_1_gram63
private theorem box30654_1_gram57_checked : box30654_1_gram57.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram56_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram57_run box30654_1_gram57_left_eq box30654_1_gram57_right_eq box30654_1_gram58_checked box30654_1_gram63_checked

private def box30654_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram56_right.bind (run row30654Orientation.signs 6 0xb4a664b7b4a7ba85a5866385))).map Grid.toRows)
private def box30654_1_gram64_run0 : Option (Grid 12) := box30654_1_gram64_run0Rows.map Grid.ofRows
private theorem box30654_1_gram64_run0_eq : (box30654_1_gram56_right.bind (run row30654Orientation.signs 6 0xb4a664b7b4a7ba85a5866385)) = box30654_1_gram64_run0 := by decide +kernel

private theorem box30654_1_gram64_run : box30654_1_gram56_right.bind (run row30654Orientation.signs 6 0xb4a664b7b4a7ba85a5866385) = box30654_1_gram64_run0 :=
  box30654_1_gram64_run0_eq

private def box30654_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram64_run0 0 0 6 8 (-48397274511390) false).map Grid.toRows)
private def box30654_1_gram64_left : Option (Grid 12) := box30654_1_gram64_leftRows.map Grid.ofRows
private theorem box30654_1_gram64_left_eq : splitChild? row30654Orientation.signs box30654_1_gram64_run0 0 0 6 8 (-48397274511390) false = box30654_1_gram64_left := by decide +kernel

private def box30654_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram64_run0 0 0 6 8 (-48397274511390) true).map Grid.toRows)
private def box30654_1_gram64_right : Option (Grid 12) := box30654_1_gram64_rightRows.map Grid.ofRows
private theorem box30654_1_gram64_right_eq : splitChild? row30654Orientation.signs box30654_1_gram64_run0 0 0 6 8 (-48397274511390) true = box30654_1_gram64_right := by decide +kernel

private def box30654_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram64_left.bind (run row30654Orientation.signs 10 0x64b796a776a464b776a464b776a464b7b4a664b7))).map Grid.toRows)
private def box30654_1_gram65_run0 : Option (Grid 12) := box30654_1_gram65_run0Rows.map Grid.ofRows
private theorem box30654_1_gram65_run0_eq : (box30654_1_gram64_left.bind (run row30654Orientation.signs 10 0x64b796a776a464b776a464b776a464b7b4a664b7)) = box30654_1_gram65_run0 := by decide +kernel

private theorem box30654_1_gram65_run : box30654_1_gram64_left.bind (run row30654Orientation.signs 10 0x64b796a776a464b776a464b776a464b7b4a664b7) = box30654_1_gram65_run0 :=
  box30654_1_gram65_run0_eq

private def box30654_1_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram65_run0 0 0 6 7 (135173905951616) false).map Grid.toRows)
private def box30654_1_gram65_left : Option (Grid 12) := box30654_1_gram65_leftRows.map Grid.ofRows
private theorem box30654_1_gram65_left_eq : splitChild? row30654Orientation.signs box30654_1_gram65_run0 0 0 6 7 (135173905951616) false = box30654_1_gram65_left := by decide +kernel

private def box30654_1_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram65_run0 0 0 6 7 (135173905951616) true).map Grid.toRows)
private def box30654_1_gram65_right : Option (Grid 12) := box30654_1_gram65_rightRows.map Grid.ofRows
private theorem box30654_1_gram65_right_eq : splitChild? row30654Orientation.signs box30654_1_gram65_run0 0 0 6 7 (135173905951616) true = box30654_1_gram65_right := by decide +kernel

private def box30654_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram65_left.bind (run row30654Orientation.signs 3 0x96a7976464b7))).map Grid.toRows)
private def box30654_1_gram66_run0 : Option (Grid 12) := box30654_1_gram66_run0Rows.map Grid.ofRows
private theorem box30654_1_gram66_run0_eq : (box30654_1_gram65_left.bind (run row30654Orientation.signs 3 0x96a7976464b7)) = box30654_1_gram66_run0 := by decide +kernel

private theorem box30654_1_gram66_run : box30654_1_gram65_left.bind (run row30654Orientation.signs 3 0x96a7976464b7) = box30654_1_gram66_run0 :=
  box30654_1_gram66_run0_eq

private def box30654_1_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram66_run0 0 0 6 8 (-65255544652265) false).map Grid.toRows)
private def box30654_1_gram66_left : Option (Grid 12) := box30654_1_gram66_leftRows.map Grid.ofRows
private theorem box30654_1_gram66_left_eq : splitChild? row30654Orientation.signs box30654_1_gram66_run0 0 0 6 8 (-65255544652265) false = box30654_1_gram66_left := by decide +kernel

private def box30654_1_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram66_run0 0 0 6 8 (-65255544652265) true).map Grid.toRows)
private def box30654_1_gram66_right : Option (Grid 12) := box30654_1_gram66_rightRows.map Grid.ofRows
private theorem box30654_1_gram66_right_eq : splitChild? row30654Orientation.signs box30654_1_gram66_run0 0 0 6 8 (-65255544652265) true = box30654_1_gram66_right := by decide +kernel

private def box30654_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram66_left.bind (run row30654Orientation.signs 13 0x96b797b663a896b797b6a36463b896b796a797b6438684769764))).map Grid.toRows)
private def box30654_1_gram67_run0 : Option (Grid 12) := box30654_1_gram67_run0Rows.map Grid.ofRows
private theorem box30654_1_gram67_run0_eq : (box30654_1_gram66_left.bind (run row30654Orientation.signs 13 0x96b797b663a896b797b6a36463b896b796a797b6438684769764)) = box30654_1_gram67_run0 := by decide +kernel

private theorem box30654_1_gram67_run : box30654_1_gram66_left.bind (run row30654Orientation.signs 13 0x96b797b663a896b797b6a36463b896b796a797b6438684769764) = box30654_1_gram67_run0 :=
  box30654_1_gram67_run0_eq

private def box30654_1_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram67_run0 0 0 6 7 (122388825271312) false).map Grid.toRows)
private def box30654_1_gram67_left : Option (Grid 12) := box30654_1_gram67_leftRows.map Grid.ofRows
private theorem box30654_1_gram67_left_eq : splitChild? row30654Orientation.signs box30654_1_gram67_run0 0 0 6 7 (122388825271312) false = box30654_1_gram67_left := by decide +kernel

private def box30654_1_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram67_run0 0 0 6 7 (122388825271312) true).map Grid.toRows)
private def box30654_1_gram67_right : Option (Grid 12) := box30654_1_gram67_rightRows.map Grid.ofRows
private theorem box30654_1_gram67_right_eq : splitChild? row30654Orientation.signs box30654_1_gram67_run0 0 0 6 7 (122388825271312) true = box30654_1_gram67_right := by decide +kernel

private def box30654_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram67_left.bind (run row30654Orientation.signs 32 0x321031b521a4b19491a2a175a165917471546143b4622130312092a7a2b692b632b6b5a675a654a643868476a76497642130a4b9b3a996b764b742b797b632b67586ba76b476b276))).map Grid.toRows)
private def box30654_1_gram68_run0 : Option (Grid 12) := box30654_1_gram68_run0Rows.map Grid.ofRows
private theorem box30654_1_gram68_run0_eq : (box30654_1_gram67_left.bind (run row30654Orientation.signs 32 0x321031b521a4b19491a2a175a165917471546143b4622130312092a7a2b692b632b6b5a675a654a643868476a76497642130a4b9b3a996b764b742b797b632b67586ba76b476b276)) = box30654_1_gram68_run0 := by decide +kernel

private def box30654_1_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram68_run0.bind (run row30654Orientation.signs 4 0x321031b521a4b194))).map Grid.toRows)
private def box30654_1_gram68_run32 : Option (Grid 12) := box30654_1_gram68_run32Rows.map Grid.ofRows
private theorem box30654_1_gram68_run32_eq : (box30654_1_gram68_run0.bind (run row30654Orientation.signs 4 0x321031b521a4b194)) = box30654_1_gram68_run32 := by decide +kernel

private theorem box30654_1_gram68_run : box30654_1_gram67_left.bind (run row30654Orientation.signs 36 0x321031b521a4b19491a2a175a165917471546143b4622130312092a7a2b692b632b6b5a675a654a643868476a76497642130a4b9b3a996b764b742b797b632b67586ba76b476b276) = box30654_1_gram68_run32 :=
  run_from_eq row30654Orientation.signs 32 4 0x321031b521a4b19491a2a175a165917471546143b4622130312092a7a2b692b632b6b5a675a654a643868476a76497642130a4b9b3a996b764b742b797b632b67586ba76b476b276 box30654_1_gram68_run0_eq (box30654_1_gram68_run32_eq)

def box30654_1_gram68 : Tree 12 := .close 36 0x321031b521a4b19491a2a175a165917471546143b4622130312092a7a2b692b632b6b5a675a654a643868476a76497642130a4b9b3a996b764b742b797b632b67586ba76b476b276
private theorem box30654_1_gram68_checked : box30654_1_gram68.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram67_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram68_run (by decide +kernel)

private def box30654_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram67_right.bind (run row30654Orientation.signs 20 0x92b792a7b29797b676a4a76497649264a49296b764b792b796a764a742a797b6a476b276a7649764))).map Grid.toRows)
private def box30654_1_gram69_run0 : Option (Grid 12) := box30654_1_gram69_run0Rows.map Grid.ofRows
private theorem box30654_1_gram69_run0_eq : (box30654_1_gram67_right.bind (run row30654Orientation.signs 20 0x92b792a7b29797b676a4a76497649264a49296b764b792b796a764a742a797b6a476b276a7649764)) = box30654_1_gram69_run0 := by decide +kernel

private theorem box30654_1_gram69_run : box30654_1_gram67_right.bind (run row30654Orientation.signs 20 0x92b792a7b29797b676a4a76497649264a49296b764b792b796a764a742a797b6a476b276a7649764) = box30654_1_gram69_run0 :=
  box30654_1_gram69_run0_eq

def box30654_1_gram69 : Tree 12 := .close 20 0x92b792a7b29797b676a4a76497649264a49296b764b792b796a764a742a797b6a476b276a7649764
private theorem box30654_1_gram69_checked : box30654_1_gram69.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram67_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram69_run (by decide +kernel)

def box30654_1_gram67 : Tree 12 := .split 13 0x96b797b663a896b797b6a36463b896b796a797b6438684769764 6 7 (122388825271312) box30654_1_gram68 box30654_1_gram69
private theorem box30654_1_gram67_checked : box30654_1_gram67.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram66_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram67_run box30654_1_gram67_left_eq box30654_1_gram67_right_eq box30654_1_gram68_checked box30654_1_gram69_checked

private def box30654_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram66_right.bind (run row30654Orientation.signs 10 0x826496b797b684a696b797b696b796a797b69764))).map Grid.toRows)
private def box30654_1_gram70_run0 : Option (Grid 12) := box30654_1_gram70_run0Rows.map Grid.ofRows
private theorem box30654_1_gram70_run0_eq : (box30654_1_gram66_right.bind (run row30654Orientation.signs 10 0x826496b797b684a696b797b696b796a797b69764)) = box30654_1_gram70_run0 := by decide +kernel

private theorem box30654_1_gram70_run : box30654_1_gram66_right.bind (run row30654Orientation.signs 10 0x826496b797b684a696b797b696b796a797b69764) = box30654_1_gram70_run0 :=
  box30654_1_gram70_run0_eq

private def box30654_1_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram70_run0 0 0 6 7 (122388825271312) false).map Grid.toRows)
private def box30654_1_gram70_left : Option (Grid 12) := box30654_1_gram70_leftRows.map Grid.ofRows
private theorem box30654_1_gram70_left_eq : splitChild? row30654Orientation.signs box30654_1_gram70_run0 0 0 6 7 (122388825271312) false = box30654_1_gram70_left := by decide +kernel

private def box30654_1_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_1_gram70_run0 0 0 6 7 (122388825271312) true).map Grid.toRows)
private def box30654_1_gram70_right : Option (Grid 12) := box30654_1_gram70_rightRows.map Grid.ofRows
private theorem box30654_1_gram70_right_eq : splitChild? row30654Orientation.signs box30654_1_gram70_run0 0 0 6 7 (122388825271312) true = box30654_1_gram70_right := by decide +kernel

private def box30654_1_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram70_left.bind (run row30654Orientation.signs 23 0x60436042405154a64386847650b3b082b07270428032a4b963b832b864b742b782b6b5a6ba76b876b476b2768276))).map Grid.toRows)
private def box30654_1_gram71_run0 : Option (Grid 12) := box30654_1_gram71_run0Rows.map Grid.ofRows
private theorem box30654_1_gram71_run0_eq : (box30654_1_gram70_left.bind (run row30654Orientation.signs 23 0x60436042405154a64386847650b3b082b07270428032a4b963b832b864b742b782b6b5a6ba76b876b476b2768276)) = box30654_1_gram71_run0 := by decide +kernel

private theorem box30654_1_gram71_run : box30654_1_gram70_left.bind (run row30654Orientation.signs 23 0x60436042405154a64386847650b3b082b07270428032a4b963b832b864b742b782b6b5a6ba76b876b476b2768276) = box30654_1_gram71_run0 :=
  box30654_1_gram71_run0_eq

def box30654_1_gram71 : Tree 12 := .close 23 0x60436042405154a64386847650b3b082b07270428032a4b963b832b864b742b782b6b5a6ba76b876b476b2768276
private theorem box30654_1_gram71_checked : box30654_1_gram71.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram70_left = true :=
  Tree.checkToFrom_close_eq box30654_1_gram71_run (by decide +kernel)

private def box30654_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram70_right.bind (run row30654Orientation.signs 20 0x92b792a7b29797b676a4a76497649264a49296b764b792b796a764a742a797b6a476b276a7649764))).map Grid.toRows)
private def box30654_1_gram72_run0 : Option (Grid 12) := box30654_1_gram72_run0Rows.map Grid.ofRows
private theorem box30654_1_gram72_run0_eq : (box30654_1_gram70_right.bind (run row30654Orientation.signs 20 0x92b792a7b29797b676a4a76497649264a49296b764b792b796a764a742a797b6a476b276a7649764)) = box30654_1_gram72_run0 := by decide +kernel

private theorem box30654_1_gram72_run : box30654_1_gram70_right.bind (run row30654Orientation.signs 20 0x92b792a7b29797b676a4a76497649264a49296b764b792b796a764a742a797b6a476b276a7649764) = box30654_1_gram72_run0 :=
  box30654_1_gram72_run0_eq

def box30654_1_gram72 : Tree 12 := .close 20 0x92b792a7b29797b676a4a76497649264a49296b764b792b796a764a742a797b6a476b276a7649764
private theorem box30654_1_gram72_checked : box30654_1_gram72.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram70_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram72_run (by decide +kernel)

def box30654_1_gram70 : Tree 12 := .split 10 0x826496b797b684a696b797b696b796a797b69764 6 7 (122388825271312) box30654_1_gram71 box30654_1_gram72
private theorem box30654_1_gram70_checked : box30654_1_gram70.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram66_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram70_run box30654_1_gram70_left_eq box30654_1_gram70_right_eq box30654_1_gram71_checked box30654_1_gram72_checked

def box30654_1_gram66 : Tree 12 := .split 3 0x96a7976464b7 6 8 (-65255544652265) box30654_1_gram67 box30654_1_gram70
private theorem box30654_1_gram66_checked : box30654_1_gram66.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram65_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram66_run box30654_1_gram66_left_eq box30654_1_gram66_right_eq box30654_1_gram67_checked box30654_1_gram70_checked

private def box30654_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram65_right.bind (run row30654Orientation.signs 11 0x96b796a797b676a4976496b764b796a797b676a49764))).map Grid.toRows)
private def box30654_1_gram73_run0 : Option (Grid 12) := box30654_1_gram73_run0Rows.map Grid.ofRows
private theorem box30654_1_gram73_run0_eq : (box30654_1_gram65_right.bind (run row30654Orientation.signs 11 0x96b796a797b676a4976496b764b796a797b676a49764)) = box30654_1_gram73_run0 := by decide +kernel

private theorem box30654_1_gram73_run : box30654_1_gram65_right.bind (run row30654Orientation.signs 11 0x96b796a797b676a4976496b764b796a797b676a49764) = box30654_1_gram73_run0 :=
  box30654_1_gram73_run0_eq

def box30654_1_gram73 : Tree 12 := .close 11 0x96b796a797b676a4976496b764b796a797b676a49764
private theorem box30654_1_gram73_checked : box30654_1_gram73.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram65_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram73_run (by decide +kernel)

def box30654_1_gram65 : Tree 12 := .split 10 0x64b796a776a464b776a464b776a464b7b4a664b7 6 7 (135173905951616) box30654_1_gram66 box30654_1_gram73
private theorem box30654_1_gram65_checked : box30654_1_gram65.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram64_left = true :=
  Tree.checkToFrom_split_eq box30654_1_gram65_run box30654_1_gram65_left_eq box30654_1_gram65_right_eq box30654_1_gram66_checked box30654_1_gram73_checked

private def box30654_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_1_gram64_right.bind (run row30654Orientation.signs 1 0xa865))).map Grid.toRows)
private def box30654_1_gram74_run0 : Option (Grid 12) := box30654_1_gram74_run0Rows.map Grid.ofRows
private theorem box30654_1_gram74_run0_eq : (box30654_1_gram64_right.bind (run row30654Orientation.signs 1 0xa865)) = box30654_1_gram74_run0 := by decide +kernel

private theorem box30654_1_gram74_run : box30654_1_gram64_right.bind (run row30654Orientation.signs 1 0xa865) = box30654_1_gram74_run0 :=
  box30654_1_gram74_run0_eq

def box30654_1_gram74 : Tree 12 := .close 1 0xa865
private theorem box30654_1_gram74_checked : box30654_1_gram74.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram64_right = true :=
  Tree.checkToFrom_close_eq box30654_1_gram74_run (by decide +kernel)

def box30654_1_gram64 : Tree 12 := .split 6 0xb4a664b7b4a7ba85a5866385 6 8 (-48397274511390) box30654_1_gram65 box30654_1_gram74
private theorem box30654_1_gram64_checked : box30654_1_gram64.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram56_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram64_run box30654_1_gram64_left_eq box30654_1_gram64_right_eq box30654_1_gram65_checked box30654_1_gram74_checked

def box30654_1_gram56 : Tree 12 := .split 1 0x64a7 6 8 (-82113814793140) box30654_1_gram57 box30654_1_gram64
theorem box30654_1_gram56_checked : box30654_1_gram56.checkToFrom row30654Orientation.signs (fun _ => false) box30654_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30654_1_gram56_run box30654_1_gram56_left_eq box30654_1_gram56_right_eq box30654_1_gram57_checked box30654_1_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
