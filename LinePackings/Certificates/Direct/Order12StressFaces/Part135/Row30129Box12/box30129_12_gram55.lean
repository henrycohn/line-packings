module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.Bounds

/-! # Gram checks for row 30129 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_12_gram55_run : box30129_12_gram3_right.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram3_right :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram3_right

private def box30129_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram3_right 0 0 4 5 (73909542334549) false).map Grid.toRows)
private def box30129_12_gram55_left : Option (Grid 12) := box30129_12_gram55_leftRows.map Grid.ofRows
private theorem box30129_12_gram55_left_eq : splitChild? row30129Orientation.signs box30129_12_gram3_right 0 0 4 5 (73909542334549) false = box30129_12_gram55_left := by decide +kernel

private def box30129_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram3_right 0 0 4 5 (73909542334549) true).map Grid.toRows)
private def box30129_12_gram55_right : Option (Grid 12) := box30129_12_gram55_rightRows.map Grid.ofRows
private theorem box30129_12_gram55_right_eq : splitChild? row30129Orientation.signs box30129_12_gram3_right 0 0 4 5 (73909542334549) true = box30129_12_gram55_right := by decide +kernel

private def box30129_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram55_left.bind (run row30129Orientation.signs 15 0xb784b7548754549174b9b487b784b754875491545491b495b48575949154))).map Grid.toRows)
private def box30129_12_gram56_run0 : Option (Grid 12) := box30129_12_gram56_run0Rows.map Grid.ofRows
private theorem box30129_12_gram56_run0_eq : (box30129_12_gram55_left.bind (run row30129Orientation.signs 15 0xb784b7548754549174b9b487b784b754875491545491b495b48575949154)) = box30129_12_gram56_run0 := by decide +kernel

private theorem box30129_12_gram56_run : box30129_12_gram55_left.bind (run row30129Orientation.signs 15 0xb784b7548754549174b9b487b784b754875491545491b495b48575949154) = box30129_12_gram56_run0 :=
  box30129_12_gram56_run0_eq

def box30129_12_gram56 : Tree 12 := .close 15 0xb784b7548754549174b9b487b784b754875491545491b495b48575949154
private theorem box30129_12_gram56_checked : box30129_12_gram56.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram56_run (by decide +kernel)

private theorem box30129_12_gram57_run : box30129_12_gram55_right.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram55_right :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram55_right

private def box30129_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram55_right 0 0 2 8 (-173693487255782) false).map Grid.toRows)
private def box30129_12_gram57_left : Option (Grid 12) := box30129_12_gram57_leftRows.map Grid.ofRows
private theorem box30129_12_gram57_left_eq : splitChild? row30129Orientation.signs box30129_12_gram55_right 0 0 2 8 (-173693487255782) false = box30129_12_gram57_left := by decide +kernel

private def box30129_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram55_right 0 0 2 8 (-173693487255782) true).map Grid.toRows)
private def box30129_12_gram57_right : Option (Grid 12) := box30129_12_gram57_rightRows.map Grid.ofRows
private theorem box30129_12_gram57_right_eq : splitChild? row30129Orientation.signs box30129_12_gram55_right 0 0 2 8 (-173693487255782) true = box30129_12_gram57_right := by decide +kernel

private def box30129_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram57_left.bind (run row30129Orientation.signs 4 0x8652658285628652))).map Grid.toRows)
private def box30129_12_gram58_run0 : Option (Grid 12) := box30129_12_gram58_run0Rows.map Grid.ofRows
private theorem box30129_12_gram58_run0_eq : (box30129_12_gram57_left.bind (run row30129Orientation.signs 4 0x8652658285628652)) = box30129_12_gram58_run0 := by decide +kernel

private theorem box30129_12_gram58_run : box30129_12_gram57_left.bind (run row30129Orientation.signs 4 0x8652658285628652) = box30129_12_gram58_run0 :=
  box30129_12_gram58_run0_eq

private def box30129_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram58_run0 0 0 4 5 (95538004748940) false).map Grid.toRows)
private def box30129_12_gram58_left : Option (Grid 12) := box30129_12_gram58_leftRows.map Grid.ofRows
private theorem box30129_12_gram58_left_eq : splitChild? row30129Orientation.signs box30129_12_gram58_run0 0 0 4 5 (95538004748940) false = box30129_12_gram58_left := by decide +kernel

private def box30129_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram58_run0 0 0 4 5 (95538004748940) true).map Grid.toRows)
private def box30129_12_gram58_right : Option (Grid 12) := box30129_12_gram58_rightRows.map Grid.ofRows
private theorem box30129_12_gram58_right_eq : splitChild? row30129Orientation.signs box30129_12_gram58_run0 0 0 4 5 (95538004748940) true = box30129_12_gram58_right := by decide +kernel

private theorem box30129_12_gram59_run : box30129_12_gram58_left.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram58_left :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram58_left

private def box30129_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram58_left 0 0 5 8 (-66840398542409) false).map Grid.toRows)
private def box30129_12_gram59_left : Option (Grid 12) := box30129_12_gram59_leftRows.map Grid.ofRows
private theorem box30129_12_gram59_left_eq : splitChild? row30129Orientation.signs box30129_12_gram58_left 0 0 5 8 (-66840398542409) false = box30129_12_gram59_left := by decide +kernel

private def box30129_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram58_left 0 0 5 8 (-66840398542409) true).map Grid.toRows)
private def box30129_12_gram59_right : Option (Grid 12) := box30129_12_gram59_rightRows.map Grid.ofRows
private theorem box30129_12_gram59_right_eq : splitChild? row30129Orientation.signs box30129_12_gram58_left 0 0 5 8 (-66840398542409) true = box30129_12_gram59_right := by decide +kernel

private def box30129_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram59_left.bind (run row30129Orientation.signs 8 0x856265b8865265b886b5658286526582))).map Grid.toRows)
private def box30129_12_gram60_run0 : Option (Grid 12) := box30129_12_gram60_run0Rows.map Grid.ofRows
private theorem box30129_12_gram60_run0_eq : (box30129_12_gram59_left.bind (run row30129Orientation.signs 8 0x856265b8865265b886b5658286526582)) = box30129_12_gram60_run0 := by decide +kernel

private theorem box30129_12_gram60_run : box30129_12_gram59_left.bind (run row30129Orientation.signs 8 0x856265b8865265b886b5658286526582) = box30129_12_gram60_run0 :=
  box30129_12_gram60_run0_eq

def box30129_12_gram60 : Tree 12 := .close 8 0x856265b8865265b886b5658286526582
private theorem box30129_12_gram60_checked : box30129_12_gram60.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram60_run (by decide +kernel)

private def box30129_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram59_right.bind (run row30129Orientation.signs 2 0x856265b8))).map Grid.toRows)
private def box30129_12_gram61_run0 : Option (Grid 12) := box30129_12_gram61_run0Rows.map Grid.ofRows
private theorem box30129_12_gram61_run0_eq : (box30129_12_gram59_right.bind (run row30129Orientation.signs 2 0x856265b8)) = box30129_12_gram61_run0 := by decide +kernel

private theorem box30129_12_gram61_run : box30129_12_gram59_right.bind (run row30129Orientation.signs 2 0x856265b8) = box30129_12_gram61_run0 :=
  box30129_12_gram61_run0_eq

def box30129_12_gram61 : Tree 12 := .close 2 0x856265b8
private theorem box30129_12_gram61_checked : box30129_12_gram61.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram61_run (by decide +kernel)

def box30129_12_gram59 : Tree 12 := .split 0 0x0 5 8 (-66840398542409) box30129_12_gram60 box30129_12_gram61
private theorem box30129_12_gram59_checked : box30129_12_gram59.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram59_run box30129_12_gram59_left_eq box30129_12_gram59_right_eq box30129_12_gram60_checked box30129_12_gram61_checked

private theorem box30129_12_gram62_run : box30129_12_gram58_right.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram58_right :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram58_right

private def box30129_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram58_right 0 0 5 8 (-66840398542409) false).map Grid.toRows)
private def box30129_12_gram62_left : Option (Grid 12) := box30129_12_gram62_leftRows.map Grid.ofRows
private theorem box30129_12_gram62_left_eq : splitChild? row30129Orientation.signs box30129_12_gram58_right 0 0 5 8 (-66840398542409) false = box30129_12_gram62_left := by decide +kernel

private def box30129_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram58_right 0 0 5 8 (-66840398542409) true).map Grid.toRows)
private def box30129_12_gram62_right : Option (Grid 12) := box30129_12_gram62_rightRows.map Grid.ofRows
private theorem box30129_12_gram62_right_eq : splitChild? row30129Orientation.signs box30129_12_gram58_right 0 0 5 8 (-66840398542409) true = box30129_12_gram62_right := by decide +kernel

private def box30129_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram62_left.bind (run row30129Orientation.signs 8 0x856265b8865265b886b5658286526582))).map Grid.toRows)
private def box30129_12_gram63_run0 : Option (Grid 12) := box30129_12_gram63_run0Rows.map Grid.ofRows
private theorem box30129_12_gram63_run0_eq : (box30129_12_gram62_left.bind (run row30129Orientation.signs 8 0x856265b8865265b886b5658286526582)) = box30129_12_gram63_run0 := by decide +kernel

private theorem box30129_12_gram63_run : box30129_12_gram62_left.bind (run row30129Orientation.signs 8 0x856265b8865265b886b5658286526582) = box30129_12_gram63_run0 :=
  box30129_12_gram63_run0_eq

def box30129_12_gram63 : Tree 12 := .close 8 0x856265b8865265b886b5658286526582
private theorem box30129_12_gram63_checked : box30129_12_gram63.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram62_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram63_run (by decide +kernel)

private def box30129_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram62_right.bind (run row30129Orientation.signs 2 0x856265b8))).map Grid.toRows)
private def box30129_12_gram64_run0 : Option (Grid 12) := box30129_12_gram64_run0Rows.map Grid.ofRows
private theorem box30129_12_gram64_run0_eq : (box30129_12_gram62_right.bind (run row30129Orientation.signs 2 0x856265b8)) = box30129_12_gram64_run0 := by decide +kernel

private theorem box30129_12_gram64_run : box30129_12_gram62_right.bind (run row30129Orientation.signs 2 0x856265b8) = box30129_12_gram64_run0 :=
  box30129_12_gram64_run0_eq

def box30129_12_gram64 : Tree 12 := .close 2 0x856265b8
private theorem box30129_12_gram64_checked : box30129_12_gram64.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram64_run (by decide +kernel)

def box30129_12_gram62 : Tree 12 := .split 0 0x0 5 8 (-66840398542409) box30129_12_gram63 box30129_12_gram64
private theorem box30129_12_gram62_checked : box30129_12_gram62.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram58_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram62_run box30129_12_gram62_left_eq box30129_12_gram62_right_eq box30129_12_gram63_checked box30129_12_gram64_checked

def box30129_12_gram58 : Tree 12 := .split 4 0x8652658285628652 4 5 (95538004748940) box30129_12_gram59 box30129_12_gram62
private theorem box30129_12_gram58_checked : box30129_12_gram58.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram57_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram58_run box30129_12_gram58_left_eq box30129_12_gram58_right_eq box30129_12_gram59_checked box30129_12_gram62_checked

private def box30129_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram57_right.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_12_gram65_run0 : Option (Grid 12) := box30129_12_gram65_run0Rows.map Grid.ofRows
private theorem box30129_12_gram65_run0_eq : (box30129_12_gram57_right.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_12_gram65_run0 := by decide +kernel

private theorem box30129_12_gram65_run : box30129_12_gram57_right.bind (run row30129Orientation.signs 2 0x65828652) = box30129_12_gram65_run0 :=
  box30129_12_gram65_run0_eq

private def box30129_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram65_run0 0 0 5 8 (-56285321149305) false).map Grid.toRows)
private def box30129_12_gram65_left : Option (Grid 12) := box30129_12_gram65_leftRows.map Grid.ofRows
private theorem box30129_12_gram65_left_eq : splitChild? row30129Orientation.signs box30129_12_gram65_run0 0 0 5 8 (-56285321149305) false = box30129_12_gram65_left := by decide +kernel

private def box30129_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram65_run0 0 0 5 8 (-56285321149305) true).map Grid.toRows)
private def box30129_12_gram65_right : Option (Grid 12) := box30129_12_gram65_rightRows.map Grid.ofRows
private theorem box30129_12_gram65_right_eq : splitChild? row30129Orientation.signs box30129_12_gram65_run0 0 0 5 8 (-56285321149305) true = box30129_12_gram65_right := by decide +kernel

private def box30129_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram65_left.bind (run row30129Orientation.signs 3 0xa652b285a285))).map Grid.toRows)
private def box30129_12_gram66_run0 : Option (Grid 12) := box30129_12_gram66_run0Rows.map Grid.ofRows
private theorem box30129_12_gram66_run0_eq : (box30129_12_gram65_left.bind (run row30129Orientation.signs 3 0xa652b285a285)) = box30129_12_gram66_run0 := by decide +kernel

private theorem box30129_12_gram66_run : box30129_12_gram65_left.bind (run row30129Orientation.signs 3 0xa652b285a285) = box30129_12_gram66_run0 :=
  box30129_12_gram66_run0_eq

private def box30129_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram66_run0 0 0 4 5 (95538004748940) false).map Grid.toRows)
private def box30129_12_gram66_left : Option (Grid 12) := box30129_12_gram66_leftRows.map Grid.ofRows
private theorem box30129_12_gram66_left_eq : splitChild? row30129Orientation.signs box30129_12_gram66_run0 0 0 4 5 (95538004748940) false = box30129_12_gram66_left := by decide +kernel

private def box30129_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram66_run0 0 0 4 5 (95538004748940) true).map Grid.toRows)
private def box30129_12_gram66_right : Option (Grid 12) := box30129_12_gram66_rightRows.map Grid.ofRows
private theorem box30129_12_gram66_right_eq : splitChild? row30129Orientation.signs box30129_12_gram66_run0 0 0 4 5 (95538004748940) true = box30129_12_gram66_right := by decide +kernel

private def box30129_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram66_left.bind (run row30129Orientation.signs 16 0x86b56582865286b56582865286b5658286b5b194658286b5b485915465828652))).map Grid.toRows)
private def box30129_12_gram67_run0 : Option (Grid 12) := box30129_12_gram67_run0Rows.map Grid.ofRows
private theorem box30129_12_gram67_run0_eq : (box30129_12_gram66_left.bind (run row30129Orientation.signs 16 0x86b56582865286b56582865286b5658286b5b194658286b5b485915465828652)) = box30129_12_gram67_run0 := by decide +kernel

private theorem box30129_12_gram67_run : box30129_12_gram66_left.bind (run row30129Orientation.signs 16 0x86b56582865286b56582865286b5658286b5b194658286b5b485915465828652) = box30129_12_gram67_run0 :=
  box30129_12_gram67_run0_eq

private def box30129_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram67_run0 0 0 2 8 (-156244955919353) false).map Grid.toRows)
private def box30129_12_gram67_left : Option (Grid 12) := box30129_12_gram67_leftRows.map Grid.ofRows
private theorem box30129_12_gram67_left_eq : splitChild? row30129Orientation.signs box30129_12_gram67_run0 0 0 2 8 (-156244955919353) false = box30129_12_gram67_left := by decide +kernel

private def box30129_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram67_run0 0 0 2 8 (-156244955919353) true).map Grid.toRows)
private def box30129_12_gram67_right : Option (Grid 12) := box30129_12_gram67_rightRows.map Grid.ofRows
private theorem box30129_12_gram67_right_eq : splitChild? row30129Orientation.signs box30129_12_gram67_run0 0 0 2 8 (-156244955919353) true = box30129_12_gram67_right := by decide +kernel

private def box30129_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram67_left.bind (run row30129Orientation.signs 6 0x865265b88562865286b56582))).map Grid.toRows)
private def box30129_12_gram68_run0 : Option (Grid 12) := box30129_12_gram68_run0Rows.map Grid.ofRows
private theorem box30129_12_gram68_run0_eq : (box30129_12_gram67_left.bind (run row30129Orientation.signs 6 0x865265b88562865286b56582)) = box30129_12_gram68_run0 := by decide +kernel

private theorem box30129_12_gram68_run : box30129_12_gram67_left.bind (run row30129Orientation.signs 6 0x865265b88562865286b56582) = box30129_12_gram68_run0 :=
  box30129_12_gram68_run0_eq

def box30129_12_gram68 : Tree 12 := .close 6 0x865265b88562865286b56582
private theorem box30129_12_gram68_checked : box30129_12_gram68.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram67_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram68_run (by decide +kernel)

private def box30129_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram67_right.bind (run row30129Orientation.signs 32 0x74107185876475647654815470636582856240626081408164b842b886b57195b465756481647654615465828562806286526152805260526451502161ba64b8b1a6b28686b5ba85a685b485b18581a4215465828562865261526142425164b886b54285a4652194a6826582865264b842b8b28686b56485b285a2856582))).map Grid.toRows)
private def box30129_12_gram69_run0 : Option (Grid 12) := box30129_12_gram69_run0Rows.map Grid.ofRows
private theorem box30129_12_gram69_run0_eq : (box30129_12_gram67_right.bind (run row30129Orientation.signs 32 0x74107185876475647654815470636582856240626081408164b842b886b57195b465756481647654615465828562806286526152805260526451502161ba64b8b1a6b28686b5ba85a685b485b18581a4215465828562865261526142425164b886b54285a4652194a6826582865264b842b8b28686b56485b285a2856582)) = box30129_12_gram69_run0 := by decide +kernel

private def box30129_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram69_run0.bind (run row30129Orientation.signs 31 0x74107185876475647654815470636582856240626081408164b842b886b57195b465756481647654615465828562806286526152805260526451502161ba))).map Grid.toRows)
private def box30129_12_gram69_run32 : Option (Grid 12) := box30129_12_gram69_run32Rows.map Grid.ofRows
private theorem box30129_12_gram69_run32_eq : (box30129_12_gram69_run0.bind (run row30129Orientation.signs 31 0x74107185876475647654815470636582856240626081408164b842b886b57195b465756481647654615465828562806286526152805260526451502161ba)) = box30129_12_gram69_run32 := by decide +kernel

private theorem box30129_12_gram69_run : box30129_12_gram67_right.bind (run row30129Orientation.signs 63 0x74107185876475647654815470636582856240626081408164b842b886b57195b465756481647654615465828562806286526152805260526451502161ba64b8b1a6b28686b5ba85a685b485b18581a4215465828562865261526142425164b886b54285a4652194a6826582865264b842b8b28686b56485b285a2856582) = box30129_12_gram69_run32 :=
  run_from_eq row30129Orientation.signs 32 31 0x74107185876475647654815470636582856240626081408164b842b886b57195b465756481647654615465828562806286526152805260526451502161ba64b8b1a6b28686b5ba85a685b485b18581a4215465828562865261526142425164b886b54285a4652194a6826582865264b842b8b28686b56485b285a2856582 box30129_12_gram69_run0_eq (box30129_12_gram69_run32_eq)

def box30129_12_gram69 : Tree 12 := .close 63 0x74107185876475647654815470636582856240626081408164b842b886b57195b465756481647654615465828562806286526152805260526451502161ba64b8b1a6b28686b5ba85a685b485b18581a4215465828562865261526142425164b886b54285a4652194a6826582865264b842b8b28686b56485b285a2856582
private theorem box30129_12_gram69_checked : box30129_12_gram69.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram67_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram69_run (by decide +kernel)

def box30129_12_gram67 : Tree 12 := .split 16 0x86b56582865286b56582865286b5658286b5b194658286b5b485915465828652 2 8 (-156244955919353) box30129_12_gram68 box30129_12_gram69
private theorem box30129_12_gram67_checked : box30129_12_gram67.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram67_run box30129_12_gram67_left_eq box30129_12_gram67_right_eq box30129_12_gram68_checked box30129_12_gram69_checked

private def box30129_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram66_right.bind (run row30129Orientation.signs 18 0x86b5658286b56582865286b54251b19421946582865242b886b5b485b26575a491546582))).map Grid.toRows)
private def box30129_12_gram70_run0 : Option (Grid 12) := box30129_12_gram70_run0Rows.map Grid.ofRows
private theorem box30129_12_gram70_run0_eq : (box30129_12_gram66_right.bind (run row30129Orientation.signs 18 0x86b5658286b56582865286b54251b19421946582865242b886b5b485b26575a491546582)) = box30129_12_gram70_run0 := by decide +kernel

private theorem box30129_12_gram70_run : box30129_12_gram66_right.bind (run row30129Orientation.signs 18 0x86b5658286b56582865286b54251b19421946582865242b886b5b485b26575a491546582) = box30129_12_gram70_run0 :=
  box30129_12_gram70_run0_eq

private def box30129_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram70_run0 0 0 2 8 (-156244955919353) false).map Grid.toRows)
private def box30129_12_gram70_left : Option (Grid 12) := box30129_12_gram70_leftRows.map Grid.ofRows
private theorem box30129_12_gram70_left_eq : splitChild? row30129Orientation.signs box30129_12_gram70_run0 0 0 2 8 (-156244955919353) false = box30129_12_gram70_left := by decide +kernel

private def box30129_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram70_run0 0 0 2 8 (-156244955919353) true).map Grid.toRows)
private def box30129_12_gram70_right : Option (Grid 12) := box30129_12_gram70_rightRows.map Grid.ofRows
private theorem box30129_12_gram70_right_eq : splitChild? row30129Orientation.signs box30129_12_gram70_run0 0 0 2 8 (-156244955919353) true = box30129_12_gram70_right := by decide +kernel

private def box30129_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram70_left.bind (run row30129Orientation.signs 12 0x54b9b586b48686b5648565828562865264b886b565828652))).map Grid.toRows)
private def box30129_12_gram71_run0 : Option (Grid 12) := box30129_12_gram71_run0Rows.map Grid.ofRows
private theorem box30129_12_gram71_run0_eq : (box30129_12_gram70_left.bind (run row30129Orientation.signs 12 0x54b9b586b48686b5648565828562865264b886b565828652)) = box30129_12_gram71_run0 := by decide +kernel

private theorem box30129_12_gram71_run : box30129_12_gram70_left.bind (run row30129Orientation.signs 12 0x54b9b586b48686b5648565828562865264b886b565828652) = box30129_12_gram71_run0 :=
  box30129_12_gram71_run0_eq

def box30129_12_gram71 : Tree 12 := .close 12 0x54b9b586b48686b5648565828562865264b886b565828652
private theorem box30129_12_gram71_checked : box30129_12_gram71.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram70_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram71_run (by decide +kernel)

private def box30129_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram70_right.bind (run row30129Orientation.signs 32 0x80758764856475645064765470634062805240527642604254616451405165415041612061ba64b886b5ba85a6856085658250828562806240628652615280526052502164b886b5648572a421947254a68265828652a45242b8b28686b572a5b285a2856582))).map Grid.toRows)
private def box30129_12_gram72_run0 : Option (Grid 12) := box30129_12_gram72_run0Rows.map Grid.ofRows
private theorem box30129_12_gram72_run0_eq : (box30129_12_gram70_right.bind (run row30129Orientation.signs 32 0x80758764856475645064765470634062805240527642604254616451405165415041612061ba64b886b5ba85a6856085658250828562806240628652615280526052502164b886b5648572a421947254a68265828652a45242b8b28686b572a5b285a2856582)) = box30129_12_gram72_run0 := by decide +kernel

private def box30129_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram72_run0.bind (run row30129Orientation.signs 19 0x80758764856475645064765470634062805240527642604254616451405165415041612061ba))).map Grid.toRows)
private def box30129_12_gram72_run32 : Option (Grid 12) := box30129_12_gram72_run32Rows.map Grid.ofRows
private theorem box30129_12_gram72_run32_eq : (box30129_12_gram72_run0.bind (run row30129Orientation.signs 19 0x80758764856475645064765470634062805240527642604254616451405165415041612061ba)) = box30129_12_gram72_run32 := by decide +kernel

private theorem box30129_12_gram72_run : box30129_12_gram70_right.bind (run row30129Orientation.signs 51 0x80758764856475645064765470634062805240527642604254616451405165415041612061ba64b886b5ba85a6856085658250828562806240628652615280526052502164b886b5648572a421947254a68265828652a45242b8b28686b572a5b285a2856582) = box30129_12_gram72_run32 :=
  run_from_eq row30129Orientation.signs 32 19 0x80758764856475645064765470634062805240527642604254616451405165415041612061ba64b886b5ba85a6856085658250828562806240628652615280526052502164b886b5648572a421947254a68265828652a45242b8b28686b572a5b285a2856582 box30129_12_gram72_run0_eq (box30129_12_gram72_run32_eq)

def box30129_12_gram72 : Tree 12 := .close 51 0x80758764856475645064765470634062805240527642604254616451405165415041612061ba64b886b5ba85a6856085658250828562806240628652615280526052502164b886b5648572a421947254a68265828652a45242b8b28686b572a5b285a2856582
private theorem box30129_12_gram72_checked : box30129_12_gram72.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram72_run (by decide +kernel)

def box30129_12_gram70 : Tree 12 := .split 18 0x86b5658286b56582865286b54251b19421946582865242b886b5b485b26575a491546582 2 8 (-156244955919353) box30129_12_gram71 box30129_12_gram72
private theorem box30129_12_gram70_checked : box30129_12_gram70.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram66_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram70_run box30129_12_gram70_left_eq box30129_12_gram70_right_eq box30129_12_gram71_checked box30129_12_gram72_checked

def box30129_12_gram66 : Tree 12 := .split 3 0xa652b285a285 4 5 (95538004748940) box30129_12_gram67 box30129_12_gram70
private theorem box30129_12_gram66_checked : box30129_12_gram66.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram65_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram66_run box30129_12_gram66_left_eq box30129_12_gram66_right_eq box30129_12_gram67_checked box30129_12_gram70_checked

private def box30129_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram65_right.bind (run row30129Orientation.signs 4 0x856265b886b58652))).map Grid.toRows)
private def box30129_12_gram73_run0 : Option (Grid 12) := box30129_12_gram73_run0Rows.map Grid.ofRows
private theorem box30129_12_gram73_run0_eq : (box30129_12_gram65_right.bind (run row30129Orientation.signs 4 0x856265b886b58652)) = box30129_12_gram73_run0 := by decide +kernel

private theorem box30129_12_gram73_run : box30129_12_gram65_right.bind (run row30129Orientation.signs 4 0x856265b886b58652) = box30129_12_gram73_run0 :=
  box30129_12_gram73_run0_eq

def box30129_12_gram73 : Tree 12 := .close 4 0x856265b886b58652
private theorem box30129_12_gram73_checked : box30129_12_gram73.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram65_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram73_run (by decide +kernel)

def box30129_12_gram65 : Tree 12 := .split 2 0x65828652 5 8 (-56285321149305) box30129_12_gram66 box30129_12_gram73
private theorem box30129_12_gram65_checked : box30129_12_gram65.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram57_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram65_run box30129_12_gram65_left_eq box30129_12_gram65_right_eq box30129_12_gram66_checked box30129_12_gram73_checked

def box30129_12_gram57 : Tree 12 := .split 0 0x0 2 8 (-173693487255782) box30129_12_gram58 box30129_12_gram65
private theorem box30129_12_gram57_checked : box30129_12_gram57.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram57_run box30129_12_gram57_left_eq box30129_12_gram57_right_eq box30129_12_gram58_checked box30129_12_gram65_checked

def box30129_12_gram55 : Tree 12 := .split 0 0x0 4 5 (73909542334549) box30129_12_gram56 box30129_12_gram57
theorem box30129_12_gram55_checked : box30129_12_gram55.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram55_run box30129_12_gram55_left_eq box30129_12_gram55_right_eq box30129_12_gram56_checked box30129_12_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
