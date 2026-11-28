module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

/-! # Gram checks for row 30129 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_15_gram134_run : box30129_15_gram133_left.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram133_left :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram133_left

private def box30129_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram133_left 0 0 5 8 (-87716135059858) false).map Grid.toRows)
private def box30129_15_gram134_left : Option (Grid 12) := box30129_15_gram134_leftRows.map Grid.ofRows
private theorem box30129_15_gram134_left_eq : splitChild? row30129Orientation.signs box30129_15_gram133_left 0 0 5 8 (-87716135059858) false = box30129_15_gram134_left := by decide +kernel

private def box30129_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram133_left 0 0 5 8 (-87716135059858) true).map Grid.toRows)
private def box30129_15_gram134_right : Option (Grid 12) := box30129_15_gram134_rightRows.map Grid.ofRows
private theorem box30129_15_gram134_right_eq : splitChild? row30129Orientation.signs box30129_15_gram133_left 0 0 5 8 (-87716135059858) true = box30129_15_gram134_right := by decide +kernel

private def box30129_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram134_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_15_gram135_run0 : Option (Grid 12) := box30129_15_gram135_run0Rows.map Grid.ofRows
private theorem box30129_15_gram135_run0_eq : (box30129_15_gram134_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_15_gram135_run0 := by decide +kernel

private theorem box30129_15_gram135_run : box30129_15_gram134_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_15_gram135_run0 :=
  box30129_15_gram135_run0_eq

def box30129_15_gram135 : Tree 12 := .close 1 0x8054
private theorem box30129_15_gram135_checked : box30129_15_gram135.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram134_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram135_run (by decide +kernel)

private theorem box30129_15_gram136_run : box30129_15_gram134_right.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram134_right :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram134_right

private def box30129_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram134_right 0 0 4 5 (159047404308879) false).map Grid.toRows)
private def box30129_15_gram136_left : Option (Grid 12) := box30129_15_gram136_leftRows.map Grid.ofRows
private theorem box30129_15_gram136_left_eq : splitChild? row30129Orientation.signs box30129_15_gram134_right 0 0 4 5 (159047404308879) false = box30129_15_gram136_left := by decide +kernel

private def box30129_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram134_right 0 0 4 5 (159047404308879) true).map Grid.toRows)
private def box30129_15_gram136_right : Option (Grid 12) := box30129_15_gram136_rightRows.map Grid.ofRows
private theorem box30129_15_gram136_right_eq : splitChild? row30129Orientation.signs box30129_15_gram134_right 0 0 4 5 (159047404308879) true = box30129_15_gram136_right := by decide +kernel

private theorem box30129_15_gram137_run : box30129_15_gram136_left.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram136_left :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram136_left

private def box30129_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram136_left 0 0 2 8 (-176082766348873) false).map Grid.toRows)
private def box30129_15_gram137_left : Option (Grid 12) := box30129_15_gram137_leftRows.map Grid.ofRows
private theorem box30129_15_gram137_left_eq : splitChild? row30129Orientation.signs box30129_15_gram136_left 0 0 2 8 (-176082766348873) false = box30129_15_gram137_left := by decide +kernel

private def box30129_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram136_left 0 0 2 8 (-176082766348873) true).map Grid.toRows)
private def box30129_15_gram137_right : Option (Grid 12) := box30129_15_gram137_rightRows.map Grid.ofRows
private theorem box30129_15_gram137_right_eq : splitChild? row30129Orientation.signs box30129_15_gram136_left 0 0 2 8 (-176082766348873) true = box30129_15_gram137_right := by decide +kernel

private def box30129_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram137_left.bind (run row30129Orientation.signs 3 0x658285628652))).map Grid.toRows)
private def box30129_15_gram138_run0 : Option (Grid 12) := box30129_15_gram138_run0Rows.map Grid.ofRows
private theorem box30129_15_gram138_run0_eq : (box30129_15_gram137_left.bind (run row30129Orientation.signs 3 0x658285628652)) = box30129_15_gram138_run0 := by decide +kernel

private theorem box30129_15_gram138_run : box30129_15_gram137_left.bind (run row30129Orientation.signs 3 0x658285628652) = box30129_15_gram138_run0 :=
  box30129_15_gram138_run0_eq

private def box30129_15_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram138_run0 0 0 4 5 (138165150853548) false).map Grid.toRows)
private def box30129_15_gram138_left : Option (Grid 12) := box30129_15_gram138_leftRows.map Grid.ofRows
private theorem box30129_15_gram138_left_eq : splitChild? row30129Orientation.signs box30129_15_gram138_run0 0 0 4 5 (138165150853548) false = box30129_15_gram138_left := by decide +kernel

private def box30129_15_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram138_run0 0 0 4 5 (138165150853548) true).map Grid.toRows)
private def box30129_15_gram138_right : Option (Grid 12) := box30129_15_gram138_rightRows.map Grid.ofRows
private theorem box30129_15_gram138_right_eq : splitChild? row30129Orientation.signs box30129_15_gram138_run0 0 0 4 5 (138165150853548) true = box30129_15_gram138_right := by decide +kernel

private theorem box30129_15_gram139_run : box30129_15_gram138_left.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram138_left :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram138_left

private def box30129_15_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram138_left 0 0 5 8 (-69613404165945) false).map Grid.toRows)
private def box30129_15_gram139_left : Option (Grid 12) := box30129_15_gram139_leftRows.map Grid.ofRows
private theorem box30129_15_gram139_left_eq : splitChild? row30129Orientation.signs box30129_15_gram138_left 0 0 5 8 (-69613404165945) false = box30129_15_gram139_left := by decide +kernel

private def box30129_15_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram138_left 0 0 5 8 (-69613404165945) true).map Grid.toRows)
private def box30129_15_gram139_right : Option (Grid 12) := box30129_15_gram139_rightRows.map Grid.ofRows
private theorem box30129_15_gram139_right_eq : splitChild? row30129Orientation.signs box30129_15_gram138_left 0 0 5 8 (-69613404165945) true = box30129_15_gram139_right := by decide +kernel

private def box30129_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram139_left.bind (run row30129Orientation.signs 6 0x865265828652658286526582))).map Grid.toRows)
private def box30129_15_gram140_run0 : Option (Grid 12) := box30129_15_gram140_run0Rows.map Grid.ofRows
private theorem box30129_15_gram140_run0_eq : (box30129_15_gram139_left.bind (run row30129Orientation.signs 6 0x865265828652658286526582)) = box30129_15_gram140_run0 := by decide +kernel

private theorem box30129_15_gram140_run : box30129_15_gram139_left.bind (run row30129Orientation.signs 6 0x865265828652658286526582) = box30129_15_gram140_run0 :=
  box30129_15_gram140_run0_eq

private def box30129_15_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram140_run0 0 0 2 8 (-192890811999156) false).map Grid.toRows)
private def box30129_15_gram140_left : Option (Grid 12) := box30129_15_gram140_leftRows.map Grid.ofRows
private theorem box30129_15_gram140_left_eq : splitChild? row30129Orientation.signs box30129_15_gram140_run0 0 0 2 8 (-192890811999156) false = box30129_15_gram140_left := by decide +kernel

private def box30129_15_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram140_run0 0 0 2 8 (-192890811999156) true).map Grid.toRows)
private def box30129_15_gram140_right : Option (Grid 12) := box30129_15_gram140_rightRows.map Grid.ofRows
private theorem box30129_15_gram140_right_eq : splitChild? row30129Orientation.signs box30129_15_gram140_run0 0 0 2 8 (-192890811999156) true = box30129_15_gram140_right := by decide +kernel

private def box30129_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram140_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_15_gram141_run0 : Option (Grid 12) := box30129_15_gram141_run0Rows.map Grid.ofRows
private theorem box30129_15_gram141_run0_eq : (box30129_15_gram140_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_15_gram141_run0 := by decide +kernel

private theorem box30129_15_gram141_run : box30129_15_gram140_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_15_gram141_run0 :=
  box30129_15_gram141_run0_eq

def box30129_15_gram141 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_15_gram141_checked : box30129_15_gram141.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram140_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram141_run (by decide +kernel)

private def box30129_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram140_right.bind (run row30129Orientation.signs 9 0x82b5b265658465828562865264b886b56582))).map Grid.toRows)
private def box30129_15_gram142_run0 : Option (Grid 12) := box30129_15_gram142_run0Rows.map Grid.ofRows
private theorem box30129_15_gram142_run0_eq : (box30129_15_gram140_right.bind (run row30129Orientation.signs 9 0x82b5b265658465828562865264b886b56582)) = box30129_15_gram142_run0 := by decide +kernel

private theorem box30129_15_gram142_run : box30129_15_gram140_right.bind (run row30129Orientation.signs 9 0x82b5b265658465828562865264b886b56582) = box30129_15_gram142_run0 :=
  box30129_15_gram142_run0_eq

def box30129_15_gram142 : Tree 12 := .close 9 0x82b5b265658465828562865264b886b56582
private theorem box30129_15_gram142_checked : box30129_15_gram142.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram140_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram142_run (by decide +kernel)

def box30129_15_gram140 : Tree 12 := .split 6 0x865265828652658286526582 2 8 (-192890811999156) box30129_15_gram141 box30129_15_gram142
private theorem box30129_15_gram140_checked : box30129_15_gram140.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram139_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram140_run box30129_15_gram140_left_eq box30129_15_gram140_right_eq box30129_15_gram141_checked box30129_15_gram142_checked

private def box30129_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram139_right.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_15_gram143_run0 : Option (Grid 12) := box30129_15_gram143_run0Rows.map Grid.ofRows
private theorem box30129_15_gram143_run0_eq : (box30129_15_gram139_right.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_15_gram143_run0 := by decide +kernel

private theorem box30129_15_gram143_run : box30129_15_gram139_right.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_15_gram143_run0 :=
  box30129_15_gram143_run0_eq

def box30129_15_gram143 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_15_gram143_checked : box30129_15_gram143.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram139_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram143_run (by decide +kernel)

def box30129_15_gram139 : Tree 12 := .split 0 0x0 5 8 (-69613404165945) box30129_15_gram140 box30129_15_gram143
private theorem box30129_15_gram139_checked : box30129_15_gram139.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram138_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram139_run box30129_15_gram139_left_eq box30129_15_gram139_right_eq box30129_15_gram140_checked box30129_15_gram143_checked

private theorem box30129_15_gram144_run : box30129_15_gram138_right.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram138_right :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram138_right

private def box30129_15_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram138_right 0 0 5 8 (-69613404165945) false).map Grid.toRows)
private def box30129_15_gram144_left : Option (Grid 12) := box30129_15_gram144_leftRows.map Grid.ofRows
private theorem box30129_15_gram144_left_eq : splitChild? row30129Orientation.signs box30129_15_gram138_right 0 0 5 8 (-69613404165945) false = box30129_15_gram144_left := by decide +kernel

private def box30129_15_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram138_right 0 0 5 8 (-69613404165945) true).map Grid.toRows)
private def box30129_15_gram144_right : Option (Grid 12) := box30129_15_gram144_rightRows.map Grid.ofRows
private theorem box30129_15_gram144_right_eq : splitChild? row30129Orientation.signs box30129_15_gram138_right 0 0 5 8 (-69613404165945) true = box30129_15_gram144_right := by decide +kernel

private def box30129_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram144_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_15_gram145_run0 : Option (Grid 12) := box30129_15_gram145_run0Rows.map Grid.ofRows
private theorem box30129_15_gram145_run0_eq : (box30129_15_gram144_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_15_gram145_run0 := by decide +kernel

private theorem box30129_15_gram145_run : box30129_15_gram144_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_15_gram145_run0 :=
  box30129_15_gram145_run0_eq

def box30129_15_gram145 : Tree 12 := .close 1 0x8054
private theorem box30129_15_gram145_checked : box30129_15_gram145.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram144_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram145_run (by decide +kernel)

private def box30129_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram144_right.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_15_gram146_run0 : Option (Grid 12) := box30129_15_gram146_run0Rows.map Grid.ofRows
private theorem box30129_15_gram146_run0_eq : (box30129_15_gram144_right.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_15_gram146_run0 := by decide +kernel

private theorem box30129_15_gram146_run : box30129_15_gram144_right.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_15_gram146_run0 :=
  box30129_15_gram146_run0_eq

def box30129_15_gram146 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_15_gram146_checked : box30129_15_gram146.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram144_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram146_run (by decide +kernel)

def box30129_15_gram144 : Tree 12 := .split 0 0x0 5 8 (-69613404165945) box30129_15_gram145 box30129_15_gram146
private theorem box30129_15_gram144_checked : box30129_15_gram144.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram138_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram144_run box30129_15_gram144_left_eq box30129_15_gram144_right_eq box30129_15_gram145_checked box30129_15_gram146_checked

def box30129_15_gram138 : Tree 12 := .split 3 0x658285628652 4 5 (138165150853548) box30129_15_gram139 box30129_15_gram144
private theorem box30129_15_gram138_checked : box30129_15_gram138.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram137_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram138_run box30129_15_gram138_left_eq box30129_15_gram138_right_eq box30129_15_gram139_checked box30129_15_gram144_checked

private def box30129_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram137_right.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_15_gram147_run0 : Option (Grid 12) := box30129_15_gram147_run0Rows.map Grid.ofRows
private theorem box30129_15_gram147_run0_eq : (box30129_15_gram137_right.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_15_gram147_run0 := by decide +kernel

private theorem box30129_15_gram147_run : box30129_15_gram137_right.bind (run row30129Orientation.signs 2 0x65828652) = box30129_15_gram147_run0 :=
  box30129_15_gram147_run0_eq

private def box30129_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram147_run0 0 0 5 8 (-58796253506730) false).map Grid.toRows)
private def box30129_15_gram147_left : Option (Grid 12) := box30129_15_gram147_leftRows.map Grid.ofRows
private theorem box30129_15_gram147_left_eq : splitChild? row30129Orientation.signs box30129_15_gram147_run0 0 0 5 8 (-58796253506730) false = box30129_15_gram147_left := by decide +kernel

private def box30129_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram147_run0 0 0 5 8 (-58796253506730) true).map Grid.toRows)
private def box30129_15_gram147_right : Option (Grid 12) := box30129_15_gram147_rightRows.map Grid.ofRows
private theorem box30129_15_gram147_right_eq : splitChild? row30129Orientation.signs box30129_15_gram147_run0 0 0 5 8 (-58796253506730) true = box30129_15_gram147_right := by decide +kernel

private def box30129_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram147_left.bind (run row30129Orientation.signs 14 0x86b56582865286b56582865286b56582865286b565828652b485b185))).map Grid.toRows)
private def box30129_15_gram148_run0 : Option (Grid 12) := box30129_15_gram148_run0Rows.map Grid.ofRows
private theorem box30129_15_gram148_run0_eq : (box30129_15_gram147_left.bind (run row30129Orientation.signs 14 0x86b56582865286b56582865286b56582865286b565828652b485b185)) = box30129_15_gram148_run0 := by decide +kernel

private theorem box30129_15_gram148_run : box30129_15_gram147_left.bind (run row30129Orientation.signs 14 0x86b56582865286b56582865286b56582865286b565828652b485b185) = box30129_15_gram148_run0 :=
  box30129_15_gram148_run0_eq

private def box30129_15_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram148_run0 0 0 4 5 (138165150853548) false).map Grid.toRows)
private def box30129_15_gram148_left : Option (Grid 12) := box30129_15_gram148_leftRows.map Grid.ofRows
private theorem box30129_15_gram148_left_eq : splitChild? row30129Orientation.signs box30129_15_gram148_run0 0 0 4 5 (138165150853548) false = box30129_15_gram148_left := by decide +kernel

private def box30129_15_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram148_run0 0 0 4 5 (138165150853548) true).map Grid.toRows)
private def box30129_15_gram148_right : Option (Grid 12) := box30129_15_gram148_rightRows.map Grid.ofRows
private theorem box30129_15_gram148_right_eq : splitChild? row30129Orientation.signs box30129_15_gram148_run0 0 0 4 5 (138165150853548) true = box30129_15_gram148_right := by decide +kernel

private def box30129_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram148_left.bind (run row30129Orientation.signs 5 0x86b581b5b19491546582))).map Grid.toRows)
private def box30129_15_gram149_run0 : Option (Grid 12) := box30129_15_gram149_run0Rows.map Grid.ofRows
private theorem box30129_15_gram149_run0_eq : (box30129_15_gram148_left.bind (run row30129Orientation.signs 5 0x86b581b5b19491546582)) = box30129_15_gram149_run0 := by decide +kernel

private theorem box30129_15_gram149_run : box30129_15_gram148_left.bind (run row30129Orientation.signs 5 0x86b581b5b19491546582) = box30129_15_gram149_run0 :=
  box30129_15_gram149_run0_eq

private def box30129_15_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram149_run0 0 0 2 8 (-159274720698590) false).map Grid.toRows)
private def box30129_15_gram149_left : Option (Grid 12) := box30129_15_gram149_leftRows.map Grid.ofRows
private theorem box30129_15_gram149_left_eq : splitChild? row30129Orientation.signs box30129_15_gram149_run0 0 0 2 8 (-159274720698590) false = box30129_15_gram149_left := by decide +kernel

private def box30129_15_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram149_run0 0 0 2 8 (-159274720698590) true).map Grid.toRows)
private def box30129_15_gram149_right : Option (Grid 12) := box30129_15_gram149_rightRows.map Grid.ofRows
private theorem box30129_15_gram149_right_eq : splitChild? row30129Orientation.signs box30129_15_gram149_run0 0 0 2 8 (-159274720698590) true = box30129_15_gram149_right := by decide +kernel

private def box30129_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram149_left.bind (run row30129Orientation.signs 32 0xb165b194b5649154615254616451654161baa6b864b886b5ba85a685b485b18565828562865261526142425164b842b8b28686b52194a682658242b8b28686b5b28565828652))).map Grid.toRows)
private def box30129_15_gram150_run0 : Option (Grid 12) := box30129_15_gram150_run0Rows.map Grid.ofRows
private theorem box30129_15_gram150_run0_eq : (box30129_15_gram149_left.bind (run row30129Orientation.signs 32 0xb165b194b5649154615254616451654161baa6b864b886b5ba85a685b485b18565828562865261526142425164b842b8b28686b52194a682658242b8b28686b5b28565828652)) = box30129_15_gram150_run0 := by decide +kernel

private def box30129_15_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram150_run0.bind (run row30129Orientation.signs 3 0xb165b194b564))).map Grid.toRows)
private def box30129_15_gram150_run32 : Option (Grid 12) := box30129_15_gram150_run32Rows.map Grid.ofRows
private theorem box30129_15_gram150_run32_eq : (box30129_15_gram150_run0.bind (run row30129Orientation.signs 3 0xb165b194b564)) = box30129_15_gram150_run32 := by decide +kernel

private theorem box30129_15_gram150_run : box30129_15_gram149_left.bind (run row30129Orientation.signs 35 0xb165b194b5649154615254616451654161baa6b864b886b5ba85a685b485b18565828562865261526142425164b842b8b28686b52194a682658242b8b28686b5b28565828652) = box30129_15_gram150_run32 :=
  run_from_eq row30129Orientation.signs 32 3 0xb165b194b5649154615254616451654161baa6b864b886b5ba85a685b485b18565828562865261526142425164b842b8b28686b52194a682658242b8b28686b5b28565828652 box30129_15_gram150_run0_eq (box30129_15_gram150_run32_eq)

def box30129_15_gram150 : Tree 12 := .close 35 0xb165b194b5649154615254616451654161baa6b864b886b5ba85a685b485b18565828562865261526142425164b842b8b28686b52194a682658242b8b28686b5b28565828652
private theorem box30129_15_gram150_checked : box30129_15_gram150.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram149_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram150_run (by decide +kernel)

private def box30129_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram149_right.bind (run row30129Orientation.signs 32 0x8164615286b165b1645181b661b5b165615465826142645164b842b886b56485b26521546582865261526142425164b842b886b5b26521946582865242b886b5b285b2656582))).map Grid.toRows)
private def box30129_15_gram151_run0 : Option (Grid 12) := box30129_15_gram151_run0Rows.map Grid.ofRows
private theorem box30129_15_gram151_run0_eq : (box30129_15_gram149_right.bind (run row30129Orientation.signs 32 0x8164615286b165b1645181b661b5b165615465826142645164b842b886b56485b26521546582865261526142425164b842b886b5b26521946582865242b886b5b285b2656582)) = box30129_15_gram151_run0 := by decide +kernel

private def box30129_15_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram151_run0.bind (run row30129Orientation.signs 3 0x8164615286b1))).map Grid.toRows)
private def box30129_15_gram151_run32 : Option (Grid 12) := box30129_15_gram151_run32Rows.map Grid.ofRows
private theorem box30129_15_gram151_run32_eq : (box30129_15_gram151_run0.bind (run row30129Orientation.signs 3 0x8164615286b1)) = box30129_15_gram151_run32 := by decide +kernel

private theorem box30129_15_gram151_run : box30129_15_gram149_right.bind (run row30129Orientation.signs 35 0x8164615286b165b1645181b661b5b165615465826142645164b842b886b56485b26521546582865261526142425164b842b886b5b26521946582865242b886b5b285b2656582) = box30129_15_gram151_run32 :=
  run_from_eq row30129Orientation.signs 32 3 0x8164615286b165b1645181b661b5b165615465826142645164b842b886b56485b26521546582865261526142425164b842b886b5b26521946582865242b886b5b285b2656582 box30129_15_gram151_run0_eq (box30129_15_gram151_run32_eq)

def box30129_15_gram151 : Tree 12 := .close 35 0x8164615286b165b1645181b661b5b165615465826142645164b842b886b56485b26521546582865261526142425164b842b886b5b26521946582865242b886b5b285b2656582
private theorem box30129_15_gram151_checked : box30129_15_gram151.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram149_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram151_run (by decide +kernel)

def box30129_15_gram149 : Tree 12 := .split 5 0x86b581b5b19491546582 2 8 (-159274720698590) box30129_15_gram150 box30129_15_gram151
private theorem box30129_15_gram149_checked : box30129_15_gram149.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram148_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram149_run box30129_15_gram149_left_eq box30129_15_gram149_right_eq box30129_15_gram150_checked box30129_15_gram151_checked

private def box30129_15_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram148_right.bind (run row30129Orientation.signs 32 0x65b46584b56486b16451654164b881b686b561b5b16586b46154658286526152645164b861b8619886b561b465828652615296b864b886b581b598b4b594b1946582865286b5b4859854915465828652))).map Grid.toRows)
private def box30129_15_gram152_run0 : Option (Grid 12) := box30129_15_gram152_run0Rows.map Grid.ofRows
private theorem box30129_15_gram152_run0_eq : (box30129_15_gram148_right.bind (run row30129Orientation.signs 32 0x65b46584b56486b16451654164b881b686b561b5b16586b46154658286526152645164b861b8619886b561b465828652615296b864b886b581b598b4b594b1946582865286b5b4859854915465828652)) = box30129_15_gram152_run0 := by decide +kernel

private def box30129_15_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram152_run0.bind (run row30129Orientation.signs 8 0x65b46584b56486b16451654164b881b6))).map Grid.toRows)
private def box30129_15_gram152_run32 : Option (Grid 12) := box30129_15_gram152_run32Rows.map Grid.ofRows
private theorem box30129_15_gram152_run32_eq : (box30129_15_gram152_run0.bind (run row30129Orientation.signs 8 0x65b46584b56486b16451654164b881b6)) = box30129_15_gram152_run32 := by decide +kernel

private theorem box30129_15_gram152_run : box30129_15_gram148_right.bind (run row30129Orientation.signs 40 0x65b46584b56486b16451654164b881b686b561b5b16586b46154658286526152645164b861b8619886b561b465828652615296b864b886b581b598b4b594b1946582865286b5b4859854915465828652) = box30129_15_gram152_run32 :=
  run_from_eq row30129Orientation.signs 32 8 0x65b46584b56486b16451654164b881b686b561b5b16586b46154658286526152645164b861b8619886b561b465828652615296b864b886b581b598b4b594b1946582865286b5b4859854915465828652 box30129_15_gram152_run0_eq (box30129_15_gram152_run32_eq)

def box30129_15_gram152 : Tree 12 := .close 40 0x65b46584b56486b16451654164b881b686b561b5b16586b46154658286526152645164b861b8619886b561b465828652615296b864b886b581b598b4b594b1946582865286b5b4859854915465828652
private theorem box30129_15_gram152_checked : box30129_15_gram152.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram148_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram152_run (by decide +kernel)

def box30129_15_gram148 : Tree 12 := .split 14 0x86b56582865286b56582865286b56582865286b565828652b485b185 4 5 (138165150853548) box30129_15_gram149 box30129_15_gram152
private theorem box30129_15_gram148_checked : box30129_15_gram148.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram147_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram148_run box30129_15_gram148_left_eq box30129_15_gram148_right_eq box30129_15_gram149_checked box30129_15_gram152_checked

private def box30129_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram147_right.bind (run row30129Orientation.signs 8 0x856265b886b56582865286b565828652))).map Grid.toRows)
private def box30129_15_gram153_run0 : Option (Grid 12) := box30129_15_gram153_run0Rows.map Grid.ofRows
private theorem box30129_15_gram153_run0_eq : (box30129_15_gram147_right.bind (run row30129Orientation.signs 8 0x856265b886b56582865286b565828652)) = box30129_15_gram153_run0 := by decide +kernel

private theorem box30129_15_gram153_run : box30129_15_gram147_right.bind (run row30129Orientation.signs 8 0x856265b886b56582865286b565828652) = box30129_15_gram153_run0 :=
  box30129_15_gram153_run0_eq

def box30129_15_gram153 : Tree 12 := .close 8 0x856265b886b56582865286b565828652
private theorem box30129_15_gram153_checked : box30129_15_gram153.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram147_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram153_run (by decide +kernel)

def box30129_15_gram147 : Tree 12 := .split 2 0x65828652 5 8 (-58796253506730) box30129_15_gram148 box30129_15_gram153
private theorem box30129_15_gram147_checked : box30129_15_gram147.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram137_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram147_run box30129_15_gram147_left_eq box30129_15_gram147_right_eq box30129_15_gram148_checked box30129_15_gram153_checked

def box30129_15_gram137 : Tree 12 := .split 0 0x0 2 8 (-176082766348873) box30129_15_gram138 box30129_15_gram147
private theorem box30129_15_gram137_checked : box30129_15_gram137.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram136_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram137_run box30129_15_gram137_left_eq box30129_15_gram137_right_eq box30129_15_gram138_checked box30129_15_gram147_checked

private theorem box30129_15_gram154_run : box30129_15_gram136_right.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram136_right :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram136_right

private def box30129_15_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram136_right 0 0 2 8 (-176082766348873) false).map Grid.toRows)
private def box30129_15_gram154_left : Option (Grid 12) := box30129_15_gram154_leftRows.map Grid.ofRows
private theorem box30129_15_gram154_left_eq : splitChild? row30129Orientation.signs box30129_15_gram136_right 0 0 2 8 (-176082766348873) false = box30129_15_gram154_left := by decide +kernel

private def box30129_15_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram136_right 0 0 2 8 (-176082766348873) true).map Grid.toRows)
private def box30129_15_gram154_right : Option (Grid 12) := box30129_15_gram154_rightRows.map Grid.ofRows
private theorem box30129_15_gram154_right_eq : splitChild? row30129Orientation.signs box30129_15_gram136_right 0 0 2 8 (-176082766348873) true = box30129_15_gram154_right := by decide +kernel

private def box30129_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram154_left.bind (run row30129Orientation.signs 2 0x80548562))).map Grid.toRows)
private def box30129_15_gram155_run0 : Option (Grid 12) := box30129_15_gram155_run0Rows.map Grid.ofRows
private theorem box30129_15_gram155_run0_eq : (box30129_15_gram154_left.bind (run row30129Orientation.signs 2 0x80548562)) = box30129_15_gram155_run0 := by decide +kernel

private theorem box30129_15_gram155_run : box30129_15_gram154_left.bind (run row30129Orientation.signs 2 0x80548562) = box30129_15_gram155_run0 :=
  box30129_15_gram155_run0_eq

def box30129_15_gram155 : Tree 12 := .close 2 0x80548562
private theorem box30129_15_gram155_checked : box30129_15_gram155.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram154_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram155_run (by decide +kernel)

private def box30129_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram154_right.bind (run row30129Orientation.signs 4 0x6582865265828652))).map Grid.toRows)
private def box30129_15_gram156_run0 : Option (Grid 12) := box30129_15_gram156_run0Rows.map Grid.ofRows
private theorem box30129_15_gram156_run0_eq : (box30129_15_gram154_right.bind (run row30129Orientation.signs 4 0x6582865265828652)) = box30129_15_gram156_run0 := by decide +kernel

private theorem box30129_15_gram156_run : box30129_15_gram154_right.bind (run row30129Orientation.signs 4 0x6582865265828652) = box30129_15_gram156_run0 :=
  box30129_15_gram156_run0_eq

private def box30129_15_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram156_run0 0 0 5 8 (-58325896544593) false).map Grid.toRows)
private def box30129_15_gram156_left : Option (Grid 12) := box30129_15_gram156_leftRows.map Grid.ofRows
private theorem box30129_15_gram156_left_eq : splitChild? row30129Orientation.signs box30129_15_gram156_run0 0 0 5 8 (-58325896544593) false = box30129_15_gram156_left := by decide +kernel

private def box30129_15_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram156_run0 0 0 5 8 (-58325896544593) true).map Grid.toRows)
private def box30129_15_gram156_right : Option (Grid 12) := box30129_15_gram156_rightRows.map Grid.ofRows
private theorem box30129_15_gram156_right_eq : splitChild? row30129Orientation.signs box30129_15_gram156_run0 0 0 5 8 (-58325896544593) true = box30129_15_gram156_right := by decide +kernel

private def box30129_15_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram156_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_15_gram157_run0 : Option (Grid 12) := box30129_15_gram157_run0Rows.map Grid.ofRows
private theorem box30129_15_gram157_run0_eq : (box30129_15_gram156_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_15_gram157_run0 := by decide +kernel

private theorem box30129_15_gram157_run : box30129_15_gram156_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_15_gram157_run0 :=
  box30129_15_gram157_run0_eq

def box30129_15_gram157 : Tree 12 := .close 1 0x8054
private theorem box30129_15_gram157_checked : box30129_15_gram157.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram156_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram157_run (by decide +kernel)

private def box30129_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram156_right.bind (run row30129Orientation.signs 6 0x8054856265b886b565828652))).map Grid.toRows)
private def box30129_15_gram158_run0 : Option (Grid 12) := box30129_15_gram158_run0Rows.map Grid.ofRows
private theorem box30129_15_gram158_run0_eq : (box30129_15_gram156_right.bind (run row30129Orientation.signs 6 0x8054856265b886b565828652)) = box30129_15_gram158_run0 := by decide +kernel

private theorem box30129_15_gram158_run : box30129_15_gram156_right.bind (run row30129Orientation.signs 6 0x8054856265b886b565828652) = box30129_15_gram158_run0 :=
  box30129_15_gram158_run0_eq

def box30129_15_gram158 : Tree 12 := .close 6 0x8054856265b886b565828652
private theorem box30129_15_gram158_checked : box30129_15_gram158.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram156_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram158_run (by decide +kernel)

def box30129_15_gram156 : Tree 12 := .split 4 0x6582865265828652 5 8 (-58325896544593) box30129_15_gram157 box30129_15_gram158
private theorem box30129_15_gram156_checked : box30129_15_gram156.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram154_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram156_run box30129_15_gram156_left_eq box30129_15_gram156_right_eq box30129_15_gram157_checked box30129_15_gram158_checked

def box30129_15_gram154 : Tree 12 := .split 0 0x0 2 8 (-176082766348873) box30129_15_gram155 box30129_15_gram156
private theorem box30129_15_gram154_checked : box30129_15_gram154.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram136_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram154_run box30129_15_gram154_left_eq box30129_15_gram154_right_eq box30129_15_gram155_checked box30129_15_gram156_checked

def box30129_15_gram136 : Tree 12 := .split 0 0x0 4 5 (159047404308879) box30129_15_gram137 box30129_15_gram154
private theorem box30129_15_gram136_checked : box30129_15_gram136.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram134_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram136_run box30129_15_gram136_left_eq box30129_15_gram136_right_eq box30129_15_gram137_checked box30129_15_gram154_checked

def box30129_15_gram134 : Tree 12 := .split 0 0x0 5 8 (-87716135059858) box30129_15_gram135 box30129_15_gram136
theorem box30129_15_gram134_checked : box30129_15_gram134.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram133_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram134_run box30129_15_gram134_left_eq box30129_15_gram134_right_eq box30129_15_gram135_checked box30129_15_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
