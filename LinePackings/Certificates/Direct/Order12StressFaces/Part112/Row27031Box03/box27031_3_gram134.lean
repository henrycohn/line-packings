module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.Bounds

/-! # Gram checks for row 27031 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_3_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram133_left.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_3_gram134_run0 : Option (Grid 12) := box27031_3_gram134_run0Rows.map Grid.ofRows
private theorem box27031_3_gram134_run0_eq : (box27031_3_gram133_left.bind (run row27031Orientation.signs 1 0x7120)) = box27031_3_gram134_run0 := by decide +kernel

private theorem box27031_3_gram134_run : box27031_3_gram133_left.bind (run row27031Orientation.signs 1 0x7120) = box27031_3_gram134_run0 :=
  box27031_3_gram134_run0_eq

private def box27031_3_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram134_run0 0 0 4 7 (-111046945961444) false).map Grid.toRows)
private def box27031_3_gram134_left : Option (Grid 12) := box27031_3_gram134_leftRows.map Grid.ofRows
private theorem box27031_3_gram134_left_eq : splitChild? row27031Orientation.signs box27031_3_gram134_run0 0 0 4 7 (-111046945961444) false = box27031_3_gram134_left := by decide +kernel

private def box27031_3_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram134_run0 0 0 4 7 (-111046945961444) true).map Grid.toRows)
private def box27031_3_gram134_right : Option (Grid 12) := box27031_3_gram134_rightRows.map Grid.ofRows
private theorem box27031_3_gram134_right_eq : splitChild? row27031Orientation.signs box27031_3_gram134_run0 0 0 4 7 (-111046945961444) true = box27031_3_gram134_right := by decide +kernel

private def box27031_3_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram134_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_3_gram135_run0 : Option (Grid 12) := box27031_3_gram135_run0Rows.map Grid.ofRows
private theorem box27031_3_gram135_run0_eq : (box27031_3_gram134_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_3_gram135_run0 := by decide +kernel

private theorem box27031_3_gram135_run : box27031_3_gram134_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_3_gram135_run0 :=
  box27031_3_gram135_run0_eq

private def box27031_3_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram135_run0 0 0 0 10 (-62473175381809) false).map Grid.toRows)
private def box27031_3_gram135_left : Option (Grid 12) := box27031_3_gram135_leftRows.map Grid.ofRows
private theorem box27031_3_gram135_left_eq : splitChild? row27031Orientation.signs box27031_3_gram135_run0 0 0 0 10 (-62473175381809) false = box27031_3_gram135_left := by decide +kernel

private def box27031_3_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram135_run0 0 0 0 10 (-62473175381809) true).map Grid.toRows)
private def box27031_3_gram135_right : Option (Grid 12) := box27031_3_gram135_rightRows.map Grid.ofRows
private theorem box27031_3_gram135_right_eq : splitChild? row27031Orientation.signs box27031_3_gram135_run0 0 0 0 10 (-62473175381809) true = box27031_3_gram135_right := by decide +kernel

private theorem box27031_3_gram136_run : box27031_3_gram135_left.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram135_left :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram135_left

private def box27031_3_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram135_left 0 0 0 7 (63937605559042) false).map Grid.toRows)
private def box27031_3_gram136_left : Option (Grid 12) := box27031_3_gram136_leftRows.map Grid.ofRows
private theorem box27031_3_gram136_left_eq : splitChild? row27031Orientation.signs box27031_3_gram135_left 0 0 0 7 (63937605559042) false = box27031_3_gram136_left := by decide +kernel

private def box27031_3_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram135_left 0 0 0 7 (63937605559042) true).map Grid.toRows)
private def box27031_3_gram136_right : Option (Grid 12) := box27031_3_gram136_rightRows.map Grid.ofRows
private theorem box27031_3_gram136_right_eq : splitChild? row27031Orientation.signs box27031_3_gram135_left 0 0 0 7 (63937605559042) true = box27031_3_gram136_right := by decide +kernel

private def box27031_3_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram136_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_3_gram137_run0 : Option (Grid 12) := box27031_3_gram137_run0Rows.map Grid.ofRows
private theorem box27031_3_gram137_run0_eq : (box27031_3_gram136_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_3_gram137_run0 := by decide +kernel

private theorem box27031_3_gram137_run : box27031_3_gram136_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_3_gram137_run0 :=
  box27031_3_gram137_run0_eq

private def box27031_3_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram137_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram137_left : Option (Grid 12) := box27031_3_gram137_leftRows.map Grid.ofRows
private theorem box27031_3_gram137_left_eq : splitChild? row27031Orientation.signs box27031_3_gram137_run0 0 0 4 7 (-158156286363845) false = box27031_3_gram137_left := by decide +kernel

private def box27031_3_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram137_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram137_right : Option (Grid 12) := box27031_3_gram137_rightRows.map Grid.ofRows
private theorem box27031_3_gram137_right_eq : splitChild? row27031Orientation.signs box27031_3_gram137_run0 0 0 4 7 (-158156286363845) true = box27031_3_gram137_right := by decide +kernel

private def box27031_3_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram137_left.bind (run row27031Orientation.signs 4 0x90419174a4977194))).map Grid.toRows)
private def box27031_3_gram138_run0 : Option (Grid 12) := box27031_3_gram138_run0Rows.map Grid.ofRows
private theorem box27031_3_gram138_run0_eq : (box27031_3_gram137_left.bind (run row27031Orientation.signs 4 0x90419174a4977194)) = box27031_3_gram138_run0 := by decide +kernel

private theorem box27031_3_gram138_run : box27031_3_gram137_left.bind (run row27031Orientation.signs 4 0x90419174a4977194) = box27031_3_gram138_run0 :=
  box27031_3_gram138_run0_eq

private def box27031_3_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram138_run0 0 0 0 10 (-86271917279215) false).map Grid.toRows)
private def box27031_3_gram138_left : Option (Grid 12) := box27031_3_gram138_leftRows.map Grid.ofRows
private theorem box27031_3_gram138_left_eq : splitChild? row27031Orientation.signs box27031_3_gram138_run0 0 0 0 10 (-86271917279215) false = box27031_3_gram138_left := by decide +kernel

private def box27031_3_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram138_run0 0 0 0 10 (-86271917279215) true).map Grid.toRows)
private def box27031_3_gram138_right : Option (Grid 12) := box27031_3_gram138_rightRows.map Grid.ofRows
private theorem box27031_3_gram138_right_eq : splitChild? row27031Orientation.signs box27031_3_gram138_run0 0 0 0 10 (-86271917279215) true = box27031_3_gram138_right := by decide +kernel

private def box27031_3_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram138_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_3_gram139_run0 : Option (Grid 12) := box27031_3_gram139_run0Rows.map Grid.ofRows
private theorem box27031_3_gram139_run0_eq : (box27031_3_gram138_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_3_gram139_run0 := by decide +kernel

private theorem box27031_3_gram139_run : box27031_3_gram138_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_3_gram139_run0 :=
  box27031_3_gram139_run0_eq

private def box27031_3_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram139_run0 0 0 0 7 (40382935357842) false).map Grid.toRows)
private def box27031_3_gram139_left : Option (Grid 12) := box27031_3_gram139_leftRows.map Grid.ofRows
private theorem box27031_3_gram139_left_eq : splitChild? row27031Orientation.signs box27031_3_gram139_run0 0 0 0 7 (40382935357842) false = box27031_3_gram139_left := by decide +kernel

private def box27031_3_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram139_run0 0 0 0 7 (40382935357842) true).map Grid.toRows)
private def box27031_3_gram139_right : Option (Grid 12) := box27031_3_gram139_rightRows.map Grid.ofRows
private theorem box27031_3_gram139_right_eq : splitChild? row27031Orientation.signs box27031_3_gram139_run0 0 0 0 7 (40382935357842) true = box27031_3_gram139_right := by decide +kernel

private theorem box27031_3_gram140_run : box27031_3_gram139_left.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram139_left :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram139_left

private def box27031_3_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram139_left 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram140_left : Option (Grid 12) := box27031_3_gram140_leftRows.map Grid.ofRows
private theorem box27031_3_gram140_left_eq : splitChild? row27031Orientation.signs box27031_3_gram139_left 0 0 4 7 (-181710956565045) false = box27031_3_gram140_left := by decide +kernel

private def box27031_3_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram139_left 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram140_right : Option (Grid 12) := box27031_3_gram140_rightRows.map Grid.ofRows
private theorem box27031_3_gram140_right_eq : splitChild? row27031Orientation.signs box27031_3_gram139_left 0 0 4 7 (-181710956565045) true = box27031_3_gram140_right := by decide +kernel

private def box27031_3_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram140_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_3_gram141_run0 : Option (Grid 12) := box27031_3_gram141_run0Rows.map Grid.ofRows
private theorem box27031_3_gram141_run0_eq : (box27031_3_gram140_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_3_gram141_run0 := by decide +kernel

private theorem box27031_3_gram141_run : box27031_3_gram140_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_3_gram141_run0 :=
  box27031_3_gram141_run0_eq

def box27031_3_gram141 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_3_gram141_checked : box27031_3_gram141.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram140_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram141_run (by decide +kernel)

private def box27031_3_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram140_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_3_gram142_run0 : Option (Grid 12) := box27031_3_gram142_run0Rows.map Grid.ofRows
private theorem box27031_3_gram142_run0_eq : (box27031_3_gram140_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_3_gram142_run0 := by decide +kernel

private theorem box27031_3_gram142_run : box27031_3_gram140_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_3_gram142_run0 :=
  box27031_3_gram142_run0_eq

def box27031_3_gram142 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_3_gram142_checked : box27031_3_gram142.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram140_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram142_run (by decide +kernel)

def box27031_3_gram140 : Tree 12 := .split 0 0x0 4 7 (-181710956565045) box27031_3_gram141 box27031_3_gram142
private theorem box27031_3_gram140_checked : box27031_3_gram140.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram139_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram140_run box27031_3_gram140_left_eq box27031_3_gram140_right_eq box27031_3_gram141_checked box27031_3_gram142_checked

private theorem box27031_3_gram143_run : box27031_3_gram139_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram139_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram139_right

private def box27031_3_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram139_right 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram143_left : Option (Grid 12) := box27031_3_gram143_leftRows.map Grid.ofRows
private theorem box27031_3_gram143_left_eq : splitChild? row27031Orientation.signs box27031_3_gram139_right 0 0 4 7 (-181710956565045) false = box27031_3_gram143_left := by decide +kernel

private def box27031_3_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram139_right 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram143_right : Option (Grid 12) := box27031_3_gram143_rightRows.map Grid.ofRows
private theorem box27031_3_gram143_right_eq : splitChild? row27031Orientation.signs box27031_3_gram139_right 0 0 4 7 (-181710956565045) true = box27031_3_gram143_right := by decide +kernel

private def box27031_3_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram143_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_3_gram144_run0 : Option (Grid 12) := box27031_3_gram144_run0Rows.map Grid.ofRows
private theorem box27031_3_gram144_run0_eq : (box27031_3_gram143_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_3_gram144_run0 := by decide +kernel

private theorem box27031_3_gram144_run : box27031_3_gram143_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_3_gram144_run0 :=
  box27031_3_gram144_run0_eq

def box27031_3_gram144 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_3_gram144_checked : box27031_3_gram144.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram143_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram144_run (by decide +kernel)

private def box27031_3_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram143_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_3_gram145_run0 : Option (Grid 12) := box27031_3_gram145_run0Rows.map Grid.ofRows
private theorem box27031_3_gram145_run0_eq : (box27031_3_gram143_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_3_gram145_run0 := by decide +kernel

private theorem box27031_3_gram145_run : box27031_3_gram143_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_3_gram145_run0 :=
  box27031_3_gram145_run0_eq

def box27031_3_gram145 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_3_gram145_checked : box27031_3_gram145.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram143_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram145_run (by decide +kernel)

def box27031_3_gram143 : Tree 12 := .split 0 0x0 4 7 (-181710956565045) box27031_3_gram144 box27031_3_gram145
private theorem box27031_3_gram143_checked : box27031_3_gram143.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram139_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram143_run box27031_3_gram143_left_eq box27031_3_gram143_right_eq box27031_3_gram144_checked box27031_3_gram145_checked

def box27031_3_gram139 : Tree 12 := .split 1 0xa430 0 7 (40382935357842) box27031_3_gram140 box27031_3_gram143
private theorem box27031_3_gram139_checked : box27031_3_gram139.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram138_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram139_run box27031_3_gram139_left_eq box27031_3_gram139_right_eq box27031_3_gram140_checked box27031_3_gram143_checked

private def box27031_3_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram138_right.bind (run row27031Orientation.signs 2 0x90a7a430))).map Grid.toRows)
private def box27031_3_gram146_run0 : Option (Grid 12) := box27031_3_gram146_run0Rows.map Grid.ofRows
private theorem box27031_3_gram146_run0_eq : (box27031_3_gram138_right.bind (run row27031Orientation.signs 2 0x90a7a430)) = box27031_3_gram146_run0 := by decide +kernel

private theorem box27031_3_gram146_run : box27031_3_gram138_right.bind (run row27031Orientation.signs 2 0x90a7a430) = box27031_3_gram146_run0 :=
  box27031_3_gram146_run0_eq

private def box27031_3_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram146_run0 0 0 0 7 (40382935357842) false).map Grid.toRows)
private def box27031_3_gram146_left : Option (Grid 12) := box27031_3_gram146_leftRows.map Grid.ofRows
private theorem box27031_3_gram146_left_eq : splitChild? row27031Orientation.signs box27031_3_gram146_run0 0 0 0 7 (40382935357842) false = box27031_3_gram146_left := by decide +kernel

private def box27031_3_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram146_run0 0 0 0 7 (40382935357842) true).map Grid.toRows)
private def box27031_3_gram146_right : Option (Grid 12) := box27031_3_gram146_rightRows.map Grid.ofRows
private theorem box27031_3_gram146_right_eq : splitChild? row27031Orientation.signs box27031_3_gram146_run0 0 0 0 7 (40382935357842) true = box27031_3_gram146_right := by decide +kernel

private def box27031_3_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram146_left.bind (run row27031Orientation.signs 5 0xa094a974a07474a0a470))).map Grid.toRows)
private def box27031_3_gram147_run0 : Option (Grid 12) := box27031_3_gram147_run0Rows.map Grid.ofRows
private theorem box27031_3_gram147_run0_eq : (box27031_3_gram146_left.bind (run row27031Orientation.signs 5 0xa094a974a07474a0a470)) = box27031_3_gram147_run0 := by decide +kernel

private theorem box27031_3_gram147_run : box27031_3_gram146_left.bind (run row27031Orientation.signs 5 0xa094a974a07474a0a470) = box27031_3_gram147_run0 :=
  box27031_3_gram147_run0_eq

def box27031_3_gram147 : Tree 12 := .close 5 0xa094a974a07474a0a470
private theorem box27031_3_gram147_checked : box27031_3_gram147.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram146_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram147_run (by decide +kernel)

private def box27031_3_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram146_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470))).map Grid.toRows)
private def box27031_3_gram148_run0 : Option (Grid 12) := box27031_3_gram148_run0Rows.map Grid.ofRows
private theorem box27031_3_gram148_run0_eq : (box27031_3_gram146_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470)) = box27031_3_gram148_run0 := by decide +kernel

private theorem box27031_3_gram148_run : box27031_3_gram146_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470) = box27031_3_gram148_run0 :=
  box27031_3_gram148_run0_eq

def box27031_3_gram148 : Tree 12 := .close 5 0x109790a4a97474a0a470
private theorem box27031_3_gram148_checked : box27031_3_gram148.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram146_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram148_run (by decide +kernel)

def box27031_3_gram146 : Tree 12 := .split 2 0x90a7a430 0 7 (40382935357842) box27031_3_gram147 box27031_3_gram148
private theorem box27031_3_gram146_checked : box27031_3_gram146.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram138_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram146_run box27031_3_gram146_left_eq box27031_3_gram146_right_eq box27031_3_gram147_checked box27031_3_gram148_checked

def box27031_3_gram138 : Tree 12 := .split 4 0x90419174a4977194 0 10 (-86271917279215) box27031_3_gram139 box27031_3_gram146
private theorem box27031_3_gram138_checked : box27031_3_gram138.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram137_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram138_run box27031_3_gram138_left_eq box27031_3_gram138_right_eq box27031_3_gram139_checked box27031_3_gram146_checked

private theorem box27031_3_gram149_run : box27031_3_gram137_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram137_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram137_right

private def box27031_3_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram137_right 0 0 0 10 (-86271917279215) false).map Grid.toRows)
private def box27031_3_gram149_left : Option (Grid 12) := box27031_3_gram149_leftRows.map Grid.ofRows
private theorem box27031_3_gram149_left_eq : splitChild? row27031Orientation.signs box27031_3_gram137_right 0 0 0 10 (-86271917279215) false = box27031_3_gram149_left := by decide +kernel

private def box27031_3_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram137_right 0 0 0 10 (-86271917279215) true).map Grid.toRows)
private def box27031_3_gram149_right : Option (Grid 12) := box27031_3_gram149_rightRows.map Grid.ofRows
private theorem box27031_3_gram149_right_eq : splitChild? row27031Orientation.signs box27031_3_gram137_right 0 0 0 10 (-86271917279215) true = box27031_3_gram149_right := by decide +kernel

private def box27031_3_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram149_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_3_gram150_run0 : Option (Grid 12) := box27031_3_gram150_run0Rows.map Grid.ofRows
private theorem box27031_3_gram150_run0_eq : (box27031_3_gram149_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_3_gram150_run0 := by decide +kernel

private theorem box27031_3_gram150_run : box27031_3_gram149_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_3_gram150_run0 :=
  box27031_3_gram150_run0_eq

private def box27031_3_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram150_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram150_left : Option (Grid 12) := box27031_3_gram150_leftRows.map Grid.ofRows
private theorem box27031_3_gram150_left_eq : splitChild? row27031Orientation.signs box27031_3_gram150_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram150_left := by decide +kernel

private def box27031_3_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram150_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram150_right : Option (Grid 12) := box27031_3_gram150_rightRows.map Grid.ofRows
private theorem box27031_3_gram150_right_eq : splitChild? row27031Orientation.signs box27031_3_gram150_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram150_right := by decide +kernel

private def box27031_3_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram150_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_3_gram151_run0 : Option (Grid 12) := box27031_3_gram151_run0Rows.map Grid.ofRows
private theorem box27031_3_gram151_run0_eq : (box27031_3_gram150_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_3_gram151_run0 := by decide +kernel

private theorem box27031_3_gram151_run : box27031_3_gram150_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_3_gram151_run0 :=
  box27031_3_gram151_run0_eq

def box27031_3_gram151 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_3_gram151_checked : box27031_3_gram151.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram150_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram151_run (by decide +kernel)

private def box27031_3_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram150_right.bind (run row27031Orientation.signs 6 0x40a7a4717140713073417140))).map Grid.toRows)
private def box27031_3_gram152_run0 : Option (Grid 12) := box27031_3_gram152_run0Rows.map Grid.ofRows
private theorem box27031_3_gram152_run0_eq : (box27031_3_gram150_right.bind (run row27031Orientation.signs 6 0x40a7a4717140713073417140)) = box27031_3_gram152_run0 := by decide +kernel

private theorem box27031_3_gram152_run : box27031_3_gram150_right.bind (run row27031Orientation.signs 6 0x40a7a4717140713073417140) = box27031_3_gram152_run0 :=
  box27031_3_gram152_run0_eq

def box27031_3_gram152 : Tree 12 := .close 6 0x40a7a4717140713073417140
private theorem box27031_3_gram152_checked : box27031_3_gram152.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram150_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram152_run (by decide +kernel)

def box27031_3_gram150 : Tree 12 := .split 1 0xa130 4 7 (-134601616162645) box27031_3_gram151 box27031_3_gram152
private theorem box27031_3_gram150_checked : box27031_3_gram150.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram149_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram150_run box27031_3_gram150_left_eq box27031_3_gram150_right_eq box27031_3_gram151_checked box27031_3_gram152_checked

private def box27031_3_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram149_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_3_gram153_run0 : Option (Grid 12) := box27031_3_gram153_run0Rows.map Grid.ofRows
private theorem box27031_3_gram153_run0_eq : (box27031_3_gram149_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_3_gram153_run0 := by decide +kernel

private theorem box27031_3_gram153_run : box27031_3_gram149_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_3_gram153_run0 :=
  box27031_3_gram153_run0_eq

private def box27031_3_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram153_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram153_left : Option (Grid 12) := box27031_3_gram153_leftRows.map Grid.ofRows
private theorem box27031_3_gram153_left_eq : splitChild? row27031Orientation.signs box27031_3_gram153_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram153_left := by decide +kernel

private def box27031_3_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram153_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram153_right : Option (Grid 12) := box27031_3_gram153_rightRows.map Grid.ofRows
private theorem box27031_3_gram153_right_eq : splitChild? row27031Orientation.signs box27031_3_gram153_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram153_right := by decide +kernel

private def box27031_3_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram153_left.bind (run row27031Orientation.signs 2 0xa497a470))).map Grid.toRows)
private def box27031_3_gram154_run0 : Option (Grid 12) := box27031_3_gram154_run0Rows.map Grid.ofRows
private theorem box27031_3_gram154_run0_eq : (box27031_3_gram153_left.bind (run row27031Orientation.signs 2 0xa497a470)) = box27031_3_gram154_run0 := by decide +kernel

private theorem box27031_3_gram154_run : box27031_3_gram153_left.bind (run row27031Orientation.signs 2 0xa497a470) = box27031_3_gram154_run0 :=
  box27031_3_gram154_run0_eq

def box27031_3_gram154 : Tree 12 := .close 2 0xa497a470
private theorem box27031_3_gram154_checked : box27031_3_gram154.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram153_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram154_run (by decide +kernel)

private def box27031_3_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram153_right.bind (run row27031Orientation.signs 2 0xa074a470))).map Grid.toRows)
private def box27031_3_gram155_run0 : Option (Grid 12) := box27031_3_gram155_run0Rows.map Grid.ofRows
private theorem box27031_3_gram155_run0_eq : (box27031_3_gram153_right.bind (run row27031Orientation.signs 2 0xa074a470)) = box27031_3_gram155_run0 := by decide +kernel

private theorem box27031_3_gram155_run : box27031_3_gram153_right.bind (run row27031Orientation.signs 2 0xa074a470) = box27031_3_gram155_run0 :=
  box27031_3_gram155_run0_eq

def box27031_3_gram155 : Tree 12 := .close 2 0xa074a470
private theorem box27031_3_gram155_checked : box27031_3_gram155.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram153_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram155_run (by decide +kernel)

def box27031_3_gram153 : Tree 12 := .split 1 0xa430 4 7 (-134601616162645) box27031_3_gram154 box27031_3_gram155
private theorem box27031_3_gram153_checked : box27031_3_gram153.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram149_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram153_run box27031_3_gram153_left_eq box27031_3_gram153_right_eq box27031_3_gram154_checked box27031_3_gram155_checked

def box27031_3_gram149 : Tree 12 := .split 0 0x0 0 10 (-86271917279215) box27031_3_gram150 box27031_3_gram153
private theorem box27031_3_gram149_checked : box27031_3_gram149.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram137_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram149_run box27031_3_gram149_left_eq box27031_3_gram149_right_eq box27031_3_gram150_checked box27031_3_gram153_checked

def box27031_3_gram137 : Tree 12 := .split 1 0x7340 4 7 (-158156286363845) box27031_3_gram138 box27031_3_gram149
private theorem box27031_3_gram137_checked : box27031_3_gram137.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram136_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram137_run box27031_3_gram137_left_eq box27031_3_gram137_right_eq box27031_3_gram138_checked box27031_3_gram149_checked

private theorem box27031_3_gram156_run : box27031_3_gram136_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram136_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram136_right

private def box27031_3_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram136_right 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram156_left : Option (Grid 12) := box27031_3_gram156_leftRows.map Grid.ofRows
private theorem box27031_3_gram156_left_eq : splitChild? row27031Orientation.signs box27031_3_gram136_right 0 0 4 7 (-158156286363845) false = box27031_3_gram156_left := by decide +kernel

private def box27031_3_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram136_right 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram156_right : Option (Grid 12) := box27031_3_gram156_rightRows.map Grid.ofRows
private theorem box27031_3_gram156_right_eq : splitChild? row27031Orientation.signs box27031_3_gram136_right 0 0 4 7 (-158156286363845) true = box27031_3_gram156_right := by decide +kernel

private def box27031_3_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram156_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_3_gram157_run0 : Option (Grid 12) := box27031_3_gram157_run0Rows.map Grid.ofRows
private theorem box27031_3_gram157_run0_eq : (box27031_3_gram156_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_3_gram157_run0 := by decide +kernel

private theorem box27031_3_gram157_run : box27031_3_gram156_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_3_gram157_run0 :=
  box27031_3_gram157_run0_eq

private def box27031_3_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram157_run0 0 0 0 10 (-86271917279215) false).map Grid.toRows)
private def box27031_3_gram157_left : Option (Grid 12) := box27031_3_gram157_leftRows.map Grid.ofRows
private theorem box27031_3_gram157_left_eq : splitChild? row27031Orientation.signs box27031_3_gram157_run0 0 0 0 10 (-86271917279215) false = box27031_3_gram157_left := by decide +kernel

private def box27031_3_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram157_run0 0 0 0 10 (-86271917279215) true).map Grid.toRows)
private def box27031_3_gram157_right : Option (Grid 12) := box27031_3_gram157_rightRows.map Grid.ofRows
private theorem box27031_3_gram157_right_eq : splitChild? row27031Orientation.signs box27031_3_gram157_run0 0 0 0 10 (-86271917279215) true = box27031_3_gram157_right := by decide +kernel

private def box27031_3_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram157_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_3_gram158_run0 : Option (Grid 12) := box27031_3_gram158_run0Rows.map Grid.ofRows
private theorem box27031_3_gram158_run0_eq : (box27031_3_gram157_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_3_gram158_run0 := by decide +kernel

private theorem box27031_3_gram158_run : box27031_3_gram157_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_3_gram158_run0 :=
  box27031_3_gram158_run0_eq

private def box27031_3_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram158_run0 0 0 0 7 (87492275760242) false).map Grid.toRows)
private def box27031_3_gram158_left : Option (Grid 12) := box27031_3_gram158_leftRows.map Grid.ofRows
private theorem box27031_3_gram158_left_eq : splitChild? row27031Orientation.signs box27031_3_gram158_run0 0 0 0 7 (87492275760242) false = box27031_3_gram158_left := by decide +kernel

private def box27031_3_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram158_run0 0 0 0 7 (87492275760242) true).map Grid.toRows)
private def box27031_3_gram158_right : Option (Grid 12) := box27031_3_gram158_rightRows.map Grid.ofRows
private theorem box27031_3_gram158_right_eq : splitChild? row27031Orientation.signs box27031_3_gram158_run0 0 0 0 7 (87492275760242) true = box27031_3_gram158_right := by decide +kernel

private theorem box27031_3_gram159_run : box27031_3_gram158_left.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram158_left :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram158_left

private def box27031_3_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram158_left 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram159_left : Option (Grid 12) := box27031_3_gram159_leftRows.map Grid.ofRows
private theorem box27031_3_gram159_left_eq : splitChild? row27031Orientation.signs box27031_3_gram158_left 0 0 4 7 (-181710956565045) false = box27031_3_gram159_left := by decide +kernel

private def box27031_3_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram158_left 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram159_right : Option (Grid 12) := box27031_3_gram159_rightRows.map Grid.ofRows
private theorem box27031_3_gram159_right_eq : splitChild? row27031Orientation.signs box27031_3_gram158_left 0 0 4 7 (-181710956565045) true = box27031_3_gram159_right := by decide +kernel

private def box27031_3_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram159_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_3_gram160_run0 : Option (Grid 12) := box27031_3_gram160_run0Rows.map Grid.ofRows
private theorem box27031_3_gram160_run0_eq : (box27031_3_gram159_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_3_gram160_run0 := by decide +kernel

private theorem box27031_3_gram160_run : box27031_3_gram159_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_3_gram160_run0 :=
  box27031_3_gram160_run0_eq

def box27031_3_gram160 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_3_gram160_checked : box27031_3_gram160.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram159_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram160_run (by decide +kernel)

private def box27031_3_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram159_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_3_gram161_run0 : Option (Grid 12) := box27031_3_gram161_run0Rows.map Grid.ofRows
private theorem box27031_3_gram161_run0_eq : (box27031_3_gram159_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_3_gram161_run0 := by decide +kernel

private theorem box27031_3_gram161_run : box27031_3_gram159_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_3_gram161_run0 :=
  box27031_3_gram161_run0_eq

def box27031_3_gram161 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_3_gram161_checked : box27031_3_gram161.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram159_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram161_run (by decide +kernel)

def box27031_3_gram159 : Tree 12 := .split 0 0x0 4 7 (-181710956565045) box27031_3_gram160 box27031_3_gram161
private theorem box27031_3_gram159_checked : box27031_3_gram159.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram158_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram159_run box27031_3_gram159_left_eq box27031_3_gram159_right_eq box27031_3_gram160_checked box27031_3_gram161_checked

private def box27031_3_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram158_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_3_gram162_run0 : Option (Grid 12) := box27031_3_gram162_run0Rows.map Grid.ofRows
private theorem box27031_3_gram162_run0_eq : (box27031_3_gram158_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_3_gram162_run0 := by decide +kernel

private theorem box27031_3_gram162_run : box27031_3_gram158_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_3_gram162_run0 :=
  box27031_3_gram162_run0_eq

private def box27031_3_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram162_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram162_left : Option (Grid 12) := box27031_3_gram162_leftRows.map Grid.ofRows
private theorem box27031_3_gram162_left_eq : splitChild? row27031Orientation.signs box27031_3_gram162_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram162_left := by decide +kernel

private def box27031_3_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram162_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram162_right : Option (Grid 12) := box27031_3_gram162_rightRows.map Grid.ofRows
private theorem box27031_3_gram162_right_eq : splitChild? row27031Orientation.signs box27031_3_gram162_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram162_right := by decide +kernel

private def box27031_3_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram162_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194))).map Grid.toRows)
private def box27031_3_gram163_run0 : Option (Grid 12) := box27031_3_gram163_run0Rows.map Grid.ofRows
private theorem box27031_3_gram163_run0_eq : (box27031_3_gram162_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194)) = box27031_3_gram163_run0 := by decide +kernel

private theorem box27031_3_gram163_run : box27031_3_gram162_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194) = box27031_3_gram163_run0 :=
  box27031_3_gram163_run0_eq

def box27031_3_gram163 : Tree 12 := .close 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194
private theorem box27031_3_gram163_checked : box27031_3_gram163.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram162_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram163_run (by decide +kernel)

private def box27031_3_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram162_right.bind (run row27031Orientation.signs 10 0xa94292a1a97142a0a470a2709174a074a4717140))).map Grid.toRows)
private def box27031_3_gram164_run0 : Option (Grid 12) := box27031_3_gram164_run0Rows.map Grid.ofRows
private theorem box27031_3_gram164_run0_eq : (box27031_3_gram162_right.bind (run row27031Orientation.signs 10 0xa94292a1a97142a0a470a2709174a074a4717140)) = box27031_3_gram164_run0 := by decide +kernel

private theorem box27031_3_gram164_run : box27031_3_gram162_right.bind (run row27031Orientation.signs 10 0xa94292a1a97142a0a470a2709174a074a4717140) = box27031_3_gram164_run0 :=
  box27031_3_gram164_run0_eq

def box27031_3_gram164 : Tree 12 := .close 10 0xa94292a1a97142a0a470a2709174a074a4717140
private theorem box27031_3_gram164_checked : box27031_3_gram164.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram162_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram164_run (by decide +kernel)

def box27031_3_gram162 : Tree 12 := .split 1 0xa270 4 7 (-181710956565045) box27031_3_gram163 box27031_3_gram164
private theorem box27031_3_gram162_checked : box27031_3_gram162.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram158_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram162_run box27031_3_gram162_left_eq box27031_3_gram162_right_eq box27031_3_gram163_checked box27031_3_gram164_checked

def box27031_3_gram158 : Tree 12 := .split 1 0xa130 0 7 (87492275760242) box27031_3_gram159 box27031_3_gram162
private theorem box27031_3_gram158_checked : box27031_3_gram158.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram157_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram158_run box27031_3_gram158_left_eq box27031_3_gram158_right_eq box27031_3_gram159_checked box27031_3_gram162_checked

private def box27031_3_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram157_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_3_gram165_run0 : Option (Grid 12) := box27031_3_gram165_run0Rows.map Grid.ofRows
private theorem box27031_3_gram165_run0_eq : (box27031_3_gram157_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_3_gram165_run0 := by decide +kernel

private theorem box27031_3_gram165_run : box27031_3_gram157_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_3_gram165_run0 :=
  box27031_3_gram165_run0_eq

private def box27031_3_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram165_run0 0 0 0 7 (87492275760242) false).map Grid.toRows)
private def box27031_3_gram165_left : Option (Grid 12) := box27031_3_gram165_leftRows.map Grid.ofRows
private theorem box27031_3_gram165_left_eq : splitChild? row27031Orientation.signs box27031_3_gram165_run0 0 0 0 7 (87492275760242) false = box27031_3_gram165_left := by decide +kernel

private def box27031_3_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram165_run0 0 0 0 7 (87492275760242) true).map Grid.toRows)
private def box27031_3_gram165_right : Option (Grid 12) := box27031_3_gram165_rightRows.map Grid.ofRows
private theorem box27031_3_gram165_right_eq : splitChild? row27031Orientation.signs box27031_3_gram165_run0 0 0 0 7 (87492275760242) true = box27031_3_gram165_right := by decide +kernel

private def box27031_3_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram165_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_3_gram166_run0 : Option (Grid 12) := box27031_3_gram166_run0Rows.map Grid.ofRows
private theorem box27031_3_gram166_run0_eq : (box27031_3_gram165_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_3_gram166_run0 := by decide +kernel

private theorem box27031_3_gram166_run : box27031_3_gram165_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_3_gram166_run0 :=
  box27031_3_gram166_run0_eq

private def box27031_3_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram166_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram166_left : Option (Grid 12) := box27031_3_gram166_leftRows.map Grid.ofRows
private theorem box27031_3_gram166_left_eq : splitChild? row27031Orientation.signs box27031_3_gram166_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram166_left := by decide +kernel

private def box27031_3_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram166_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram166_right : Option (Grid 12) := box27031_3_gram166_rightRows.map Grid.ofRows
private theorem box27031_3_gram166_right_eq : splitChild? row27031Orientation.signs box27031_3_gram166_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram166_right := by decide +kernel

private def box27031_3_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram166_left.bind (run row27031Orientation.signs 4 0x109790a4a974a470))).map Grid.toRows)
private def box27031_3_gram167_run0 : Option (Grid 12) := box27031_3_gram167_run0Rows.map Grid.ofRows
private theorem box27031_3_gram167_run0_eq : (box27031_3_gram166_left.bind (run row27031Orientation.signs 4 0x109790a4a974a470)) = box27031_3_gram167_run0 := by decide +kernel

private theorem box27031_3_gram167_run : box27031_3_gram166_left.bind (run row27031Orientation.signs 4 0x109790a4a974a470) = box27031_3_gram167_run0 :=
  box27031_3_gram167_run0_eq

def box27031_3_gram167 : Tree 12 := .close 4 0x109790a4a974a470
private theorem box27031_3_gram167_checked : box27031_3_gram167.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram166_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram167_run (by decide +kernel)

private def box27031_3_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram166_right.bind (run row27031Orientation.signs 1 0xa470))).map Grid.toRows)
private def box27031_3_gram168_run0 : Option (Grid 12) := box27031_3_gram168_run0Rows.map Grid.ofRows
private theorem box27031_3_gram168_run0_eq : (box27031_3_gram166_right.bind (run row27031Orientation.signs 1 0xa470)) = box27031_3_gram168_run0 := by decide +kernel

private theorem box27031_3_gram168_run : box27031_3_gram166_right.bind (run row27031Orientation.signs 1 0xa470) = box27031_3_gram168_run0 :=
  box27031_3_gram168_run0_eq

def box27031_3_gram168 : Tree 12 := .close 1 0xa470
private theorem box27031_3_gram168_checked : box27031_3_gram168.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram166_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram168_run (by decide +kernel)

def box27031_3_gram166 : Tree 12 := .split 1 0x90a7 4 7 (-181710956565045) box27031_3_gram167 box27031_3_gram168
private theorem box27031_3_gram166_checked : box27031_3_gram166.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram165_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram166_run box27031_3_gram166_left_eq box27031_3_gram166_right_eq box27031_3_gram167_checked box27031_3_gram168_checked

private def box27031_3_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram165_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_3_gram169_run0 : Option (Grid 12) := box27031_3_gram169_run0Rows.map Grid.ofRows
private theorem box27031_3_gram169_run0_eq : (box27031_3_gram165_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_3_gram169_run0 := by decide +kernel

private theorem box27031_3_gram169_run : box27031_3_gram165_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_3_gram169_run0 :=
  box27031_3_gram169_run0_eq

private def box27031_3_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram169_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram169_left : Option (Grid 12) := box27031_3_gram169_leftRows.map Grid.ofRows
private theorem box27031_3_gram169_left_eq : splitChild? row27031Orientation.signs box27031_3_gram169_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram169_left := by decide +kernel

private def box27031_3_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram169_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram169_right : Option (Grid 12) := box27031_3_gram169_rightRows.map Grid.ofRows
private theorem box27031_3_gram169_right_eq : splitChild? row27031Orientation.signs box27031_3_gram169_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram169_right := by decide +kernel

private def box27031_3_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram169_left.bind (run row27031Orientation.signs 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194))).map Grid.toRows)
private def box27031_3_gram170_run0 : Option (Grid 12) := box27031_3_gram170_run0Rows.map Grid.ofRows
private theorem box27031_3_gram170_run0_eq : (box27031_3_gram169_left.bind (run row27031Orientation.signs 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194)) = box27031_3_gram170_run0 := by decide +kernel

private theorem box27031_3_gram170_run : box27031_3_gram169_left.bind (run row27031Orientation.signs 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194) = box27031_3_gram170_run0 :=
  box27031_3_gram170_run0_eq

def box27031_3_gram170 : Tree 12 := .close 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194
private theorem box27031_3_gram170_checked : box27031_3_gram170.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram169_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram170_run (by decide +kernel)

private def box27031_3_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram169_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470))).map Grid.toRows)
private def box27031_3_gram171_run0 : Option (Grid 12) := box27031_3_gram171_run0Rows.map Grid.ofRows
private theorem box27031_3_gram171_run0_eq : (box27031_3_gram169_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470)) = box27031_3_gram171_run0 := by decide +kernel

private theorem box27031_3_gram171_run : box27031_3_gram169_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470) = box27031_3_gram171_run0 :=
  box27031_3_gram171_run0_eq

def box27031_3_gram171 : Tree 12 := .close 4 0xa974a94242a0a470
private theorem box27031_3_gram171_checked : box27031_3_gram171.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram169_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram171_run (by decide +kernel)

def box27031_3_gram169 : Tree 12 := .split 1 0xa270 4 7 (-181710956565045) box27031_3_gram170 box27031_3_gram171
private theorem box27031_3_gram169_checked : box27031_3_gram169.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram165_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram169_run box27031_3_gram169_left_eq box27031_3_gram169_right_eq box27031_3_gram170_checked box27031_3_gram171_checked

def box27031_3_gram165 : Tree 12 := .split 1 0xa430 0 7 (87492275760242) box27031_3_gram166 box27031_3_gram169
private theorem box27031_3_gram165_checked : box27031_3_gram165.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram157_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram165_run box27031_3_gram165_left_eq box27031_3_gram165_right_eq box27031_3_gram166_checked box27031_3_gram169_checked

def box27031_3_gram157 : Tree 12 := .split 2 0xa4977194 0 10 (-86271917279215) box27031_3_gram158 box27031_3_gram165
private theorem box27031_3_gram157_checked : box27031_3_gram157.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram156_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram157_run box27031_3_gram157_left_eq box27031_3_gram157_right_eq box27031_3_gram158_checked box27031_3_gram165_checked

private theorem box27031_3_gram172_run : box27031_3_gram156_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram156_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram156_right

private def box27031_3_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram156_right 0 0 0 10 (-86271917279215) false).map Grid.toRows)
private def box27031_3_gram172_left : Option (Grid 12) := box27031_3_gram172_leftRows.map Grid.ofRows
private theorem box27031_3_gram172_left_eq : splitChild? row27031Orientation.signs box27031_3_gram156_right 0 0 0 10 (-86271917279215) false = box27031_3_gram172_left := by decide +kernel

private def box27031_3_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram156_right 0 0 0 10 (-86271917279215) true).map Grid.toRows)
private def box27031_3_gram172_right : Option (Grid 12) := box27031_3_gram172_rightRows.map Grid.ofRows
private theorem box27031_3_gram172_right_eq : splitChild? row27031Orientation.signs box27031_3_gram156_right 0 0 0 10 (-86271917279215) true = box27031_3_gram172_right := by decide +kernel

private def box27031_3_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram172_left.bind (run row27031Orientation.signs 5 0x213032a0a270a130a310))).map Grid.toRows)
private def box27031_3_gram173_run0 : Option (Grid 12) := box27031_3_gram173_run0Rows.map Grid.ofRows
private theorem box27031_3_gram173_run0_eq : (box27031_3_gram172_left.bind (run row27031Orientation.signs 5 0x213032a0a270a130a310)) = box27031_3_gram173_run0 := by decide +kernel

private theorem box27031_3_gram173_run : box27031_3_gram172_left.bind (run row27031Orientation.signs 5 0x213032a0a270a130a310) = box27031_3_gram173_run0 :=
  box27031_3_gram173_run0_eq

private def box27031_3_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram173_run0 0 0 0 7 (87492275760242) false).map Grid.toRows)
private def box27031_3_gram173_left : Option (Grid 12) := box27031_3_gram173_leftRows.map Grid.ofRows
private theorem box27031_3_gram173_left_eq : splitChild? row27031Orientation.signs box27031_3_gram173_run0 0 0 0 7 (87492275760242) false = box27031_3_gram173_left := by decide +kernel

private def box27031_3_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram173_run0 0 0 0 7 (87492275760242) true).map Grid.toRows)
private def box27031_3_gram173_right : Option (Grid 12) := box27031_3_gram173_rightRows.map Grid.ofRows
private theorem box27031_3_gram173_right_eq : splitChild? row27031Orientation.signs box27031_3_gram173_run0 0 0 0 7 (87492275760242) true = box27031_3_gram173_right := by decide +kernel

private def box27031_3_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram173_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270))).map Grid.toRows)
private def box27031_3_gram174_run0 : Option (Grid 12) := box27031_3_gram174_run0Rows.map Grid.ofRows
private theorem box27031_3_gram174_run0_eq : (box27031_3_gram173_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270)) = box27031_3_gram174_run0 := by decide +kernel

private theorem box27031_3_gram174_run : box27031_3_gram173_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270) = box27031_3_gram174_run0 :=
  box27031_3_gram174_run0_eq

private def box27031_3_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram174_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram174_left : Option (Grid 12) := box27031_3_gram174_leftRows.map Grid.ofRows
private theorem box27031_3_gram174_left_eq : splitChild? row27031Orientation.signs box27031_3_gram174_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram174_left := by decide +kernel

private def box27031_3_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram174_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram174_right : Option (Grid 12) := box27031_3_gram174_rightRows.map Grid.ofRows
private theorem box27031_3_gram174_right_eq : splitChild? row27031Orientation.signs box27031_3_gram174_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram174_right := by decide +kernel

private def box27031_3_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram174_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270))).map Grid.toRows)
private def box27031_3_gram175_run0 : Option (Grid 12) := box27031_3_gram175_run0Rows.map Grid.ofRows
private theorem box27031_3_gram175_run0_eq : (box27031_3_gram174_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270)) = box27031_3_gram175_run0 := by decide +kernel

private theorem box27031_3_gram175_run : box27031_3_gram174_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270) = box27031_3_gram175_run0 :=
  box27031_3_gram175_run0_eq

def box27031_3_gram175 : Tree 12 := .close 4 0x742042a7a4974270
private theorem box27031_3_gram175_checked : box27031_3_gram175.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram174_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram175_run (by decide +kernel)

private def box27031_3_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram174_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_3_gram176_run0 : Option (Grid 12) := box27031_3_gram176_run0Rows.map Grid.ofRows
private theorem box27031_3_gram176_run0_eq : (box27031_3_gram174_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_3_gram176_run0 := by decide +kernel

private theorem box27031_3_gram176_run : box27031_3_gram174_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_3_gram176_run0 :=
  box27031_3_gram176_run0_eq

def box27031_3_gram176 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_3_gram176_checked : box27031_3_gram176.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram174_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram176_run (by decide +kernel)

def box27031_3_gram174 : Tree 12 := .split 5 0x42a0423132a0a2704270 4 7 (-134601616162645) box27031_3_gram175 box27031_3_gram176
private theorem box27031_3_gram174_checked : box27031_3_gram174.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram173_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram174_run box27031_3_gram174_left_eq box27031_3_gram174_right_eq box27031_3_gram175_checked box27031_3_gram176_checked

private def box27031_3_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram173_right.bind (run row27031Orientation.signs 3 0x713073407320))).map Grid.toRows)
private def box27031_3_gram177_run0 : Option (Grid 12) := box27031_3_gram177_run0Rows.map Grid.ofRows
private theorem box27031_3_gram177_run0_eq : (box27031_3_gram173_right.bind (run row27031Orientation.signs 3 0x713073407320)) = box27031_3_gram177_run0 := by decide +kernel

private theorem box27031_3_gram177_run : box27031_3_gram173_right.bind (run row27031Orientation.signs 3 0x713073407320) = box27031_3_gram177_run0 :=
  box27031_3_gram177_run0_eq

private def box27031_3_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram177_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram177_left : Option (Grid 12) := box27031_3_gram177_leftRows.map Grid.ofRows
private theorem box27031_3_gram177_left_eq : splitChild? row27031Orientation.signs box27031_3_gram177_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram177_left := by decide +kernel

private def box27031_3_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram177_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram177_right : Option (Grid 12) := box27031_3_gram177_rightRows.map Grid.ofRows
private theorem box27031_3_gram177_right_eq : splitChild? row27031Orientation.signs box27031_3_gram177_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram177_right := by decide +kernel

private def box27031_3_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram177_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194))).map Grid.toRows)
private def box27031_3_gram178_run0 : Option (Grid 12) := box27031_3_gram178_run0Rows.map Grid.ofRows
private theorem box27031_3_gram178_run0_eq : (box27031_3_gram177_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194)) = box27031_3_gram178_run0 := by decide +kernel

private theorem box27031_3_gram178_run : box27031_3_gram177_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194) = box27031_3_gram178_run0 :=
  box27031_3_gram178_run0_eq

def box27031_3_gram178 : Tree 12 := .close 5 0xa074a4717140a4977194
private theorem box27031_3_gram178_checked : box27031_3_gram178.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram177_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram178_run (by decide +kernel)

private def box27031_3_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram177_right.bind (run row27031Orientation.signs 3 0xa074a4717140))).map Grid.toRows)
private def box27031_3_gram179_run0 : Option (Grid 12) := box27031_3_gram179_run0Rows.map Grid.ofRows
private theorem box27031_3_gram179_run0_eq : (box27031_3_gram177_right.bind (run row27031Orientation.signs 3 0xa074a4717140)) = box27031_3_gram179_run0 := by decide +kernel

private theorem box27031_3_gram179_run : box27031_3_gram177_right.bind (run row27031Orientation.signs 3 0xa074a4717140) = box27031_3_gram179_run0 :=
  box27031_3_gram179_run0_eq

def box27031_3_gram179 : Tree 12 := .close 3 0xa074a4717140
private theorem box27031_3_gram179_checked : box27031_3_gram179.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram177_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram179_run (by decide +kernel)

def box27031_3_gram177 : Tree 12 := .split 3 0x713073407320 4 7 (-134601616162645) box27031_3_gram178 box27031_3_gram179
private theorem box27031_3_gram177_checked : box27031_3_gram177.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram173_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram177_run box27031_3_gram177_left_eq box27031_3_gram177_right_eq box27031_3_gram178_checked box27031_3_gram179_checked

def box27031_3_gram173 : Tree 12 := .split 5 0x213032a0a270a130a310 0 7 (87492275760242) box27031_3_gram174 box27031_3_gram177
private theorem box27031_3_gram173_checked : box27031_3_gram173.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram172_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram173_run box27031_3_gram173_left_eq box27031_3_gram173_right_eq box27031_3_gram174_checked box27031_3_gram177_checked

private def box27031_3_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram172_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_3_gram180_run0 : Option (Grid 12) := box27031_3_gram180_run0Rows.map Grid.ofRows
private theorem box27031_3_gram180_run0_eq : (box27031_3_gram172_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_3_gram180_run0 := by decide +kernel

private theorem box27031_3_gram180_run : box27031_3_gram172_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_3_gram180_run0 :=
  box27031_3_gram180_run0_eq

private def box27031_3_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram180_run0 0 0 0 7 (87492275760242) false).map Grid.toRows)
private def box27031_3_gram180_left : Option (Grid 12) := box27031_3_gram180_leftRows.map Grid.ofRows
private theorem box27031_3_gram180_left_eq : splitChild? row27031Orientation.signs box27031_3_gram180_run0 0 0 0 7 (87492275760242) false = box27031_3_gram180_left := by decide +kernel

private def box27031_3_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram180_run0 0 0 0 7 (87492275760242) true).map Grid.toRows)
private def box27031_3_gram180_right : Option (Grid 12) := box27031_3_gram180_rightRows.map Grid.ofRows
private theorem box27031_3_gram180_right_eq : splitChild? row27031Orientation.signs box27031_3_gram180_run0 0 0 0 7 (87492275760242) true = box27031_3_gram180_right := by decide +kernel

private def box27031_3_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram180_left.bind (run row27031Orientation.signs 4 0x40a7a49774a0a470))).map Grid.toRows)
private def box27031_3_gram181_run0 : Option (Grid 12) := box27031_3_gram181_run0Rows.map Grid.ofRows
private theorem box27031_3_gram181_run0_eq : (box27031_3_gram180_left.bind (run row27031Orientation.signs 4 0x40a7a49774a0a470)) = box27031_3_gram181_run0 := by decide +kernel

private theorem box27031_3_gram181_run : box27031_3_gram180_left.bind (run row27031Orientation.signs 4 0x40a7a49774a0a470) = box27031_3_gram181_run0 :=
  box27031_3_gram181_run0_eq

def box27031_3_gram181 : Tree 12 := .close 4 0x40a7a49774a0a470
private theorem box27031_3_gram181_checked : box27031_3_gram181.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram180_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram181_run (by decide +kernel)

private def box27031_3_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram180_right.bind (run row27031Orientation.signs 5 0x713090a7a27073407320))).map Grid.toRows)
private def box27031_3_gram182_run0 : Option (Grid 12) := box27031_3_gram182_run0Rows.map Grid.ofRows
private theorem box27031_3_gram182_run0_eq : (box27031_3_gram180_right.bind (run row27031Orientation.signs 5 0x713090a7a27073407320)) = box27031_3_gram182_run0 := by decide +kernel

private theorem box27031_3_gram182_run : box27031_3_gram180_right.bind (run row27031Orientation.signs 5 0x713090a7a27073407320) = box27031_3_gram182_run0 :=
  box27031_3_gram182_run0_eq

private def box27031_3_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram182_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram182_left : Option (Grid 12) := box27031_3_gram182_leftRows.map Grid.ofRows
private theorem box27031_3_gram182_left_eq : splitChild? row27031Orientation.signs box27031_3_gram182_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram182_left := by decide +kernel

private def box27031_3_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram182_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram182_right : Option (Grid 12) := box27031_3_gram182_rightRows.map Grid.ofRows
private theorem box27031_3_gram182_right_eq : splitChild? row27031Orientation.signs box27031_3_gram182_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram182_right := by decide +kernel

private def box27031_3_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram182_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_3_gram183_run0 : Option (Grid 12) := box27031_3_gram183_run0Rows.map Grid.ofRows
private theorem box27031_3_gram183_run0_eq : (box27031_3_gram182_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_3_gram183_run0 := by decide +kernel

private theorem box27031_3_gram183_run : box27031_3_gram182_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_3_gram183_run0 :=
  box27031_3_gram183_run0_eq

def box27031_3_gram183 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_3_gram183_checked : box27031_3_gram183.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram182_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram183_run (by decide +kernel)

private def box27031_3_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram182_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140))).map Grid.toRows)
private def box27031_3_gram184_run0 : Option (Grid 12) := box27031_3_gram184_run0Rows.map Grid.ofRows
private theorem box27031_3_gram184_run0_eq : (box27031_3_gram182_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140)) = box27031_3_gram184_run0 := by decide +kernel

private theorem box27031_3_gram184_run : box27031_3_gram182_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140) = box27031_3_gram184_run0 :=
  box27031_3_gram184_run0_eq

def box27031_3_gram184 : Tree 12 := .close 6 0x10949174907474a0a4707140
private theorem box27031_3_gram184_checked : box27031_3_gram184.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram182_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram184_run (by decide +kernel)

def box27031_3_gram182 : Tree 12 := .split 5 0x713090a7a27073407320 4 7 (-134601616162645) box27031_3_gram183 box27031_3_gram184
private theorem box27031_3_gram182_checked : box27031_3_gram182.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram180_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram182_run box27031_3_gram182_left_eq box27031_3_gram182_right_eq box27031_3_gram183_checked box27031_3_gram184_checked

def box27031_3_gram180 : Tree 12 := .split 1 0xa430 0 7 (87492275760242) box27031_3_gram181 box27031_3_gram182
private theorem box27031_3_gram180_checked : box27031_3_gram180.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram172_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram180_run box27031_3_gram180_left_eq box27031_3_gram180_right_eq box27031_3_gram181_checked box27031_3_gram182_checked

def box27031_3_gram172 : Tree 12 := .split 0 0x0 0 10 (-86271917279215) box27031_3_gram173 box27031_3_gram180
private theorem box27031_3_gram172_checked : box27031_3_gram172.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram156_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram172_run box27031_3_gram172_left_eq box27031_3_gram172_right_eq box27031_3_gram173_checked box27031_3_gram180_checked

def box27031_3_gram156 : Tree 12 := .split 0 0x0 4 7 (-158156286363845) box27031_3_gram157 box27031_3_gram172
private theorem box27031_3_gram156_checked : box27031_3_gram156.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram136_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram156_run box27031_3_gram156_left_eq box27031_3_gram156_right_eq box27031_3_gram157_checked box27031_3_gram172_checked

def box27031_3_gram136 : Tree 12 := .split 0 0x0 0 7 (63937605559042) box27031_3_gram137 box27031_3_gram156
private theorem box27031_3_gram136_checked : box27031_3_gram136.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram135_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram136_run box27031_3_gram136_left_eq box27031_3_gram136_right_eq box27031_3_gram137_checked box27031_3_gram156_checked

private def box27031_3_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram135_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_3_gram185_run0 : Option (Grid 12) := box27031_3_gram185_run0Rows.map Grid.ofRows
private theorem box27031_3_gram185_run0_eq : (box27031_3_gram135_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_3_gram185_run0 := by decide +kernel

private theorem box27031_3_gram185_run : box27031_3_gram135_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_3_gram185_run0 :=
  box27031_3_gram185_run0_eq

private def box27031_3_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram185_run0 0 0 0 7 (63937605559042) false).map Grid.toRows)
private def box27031_3_gram185_left : Option (Grid 12) := box27031_3_gram185_leftRows.map Grid.ofRows
private theorem box27031_3_gram185_left_eq : splitChild? row27031Orientation.signs box27031_3_gram185_run0 0 0 0 7 (63937605559042) false = box27031_3_gram185_left := by decide +kernel

private def box27031_3_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram185_run0 0 0 0 7 (63937605559042) true).map Grid.toRows)
private def box27031_3_gram185_right : Option (Grid 12) := box27031_3_gram185_rightRows.map Grid.ofRows
private theorem box27031_3_gram185_right_eq : splitChild? row27031Orientation.signs box27031_3_gram185_run0 0 0 0 7 (63937605559042) true = box27031_3_gram185_right := by decide +kernel

private def box27031_3_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram185_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_3_gram186_run0 : Option (Grid 12) := box27031_3_gram186_run0Rows.map Grid.ofRows
private theorem box27031_3_gram186_run0_eq : (box27031_3_gram185_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_3_gram186_run0 := by decide +kernel

private theorem box27031_3_gram186_run : box27031_3_gram185_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_3_gram186_run0 :=
  box27031_3_gram186_run0_eq

private def box27031_3_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram186_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram186_left : Option (Grid 12) := box27031_3_gram186_leftRows.map Grid.ofRows
private theorem box27031_3_gram186_left_eq : splitChild? row27031Orientation.signs box27031_3_gram186_run0 0 0 4 7 (-158156286363845) false = box27031_3_gram186_left := by decide +kernel

private def box27031_3_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram186_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram186_right : Option (Grid 12) := box27031_3_gram186_rightRows.map Grid.ofRows
private theorem box27031_3_gram186_right_eq : splitChild? row27031Orientation.signs box27031_3_gram186_run0 0 0 4 7 (-158156286363845) true = box27031_3_gram186_right := by decide +kernel

private def box27031_3_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram186_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470))).map Grid.toRows)
private def box27031_3_gram187_run0 : Option (Grid 12) := box27031_3_gram187_run0Rows.map Grid.ofRows
private theorem box27031_3_gram187_run0_eq : (box27031_3_gram186_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470)) = box27031_3_gram187_run0 := by decide +kernel

private theorem box27031_3_gram187_run : box27031_3_gram186_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470) = box27031_3_gram187_run0 :=
  box27031_3_gram187_run0_eq

def box27031_3_gram187 : Tree 12 := .close 4 0xa497a940a497a470
private theorem box27031_3_gram187_checked : box27031_3_gram187.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram186_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram187_run (by decide +kernel)

private def box27031_3_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram186_right.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470))).map Grid.toRows)
private def box27031_3_gram188_run0 : Option (Grid 12) := box27031_3_gram188_run0Rows.map Grid.ofRows
private theorem box27031_3_gram188_run0_eq : (box27031_3_gram186_right.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470)) = box27031_3_gram188_run0 := by decide +kernel

private theorem box27031_3_gram188_run : box27031_3_gram186_right.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470) = box27031_3_gram188_run0 :=
  box27031_3_gram188_run0_eq

def box27031_3_gram188 : Tree 12 := .close 6 0xa47074a9a497a97474a0a470
private theorem box27031_3_gram188_checked : box27031_3_gram188.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram186_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram188_run (by decide +kernel)

def box27031_3_gram186 : Tree 12 := .split 1 0x90a7 4 7 (-158156286363845) box27031_3_gram187 box27031_3_gram188
private theorem box27031_3_gram186_checked : box27031_3_gram186.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram185_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram186_run box27031_3_gram186_left_eq box27031_3_gram186_right_eq box27031_3_gram187_checked box27031_3_gram188_checked

private theorem box27031_3_gram189_run : box27031_3_gram185_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram185_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram185_right

private def box27031_3_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram185_right 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram189_left : Option (Grid 12) := box27031_3_gram189_leftRows.map Grid.ofRows
private theorem box27031_3_gram189_left_eq : splitChild? row27031Orientation.signs box27031_3_gram185_right 0 0 4 7 (-158156286363845) false = box27031_3_gram189_left := by decide +kernel

private def box27031_3_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram185_right 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram189_right : Option (Grid 12) := box27031_3_gram189_rightRows.map Grid.ofRows
private theorem box27031_3_gram189_right_eq : splitChild? row27031Orientation.signs box27031_3_gram185_right 0 0 4 7 (-158156286363845) true = box27031_3_gram189_right := by decide +kernel

private def box27031_3_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram189_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_3_gram190_run0 : Option (Grid 12) := box27031_3_gram190_run0Rows.map Grid.ofRows
private theorem box27031_3_gram190_run0_eq : (box27031_3_gram189_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_3_gram190_run0 := by decide +kernel

private theorem box27031_3_gram190_run : box27031_3_gram189_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_3_gram190_run0 :=
  box27031_3_gram190_run0_eq

private def box27031_3_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram190_run0 0 0 0 10 (-38674433484403) false).map Grid.toRows)
private def box27031_3_gram190_left : Option (Grid 12) := box27031_3_gram190_leftRows.map Grid.ofRows
private theorem box27031_3_gram190_left_eq : splitChild? row27031Orientation.signs box27031_3_gram190_run0 0 0 0 10 (-38674433484403) false = box27031_3_gram190_left := by decide +kernel

private def box27031_3_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram190_run0 0 0 0 10 (-38674433484403) true).map Grid.toRows)
private def box27031_3_gram190_right : Option (Grid 12) := box27031_3_gram190_rightRows.map Grid.ofRows
private theorem box27031_3_gram190_right_eq : splitChild? row27031Orientation.signs box27031_3_gram190_run0 0 0 0 10 (-38674433484403) true = box27031_3_gram190_right := by decide +kernel

private def box27031_3_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram190_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_3_gram191_run0 : Option (Grid 12) := box27031_3_gram191_run0Rows.map Grid.ofRows
private theorem box27031_3_gram191_run0_eq : (box27031_3_gram190_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_3_gram191_run0 := by decide +kernel

private theorem box27031_3_gram191_run : box27031_3_gram190_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_3_gram191_run0 :=
  box27031_3_gram191_run0_eq

private def box27031_3_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram191_run0 0 0 0 7 (87492275760242) false).map Grid.toRows)
private def box27031_3_gram191_left : Option (Grid 12) := box27031_3_gram191_leftRows.map Grid.ofRows
private theorem box27031_3_gram191_left_eq : splitChild? row27031Orientation.signs box27031_3_gram191_run0 0 0 0 7 (87492275760242) false = box27031_3_gram191_left := by decide +kernel

private def box27031_3_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram191_run0 0 0 0 7 (87492275760242) true).map Grid.toRows)
private def box27031_3_gram191_right : Option (Grid 12) := box27031_3_gram191_rightRows.map Grid.ofRows
private theorem box27031_3_gram191_right_eq : splitChild? row27031Orientation.signs box27031_3_gram191_run0 0 0 0 7 (87492275760242) true = box27031_3_gram191_right := by decide +kernel

private def box27031_3_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram191_left.bind (run row27031Orientation.signs 9 0xa094a974904190a7a497917474a0a4707140))).map Grid.toRows)
private def box27031_3_gram192_run0 : Option (Grid 12) := box27031_3_gram192_run0Rows.map Grid.ofRows
private theorem box27031_3_gram192_run0_eq : (box27031_3_gram191_left.bind (run row27031Orientation.signs 9 0xa094a974904190a7a497917474a0a4707140)) = box27031_3_gram192_run0 := by decide +kernel

private theorem box27031_3_gram192_run : box27031_3_gram191_left.bind (run row27031Orientation.signs 9 0xa094a974904190a7a497917474a0a4707140) = box27031_3_gram192_run0 :=
  box27031_3_gram192_run0_eq

def box27031_3_gram192 : Tree 12 := .close 9 0xa094a974904190a7a497917474a0a4707140
private theorem box27031_3_gram192_checked : box27031_3_gram192.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram191_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram192_run (by decide +kernel)

private def box27031_3_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram191_right.bind (run row27031Orientation.signs 5 0x90a79174a470a2707140))).map Grid.toRows)
private def box27031_3_gram193_run0 : Option (Grid 12) := box27031_3_gram193_run0Rows.map Grid.ofRows
private theorem box27031_3_gram193_run0_eq : (box27031_3_gram191_right.bind (run row27031Orientation.signs 5 0x90a79174a470a2707140)) = box27031_3_gram193_run0 := by decide +kernel

private theorem box27031_3_gram193_run : box27031_3_gram191_right.bind (run row27031Orientation.signs 5 0x90a79174a470a2707140) = box27031_3_gram193_run0 :=
  box27031_3_gram193_run0_eq

private def box27031_3_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram193_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram193_left : Option (Grid 12) := box27031_3_gram193_leftRows.map Grid.ofRows
private theorem box27031_3_gram193_left_eq : splitChild? row27031Orientation.signs box27031_3_gram193_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram193_left := by decide +kernel

private def box27031_3_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram193_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram193_right : Option (Grid 12) := box27031_3_gram193_rightRows.map Grid.ofRows
private theorem box27031_3_gram193_right_eq : splitChild? row27031Orientation.signs box27031_3_gram193_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram193_right := by decide +kernel

private def box27031_3_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram193_left.bind (run row27031Orientation.signs 6 0xa094a974907292a7a497a974))).map Grid.toRows)
private def box27031_3_gram194_run0 : Option (Grid 12) := box27031_3_gram194_run0Rows.map Grid.ofRows
private theorem box27031_3_gram194_run0_eq : (box27031_3_gram193_left.bind (run row27031Orientation.signs 6 0xa094a974907292a7a497a974)) = box27031_3_gram194_run0 := by decide +kernel

private theorem box27031_3_gram194_run : box27031_3_gram193_left.bind (run row27031Orientation.signs 6 0xa094a974907292a7a497a974) = box27031_3_gram194_run0 :=
  box27031_3_gram194_run0_eq

def box27031_3_gram194 : Tree 12 := .close 6 0xa094a974907292a7a497a974
private theorem box27031_3_gram194_checked : box27031_3_gram194.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram193_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram194_run (by decide +kernel)

private def box27031_3_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram193_right.bind (run row27031Orientation.signs 7 0xa094a974a942907142a0a4707140))).map Grid.toRows)
private def box27031_3_gram195_run0 : Option (Grid 12) := box27031_3_gram195_run0Rows.map Grid.ofRows
private theorem box27031_3_gram195_run0_eq : (box27031_3_gram193_right.bind (run row27031Orientation.signs 7 0xa094a974a942907142a0a4707140)) = box27031_3_gram195_run0 := by decide +kernel

private theorem box27031_3_gram195_run : box27031_3_gram193_right.bind (run row27031Orientation.signs 7 0xa094a974a942907142a0a4707140) = box27031_3_gram195_run0 :=
  box27031_3_gram195_run0_eq

def box27031_3_gram195 : Tree 12 := .close 7 0xa094a974a942907142a0a4707140
private theorem box27031_3_gram195_checked : box27031_3_gram195.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram193_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram195_run (by decide +kernel)

def box27031_3_gram193 : Tree 12 := .split 5 0x90a79174a470a2707140 4 7 (-181710956565045) box27031_3_gram194 box27031_3_gram195
private theorem box27031_3_gram193_checked : box27031_3_gram193.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram191_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram193_run box27031_3_gram193_left_eq box27031_3_gram193_right_eq box27031_3_gram194_checked box27031_3_gram195_checked

def box27031_3_gram191 : Tree 12 := .split 1 0xa430 0 7 (87492275760242) box27031_3_gram192 box27031_3_gram193
private theorem box27031_3_gram191_checked : box27031_3_gram191.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram190_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram191_run box27031_3_gram191_left_eq box27031_3_gram191_right_eq box27031_3_gram192_checked box27031_3_gram193_checked

private theorem box27031_3_gram196_run : box27031_3_gram190_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram190_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram190_right

private def box27031_3_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram190_right 0 0 0 7 (87492275760242) false).map Grid.toRows)
private def box27031_3_gram196_left : Option (Grid 12) := box27031_3_gram196_leftRows.map Grid.ofRows
private theorem box27031_3_gram196_left_eq : splitChild? row27031Orientation.signs box27031_3_gram190_right 0 0 0 7 (87492275760242) false = box27031_3_gram196_left := by decide +kernel

private def box27031_3_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram190_right 0 0 0 7 (87492275760242) true).map Grid.toRows)
private def box27031_3_gram196_right : Option (Grid 12) := box27031_3_gram196_rightRows.map Grid.ofRows
private theorem box27031_3_gram196_right_eq : splitChild? row27031Orientation.signs box27031_3_gram190_right 0 0 0 7 (87492275760242) true = box27031_3_gram196_right := by decide +kernel

private def box27031_3_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram196_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470))).map Grid.toRows)
private def box27031_3_gram197_run0 : Option (Grid 12) := box27031_3_gram197_run0Rows.map Grid.ofRows
private theorem box27031_3_gram197_run0_eq : (box27031_3_gram196_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470)) = box27031_3_gram197_run0 := by decide +kernel

private theorem box27031_3_gram197_run : box27031_3_gram196_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470) = box27031_3_gram197_run0 :=
  box27031_3_gram197_run0_eq

def box27031_3_gram197 : Tree 12 := .close 4 0xa497a94090a7a470
private theorem box27031_3_gram197_checked : box27031_3_gram197.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram196_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram197_run (by decide +kernel)

private def box27031_3_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram196_right.bind (run row27031Orientation.signs 2 0xa470a270))).map Grid.toRows)
private def box27031_3_gram198_run0 : Option (Grid 12) := box27031_3_gram198_run0Rows.map Grid.ofRows
private theorem box27031_3_gram198_run0_eq : (box27031_3_gram196_right.bind (run row27031Orientation.signs 2 0xa470a270)) = box27031_3_gram198_run0 := by decide +kernel

private theorem box27031_3_gram198_run : box27031_3_gram196_right.bind (run row27031Orientation.signs 2 0xa470a270) = box27031_3_gram198_run0 :=
  box27031_3_gram198_run0_eq

private def box27031_3_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram198_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram198_left : Option (Grid 12) := box27031_3_gram198_leftRows.map Grid.ofRows
private theorem box27031_3_gram198_left_eq : splitChild? row27031Orientation.signs box27031_3_gram198_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram198_left := by decide +kernel

private def box27031_3_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram198_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram198_right : Option (Grid 12) := box27031_3_gram198_rightRows.map Grid.ofRows
private theorem box27031_3_gram198_right_eq : splitChild? row27031Orientation.signs box27031_3_gram198_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram198_right := by decide +kernel

private def box27031_3_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram198_left.bind (run row27031Orientation.signs 7 0xa094a974907292a790a7a497a974))).map Grid.toRows)
private def box27031_3_gram199_run0 : Option (Grid 12) := box27031_3_gram199_run0Rows.map Grid.ofRows
private theorem box27031_3_gram199_run0_eq : (box27031_3_gram198_left.bind (run row27031Orientation.signs 7 0xa094a974907292a790a7a497a974)) = box27031_3_gram199_run0 := by decide +kernel

private theorem box27031_3_gram199_run : box27031_3_gram198_left.bind (run row27031Orientation.signs 7 0xa094a974907292a790a7a497a974) = box27031_3_gram199_run0 :=
  box27031_3_gram199_run0_eq

def box27031_3_gram199 : Tree 12 := .close 7 0xa094a974907292a790a7a497a974
private theorem box27031_3_gram199_checked : box27031_3_gram199.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram198_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram199_run (by decide +kernel)

private def box27031_3_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram198_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470))).map Grid.toRows)
private def box27031_3_gram200_run0 : Option (Grid 12) := box27031_3_gram200_run0Rows.map Grid.ofRows
private theorem box27031_3_gram200_run0_eq : (box27031_3_gram198_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470)) = box27031_3_gram200_run0 := by decide +kernel

private theorem box27031_3_gram200_run : box27031_3_gram198_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470) = box27031_3_gram200_run0 :=
  box27031_3_gram200_run0_eq

def box27031_3_gram200 : Tree 12 := .close 4 0xa294a97442a0a470
private theorem box27031_3_gram200_checked : box27031_3_gram200.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram198_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram200_run (by decide +kernel)

def box27031_3_gram198 : Tree 12 := .split 2 0xa470a270 4 7 (-181710956565045) box27031_3_gram199 box27031_3_gram200
private theorem box27031_3_gram198_checked : box27031_3_gram198.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram196_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram198_run box27031_3_gram198_left_eq box27031_3_gram198_right_eq box27031_3_gram199_checked box27031_3_gram200_checked

def box27031_3_gram196 : Tree 12 := .split 0 0x0 0 7 (87492275760242) box27031_3_gram197 box27031_3_gram198
private theorem box27031_3_gram196_checked : box27031_3_gram196.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram190_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram196_run box27031_3_gram196_left_eq box27031_3_gram196_right_eq box27031_3_gram197_checked box27031_3_gram198_checked

def box27031_3_gram190 : Tree 12 := .split 2 0xa4977194 0 10 (-38674433484403) box27031_3_gram191 box27031_3_gram196
private theorem box27031_3_gram190_checked : box27031_3_gram190.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram189_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram190_run box27031_3_gram190_left_eq box27031_3_gram190_right_eq box27031_3_gram191_checked box27031_3_gram196_checked

private theorem box27031_3_gram201_run : box27031_3_gram189_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram189_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram189_right

private def box27031_3_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram189_right 0 0 0 10 (-38674433484403) false).map Grid.toRows)
private def box27031_3_gram201_left : Option (Grid 12) := box27031_3_gram201_leftRows.map Grid.ofRows
private theorem box27031_3_gram201_left_eq : splitChild? row27031Orientation.signs box27031_3_gram189_right 0 0 0 10 (-38674433484403) false = box27031_3_gram201_left := by decide +kernel

private def box27031_3_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram189_right 0 0 0 10 (-38674433484403) true).map Grid.toRows)
private def box27031_3_gram201_right : Option (Grid 12) := box27031_3_gram201_rightRows.map Grid.ofRows
private theorem box27031_3_gram201_right_eq : splitChild? row27031Orientation.signs box27031_3_gram189_right 0 0 0 10 (-38674433484403) true = box27031_3_gram201_right := by decide +kernel

private def box27031_3_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram201_left.bind (run row27031Orientation.signs 14 0x429792a142a021a0a9749174a470a140714074a971a4a974a470a270))).map Grid.toRows)
private def box27031_3_gram202_run0 : Option (Grid 12) := box27031_3_gram202_run0Rows.map Grid.ofRows
private theorem box27031_3_gram202_run0_eq : (box27031_3_gram201_left.bind (run row27031Orientation.signs 14 0x429792a142a021a0a9749174a470a140714074a971a4a974a470a270)) = box27031_3_gram202_run0 := by decide +kernel

private theorem box27031_3_gram202_run : box27031_3_gram201_left.bind (run row27031Orientation.signs 14 0x429792a142a021a0a9749174a470a140714074a971a4a974a470a270) = box27031_3_gram202_run0 :=
  box27031_3_gram202_run0_eq

def box27031_3_gram202 : Tree 12 := .close 14 0x429792a142a021a0a9749174a470a140714074a971a4a974a470a270
private theorem box27031_3_gram202_checked : box27031_3_gram202.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram201_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram202_run (by decide +kernel)

private def box27031_3_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram201_right.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270))).map Grid.toRows)
private def box27031_3_gram203_run0 : Option (Grid 12) := box27031_3_gram203_run0Rows.map Grid.ofRows
private theorem box27031_3_gram203_run0_eq : (box27031_3_gram201_right.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270)) = box27031_3_gram203_run0 := by decide +kernel

private theorem box27031_3_gram203_run : box27031_3_gram201_right.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270) = box27031_3_gram203_run0 :=
  box27031_3_gram203_run0_eq

def box27031_3_gram203 : Tree 12 := .close 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270
private theorem box27031_3_gram203_checked : box27031_3_gram203.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram201_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram203_run (by decide +kernel)

def box27031_3_gram201 : Tree 12 := .split 0 0x0 0 10 (-38674433484403) box27031_3_gram202 box27031_3_gram203
private theorem box27031_3_gram201_checked : box27031_3_gram201.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram189_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram201_run box27031_3_gram201_left_eq box27031_3_gram201_right_eq box27031_3_gram202_checked box27031_3_gram203_checked

def box27031_3_gram189 : Tree 12 := .split 0 0x0 4 7 (-158156286363845) box27031_3_gram190 box27031_3_gram201
private theorem box27031_3_gram189_checked : box27031_3_gram189.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram185_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram189_run box27031_3_gram189_left_eq box27031_3_gram189_right_eq box27031_3_gram190_checked box27031_3_gram201_checked

def box27031_3_gram185 : Tree 12 := .split 1 0xa430 0 7 (63937605559042) box27031_3_gram186 box27031_3_gram189
private theorem box27031_3_gram185_checked : box27031_3_gram185.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram135_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram185_run box27031_3_gram185_left_eq box27031_3_gram185_right_eq box27031_3_gram186_checked box27031_3_gram189_checked

def box27031_3_gram135 : Tree 12 := .split 2 0xa4977194 0 10 (-62473175381809) box27031_3_gram136 box27031_3_gram185
private theorem box27031_3_gram135_checked : box27031_3_gram135.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram134_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram135_run box27031_3_gram135_left_eq box27031_3_gram135_right_eq box27031_3_gram136_checked box27031_3_gram185_checked

private theorem box27031_3_gram204_run : box27031_3_gram134_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram134_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram134_right

private def box27031_3_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram134_right 0 0 0 10 (-62473175381809) false).map Grid.toRows)
private def box27031_3_gram204_left : Option (Grid 12) := box27031_3_gram204_leftRows.map Grid.ofRows
private theorem box27031_3_gram204_left_eq : splitChild? row27031Orientation.signs box27031_3_gram134_right 0 0 0 10 (-62473175381809) false = box27031_3_gram204_left := by decide +kernel

private def box27031_3_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram134_right 0 0 0 10 (-62473175381809) true).map Grid.toRows)
private def box27031_3_gram204_right : Option (Grid 12) := box27031_3_gram204_rightRows.map Grid.ofRows
private theorem box27031_3_gram204_right_eq : splitChild? row27031Orientation.signs box27031_3_gram134_right 0 0 0 10 (-62473175381809) true = box27031_3_gram204_right := by decide +kernel

private def box27031_3_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram204_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_3_gram205_run0 : Option (Grid 12) := box27031_3_gram205_run0Rows.map Grid.ofRows
private theorem box27031_3_gram205_run0_eq : (box27031_3_gram204_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_3_gram205_run0 := by decide +kernel

private theorem box27031_3_gram205_run : box27031_3_gram204_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_3_gram205_run0 :=
  box27031_3_gram205_run0_eq

private def box27031_3_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram205_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box27031_3_gram205_left : Option (Grid 12) := box27031_3_gram205_leftRows.map Grid.ofRows
private theorem box27031_3_gram205_left_eq : splitChild? row27031Orientation.signs box27031_3_gram205_run0 0 0 4 7 (-63937605559043) false = box27031_3_gram205_left := by decide +kernel

private def box27031_3_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram205_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box27031_3_gram205_right : Option (Grid 12) := box27031_3_gram205_rightRows.map Grid.ofRows
private theorem box27031_3_gram205_right_eq : splitChild? row27031Orientation.signs box27031_3_gram205_run0 0 0 4 7 (-63937605559043) true = box27031_3_gram205_right := by decide +kernel

private theorem box27031_3_gram206_run : box27031_3_gram205_left.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram205_left :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram205_left

private def box27031_3_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram205_left 0 0 0 7 (63937605559042) false).map Grid.toRows)
private def box27031_3_gram206_left : Option (Grid 12) := box27031_3_gram206_leftRows.map Grid.ofRows
private theorem box27031_3_gram206_left_eq : splitChild? row27031Orientation.signs box27031_3_gram205_left 0 0 0 7 (63937605559042) false = box27031_3_gram206_left := by decide +kernel

private def box27031_3_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram205_left 0 0 0 7 (63937605559042) true).map Grid.toRows)
private def box27031_3_gram206_right : Option (Grid 12) := box27031_3_gram206_rightRows.map Grid.ofRows
private theorem box27031_3_gram206_right_eq : splitChild? row27031Orientation.signs box27031_3_gram205_left 0 0 0 7 (63937605559042) true = box27031_3_gram206_right := by decide +kernel

private def box27031_3_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram206_left.bind (run row27031Orientation.signs 9 0xa074a041a470a430a3707340734171407120))).map Grid.toRows)
private def box27031_3_gram207_run0 : Option (Grid 12) := box27031_3_gram207_run0Rows.map Grid.ofRows
private theorem box27031_3_gram207_run0_eq : (box27031_3_gram206_left.bind (run row27031Orientation.signs 9 0xa074a041a470a430a3707340734171407120)) = box27031_3_gram207_run0 := by decide +kernel

private theorem box27031_3_gram207_run : box27031_3_gram206_left.bind (run row27031Orientation.signs 9 0xa074a041a470a430a3707340734171407120) = box27031_3_gram207_run0 :=
  box27031_3_gram207_run0_eq

def box27031_3_gram207 : Tree 12 := .close 9 0xa074a041a470a430a3707340734171407120
private theorem box27031_3_gram207_checked : box27031_3_gram207.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram206_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram207_run (by decide +kernel)

private def box27031_3_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram206_right.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_3_gram208_run0 : Option (Grid 12) := box27031_3_gram208_run0Rows.map Grid.ofRows
private theorem box27031_3_gram208_run0_eq : (box27031_3_gram206_right.bind (run row27031Orientation.signs 1 0x7140)) = box27031_3_gram208_run0 := by decide +kernel

private theorem box27031_3_gram208_run : box27031_3_gram206_right.bind (run row27031Orientation.signs 1 0x7140) = box27031_3_gram208_run0 :=
  box27031_3_gram208_run0_eq

private def box27031_3_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram208_run0 0 0 0 10 (-86271917279215) false).map Grid.toRows)
private def box27031_3_gram208_left : Option (Grid 12) := box27031_3_gram208_leftRows.map Grid.ofRows
private theorem box27031_3_gram208_left_eq : splitChild? row27031Orientation.signs box27031_3_gram208_run0 0 0 0 10 (-86271917279215) false = box27031_3_gram208_left := by decide +kernel

private def box27031_3_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram208_run0 0 0 0 10 (-86271917279215) true).map Grid.toRows)
private def box27031_3_gram208_right : Option (Grid 12) := box27031_3_gram208_rightRows.map Grid.ofRows
private theorem box27031_3_gram208_right_eq : splitChild? row27031Orientation.signs box27031_3_gram208_run0 0 0 0 10 (-86271917279215) true = box27031_3_gram208_right := by decide +kernel

private def box27031_3_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram208_left.bind (run row27031Orientation.signs 14 0xa074a471714071307341713073417120213073a032a0a270a410a310))).map Grid.toRows)
private def box27031_3_gram209_run0 : Option (Grid 12) := box27031_3_gram209_run0Rows.map Grid.ofRows
private theorem box27031_3_gram209_run0_eq : (box27031_3_gram208_left.bind (run row27031Orientation.signs 14 0xa074a471714071307341713073417120213073a032a0a270a410a310)) = box27031_3_gram209_run0 := by decide +kernel

private theorem box27031_3_gram209_run : box27031_3_gram208_left.bind (run row27031Orientation.signs 14 0xa074a471714071307341713073417120213073a032a0a270a410a310) = box27031_3_gram209_run0 :=
  box27031_3_gram209_run0_eq

def box27031_3_gram209 : Tree 12 := .close 14 0xa074a471714071307341713073417120213073a032a0a270a410a310
private theorem box27031_3_gram209_checked : box27031_3_gram209.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram208_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram209_run (by decide +kernel)

private def box27031_3_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram208_right.bind (run row27031Orientation.signs 4 0x734173a0a410a310))).map Grid.toRows)
private def box27031_3_gram210_run0 : Option (Grid 12) := box27031_3_gram210_run0Rows.map Grid.ofRows
private theorem box27031_3_gram210_run0_eq : (box27031_3_gram208_right.bind (run row27031Orientation.signs 4 0x734173a0a410a310)) = box27031_3_gram210_run0 := by decide +kernel

private theorem box27031_3_gram210_run : box27031_3_gram208_right.bind (run row27031Orientation.signs 4 0x734173a0a410a310) = box27031_3_gram210_run0 :=
  box27031_3_gram210_run0_eq

private def box27031_3_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram210_run0 0 0 0 7 (87492275760242) false).map Grid.toRows)
private def box27031_3_gram210_left : Option (Grid 12) := box27031_3_gram210_leftRows.map Grid.ofRows
private theorem box27031_3_gram210_left_eq : splitChild? row27031Orientation.signs box27031_3_gram210_run0 0 0 0 7 (87492275760242) false = box27031_3_gram210_left := by decide +kernel

private def box27031_3_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram210_run0 0 0 0 7 (87492275760242) true).map Grid.toRows)
private def box27031_3_gram210_right : Option (Grid 12) := box27031_3_gram210_rightRows.map Grid.ofRows
private theorem box27031_3_gram210_right_eq : splitChild? row27031Orientation.signs box27031_3_gram210_run0 0 0 0 7 (87492275760242) true = box27031_3_gram210_right := by decide +kernel

private def box27031_3_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram210_left.bind (run row27031Orientation.signs 10 0xa480a470a0748073a471734187a073a071407130))).map Grid.toRows)
private def box27031_3_gram211_run0 : Option (Grid 12) := box27031_3_gram211_run0Rows.map Grid.ofRows
private theorem box27031_3_gram211_run0_eq : (box27031_3_gram210_left.bind (run row27031Orientation.signs 10 0xa480a470a0748073a471734187a073a071407130)) = box27031_3_gram211_run0 := by decide +kernel

private theorem box27031_3_gram211_run : box27031_3_gram210_left.bind (run row27031Orientation.signs 10 0xa480a470a0748073a471734187a073a071407130) = box27031_3_gram211_run0 :=
  box27031_3_gram211_run0_eq

def box27031_3_gram211 : Tree 12 := .close 10 0xa480a470a0748073a471734187a073a071407130
private theorem box27031_3_gram211_checked : box27031_3_gram211.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram210_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram211_run (by decide +kernel)

private def box27031_3_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram210_right.bind (run row27031Orientation.signs 11 0xa084804384a0a4708073a471734187a0714071307320))).map Grid.toRows)
private def box27031_3_gram212_run0 : Option (Grid 12) := box27031_3_gram212_run0Rows.map Grid.ofRows
private theorem box27031_3_gram212_run0_eq : (box27031_3_gram210_right.bind (run row27031Orientation.signs 11 0xa084804384a0a4708073a471734187a0714071307320)) = box27031_3_gram212_run0 := by decide +kernel

private theorem box27031_3_gram212_run : box27031_3_gram210_right.bind (run row27031Orientation.signs 11 0xa084804384a0a4708073a471734187a0714071307320) = box27031_3_gram212_run0 :=
  box27031_3_gram212_run0_eq

def box27031_3_gram212 : Tree 12 := .close 11 0xa084804384a0a4708073a471734187a0714071307320
private theorem box27031_3_gram212_checked : box27031_3_gram212.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram210_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram212_run (by decide +kernel)

def box27031_3_gram210 : Tree 12 := .split 4 0x734173a0a410a310 0 7 (87492275760242) box27031_3_gram211 box27031_3_gram212
private theorem box27031_3_gram210_checked : box27031_3_gram210.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram208_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram210_run box27031_3_gram210_left_eq box27031_3_gram210_right_eq box27031_3_gram211_checked box27031_3_gram212_checked

def box27031_3_gram208 : Tree 12 := .split 1 0x7140 0 10 (-86271917279215) box27031_3_gram209 box27031_3_gram210
private theorem box27031_3_gram208_checked : box27031_3_gram208.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram206_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram208_run box27031_3_gram208_left_eq box27031_3_gram208_right_eq box27031_3_gram209_checked box27031_3_gram210_checked

def box27031_3_gram206 : Tree 12 := .split 0 0x0 0 7 (63937605559042) box27031_3_gram207 box27031_3_gram208
private theorem box27031_3_gram206_checked : box27031_3_gram206.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram205_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram206_run box27031_3_gram206_left_eq box27031_3_gram206_right_eq box27031_3_gram207_checked box27031_3_gram208_checked

private def box27031_3_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram205_right.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_3_gram213_run0 : Option (Grid 12) := box27031_3_gram213_run0Rows.map Grid.ofRows
private theorem box27031_3_gram213_run0_eq : (box27031_3_gram205_right.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_3_gram213_run0 := by decide +kernel

private theorem box27031_3_gram213_run : box27031_3_gram205_right.bind (run row27031Orientation.signs 2 0x73417140) = box27031_3_gram213_run0 :=
  box27031_3_gram213_run0_eq

private def box27031_3_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram213_run0 0 0 0 7 (63937605559042) false).map Grid.toRows)
private def box27031_3_gram213_left : Option (Grid 12) := box27031_3_gram213_leftRows.map Grid.ofRows
private theorem box27031_3_gram213_left_eq : splitChild? row27031Orientation.signs box27031_3_gram213_run0 0 0 0 7 (63937605559042) false = box27031_3_gram213_left := by decide +kernel

private def box27031_3_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram213_run0 0 0 0 7 (63937605559042) true).map Grid.toRows)
private def box27031_3_gram213_right : Option (Grid 12) := box27031_3_gram213_rightRows.map Grid.ofRows
private theorem box27031_3_gram213_right_eq : splitChild? row27031Orientation.signs box27031_3_gram213_run0 0 0 0 7 (63937605559042) true = box27031_3_gram213_right := by decide +kernel

private def box27031_3_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram213_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_3_gram214_run0 : Option (Grid 12) := box27031_3_gram214_run0Rows.map Grid.ofRows
private theorem box27031_3_gram214_run0_eq : (box27031_3_gram213_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_3_gram214_run0 := by decide +kernel

private theorem box27031_3_gram214_run : box27031_3_gram213_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_3_gram214_run0 :=
  box27031_3_gram214_run0_eq

def box27031_3_gram214 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_3_gram214_checked : box27031_3_gram214.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram213_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram214_run (by decide +kernel)

private def box27031_3_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram213_right.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_3_gram215_run0 : Option (Grid 12) := box27031_3_gram215_run0Rows.map Grid.ofRows
private theorem box27031_3_gram215_run0_eq : (box27031_3_gram213_right.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_3_gram215_run0 := by decide +kernel

private theorem box27031_3_gram215_run : box27031_3_gram213_right.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_3_gram215_run0 :=
  box27031_3_gram215_run0_eq

def box27031_3_gram215 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_3_gram215_checked : box27031_3_gram215.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram213_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram215_run (by decide +kernel)

def box27031_3_gram213 : Tree 12 := .split 2 0x73417140 0 7 (63937605559042) box27031_3_gram214 box27031_3_gram215
private theorem box27031_3_gram213_checked : box27031_3_gram213.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram205_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram213_run box27031_3_gram213_left_eq box27031_3_gram213_right_eq box27031_3_gram214_checked box27031_3_gram215_checked

def box27031_3_gram205 : Tree 12 := .split 2 0xa130a410 4 7 (-63937605559043) box27031_3_gram206 box27031_3_gram213
private theorem box27031_3_gram205_checked : box27031_3_gram205.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram204_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram205_run box27031_3_gram205_left_eq box27031_3_gram205_right_eq box27031_3_gram206_checked box27031_3_gram213_checked

private def box27031_3_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram204_right.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_3_gram216_run0 : Option (Grid 12) := box27031_3_gram216_run0Rows.map Grid.ofRows
private theorem box27031_3_gram216_run0_eq : (box27031_3_gram204_right.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_3_gram216_run0 := by decide +kernel

private theorem box27031_3_gram216_run : box27031_3_gram204_right.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_3_gram216_run0 :=
  box27031_3_gram216_run0_eq

private def box27031_3_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram216_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box27031_3_gram216_left : Option (Grid 12) := box27031_3_gram216_leftRows.map Grid.ofRows
private theorem box27031_3_gram216_left_eq : splitChild? row27031Orientation.signs box27031_3_gram216_run0 0 0 4 7 (-63937605559043) false = box27031_3_gram216_left := by decide +kernel

private def box27031_3_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram216_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box27031_3_gram216_right : Option (Grid 12) := box27031_3_gram216_rightRows.map Grid.ofRows
private theorem box27031_3_gram216_right_eq : splitChild? row27031Orientation.signs box27031_3_gram216_run0 0 0 4 7 (-63937605559043) true = box27031_3_gram216_right := by decide +kernel

private def box27031_3_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram216_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_3_gram217_run0 : Option (Grid 12) := box27031_3_gram217_run0Rows.map Grid.ofRows
private theorem box27031_3_gram217_run0_eq : (box27031_3_gram216_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_3_gram217_run0 := by decide +kernel

private theorem box27031_3_gram217_run : box27031_3_gram216_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_3_gram217_run0 :=
  box27031_3_gram217_run0_eq

private def box27031_3_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram217_run0 0 0 0 7 (63937605559042) false).map Grid.toRows)
private def box27031_3_gram217_left : Option (Grid 12) := box27031_3_gram217_leftRows.map Grid.ofRows
private theorem box27031_3_gram217_left_eq : splitChild? row27031Orientation.signs box27031_3_gram217_run0 0 0 0 7 (63937605559042) false = box27031_3_gram217_left := by decide +kernel

private def box27031_3_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram217_run0 0 0 0 7 (63937605559042) true).map Grid.toRows)
private def box27031_3_gram217_right : Option (Grid 12) := box27031_3_gram217_rightRows.map Grid.ofRows
private theorem box27031_3_gram217_right_eq : splitChild? row27031Orientation.signs box27031_3_gram217_run0 0 0 0 7 (63937605559042) true = box27031_3_gram217_right := by decide +kernel

private def box27031_3_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram217_left.bind (run row27031Orientation.signs 8 0xa083a370734080a47341a47071407120))).map Grid.toRows)
private def box27031_3_gram218_run0 : Option (Grid 12) := box27031_3_gram218_run0Rows.map Grid.ofRows
private theorem box27031_3_gram218_run0_eq : (box27031_3_gram217_left.bind (run row27031Orientation.signs 8 0xa083a370734080a47341a47071407120)) = box27031_3_gram218_run0 := by decide +kernel

private theorem box27031_3_gram218_run : box27031_3_gram217_left.bind (run row27031Orientation.signs 8 0xa083a370734080a47341a47071407120) = box27031_3_gram218_run0 :=
  box27031_3_gram218_run0_eq

def box27031_3_gram218 : Tree 12 := .close 8 0xa083a370734080a47341a47071407120
private theorem box27031_3_gram218_checked : box27031_3_gram218.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram217_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram218_run (by decide +kernel)

private def box27031_3_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram217_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_3_gram219_run0 : Option (Grid 12) := box27031_3_gram219_run0Rows.map Grid.ofRows
private theorem box27031_3_gram219_run0_eq : (box27031_3_gram217_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_3_gram219_run0 := by decide +kernel

private theorem box27031_3_gram219_run : box27031_3_gram217_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_3_gram219_run0 :=
  box27031_3_gram219_run0_eq

private def box27031_3_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram219_run0 0 0 0 10 (-38674433484403) false).map Grid.toRows)
private def box27031_3_gram219_left : Option (Grid 12) := box27031_3_gram219_leftRows.map Grid.ofRows
private theorem box27031_3_gram219_left_eq : splitChild? row27031Orientation.signs box27031_3_gram219_run0 0 0 0 10 (-38674433484403) false = box27031_3_gram219_left := by decide +kernel

private def box27031_3_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram219_run0 0 0 0 10 (-38674433484403) true).map Grid.toRows)
private def box27031_3_gram219_right : Option (Grid 12) := box27031_3_gram219_rightRows.map Grid.ofRows
private theorem box27031_3_gram219_right_eq : splitChild? row27031Orientation.signs box27031_3_gram219_run0 0 0 0 10 (-38674433484403) true = box27031_3_gram219_right := by decide +kernel

private def box27031_3_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram219_left.bind (run row27031Orientation.signs 10 0x429792a121a0a140a97442a0a470a270a430a410))).map Grid.toRows)
private def box27031_3_gram220_run0 : Option (Grid 12) := box27031_3_gram220_run0Rows.map Grid.ofRows
private theorem box27031_3_gram220_run0_eq : (box27031_3_gram219_left.bind (run row27031Orientation.signs 10 0x429792a121a0a140a97442a0a470a270a430a410)) = box27031_3_gram220_run0 := by decide +kernel

private theorem box27031_3_gram220_run : box27031_3_gram219_left.bind (run row27031Orientation.signs 10 0x429792a121a0a140a97442a0a470a270a430a410) = box27031_3_gram220_run0 :=
  box27031_3_gram220_run0_eq

def box27031_3_gram220 : Tree 12 := .close 10 0x429792a121a0a140a97442a0a470a270a430a410
private theorem box27031_3_gram220_checked : box27031_3_gram220.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram219_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram220_run (by decide +kernel)

private def box27031_3_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram219_right.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430))).map Grid.toRows)
private def box27031_3_gram221_run0 : Option (Grid 12) := box27031_3_gram221_run0Rows.map Grid.ofRows
private theorem box27031_3_gram221_run0_eq : (box27031_3_gram219_right.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430)) = box27031_3_gram221_run0 := by decide +kernel

private theorem box27031_3_gram221_run : box27031_3_gram219_right.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430) = box27031_3_gram221_run0 :=
  box27031_3_gram221_run0_eq

def box27031_3_gram221 : Tree 12 := .close 10 0x7420429792a121a0a140a97442a0a470a270a430
private theorem box27031_3_gram221_checked : box27031_3_gram221.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram219_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram221_run (by decide +kernel)

def box27031_3_gram219 : Tree 12 := .split 2 0x91747140 0 10 (-38674433484403) box27031_3_gram220 box27031_3_gram221
private theorem box27031_3_gram219_checked : box27031_3_gram219.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram217_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram219_run box27031_3_gram219_left_eq box27031_3_gram219_right_eq box27031_3_gram220_checked box27031_3_gram221_checked

def box27031_3_gram217 : Tree 12 := .split 1 0xa497 0 7 (63937605559042) box27031_3_gram218 box27031_3_gram219
private theorem box27031_3_gram217_checked : box27031_3_gram217.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram216_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram217_run box27031_3_gram217_left_eq box27031_3_gram217_right_eq box27031_3_gram218_checked box27031_3_gram219_checked

private def box27031_3_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram216_right.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_3_gram222_run0 : Option (Grid 12) := box27031_3_gram222_run0Rows.map Grid.ofRows
private theorem box27031_3_gram222_run0_eq : (box27031_3_gram216_right.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_3_gram222_run0 := by decide +kernel

private theorem box27031_3_gram222_run : box27031_3_gram216_right.bind (run row27031Orientation.signs 2 0x73417140) = box27031_3_gram222_run0 :=
  box27031_3_gram222_run0_eq

private def box27031_3_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram222_run0 0 0 0 7 (63937605559042) false).map Grid.toRows)
private def box27031_3_gram222_left : Option (Grid 12) := box27031_3_gram222_leftRows.map Grid.ofRows
private theorem box27031_3_gram222_left_eq : splitChild? row27031Orientation.signs box27031_3_gram222_run0 0 0 0 7 (63937605559042) false = box27031_3_gram222_left := by decide +kernel

private def box27031_3_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram222_run0 0 0 0 7 (63937605559042) true).map Grid.toRows)
private def box27031_3_gram222_right : Option (Grid 12) := box27031_3_gram222_rightRows.map Grid.ofRows
private theorem box27031_3_gram222_right_eq : splitChild? row27031Orientation.signs box27031_3_gram222_run0 0 0 0 7 (63937605559042) true = box27031_3_gram222_right := by decide +kernel

private def box27031_3_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram222_left.bind (run row27031Orientation.signs 10 0xa48384a0a47080a3a471a3707340714071307320))).map Grid.toRows)
private def box27031_3_gram223_run0 : Option (Grid 12) := box27031_3_gram223_run0Rows.map Grid.ofRows
private theorem box27031_3_gram223_run0_eq : (box27031_3_gram222_left.bind (run row27031Orientation.signs 10 0xa48384a0a47080a3a471a3707340714071307320)) = box27031_3_gram223_run0 := by decide +kernel

private theorem box27031_3_gram223_run : box27031_3_gram222_left.bind (run row27031Orientation.signs 10 0xa48384a0a47080a3a471a3707340714071307320) = box27031_3_gram223_run0 :=
  box27031_3_gram223_run0_eq

def box27031_3_gram223 : Tree 12 := .close 10 0xa48384a0a47080a3a471a3707340714071307320
private theorem box27031_3_gram223_checked : box27031_3_gram223.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram222_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram223_run (by decide +kernel)

private def box27031_3_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram222_right.bind (run row27031Orientation.signs 12 0xa48084708740843080a48073a4707340a471734171407130))).map Grid.toRows)
private def box27031_3_gram224_run0 : Option (Grid 12) := box27031_3_gram224_run0Rows.map Grid.ofRows
private theorem box27031_3_gram224_run0_eq : (box27031_3_gram222_right.bind (run row27031Orientation.signs 12 0xa48084708740843080a48073a4707340a471734171407130)) = box27031_3_gram224_run0 := by decide +kernel

private theorem box27031_3_gram224_run : box27031_3_gram222_right.bind (run row27031Orientation.signs 12 0xa48084708740843080a48073a4707340a471734171407130) = box27031_3_gram224_run0 :=
  box27031_3_gram224_run0_eq

def box27031_3_gram224 : Tree 12 := .close 12 0xa48084708740843080a48073a4707340a471734171407130
private theorem box27031_3_gram224_checked : box27031_3_gram224.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram222_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram224_run (by decide +kernel)

def box27031_3_gram222 : Tree 12 := .split 2 0x73417140 0 7 (63937605559042) box27031_3_gram223 box27031_3_gram224
private theorem box27031_3_gram222_checked : box27031_3_gram222.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram216_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram222_run box27031_3_gram222_left_eq box27031_3_gram222_right_eq box27031_3_gram223_checked box27031_3_gram224_checked

def box27031_3_gram216 : Tree 12 := .split 3 0xa430a130a410 4 7 (-63937605559043) box27031_3_gram217 box27031_3_gram222
private theorem box27031_3_gram216_checked : box27031_3_gram216.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram204_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram216_run box27031_3_gram216_left_eq box27031_3_gram216_right_eq box27031_3_gram217_checked box27031_3_gram222_checked

def box27031_3_gram204 : Tree 12 := .split 0 0x0 0 10 (-62473175381809) box27031_3_gram205 box27031_3_gram216
private theorem box27031_3_gram204_checked : box27031_3_gram204.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram134_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram204_run box27031_3_gram204_left_eq box27031_3_gram204_right_eq box27031_3_gram205_checked box27031_3_gram216_checked

def box27031_3_gram134 : Tree 12 := .split 1 0x7120 4 7 (-111046945961444) box27031_3_gram135 box27031_3_gram204
theorem box27031_3_gram134_checked : box27031_3_gram134.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram133_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram134_run box27031_3_gram134_left_eq box27031_3_gram134_right_eq box27031_3_gram135_checked box27031_3_gram204_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
