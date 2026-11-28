module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.Bounds

/-! # Gram checks for row 27031 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_4_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram131_left.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_4_gram132_run0 : Option (Grid 12) := box27031_4_gram132_run0Rows.map Grid.ofRows
private theorem box27031_4_gram132_run0_eq : (box27031_4_gram131_left.bind (run row27031Orientation.signs 1 0x7120)) = box27031_4_gram132_run0 := by decide +kernel

private theorem box27031_4_gram132_run : box27031_4_gram131_left.bind (run row27031Orientation.signs 1 0x7120) = box27031_4_gram132_run0 :=
  box27031_4_gram132_run0_eq

private def box27031_4_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram132_run0 0 0 4 7 (-111770001300544) false).map Grid.toRows)
private def box27031_4_gram132_left : Option (Grid 12) := box27031_4_gram132_leftRows.map Grid.ofRows
private theorem box27031_4_gram132_left_eq : splitChild? row27031Orientation.signs box27031_4_gram132_run0 0 0 4 7 (-111770001300544) false = box27031_4_gram132_left := by decide +kernel

private def box27031_4_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram132_run0 0 0 4 7 (-111770001300544) true).map Grid.toRows)
private def box27031_4_gram132_right : Option (Grid 12) := box27031_4_gram132_rightRows.map Grid.ofRows
private theorem box27031_4_gram132_right_eq : splitChild? row27031Orientation.signs box27031_4_gram132_run0 0 0 4 7 (-111770001300544) true = box27031_4_gram132_right := by decide +kernel

private def box27031_4_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram132_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_4_gram133_run0 : Option (Grid 12) := box27031_4_gram133_run0Rows.map Grid.ofRows
private theorem box27031_4_gram133_run0_eq : (box27031_4_gram132_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_4_gram133_run0 := by decide +kernel

private theorem box27031_4_gram133_run : box27031_4_gram132_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_4_gram133_run0 :=
  box27031_4_gram133_run0_eq

private def box27031_4_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram133_run0 0 0 0 10 (-63135425826828) false).map Grid.toRows)
private def box27031_4_gram133_left : Option (Grid 12) := box27031_4_gram133_leftRows.map Grid.ofRows
private theorem box27031_4_gram133_left_eq : splitChild? row27031Orientation.signs box27031_4_gram133_run0 0 0 0 10 (-63135425826828) false = box27031_4_gram133_left := by decide +kernel

private def box27031_4_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram133_run0 0 0 0 10 (-63135425826828) true).map Grid.toRows)
private def box27031_4_gram133_right : Option (Grid 12) := box27031_4_gram133_rightRows.map Grid.ofRows
private theorem box27031_4_gram133_right_eq : splitChild? row27031Orientation.signs box27031_4_gram133_run0 0 0 0 10 (-63135425826828) true = box27031_4_gram133_right := by decide +kernel

private theorem box27031_4_gram134_run : box27031_4_gram133_left.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram133_left :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram133_left

private def box27031_4_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram133_left 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box27031_4_gram134_left : Option (Grid 12) := box27031_4_gram134_leftRows.map Grid.ofRows
private theorem box27031_4_gram134_left_eq : splitChild? row27031Orientation.signs box27031_4_gram133_left 0 0 0 7 (64837470614226) false = box27031_4_gram134_left := by decide +kernel

private def box27031_4_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram133_left 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box27031_4_gram134_right : Option (Grid 12) := box27031_4_gram134_rightRows.map Grid.ofRows
private theorem box27031_4_gram134_right_eq : splitChild? row27031Orientation.signs box27031_4_gram133_left 0 0 0 7 (64837470614226) true = box27031_4_gram134_right := by decide +kernel

private def box27031_4_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram134_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_4_gram135_run0 : Option (Grid 12) := box27031_4_gram135_run0Rows.map Grid.ofRows
private theorem box27031_4_gram135_run0_eq : (box27031_4_gram134_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_4_gram135_run0 := by decide +kernel

private theorem box27031_4_gram135_run : box27031_4_gram134_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_4_gram135_run0 :=
  box27031_4_gram135_run0_eq

private def box27031_4_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram135_run0 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box27031_4_gram135_left : Option (Grid 12) := box27031_4_gram135_leftRows.map Grid.ofRows
private theorem box27031_4_gram135_left_eq : splitChild? row27031Orientation.signs box27031_4_gram135_run0 0 0 4 7 (-158702531986861) false = box27031_4_gram135_left := by decide +kernel

private def box27031_4_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram135_run0 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box27031_4_gram135_right : Option (Grid 12) := box27031_4_gram135_rightRows.map Grid.ofRows
private theorem box27031_4_gram135_right_eq : splitChild? row27031Orientation.signs box27031_4_gram135_run0 0 0 4 7 (-158702531986861) true = box27031_4_gram135_right := by decide +kernel

private def box27031_4_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram135_left.bind (run row27031Orientation.signs 5 0x90419174a49771947140))).map Grid.toRows)
private def box27031_4_gram136_run0 : Option (Grid 12) := box27031_4_gram136_run0Rows.map Grid.ofRows
private theorem box27031_4_gram136_run0_eq : (box27031_4_gram135_left.bind (run row27031Orientation.signs 5 0x90419174a49771947140)) = box27031_4_gram136_run0 := by decide +kernel

private theorem box27031_4_gram136_run : box27031_4_gram135_left.bind (run row27031Orientation.signs 5 0x90419174a49771947140) = box27031_4_gram136_run0 :=
  box27031_4_gram136_run0_eq

private def box27031_4_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram136_run0 0 0 0 10 (-86885365301220) false).map Grid.toRows)
private def box27031_4_gram136_left : Option (Grid 12) := box27031_4_gram136_leftRows.map Grid.ofRows
private theorem box27031_4_gram136_left_eq : splitChild? row27031Orientation.signs box27031_4_gram136_run0 0 0 0 10 (-86885365301220) false = box27031_4_gram136_left := by decide +kernel

private def box27031_4_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram136_run0 0 0 0 10 (-86885365301220) true).map Grid.toRows)
private def box27031_4_gram136_right : Option (Grid 12) := box27031_4_gram136_rightRows.map Grid.ofRows
private theorem box27031_4_gram136_right_eq : splitChild? row27031Orientation.signs box27031_4_gram136_run0 0 0 0 10 (-86885365301220) true = box27031_4_gram136_right := by decide +kernel

private def box27031_4_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram136_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_4_gram137_run0 : Option (Grid 12) := box27031_4_gram137_run0Rows.map Grid.ofRows
private theorem box27031_4_gram137_run0_eq : (box27031_4_gram136_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_4_gram137_run0 := by decide +kernel

private theorem box27031_4_gram137_run : box27031_4_gram136_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_4_gram137_run0 :=
  box27031_4_gram137_run0_eq

private def box27031_4_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram137_run0 0 0 0 7 (41371205271068) false).map Grid.toRows)
private def box27031_4_gram137_left : Option (Grid 12) := box27031_4_gram137_leftRows.map Grid.ofRows
private theorem box27031_4_gram137_left_eq : splitChild? row27031Orientation.signs box27031_4_gram137_run0 0 0 0 7 (41371205271068) false = box27031_4_gram137_left := by decide +kernel

private def box27031_4_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram137_run0 0 0 0 7 (41371205271068) true).map Grid.toRows)
private def box27031_4_gram137_right : Option (Grid 12) := box27031_4_gram137_rightRows.map Grid.ofRows
private theorem box27031_4_gram137_right_eq : splitChild? row27031Orientation.signs box27031_4_gram137_run0 0 0 0 7 (41371205271068) true = box27031_4_gram137_right := by decide +kernel

private theorem box27031_4_gram138_run : box27031_4_gram137_left.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram137_left :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram137_left

private def box27031_4_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram137_left 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram138_left : Option (Grid 12) := box27031_4_gram138_leftRows.map Grid.ofRows
private theorem box27031_4_gram138_left_eq : splitChild? row27031Orientation.signs box27031_4_gram137_left 0 0 4 7 (-182168797330019) false = box27031_4_gram138_left := by decide +kernel

private def box27031_4_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram137_left 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram138_right : Option (Grid 12) := box27031_4_gram138_rightRows.map Grid.ofRows
private theorem box27031_4_gram138_right_eq : splitChild? row27031Orientation.signs box27031_4_gram137_left 0 0 4 7 (-182168797330019) true = box27031_4_gram138_right := by decide +kernel

private def box27031_4_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram138_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_4_gram139_run0 : Option (Grid 12) := box27031_4_gram139_run0Rows.map Grid.ofRows
private theorem box27031_4_gram139_run0_eq : (box27031_4_gram138_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_4_gram139_run0 := by decide +kernel

private theorem box27031_4_gram139_run : box27031_4_gram138_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_4_gram139_run0 :=
  box27031_4_gram139_run0_eq

def box27031_4_gram139 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_4_gram139_checked : box27031_4_gram139.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram138_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram139_run (by decide +kernel)

private def box27031_4_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram138_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_4_gram140_run0 : Option (Grid 12) := box27031_4_gram140_run0Rows.map Grid.ofRows
private theorem box27031_4_gram140_run0_eq : (box27031_4_gram138_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_4_gram140_run0 := by decide +kernel

private theorem box27031_4_gram140_run : box27031_4_gram138_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_4_gram140_run0 :=
  box27031_4_gram140_run0_eq

def box27031_4_gram140 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_4_gram140_checked : box27031_4_gram140.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram138_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram140_run (by decide +kernel)

def box27031_4_gram138 : Tree 12 := .split 0 0x0 4 7 (-182168797330019) box27031_4_gram139 box27031_4_gram140
private theorem box27031_4_gram138_checked : box27031_4_gram138.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram137_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram138_run box27031_4_gram138_left_eq box27031_4_gram138_right_eq box27031_4_gram139_checked box27031_4_gram140_checked

private theorem box27031_4_gram141_run : box27031_4_gram137_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram137_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram137_right

private def box27031_4_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram137_right 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram141_left : Option (Grid 12) := box27031_4_gram141_leftRows.map Grid.ofRows
private theorem box27031_4_gram141_left_eq : splitChild? row27031Orientation.signs box27031_4_gram137_right 0 0 4 7 (-182168797330019) false = box27031_4_gram141_left := by decide +kernel

private def box27031_4_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram137_right 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram141_right : Option (Grid 12) := box27031_4_gram141_rightRows.map Grid.ofRows
private theorem box27031_4_gram141_right_eq : splitChild? row27031Orientation.signs box27031_4_gram137_right 0 0 4 7 (-182168797330019) true = box27031_4_gram141_right := by decide +kernel

private def box27031_4_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram141_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_4_gram142_run0 : Option (Grid 12) := box27031_4_gram142_run0Rows.map Grid.ofRows
private theorem box27031_4_gram142_run0_eq : (box27031_4_gram141_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_4_gram142_run0 := by decide +kernel

private theorem box27031_4_gram142_run : box27031_4_gram141_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_4_gram142_run0 :=
  box27031_4_gram142_run0_eq

def box27031_4_gram142 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_4_gram142_checked : box27031_4_gram142.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram141_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram142_run (by decide +kernel)

private def box27031_4_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram141_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_4_gram143_run0 : Option (Grid 12) := box27031_4_gram143_run0Rows.map Grid.ofRows
private theorem box27031_4_gram143_run0_eq : (box27031_4_gram141_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_4_gram143_run0 := by decide +kernel

private theorem box27031_4_gram143_run : box27031_4_gram141_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_4_gram143_run0 :=
  box27031_4_gram143_run0_eq

def box27031_4_gram143 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_4_gram143_checked : box27031_4_gram143.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram141_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram143_run (by decide +kernel)

def box27031_4_gram141 : Tree 12 := .split 0 0x0 4 7 (-182168797330019) box27031_4_gram142 box27031_4_gram143
private theorem box27031_4_gram141_checked : box27031_4_gram141.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram137_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram141_run box27031_4_gram141_left_eq box27031_4_gram141_right_eq box27031_4_gram142_checked box27031_4_gram143_checked

def box27031_4_gram137 : Tree 12 := .split 1 0xa430 0 7 (41371205271068) box27031_4_gram138 box27031_4_gram141
private theorem box27031_4_gram137_checked : box27031_4_gram137.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram136_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram137_run box27031_4_gram137_left_eq box27031_4_gram137_right_eq box27031_4_gram138_checked box27031_4_gram141_checked

private def box27031_4_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram136_right.bind (run row27031Orientation.signs 2 0x90a7a430))).map Grid.toRows)
private def box27031_4_gram144_run0 : Option (Grid 12) := box27031_4_gram144_run0Rows.map Grid.ofRows
private theorem box27031_4_gram144_run0_eq : (box27031_4_gram136_right.bind (run row27031Orientation.signs 2 0x90a7a430)) = box27031_4_gram144_run0 := by decide +kernel

private theorem box27031_4_gram144_run : box27031_4_gram136_right.bind (run row27031Orientation.signs 2 0x90a7a430) = box27031_4_gram144_run0 :=
  box27031_4_gram144_run0_eq

private def box27031_4_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram144_run0 0 0 0 7 (41371205271068) false).map Grid.toRows)
private def box27031_4_gram144_left : Option (Grid 12) := box27031_4_gram144_leftRows.map Grid.ofRows
private theorem box27031_4_gram144_left_eq : splitChild? row27031Orientation.signs box27031_4_gram144_run0 0 0 0 7 (41371205271068) false = box27031_4_gram144_left := by decide +kernel

private def box27031_4_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram144_run0 0 0 0 7 (41371205271068) true).map Grid.toRows)
private def box27031_4_gram144_right : Option (Grid 12) := box27031_4_gram144_rightRows.map Grid.ofRows
private theorem box27031_4_gram144_right_eq : splitChild? row27031Orientation.signs box27031_4_gram144_run0 0 0 0 7 (41371205271068) true = box27031_4_gram144_right := by decide +kernel

private def box27031_4_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram144_left.bind (run row27031Orientation.signs 5 0xa094a974a07474a0a470))).map Grid.toRows)
private def box27031_4_gram145_run0 : Option (Grid 12) := box27031_4_gram145_run0Rows.map Grid.ofRows
private theorem box27031_4_gram145_run0_eq : (box27031_4_gram144_left.bind (run row27031Orientation.signs 5 0xa094a974a07474a0a470)) = box27031_4_gram145_run0 := by decide +kernel

private theorem box27031_4_gram145_run : box27031_4_gram144_left.bind (run row27031Orientation.signs 5 0xa094a974a07474a0a470) = box27031_4_gram145_run0 :=
  box27031_4_gram145_run0_eq

def box27031_4_gram145 : Tree 12 := .close 5 0xa094a974a07474a0a470
private theorem box27031_4_gram145_checked : box27031_4_gram145.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram144_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram145_run (by decide +kernel)

private def box27031_4_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram144_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470))).map Grid.toRows)
private def box27031_4_gram146_run0 : Option (Grid 12) := box27031_4_gram146_run0Rows.map Grid.ofRows
private theorem box27031_4_gram146_run0_eq : (box27031_4_gram144_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470)) = box27031_4_gram146_run0 := by decide +kernel

private theorem box27031_4_gram146_run : box27031_4_gram144_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470) = box27031_4_gram146_run0 :=
  box27031_4_gram146_run0_eq

def box27031_4_gram146 : Tree 12 := .close 5 0x109790a4a97474a0a470
private theorem box27031_4_gram146_checked : box27031_4_gram146.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram144_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram146_run (by decide +kernel)

def box27031_4_gram144 : Tree 12 := .split 2 0x90a7a430 0 7 (41371205271068) box27031_4_gram145 box27031_4_gram146
private theorem box27031_4_gram144_checked : box27031_4_gram144.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram136_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram144_run box27031_4_gram144_left_eq box27031_4_gram144_right_eq box27031_4_gram145_checked box27031_4_gram146_checked

def box27031_4_gram136 : Tree 12 := .split 5 0x90419174a49771947140 0 10 (-86885365301220) box27031_4_gram137 box27031_4_gram144
private theorem box27031_4_gram136_checked : box27031_4_gram136.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram135_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram136_run box27031_4_gram136_left_eq box27031_4_gram136_right_eq box27031_4_gram137_checked box27031_4_gram144_checked

private theorem box27031_4_gram147_run : box27031_4_gram135_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram135_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram135_right

private def box27031_4_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram135_right 0 0 0 10 (-86885365301220) false).map Grid.toRows)
private def box27031_4_gram147_left : Option (Grid 12) := box27031_4_gram147_leftRows.map Grid.ofRows
private theorem box27031_4_gram147_left_eq : splitChild? row27031Orientation.signs box27031_4_gram135_right 0 0 0 10 (-86885365301220) false = box27031_4_gram147_left := by decide +kernel

private def box27031_4_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram135_right 0 0 0 10 (-86885365301220) true).map Grid.toRows)
private def box27031_4_gram147_right : Option (Grid 12) := box27031_4_gram147_rightRows.map Grid.ofRows
private theorem box27031_4_gram147_right_eq : splitChild? row27031Orientation.signs box27031_4_gram135_right 0 0 0 10 (-86885365301220) true = box27031_4_gram147_right := by decide +kernel

private def box27031_4_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram147_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_4_gram148_run0 : Option (Grid 12) := box27031_4_gram148_run0Rows.map Grid.ofRows
private theorem box27031_4_gram148_run0_eq : (box27031_4_gram147_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_4_gram148_run0 := by decide +kernel

private theorem box27031_4_gram148_run : box27031_4_gram147_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_4_gram148_run0 :=
  box27031_4_gram148_run0_eq

private def box27031_4_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram148_run0 0 0 4 7 (-135236266643703) false).map Grid.toRows)
private def box27031_4_gram148_left : Option (Grid 12) := box27031_4_gram148_leftRows.map Grid.ofRows
private theorem box27031_4_gram148_left_eq : splitChild? row27031Orientation.signs box27031_4_gram148_run0 0 0 4 7 (-135236266643703) false = box27031_4_gram148_left := by decide +kernel

private def box27031_4_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram148_run0 0 0 4 7 (-135236266643703) true).map Grid.toRows)
private def box27031_4_gram148_right : Option (Grid 12) := box27031_4_gram148_rightRows.map Grid.ofRows
private theorem box27031_4_gram148_right_eq : splitChild? row27031Orientation.signs box27031_4_gram148_run0 0 0 4 7 (-135236266643703) true = box27031_4_gram148_right := by decide +kernel

private def box27031_4_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram148_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_4_gram149_run0 : Option (Grid 12) := box27031_4_gram149_run0Rows.map Grid.ofRows
private theorem box27031_4_gram149_run0_eq : (box27031_4_gram148_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_4_gram149_run0 := by decide +kernel

private theorem box27031_4_gram149_run : box27031_4_gram148_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_4_gram149_run0 :=
  box27031_4_gram149_run0_eq

def box27031_4_gram149 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_4_gram149_checked : box27031_4_gram149.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram148_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram149_run (by decide +kernel)

private def box27031_4_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram148_right.bind (run row27031Orientation.signs 6 0x40a7a4717140713073417140))).map Grid.toRows)
private def box27031_4_gram150_run0 : Option (Grid 12) := box27031_4_gram150_run0Rows.map Grid.ofRows
private theorem box27031_4_gram150_run0_eq : (box27031_4_gram148_right.bind (run row27031Orientation.signs 6 0x40a7a4717140713073417140)) = box27031_4_gram150_run0 := by decide +kernel

private theorem box27031_4_gram150_run : box27031_4_gram148_right.bind (run row27031Orientation.signs 6 0x40a7a4717140713073417140) = box27031_4_gram150_run0 :=
  box27031_4_gram150_run0_eq

def box27031_4_gram150 : Tree 12 := .close 6 0x40a7a4717140713073417140
private theorem box27031_4_gram150_checked : box27031_4_gram150.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram148_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram150_run (by decide +kernel)

def box27031_4_gram148 : Tree 12 := .split 1 0xa130 4 7 (-135236266643703) box27031_4_gram149 box27031_4_gram150
private theorem box27031_4_gram148_checked : box27031_4_gram148.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram147_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram148_run box27031_4_gram148_left_eq box27031_4_gram148_right_eq box27031_4_gram149_checked box27031_4_gram150_checked

private def box27031_4_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram147_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_4_gram151_run0 : Option (Grid 12) := box27031_4_gram151_run0Rows.map Grid.ofRows
private theorem box27031_4_gram151_run0_eq : (box27031_4_gram147_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_4_gram151_run0 := by decide +kernel

private theorem box27031_4_gram151_run : box27031_4_gram147_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_4_gram151_run0 :=
  box27031_4_gram151_run0_eq

private def box27031_4_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram151_run0 0 0 4 7 (-135236266643703) false).map Grid.toRows)
private def box27031_4_gram151_left : Option (Grid 12) := box27031_4_gram151_leftRows.map Grid.ofRows
private theorem box27031_4_gram151_left_eq : splitChild? row27031Orientation.signs box27031_4_gram151_run0 0 0 4 7 (-135236266643703) false = box27031_4_gram151_left := by decide +kernel

private def box27031_4_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram151_run0 0 0 4 7 (-135236266643703) true).map Grid.toRows)
private def box27031_4_gram151_right : Option (Grid 12) := box27031_4_gram151_rightRows.map Grid.ofRows
private theorem box27031_4_gram151_right_eq : splitChild? row27031Orientation.signs box27031_4_gram151_run0 0 0 4 7 (-135236266643703) true = box27031_4_gram151_right := by decide +kernel

private def box27031_4_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram151_left.bind (run row27031Orientation.signs 2 0xa497a470))).map Grid.toRows)
private def box27031_4_gram152_run0 : Option (Grid 12) := box27031_4_gram152_run0Rows.map Grid.ofRows
private theorem box27031_4_gram152_run0_eq : (box27031_4_gram151_left.bind (run row27031Orientation.signs 2 0xa497a470)) = box27031_4_gram152_run0 := by decide +kernel

private theorem box27031_4_gram152_run : box27031_4_gram151_left.bind (run row27031Orientation.signs 2 0xa497a470) = box27031_4_gram152_run0 :=
  box27031_4_gram152_run0_eq

def box27031_4_gram152 : Tree 12 := .close 2 0xa497a470
private theorem box27031_4_gram152_checked : box27031_4_gram152.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram151_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram152_run (by decide +kernel)

private def box27031_4_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram151_right.bind (run row27031Orientation.signs 2 0xa074a470))).map Grid.toRows)
private def box27031_4_gram153_run0 : Option (Grid 12) := box27031_4_gram153_run0Rows.map Grid.ofRows
private theorem box27031_4_gram153_run0_eq : (box27031_4_gram151_right.bind (run row27031Orientation.signs 2 0xa074a470)) = box27031_4_gram153_run0 := by decide +kernel

private theorem box27031_4_gram153_run : box27031_4_gram151_right.bind (run row27031Orientation.signs 2 0xa074a470) = box27031_4_gram153_run0 :=
  box27031_4_gram153_run0_eq

def box27031_4_gram153 : Tree 12 := .close 2 0xa074a470
private theorem box27031_4_gram153_checked : box27031_4_gram153.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram151_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram153_run (by decide +kernel)

def box27031_4_gram151 : Tree 12 := .split 1 0xa430 4 7 (-135236266643703) box27031_4_gram152 box27031_4_gram153
private theorem box27031_4_gram151_checked : box27031_4_gram151.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram147_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram151_run box27031_4_gram151_left_eq box27031_4_gram151_right_eq box27031_4_gram152_checked box27031_4_gram153_checked

def box27031_4_gram147 : Tree 12 := .split 0 0x0 0 10 (-86885365301220) box27031_4_gram148 box27031_4_gram151
private theorem box27031_4_gram147_checked : box27031_4_gram147.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram135_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram147_run box27031_4_gram147_left_eq box27031_4_gram147_right_eq box27031_4_gram148_checked box27031_4_gram151_checked

def box27031_4_gram135 : Tree 12 := .split 1 0x7340 4 7 (-158702531986861) box27031_4_gram136 box27031_4_gram147
private theorem box27031_4_gram135_checked : box27031_4_gram135.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram134_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram135_run box27031_4_gram135_left_eq box27031_4_gram135_right_eq box27031_4_gram136_checked box27031_4_gram147_checked

private def box27031_4_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram134_right.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_4_gram154_run0 : Option (Grid 12) := box27031_4_gram154_run0Rows.map Grid.ofRows
private theorem box27031_4_gram154_run0_eq : (box27031_4_gram134_right.bind (run row27031Orientation.signs 1 0x7340)) = box27031_4_gram154_run0 := by decide +kernel

private theorem box27031_4_gram154_run : box27031_4_gram134_right.bind (run row27031Orientation.signs 1 0x7340) = box27031_4_gram154_run0 :=
  box27031_4_gram154_run0_eq

private def box27031_4_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram154_run0 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box27031_4_gram154_left : Option (Grid 12) := box27031_4_gram154_leftRows.map Grid.ofRows
private theorem box27031_4_gram154_left_eq : splitChild? row27031Orientation.signs box27031_4_gram154_run0 0 0 4 7 (-158702531986861) false = box27031_4_gram154_left := by decide +kernel

private def box27031_4_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram154_run0 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box27031_4_gram154_right : Option (Grid 12) := box27031_4_gram154_rightRows.map Grid.ofRows
private theorem box27031_4_gram154_right_eq : splitChild? row27031Orientation.signs box27031_4_gram154_run0 0 0 4 7 (-158702531986861) true = box27031_4_gram154_right := by decide +kernel

private def box27031_4_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram154_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_4_gram155_run0 : Option (Grid 12) := box27031_4_gram155_run0Rows.map Grid.ofRows
private theorem box27031_4_gram155_run0_eq : (box27031_4_gram154_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_4_gram155_run0 := by decide +kernel

private theorem box27031_4_gram155_run : box27031_4_gram154_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_4_gram155_run0 :=
  box27031_4_gram155_run0_eq

private def box27031_4_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram155_run0 0 0 0 10 (-86885365301220) false).map Grid.toRows)
private def box27031_4_gram155_left : Option (Grid 12) := box27031_4_gram155_leftRows.map Grid.ofRows
private theorem box27031_4_gram155_left_eq : splitChild? row27031Orientation.signs box27031_4_gram155_run0 0 0 0 10 (-86885365301220) false = box27031_4_gram155_left := by decide +kernel

private def box27031_4_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram155_run0 0 0 0 10 (-86885365301220) true).map Grid.toRows)
private def box27031_4_gram155_right : Option (Grid 12) := box27031_4_gram155_rightRows.map Grid.ofRows
private theorem box27031_4_gram155_right_eq : splitChild? row27031Orientation.signs box27031_4_gram155_run0 0 0 0 10 (-86885365301220) true = box27031_4_gram155_right := by decide +kernel

private def box27031_4_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram155_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_4_gram156_run0 : Option (Grid 12) := box27031_4_gram156_run0Rows.map Grid.ofRows
private theorem box27031_4_gram156_run0_eq : (box27031_4_gram155_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_4_gram156_run0 := by decide +kernel

private theorem box27031_4_gram156_run : box27031_4_gram155_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_4_gram156_run0 :=
  box27031_4_gram156_run0_eq

private def box27031_4_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram156_run0 0 0 0 7 (88303735957384) false).map Grid.toRows)
private def box27031_4_gram156_left : Option (Grid 12) := box27031_4_gram156_leftRows.map Grid.ofRows
private theorem box27031_4_gram156_left_eq : splitChild? row27031Orientation.signs box27031_4_gram156_run0 0 0 0 7 (88303735957384) false = box27031_4_gram156_left := by decide +kernel

private def box27031_4_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram156_run0 0 0 0 7 (88303735957384) true).map Grid.toRows)
private def box27031_4_gram156_right : Option (Grid 12) := box27031_4_gram156_rightRows.map Grid.ofRows
private theorem box27031_4_gram156_right_eq : splitChild? row27031Orientation.signs box27031_4_gram156_run0 0 0 0 7 (88303735957384) true = box27031_4_gram156_right := by decide +kernel

private theorem box27031_4_gram157_run : box27031_4_gram156_left.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram156_left :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram156_left

private def box27031_4_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram156_left 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram157_left : Option (Grid 12) := box27031_4_gram157_leftRows.map Grid.ofRows
private theorem box27031_4_gram157_left_eq : splitChild? row27031Orientation.signs box27031_4_gram156_left 0 0 4 7 (-182168797330019) false = box27031_4_gram157_left := by decide +kernel

private def box27031_4_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram156_left 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram157_right : Option (Grid 12) := box27031_4_gram157_rightRows.map Grid.ofRows
private theorem box27031_4_gram157_right_eq : splitChild? row27031Orientation.signs box27031_4_gram156_left 0 0 4 7 (-182168797330019) true = box27031_4_gram157_right := by decide +kernel

private def box27031_4_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram157_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_4_gram158_run0 : Option (Grid 12) := box27031_4_gram158_run0Rows.map Grid.ofRows
private theorem box27031_4_gram158_run0_eq : (box27031_4_gram157_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_4_gram158_run0 := by decide +kernel

private theorem box27031_4_gram158_run : box27031_4_gram157_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_4_gram158_run0 :=
  box27031_4_gram158_run0_eq

def box27031_4_gram158 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_4_gram158_checked : box27031_4_gram158.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram157_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram158_run (by decide +kernel)

private def box27031_4_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram157_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_4_gram159_run0 : Option (Grid 12) := box27031_4_gram159_run0Rows.map Grid.ofRows
private theorem box27031_4_gram159_run0_eq : (box27031_4_gram157_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_4_gram159_run0 := by decide +kernel

private theorem box27031_4_gram159_run : box27031_4_gram157_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_4_gram159_run0 :=
  box27031_4_gram159_run0_eq

def box27031_4_gram159 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_4_gram159_checked : box27031_4_gram159.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram157_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram159_run (by decide +kernel)

def box27031_4_gram157 : Tree 12 := .split 0 0x0 4 7 (-182168797330019) box27031_4_gram158 box27031_4_gram159
private theorem box27031_4_gram157_checked : box27031_4_gram157.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram156_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram157_run box27031_4_gram157_left_eq box27031_4_gram157_right_eq box27031_4_gram158_checked box27031_4_gram159_checked

private def box27031_4_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram156_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_4_gram160_run0 : Option (Grid 12) := box27031_4_gram160_run0Rows.map Grid.ofRows
private theorem box27031_4_gram160_run0_eq : (box27031_4_gram156_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_4_gram160_run0 := by decide +kernel

private theorem box27031_4_gram160_run : box27031_4_gram156_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_4_gram160_run0 :=
  box27031_4_gram160_run0_eq

private def box27031_4_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram160_run0 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram160_left : Option (Grid 12) := box27031_4_gram160_leftRows.map Grid.ofRows
private theorem box27031_4_gram160_left_eq : splitChild? row27031Orientation.signs box27031_4_gram160_run0 0 0 4 7 (-182168797330019) false = box27031_4_gram160_left := by decide +kernel

private def box27031_4_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram160_run0 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram160_right : Option (Grid 12) := box27031_4_gram160_rightRows.map Grid.ofRows
private theorem box27031_4_gram160_right_eq : splitChild? row27031Orientation.signs box27031_4_gram160_run0 0 0 4 7 (-182168797330019) true = box27031_4_gram160_right := by decide +kernel

private def box27031_4_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram160_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194))).map Grid.toRows)
private def box27031_4_gram161_run0 : Option (Grid 12) := box27031_4_gram161_run0Rows.map Grid.ofRows
private theorem box27031_4_gram161_run0_eq : (box27031_4_gram160_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194)) = box27031_4_gram161_run0 := by decide +kernel

private theorem box27031_4_gram161_run : box27031_4_gram160_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194) = box27031_4_gram161_run0 :=
  box27031_4_gram161_run0_eq

def box27031_4_gram161 : Tree 12 := .close 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194
private theorem box27031_4_gram161_checked : box27031_4_gram161.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram160_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram161_run (by decide +kernel)

private def box27031_4_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram160_right.bind (run row27031Orientation.signs 12 0xa94292a1a97142a0a470a270a130a1749174a074a4717140))).map Grid.toRows)
private def box27031_4_gram162_run0 : Option (Grid 12) := box27031_4_gram162_run0Rows.map Grid.ofRows
private theorem box27031_4_gram162_run0_eq : (box27031_4_gram160_right.bind (run row27031Orientation.signs 12 0xa94292a1a97142a0a470a270a130a1749174a074a4717140)) = box27031_4_gram162_run0 := by decide +kernel

private theorem box27031_4_gram162_run : box27031_4_gram160_right.bind (run row27031Orientation.signs 12 0xa94292a1a97142a0a470a270a130a1749174a074a4717140) = box27031_4_gram162_run0 :=
  box27031_4_gram162_run0_eq

def box27031_4_gram162 : Tree 12 := .close 12 0xa94292a1a97142a0a470a270a130a1749174a074a4717140
private theorem box27031_4_gram162_checked : box27031_4_gram162.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram160_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram162_run (by decide +kernel)

def box27031_4_gram160 : Tree 12 := .split 1 0xa270 4 7 (-182168797330019) box27031_4_gram161 box27031_4_gram162
private theorem box27031_4_gram160_checked : box27031_4_gram160.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram156_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram160_run box27031_4_gram160_left_eq box27031_4_gram160_right_eq box27031_4_gram161_checked box27031_4_gram162_checked

def box27031_4_gram156 : Tree 12 := .split 1 0xa130 0 7 (88303735957384) box27031_4_gram157 box27031_4_gram160
private theorem box27031_4_gram156_checked : box27031_4_gram156.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram155_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram156_run box27031_4_gram156_left_eq box27031_4_gram156_right_eq box27031_4_gram157_checked box27031_4_gram160_checked

private def box27031_4_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram155_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_4_gram163_run0 : Option (Grid 12) := box27031_4_gram163_run0Rows.map Grid.ofRows
private theorem box27031_4_gram163_run0_eq : (box27031_4_gram155_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_4_gram163_run0 := by decide +kernel

private theorem box27031_4_gram163_run : box27031_4_gram155_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_4_gram163_run0 :=
  box27031_4_gram163_run0_eq

private def box27031_4_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram163_run0 0 0 0 7 (88303735957384) false).map Grid.toRows)
private def box27031_4_gram163_left : Option (Grid 12) := box27031_4_gram163_leftRows.map Grid.ofRows
private theorem box27031_4_gram163_left_eq : splitChild? row27031Orientation.signs box27031_4_gram163_run0 0 0 0 7 (88303735957384) false = box27031_4_gram163_left := by decide +kernel

private def box27031_4_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram163_run0 0 0 0 7 (88303735957384) true).map Grid.toRows)
private def box27031_4_gram163_right : Option (Grid 12) := box27031_4_gram163_rightRows.map Grid.ofRows
private theorem box27031_4_gram163_right_eq : splitChild? row27031Orientation.signs box27031_4_gram163_run0 0 0 0 7 (88303735957384) true = box27031_4_gram163_right := by decide +kernel

private def box27031_4_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram163_left.bind (run row27031Orientation.signs 3 0x904191747140))).map Grid.toRows)
private def box27031_4_gram164_run0 : Option (Grid 12) := box27031_4_gram164_run0Rows.map Grid.ofRows
private theorem box27031_4_gram164_run0_eq : (box27031_4_gram163_left.bind (run row27031Orientation.signs 3 0x904191747140)) = box27031_4_gram164_run0 := by decide +kernel

private theorem box27031_4_gram164_run : box27031_4_gram163_left.bind (run row27031Orientation.signs 3 0x904191747140) = box27031_4_gram164_run0 :=
  box27031_4_gram164_run0_eq

private def box27031_4_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram164_run0 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram164_left : Option (Grid 12) := box27031_4_gram164_leftRows.map Grid.ofRows
private theorem box27031_4_gram164_left_eq : splitChild? row27031Orientation.signs box27031_4_gram164_run0 0 0 4 7 (-182168797330019) false = box27031_4_gram164_left := by decide +kernel

private def box27031_4_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram164_run0 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram164_right : Option (Grid 12) := box27031_4_gram164_rightRows.map Grid.ofRows
private theorem box27031_4_gram164_right_eq : splitChild? row27031Orientation.signs box27031_4_gram164_run0 0 0 4 7 (-182168797330019) true = box27031_4_gram164_right := by decide +kernel

private def box27031_4_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram164_left.bind (run row27031Orientation.signs 5 0xa94090a7a497a974a470))).map Grid.toRows)
private def box27031_4_gram165_run0 : Option (Grid 12) := box27031_4_gram165_run0Rows.map Grid.ofRows
private theorem box27031_4_gram165_run0_eq : (box27031_4_gram164_left.bind (run row27031Orientation.signs 5 0xa94090a7a497a974a470)) = box27031_4_gram165_run0 := by decide +kernel

private theorem box27031_4_gram165_run : box27031_4_gram164_left.bind (run row27031Orientation.signs 5 0xa94090a7a497a974a470) = box27031_4_gram165_run0 :=
  box27031_4_gram165_run0_eq

def box27031_4_gram165 : Tree 12 := .close 5 0xa94090a7a497a974a470
private theorem box27031_4_gram165_checked : box27031_4_gram165.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram164_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram165_run (by decide +kernel)

private def box27031_4_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram164_right.bind (run row27031Orientation.signs 1 0xa470))).map Grid.toRows)
private def box27031_4_gram166_run0 : Option (Grid 12) := box27031_4_gram166_run0Rows.map Grid.ofRows
private theorem box27031_4_gram166_run0_eq : (box27031_4_gram164_right.bind (run row27031Orientation.signs 1 0xa470)) = box27031_4_gram166_run0 := by decide +kernel

private theorem box27031_4_gram166_run : box27031_4_gram164_right.bind (run row27031Orientation.signs 1 0xa470) = box27031_4_gram166_run0 :=
  box27031_4_gram166_run0_eq

def box27031_4_gram166 : Tree 12 := .close 1 0xa470
private theorem box27031_4_gram166_checked : box27031_4_gram166.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram164_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram166_run (by decide +kernel)

def box27031_4_gram164 : Tree 12 := .split 3 0x904191747140 4 7 (-182168797330019) box27031_4_gram165 box27031_4_gram166
private theorem box27031_4_gram164_checked : box27031_4_gram164.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram163_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram164_run box27031_4_gram164_left_eq box27031_4_gram164_right_eq box27031_4_gram165_checked box27031_4_gram166_checked

private def box27031_4_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram163_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_4_gram167_run0 : Option (Grid 12) := box27031_4_gram167_run0Rows.map Grid.ofRows
private theorem box27031_4_gram167_run0_eq : (box27031_4_gram163_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_4_gram167_run0 := by decide +kernel

private theorem box27031_4_gram167_run : box27031_4_gram163_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_4_gram167_run0 :=
  box27031_4_gram167_run0_eq

private def box27031_4_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram167_run0 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram167_left : Option (Grid 12) := box27031_4_gram167_leftRows.map Grid.ofRows
private theorem box27031_4_gram167_left_eq : splitChild? row27031Orientation.signs box27031_4_gram167_run0 0 0 4 7 (-182168797330019) false = box27031_4_gram167_left := by decide +kernel

private def box27031_4_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram167_run0 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram167_right : Option (Grid 12) := box27031_4_gram167_rightRows.map Grid.ofRows
private theorem box27031_4_gram167_right_eq : splitChild? row27031Orientation.signs box27031_4_gram167_run0 0 0 4 7 (-182168797330019) true = box27031_4_gram167_right := by decide +kernel

private def box27031_4_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram167_left.bind (run row27031Orientation.signs 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194))).map Grid.toRows)
private def box27031_4_gram168_run0 : Option (Grid 12) := box27031_4_gram168_run0Rows.map Grid.ofRows
private theorem box27031_4_gram168_run0_eq : (box27031_4_gram167_left.bind (run row27031Orientation.signs 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194)) = box27031_4_gram168_run0 := by decide +kernel

private theorem box27031_4_gram168_run : box27031_4_gram167_left.bind (run row27031Orientation.signs 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194) = box27031_4_gram168_run0 :=
  box27031_4_gram168_run0_eq

def box27031_4_gram168 : Tree 12 := .close 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194
private theorem box27031_4_gram168_checked : box27031_4_gram168.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram167_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram168_run (by decide +kernel)

private def box27031_4_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram167_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_4_gram169_run0 : Option (Grid 12) := box27031_4_gram169_run0Rows.map Grid.ofRows
private theorem box27031_4_gram169_run0_eq : (box27031_4_gram167_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_4_gram169_run0 := by decide +kernel

private theorem box27031_4_gram169_run : box27031_4_gram167_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_4_gram169_run0 :=
  box27031_4_gram169_run0_eq

def box27031_4_gram169 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_4_gram169_checked : box27031_4_gram169.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram167_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram169_run (by decide +kernel)

def box27031_4_gram167 : Tree 12 := .split 2 0x90a7a270 4 7 (-182168797330019) box27031_4_gram168 box27031_4_gram169
private theorem box27031_4_gram167_checked : box27031_4_gram167.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram163_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram167_run box27031_4_gram167_left_eq box27031_4_gram167_right_eq box27031_4_gram168_checked box27031_4_gram169_checked

def box27031_4_gram163 : Tree 12 := .split 1 0xa430 0 7 (88303735957384) box27031_4_gram164 box27031_4_gram167
private theorem box27031_4_gram163_checked : box27031_4_gram163.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram155_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram163_run box27031_4_gram163_left_eq box27031_4_gram163_right_eq box27031_4_gram164_checked box27031_4_gram167_checked

def box27031_4_gram155 : Tree 12 := .split 2 0xa4977194 0 10 (-86885365301220) box27031_4_gram156 box27031_4_gram163
private theorem box27031_4_gram155_checked : box27031_4_gram155.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram154_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram155_run box27031_4_gram155_left_eq box27031_4_gram155_right_eq box27031_4_gram156_checked box27031_4_gram163_checked

private theorem box27031_4_gram170_run : box27031_4_gram154_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram154_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram154_right

private def box27031_4_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram154_right 0 0 0 10 (-86885365301220) false).map Grid.toRows)
private def box27031_4_gram170_left : Option (Grid 12) := box27031_4_gram170_leftRows.map Grid.ofRows
private theorem box27031_4_gram170_left_eq : splitChild? row27031Orientation.signs box27031_4_gram154_right 0 0 0 10 (-86885365301220) false = box27031_4_gram170_left := by decide +kernel

private def box27031_4_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram154_right 0 0 0 10 (-86885365301220) true).map Grid.toRows)
private def box27031_4_gram170_right : Option (Grid 12) := box27031_4_gram170_rightRows.map Grid.ofRows
private theorem box27031_4_gram170_right_eq : splitChild? row27031Orientation.signs box27031_4_gram154_right 0 0 0 10 (-86885365301220) true = box27031_4_gram170_right := by decide +kernel

private def box27031_4_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram170_left.bind (run row27031Orientation.signs 5 0x213032a0a270a130a310))).map Grid.toRows)
private def box27031_4_gram171_run0 : Option (Grid 12) := box27031_4_gram171_run0Rows.map Grid.ofRows
private theorem box27031_4_gram171_run0_eq : (box27031_4_gram170_left.bind (run row27031Orientation.signs 5 0x213032a0a270a130a310)) = box27031_4_gram171_run0 := by decide +kernel

private theorem box27031_4_gram171_run : box27031_4_gram170_left.bind (run row27031Orientation.signs 5 0x213032a0a270a130a310) = box27031_4_gram171_run0 :=
  box27031_4_gram171_run0_eq

private def box27031_4_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram171_run0 0 0 0 7 (88303735957384) false).map Grid.toRows)
private def box27031_4_gram171_left : Option (Grid 12) := box27031_4_gram171_leftRows.map Grid.ofRows
private theorem box27031_4_gram171_left_eq : splitChild? row27031Orientation.signs box27031_4_gram171_run0 0 0 0 7 (88303735957384) false = box27031_4_gram171_left := by decide +kernel

private def box27031_4_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram171_run0 0 0 0 7 (88303735957384) true).map Grid.toRows)
private def box27031_4_gram171_right : Option (Grid 12) := box27031_4_gram171_rightRows.map Grid.ofRows
private theorem box27031_4_gram171_right_eq : splitChild? row27031Orientation.signs box27031_4_gram171_run0 0 0 0 7 (88303735957384) true = box27031_4_gram171_right := by decide +kernel

private def box27031_4_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram171_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270))).map Grid.toRows)
private def box27031_4_gram172_run0 : Option (Grid 12) := box27031_4_gram172_run0Rows.map Grid.ofRows
private theorem box27031_4_gram172_run0_eq : (box27031_4_gram171_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270)) = box27031_4_gram172_run0 := by decide +kernel

private theorem box27031_4_gram172_run : box27031_4_gram171_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270) = box27031_4_gram172_run0 :=
  box27031_4_gram172_run0_eq

private def box27031_4_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram172_run0 0 0 4 7 (-135236266643703) false).map Grid.toRows)
private def box27031_4_gram172_left : Option (Grid 12) := box27031_4_gram172_leftRows.map Grid.ofRows
private theorem box27031_4_gram172_left_eq : splitChild? row27031Orientation.signs box27031_4_gram172_run0 0 0 4 7 (-135236266643703) false = box27031_4_gram172_left := by decide +kernel

private def box27031_4_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram172_run0 0 0 4 7 (-135236266643703) true).map Grid.toRows)
private def box27031_4_gram172_right : Option (Grid 12) := box27031_4_gram172_rightRows.map Grid.ofRows
private theorem box27031_4_gram172_right_eq : splitChild? row27031Orientation.signs box27031_4_gram172_run0 0 0 4 7 (-135236266643703) true = box27031_4_gram172_right := by decide +kernel

private def box27031_4_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram172_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270))).map Grid.toRows)
private def box27031_4_gram173_run0 : Option (Grid 12) := box27031_4_gram173_run0Rows.map Grid.ofRows
private theorem box27031_4_gram173_run0_eq : (box27031_4_gram172_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270)) = box27031_4_gram173_run0 := by decide +kernel

private theorem box27031_4_gram173_run : box27031_4_gram172_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270) = box27031_4_gram173_run0 :=
  box27031_4_gram173_run0_eq

def box27031_4_gram173 : Tree 12 := .close 4 0x742042a7a4974270
private theorem box27031_4_gram173_checked : box27031_4_gram173.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram172_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram173_run (by decide +kernel)

private def box27031_4_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram172_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_4_gram174_run0 : Option (Grid 12) := box27031_4_gram174_run0Rows.map Grid.ofRows
private theorem box27031_4_gram174_run0_eq : (box27031_4_gram172_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_4_gram174_run0 := by decide +kernel

private theorem box27031_4_gram174_run : box27031_4_gram172_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_4_gram174_run0 :=
  box27031_4_gram174_run0_eq

def box27031_4_gram174 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_4_gram174_checked : box27031_4_gram174.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram172_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram174_run (by decide +kernel)

def box27031_4_gram172 : Tree 12 := .split 5 0x42a0423132a0a2704270 4 7 (-135236266643703) box27031_4_gram173 box27031_4_gram174
private theorem box27031_4_gram172_checked : box27031_4_gram172.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram171_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram172_run box27031_4_gram172_left_eq box27031_4_gram172_right_eq box27031_4_gram173_checked box27031_4_gram174_checked

private def box27031_4_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram171_right.bind (run row27031Orientation.signs 2 0x71307320))).map Grid.toRows)
private def box27031_4_gram175_run0 : Option (Grid 12) := box27031_4_gram175_run0Rows.map Grid.ofRows
private theorem box27031_4_gram175_run0_eq : (box27031_4_gram171_right.bind (run row27031Orientation.signs 2 0x71307320)) = box27031_4_gram175_run0 := by decide +kernel

private theorem box27031_4_gram175_run : box27031_4_gram171_right.bind (run row27031Orientation.signs 2 0x71307320) = box27031_4_gram175_run0 :=
  box27031_4_gram175_run0_eq

private def box27031_4_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram175_run0 0 0 4 7 (-135236266643703) false).map Grid.toRows)
private def box27031_4_gram175_left : Option (Grid 12) := box27031_4_gram175_leftRows.map Grid.ofRows
private theorem box27031_4_gram175_left_eq : splitChild? row27031Orientation.signs box27031_4_gram175_run0 0 0 4 7 (-135236266643703) false = box27031_4_gram175_left := by decide +kernel

private def box27031_4_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram175_run0 0 0 4 7 (-135236266643703) true).map Grid.toRows)
private def box27031_4_gram175_right : Option (Grid 12) := box27031_4_gram175_rightRows.map Grid.ofRows
private theorem box27031_4_gram175_right_eq : splitChild? row27031Orientation.signs box27031_4_gram175_run0 0 0 4 7 (-135236266643703) true = box27031_4_gram175_right := by decide +kernel

private def box27031_4_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram175_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194))).map Grid.toRows)
private def box27031_4_gram176_run0 : Option (Grid 12) := box27031_4_gram176_run0Rows.map Grid.ofRows
private theorem box27031_4_gram176_run0_eq : (box27031_4_gram175_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194)) = box27031_4_gram176_run0 := by decide +kernel

private theorem box27031_4_gram176_run : box27031_4_gram175_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194) = box27031_4_gram176_run0 :=
  box27031_4_gram176_run0_eq

def box27031_4_gram176 : Tree 12 := .close 5 0xa074a4717140a4977194
private theorem box27031_4_gram176_checked : box27031_4_gram176.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram175_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram176_run (by decide +kernel)

private def box27031_4_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram175_right.bind (run row27031Orientation.signs 3 0xa074a4717140))).map Grid.toRows)
private def box27031_4_gram177_run0 : Option (Grid 12) := box27031_4_gram177_run0Rows.map Grid.ofRows
private theorem box27031_4_gram177_run0_eq : (box27031_4_gram175_right.bind (run row27031Orientation.signs 3 0xa074a4717140)) = box27031_4_gram177_run0 := by decide +kernel

private theorem box27031_4_gram177_run : box27031_4_gram175_right.bind (run row27031Orientation.signs 3 0xa074a4717140) = box27031_4_gram177_run0 :=
  box27031_4_gram177_run0_eq

def box27031_4_gram177 : Tree 12 := .close 3 0xa074a4717140
private theorem box27031_4_gram177_checked : box27031_4_gram177.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram175_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram177_run (by decide +kernel)

def box27031_4_gram175 : Tree 12 := .split 2 0x71307320 4 7 (-135236266643703) box27031_4_gram176 box27031_4_gram177
private theorem box27031_4_gram175_checked : box27031_4_gram175.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram171_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram175_run box27031_4_gram175_left_eq box27031_4_gram175_right_eq box27031_4_gram176_checked box27031_4_gram177_checked

def box27031_4_gram171 : Tree 12 := .split 5 0x213032a0a270a130a310 0 7 (88303735957384) box27031_4_gram172 box27031_4_gram175
private theorem box27031_4_gram171_checked : box27031_4_gram171.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram170_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram171_run box27031_4_gram171_left_eq box27031_4_gram171_right_eq box27031_4_gram172_checked box27031_4_gram175_checked

private def box27031_4_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram170_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_4_gram178_run0 : Option (Grid 12) := box27031_4_gram178_run0Rows.map Grid.ofRows
private theorem box27031_4_gram178_run0_eq : (box27031_4_gram170_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_4_gram178_run0 := by decide +kernel

private theorem box27031_4_gram178_run : box27031_4_gram170_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_4_gram178_run0 :=
  box27031_4_gram178_run0_eq

private def box27031_4_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram178_run0 0 0 0 7 (88303735957384) false).map Grid.toRows)
private def box27031_4_gram178_left : Option (Grid 12) := box27031_4_gram178_leftRows.map Grid.ofRows
private theorem box27031_4_gram178_left_eq : splitChild? row27031Orientation.signs box27031_4_gram178_run0 0 0 0 7 (88303735957384) false = box27031_4_gram178_left := by decide +kernel

private def box27031_4_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram178_run0 0 0 0 7 (88303735957384) true).map Grid.toRows)
private def box27031_4_gram178_right : Option (Grid 12) := box27031_4_gram178_rightRows.map Grid.ofRows
private theorem box27031_4_gram178_right_eq : splitChild? row27031Orientation.signs box27031_4_gram178_run0 0 0 0 7 (88303735957384) true = box27031_4_gram178_right := by decide +kernel

private def box27031_4_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram178_left.bind (run row27031Orientation.signs 4 0x40a7a49774a0a470))).map Grid.toRows)
private def box27031_4_gram179_run0 : Option (Grid 12) := box27031_4_gram179_run0Rows.map Grid.ofRows
private theorem box27031_4_gram179_run0_eq : (box27031_4_gram178_left.bind (run row27031Orientation.signs 4 0x40a7a49774a0a470)) = box27031_4_gram179_run0 := by decide +kernel

private theorem box27031_4_gram179_run : box27031_4_gram178_left.bind (run row27031Orientation.signs 4 0x40a7a49774a0a470) = box27031_4_gram179_run0 :=
  box27031_4_gram179_run0_eq

def box27031_4_gram179 : Tree 12 := .close 4 0x40a7a49774a0a470
private theorem box27031_4_gram179_checked : box27031_4_gram179.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram178_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram179_run (by decide +kernel)

private def box27031_4_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram178_right.bind (run row27031Orientation.signs 18 0x927492a1a971a940a1407140214074a990a771a4917474a042a0a470a270714071307320))).map Grid.toRows)
private def box27031_4_gram180_run0 : Option (Grid 12) := box27031_4_gram180_run0Rows.map Grid.ofRows
private theorem box27031_4_gram180_run0_eq : (box27031_4_gram178_right.bind (run row27031Orientation.signs 18 0x927492a1a971a940a1407140214074a990a771a4917474a042a0a470a270714071307320)) = box27031_4_gram180_run0 := by decide +kernel

private theorem box27031_4_gram180_run : box27031_4_gram178_right.bind (run row27031Orientation.signs 18 0x927492a1a971a940a1407140214074a990a771a4917474a042a0a470a270714071307320) = box27031_4_gram180_run0 :=
  box27031_4_gram180_run0_eq

def box27031_4_gram180 : Tree 12 := .close 18 0x927492a1a971a940a1407140214074a990a771a4917474a042a0a470a270714071307320
private theorem box27031_4_gram180_checked : box27031_4_gram180.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram178_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram180_run (by decide +kernel)

def box27031_4_gram178 : Tree 12 := .split 1 0xa430 0 7 (88303735957384) box27031_4_gram179 box27031_4_gram180
private theorem box27031_4_gram178_checked : box27031_4_gram178.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram170_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram178_run box27031_4_gram178_left_eq box27031_4_gram178_right_eq box27031_4_gram179_checked box27031_4_gram180_checked

def box27031_4_gram170 : Tree 12 := .split 0 0x0 0 10 (-86885365301220) box27031_4_gram171 box27031_4_gram178
private theorem box27031_4_gram170_checked : box27031_4_gram170.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram154_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram170_run box27031_4_gram170_left_eq box27031_4_gram170_right_eq box27031_4_gram171_checked box27031_4_gram178_checked

def box27031_4_gram154 : Tree 12 := .split 1 0x7340 4 7 (-158702531986861) box27031_4_gram155 box27031_4_gram170
private theorem box27031_4_gram154_checked : box27031_4_gram154.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram134_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram154_run box27031_4_gram154_left_eq box27031_4_gram154_right_eq box27031_4_gram155_checked box27031_4_gram170_checked

def box27031_4_gram134 : Tree 12 := .split 0 0x0 0 7 (64837470614226) box27031_4_gram135 box27031_4_gram154
private theorem box27031_4_gram134_checked : box27031_4_gram134.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram133_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram134_run box27031_4_gram134_left_eq box27031_4_gram134_right_eq box27031_4_gram135_checked box27031_4_gram154_checked

private def box27031_4_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram133_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_4_gram181_run0 : Option (Grid 12) := box27031_4_gram181_run0Rows.map Grid.ofRows
private theorem box27031_4_gram181_run0_eq : (box27031_4_gram133_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_4_gram181_run0 := by decide +kernel

private theorem box27031_4_gram181_run : box27031_4_gram133_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_4_gram181_run0 :=
  box27031_4_gram181_run0_eq

private def box27031_4_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram181_run0 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box27031_4_gram181_left : Option (Grid 12) := box27031_4_gram181_leftRows.map Grid.ofRows
private theorem box27031_4_gram181_left_eq : splitChild? row27031Orientation.signs box27031_4_gram181_run0 0 0 0 7 (64837470614226) false = box27031_4_gram181_left := by decide +kernel

private def box27031_4_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram181_run0 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box27031_4_gram181_right : Option (Grid 12) := box27031_4_gram181_rightRows.map Grid.ofRows
private theorem box27031_4_gram181_right_eq : splitChild? row27031Orientation.signs box27031_4_gram181_run0 0 0 0 7 (64837470614226) true = box27031_4_gram181_right := by decide +kernel

private def box27031_4_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram181_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_4_gram182_run0 : Option (Grid 12) := box27031_4_gram182_run0Rows.map Grid.ofRows
private theorem box27031_4_gram182_run0_eq : (box27031_4_gram181_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_4_gram182_run0 := by decide +kernel

private theorem box27031_4_gram182_run : box27031_4_gram181_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_4_gram182_run0 :=
  box27031_4_gram182_run0_eq

private def box27031_4_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram182_run0 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box27031_4_gram182_left : Option (Grid 12) := box27031_4_gram182_leftRows.map Grid.ofRows
private theorem box27031_4_gram182_left_eq : splitChild? row27031Orientation.signs box27031_4_gram182_run0 0 0 4 7 (-158702531986861) false = box27031_4_gram182_left := by decide +kernel

private def box27031_4_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram182_run0 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box27031_4_gram182_right : Option (Grid 12) := box27031_4_gram182_rightRows.map Grid.ofRows
private theorem box27031_4_gram182_right_eq : splitChild? row27031Orientation.signs box27031_4_gram182_run0 0 0 4 7 (-158702531986861) true = box27031_4_gram182_right := by decide +kernel

private def box27031_4_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram182_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470))).map Grid.toRows)
private def box27031_4_gram183_run0 : Option (Grid 12) := box27031_4_gram183_run0Rows.map Grid.ofRows
private theorem box27031_4_gram183_run0_eq : (box27031_4_gram182_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470)) = box27031_4_gram183_run0 := by decide +kernel

private theorem box27031_4_gram183_run : box27031_4_gram182_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470) = box27031_4_gram183_run0 :=
  box27031_4_gram183_run0_eq

def box27031_4_gram183 : Tree 12 := .close 4 0xa497a940a497a470
private theorem box27031_4_gram183_checked : box27031_4_gram183.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram182_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram183_run (by decide +kernel)

private def box27031_4_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram182_right.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470))).map Grid.toRows)
private def box27031_4_gram184_run0 : Option (Grid 12) := box27031_4_gram184_run0Rows.map Grid.ofRows
private theorem box27031_4_gram184_run0_eq : (box27031_4_gram182_right.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470)) = box27031_4_gram184_run0 := by decide +kernel

private theorem box27031_4_gram184_run : box27031_4_gram182_right.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470) = box27031_4_gram184_run0 :=
  box27031_4_gram184_run0_eq

def box27031_4_gram184 : Tree 12 := .close 6 0xa47074a9a497a97474a0a470
private theorem box27031_4_gram184_checked : box27031_4_gram184.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram182_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram184_run (by decide +kernel)

def box27031_4_gram182 : Tree 12 := .split 1 0x90a7 4 7 (-158702531986861) box27031_4_gram183 box27031_4_gram184
private theorem box27031_4_gram182_checked : box27031_4_gram182.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram181_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram182_run box27031_4_gram182_left_eq box27031_4_gram182_right_eq box27031_4_gram183_checked box27031_4_gram184_checked

private theorem box27031_4_gram185_run : box27031_4_gram181_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram181_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram181_right

private def box27031_4_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram181_right 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box27031_4_gram185_left : Option (Grid 12) := box27031_4_gram185_leftRows.map Grid.ofRows
private theorem box27031_4_gram185_left_eq : splitChild? row27031Orientation.signs box27031_4_gram181_right 0 0 4 7 (-158702531986861) false = box27031_4_gram185_left := by decide +kernel

private def box27031_4_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram181_right 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box27031_4_gram185_right : Option (Grid 12) := box27031_4_gram185_rightRows.map Grid.ofRows
private theorem box27031_4_gram185_right_eq : splitChild? row27031Orientation.signs box27031_4_gram181_right 0 0 4 7 (-158702531986861) true = box27031_4_gram185_right := by decide +kernel

private def box27031_4_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram185_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_4_gram186_run0 : Option (Grid 12) := box27031_4_gram186_run0Rows.map Grid.ofRows
private theorem box27031_4_gram186_run0_eq : (box27031_4_gram185_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_4_gram186_run0 := by decide +kernel

private theorem box27031_4_gram186_run : box27031_4_gram185_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_4_gram186_run0 :=
  box27031_4_gram186_run0_eq

private def box27031_4_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram186_run0 0 0 0 10 (-39385486352437) false).map Grid.toRows)
private def box27031_4_gram186_left : Option (Grid 12) := box27031_4_gram186_leftRows.map Grid.ofRows
private theorem box27031_4_gram186_left_eq : splitChild? row27031Orientation.signs box27031_4_gram186_run0 0 0 0 10 (-39385486352437) false = box27031_4_gram186_left := by decide +kernel

private def box27031_4_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram186_run0 0 0 0 10 (-39385486352437) true).map Grid.toRows)
private def box27031_4_gram186_right : Option (Grid 12) := box27031_4_gram186_rightRows.map Grid.ofRows
private theorem box27031_4_gram186_right_eq : splitChild? row27031Orientation.signs box27031_4_gram186_run0 0 0 0 10 (-39385486352437) true = box27031_4_gram186_right := by decide +kernel

private def box27031_4_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram186_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_4_gram187_run0 : Option (Grid 12) := box27031_4_gram187_run0Rows.map Grid.ofRows
private theorem box27031_4_gram187_run0_eq : (box27031_4_gram186_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_4_gram187_run0 := by decide +kernel

private theorem box27031_4_gram187_run : box27031_4_gram186_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_4_gram187_run0 :=
  box27031_4_gram187_run0_eq

private def box27031_4_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram187_run0 0 0 0 7 (88303735957384) false).map Grid.toRows)
private def box27031_4_gram187_left : Option (Grid 12) := box27031_4_gram187_leftRows.map Grid.ofRows
private theorem box27031_4_gram187_left_eq : splitChild? row27031Orientation.signs box27031_4_gram187_run0 0 0 0 7 (88303735957384) false = box27031_4_gram187_left := by decide +kernel

private def box27031_4_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram187_run0 0 0 0 7 (88303735957384) true).map Grid.toRows)
private def box27031_4_gram187_right : Option (Grid 12) := box27031_4_gram187_rightRows.map Grid.ofRows
private theorem box27031_4_gram187_right_eq : splitChild? row27031Orientation.signs box27031_4_gram187_run0 0 0 0 7 (88303735957384) true = box27031_4_gram187_right := by decide +kernel

private def box27031_4_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram187_left.bind (run row27031Orientation.signs 16 0xa094a974907292a1a940a140214090a7a497a974917474a042a0a470a2707140))).map Grid.toRows)
private def box27031_4_gram188_run0 : Option (Grid 12) := box27031_4_gram188_run0Rows.map Grid.ofRows
private theorem box27031_4_gram188_run0_eq : (box27031_4_gram187_left.bind (run row27031Orientation.signs 16 0xa094a974907292a1a940a140214090a7a497a974917474a042a0a470a2707140)) = box27031_4_gram188_run0 := by decide +kernel

private theorem box27031_4_gram188_run : box27031_4_gram187_left.bind (run row27031Orientation.signs 16 0xa094a974907292a1a940a140214090a7a497a974917474a042a0a470a2707140) = box27031_4_gram188_run0 :=
  box27031_4_gram188_run0_eq

def box27031_4_gram188 : Tree 12 := .close 16 0xa094a974907292a1a940a140214090a7a497a974917474a042a0a470a2707140
private theorem box27031_4_gram188_checked : box27031_4_gram188.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram187_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram188_run (by decide +kernel)

private def box27031_4_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram187_right.bind (run row27031Orientation.signs 2 0xa470a270))).map Grid.toRows)
private def box27031_4_gram189_run0 : Option (Grid 12) := box27031_4_gram189_run0Rows.map Grid.ofRows
private theorem box27031_4_gram189_run0_eq : (box27031_4_gram187_right.bind (run row27031Orientation.signs 2 0xa470a270)) = box27031_4_gram189_run0 := by decide +kernel

private theorem box27031_4_gram189_run : box27031_4_gram187_right.bind (run row27031Orientation.signs 2 0xa470a270) = box27031_4_gram189_run0 :=
  box27031_4_gram189_run0_eq

private def box27031_4_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram189_run0 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram189_left : Option (Grid 12) := box27031_4_gram189_leftRows.map Grid.ofRows
private theorem box27031_4_gram189_left_eq : splitChild? row27031Orientation.signs box27031_4_gram189_run0 0 0 4 7 (-182168797330019) false = box27031_4_gram189_left := by decide +kernel

private def box27031_4_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram189_run0 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram189_right : Option (Grid 12) := box27031_4_gram189_rightRows.map Grid.ofRows
private theorem box27031_4_gram189_right_eq : splitChild? row27031Orientation.signs box27031_4_gram189_run0 0 0 4 7 (-182168797330019) true = box27031_4_gram189_right := by decide +kernel

private def box27031_4_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram189_left.bind (run row27031Orientation.signs 6 0xa094a974907292a7a497a974))).map Grid.toRows)
private def box27031_4_gram190_run0 : Option (Grid 12) := box27031_4_gram190_run0Rows.map Grid.ofRows
private theorem box27031_4_gram190_run0_eq : (box27031_4_gram189_left.bind (run row27031Orientation.signs 6 0xa094a974907292a7a497a974)) = box27031_4_gram190_run0 := by decide +kernel

private theorem box27031_4_gram190_run : box27031_4_gram189_left.bind (run row27031Orientation.signs 6 0xa094a974907292a7a497a974) = box27031_4_gram190_run0 :=
  box27031_4_gram190_run0_eq

def box27031_4_gram190 : Tree 12 := .close 6 0xa094a974907292a7a497a974
private theorem box27031_4_gram190_checked : box27031_4_gram190.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram189_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram190_run (by decide +kernel)

private def box27031_4_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram189_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470))).map Grid.toRows)
private def box27031_4_gram191_run0 : Option (Grid 12) := box27031_4_gram191_run0Rows.map Grid.ofRows
private theorem box27031_4_gram191_run0_eq : (box27031_4_gram189_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470)) = box27031_4_gram191_run0 := by decide +kernel

private theorem box27031_4_gram191_run : box27031_4_gram189_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470) = box27031_4_gram191_run0 :=
  box27031_4_gram191_run0_eq

def box27031_4_gram191 : Tree 12 := .close 4 0xa294a97442a0a470
private theorem box27031_4_gram191_checked : box27031_4_gram191.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram189_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram191_run (by decide +kernel)

def box27031_4_gram189 : Tree 12 := .split 2 0xa470a270 4 7 (-182168797330019) box27031_4_gram190 box27031_4_gram191
private theorem box27031_4_gram189_checked : box27031_4_gram189.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram187_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram189_run box27031_4_gram189_left_eq box27031_4_gram189_right_eq box27031_4_gram190_checked box27031_4_gram191_checked

def box27031_4_gram187 : Tree 12 := .split 1 0xa430 0 7 (88303735957384) box27031_4_gram188 box27031_4_gram189
private theorem box27031_4_gram187_checked : box27031_4_gram187.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram186_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram187_run box27031_4_gram187_left_eq box27031_4_gram187_right_eq box27031_4_gram188_checked box27031_4_gram189_checked

private theorem box27031_4_gram192_run : box27031_4_gram186_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram186_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram186_right

private def box27031_4_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram186_right 0 0 0 7 (88303735957384) false).map Grid.toRows)
private def box27031_4_gram192_left : Option (Grid 12) := box27031_4_gram192_leftRows.map Grid.ofRows
private theorem box27031_4_gram192_left_eq : splitChild? row27031Orientation.signs box27031_4_gram186_right 0 0 0 7 (88303735957384) false = box27031_4_gram192_left := by decide +kernel

private def box27031_4_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram186_right 0 0 0 7 (88303735957384) true).map Grid.toRows)
private def box27031_4_gram192_right : Option (Grid 12) := box27031_4_gram192_rightRows.map Grid.ofRows
private theorem box27031_4_gram192_right_eq : splitChild? row27031Orientation.signs box27031_4_gram186_right 0 0 0 7 (88303735957384) true = box27031_4_gram192_right := by decide +kernel

private def box27031_4_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram192_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470))).map Grid.toRows)
private def box27031_4_gram193_run0 : Option (Grid 12) := box27031_4_gram193_run0Rows.map Grid.ofRows
private theorem box27031_4_gram193_run0_eq : (box27031_4_gram192_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470)) = box27031_4_gram193_run0 := by decide +kernel

private theorem box27031_4_gram193_run : box27031_4_gram192_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470) = box27031_4_gram193_run0 :=
  box27031_4_gram193_run0_eq

def box27031_4_gram193 : Tree 12 := .close 4 0xa497a94090a7a470
private theorem box27031_4_gram193_checked : box27031_4_gram193.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram192_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram193_run (by decide +kernel)

private def box27031_4_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram192_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_4_gram194_run0 : Option (Grid 12) := box27031_4_gram194_run0Rows.map Grid.ofRows
private theorem box27031_4_gram194_run0_eq : (box27031_4_gram192_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_4_gram194_run0 := by decide +kernel

private theorem box27031_4_gram194_run : box27031_4_gram192_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_4_gram194_run0 :=
  box27031_4_gram194_run0_eq

private def box27031_4_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram194_run0 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram194_left : Option (Grid 12) := box27031_4_gram194_leftRows.map Grid.ofRows
private theorem box27031_4_gram194_left_eq : splitChild? row27031Orientation.signs box27031_4_gram194_run0 0 0 4 7 (-182168797330019) false = box27031_4_gram194_left := by decide +kernel

private def box27031_4_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram194_run0 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram194_right : Option (Grid 12) := box27031_4_gram194_rightRows.map Grid.ofRows
private theorem box27031_4_gram194_right_eq : splitChild? row27031Orientation.signs box27031_4_gram194_run0 0 0 4 7 (-182168797330019) true = box27031_4_gram194_right := by decide +kernel

private def box27031_4_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram194_left.bind (run row27031Orientation.signs 7 0xa92092a790a4a97490a7a497a470))).map Grid.toRows)
private def box27031_4_gram195_run0 : Option (Grid 12) := box27031_4_gram195_run0Rows.map Grid.ofRows
private theorem box27031_4_gram195_run0_eq : (box27031_4_gram194_left.bind (run row27031Orientation.signs 7 0xa92092a790a4a97490a7a497a470)) = box27031_4_gram195_run0 := by decide +kernel

private theorem box27031_4_gram195_run : box27031_4_gram194_left.bind (run row27031Orientation.signs 7 0xa92092a790a4a97490a7a497a470) = box27031_4_gram195_run0 :=
  box27031_4_gram195_run0_eq

def box27031_4_gram195 : Tree 12 := .close 7 0xa92092a790a4a97490a7a497a470
private theorem box27031_4_gram195_checked : box27031_4_gram195.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram194_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram195_run (by decide +kernel)

private def box27031_4_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram194_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470))).map Grid.toRows)
private def box27031_4_gram196_run0 : Option (Grid 12) := box27031_4_gram196_run0Rows.map Grid.ofRows
private theorem box27031_4_gram196_run0_eq : (box27031_4_gram194_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470)) = box27031_4_gram196_run0 := by decide +kernel

private theorem box27031_4_gram196_run : box27031_4_gram194_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470) = box27031_4_gram196_run0 :=
  box27031_4_gram196_run0_eq

def box27031_4_gram196 : Tree 12 := .close 4 0xa294a97442a0a470
private theorem box27031_4_gram196_checked : box27031_4_gram196.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram194_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram196_run (by decide +kernel)

def box27031_4_gram194 : Tree 12 := .split 1 0xa270 4 7 (-182168797330019) box27031_4_gram195 box27031_4_gram196
private theorem box27031_4_gram194_checked : box27031_4_gram194.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram192_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram194_run box27031_4_gram194_left_eq box27031_4_gram194_right_eq box27031_4_gram195_checked box27031_4_gram196_checked

def box27031_4_gram192 : Tree 12 := .split 0 0x0 0 7 (88303735957384) box27031_4_gram193 box27031_4_gram194
private theorem box27031_4_gram192_checked : box27031_4_gram192.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram186_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram192_run box27031_4_gram192_left_eq box27031_4_gram192_right_eq box27031_4_gram193_checked box27031_4_gram194_checked

def box27031_4_gram186 : Tree 12 := .split 1 0xa497 0 10 (-39385486352437) box27031_4_gram187 box27031_4_gram192
private theorem box27031_4_gram186_checked : box27031_4_gram186.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram185_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram186_run box27031_4_gram186_left_eq box27031_4_gram186_right_eq box27031_4_gram187_checked box27031_4_gram192_checked

private theorem box27031_4_gram197_run : box27031_4_gram185_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram185_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram185_right

private def box27031_4_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram185_right 0 0 0 10 (-39385486352437) false).map Grid.toRows)
private def box27031_4_gram197_left : Option (Grid 12) := box27031_4_gram197_leftRows.map Grid.ofRows
private theorem box27031_4_gram197_left_eq : splitChild? row27031Orientation.signs box27031_4_gram185_right 0 0 0 10 (-39385486352437) false = box27031_4_gram197_left := by decide +kernel

private def box27031_4_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram185_right 0 0 0 10 (-39385486352437) true).map Grid.toRows)
private def box27031_4_gram197_right : Option (Grid 12) := box27031_4_gram197_rightRows.map Grid.ofRows
private theorem box27031_4_gram197_right_eq : splitChild? row27031Orientation.signs box27031_4_gram185_right 0 0 0 10 (-39385486352437) true = box27031_4_gram197_right := by decide +kernel

private def box27031_4_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram197_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270))).map Grid.toRows)
private def box27031_4_gram198_run0 : Option (Grid 12) := box27031_4_gram198_run0Rows.map Grid.ofRows
private theorem box27031_4_gram198_run0_eq : (box27031_4_gram197_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270)) = box27031_4_gram198_run0 := by decide +kernel

private theorem box27031_4_gram198_run : box27031_4_gram197_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270) = box27031_4_gram198_run0 :=
  box27031_4_gram198_run0_eq

def box27031_4_gram198 : Tree 12 := .close 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270
private theorem box27031_4_gram198_checked : box27031_4_gram198.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram197_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram198_run (by decide +kernel)

private def box27031_4_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram197_right.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270))).map Grid.toRows)
private def box27031_4_gram199_run0 : Option (Grid 12) := box27031_4_gram199_run0Rows.map Grid.ofRows
private theorem box27031_4_gram199_run0_eq : (box27031_4_gram197_right.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270)) = box27031_4_gram199_run0 := by decide +kernel

private theorem box27031_4_gram199_run : box27031_4_gram197_right.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270) = box27031_4_gram199_run0 :=
  box27031_4_gram199_run0_eq

def box27031_4_gram199 : Tree 12 := .close 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270
private theorem box27031_4_gram199_checked : box27031_4_gram199.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram197_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram199_run (by decide +kernel)

def box27031_4_gram197 : Tree 12 := .split 0 0x0 0 10 (-39385486352437) box27031_4_gram198 box27031_4_gram199
private theorem box27031_4_gram197_checked : box27031_4_gram197.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram185_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram197_run box27031_4_gram197_left_eq box27031_4_gram197_right_eq box27031_4_gram198_checked box27031_4_gram199_checked

def box27031_4_gram185 : Tree 12 := .split 0 0x0 4 7 (-158702531986861) box27031_4_gram186 box27031_4_gram197
private theorem box27031_4_gram185_checked : box27031_4_gram185.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram181_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram185_run box27031_4_gram185_left_eq box27031_4_gram185_right_eq box27031_4_gram186_checked box27031_4_gram197_checked

def box27031_4_gram181 : Tree 12 := .split 1 0xa430 0 7 (64837470614226) box27031_4_gram182 box27031_4_gram185
private theorem box27031_4_gram181_checked : box27031_4_gram181.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram133_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram181_run box27031_4_gram181_left_eq box27031_4_gram181_right_eq box27031_4_gram182_checked box27031_4_gram185_checked

def box27031_4_gram133 : Tree 12 := .split 2 0xa4977194 0 10 (-63135425826828) box27031_4_gram134 box27031_4_gram181
private theorem box27031_4_gram133_checked : box27031_4_gram133.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram132_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram133_run box27031_4_gram133_left_eq box27031_4_gram133_right_eq box27031_4_gram134_checked box27031_4_gram181_checked

private theorem box27031_4_gram200_run : box27031_4_gram132_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram132_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram132_right

private def box27031_4_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram132_right 0 0 0 10 (-63135425826828) false).map Grid.toRows)
private def box27031_4_gram200_left : Option (Grid 12) := box27031_4_gram200_leftRows.map Grid.ofRows
private theorem box27031_4_gram200_left_eq : splitChild? row27031Orientation.signs box27031_4_gram132_right 0 0 0 10 (-63135425826828) false = box27031_4_gram200_left := by decide +kernel

private def box27031_4_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram132_right 0 0 0 10 (-63135425826828) true).map Grid.toRows)
private def box27031_4_gram200_right : Option (Grid 12) := box27031_4_gram200_rightRows.map Grid.ofRows
private theorem box27031_4_gram200_right_eq : splitChild? row27031Orientation.signs box27031_4_gram132_right 0 0 0 10 (-63135425826828) true = box27031_4_gram200_right := by decide +kernel

private def box27031_4_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram200_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_4_gram201_run0 : Option (Grid 12) := box27031_4_gram201_run0Rows.map Grid.ofRows
private theorem box27031_4_gram201_run0_eq : (box27031_4_gram200_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_4_gram201_run0 := by decide +kernel

private theorem box27031_4_gram201_run : box27031_4_gram200_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_4_gram201_run0 :=
  box27031_4_gram201_run0_eq

private def box27031_4_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram201_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box27031_4_gram201_left : Option (Grid 12) := box27031_4_gram201_leftRows.map Grid.ofRows
private theorem box27031_4_gram201_left_eq : splitChild? row27031Orientation.signs box27031_4_gram201_run0 0 0 4 7 (-64837470614227) false = box27031_4_gram201_left := by decide +kernel

private def box27031_4_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram201_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box27031_4_gram201_right : Option (Grid 12) := box27031_4_gram201_rightRows.map Grid.ofRows
private theorem box27031_4_gram201_right_eq : splitChild? row27031Orientation.signs box27031_4_gram201_run0 0 0 4 7 (-64837470614227) true = box27031_4_gram201_right := by decide +kernel

private theorem box27031_4_gram202_run : box27031_4_gram201_left.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram201_left :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram201_left

private def box27031_4_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram201_left 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box27031_4_gram202_left : Option (Grid 12) := box27031_4_gram202_leftRows.map Grid.ofRows
private theorem box27031_4_gram202_left_eq : splitChild? row27031Orientation.signs box27031_4_gram201_left 0 0 0 7 (64837470614226) false = box27031_4_gram202_left := by decide +kernel

private def box27031_4_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram201_left 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box27031_4_gram202_right : Option (Grid 12) := box27031_4_gram202_rightRows.map Grid.ofRows
private theorem box27031_4_gram202_right_eq : splitChild? row27031Orientation.signs box27031_4_gram201_left 0 0 0 7 (64837470614226) true = box27031_4_gram202_right := by decide +kernel

private def box27031_4_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram202_left.bind (run row27031Orientation.signs 9 0xa074a041a470a430a3707340734171407120))).map Grid.toRows)
private def box27031_4_gram203_run0 : Option (Grid 12) := box27031_4_gram203_run0Rows.map Grid.ofRows
private theorem box27031_4_gram203_run0_eq : (box27031_4_gram202_left.bind (run row27031Orientation.signs 9 0xa074a041a470a430a3707340734171407120)) = box27031_4_gram203_run0 := by decide +kernel

private theorem box27031_4_gram203_run : box27031_4_gram202_left.bind (run row27031Orientation.signs 9 0xa074a041a470a430a3707340734171407120) = box27031_4_gram203_run0 :=
  box27031_4_gram203_run0_eq

def box27031_4_gram203 : Tree 12 := .close 9 0xa074a041a470a430a3707340734171407120
private theorem box27031_4_gram203_checked : box27031_4_gram203.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram202_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram203_run (by decide +kernel)

private def box27031_4_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram202_right.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_4_gram204_run0 : Option (Grid 12) := box27031_4_gram204_run0Rows.map Grid.ofRows
private theorem box27031_4_gram204_run0_eq : (box27031_4_gram202_right.bind (run row27031Orientation.signs 1 0x7140)) = box27031_4_gram204_run0 := by decide +kernel

private theorem box27031_4_gram204_run : box27031_4_gram202_right.bind (run row27031Orientation.signs 1 0x7140) = box27031_4_gram204_run0 :=
  box27031_4_gram204_run0_eq

private def box27031_4_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram204_run0 0 0 0 10 (-86885365301220) false).map Grid.toRows)
private def box27031_4_gram204_left : Option (Grid 12) := box27031_4_gram204_leftRows.map Grid.ofRows
private theorem box27031_4_gram204_left_eq : splitChild? row27031Orientation.signs box27031_4_gram204_run0 0 0 0 10 (-86885365301220) false = box27031_4_gram204_left := by decide +kernel

private def box27031_4_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram204_run0 0 0 0 10 (-86885365301220) true).map Grid.toRows)
private def box27031_4_gram204_right : Option (Grid 12) := box27031_4_gram204_rightRows.map Grid.ofRows
private theorem box27031_4_gram204_right_eq : splitChild? row27031Orientation.signs box27031_4_gram204_run0 0 0 0 10 (-86885365301220) true = box27031_4_gram204_right := by decide +kernel

private def box27031_4_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram204_left.bind (run row27031Orientation.signs 16 0xa074a47171407130734171307341713073417120213073a032a0a270a410a310))).map Grid.toRows)
private def box27031_4_gram205_run0 : Option (Grid 12) := box27031_4_gram205_run0Rows.map Grid.ofRows
private theorem box27031_4_gram205_run0_eq : (box27031_4_gram204_left.bind (run row27031Orientation.signs 16 0xa074a47171407130734171307341713073417120213073a032a0a270a410a310)) = box27031_4_gram205_run0 := by decide +kernel

private theorem box27031_4_gram205_run : box27031_4_gram204_left.bind (run row27031Orientation.signs 16 0xa074a47171407130734171307341713073417120213073a032a0a270a410a310) = box27031_4_gram205_run0 :=
  box27031_4_gram205_run0_eq

def box27031_4_gram205 : Tree 12 := .close 16 0xa074a47171407130734171307341713073417120213073a032a0a270a410a310
private theorem box27031_4_gram205_checked : box27031_4_gram205.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram204_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram205_run (by decide +kernel)

private def box27031_4_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram204_right.bind (run row27031Orientation.signs 8 0x73417120213073a032a0a270a410a310))).map Grid.toRows)
private def box27031_4_gram206_run0 : Option (Grid 12) := box27031_4_gram206_run0Rows.map Grid.ofRows
private theorem box27031_4_gram206_run0_eq : (box27031_4_gram204_right.bind (run row27031Orientation.signs 8 0x73417120213073a032a0a270a410a310)) = box27031_4_gram206_run0 := by decide +kernel

private theorem box27031_4_gram206_run : box27031_4_gram204_right.bind (run row27031Orientation.signs 8 0x73417120213073a032a0a270a410a310) = box27031_4_gram206_run0 :=
  box27031_4_gram206_run0_eq

private def box27031_4_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram206_run0 0 0 0 7 (88303735957384) false).map Grid.toRows)
private def box27031_4_gram206_left : Option (Grid 12) := box27031_4_gram206_leftRows.map Grid.ofRows
private theorem box27031_4_gram206_left_eq : splitChild? row27031Orientation.signs box27031_4_gram206_run0 0 0 0 7 (88303735957384) false = box27031_4_gram206_left := by decide +kernel

private def box27031_4_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram206_run0 0 0 0 7 (88303735957384) true).map Grid.toRows)
private def box27031_4_gram206_right : Option (Grid 12) := box27031_4_gram206_rightRows.map Grid.ofRows
private theorem box27031_4_gram206_right_eq : splitChild? row27031Orientation.signs box27031_4_gram206_run0 0 0 0 7 (88303735957384) true = box27031_4_gram206_right := by decide +kernel

private def box27031_4_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram206_left.bind (run row27031Orientation.signs 11 0x74a0a480a470a0748073a471734187a073a071407130))).map Grid.toRows)
private def box27031_4_gram207_run0 : Option (Grid 12) := box27031_4_gram207_run0Rows.map Grid.ofRows
private theorem box27031_4_gram207_run0_eq : (box27031_4_gram206_left.bind (run row27031Orientation.signs 11 0x74a0a480a470a0748073a471734187a073a071407130)) = box27031_4_gram207_run0 := by decide +kernel

private theorem box27031_4_gram207_run : box27031_4_gram206_left.bind (run row27031Orientation.signs 11 0x74a0a480a470a0748073a471734187a073a071407130) = box27031_4_gram207_run0 :=
  box27031_4_gram207_run0_eq

def box27031_4_gram207 : Tree 12 := .close 11 0x74a0a480a470a0748073a471734187a073a071407130
private theorem box27031_4_gram207_checked : box27031_4_gram207.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram206_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram207_run (by decide +kernel)

private def box27031_4_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram206_right.bind (run row27031Orientation.signs 11 0xa084804384a0a4708073a471734187a0714071307320))).map Grid.toRows)
private def box27031_4_gram208_run0 : Option (Grid 12) := box27031_4_gram208_run0Rows.map Grid.ofRows
private theorem box27031_4_gram208_run0_eq : (box27031_4_gram206_right.bind (run row27031Orientation.signs 11 0xa084804384a0a4708073a471734187a0714071307320)) = box27031_4_gram208_run0 := by decide +kernel

private theorem box27031_4_gram208_run : box27031_4_gram206_right.bind (run row27031Orientation.signs 11 0xa084804384a0a4708073a471734187a0714071307320) = box27031_4_gram208_run0 :=
  box27031_4_gram208_run0_eq

def box27031_4_gram208 : Tree 12 := .close 11 0xa084804384a0a4708073a471734187a0714071307320
private theorem box27031_4_gram208_checked : box27031_4_gram208.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram206_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram208_run (by decide +kernel)

def box27031_4_gram206 : Tree 12 := .split 8 0x73417120213073a032a0a270a410a310 0 7 (88303735957384) box27031_4_gram207 box27031_4_gram208
private theorem box27031_4_gram206_checked : box27031_4_gram206.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram204_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram206_run box27031_4_gram206_left_eq box27031_4_gram206_right_eq box27031_4_gram207_checked box27031_4_gram208_checked

def box27031_4_gram204 : Tree 12 := .split 1 0x7140 0 10 (-86885365301220) box27031_4_gram205 box27031_4_gram206
private theorem box27031_4_gram204_checked : box27031_4_gram204.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram202_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram204_run box27031_4_gram204_left_eq box27031_4_gram204_right_eq box27031_4_gram205_checked box27031_4_gram206_checked

def box27031_4_gram202 : Tree 12 := .split 0 0x0 0 7 (64837470614226) box27031_4_gram203 box27031_4_gram204
private theorem box27031_4_gram202_checked : box27031_4_gram202.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram201_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram202_run box27031_4_gram202_left_eq box27031_4_gram202_right_eq box27031_4_gram203_checked box27031_4_gram204_checked

private def box27031_4_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram201_right.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_4_gram209_run0 : Option (Grid 12) := box27031_4_gram209_run0Rows.map Grid.ofRows
private theorem box27031_4_gram209_run0_eq : (box27031_4_gram201_right.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_4_gram209_run0 := by decide +kernel

private theorem box27031_4_gram209_run : box27031_4_gram201_right.bind (run row27031Orientation.signs 2 0x73417140) = box27031_4_gram209_run0 :=
  box27031_4_gram209_run0_eq

private def box27031_4_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram209_run0 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box27031_4_gram209_left : Option (Grid 12) := box27031_4_gram209_leftRows.map Grid.ofRows
private theorem box27031_4_gram209_left_eq : splitChild? row27031Orientation.signs box27031_4_gram209_run0 0 0 0 7 (64837470614226) false = box27031_4_gram209_left := by decide +kernel

private def box27031_4_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram209_run0 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box27031_4_gram209_right : Option (Grid 12) := box27031_4_gram209_rightRows.map Grid.ofRows
private theorem box27031_4_gram209_right_eq : splitChild? row27031Orientation.signs box27031_4_gram209_run0 0 0 0 7 (64837470614226) true = box27031_4_gram209_right := by decide +kernel

private def box27031_4_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram209_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_4_gram210_run0 : Option (Grid 12) := box27031_4_gram210_run0Rows.map Grid.ofRows
private theorem box27031_4_gram210_run0_eq : (box27031_4_gram209_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_4_gram210_run0 := by decide +kernel

private theorem box27031_4_gram210_run : box27031_4_gram209_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_4_gram210_run0 :=
  box27031_4_gram210_run0_eq

def box27031_4_gram210 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_4_gram210_checked : box27031_4_gram210.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram209_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram210_run (by decide +kernel)

private def box27031_4_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram209_right.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_4_gram211_run0 : Option (Grid 12) := box27031_4_gram211_run0Rows.map Grid.ofRows
private theorem box27031_4_gram211_run0_eq : (box27031_4_gram209_right.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_4_gram211_run0 := by decide +kernel

private theorem box27031_4_gram211_run : box27031_4_gram209_right.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_4_gram211_run0 :=
  box27031_4_gram211_run0_eq

def box27031_4_gram211 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_4_gram211_checked : box27031_4_gram211.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram209_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram211_run (by decide +kernel)

def box27031_4_gram209 : Tree 12 := .split 2 0x73417140 0 7 (64837470614226) box27031_4_gram210 box27031_4_gram211
private theorem box27031_4_gram209_checked : box27031_4_gram209.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram201_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram209_run box27031_4_gram209_left_eq box27031_4_gram209_right_eq box27031_4_gram210_checked box27031_4_gram211_checked

def box27031_4_gram201 : Tree 12 := .split 2 0xa130a410 4 7 (-64837470614227) box27031_4_gram202 box27031_4_gram209
private theorem box27031_4_gram201_checked : box27031_4_gram201.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram200_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram201_run box27031_4_gram201_left_eq box27031_4_gram201_right_eq box27031_4_gram202_checked box27031_4_gram209_checked

private def box27031_4_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram200_right.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_4_gram212_run0 : Option (Grid 12) := box27031_4_gram212_run0Rows.map Grid.ofRows
private theorem box27031_4_gram212_run0_eq : (box27031_4_gram200_right.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_4_gram212_run0 := by decide +kernel

private theorem box27031_4_gram212_run : box27031_4_gram200_right.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_4_gram212_run0 :=
  box27031_4_gram212_run0_eq

private def box27031_4_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram212_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box27031_4_gram212_left : Option (Grid 12) := box27031_4_gram212_leftRows.map Grid.ofRows
private theorem box27031_4_gram212_left_eq : splitChild? row27031Orientation.signs box27031_4_gram212_run0 0 0 4 7 (-64837470614227) false = box27031_4_gram212_left := by decide +kernel

private def box27031_4_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram212_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box27031_4_gram212_right : Option (Grid 12) := box27031_4_gram212_rightRows.map Grid.ofRows
private theorem box27031_4_gram212_right_eq : splitChild? row27031Orientation.signs box27031_4_gram212_run0 0 0 4 7 (-64837470614227) true = box27031_4_gram212_right := by decide +kernel

private def box27031_4_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram212_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_4_gram213_run0 : Option (Grid 12) := box27031_4_gram213_run0Rows.map Grid.ofRows
private theorem box27031_4_gram213_run0_eq : (box27031_4_gram212_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_4_gram213_run0 := by decide +kernel

private theorem box27031_4_gram213_run : box27031_4_gram212_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_4_gram213_run0 :=
  box27031_4_gram213_run0_eq

private def box27031_4_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram213_run0 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box27031_4_gram213_left : Option (Grid 12) := box27031_4_gram213_leftRows.map Grid.ofRows
private theorem box27031_4_gram213_left_eq : splitChild? row27031Orientation.signs box27031_4_gram213_run0 0 0 0 7 (64837470614226) false = box27031_4_gram213_left := by decide +kernel

private def box27031_4_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram213_run0 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box27031_4_gram213_right : Option (Grid 12) := box27031_4_gram213_rightRows.map Grid.ofRows
private theorem box27031_4_gram213_right_eq : splitChild? row27031Orientation.signs box27031_4_gram213_run0 0 0 0 7 (64837470614226) true = box27031_4_gram213_right := by decide +kernel

private def box27031_4_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram213_left.bind (run row27031Orientation.signs 8 0xa083a370734080a47341a47071407120))).map Grid.toRows)
private def box27031_4_gram214_run0 : Option (Grid 12) := box27031_4_gram214_run0Rows.map Grid.ofRows
private theorem box27031_4_gram214_run0_eq : (box27031_4_gram213_left.bind (run row27031Orientation.signs 8 0xa083a370734080a47341a47071407120)) = box27031_4_gram214_run0 := by decide +kernel

private theorem box27031_4_gram214_run : box27031_4_gram213_left.bind (run row27031Orientation.signs 8 0xa083a370734080a47341a47071407120) = box27031_4_gram214_run0 :=
  box27031_4_gram214_run0_eq

def box27031_4_gram214 : Tree 12 := .close 8 0xa083a370734080a47341a47071407120
private theorem box27031_4_gram214_checked : box27031_4_gram214.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram213_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram214_run (by decide +kernel)

private def box27031_4_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram213_right.bind (run row27031Orientation.signs 3 0x917471407120))).map Grid.toRows)
private def box27031_4_gram215_run0 : Option (Grid 12) := box27031_4_gram215_run0Rows.map Grid.ofRows
private theorem box27031_4_gram215_run0_eq : (box27031_4_gram213_right.bind (run row27031Orientation.signs 3 0x917471407120)) = box27031_4_gram215_run0 := by decide +kernel

private theorem box27031_4_gram215_run : box27031_4_gram213_right.bind (run row27031Orientation.signs 3 0x917471407120) = box27031_4_gram215_run0 :=
  box27031_4_gram215_run0_eq

private def box27031_4_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram215_run0 0 0 0 10 (-39385486352437) false).map Grid.toRows)
private def box27031_4_gram215_left : Option (Grid 12) := box27031_4_gram215_leftRows.map Grid.ofRows
private theorem box27031_4_gram215_left_eq : splitChild? row27031Orientation.signs box27031_4_gram215_run0 0 0 0 10 (-39385486352437) false = box27031_4_gram215_left := by decide +kernel

private def box27031_4_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram215_run0 0 0 0 10 (-39385486352437) true).map Grid.toRows)
private def box27031_4_gram215_right : Option (Grid 12) := box27031_4_gram215_rightRows.map Grid.ofRows
private theorem box27031_4_gram215_right_eq : splitChild? row27031Orientation.signs box27031_4_gram215_run0 0 0 0 10 (-39385486352437) true = box27031_4_gram215_right := by decide +kernel

private def box27031_4_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram215_left.bind (run row27031Orientation.signs 10 0x429792a121a0a140a97442a0a470a270a430a410))).map Grid.toRows)
private def box27031_4_gram216_run0 : Option (Grid 12) := box27031_4_gram216_run0Rows.map Grid.ofRows
private theorem box27031_4_gram216_run0_eq : (box27031_4_gram215_left.bind (run row27031Orientation.signs 10 0x429792a121a0a140a97442a0a470a270a430a410)) = box27031_4_gram216_run0 := by decide +kernel

private theorem box27031_4_gram216_run : box27031_4_gram215_left.bind (run row27031Orientation.signs 10 0x429792a121a0a140a97442a0a470a270a430a410) = box27031_4_gram216_run0 :=
  box27031_4_gram216_run0_eq

def box27031_4_gram216 : Tree 12 := .close 10 0x429792a121a0a140a97442a0a470a270a430a410
private theorem box27031_4_gram216_checked : box27031_4_gram216.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram215_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram216_run (by decide +kernel)

private def box27031_4_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram215_right.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430))).map Grid.toRows)
private def box27031_4_gram217_run0 : Option (Grid 12) := box27031_4_gram217_run0Rows.map Grid.ofRows
private theorem box27031_4_gram217_run0_eq : (box27031_4_gram215_right.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430)) = box27031_4_gram217_run0 := by decide +kernel

private theorem box27031_4_gram217_run : box27031_4_gram215_right.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430) = box27031_4_gram217_run0 :=
  box27031_4_gram217_run0_eq

def box27031_4_gram217 : Tree 12 := .close 10 0x7420429792a121a0a140a97442a0a470a270a430
private theorem box27031_4_gram217_checked : box27031_4_gram217.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram215_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram217_run (by decide +kernel)

def box27031_4_gram215 : Tree 12 := .split 3 0x917471407120 0 10 (-39385486352437) box27031_4_gram216 box27031_4_gram217
private theorem box27031_4_gram215_checked : box27031_4_gram215.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram213_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram215_run box27031_4_gram215_left_eq box27031_4_gram215_right_eq box27031_4_gram216_checked box27031_4_gram217_checked

def box27031_4_gram213 : Tree 12 := .split 1 0xa497 0 7 (64837470614226) box27031_4_gram214 box27031_4_gram215
private theorem box27031_4_gram213_checked : box27031_4_gram213.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram212_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram213_run box27031_4_gram213_left_eq box27031_4_gram213_right_eq box27031_4_gram214_checked box27031_4_gram215_checked

private def box27031_4_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram212_right.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_4_gram218_run0 : Option (Grid 12) := box27031_4_gram218_run0Rows.map Grid.ofRows
private theorem box27031_4_gram218_run0_eq : (box27031_4_gram212_right.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_4_gram218_run0 := by decide +kernel

private theorem box27031_4_gram218_run : box27031_4_gram212_right.bind (run row27031Orientation.signs 2 0x73417140) = box27031_4_gram218_run0 :=
  box27031_4_gram218_run0_eq

private def box27031_4_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram218_run0 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box27031_4_gram218_left : Option (Grid 12) := box27031_4_gram218_leftRows.map Grid.ofRows
private theorem box27031_4_gram218_left_eq : splitChild? row27031Orientation.signs box27031_4_gram218_run0 0 0 0 7 (64837470614226) false = box27031_4_gram218_left := by decide +kernel

private def box27031_4_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram218_run0 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box27031_4_gram218_right : Option (Grid 12) := box27031_4_gram218_rightRows.map Grid.ofRows
private theorem box27031_4_gram218_right_eq : splitChild? row27031Orientation.signs box27031_4_gram218_run0 0 0 0 7 (64837470614226) true = box27031_4_gram218_right := by decide +kernel

private def box27031_4_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram218_left.bind (run row27031Orientation.signs 10 0xa48384a0a47080a3a471a3707340714071307320))).map Grid.toRows)
private def box27031_4_gram219_run0 : Option (Grid 12) := box27031_4_gram219_run0Rows.map Grid.ofRows
private theorem box27031_4_gram219_run0_eq : (box27031_4_gram218_left.bind (run row27031Orientation.signs 10 0xa48384a0a47080a3a471a3707340714071307320)) = box27031_4_gram219_run0 := by decide +kernel

private theorem box27031_4_gram219_run : box27031_4_gram218_left.bind (run row27031Orientation.signs 10 0xa48384a0a47080a3a471a3707340714071307320) = box27031_4_gram219_run0 :=
  box27031_4_gram219_run0_eq

def box27031_4_gram219 : Tree 12 := .close 10 0xa48384a0a47080a3a471a3707340714071307320
private theorem box27031_4_gram219_checked : box27031_4_gram219.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram218_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram219_run (by decide +kernel)

private def box27031_4_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram218_right.bind (run row27031Orientation.signs 12 0xa48084708740843080a48073a4707340a471734171407130))).map Grid.toRows)
private def box27031_4_gram220_run0 : Option (Grid 12) := box27031_4_gram220_run0Rows.map Grid.ofRows
private theorem box27031_4_gram220_run0_eq : (box27031_4_gram218_right.bind (run row27031Orientation.signs 12 0xa48084708740843080a48073a4707340a471734171407130)) = box27031_4_gram220_run0 := by decide +kernel

private theorem box27031_4_gram220_run : box27031_4_gram218_right.bind (run row27031Orientation.signs 12 0xa48084708740843080a48073a4707340a471734171407130) = box27031_4_gram220_run0 :=
  box27031_4_gram220_run0_eq

def box27031_4_gram220 : Tree 12 := .close 12 0xa48084708740843080a48073a4707340a471734171407130
private theorem box27031_4_gram220_checked : box27031_4_gram220.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram218_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram220_run (by decide +kernel)

def box27031_4_gram218 : Tree 12 := .split 2 0x73417140 0 7 (64837470614226) box27031_4_gram219 box27031_4_gram220
private theorem box27031_4_gram218_checked : box27031_4_gram218.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram212_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram218_run box27031_4_gram218_left_eq box27031_4_gram218_right_eq box27031_4_gram219_checked box27031_4_gram220_checked

def box27031_4_gram212 : Tree 12 := .split 3 0xa430a130a410 4 7 (-64837470614227) box27031_4_gram213 box27031_4_gram218
private theorem box27031_4_gram212_checked : box27031_4_gram212.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram200_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram212_run box27031_4_gram212_left_eq box27031_4_gram212_right_eq box27031_4_gram213_checked box27031_4_gram218_checked

def box27031_4_gram200 : Tree 12 := .split 0 0x0 0 10 (-63135425826828) box27031_4_gram201 box27031_4_gram212
private theorem box27031_4_gram200_checked : box27031_4_gram200.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram132_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram200_run box27031_4_gram200_left_eq box27031_4_gram200_right_eq box27031_4_gram201_checked box27031_4_gram212_checked

def box27031_4_gram132 : Tree 12 := .split 1 0x7120 4 7 (-111770001300544) box27031_4_gram133 box27031_4_gram200
theorem box27031_4_gram132_checked : box27031_4_gram132.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram131_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram132_run box27031_4_gram132_left_eq box27031_4_gram132_right_eq box27031_4_gram133_checked box27031_4_gram200_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
