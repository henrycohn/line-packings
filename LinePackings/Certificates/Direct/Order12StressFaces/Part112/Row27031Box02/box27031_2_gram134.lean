module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.Bounds

/-! # Gram checks for row 27031 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_2_gram134_run : box27031_2_gram133_left.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram133_left :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram133_left

private def box27031_2_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram133_left 0 0 4 7 (-110324860391599) false).map Grid.toRows)
private def box27031_2_gram134_left : Option (Grid 12) := box27031_2_gram134_leftRows.map Grid.ofRows
private theorem box27031_2_gram134_left_eq : splitChild? row27031Orientation.signs box27031_2_gram133_left 0 0 4 7 (-110324860391599) false = box27031_2_gram134_left := by decide +kernel

private def box27031_2_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram133_left 0 0 4 7 (-110324860391599) true).map Grid.toRows)
private def box27031_2_gram134_right : Option (Grid 12) := box27031_2_gram134_rightRows.map Grid.ofRows
private theorem box27031_2_gram134_right_eq : splitChild? row27031Orientation.signs box27031_2_gram133_left 0 0 4 7 (-110324860391599) true = box27031_2_gram134_right := by decide +kernel

private def box27031_2_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram134_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_2_gram135_run0 : Option (Grid 12) := box27031_2_gram135_run0Rows.map Grid.ofRows
private theorem box27031_2_gram135_run0_eq : (box27031_2_gram134_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_2_gram135_run0 := by decide +kernel

private theorem box27031_2_gram135_run : box27031_2_gram134_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_2_gram135_run0 :=
  box27031_2_gram135_run0_eq

private def box27031_2_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram135_run0 0 0 0 10 (-61814350029590) false).map Grid.toRows)
private def box27031_2_gram135_left : Option (Grid 12) := box27031_2_gram135_leftRows.map Grid.ofRows
private theorem box27031_2_gram135_left_eq : splitChild? row27031Orientation.signs box27031_2_gram135_run0 0 0 0 10 (-61814350029590) false = box27031_2_gram135_left := by decide +kernel

private def box27031_2_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram135_run0 0 0 0 10 (-61814350029590) true).map Grid.toRows)
private def box27031_2_gram135_right : Option (Grid 12) := box27031_2_gram135_rightRows.map Grid.ofRows
private theorem box27031_2_gram135_right_eq : splitChild? row27031Orientation.signs box27031_2_gram135_run0 0 0 0 10 (-61814350029590) true = box27031_2_gram135_right := by decide +kernel

private theorem box27031_2_gram136_run : box27031_2_gram135_left.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram135_left :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram135_left

private def box27031_2_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram135_left 0 0 0 7 (63039195157742) false).map Grid.toRows)
private def box27031_2_gram136_left : Option (Grid 12) := box27031_2_gram136_leftRows.map Grid.ofRows
private theorem box27031_2_gram136_left_eq : splitChild? row27031Orientation.signs box27031_2_gram135_left 0 0 0 7 (63039195157742) false = box27031_2_gram136_left := by decide +kernel

private def box27031_2_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram135_left 0 0 0 7 (63039195157742) true).map Grid.toRows)
private def box27031_2_gram136_right : Option (Grid 12) := box27031_2_gram136_rightRows.map Grid.ofRows
private theorem box27031_2_gram136_right_eq : splitChild? row27031Orientation.signs box27031_2_gram135_left 0 0 0 7 (63039195157742) true = box27031_2_gram136_right := by decide +kernel

private def box27031_2_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram136_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_2_gram137_run0 : Option (Grid 12) := box27031_2_gram137_run0Rows.map Grid.ofRows
private theorem box27031_2_gram137_run0_eq : (box27031_2_gram136_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_2_gram137_run0 := by decide +kernel

private theorem box27031_2_gram137_run : box27031_2_gram136_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_2_gram137_run0 :=
  box27031_2_gram137_run0_eq

private def box27031_2_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram137_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box27031_2_gram137_left : Option (Grid 12) := box27031_2_gram137_leftRows.map Grid.ofRows
private theorem box27031_2_gram137_left_eq : splitChild? row27031Orientation.signs box27031_2_gram137_run0 0 0 4 7 (-157610525625456) false = box27031_2_gram137_left := by decide +kernel

private def box27031_2_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram137_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box27031_2_gram137_right : Option (Grid 12) := box27031_2_gram137_rightRows.map Grid.ofRows
private theorem box27031_2_gram137_right_eq : splitChild? row27031Orientation.signs box27031_2_gram137_run0 0 0 4 7 (-157610525625456) true = box27031_2_gram137_right := by decide +kernel

private def box27031_2_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram137_left.bind (run row27031Orientation.signs 4 0x90419174a4977194))).map Grid.toRows)
private def box27031_2_gram138_run0 : Option (Grid 12) := box27031_2_gram138_run0Rows.map Grid.ofRows
private theorem box27031_2_gram138_run0_eq : (box27031_2_gram137_left.bind (run row27031Orientation.signs 4 0x90419174a4977194)) = box27031_2_gram138_run0 := by decide +kernel

private theorem box27031_2_gram138_run : box27031_2_gram137_left.bind (run row27031Orientation.signs 4 0x90419174a4977194) = box27031_2_gram138_run0 :=
  box27031_2_gram138_run0_eq

private def box27031_2_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram138_run0 0 0 0 10 (-85661323501211) false).map Grid.toRows)
private def box27031_2_gram138_left : Option (Grid 12) := box27031_2_gram138_leftRows.map Grid.ofRows
private theorem box27031_2_gram138_left_eq : splitChild? row27031Orientation.signs box27031_2_gram138_run0 0 0 0 10 (-85661323501211) false = box27031_2_gram138_left := by decide +kernel

private def box27031_2_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram138_run0 0 0 0 10 (-85661323501211) true).map Grid.toRows)
private def box27031_2_gram138_right : Option (Grid 12) := box27031_2_gram138_rightRows.map Grid.ofRows
private theorem box27031_2_gram138_right_eq : splitChild? row27031Orientation.signs box27031_2_gram138_run0 0 0 0 10 (-85661323501211) true = box27031_2_gram138_right := by decide +kernel

private theorem box27031_2_gram139_run : box27031_2_gram138_left.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram138_left :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram138_left

private def box27031_2_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram138_left 0 0 0 7 (39396362540814) false).map Grid.toRows)
private def box27031_2_gram139_left : Option (Grid 12) := box27031_2_gram139_leftRows.map Grid.ofRows
private theorem box27031_2_gram139_left_eq : splitChild? row27031Orientation.signs box27031_2_gram138_left 0 0 0 7 (39396362540814) false = box27031_2_gram139_left := by decide +kernel

private def box27031_2_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram138_left 0 0 0 7 (39396362540814) true).map Grid.toRows)
private def box27031_2_gram139_right : Option (Grid 12) := box27031_2_gram139_rightRows.map Grid.ofRows
private theorem box27031_2_gram139_right_eq : splitChild? row27031Orientation.signs box27031_2_gram138_left 0 0 0 7 (39396362540814) true = box27031_2_gram139_right := by decide +kernel

private theorem box27031_2_gram140_run : box27031_2_gram139_left.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram139_left :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram139_left

private def box27031_2_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram139_left 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram140_left : Option (Grid 12) := box27031_2_gram140_leftRows.map Grid.ofRows
private theorem box27031_2_gram140_left_eq : splitChild? row27031Orientation.signs box27031_2_gram139_left 0 0 4 7 (-181253358242384) false = box27031_2_gram140_left := by decide +kernel

private def box27031_2_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram139_left 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram140_right : Option (Grid 12) := box27031_2_gram140_rightRows.map Grid.ofRows
private theorem box27031_2_gram140_right_eq : splitChild? row27031Orientation.signs box27031_2_gram139_left 0 0 4 7 (-181253358242384) true = box27031_2_gram140_right := by decide +kernel

private def box27031_2_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram140_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_2_gram141_run0 : Option (Grid 12) := box27031_2_gram141_run0Rows.map Grid.ofRows
private theorem box27031_2_gram141_run0_eq : (box27031_2_gram140_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_2_gram141_run0 := by decide +kernel

private theorem box27031_2_gram141_run : box27031_2_gram140_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_2_gram141_run0 :=
  box27031_2_gram141_run0_eq

def box27031_2_gram141 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_2_gram141_checked : box27031_2_gram141.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram140_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram141_run (by decide +kernel)

private def box27031_2_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram140_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_2_gram142_run0 : Option (Grid 12) := box27031_2_gram142_run0Rows.map Grid.ofRows
private theorem box27031_2_gram142_run0_eq : (box27031_2_gram140_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_2_gram142_run0 := by decide +kernel

private theorem box27031_2_gram142_run : box27031_2_gram140_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_2_gram142_run0 :=
  box27031_2_gram142_run0_eq

def box27031_2_gram142 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_2_gram142_checked : box27031_2_gram142.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram140_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram142_run (by decide +kernel)

def box27031_2_gram140 : Tree 12 := .split 0 0x0 4 7 (-181253358242384) box27031_2_gram141 box27031_2_gram142
private theorem box27031_2_gram140_checked : box27031_2_gram140.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram139_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram140_run box27031_2_gram140_left_eq box27031_2_gram140_right_eq box27031_2_gram141_checked box27031_2_gram142_checked

private theorem box27031_2_gram143_run : box27031_2_gram139_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram139_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram139_right

private def box27031_2_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram139_right 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram143_left : Option (Grid 12) := box27031_2_gram143_leftRows.map Grid.ofRows
private theorem box27031_2_gram143_left_eq : splitChild? row27031Orientation.signs box27031_2_gram139_right 0 0 4 7 (-181253358242384) false = box27031_2_gram143_left := by decide +kernel

private def box27031_2_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram139_right 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram143_right : Option (Grid 12) := box27031_2_gram143_rightRows.map Grid.ofRows
private theorem box27031_2_gram143_right_eq : splitChild? row27031Orientation.signs box27031_2_gram139_right 0 0 4 7 (-181253358242384) true = box27031_2_gram143_right := by decide +kernel

private def box27031_2_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram143_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_2_gram144_run0 : Option (Grid 12) := box27031_2_gram144_run0Rows.map Grid.ofRows
private theorem box27031_2_gram144_run0_eq : (box27031_2_gram143_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_2_gram144_run0 := by decide +kernel

private theorem box27031_2_gram144_run : box27031_2_gram143_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_2_gram144_run0 :=
  box27031_2_gram144_run0_eq

def box27031_2_gram144 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_2_gram144_checked : box27031_2_gram144.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram143_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram144_run (by decide +kernel)

private def box27031_2_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram143_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_2_gram145_run0 : Option (Grid 12) := box27031_2_gram145_run0Rows.map Grid.ofRows
private theorem box27031_2_gram145_run0_eq : (box27031_2_gram143_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_2_gram145_run0 := by decide +kernel

private theorem box27031_2_gram145_run : box27031_2_gram143_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_2_gram145_run0 :=
  box27031_2_gram145_run0_eq

def box27031_2_gram145 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_2_gram145_checked : box27031_2_gram145.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram143_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram145_run (by decide +kernel)

def box27031_2_gram143 : Tree 12 := .split 0 0x0 4 7 (-181253358242384) box27031_2_gram144 box27031_2_gram145
private theorem box27031_2_gram143_checked : box27031_2_gram143.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram139_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram143_run box27031_2_gram143_left_eq box27031_2_gram143_right_eq box27031_2_gram144_checked box27031_2_gram145_checked

def box27031_2_gram139 : Tree 12 := .split 0 0x0 0 7 (39396362540814) box27031_2_gram140 box27031_2_gram143
private theorem box27031_2_gram139_checked : box27031_2_gram139.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram138_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram139_run box27031_2_gram139_left_eq box27031_2_gram139_right_eq box27031_2_gram140_checked box27031_2_gram143_checked

private def box27031_2_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram138_right.bind (run row27031Orientation.signs 2 0x90a7a430))).map Grid.toRows)
private def box27031_2_gram146_run0 : Option (Grid 12) := box27031_2_gram146_run0Rows.map Grid.ofRows
private theorem box27031_2_gram146_run0_eq : (box27031_2_gram138_right.bind (run row27031Orientation.signs 2 0x90a7a430)) = box27031_2_gram146_run0 := by decide +kernel

private theorem box27031_2_gram146_run : box27031_2_gram138_right.bind (run row27031Orientation.signs 2 0x90a7a430) = box27031_2_gram146_run0 :=
  box27031_2_gram146_run0_eq

private def box27031_2_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram146_run0 0 0 0 7 (39396362540814) false).map Grid.toRows)
private def box27031_2_gram146_left : Option (Grid 12) := box27031_2_gram146_leftRows.map Grid.ofRows
private theorem box27031_2_gram146_left_eq : splitChild? row27031Orientation.signs box27031_2_gram146_run0 0 0 0 7 (39396362540814) false = box27031_2_gram146_left := by decide +kernel

private def box27031_2_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram146_run0 0 0 0 7 (39396362540814) true).map Grid.toRows)
private def box27031_2_gram146_right : Option (Grid 12) := box27031_2_gram146_rightRows.map Grid.ofRows
private theorem box27031_2_gram146_right_eq : splitChild? row27031Orientation.signs box27031_2_gram146_run0 0 0 0 7 (39396362540814) true = box27031_2_gram146_right := by decide +kernel

private def box27031_2_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram146_left.bind (run row27031Orientation.signs 5 0xa094a974a07474a0a470))).map Grid.toRows)
private def box27031_2_gram147_run0 : Option (Grid 12) := box27031_2_gram147_run0Rows.map Grid.ofRows
private theorem box27031_2_gram147_run0_eq : (box27031_2_gram146_left.bind (run row27031Orientation.signs 5 0xa094a974a07474a0a470)) = box27031_2_gram147_run0 := by decide +kernel

private theorem box27031_2_gram147_run : box27031_2_gram146_left.bind (run row27031Orientation.signs 5 0xa094a974a07474a0a470) = box27031_2_gram147_run0 :=
  box27031_2_gram147_run0_eq

def box27031_2_gram147 : Tree 12 := .close 5 0xa094a974a07474a0a470
private theorem box27031_2_gram147_checked : box27031_2_gram147.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram146_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram147_run (by decide +kernel)

private def box27031_2_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram146_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470))).map Grid.toRows)
private def box27031_2_gram148_run0 : Option (Grid 12) := box27031_2_gram148_run0Rows.map Grid.ofRows
private theorem box27031_2_gram148_run0_eq : (box27031_2_gram146_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470)) = box27031_2_gram148_run0 := by decide +kernel

private theorem box27031_2_gram148_run : box27031_2_gram146_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470) = box27031_2_gram148_run0 :=
  box27031_2_gram148_run0_eq

def box27031_2_gram148 : Tree 12 := .close 5 0x109790a4a97474a0a470
private theorem box27031_2_gram148_checked : box27031_2_gram148.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram146_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram148_run (by decide +kernel)

def box27031_2_gram146 : Tree 12 := .split 2 0x90a7a430 0 7 (39396362540814) box27031_2_gram147 box27031_2_gram148
private theorem box27031_2_gram146_checked : box27031_2_gram146.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram138_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram146_run box27031_2_gram146_left_eq box27031_2_gram146_right_eq box27031_2_gram147_checked box27031_2_gram148_checked

def box27031_2_gram138 : Tree 12 := .split 4 0x90419174a4977194 0 10 (-85661323501211) box27031_2_gram139 box27031_2_gram146
private theorem box27031_2_gram138_checked : box27031_2_gram138.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram137_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram138_run box27031_2_gram138_left_eq box27031_2_gram138_right_eq box27031_2_gram139_checked box27031_2_gram146_checked

private theorem box27031_2_gram149_run : box27031_2_gram137_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram137_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram137_right

private def box27031_2_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram137_right 0 0 0 10 (-85661323501211) false).map Grid.toRows)
private def box27031_2_gram149_left : Option (Grid 12) := box27031_2_gram149_leftRows.map Grid.ofRows
private theorem box27031_2_gram149_left_eq : splitChild? row27031Orientation.signs box27031_2_gram137_right 0 0 0 10 (-85661323501211) false = box27031_2_gram149_left := by decide +kernel

private def box27031_2_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram137_right 0 0 0 10 (-85661323501211) true).map Grid.toRows)
private def box27031_2_gram149_right : Option (Grid 12) := box27031_2_gram149_rightRows.map Grid.ofRows
private theorem box27031_2_gram149_right_eq : splitChild? row27031Orientation.signs box27031_2_gram137_right 0 0 0 10 (-85661323501211) true = box27031_2_gram149_right := by decide +kernel

private def box27031_2_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram149_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_2_gram150_run0 : Option (Grid 12) := box27031_2_gram150_run0Rows.map Grid.ofRows
private theorem box27031_2_gram150_run0_eq : (box27031_2_gram149_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_2_gram150_run0 := by decide +kernel

private theorem box27031_2_gram150_run : box27031_2_gram149_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_2_gram150_run0 :=
  box27031_2_gram150_run0_eq

private def box27031_2_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram150_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram150_left : Option (Grid 12) := box27031_2_gram150_leftRows.map Grid.ofRows
private theorem box27031_2_gram150_left_eq : splitChild? row27031Orientation.signs box27031_2_gram150_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram150_left := by decide +kernel

private def box27031_2_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram150_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram150_right : Option (Grid 12) := box27031_2_gram150_rightRows.map Grid.ofRows
private theorem box27031_2_gram150_right_eq : splitChild? row27031Orientation.signs box27031_2_gram150_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram150_right := by decide +kernel

private def box27031_2_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram150_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_2_gram151_run0 : Option (Grid 12) := box27031_2_gram151_run0Rows.map Grid.ofRows
private theorem box27031_2_gram151_run0_eq : (box27031_2_gram150_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_2_gram151_run0 := by decide +kernel

private theorem box27031_2_gram151_run : box27031_2_gram150_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_2_gram151_run0 :=
  box27031_2_gram151_run0_eq

def box27031_2_gram151 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_2_gram151_checked : box27031_2_gram151.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram150_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram151_run (by decide +kernel)

private def box27031_2_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram150_right.bind (run row27031Orientation.signs 6 0x40a7a4717140713073417140))).map Grid.toRows)
private def box27031_2_gram152_run0 : Option (Grid 12) := box27031_2_gram152_run0Rows.map Grid.ofRows
private theorem box27031_2_gram152_run0_eq : (box27031_2_gram150_right.bind (run row27031Orientation.signs 6 0x40a7a4717140713073417140)) = box27031_2_gram152_run0 := by decide +kernel

private theorem box27031_2_gram152_run : box27031_2_gram150_right.bind (run row27031Orientation.signs 6 0x40a7a4717140713073417140) = box27031_2_gram152_run0 :=
  box27031_2_gram152_run0_eq

def box27031_2_gram152 : Tree 12 := .close 6 0x40a7a4717140713073417140
private theorem box27031_2_gram152_checked : box27031_2_gram152.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram150_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram152_run (by decide +kernel)

def box27031_2_gram150 : Tree 12 := .split 1 0xa130 4 7 (-133967693008528) box27031_2_gram151 box27031_2_gram152
private theorem box27031_2_gram150_checked : box27031_2_gram150.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram149_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram150_run box27031_2_gram150_left_eq box27031_2_gram150_right_eq box27031_2_gram151_checked box27031_2_gram152_checked

private def box27031_2_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram149_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_2_gram153_run0 : Option (Grid 12) := box27031_2_gram153_run0Rows.map Grid.ofRows
private theorem box27031_2_gram153_run0_eq : (box27031_2_gram149_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_2_gram153_run0 := by decide +kernel

private theorem box27031_2_gram153_run : box27031_2_gram149_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_2_gram153_run0 :=
  box27031_2_gram153_run0_eq

private def box27031_2_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram153_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram153_left : Option (Grid 12) := box27031_2_gram153_leftRows.map Grid.ofRows
private theorem box27031_2_gram153_left_eq : splitChild? row27031Orientation.signs box27031_2_gram153_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram153_left := by decide +kernel

private def box27031_2_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram153_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram153_right : Option (Grid 12) := box27031_2_gram153_rightRows.map Grid.ofRows
private theorem box27031_2_gram153_right_eq : splitChild? row27031Orientation.signs box27031_2_gram153_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram153_right := by decide +kernel

private def box27031_2_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram153_left.bind (run row27031Orientation.signs 2 0xa497a470))).map Grid.toRows)
private def box27031_2_gram154_run0 : Option (Grid 12) := box27031_2_gram154_run0Rows.map Grid.ofRows
private theorem box27031_2_gram154_run0_eq : (box27031_2_gram153_left.bind (run row27031Orientation.signs 2 0xa497a470)) = box27031_2_gram154_run0 := by decide +kernel

private theorem box27031_2_gram154_run : box27031_2_gram153_left.bind (run row27031Orientation.signs 2 0xa497a470) = box27031_2_gram154_run0 :=
  box27031_2_gram154_run0_eq

def box27031_2_gram154 : Tree 12 := .close 2 0xa497a470
private theorem box27031_2_gram154_checked : box27031_2_gram154.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram153_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram154_run (by decide +kernel)

private def box27031_2_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram153_right.bind (run row27031Orientation.signs 2 0xa074a470))).map Grid.toRows)
private def box27031_2_gram155_run0 : Option (Grid 12) := box27031_2_gram155_run0Rows.map Grid.ofRows
private theorem box27031_2_gram155_run0_eq : (box27031_2_gram153_right.bind (run row27031Orientation.signs 2 0xa074a470)) = box27031_2_gram155_run0 := by decide +kernel

private theorem box27031_2_gram155_run : box27031_2_gram153_right.bind (run row27031Orientation.signs 2 0xa074a470) = box27031_2_gram155_run0 :=
  box27031_2_gram155_run0_eq

def box27031_2_gram155 : Tree 12 := .close 2 0xa074a470
private theorem box27031_2_gram155_checked : box27031_2_gram155.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram153_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram155_run (by decide +kernel)

def box27031_2_gram153 : Tree 12 := .split 1 0xa430 4 7 (-133967693008528) box27031_2_gram154 box27031_2_gram155
private theorem box27031_2_gram153_checked : box27031_2_gram153.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram149_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram153_run box27031_2_gram153_left_eq box27031_2_gram153_right_eq box27031_2_gram154_checked box27031_2_gram155_checked

def box27031_2_gram149 : Tree 12 := .split 0 0x0 0 10 (-85661323501211) box27031_2_gram150 box27031_2_gram153
private theorem box27031_2_gram149_checked : box27031_2_gram149.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram137_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram149_run box27031_2_gram149_left_eq box27031_2_gram149_right_eq box27031_2_gram150_checked box27031_2_gram153_checked

def box27031_2_gram137 : Tree 12 := .split 1 0x7340 4 7 (-157610525625456) box27031_2_gram138 box27031_2_gram149
private theorem box27031_2_gram137_checked : box27031_2_gram137.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram136_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram137_run box27031_2_gram137_left_eq box27031_2_gram137_right_eq box27031_2_gram138_checked box27031_2_gram149_checked

private theorem box27031_2_gram156_run : box27031_2_gram136_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram136_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram136_right

private def box27031_2_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram136_right 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box27031_2_gram156_left : Option (Grid 12) := box27031_2_gram156_leftRows.map Grid.ofRows
private theorem box27031_2_gram156_left_eq : splitChild? row27031Orientation.signs box27031_2_gram136_right 0 0 4 7 (-157610525625456) false = box27031_2_gram156_left := by decide +kernel

private def box27031_2_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram136_right 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box27031_2_gram156_right : Option (Grid 12) := box27031_2_gram156_rightRows.map Grid.ofRows
private theorem box27031_2_gram156_right_eq : splitChild? row27031Orientation.signs box27031_2_gram136_right 0 0 4 7 (-157610525625456) true = box27031_2_gram156_right := by decide +kernel

private def box27031_2_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram156_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_2_gram157_run0 : Option (Grid 12) := box27031_2_gram157_run0Rows.map Grid.ofRows
private theorem box27031_2_gram157_run0_eq : (box27031_2_gram156_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_2_gram157_run0 := by decide +kernel

private theorem box27031_2_gram157_run : box27031_2_gram156_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_2_gram157_run0 :=
  box27031_2_gram157_run0_eq

private def box27031_2_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram157_run0 0 0 0 10 (-85661323501211) false).map Grid.toRows)
private def box27031_2_gram157_left : Option (Grid 12) := box27031_2_gram157_leftRows.map Grid.ofRows
private theorem box27031_2_gram157_left_eq : splitChild? row27031Orientation.signs box27031_2_gram157_run0 0 0 0 10 (-85661323501211) false = box27031_2_gram157_left := by decide +kernel

private def box27031_2_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram157_run0 0 0 0 10 (-85661323501211) true).map Grid.toRows)
private def box27031_2_gram157_right : Option (Grid 12) := box27031_2_gram157_rightRows.map Grid.ofRows
private theorem box27031_2_gram157_right_eq : splitChild? row27031Orientation.signs box27031_2_gram157_run0 0 0 0 10 (-85661323501211) true = box27031_2_gram157_right := by decide +kernel

private def box27031_2_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram157_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_2_gram158_run0 : Option (Grid 12) := box27031_2_gram158_run0Rows.map Grid.ofRows
private theorem box27031_2_gram158_run0_eq : (box27031_2_gram157_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_2_gram158_run0 := by decide +kernel

private theorem box27031_2_gram158_run : box27031_2_gram157_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_2_gram158_run0 :=
  box27031_2_gram158_run0_eq

private def box27031_2_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram158_run0 0 0 0 7 (86682027774670) false).map Grid.toRows)
private def box27031_2_gram158_left : Option (Grid 12) := box27031_2_gram158_leftRows.map Grid.ofRows
private theorem box27031_2_gram158_left_eq : splitChild? row27031Orientation.signs box27031_2_gram158_run0 0 0 0 7 (86682027774670) false = box27031_2_gram158_left := by decide +kernel

private def box27031_2_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram158_run0 0 0 0 7 (86682027774670) true).map Grid.toRows)
private def box27031_2_gram158_right : Option (Grid 12) := box27031_2_gram158_rightRows.map Grid.ofRows
private theorem box27031_2_gram158_right_eq : splitChild? row27031Orientation.signs box27031_2_gram158_run0 0 0 0 7 (86682027774670) true = box27031_2_gram158_right := by decide +kernel

private theorem box27031_2_gram159_run : box27031_2_gram158_left.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram158_left :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram158_left

private def box27031_2_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram158_left 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram159_left : Option (Grid 12) := box27031_2_gram159_leftRows.map Grid.ofRows
private theorem box27031_2_gram159_left_eq : splitChild? row27031Orientation.signs box27031_2_gram158_left 0 0 4 7 (-181253358242384) false = box27031_2_gram159_left := by decide +kernel

private def box27031_2_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram158_left 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram159_right : Option (Grid 12) := box27031_2_gram159_rightRows.map Grid.ofRows
private theorem box27031_2_gram159_right_eq : splitChild? row27031Orientation.signs box27031_2_gram158_left 0 0 4 7 (-181253358242384) true = box27031_2_gram159_right := by decide +kernel

private def box27031_2_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram159_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_2_gram160_run0 : Option (Grid 12) := box27031_2_gram160_run0Rows.map Grid.ofRows
private theorem box27031_2_gram160_run0_eq : (box27031_2_gram159_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_2_gram160_run0 := by decide +kernel

private theorem box27031_2_gram160_run : box27031_2_gram159_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_2_gram160_run0 :=
  box27031_2_gram160_run0_eq

def box27031_2_gram160 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_2_gram160_checked : box27031_2_gram160.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram159_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram160_run (by decide +kernel)

private def box27031_2_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram159_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_2_gram161_run0 : Option (Grid 12) := box27031_2_gram161_run0Rows.map Grid.ofRows
private theorem box27031_2_gram161_run0_eq : (box27031_2_gram159_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_2_gram161_run0 := by decide +kernel

private theorem box27031_2_gram161_run : box27031_2_gram159_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_2_gram161_run0 :=
  box27031_2_gram161_run0_eq

def box27031_2_gram161 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_2_gram161_checked : box27031_2_gram161.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram159_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram161_run (by decide +kernel)

def box27031_2_gram159 : Tree 12 := .split 0 0x0 4 7 (-181253358242384) box27031_2_gram160 box27031_2_gram161
private theorem box27031_2_gram159_checked : box27031_2_gram159.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram158_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram159_run box27031_2_gram159_left_eq box27031_2_gram159_right_eq box27031_2_gram160_checked box27031_2_gram161_checked

private def box27031_2_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram158_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_2_gram162_run0 : Option (Grid 12) := box27031_2_gram162_run0Rows.map Grid.ofRows
private theorem box27031_2_gram162_run0_eq : (box27031_2_gram158_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_2_gram162_run0 := by decide +kernel

private theorem box27031_2_gram162_run : box27031_2_gram158_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_2_gram162_run0 :=
  box27031_2_gram162_run0_eq

private def box27031_2_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram162_run0 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram162_left : Option (Grid 12) := box27031_2_gram162_leftRows.map Grid.ofRows
private theorem box27031_2_gram162_left_eq : splitChild? row27031Orientation.signs box27031_2_gram162_run0 0 0 4 7 (-181253358242384) false = box27031_2_gram162_left := by decide +kernel

private def box27031_2_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram162_run0 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram162_right : Option (Grid 12) := box27031_2_gram162_rightRows.map Grid.ofRows
private theorem box27031_2_gram162_right_eq : splitChild? row27031Orientation.signs box27031_2_gram162_run0 0 0 4 7 (-181253358242384) true = box27031_2_gram162_right := by decide +kernel

private def box27031_2_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram162_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194))).map Grid.toRows)
private def box27031_2_gram163_run0 : Option (Grid 12) := box27031_2_gram163_run0Rows.map Grid.ofRows
private theorem box27031_2_gram163_run0_eq : (box27031_2_gram162_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194)) = box27031_2_gram163_run0 := by decide +kernel

private theorem box27031_2_gram163_run : box27031_2_gram162_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194) = box27031_2_gram163_run0 :=
  box27031_2_gram163_run0_eq

def box27031_2_gram163 : Tree 12 := .close 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194
private theorem box27031_2_gram163_checked : box27031_2_gram163.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram162_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram163_run (by decide +kernel)

private def box27031_2_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram162_right.bind (run row27031Orientation.signs 3 0xa074a4717140))).map Grid.toRows)
private def box27031_2_gram164_run0 : Option (Grid 12) := box27031_2_gram164_run0Rows.map Grid.ofRows
private theorem box27031_2_gram164_run0_eq : (box27031_2_gram162_right.bind (run row27031Orientation.signs 3 0xa074a4717140)) = box27031_2_gram164_run0 := by decide +kernel

private theorem box27031_2_gram164_run : box27031_2_gram162_right.bind (run row27031Orientation.signs 3 0xa074a4717140) = box27031_2_gram164_run0 :=
  box27031_2_gram164_run0_eq

def box27031_2_gram164 : Tree 12 := .close 3 0xa074a4717140
private theorem box27031_2_gram164_checked : box27031_2_gram164.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram162_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram164_run (by decide +kernel)

def box27031_2_gram162 : Tree 12 := .split 1 0xa270 4 7 (-181253358242384) box27031_2_gram163 box27031_2_gram164
private theorem box27031_2_gram162_checked : box27031_2_gram162.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram158_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram162_run box27031_2_gram162_left_eq box27031_2_gram162_right_eq box27031_2_gram163_checked box27031_2_gram164_checked

def box27031_2_gram158 : Tree 12 := .split 1 0xa130 0 7 (86682027774670) box27031_2_gram159 box27031_2_gram162
private theorem box27031_2_gram158_checked : box27031_2_gram158.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram157_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram158_run box27031_2_gram158_left_eq box27031_2_gram158_right_eq box27031_2_gram159_checked box27031_2_gram162_checked

private def box27031_2_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram157_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_2_gram165_run0 : Option (Grid 12) := box27031_2_gram165_run0Rows.map Grid.ofRows
private theorem box27031_2_gram165_run0_eq : (box27031_2_gram157_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_2_gram165_run0 := by decide +kernel

private theorem box27031_2_gram165_run : box27031_2_gram157_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_2_gram165_run0 :=
  box27031_2_gram165_run0_eq

private def box27031_2_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram165_run0 0 0 0 7 (86682027774670) false).map Grid.toRows)
private def box27031_2_gram165_left : Option (Grid 12) := box27031_2_gram165_leftRows.map Grid.ofRows
private theorem box27031_2_gram165_left_eq : splitChild? row27031Orientation.signs box27031_2_gram165_run0 0 0 0 7 (86682027774670) false = box27031_2_gram165_left := by decide +kernel

private def box27031_2_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram165_run0 0 0 0 7 (86682027774670) true).map Grid.toRows)
private def box27031_2_gram165_right : Option (Grid 12) := box27031_2_gram165_rightRows.map Grid.ofRows
private theorem box27031_2_gram165_right_eq : splitChild? row27031Orientation.signs box27031_2_gram165_run0 0 0 0 7 (86682027774670) true = box27031_2_gram165_right := by decide +kernel

private def box27031_2_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram165_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_2_gram166_run0 : Option (Grid 12) := box27031_2_gram166_run0Rows.map Grid.ofRows
private theorem box27031_2_gram166_run0_eq : (box27031_2_gram165_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_2_gram166_run0 := by decide +kernel

private theorem box27031_2_gram166_run : box27031_2_gram165_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_2_gram166_run0 :=
  box27031_2_gram166_run0_eq

private def box27031_2_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram166_run0 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram166_left : Option (Grid 12) := box27031_2_gram166_leftRows.map Grid.ofRows
private theorem box27031_2_gram166_left_eq : splitChild? row27031Orientation.signs box27031_2_gram166_run0 0 0 4 7 (-181253358242384) false = box27031_2_gram166_left := by decide +kernel

private def box27031_2_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram166_run0 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram166_right : Option (Grid 12) := box27031_2_gram166_rightRows.map Grid.ofRows
private theorem box27031_2_gram166_right_eq : splitChild? row27031Orientation.signs box27031_2_gram166_run0 0 0 4 7 (-181253358242384) true = box27031_2_gram166_right := by decide +kernel

private def box27031_2_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram166_left.bind (run row27031Orientation.signs 4 0x109790a4a974a470))).map Grid.toRows)
private def box27031_2_gram167_run0 : Option (Grid 12) := box27031_2_gram167_run0Rows.map Grid.ofRows
private theorem box27031_2_gram167_run0_eq : (box27031_2_gram166_left.bind (run row27031Orientation.signs 4 0x109790a4a974a470)) = box27031_2_gram167_run0 := by decide +kernel

private theorem box27031_2_gram167_run : box27031_2_gram166_left.bind (run row27031Orientation.signs 4 0x109790a4a974a470) = box27031_2_gram167_run0 :=
  box27031_2_gram167_run0_eq

def box27031_2_gram167 : Tree 12 := .close 4 0x109790a4a974a470
private theorem box27031_2_gram167_checked : box27031_2_gram167.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram166_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram167_run (by decide +kernel)

private def box27031_2_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram166_right.bind (run row27031Orientation.signs 1 0xa470))).map Grid.toRows)
private def box27031_2_gram168_run0 : Option (Grid 12) := box27031_2_gram168_run0Rows.map Grid.ofRows
private theorem box27031_2_gram168_run0_eq : (box27031_2_gram166_right.bind (run row27031Orientation.signs 1 0xa470)) = box27031_2_gram168_run0 := by decide +kernel

private theorem box27031_2_gram168_run : box27031_2_gram166_right.bind (run row27031Orientation.signs 1 0xa470) = box27031_2_gram168_run0 :=
  box27031_2_gram168_run0_eq

def box27031_2_gram168 : Tree 12 := .close 1 0xa470
private theorem box27031_2_gram168_checked : box27031_2_gram168.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram166_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram168_run (by decide +kernel)

def box27031_2_gram166 : Tree 12 := .split 1 0x90a7 4 7 (-181253358242384) box27031_2_gram167 box27031_2_gram168
private theorem box27031_2_gram166_checked : box27031_2_gram166.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram165_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram166_run box27031_2_gram166_left_eq box27031_2_gram166_right_eq box27031_2_gram167_checked box27031_2_gram168_checked

private def box27031_2_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram165_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_2_gram169_run0 : Option (Grid 12) := box27031_2_gram169_run0Rows.map Grid.ofRows
private theorem box27031_2_gram169_run0_eq : (box27031_2_gram165_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_2_gram169_run0 := by decide +kernel

private theorem box27031_2_gram169_run : box27031_2_gram165_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_2_gram169_run0 :=
  box27031_2_gram169_run0_eq

private def box27031_2_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram169_run0 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram169_left : Option (Grid 12) := box27031_2_gram169_leftRows.map Grid.ofRows
private theorem box27031_2_gram169_left_eq : splitChild? row27031Orientation.signs box27031_2_gram169_run0 0 0 4 7 (-181253358242384) false = box27031_2_gram169_left := by decide +kernel

private def box27031_2_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram169_run0 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram169_right : Option (Grid 12) := box27031_2_gram169_rightRows.map Grid.ofRows
private theorem box27031_2_gram169_right_eq : splitChild? row27031Orientation.signs box27031_2_gram169_run0 0 0 4 7 (-181253358242384) true = box27031_2_gram169_right := by decide +kernel

private def box27031_2_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram169_left.bind (run row27031Orientation.signs 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194))).map Grid.toRows)
private def box27031_2_gram170_run0 : Option (Grid 12) := box27031_2_gram170_run0Rows.map Grid.ofRows
private theorem box27031_2_gram170_run0_eq : (box27031_2_gram169_left.bind (run row27031Orientation.signs 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194)) = box27031_2_gram170_run0 := by decide +kernel

private theorem box27031_2_gram170_run : box27031_2_gram169_left.bind (run row27031Orientation.signs 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194) = box27031_2_gram170_run0 :=
  box27031_2_gram170_run0_eq

def box27031_2_gram170 : Tree 12 := .close 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194
private theorem box27031_2_gram170_checked : box27031_2_gram170.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram169_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram170_run (by decide +kernel)

private def box27031_2_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram169_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470))).map Grid.toRows)
private def box27031_2_gram171_run0 : Option (Grid 12) := box27031_2_gram171_run0Rows.map Grid.ofRows
private theorem box27031_2_gram171_run0_eq : (box27031_2_gram169_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470)) = box27031_2_gram171_run0 := by decide +kernel

private theorem box27031_2_gram171_run : box27031_2_gram169_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470) = box27031_2_gram171_run0 :=
  box27031_2_gram171_run0_eq

def box27031_2_gram171 : Tree 12 := .close 4 0xa974a94242a0a470
private theorem box27031_2_gram171_checked : box27031_2_gram171.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram169_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram171_run (by decide +kernel)

def box27031_2_gram169 : Tree 12 := .split 1 0xa270 4 7 (-181253358242384) box27031_2_gram170 box27031_2_gram171
private theorem box27031_2_gram169_checked : box27031_2_gram169.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram165_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram169_run box27031_2_gram169_left_eq box27031_2_gram169_right_eq box27031_2_gram170_checked box27031_2_gram171_checked

def box27031_2_gram165 : Tree 12 := .split 1 0xa430 0 7 (86682027774670) box27031_2_gram166 box27031_2_gram169
private theorem box27031_2_gram165_checked : box27031_2_gram165.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram157_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram165_run box27031_2_gram165_left_eq box27031_2_gram165_right_eq box27031_2_gram166_checked box27031_2_gram169_checked

def box27031_2_gram157 : Tree 12 := .split 2 0xa4977194 0 10 (-85661323501211) box27031_2_gram158 box27031_2_gram165
private theorem box27031_2_gram157_checked : box27031_2_gram157.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram156_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram157_run box27031_2_gram157_left_eq box27031_2_gram157_right_eq box27031_2_gram158_checked box27031_2_gram165_checked

private theorem box27031_2_gram172_run : box27031_2_gram156_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram156_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram156_right

private def box27031_2_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram156_right 0 0 0 10 (-85661323501211) false).map Grid.toRows)
private def box27031_2_gram172_left : Option (Grid 12) := box27031_2_gram172_leftRows.map Grid.ofRows
private theorem box27031_2_gram172_left_eq : splitChild? row27031Orientation.signs box27031_2_gram156_right 0 0 0 10 (-85661323501211) false = box27031_2_gram172_left := by decide +kernel

private def box27031_2_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram156_right 0 0 0 10 (-85661323501211) true).map Grid.toRows)
private def box27031_2_gram172_right : Option (Grid 12) := box27031_2_gram172_rightRows.map Grid.ofRows
private theorem box27031_2_gram172_right_eq : splitChild? row27031Orientation.signs box27031_2_gram156_right 0 0 0 10 (-85661323501211) true = box27031_2_gram172_right := by decide +kernel

private def box27031_2_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram172_left.bind (run row27031Orientation.signs 5 0x213032a0a270a130a310))).map Grid.toRows)
private def box27031_2_gram173_run0 : Option (Grid 12) := box27031_2_gram173_run0Rows.map Grid.ofRows
private theorem box27031_2_gram173_run0_eq : (box27031_2_gram172_left.bind (run row27031Orientation.signs 5 0x213032a0a270a130a310)) = box27031_2_gram173_run0 := by decide +kernel

private theorem box27031_2_gram173_run : box27031_2_gram172_left.bind (run row27031Orientation.signs 5 0x213032a0a270a130a310) = box27031_2_gram173_run0 :=
  box27031_2_gram173_run0_eq

private def box27031_2_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram173_run0 0 0 0 7 (86682027774670) false).map Grid.toRows)
private def box27031_2_gram173_left : Option (Grid 12) := box27031_2_gram173_leftRows.map Grid.ofRows
private theorem box27031_2_gram173_left_eq : splitChild? row27031Orientation.signs box27031_2_gram173_run0 0 0 0 7 (86682027774670) false = box27031_2_gram173_left := by decide +kernel

private def box27031_2_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram173_run0 0 0 0 7 (86682027774670) true).map Grid.toRows)
private def box27031_2_gram173_right : Option (Grid 12) := box27031_2_gram173_rightRows.map Grid.ofRows
private theorem box27031_2_gram173_right_eq : splitChild? row27031Orientation.signs box27031_2_gram173_run0 0 0 0 7 (86682027774670) true = box27031_2_gram173_right := by decide +kernel

private def box27031_2_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram173_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270))).map Grid.toRows)
private def box27031_2_gram174_run0 : Option (Grid 12) := box27031_2_gram174_run0Rows.map Grid.ofRows
private theorem box27031_2_gram174_run0_eq : (box27031_2_gram173_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270)) = box27031_2_gram174_run0 := by decide +kernel

private theorem box27031_2_gram174_run : box27031_2_gram173_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270) = box27031_2_gram174_run0 :=
  box27031_2_gram174_run0_eq

private def box27031_2_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram174_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram174_left : Option (Grid 12) := box27031_2_gram174_leftRows.map Grid.ofRows
private theorem box27031_2_gram174_left_eq : splitChild? row27031Orientation.signs box27031_2_gram174_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram174_left := by decide +kernel

private def box27031_2_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram174_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram174_right : Option (Grid 12) := box27031_2_gram174_rightRows.map Grid.ofRows
private theorem box27031_2_gram174_right_eq : splitChild? row27031Orientation.signs box27031_2_gram174_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram174_right := by decide +kernel

private def box27031_2_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram174_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270))).map Grid.toRows)
private def box27031_2_gram175_run0 : Option (Grid 12) := box27031_2_gram175_run0Rows.map Grid.ofRows
private theorem box27031_2_gram175_run0_eq : (box27031_2_gram174_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270)) = box27031_2_gram175_run0 := by decide +kernel

private theorem box27031_2_gram175_run : box27031_2_gram174_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270) = box27031_2_gram175_run0 :=
  box27031_2_gram175_run0_eq

def box27031_2_gram175 : Tree 12 := .close 4 0x742042a7a4974270
private theorem box27031_2_gram175_checked : box27031_2_gram175.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram174_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram175_run (by decide +kernel)

private def box27031_2_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram174_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_2_gram176_run0 : Option (Grid 12) := box27031_2_gram176_run0Rows.map Grid.ofRows
private theorem box27031_2_gram176_run0_eq : (box27031_2_gram174_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_2_gram176_run0 := by decide +kernel

private theorem box27031_2_gram176_run : box27031_2_gram174_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_2_gram176_run0 :=
  box27031_2_gram176_run0_eq

def box27031_2_gram176 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_2_gram176_checked : box27031_2_gram176.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram174_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram176_run (by decide +kernel)

def box27031_2_gram174 : Tree 12 := .split 5 0x42a0423132a0a2704270 4 7 (-133967693008528) box27031_2_gram175 box27031_2_gram176
private theorem box27031_2_gram174_checked : box27031_2_gram174.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram173_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram174_run box27031_2_gram174_left_eq box27031_2_gram174_right_eq box27031_2_gram175_checked box27031_2_gram176_checked

private def box27031_2_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram173_right.bind (run row27031Orientation.signs 3 0x713073407320))).map Grid.toRows)
private def box27031_2_gram177_run0 : Option (Grid 12) := box27031_2_gram177_run0Rows.map Grid.ofRows
private theorem box27031_2_gram177_run0_eq : (box27031_2_gram173_right.bind (run row27031Orientation.signs 3 0x713073407320)) = box27031_2_gram177_run0 := by decide +kernel

private theorem box27031_2_gram177_run : box27031_2_gram173_right.bind (run row27031Orientation.signs 3 0x713073407320) = box27031_2_gram177_run0 :=
  box27031_2_gram177_run0_eq

private def box27031_2_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram177_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram177_left : Option (Grid 12) := box27031_2_gram177_leftRows.map Grid.ofRows
private theorem box27031_2_gram177_left_eq : splitChild? row27031Orientation.signs box27031_2_gram177_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram177_left := by decide +kernel

private def box27031_2_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram177_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram177_right : Option (Grid 12) := box27031_2_gram177_rightRows.map Grid.ofRows
private theorem box27031_2_gram177_right_eq : splitChild? row27031Orientation.signs box27031_2_gram177_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram177_right := by decide +kernel

private def box27031_2_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram177_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194))).map Grid.toRows)
private def box27031_2_gram178_run0 : Option (Grid 12) := box27031_2_gram178_run0Rows.map Grid.ofRows
private theorem box27031_2_gram178_run0_eq : (box27031_2_gram177_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194)) = box27031_2_gram178_run0 := by decide +kernel

private theorem box27031_2_gram178_run : box27031_2_gram177_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194) = box27031_2_gram178_run0 :=
  box27031_2_gram178_run0_eq

def box27031_2_gram178 : Tree 12 := .close 5 0xa074a4717140a4977194
private theorem box27031_2_gram178_checked : box27031_2_gram178.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram177_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram178_run (by decide +kernel)

private def box27031_2_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram177_right.bind (run row27031Orientation.signs 3 0xa074a4717140))).map Grid.toRows)
private def box27031_2_gram179_run0 : Option (Grid 12) := box27031_2_gram179_run0Rows.map Grid.ofRows
private theorem box27031_2_gram179_run0_eq : (box27031_2_gram177_right.bind (run row27031Orientation.signs 3 0xa074a4717140)) = box27031_2_gram179_run0 := by decide +kernel

private theorem box27031_2_gram179_run : box27031_2_gram177_right.bind (run row27031Orientation.signs 3 0xa074a4717140) = box27031_2_gram179_run0 :=
  box27031_2_gram179_run0_eq

def box27031_2_gram179 : Tree 12 := .close 3 0xa074a4717140
private theorem box27031_2_gram179_checked : box27031_2_gram179.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram177_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram179_run (by decide +kernel)

def box27031_2_gram177 : Tree 12 := .split 3 0x713073407320 4 7 (-133967693008528) box27031_2_gram178 box27031_2_gram179
private theorem box27031_2_gram177_checked : box27031_2_gram177.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram173_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram177_run box27031_2_gram177_left_eq box27031_2_gram177_right_eq box27031_2_gram178_checked box27031_2_gram179_checked

def box27031_2_gram173 : Tree 12 := .split 5 0x213032a0a270a130a310 0 7 (86682027774670) box27031_2_gram174 box27031_2_gram177
private theorem box27031_2_gram173_checked : box27031_2_gram173.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram172_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram173_run box27031_2_gram173_left_eq box27031_2_gram173_right_eq box27031_2_gram174_checked box27031_2_gram177_checked

private def box27031_2_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram172_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_2_gram180_run0 : Option (Grid 12) := box27031_2_gram180_run0Rows.map Grid.ofRows
private theorem box27031_2_gram180_run0_eq : (box27031_2_gram172_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_2_gram180_run0 := by decide +kernel

private theorem box27031_2_gram180_run : box27031_2_gram172_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_2_gram180_run0 :=
  box27031_2_gram180_run0_eq

private def box27031_2_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram180_run0 0 0 0 7 (86682027774670) false).map Grid.toRows)
private def box27031_2_gram180_left : Option (Grid 12) := box27031_2_gram180_leftRows.map Grid.ofRows
private theorem box27031_2_gram180_left_eq : splitChild? row27031Orientation.signs box27031_2_gram180_run0 0 0 0 7 (86682027774670) false = box27031_2_gram180_left := by decide +kernel

private def box27031_2_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram180_run0 0 0 0 7 (86682027774670) true).map Grid.toRows)
private def box27031_2_gram180_right : Option (Grid 12) := box27031_2_gram180_rightRows.map Grid.ofRows
private theorem box27031_2_gram180_right_eq : splitChild? row27031Orientation.signs box27031_2_gram180_run0 0 0 0 7 (86682027774670) true = box27031_2_gram180_right := by decide +kernel

private def box27031_2_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram180_left.bind (run row27031Orientation.signs 6 0x4297927474a042a0a470a270))).map Grid.toRows)
private def box27031_2_gram181_run0 : Option (Grid 12) := box27031_2_gram181_run0Rows.map Grid.ofRows
private theorem box27031_2_gram181_run0_eq : (box27031_2_gram180_left.bind (run row27031Orientation.signs 6 0x4297927474a042a0a470a270)) = box27031_2_gram181_run0 := by decide +kernel

private theorem box27031_2_gram181_run : box27031_2_gram180_left.bind (run row27031Orientation.signs 6 0x4297927474a042a0a470a270) = box27031_2_gram181_run0 :=
  box27031_2_gram181_run0_eq

def box27031_2_gram181 : Tree 12 := .close 6 0x4297927474a042a0a470a270
private theorem box27031_2_gram181_checked : box27031_2_gram181.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram180_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram181_run (by decide +kernel)

private def box27031_2_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram180_right.bind (run row27031Orientation.signs 5 0x713090a7a27073407320))).map Grid.toRows)
private def box27031_2_gram182_run0 : Option (Grid 12) := box27031_2_gram182_run0Rows.map Grid.ofRows
private theorem box27031_2_gram182_run0_eq : (box27031_2_gram180_right.bind (run row27031Orientation.signs 5 0x713090a7a27073407320)) = box27031_2_gram182_run0 := by decide +kernel

private theorem box27031_2_gram182_run : box27031_2_gram180_right.bind (run row27031Orientation.signs 5 0x713090a7a27073407320) = box27031_2_gram182_run0 :=
  box27031_2_gram182_run0_eq

private def box27031_2_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram182_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram182_left : Option (Grid 12) := box27031_2_gram182_leftRows.map Grid.ofRows
private theorem box27031_2_gram182_left_eq : splitChild? row27031Orientation.signs box27031_2_gram182_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram182_left := by decide +kernel

private def box27031_2_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram182_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram182_right : Option (Grid 12) := box27031_2_gram182_rightRows.map Grid.ofRows
private theorem box27031_2_gram182_right_eq : splitChild? row27031Orientation.signs box27031_2_gram182_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram182_right := by decide +kernel

private def box27031_2_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram182_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_2_gram183_run0 : Option (Grid 12) := box27031_2_gram183_run0Rows.map Grid.ofRows
private theorem box27031_2_gram183_run0_eq : (box27031_2_gram182_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_2_gram183_run0 := by decide +kernel

private theorem box27031_2_gram183_run : box27031_2_gram182_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_2_gram183_run0 :=
  box27031_2_gram183_run0_eq

def box27031_2_gram183 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_2_gram183_checked : box27031_2_gram183.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram182_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram183_run (by decide +kernel)

private def box27031_2_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram182_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140))).map Grid.toRows)
private def box27031_2_gram184_run0 : Option (Grid 12) := box27031_2_gram184_run0Rows.map Grid.ofRows
private theorem box27031_2_gram184_run0_eq : (box27031_2_gram182_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140)) = box27031_2_gram184_run0 := by decide +kernel

private theorem box27031_2_gram184_run : box27031_2_gram182_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140) = box27031_2_gram184_run0 :=
  box27031_2_gram184_run0_eq

def box27031_2_gram184 : Tree 12 := .close 6 0x10949174907474a0a4707140
private theorem box27031_2_gram184_checked : box27031_2_gram184.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram182_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram184_run (by decide +kernel)

def box27031_2_gram182 : Tree 12 := .split 5 0x713090a7a27073407320 4 7 (-133967693008528) box27031_2_gram183 box27031_2_gram184
private theorem box27031_2_gram182_checked : box27031_2_gram182.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram180_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram182_run box27031_2_gram182_left_eq box27031_2_gram182_right_eq box27031_2_gram183_checked box27031_2_gram184_checked

def box27031_2_gram180 : Tree 12 := .split 1 0xa430 0 7 (86682027774670) box27031_2_gram181 box27031_2_gram182
private theorem box27031_2_gram180_checked : box27031_2_gram180.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram172_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram180_run box27031_2_gram180_left_eq box27031_2_gram180_right_eq box27031_2_gram181_checked box27031_2_gram182_checked

def box27031_2_gram172 : Tree 12 := .split 0 0x0 0 10 (-85661323501211) box27031_2_gram173 box27031_2_gram180
private theorem box27031_2_gram172_checked : box27031_2_gram172.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram156_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram172_run box27031_2_gram172_left_eq box27031_2_gram172_right_eq box27031_2_gram173_checked box27031_2_gram180_checked

def box27031_2_gram156 : Tree 12 := .split 0 0x0 4 7 (-157610525625456) box27031_2_gram157 box27031_2_gram172
private theorem box27031_2_gram156_checked : box27031_2_gram156.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram136_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram156_run box27031_2_gram156_left_eq box27031_2_gram156_right_eq box27031_2_gram157_checked box27031_2_gram172_checked

def box27031_2_gram136 : Tree 12 := .split 0 0x0 0 7 (63039195157742) box27031_2_gram137 box27031_2_gram156
private theorem box27031_2_gram136_checked : box27031_2_gram136.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram135_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram136_run box27031_2_gram136_left_eq box27031_2_gram136_right_eq box27031_2_gram137_checked box27031_2_gram156_checked

private def box27031_2_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram135_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_2_gram185_run0 : Option (Grid 12) := box27031_2_gram185_run0Rows.map Grid.ofRows
private theorem box27031_2_gram185_run0_eq : (box27031_2_gram135_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_2_gram185_run0 := by decide +kernel

private theorem box27031_2_gram185_run : box27031_2_gram135_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_2_gram185_run0 :=
  box27031_2_gram185_run0_eq

private def box27031_2_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram185_run0 0 0 0 7 (63039195157742) false).map Grid.toRows)
private def box27031_2_gram185_left : Option (Grid 12) := box27031_2_gram185_leftRows.map Grid.ofRows
private theorem box27031_2_gram185_left_eq : splitChild? row27031Orientation.signs box27031_2_gram185_run0 0 0 0 7 (63039195157742) false = box27031_2_gram185_left := by decide +kernel

private def box27031_2_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram185_run0 0 0 0 7 (63039195157742) true).map Grid.toRows)
private def box27031_2_gram185_right : Option (Grid 12) := box27031_2_gram185_rightRows.map Grid.ofRows
private theorem box27031_2_gram185_right_eq : splitChild? row27031Orientation.signs box27031_2_gram185_run0 0 0 0 7 (63039195157742) true = box27031_2_gram185_right := by decide +kernel

private def box27031_2_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram185_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_2_gram186_run0 : Option (Grid 12) := box27031_2_gram186_run0Rows.map Grid.ofRows
private theorem box27031_2_gram186_run0_eq : (box27031_2_gram185_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_2_gram186_run0 := by decide +kernel

private theorem box27031_2_gram186_run : box27031_2_gram185_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_2_gram186_run0 :=
  box27031_2_gram186_run0_eq

private def box27031_2_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram186_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box27031_2_gram186_left : Option (Grid 12) := box27031_2_gram186_leftRows.map Grid.ofRows
private theorem box27031_2_gram186_left_eq : splitChild? row27031Orientation.signs box27031_2_gram186_run0 0 0 4 7 (-157610525625456) false = box27031_2_gram186_left := by decide +kernel

private def box27031_2_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram186_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box27031_2_gram186_right : Option (Grid 12) := box27031_2_gram186_rightRows.map Grid.ofRows
private theorem box27031_2_gram186_right_eq : splitChild? row27031Orientation.signs box27031_2_gram186_run0 0 0 4 7 (-157610525625456) true = box27031_2_gram186_right := by decide +kernel

private def box27031_2_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram186_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470))).map Grid.toRows)
private def box27031_2_gram187_run0 : Option (Grid 12) := box27031_2_gram187_run0Rows.map Grid.ofRows
private theorem box27031_2_gram187_run0_eq : (box27031_2_gram186_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470)) = box27031_2_gram187_run0 := by decide +kernel

private theorem box27031_2_gram187_run : box27031_2_gram186_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470) = box27031_2_gram187_run0 :=
  box27031_2_gram187_run0_eq

def box27031_2_gram187 : Tree 12 := .close 4 0xa497a940a497a470
private theorem box27031_2_gram187_checked : box27031_2_gram187.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram186_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram187_run (by decide +kernel)

private def box27031_2_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram186_right.bind (run row27031Orientation.signs 6 0xa74074a9a497a97474a0a470))).map Grid.toRows)
private def box27031_2_gram188_run0 : Option (Grid 12) := box27031_2_gram188_run0Rows.map Grid.ofRows
private theorem box27031_2_gram188_run0_eq : (box27031_2_gram186_right.bind (run row27031Orientation.signs 6 0xa74074a9a497a97474a0a470)) = box27031_2_gram188_run0 := by decide +kernel

private theorem box27031_2_gram188_run : box27031_2_gram186_right.bind (run row27031Orientation.signs 6 0xa74074a9a497a97474a0a470) = box27031_2_gram188_run0 :=
  box27031_2_gram188_run0_eq

def box27031_2_gram188 : Tree 12 := .close 6 0xa74074a9a497a97474a0a470
private theorem box27031_2_gram188_checked : box27031_2_gram188.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram186_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram188_run (by decide +kernel)

def box27031_2_gram186 : Tree 12 := .split 1 0x90a7 4 7 (-157610525625456) box27031_2_gram187 box27031_2_gram188
private theorem box27031_2_gram186_checked : box27031_2_gram186.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram185_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram186_run box27031_2_gram186_left_eq box27031_2_gram186_right_eq box27031_2_gram187_checked box27031_2_gram188_checked

private theorem box27031_2_gram189_run : box27031_2_gram185_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram185_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram185_right

private def box27031_2_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram185_right 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box27031_2_gram189_left : Option (Grid 12) := box27031_2_gram189_leftRows.map Grid.ofRows
private theorem box27031_2_gram189_left_eq : splitChild? row27031Orientation.signs box27031_2_gram185_right 0 0 4 7 (-157610525625456) false = box27031_2_gram189_left := by decide +kernel

private def box27031_2_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram185_right 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box27031_2_gram189_right : Option (Grid 12) := box27031_2_gram189_rightRows.map Grid.ofRows
private theorem box27031_2_gram189_right_eq : splitChild? row27031Orientation.signs box27031_2_gram185_right 0 0 4 7 (-157610525625456) true = box27031_2_gram189_right := by decide +kernel

private def box27031_2_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram189_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_2_gram190_run0 : Option (Grid 12) := box27031_2_gram190_run0Rows.map Grid.ofRows
private theorem box27031_2_gram190_run0_eq : (box27031_2_gram189_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_2_gram190_run0 := by decide +kernel

private theorem box27031_2_gram190_run : box27031_2_gram189_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_2_gram190_run0 :=
  box27031_2_gram190_run0_eq

private def box27031_2_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram190_run0 0 0 0 10 (-37967376557970) false).map Grid.toRows)
private def box27031_2_gram190_left : Option (Grid 12) := box27031_2_gram190_leftRows.map Grid.ofRows
private theorem box27031_2_gram190_left_eq : splitChild? row27031Orientation.signs box27031_2_gram190_run0 0 0 0 10 (-37967376557970) false = box27031_2_gram190_left := by decide +kernel

private def box27031_2_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram190_run0 0 0 0 10 (-37967376557970) true).map Grid.toRows)
private def box27031_2_gram190_right : Option (Grid 12) := box27031_2_gram190_rightRows.map Grid.ofRows
private theorem box27031_2_gram190_right_eq : splitChild? row27031Orientation.signs box27031_2_gram190_run0 0 0 0 10 (-37967376557970) true = box27031_2_gram190_right := by decide +kernel

private theorem box27031_2_gram191_run : box27031_2_gram190_left.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram190_left :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram190_left

private def box27031_2_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram190_left 0 0 0 7 (86682027774670) false).map Grid.toRows)
private def box27031_2_gram191_left : Option (Grid 12) := box27031_2_gram191_leftRows.map Grid.ofRows
private theorem box27031_2_gram191_left_eq : splitChild? row27031Orientation.signs box27031_2_gram190_left 0 0 0 7 (86682027774670) false = box27031_2_gram191_left := by decide +kernel

private def box27031_2_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram190_left 0 0 0 7 (86682027774670) true).map Grid.toRows)
private def box27031_2_gram191_right : Option (Grid 12) := box27031_2_gram191_rightRows.map Grid.ofRows
private theorem box27031_2_gram191_right_eq : splitChild? row27031Orientation.signs box27031_2_gram190_left 0 0 0 7 (86682027774670) true = box27031_2_gram191_right := by decide +kernel

private def box27031_2_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram191_left.bind (run row27031Orientation.signs 6 0xa974a94090a7a49774a0a470))).map Grid.toRows)
private def box27031_2_gram192_run0 : Option (Grid 12) := box27031_2_gram192_run0Rows.map Grid.ofRows
private theorem box27031_2_gram192_run0_eq : (box27031_2_gram191_left.bind (run row27031Orientation.signs 6 0xa974a94090a7a49774a0a470)) = box27031_2_gram192_run0 := by decide +kernel

private theorem box27031_2_gram192_run : box27031_2_gram191_left.bind (run row27031Orientation.signs 6 0xa974a94090a7a49774a0a470) = box27031_2_gram192_run0 :=
  box27031_2_gram192_run0_eq

def box27031_2_gram192 : Tree 12 := .close 6 0xa974a94090a7a49774a0a470
private theorem box27031_2_gram192_checked : box27031_2_gram192.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram191_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram192_run (by decide +kernel)

private def box27031_2_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram191_right.bind (run row27031Orientation.signs 2 0xa470a270))).map Grid.toRows)
private def box27031_2_gram193_run0 : Option (Grid 12) := box27031_2_gram193_run0Rows.map Grid.ofRows
private theorem box27031_2_gram193_run0_eq : (box27031_2_gram191_right.bind (run row27031Orientation.signs 2 0xa470a270)) = box27031_2_gram193_run0 := by decide +kernel

private theorem box27031_2_gram193_run : box27031_2_gram191_right.bind (run row27031Orientation.signs 2 0xa470a270) = box27031_2_gram193_run0 :=
  box27031_2_gram193_run0_eq

private def box27031_2_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram193_run0 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram193_left : Option (Grid 12) := box27031_2_gram193_leftRows.map Grid.ofRows
private theorem box27031_2_gram193_left_eq : splitChild? row27031Orientation.signs box27031_2_gram193_run0 0 0 4 7 (-181253358242384) false = box27031_2_gram193_left := by decide +kernel

private def box27031_2_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram193_run0 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram193_right : Option (Grid 12) := box27031_2_gram193_rightRows.map Grid.ofRows
private theorem box27031_2_gram193_right_eq : splitChild? row27031Orientation.signs box27031_2_gram193_run0 0 0 4 7 (-181253358242384) true = box27031_2_gram193_right := by decide +kernel

private def box27031_2_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram193_left.bind (run row27031Orientation.signs 6 0xa094907292a790a7a497a974))).map Grid.toRows)
private def box27031_2_gram194_run0 : Option (Grid 12) := box27031_2_gram194_run0Rows.map Grid.ofRows
private theorem box27031_2_gram194_run0_eq : (box27031_2_gram193_left.bind (run row27031Orientation.signs 6 0xa094907292a790a7a497a974)) = box27031_2_gram194_run0 := by decide +kernel

private theorem box27031_2_gram194_run : box27031_2_gram193_left.bind (run row27031Orientation.signs 6 0xa094907292a790a7a497a974) = box27031_2_gram194_run0 :=
  box27031_2_gram194_run0_eq

def box27031_2_gram194 : Tree 12 := .close 6 0xa094907292a790a7a497a974
private theorem box27031_2_gram194_checked : box27031_2_gram194.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram193_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram194_run (by decide +kernel)

private def box27031_2_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram193_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470))).map Grid.toRows)
private def box27031_2_gram195_run0 : Option (Grid 12) := box27031_2_gram195_run0Rows.map Grid.ofRows
private theorem box27031_2_gram195_run0_eq : (box27031_2_gram193_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470)) = box27031_2_gram195_run0 := by decide +kernel

private theorem box27031_2_gram195_run : box27031_2_gram193_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470) = box27031_2_gram195_run0 :=
  box27031_2_gram195_run0_eq

def box27031_2_gram195 : Tree 12 := .close 4 0xa974a94242a0a470
private theorem box27031_2_gram195_checked : box27031_2_gram195.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram193_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram195_run (by decide +kernel)

def box27031_2_gram193 : Tree 12 := .split 2 0xa470a270 4 7 (-181253358242384) box27031_2_gram194 box27031_2_gram195
private theorem box27031_2_gram193_checked : box27031_2_gram193.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram191_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram193_run box27031_2_gram193_left_eq box27031_2_gram193_right_eq box27031_2_gram194_checked box27031_2_gram195_checked

def box27031_2_gram191 : Tree 12 := .split 0 0x0 0 7 (86682027774670) box27031_2_gram192 box27031_2_gram193
private theorem box27031_2_gram191_checked : box27031_2_gram191.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram190_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram191_run box27031_2_gram191_left_eq box27031_2_gram191_right_eq box27031_2_gram192_checked box27031_2_gram193_checked

private theorem box27031_2_gram196_run : box27031_2_gram190_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram190_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram190_right

private def box27031_2_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram190_right 0 0 0 7 (86682027774670) false).map Grid.toRows)
private def box27031_2_gram196_left : Option (Grid 12) := box27031_2_gram196_leftRows.map Grid.ofRows
private theorem box27031_2_gram196_left_eq : splitChild? row27031Orientation.signs box27031_2_gram190_right 0 0 0 7 (86682027774670) false = box27031_2_gram196_left := by decide +kernel

private def box27031_2_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram190_right 0 0 0 7 (86682027774670) true).map Grid.toRows)
private def box27031_2_gram196_right : Option (Grid 12) := box27031_2_gram196_rightRows.map Grid.ofRows
private theorem box27031_2_gram196_right_eq : splitChild? row27031Orientation.signs box27031_2_gram190_right 0 0 0 7 (86682027774670) true = box27031_2_gram196_right := by decide +kernel

private def box27031_2_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram196_left.bind (run row27031Orientation.signs 12 0x429792a1a940a140214090a7a974917442a0a470a2707140))).map Grid.toRows)
private def box27031_2_gram197_run0 : Option (Grid 12) := box27031_2_gram197_run0Rows.map Grid.ofRows
private theorem box27031_2_gram197_run0_eq : (box27031_2_gram196_left.bind (run row27031Orientation.signs 12 0x429792a1a940a140214090a7a974917442a0a470a2707140)) = box27031_2_gram197_run0 := by decide +kernel

private theorem box27031_2_gram197_run : box27031_2_gram196_left.bind (run row27031Orientation.signs 12 0x429792a1a940a140214090a7a974917442a0a470a2707140) = box27031_2_gram197_run0 :=
  box27031_2_gram197_run0_eq

def box27031_2_gram197 : Tree 12 := .close 12 0x429792a1a940a140214090a7a974917442a0a470a2707140
private theorem box27031_2_gram197_checked : box27031_2_gram197.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram196_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram197_run (by decide +kernel)

private def box27031_2_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram196_right.bind (run row27031Orientation.signs 2 0xa470a270))).map Grid.toRows)
private def box27031_2_gram198_run0 : Option (Grid 12) := box27031_2_gram198_run0Rows.map Grid.ofRows
private theorem box27031_2_gram198_run0_eq : (box27031_2_gram196_right.bind (run row27031Orientation.signs 2 0xa470a270)) = box27031_2_gram198_run0 := by decide +kernel

private theorem box27031_2_gram198_run : box27031_2_gram196_right.bind (run row27031Orientation.signs 2 0xa470a270) = box27031_2_gram198_run0 :=
  box27031_2_gram198_run0_eq

private def box27031_2_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram198_run0 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram198_left : Option (Grid 12) := box27031_2_gram198_leftRows.map Grid.ofRows
private theorem box27031_2_gram198_left_eq : splitChild? row27031Orientation.signs box27031_2_gram198_run0 0 0 4 7 (-181253358242384) false = box27031_2_gram198_left := by decide +kernel

private def box27031_2_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram198_run0 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram198_right : Option (Grid 12) := box27031_2_gram198_rightRows.map Grid.ofRows
private theorem box27031_2_gram198_right_eq : splitChild? row27031Orientation.signs box27031_2_gram198_run0 0 0 4 7 (-181253358242384) true = box27031_2_gram198_right := by decide +kernel

private def box27031_2_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram198_left.bind (run row27031Orientation.signs 6 0xa094a974907292a7a497a974))).map Grid.toRows)
private def box27031_2_gram199_run0 : Option (Grid 12) := box27031_2_gram199_run0Rows.map Grid.ofRows
private theorem box27031_2_gram199_run0_eq : (box27031_2_gram198_left.bind (run row27031Orientation.signs 6 0xa094a974907292a7a497a974)) = box27031_2_gram199_run0 := by decide +kernel

private theorem box27031_2_gram199_run : box27031_2_gram198_left.bind (run row27031Orientation.signs 6 0xa094a974907292a7a497a974) = box27031_2_gram199_run0 :=
  box27031_2_gram199_run0_eq

def box27031_2_gram199 : Tree 12 := .close 6 0xa094a974907292a7a497a974
private theorem box27031_2_gram199_checked : box27031_2_gram199.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram198_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram199_run (by decide +kernel)

private def box27031_2_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram198_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470))).map Grid.toRows)
private def box27031_2_gram200_run0 : Option (Grid 12) := box27031_2_gram200_run0Rows.map Grid.ofRows
private theorem box27031_2_gram200_run0_eq : (box27031_2_gram198_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470)) = box27031_2_gram200_run0 := by decide +kernel

private theorem box27031_2_gram200_run : box27031_2_gram198_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470) = box27031_2_gram200_run0 :=
  box27031_2_gram200_run0_eq

def box27031_2_gram200 : Tree 12 := .close 4 0xa294a97442a0a470
private theorem box27031_2_gram200_checked : box27031_2_gram200.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram198_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram200_run (by decide +kernel)

def box27031_2_gram198 : Tree 12 := .split 2 0xa470a270 4 7 (-181253358242384) box27031_2_gram199 box27031_2_gram200
private theorem box27031_2_gram198_checked : box27031_2_gram198.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram196_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram198_run box27031_2_gram198_left_eq box27031_2_gram198_right_eq box27031_2_gram199_checked box27031_2_gram200_checked

def box27031_2_gram196 : Tree 12 := .split 0 0x0 0 7 (86682027774670) box27031_2_gram197 box27031_2_gram198
private theorem box27031_2_gram196_checked : box27031_2_gram196.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram190_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram196_run box27031_2_gram196_left_eq box27031_2_gram196_right_eq box27031_2_gram197_checked box27031_2_gram198_checked

def box27031_2_gram190 : Tree 12 := .split 2 0xa4977194 0 10 (-37967376557970) box27031_2_gram191 box27031_2_gram196
private theorem box27031_2_gram190_checked : box27031_2_gram190.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram189_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram190_run box27031_2_gram190_left_eq box27031_2_gram190_right_eq box27031_2_gram191_checked box27031_2_gram196_checked

private theorem box27031_2_gram201_run : box27031_2_gram189_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram189_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram189_right

private def box27031_2_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram189_right 0 0 0 10 (-37967376557970) false).map Grid.toRows)
private def box27031_2_gram201_left : Option (Grid 12) := box27031_2_gram201_leftRows.map Grid.ofRows
private theorem box27031_2_gram201_left_eq : splitChild? row27031Orientation.signs box27031_2_gram189_right 0 0 0 10 (-37967376557970) false = box27031_2_gram201_left := by decide +kernel

private def box27031_2_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram189_right 0 0 0 10 (-37967376557970) true).map Grid.toRows)
private def box27031_2_gram201_right : Option (Grid 12) := box27031_2_gram201_rightRows.map Grid.ofRows
private theorem box27031_2_gram201_right_eq : splitChild? row27031Orientation.signs box27031_2_gram189_right 0 0 0 10 (-37967376557970) true = box27031_2_gram201_right := by decide +kernel

private def box27031_2_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram201_left.bind (run row27031Orientation.signs 28 0x109790a4a9749174907292a174a021a0a470a1407140713074a990a7a497917474a073a0a470a340714074a9a49771a4a97474a0a470a270))).map Grid.toRows)
private def box27031_2_gram202_run0 : Option (Grid 12) := box27031_2_gram202_run0Rows.map Grid.ofRows
private theorem box27031_2_gram202_run0_eq : (box27031_2_gram201_left.bind (run row27031Orientation.signs 28 0x109790a4a9749174907292a174a021a0a470a1407140713074a990a7a497917474a073a0a470a340714074a9a49771a4a97474a0a470a270)) = box27031_2_gram202_run0 := by decide +kernel

private theorem box27031_2_gram202_run : box27031_2_gram201_left.bind (run row27031Orientation.signs 28 0x109790a4a9749174907292a174a021a0a470a1407140713074a990a7a497917474a073a0a470a340714074a9a49771a4a97474a0a470a270) = box27031_2_gram202_run0 :=
  box27031_2_gram202_run0_eq

def box27031_2_gram202 : Tree 12 := .close 28 0x109790a4a9749174907292a174a021a0a470a1407140713074a990a7a497917474a073a0a470a340714074a9a49771a4a97474a0a470a270
private theorem box27031_2_gram202_checked : box27031_2_gram202.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram201_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram202_run (by decide +kernel)

private def box27031_2_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram201_right.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270))).map Grid.toRows)
private def box27031_2_gram203_run0 : Option (Grid 12) := box27031_2_gram203_run0Rows.map Grid.ofRows
private theorem box27031_2_gram203_run0_eq : (box27031_2_gram201_right.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270)) = box27031_2_gram203_run0 := by decide +kernel

private theorem box27031_2_gram203_run : box27031_2_gram201_right.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270) = box27031_2_gram203_run0 :=
  box27031_2_gram203_run0_eq

def box27031_2_gram203 : Tree 12 := .close 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270
private theorem box27031_2_gram203_checked : box27031_2_gram203.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram201_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram203_run (by decide +kernel)

def box27031_2_gram201 : Tree 12 := .split 0 0x0 0 10 (-37967376557970) box27031_2_gram202 box27031_2_gram203
private theorem box27031_2_gram201_checked : box27031_2_gram201.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram189_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram201_run box27031_2_gram201_left_eq box27031_2_gram201_right_eq box27031_2_gram202_checked box27031_2_gram203_checked

def box27031_2_gram189 : Tree 12 := .split 0 0x0 4 7 (-157610525625456) box27031_2_gram190 box27031_2_gram201
private theorem box27031_2_gram189_checked : box27031_2_gram189.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram185_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram189_run box27031_2_gram189_left_eq box27031_2_gram189_right_eq box27031_2_gram190_checked box27031_2_gram201_checked

def box27031_2_gram185 : Tree 12 := .split 1 0xa430 0 7 (63039195157742) box27031_2_gram186 box27031_2_gram189
private theorem box27031_2_gram185_checked : box27031_2_gram185.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram135_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram185_run box27031_2_gram185_left_eq box27031_2_gram185_right_eq box27031_2_gram186_checked box27031_2_gram189_checked

def box27031_2_gram135 : Tree 12 := .split 2 0xa4977194 0 10 (-61814350029590) box27031_2_gram136 box27031_2_gram185
private theorem box27031_2_gram135_checked : box27031_2_gram135.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram134_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram135_run box27031_2_gram135_left_eq box27031_2_gram135_right_eq box27031_2_gram136_checked box27031_2_gram185_checked

private theorem box27031_2_gram204_run : box27031_2_gram134_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram134_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram134_right

private def box27031_2_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram134_right 0 0 0 10 (-61814350029590) false).map Grid.toRows)
private def box27031_2_gram204_left : Option (Grid 12) := box27031_2_gram204_leftRows.map Grid.ofRows
private theorem box27031_2_gram204_left_eq : splitChild? row27031Orientation.signs box27031_2_gram134_right 0 0 0 10 (-61814350029590) false = box27031_2_gram204_left := by decide +kernel

private def box27031_2_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram134_right 0 0 0 10 (-61814350029590) true).map Grid.toRows)
private def box27031_2_gram204_right : Option (Grid 12) := box27031_2_gram204_rightRows.map Grid.ofRows
private theorem box27031_2_gram204_right_eq : splitChild? row27031Orientation.signs box27031_2_gram134_right 0 0 0 10 (-61814350029590) true = box27031_2_gram204_right := by decide +kernel

private def box27031_2_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram204_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_2_gram205_run0 : Option (Grid 12) := box27031_2_gram205_run0Rows.map Grid.ofRows
private theorem box27031_2_gram205_run0_eq : (box27031_2_gram204_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_2_gram205_run0 := by decide +kernel

private theorem box27031_2_gram205_run : box27031_2_gram204_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_2_gram205_run0 :=
  box27031_2_gram205_run0_eq

private def box27031_2_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram205_run0 0 0 0 7 (63039195157742) false).map Grid.toRows)
private def box27031_2_gram205_left : Option (Grid 12) := box27031_2_gram205_leftRows.map Grid.ofRows
private theorem box27031_2_gram205_left_eq : splitChild? row27031Orientation.signs box27031_2_gram205_run0 0 0 0 7 (63039195157742) false = box27031_2_gram205_left := by decide +kernel

private def box27031_2_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram205_run0 0 0 0 7 (63039195157742) true).map Grid.toRows)
private def box27031_2_gram205_right : Option (Grid 12) := box27031_2_gram205_rightRows.map Grid.ofRows
private theorem box27031_2_gram205_right_eq : splitChild? row27031Orientation.signs box27031_2_gram205_run0 0 0 0 7 (63039195157742) true = box27031_2_gram205_right := by decide +kernel

private def box27031_2_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram205_left.bind (run row27031Orientation.signs 12 0xa074a04174a0a47074a0a47171407130734173a071407120))).map Grid.toRows)
private def box27031_2_gram206_run0 : Option (Grid 12) := box27031_2_gram206_run0Rows.map Grid.ofRows
private theorem box27031_2_gram206_run0_eq : (box27031_2_gram205_left.bind (run row27031Orientation.signs 12 0xa074a04174a0a47074a0a47171407130734173a071407120)) = box27031_2_gram206_run0 := by decide +kernel

private theorem box27031_2_gram206_run : box27031_2_gram205_left.bind (run row27031Orientation.signs 12 0xa074a04174a0a47074a0a47171407130734173a071407120) = box27031_2_gram206_run0 :=
  box27031_2_gram206_run0_eq

def box27031_2_gram206 : Tree 12 := .close 12 0xa074a04174a0a47074a0a47171407130734173a071407120
private theorem box27031_2_gram206_checked : box27031_2_gram206.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram205_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram206_run (by decide +kernel)

private def box27031_2_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram205_right.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_2_gram207_run0 : Option (Grid 12) := box27031_2_gram207_run0Rows.map Grid.ofRows
private theorem box27031_2_gram207_run0_eq : (box27031_2_gram205_right.bind (run row27031Orientation.signs 1 0x7120)) = box27031_2_gram207_run0 := by decide +kernel

private theorem box27031_2_gram207_run : box27031_2_gram205_right.bind (run row27031Orientation.signs 1 0x7120) = box27031_2_gram207_run0 :=
  box27031_2_gram207_run0_eq

private def box27031_2_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram207_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box27031_2_gram207_left : Option (Grid 12) := box27031_2_gram207_leftRows.map Grid.ofRows
private theorem box27031_2_gram207_left_eq : splitChild? row27031Orientation.signs box27031_2_gram207_run0 0 0 4 7 (-63039195157743) false = box27031_2_gram207_left := by decide +kernel

private def box27031_2_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram207_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box27031_2_gram207_right : Option (Grid 12) := box27031_2_gram207_rightRows.map Grid.ofRows
private theorem box27031_2_gram207_right_eq : splitChild? row27031Orientation.signs box27031_2_gram207_run0 0 0 4 7 (-63039195157743) true = box27031_2_gram207_right := by decide +kernel

private def box27031_2_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram207_left.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_2_gram208_run0 : Option (Grid 12) := box27031_2_gram208_run0Rows.map Grid.ofRows
private theorem box27031_2_gram208_run0_eq : (box27031_2_gram207_left.bind (run row27031Orientation.signs 1 0x7140)) = box27031_2_gram208_run0 := by decide +kernel

private theorem box27031_2_gram208_run : box27031_2_gram207_left.bind (run row27031Orientation.signs 1 0x7140) = box27031_2_gram208_run0 :=
  box27031_2_gram208_run0_eq

private def box27031_2_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram208_run0 0 0 0 10 (-85661323501211) false).map Grid.toRows)
private def box27031_2_gram208_left : Option (Grid 12) := box27031_2_gram208_leftRows.map Grid.ofRows
private theorem box27031_2_gram208_left_eq : splitChild? row27031Orientation.signs box27031_2_gram208_run0 0 0 0 10 (-85661323501211) false = box27031_2_gram208_left := by decide +kernel

private def box27031_2_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram208_run0 0 0 0 10 (-85661323501211) true).map Grid.toRows)
private def box27031_2_gram208_right : Option (Grid 12) := box27031_2_gram208_rightRows.map Grid.ofRows
private theorem box27031_2_gram208_right_eq : splitChild? row27031Orientation.signs box27031_2_gram208_run0 0 0 0 10 (-85661323501211) true = box27031_2_gram208_right := by decide +kernel

private def box27031_2_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram208_left.bind (run row27031Orientation.signs 14 0xa074a471714071307341713073417120213073a032a0a270a130a410))).map Grid.toRows)
private def box27031_2_gram209_run0 : Option (Grid 12) := box27031_2_gram209_run0Rows.map Grid.ofRows
private theorem box27031_2_gram209_run0_eq : (box27031_2_gram208_left.bind (run row27031Orientation.signs 14 0xa074a471714071307341713073417120213073a032a0a270a130a410)) = box27031_2_gram209_run0 := by decide +kernel

private theorem box27031_2_gram209_run : box27031_2_gram208_left.bind (run row27031Orientation.signs 14 0xa074a471714071307341713073417120213073a032a0a270a130a410) = box27031_2_gram209_run0 :=
  box27031_2_gram209_run0_eq

def box27031_2_gram209 : Tree 12 := .close 14 0xa074a471714071307341713073417120213073a032a0a270a130a410
private theorem box27031_2_gram209_checked : box27031_2_gram209.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram208_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram209_run (by decide +kernel)

private def box27031_2_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram208_right.bind (run row27031Orientation.signs 3 0x734173a0a410))).map Grid.toRows)
private def box27031_2_gram210_run0 : Option (Grid 12) := box27031_2_gram210_run0Rows.map Grid.ofRows
private theorem box27031_2_gram210_run0_eq : (box27031_2_gram208_right.bind (run row27031Orientation.signs 3 0x734173a0a410)) = box27031_2_gram210_run0 := by decide +kernel

private theorem box27031_2_gram210_run : box27031_2_gram208_right.bind (run row27031Orientation.signs 3 0x734173a0a410) = box27031_2_gram210_run0 :=
  box27031_2_gram210_run0_eq

private def box27031_2_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram210_run0 0 0 0 7 (86682027774670) false).map Grid.toRows)
private def box27031_2_gram210_left : Option (Grid 12) := box27031_2_gram210_leftRows.map Grid.ofRows
private theorem box27031_2_gram210_left_eq : splitChild? row27031Orientation.signs box27031_2_gram210_run0 0 0 0 7 (86682027774670) false = box27031_2_gram210_left := by decide +kernel

private def box27031_2_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram210_run0 0 0 0 7 (86682027774670) true).map Grid.toRows)
private def box27031_2_gram210_right : Option (Grid 12) := box27031_2_gram210_rightRows.map Grid.ofRows
private theorem box27031_2_gram210_right_eq : splitChild? row27031Orientation.signs box27031_2_gram210_run0 0 0 0 7 (86682027774670) true = box27031_2_gram210_right := by decide +kernel

private def box27031_2_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram210_left.bind (run row27031Orientation.signs 10 0xa480a470a0748073a471734187a073a071407130))).map Grid.toRows)
private def box27031_2_gram211_run0 : Option (Grid 12) := box27031_2_gram211_run0Rows.map Grid.ofRows
private theorem box27031_2_gram211_run0_eq : (box27031_2_gram210_left.bind (run row27031Orientation.signs 10 0xa480a470a0748073a471734187a073a071407130)) = box27031_2_gram211_run0 := by decide +kernel

private theorem box27031_2_gram211_run : box27031_2_gram210_left.bind (run row27031Orientation.signs 10 0xa480a470a0748073a471734187a073a071407130) = box27031_2_gram211_run0 :=
  box27031_2_gram211_run0_eq

def box27031_2_gram211 : Tree 12 := .close 10 0xa480a470a0748073a471734187a073a071407130
private theorem box27031_2_gram211_checked : box27031_2_gram211.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram210_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram211_run (by decide +kernel)

private def box27031_2_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram210_right.bind (run row27031Orientation.signs 11 0xa084804384a0a4708073a471734187a0714071307320))).map Grid.toRows)
private def box27031_2_gram212_run0 : Option (Grid 12) := box27031_2_gram212_run0Rows.map Grid.ofRows
private theorem box27031_2_gram212_run0_eq : (box27031_2_gram210_right.bind (run row27031Orientation.signs 11 0xa084804384a0a4708073a471734187a0714071307320)) = box27031_2_gram212_run0 := by decide +kernel

private theorem box27031_2_gram212_run : box27031_2_gram210_right.bind (run row27031Orientation.signs 11 0xa084804384a0a4708073a471734187a0714071307320) = box27031_2_gram212_run0 :=
  box27031_2_gram212_run0_eq

def box27031_2_gram212 : Tree 12 := .close 11 0xa084804384a0a4708073a471734187a0714071307320
private theorem box27031_2_gram212_checked : box27031_2_gram212.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram210_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram212_run (by decide +kernel)

def box27031_2_gram210 : Tree 12 := .split 3 0x734173a0a410 0 7 (86682027774670) box27031_2_gram211 box27031_2_gram212
private theorem box27031_2_gram210_checked : box27031_2_gram210.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram208_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram210_run box27031_2_gram210_left_eq box27031_2_gram210_right_eq box27031_2_gram211_checked box27031_2_gram212_checked

def box27031_2_gram208 : Tree 12 := .split 1 0x7140 0 10 (-85661323501211) box27031_2_gram209 box27031_2_gram210
private theorem box27031_2_gram208_checked : box27031_2_gram208.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram207_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram208_run box27031_2_gram208_left_eq box27031_2_gram208_right_eq box27031_2_gram209_checked box27031_2_gram210_checked

private def box27031_2_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram207_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_2_gram213_run0 : Option (Grid 12) := box27031_2_gram213_run0Rows.map Grid.ofRows
private theorem box27031_2_gram213_run0_eq : (box27031_2_gram207_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_2_gram213_run0 := by decide +kernel

private theorem box27031_2_gram213_run : box27031_2_gram207_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_2_gram213_run0 :=
  box27031_2_gram213_run0_eq

def box27031_2_gram213 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_2_gram213_checked : box27031_2_gram213.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram207_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram213_run (by decide +kernel)

def box27031_2_gram207 : Tree 12 := .split 1 0x7120 4 7 (-63039195157743) box27031_2_gram208 box27031_2_gram213
private theorem box27031_2_gram207_checked : box27031_2_gram207.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram205_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram207_run box27031_2_gram207_left_eq box27031_2_gram207_right_eq box27031_2_gram208_checked box27031_2_gram213_checked

def box27031_2_gram205 : Tree 12 := .split 2 0xa130a410 0 7 (63039195157742) box27031_2_gram206 box27031_2_gram207
private theorem box27031_2_gram205_checked : box27031_2_gram205.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram204_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram205_run box27031_2_gram205_left_eq box27031_2_gram205_right_eq box27031_2_gram206_checked box27031_2_gram207_checked

private def box27031_2_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram204_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_2_gram214_run0 : Option (Grid 12) := box27031_2_gram214_run0Rows.map Grid.ofRows
private theorem box27031_2_gram214_run0_eq : (box27031_2_gram204_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_2_gram214_run0 := by decide +kernel

private theorem box27031_2_gram214_run : box27031_2_gram204_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_2_gram214_run0 :=
  box27031_2_gram214_run0_eq

private def box27031_2_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram214_run0 0 0 0 7 (63039195157742) false).map Grid.toRows)
private def box27031_2_gram214_left : Option (Grid 12) := box27031_2_gram214_leftRows.map Grid.ofRows
private theorem box27031_2_gram214_left_eq : splitChild? row27031Orientation.signs box27031_2_gram214_run0 0 0 0 7 (63039195157742) false = box27031_2_gram214_left := by decide +kernel

private def box27031_2_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram214_run0 0 0 0 7 (63039195157742) true).map Grid.toRows)
private def box27031_2_gram214_right : Option (Grid 12) := box27031_2_gram214_rightRows.map Grid.ofRows
private theorem box27031_2_gram214_right_eq : splitChild? row27031Orientation.signs box27031_2_gram214_run0 0 0 0 7 (63039195157742) true = box27031_2_gram214_right := by decide +kernel

private def box27031_2_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram214_left.bind (run row27031Orientation.signs 17 0x40a88073847187a074a0a470a43080a3a37073407341714071307341734071407120))).map Grid.toRows)
private def box27031_2_gram215_run0 : Option (Grid 12) := box27031_2_gram215_run0Rows.map Grid.ofRows
private theorem box27031_2_gram215_run0_eq : (box27031_2_gram214_left.bind (run row27031Orientation.signs 17 0x40a88073847187a074a0a470a43080a3a37073407341714071307341734071407120)) = box27031_2_gram215_run0 := by decide +kernel

private theorem box27031_2_gram215_run : box27031_2_gram214_left.bind (run row27031Orientation.signs 17 0x40a88073847187a074a0a470a43080a3a37073407341714071307341734071407120) = box27031_2_gram215_run0 :=
  box27031_2_gram215_run0_eq

def box27031_2_gram215 : Tree 12 := .close 17 0x40a88073847187a074a0a470a43080a3a37073407341714071307341734071407120
private theorem box27031_2_gram215_checked : box27031_2_gram215.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram214_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram215_run (by decide +kernel)

private def box27031_2_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram214_right.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_2_gram216_run0 : Option (Grid 12) := box27031_2_gram216_run0Rows.map Grid.ofRows
private theorem box27031_2_gram216_run0_eq : (box27031_2_gram214_right.bind (run row27031Orientation.signs 1 0x7120)) = box27031_2_gram216_run0 := by decide +kernel

private theorem box27031_2_gram216_run : box27031_2_gram214_right.bind (run row27031Orientation.signs 1 0x7120) = box27031_2_gram216_run0 :=
  box27031_2_gram216_run0_eq

private def box27031_2_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram216_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box27031_2_gram216_left : Option (Grid 12) := box27031_2_gram216_leftRows.map Grid.ofRows
private theorem box27031_2_gram216_left_eq : splitChild? row27031Orientation.signs box27031_2_gram216_run0 0 0 4 7 (-63039195157743) false = box27031_2_gram216_left := by decide +kernel

private def box27031_2_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram216_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box27031_2_gram216_right : Option (Grid 12) := box27031_2_gram216_rightRows.map Grid.ofRows
private theorem box27031_2_gram216_right_eq : splitChild? row27031Orientation.signs box27031_2_gram216_run0 0 0 4 7 (-63039195157743) true = box27031_2_gram216_right := by decide +kernel

private def box27031_2_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram216_left.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_2_gram217_run0 : Option (Grid 12) := box27031_2_gram217_run0Rows.map Grid.ofRows
private theorem box27031_2_gram217_run0_eq : (box27031_2_gram216_left.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_2_gram217_run0 := by decide +kernel

private theorem box27031_2_gram217_run : box27031_2_gram216_left.bind (run row27031Orientation.signs 2 0x91747140) = box27031_2_gram217_run0 :=
  box27031_2_gram217_run0_eq

private def box27031_2_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram217_run0 0 0 0 10 (-37967376557970) false).map Grid.toRows)
private def box27031_2_gram217_left : Option (Grid 12) := box27031_2_gram217_leftRows.map Grid.ofRows
private theorem box27031_2_gram217_left_eq : splitChild? row27031Orientation.signs box27031_2_gram217_run0 0 0 0 10 (-37967376557970) false = box27031_2_gram217_left := by decide +kernel

private def box27031_2_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram217_run0 0 0 0 10 (-37967376557970) true).map Grid.toRows)
private def box27031_2_gram217_right : Option (Grid 12) := box27031_2_gram217_rightRows.map Grid.ofRows
private theorem box27031_2_gram217_right_eq : splitChild? row27031Orientation.signs box27031_2_gram217_run0 0 0 0 10 (-37967376557970) true = box27031_2_gram217_right := by decide +kernel

private def box27031_2_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram217_left.bind (run row27031Orientation.signs 10 0x429792a121a0a140a97442a0a470a270a430a410))).map Grid.toRows)
private def box27031_2_gram218_run0 : Option (Grid 12) := box27031_2_gram218_run0Rows.map Grid.ofRows
private theorem box27031_2_gram218_run0_eq : (box27031_2_gram217_left.bind (run row27031Orientation.signs 10 0x429792a121a0a140a97442a0a470a270a430a410)) = box27031_2_gram218_run0 := by decide +kernel

private theorem box27031_2_gram218_run : box27031_2_gram217_left.bind (run row27031Orientation.signs 10 0x429792a121a0a140a97442a0a470a270a430a410) = box27031_2_gram218_run0 :=
  box27031_2_gram218_run0_eq

def box27031_2_gram218 : Tree 12 := .close 10 0x429792a121a0a140a97442a0a470a270a430a410
private theorem box27031_2_gram218_checked : box27031_2_gram218.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram217_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram218_run (by decide +kernel)

private def box27031_2_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram217_right.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430))).map Grid.toRows)
private def box27031_2_gram219_run0 : Option (Grid 12) := box27031_2_gram219_run0Rows.map Grid.ofRows
private theorem box27031_2_gram219_run0_eq : (box27031_2_gram217_right.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430)) = box27031_2_gram219_run0 := by decide +kernel

private theorem box27031_2_gram219_run : box27031_2_gram217_right.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430) = box27031_2_gram219_run0 :=
  box27031_2_gram219_run0_eq

def box27031_2_gram219 : Tree 12 := .close 10 0x7420429792a121a0a140a97442a0a470a270a430
private theorem box27031_2_gram219_checked : box27031_2_gram219.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram217_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram219_run (by decide +kernel)

def box27031_2_gram217 : Tree 12 := .split 2 0x91747140 0 10 (-37967376557970) box27031_2_gram218 box27031_2_gram219
private theorem box27031_2_gram217_checked : box27031_2_gram217.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram216_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram217_run box27031_2_gram217_left_eq box27031_2_gram217_right_eq box27031_2_gram218_checked box27031_2_gram219_checked

private def box27031_2_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram216_right.bind (run row27031Orientation.signs 11 0xa48084708740843080a48073a4707340a47173417140))).map Grid.toRows)
private def box27031_2_gram220_run0 : Option (Grid 12) := box27031_2_gram220_run0Rows.map Grid.ofRows
private theorem box27031_2_gram220_run0_eq : (box27031_2_gram216_right.bind (run row27031Orientation.signs 11 0xa48084708740843080a48073a4707340a47173417140)) = box27031_2_gram220_run0 := by decide +kernel

private theorem box27031_2_gram220_run : box27031_2_gram216_right.bind (run row27031Orientation.signs 11 0xa48084708740843080a48073a4707340a47173417140) = box27031_2_gram220_run0 :=
  box27031_2_gram220_run0_eq

def box27031_2_gram220 : Tree 12 := .close 11 0xa48084708740843080a48073a4707340a47173417140
private theorem box27031_2_gram220_checked : box27031_2_gram220.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram216_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram220_run (by decide +kernel)

def box27031_2_gram216 : Tree 12 := .split 1 0x7120 4 7 (-63039195157743) box27031_2_gram217 box27031_2_gram220
private theorem box27031_2_gram216_checked : box27031_2_gram216.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram214_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram216_run box27031_2_gram216_left_eq box27031_2_gram216_right_eq box27031_2_gram217_checked box27031_2_gram220_checked

def box27031_2_gram214 : Tree 12 := .split 2 0xa130a410 0 7 (63039195157742) box27031_2_gram215 box27031_2_gram216
private theorem box27031_2_gram214_checked : box27031_2_gram214.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram204_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram214_run box27031_2_gram214_left_eq box27031_2_gram214_right_eq box27031_2_gram215_checked box27031_2_gram216_checked

def box27031_2_gram204 : Tree 12 := .split 0 0x0 0 10 (-61814350029590) box27031_2_gram205 box27031_2_gram214
private theorem box27031_2_gram204_checked : box27031_2_gram204.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram134_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram204_run box27031_2_gram204_left_eq box27031_2_gram204_right_eq box27031_2_gram205_checked box27031_2_gram214_checked

def box27031_2_gram134 : Tree 12 := .split 0 0x0 4 7 (-110324860391599) box27031_2_gram135 box27031_2_gram204
theorem box27031_2_gram134_checked : box27031_2_gram134.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram133_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram134_run box27031_2_gram134_left_eq box27031_2_gram134_right_eq box27031_2_gram135_checked box27031_2_gram204_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
