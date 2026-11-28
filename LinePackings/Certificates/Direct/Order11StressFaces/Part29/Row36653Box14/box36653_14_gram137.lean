module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_14_gram137_run : box36653_14_gram69_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram69_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram69_right

private def box36653_14_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram69_right 0 0 0 5 (52726045636846) false).map Grid.toRows)
private def box36653_14_gram137_left : Option (Grid 11) := box36653_14_gram137_leftRows.map Grid.ofRows
private theorem box36653_14_gram137_left_eq : splitChild? row36653Orientation.signs box36653_14_gram69_right 0 0 0 5 (52726045636846) false = box36653_14_gram137_left := by decide +kernel

private def box36653_14_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram69_right 0 0 0 5 (52726045636846) true).map Grid.toRows)
private def box36653_14_gram137_right : Option (Grid 11) := box36653_14_gram137_rightRows.map Grid.ofRows
private theorem box36653_14_gram137_right_eq : splitChild? row36653Orientation.signs box36653_14_gram69_right 0 0 0 5 (52726045636846) true = box36653_14_gram137_right := by decide +kernel

private def box36653_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram137_left.bind (run row36653Orientation.signs 5 0x50212150502121505320))).map Grid.toRows)
private def box36653_14_gram138_run0 : Option (Grid 11) := box36653_14_gram138_run0Rows.map Grid.ofRows
private theorem box36653_14_gram138_run0_eq : (box36653_14_gram137_left.bind (run row36653Orientation.signs 5 0x50212150502121505320)) = box36653_14_gram138_run0 := by decide +kernel

private theorem box36653_14_gram138_run : box36653_14_gram137_left.bind (run row36653Orientation.signs 5 0x50212150502121505320) = box36653_14_gram138_run0 :=
  box36653_14_gram138_run0_eq

private def box36653_14_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram138_run0 0 0 0 8 (151352488492470) false).map Grid.toRows)
private def box36653_14_gram138_left : Option (Grid 11) := box36653_14_gram138_leftRows.map Grid.ofRows
private theorem box36653_14_gram138_left_eq : splitChild? row36653Orientation.signs box36653_14_gram138_run0 0 0 0 8 (151352488492470) false = box36653_14_gram138_left := by decide +kernel

private def box36653_14_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram138_run0 0 0 0 8 (151352488492470) true).map Grid.toRows)
private def box36653_14_gram138_right : Option (Grid 11) := box36653_14_gram138_rightRows.map Grid.ofRows
private theorem box36653_14_gram138_right_eq : splitChild? row36653Orientation.signs box36653_14_gram138_run0 0 0 0 8 (151352488492470) true = box36653_14_gram138_right := by decide +kernel

private theorem box36653_14_gram139_run : box36653_14_gram138_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram138_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram138_left

private def box36653_14_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram138_left 0 0 5 8 (-52726045636846) false).map Grid.toRows)
private def box36653_14_gram139_left : Option (Grid 11) := box36653_14_gram139_leftRows.map Grid.ofRows
private theorem box36653_14_gram139_left_eq : splitChild? row36653Orientation.signs box36653_14_gram138_left 0 0 5 8 (-52726045636846) false = box36653_14_gram139_left := by decide +kernel

private def box36653_14_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram138_left 0 0 5 8 (-52726045636846) true).map Grid.toRows)
private def box36653_14_gram139_right : Option (Grid 11) := box36653_14_gram139_rightRows.map Grid.ofRows
private theorem box36653_14_gram139_right_eq : splitChild? row36653Orientation.signs box36653_14_gram138_left 0 0 5 8 (-52726045636846) true = box36653_14_gram139_right := by decide +kernel

private def box36653_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram139_left.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_14_gram140_run0 : Option (Grid 11) := box36653_14_gram140_run0Rows.map Grid.ofRows
private theorem box36653_14_gram140_run0_eq : (box36653_14_gram139_left.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_14_gram140_run0 := by decide +kernel

private theorem box36653_14_gram140_run : box36653_14_gram139_left.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_14_gram140_run0 :=
  box36653_14_gram140_run0_eq

def box36653_14_gram140 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_14_gram140_checked : box36653_14_gram140.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram139_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram140_run (by decide +kernel)

private def box36653_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram139_right.bind (run row36653Orientation.signs 8 0xa054a0838053a0424251a05140515480853053a8a385a285405154805380))).map Grid.toRows)
private def box36653_14_gram141_run0 : Option (Grid 11) := box36653_14_gram141_run0Rows.map Grid.ofRows
private theorem box36653_14_gram141_run0_eq : (box36653_14_gram139_right.bind (run row36653Orientation.signs 8 0xa054a0838053a0424251a05140515480853053a8a385a285405154805380)) = box36653_14_gram141_run0 := by decide +kernel

private def box36653_14_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram141_run0.bind (run row36653Orientation.signs 7 0xa054a0838053a0424251a0514051))).map Grid.toRows)
private def box36653_14_gram141_run8 : Option (Grid 11) := box36653_14_gram141_run8Rows.map Grid.ofRows
private theorem box36653_14_gram141_run8_eq : (box36653_14_gram141_run0.bind (run row36653Orientation.signs 7 0xa054a0838053a0424251a0514051)) = box36653_14_gram141_run8 := by decide +kernel

private theorem box36653_14_gram141_run : box36653_14_gram139_right.bind (run row36653Orientation.signs 15 0xa054a0838053a0424251a05140515480853053a8a385a285405154805380) = box36653_14_gram141_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa054a0838053a0424251a05140515480853053a8a385a285405154805380 box36653_14_gram141_run0_eq (box36653_14_gram141_run8_eq)

def box36653_14_gram141 : Tree 11 := .close 15 0xa054a0838053a0424251a05140515480853053a8a385a285405154805380
private theorem box36653_14_gram141_checked : box36653_14_gram141.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram139_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram141_run (by decide +kernel)

def box36653_14_gram139 : Tree 11 := .split 0 0x0 5 8 (-52726045636846) box36653_14_gram140 box36653_14_gram141
private theorem box36653_14_gram139_checked : box36653_14_gram139.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram138_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram139_run box36653_14_gram139_left_eq box36653_14_gram139_right_eq box36653_14_gram140_checked box36653_14_gram141_checked

private def box36653_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram138_right.bind (run row36653Orientation.signs 4 0x5360608350212150))).map Grid.toRows)
private def box36653_14_gram142_run0 : Option (Grid 11) := box36653_14_gram142_run0Rows.map Grid.ofRows
private theorem box36653_14_gram142_run0_eq : (box36653_14_gram138_right.bind (run row36653Orientation.signs 4 0x5360608350212150)) = box36653_14_gram142_run0 := by decide +kernel

private theorem box36653_14_gram142_run : box36653_14_gram138_right.bind (run row36653Orientation.signs 4 0x5360608350212150) = box36653_14_gram142_run0 :=
  box36653_14_gram142_run0_eq

private def box36653_14_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram142_run0 0 0 5 8 (-52726045636846) false).map Grid.toRows)
private def box36653_14_gram142_left : Option (Grid 11) := box36653_14_gram142_leftRows.map Grid.ofRows
private theorem box36653_14_gram142_left_eq : splitChild? row36653Orientation.signs box36653_14_gram142_run0 0 0 5 8 (-52726045636846) false = box36653_14_gram142_left := by decide +kernel

private def box36653_14_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram142_run0 0 0 5 8 (-52726045636846) true).map Grid.toRows)
private def box36653_14_gram142_right : Option (Grid 11) := box36653_14_gram142_rightRows.map Grid.ofRows
private theorem box36653_14_gram142_right_eq : splitChild? row36653Orientation.signs box36653_14_gram142_run0 0 0 5 8 (-52726045636846) true = box36653_14_gram142_right := by decide +kernel

private def box36653_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram142_left.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_14_gram143_run0 : Option (Grid 11) := box36653_14_gram143_run0Rows.map Grid.ofRows
private theorem box36653_14_gram143_run0_eq : (box36653_14_gram142_left.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_14_gram143_run0 := by decide +kernel

private theorem box36653_14_gram143_run : box36653_14_gram142_left.bind (run row36653Orientation.signs 2 0x853053a8) = box36653_14_gram143_run0 :=
  box36653_14_gram143_run0_eq

def box36653_14_gram143 : Tree 11 := .close 2 0x853053a8
private theorem box36653_14_gram143_checked : box36653_14_gram143.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram142_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram143_run (by decide +kernel)

private def box36653_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram142_right.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_14_gram144_run0 : Option (Grid 11) := box36653_14_gram144_run0Rows.map Grid.ofRows
private theorem box36653_14_gram144_run0_eq : (box36653_14_gram142_right.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_14_gram144_run0 := by decide +kernel

private theorem box36653_14_gram144_run : box36653_14_gram142_right.bind (run row36653Orientation.signs 2 0x853053a8) = box36653_14_gram144_run0 :=
  box36653_14_gram144_run0_eq

def box36653_14_gram144 : Tree 11 := .close 2 0x853053a8
private theorem box36653_14_gram144_checked : box36653_14_gram144.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram142_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram144_run (by decide +kernel)

def box36653_14_gram142 : Tree 11 := .split 4 0x5360608350212150 5 8 (-52726045636846) box36653_14_gram143 box36653_14_gram144
private theorem box36653_14_gram142_checked : box36653_14_gram142.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram138_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram142_run box36653_14_gram142_left_eq box36653_14_gram142_right_eq box36653_14_gram143_checked box36653_14_gram144_checked

def box36653_14_gram138 : Tree 11 := .split 5 0x50212150502121505320 0 8 (151352488492470) box36653_14_gram139 box36653_14_gram142
private theorem box36653_14_gram138_checked : box36653_14_gram138.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram137_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram138_run box36653_14_gram138_left_eq box36653_14_gram138_right_eq box36653_14_gram139_checked box36653_14_gram142_checked

private theorem box36653_14_gram145_run : box36653_14_gram137_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram137_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram137_right

private def box36653_14_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram137_right 0 0 0 8 (151352488492470) false).map Grid.toRows)
private def box36653_14_gram145_left : Option (Grid 11) := box36653_14_gram145_leftRows.map Grid.ofRows
private theorem box36653_14_gram145_left_eq : splitChild? row36653Orientation.signs box36653_14_gram137_right 0 0 0 8 (151352488492470) false = box36653_14_gram145_left := by decide +kernel

private def box36653_14_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram137_right 0 0 0 8 (151352488492470) true).map Grid.toRows)
private def box36653_14_gram145_right : Option (Grid 11) := box36653_14_gram145_rightRows.map Grid.ofRows
private theorem box36653_14_gram145_right_eq : splitChild? row36653Orientation.signs box36653_14_gram137_right 0 0 0 8 (151352488492470) true = box36653_14_gram145_right := by decide +kernel

private theorem box36653_14_gram146_run : box36653_14_gram145_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram145_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram145_left

private def box36653_14_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram145_left 0 0 5 8 (-52726045636846) false).map Grid.toRows)
private def box36653_14_gram146_left : Option (Grid 11) := box36653_14_gram146_leftRows.map Grid.ofRows
private theorem box36653_14_gram146_left_eq : splitChild? row36653Orientation.signs box36653_14_gram145_left 0 0 5 8 (-52726045636846) false = box36653_14_gram146_left := by decide +kernel

private def box36653_14_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram145_left 0 0 5 8 (-52726045636846) true).map Grid.toRows)
private def box36653_14_gram146_right : Option (Grid 11) := box36653_14_gram146_rightRows.map Grid.ofRows
private theorem box36653_14_gram146_right_eq : splitChild? row36653Orientation.signs box36653_14_gram145_left 0 0 5 8 (-52726045636846) true = box36653_14_gram146_right := by decide +kernel

private def box36653_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram146_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_14_gram147_run0 : Option (Grid 11) := box36653_14_gram147_run0Rows.map Grid.ofRows
private theorem box36653_14_gram147_run0_eq : (box36653_14_gram146_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_14_gram147_run0 := by decide +kernel

private theorem box36653_14_gram147_run : box36653_14_gram146_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_14_gram147_run0 :=
  box36653_14_gram147_run0_eq

private def box36653_14_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram147_run0 0 0 0 5 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram147_left : Option (Grid 11) := box36653_14_gram147_leftRows.map Grid.ofRows
private theorem box36653_14_gram147_left_eq : splitChild? row36653Orientation.signs box36653_14_gram147_run0 0 0 0 5 (77382656350752) false = box36653_14_gram147_left := by decide +kernel

private def box36653_14_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram147_run0 0 0 0 5 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram147_right : Option (Grid 11) := box36653_14_gram147_rightRows.map Grid.ofRows
private theorem box36653_14_gram147_right_eq : splitChild? row36653Orientation.signs box36653_14_gram147_run0 0 0 0 5 (77382656350752) true = box36653_14_gram147_right := by decide +kernel

private def box36653_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram147_left.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_14_gram148_run0 : Option (Grid 11) := box36653_14_gram148_run0Rows.map Grid.ofRows
private theorem box36653_14_gram148_run0_eq : (box36653_14_gram147_left.bind (run row36653Orientation.signs 1 0x5320)) = box36653_14_gram148_run0 := by decide +kernel

private theorem box36653_14_gram148_run : box36653_14_gram147_left.bind (run row36653Orientation.signs 1 0x5320) = box36653_14_gram148_run0 :=
  box36653_14_gram148_run0_eq

private def box36653_14_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram148_run0 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram148_left : Option (Grid 11) := box36653_14_gram148_leftRows.map Grid.ofRows
private theorem box36653_14_gram148_left_eq : splitChild? row36653Orientation.signs box36653_14_gram148_run0 0 0 0 8 (126695877778564) false = box36653_14_gram148_left := by decide +kernel

private def box36653_14_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram148_run0 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram148_right : Option (Grid 11) := box36653_14_gram148_rightRows.map Grid.ofRows
private theorem box36653_14_gram148_right_eq : splitChild? row36653Orientation.signs box36653_14_gram148_run0 0 0 0 8 (126695877778564) true = box36653_14_gram148_right := by decide +kernel

private def box36653_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram148_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_14_gram149_run0 : Option (Grid 11) := box36653_14_gram149_run0Rows.map Grid.ofRows
private theorem box36653_14_gram149_run0_eq : (box36653_14_gram148_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_14_gram149_run0 := by decide +kernel

private theorem box36653_14_gram149_run : box36653_14_gram148_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_14_gram149_run0 :=
  box36653_14_gram149_run0_eq

def box36653_14_gram149 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_14_gram149_checked : box36653_14_gram149.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram148_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram149_run (by decide +kernel)

private def box36653_14_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram148_right.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_14_gram150_run0 : Option (Grid 11) := box36653_14_gram150_run0Rows.map Grid.ofRows
private theorem box36653_14_gram150_run0_eq : (box36653_14_gram148_right.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_14_gram150_run0 := by decide +kernel

private theorem box36653_14_gram150_run : box36653_14_gram148_right.bind (run row36653Orientation.signs 2 0x80535380) = box36653_14_gram150_run0 :=
  box36653_14_gram150_run0_eq

def box36653_14_gram150 : Tree 11 := .close 2 0x80535380
private theorem box36653_14_gram150_checked : box36653_14_gram150.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram148_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram150_run (by decide +kernel)

def box36653_14_gram148 : Tree 11 := .split 1 0x5320 0 8 (126695877778564) box36653_14_gram149 box36653_14_gram150
private theorem box36653_14_gram148_checked : box36653_14_gram148.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram147_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram148_run box36653_14_gram148_left_eq box36653_14_gram148_right_eq box36653_14_gram149_checked box36653_14_gram150_checked

private theorem box36653_14_gram151_run : box36653_14_gram147_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram147_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram147_right

private def box36653_14_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram147_right 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram151_left : Option (Grid 11) := box36653_14_gram151_leftRows.map Grid.ofRows
private theorem box36653_14_gram151_left_eq : splitChild? row36653Orientation.signs box36653_14_gram147_right 0 0 0 8 (126695877778564) false = box36653_14_gram151_left := by decide +kernel

private def box36653_14_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram147_right 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram151_right : Option (Grid 11) := box36653_14_gram151_rightRows.map Grid.ofRows
private theorem box36653_14_gram151_right_eq : splitChild? row36653Orientation.signs box36653_14_gram147_right 0 0 0 8 (126695877778564) true = box36653_14_gram151_right := by decide +kernel

private def box36653_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram151_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_14_gram152_run0 : Option (Grid 11) := box36653_14_gram152_run0Rows.map Grid.ofRows
private theorem box36653_14_gram152_run0_eq : (box36653_14_gram151_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_14_gram152_run0 := by decide +kernel

private theorem box36653_14_gram152_run : box36653_14_gram151_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_14_gram152_run0 :=
  box36653_14_gram152_run0_eq

private def box36653_14_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram152_run0 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram152_left : Option (Grid 11) := box36653_14_gram152_leftRows.map Grid.ofRows
private theorem box36653_14_gram152_left_eq : splitChild? row36653Orientation.signs box36653_14_gram152_run0 0 0 5 8 (-77382656350752) false = box36653_14_gram152_left := by decide +kernel

private def box36653_14_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram152_run0 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram152_right : Option (Grid 11) := box36653_14_gram152_rightRows.map Grid.ofRows
private theorem box36653_14_gram152_right_eq : splitChild? row36653Orientation.signs box36653_14_gram152_run0 0 0 5 8 (-77382656350752) true = box36653_14_gram152_right := by decide +kernel

private def box36653_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram152_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_14_gram153_run0 : Option (Grid 11) := box36653_14_gram153_run0Rows.map Grid.ofRows
private theorem box36653_14_gram153_run0_eq : (box36653_14_gram152_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_14_gram153_run0 := by decide +kernel

private theorem box36653_14_gram153_run : box36653_14_gram152_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_14_gram153_run0 :=
  box36653_14_gram153_run0_eq

def box36653_14_gram153 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_14_gram153_checked : box36653_14_gram153.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram152_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram153_run (by decide +kernel)

private def box36653_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram152_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_14_gram154_run0 : Option (Grid 11) := box36653_14_gram154_run0Rows.map Grid.ofRows
private theorem box36653_14_gram154_run0_eq : (box36653_14_gram152_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_14_gram154_run0 := by decide +kernel

private theorem box36653_14_gram154_run : box36653_14_gram152_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_14_gram154_run0 :=
  box36653_14_gram154_run0_eq

def box36653_14_gram154 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_14_gram154_checked : box36653_14_gram154.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram152_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram154_run (by decide +kernel)

def box36653_14_gram152 : Tree 11 := .split 3 0x531031808150 5 8 (-77382656350752) box36653_14_gram153 box36653_14_gram154
private theorem box36653_14_gram152_checked : box36653_14_gram152.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram151_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram152_run box36653_14_gram152_left_eq box36653_14_gram152_right_eq box36653_14_gram153_checked box36653_14_gram154_checked

private def box36653_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram151_right.bind (run row36653Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box36653_14_gram155_run0 : Option (Grid 11) := box36653_14_gram155_run0Rows.map Grid.ofRows
private theorem box36653_14_gram155_run0_eq : (box36653_14_gram151_right.bind (run row36653Orientation.signs 2 0x53103180)) = box36653_14_gram155_run0 := by decide +kernel

private theorem box36653_14_gram155_run : box36653_14_gram151_right.bind (run row36653Orientation.signs 2 0x53103180) = box36653_14_gram155_run0 :=
  box36653_14_gram155_run0_eq

private def box36653_14_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram155_run0 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram155_left : Option (Grid 11) := box36653_14_gram155_leftRows.map Grid.ofRows
private theorem box36653_14_gram155_left_eq : splitChild? row36653Orientation.signs box36653_14_gram155_run0 0 0 5 8 (-77382656350752) false = box36653_14_gram155_left := by decide +kernel

private def box36653_14_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram155_run0 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram155_right : Option (Grid 11) := box36653_14_gram155_rightRows.map Grid.ofRows
private theorem box36653_14_gram155_right_eq : splitChild? row36653Orientation.signs box36653_14_gram155_run0 0 0 5 8 (-77382656350752) true = box36653_14_gram155_right := by decide +kernel

private def box36653_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram155_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_14_gram156_run0 : Option (Grid 11) := box36653_14_gram156_run0Rows.map Grid.ofRows
private theorem box36653_14_gram156_run0_eq : (box36653_14_gram155_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_14_gram156_run0 := by decide +kernel

private theorem box36653_14_gram156_run : box36653_14_gram155_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_14_gram156_run0 :=
  box36653_14_gram156_run0_eq

def box36653_14_gram156 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_14_gram156_checked : box36653_14_gram156.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram155_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram156_run (by decide +kernel)

private def box36653_14_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram155_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_14_gram157_run0 : Option (Grid 11) := box36653_14_gram157_run0Rows.map Grid.ofRows
private theorem box36653_14_gram157_run0_eq : (box36653_14_gram155_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_14_gram157_run0 := by decide +kernel

private theorem box36653_14_gram157_run : box36653_14_gram155_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_14_gram157_run0 :=
  box36653_14_gram157_run0_eq

def box36653_14_gram157 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_14_gram157_checked : box36653_14_gram157.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram155_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram157_run (by decide +kernel)

def box36653_14_gram155 : Tree 11 := .split 2 0x53103180 5 8 (-77382656350752) box36653_14_gram156 box36653_14_gram157
private theorem box36653_14_gram155_checked : box36653_14_gram155.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram151_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram155_run box36653_14_gram155_left_eq box36653_14_gram155_right_eq box36653_14_gram156_checked box36653_14_gram157_checked

def box36653_14_gram151 : Tree 11 := .split 0 0x0 0 8 (126695877778564) box36653_14_gram152 box36653_14_gram155
private theorem box36653_14_gram151_checked : box36653_14_gram151.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram147_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram151_run box36653_14_gram151_left_eq box36653_14_gram151_right_eq box36653_14_gram152_checked box36653_14_gram155_checked

def box36653_14_gram147 : Tree 11 := .split 1 0x53a8 0 5 (77382656350752) box36653_14_gram148 box36653_14_gram151
private theorem box36653_14_gram147_checked : box36653_14_gram147.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram146_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram147_run box36653_14_gram147_left_eq box36653_14_gram147_right_eq box36653_14_gram148_checked box36653_14_gram151_checked

private def box36653_14_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram146_right.bind (run row36653Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box36653_14_gram158_run0 : Option (Grid 11) := box36653_14_gram158_run0Rows.map Grid.ofRows
private theorem box36653_14_gram158_run0_eq : (box36653_14_gram146_right.bind (run row36653Orientation.signs 2 0x53a8a285)) = box36653_14_gram158_run0 := by decide +kernel

private theorem box36653_14_gram158_run : box36653_14_gram146_right.bind (run row36653Orientation.signs 2 0x53a8a285) = box36653_14_gram158_run0 :=
  box36653_14_gram158_run0_eq

private def box36653_14_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram158_run0 0 0 0 5 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram158_left : Option (Grid 11) := box36653_14_gram158_leftRows.map Grid.ofRows
private theorem box36653_14_gram158_left_eq : splitChild? row36653Orientation.signs box36653_14_gram158_run0 0 0 0 5 (77382656350752) false = box36653_14_gram158_left := by decide +kernel

private def box36653_14_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram158_run0 0 0 0 5 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram158_right : Option (Grid 11) := box36653_14_gram158_rightRows.map Grid.ofRows
private theorem box36653_14_gram158_right_eq : splitChild? row36653Orientation.signs box36653_14_gram158_run0 0 0 0 5 (77382656350752) true = box36653_14_gram158_right := by decide +kernel

private def box36653_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram158_left.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a150a340a154a054405154a04380405154a0a08340515480a385a052405154805380))).map Grid.toRows)
private def box36653_14_gram159_run0 : Option (Grid 11) := box36653_14_gram159_run0Rows.map Grid.ofRows
private theorem box36653_14_gram159_run0_eq : (box36653_14_gram158_left.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a150a340a154a054405154a04380405154a0a08340515480a385a052405154805380)) = box36653_14_gram159_run0 := by decide +kernel

private def box36653_14_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram159_run0.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a150a340a154a054405154a04380405154a0))).map Grid.toRows)
private def box36653_14_gram159_run8 : Option (Grid 11) := box36653_14_gram159_run8Rows.map Grid.ofRows
private theorem box36653_14_gram159_run8_eq : (box36653_14_gram159_run0.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a150a340a154a054405154a04380405154a0)) = box36653_14_gram159_run8 := by decide +kernel

private def box36653_14_gram159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram159_run8.bind (run row36653Orientation.signs 7 0xa054a08354a1a45154a0a450a150))).map Grid.toRows)
private def box36653_14_gram159_run16 : Option (Grid 11) := box36653_14_gram159_run16Rows.map Grid.ofRows
private theorem box36653_14_gram159_run16_eq : (box36653_14_gram159_run8.bind (run row36653Orientation.signs 7 0xa054a08354a1a45154a0a450a150)) = box36653_14_gram159_run16 := by decide +kernel

private theorem box36653_14_gram159_run : box36653_14_gram158_left.bind (run row36653Orientation.signs 23 0xa054a08354a1a45154a0a450a150a340a154a054405154a04380405154a0a08340515480a385a052405154805380) = box36653_14_gram159_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0xa054a08354a1a45154a0a450a150a340a154a054405154a04380405154a0a08340515480a385a052405154805380 box36653_14_gram159_run0_eq (run_from_eq row36653Orientation.signs 8 7 0xa054a08354a1a45154a0a450a150a340a154a054405154a04380405154a0 box36653_14_gram159_run8_eq (box36653_14_gram159_run16_eq))

def box36653_14_gram159 : Tree 11 := .close 23 0xa054a08354a1a45154a0a450a150a340a154a054405154a04380405154a0a08340515480a385a052405154805380
private theorem box36653_14_gram159_checked : box36653_14_gram159.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram158_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram159_run (by decide +kernel)

private def box36653_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram158_right.bind (run row36653Orientation.signs 8 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450a250a150a340a2403240a154a054a0834251405154a04380a340a054a083405154a04380a340a054405154a04380405154a04051548054a140515480a185a08340818150a3858152a052538082502150))).map Grid.toRows)
private def box36653_14_gram160_run0 : Option (Grid 11) := box36653_14_gram160_run0Rows.map Grid.ofRows
private theorem box36653_14_gram160_run0_eq : (box36653_14_gram158_right.bind (run row36653Orientation.signs 8 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450a250a150a340a2403240a154a054a0834251405154a04380a340a054a083405154a04380a340a054405154a04380405154a04051548054a140515480a185a08340818150a3858152a052538082502150)) = box36653_14_gram160_run0 := by decide +kernel

private def box36653_14_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram160_run0.bind (run row36653Orientation.signs 8 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450a250a150a340a2403240a154a054a0834251405154a04380a340a054a083405154a04380a340a054405154a04380405154a04051548054a140515480a185a083))).map Grid.toRows)
private def box36653_14_gram160_run8 : Option (Grid 11) := box36653_14_gram160_run8Rows.map Grid.ofRows
private theorem box36653_14_gram160_run8_eq : (box36653_14_gram160_run0.bind (run row36653Orientation.signs 8 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450a250a150a340a2403240a154a054a0834251405154a04380a340a054a083405154a04380a340a054405154a04380405154a04051548054a140515480a185a083)) = box36653_14_gram160_run8 := by decide +kernel

private def box36653_14_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram160_run8.bind (run row36653Orientation.signs 8 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450a250a150a340a2403240a154a054a0834251405154a04380a340a054a083405154a04380a340a054405154a043804051))).map Grid.toRows)
private def box36653_14_gram160_run16 : Option (Grid 11) := box36653_14_gram160_run16Rows.map Grid.ofRows
private theorem box36653_14_gram160_run16_eq : (box36653_14_gram160_run8.bind (run row36653Orientation.signs 8 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450a250a150a340a2403240a154a054a0834251405154a04380a340a054a083405154a04380a340a054405154a043804051)) = box36653_14_gram160_run16 := by decide +kernel

private def box36653_14_gram160_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram160_run16.bind (run row36653Orientation.signs 8 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450a250a150a340a2403240a154a054a0834251405154a04380a340a054a0834051))).map Grid.toRows)
private def box36653_14_gram160_run24 : Option (Grid 11) := box36653_14_gram160_run24Rows.map Grid.ofRows
private theorem box36653_14_gram160_run24_eq : (box36653_14_gram160_run16.bind (run row36653Orientation.signs 8 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450a250a150a340a2403240a154a054a0834251405154a04380a340a054a0834051)) = box36653_14_gram160_run24 := by decide +kernel

private def box36653_14_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram160_run24.bind (run row36653Orientation.signs 8 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450a250a150a340a2403240a154a054a083))).map Grid.toRows)
private def box36653_14_gram160_run32 : Option (Grid 11) := box36653_14_gram160_run32Rows.map Grid.ofRows
private theorem box36653_14_gram160_run32_eq : (box36653_14_gram160_run24.bind (run row36653Orientation.signs 8 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450a250a150a340a2403240a154a054a083)) = box36653_14_gram160_run32 := by decide +kernel

private def box36653_14_gram160_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram160_run32.bind (run row36653Orientation.signs 8 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450))).map Grid.toRows)
private def box36653_14_gram160_run40 : Option (Grid 11) := box36653_14_gram160_run40Rows.map Grid.ofRows
private theorem box36653_14_gram160_run40_eq : (box36653_14_gram160_run32.bind (run row36653Orientation.signs 8 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450)) = box36653_14_gram160_run40 := by decide +kernel

private def box36653_14_gram160_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram160_run40.bind (run row36653Orientation.signs 8 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263))).map Grid.toRows)
private def box36653_14_gram160_run48 : Option (Grid 11) := box36653_14_gram160_run48Rows.map Grid.ofRows
private theorem box36653_14_gram160_run48_eq : (box36653_14_gram160_run40.bind (run row36653Orientation.signs 8 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263)) = box36653_14_gram160_run48 := by decide +kernel

private def box36653_14_gram160_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram160_run48.bind (run row36653Orientation.signs 8 0xa074a05470434362643254a1a45142514051))).map Grid.toRows)
private def box36653_14_gram160_run56 : Option (Grid 11) := box36653_14_gram160_run56Rows.map Grid.ofRows
private theorem box36653_14_gram160_run56_eq : (box36653_14_gram160_run48.bind (run row36653Orientation.signs 8 0xa074a05470434362643254a1a45142514051)) = box36653_14_gram160_run56 := by decide +kernel

private def box36653_14_gram160_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram160_run56.bind (run row36653Orientation.signs 1 0xa074))).map Grid.toRows)
private def box36653_14_gram160_run64 : Option (Grid 11) := box36653_14_gram160_run64Rows.map Grid.ofRows
private theorem box36653_14_gram160_run64_eq : (box36653_14_gram160_run56.bind (run row36653Orientation.signs 1 0xa074)) = box36653_14_gram160_run64 := by decide +kernel

private theorem box36653_14_gram160_run : box36653_14_gram158_right.bind (run row36653Orientation.signs 65 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450a250a150a340a2403240a154a054a0834251405154a04380a340a054a083405154a04380a340a054405154a04380405154a04051548054a140515480a185a08340818150a3858152a052538082502150) = box36653_14_gram160_run64 :=
  run_from_eq row36653Orientation.signs 8 57 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450a250a150a340a2403240a154a054a0834251405154a04380a340a054a083405154a04380a340a054405154a04380405154a04051548054a140515480a185a08340818150a3858152a052538082502150 box36653_14_gram160_run0_eq (run_from_eq row36653Orientation.signs 8 49 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450a250a150a340a2403240a154a054a0834251405154a04380a340a054a083405154a04380a340a054405154a04380405154a04051548054a140515480a185a083 box36653_14_gram160_run8_eq (run_from_eq row36653Orientation.signs 8 41 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450a250a150a340a2403240a154a054a0834251405154a04380a340a054a083405154a04380a340a054405154a043804051 box36653_14_gram160_run16_eq (run_from_eq row36653Orientation.signs 8 33 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450a250a150a340a2403240a154a054a0834251405154a04380a340a054a0834051 box36653_14_gram160_run24_eq (run_from_eq row36653Orientation.signs 8 25 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450a250a150a340a2403240a154a054a083 box36653_14_gram160_run32_eq (run_from_eq row36653Orientation.signs 8 17 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450 box36653_14_gram160_run40_eq (run_from_eq row36653Orientation.signs 8 9 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263 box36653_14_gram160_run48_eq (run_from_eq row36653Orientation.signs 8 1 0xa074a05470434362643254a1a45142514051 box36653_14_gram160_run56_eq (box36653_14_gram160_run64_eq))))))))

def box36653_14_gram160 : Tree 11 := .close 65 0xa074a05470434362643254a1a4514251405154a04380a450324074a921a5a0834263643254a14251a051405154a04380a450a250a150a340a2403240a154a054a0834251405154a04380a340a054a083405154a04380a340a054405154a04380405154a04051548054a140515480a185a08340818150a3858152a052538082502150
private theorem box36653_14_gram160_checked : box36653_14_gram160.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram158_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram160_run (by decide +kernel)

def box36653_14_gram158 : Tree 11 := .split 2 0x53a8a285 0 5 (77382656350752) box36653_14_gram159 box36653_14_gram160
private theorem box36653_14_gram158_checked : box36653_14_gram158.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram146_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram158_run box36653_14_gram158_left_eq box36653_14_gram158_right_eq box36653_14_gram159_checked box36653_14_gram160_checked

def box36653_14_gram146 : Tree 11 := .split 0 0x0 5 8 (-52726045636846) box36653_14_gram147 box36653_14_gram158
private theorem box36653_14_gram146_checked : box36653_14_gram146.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram145_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram146_run box36653_14_gram146_left_eq box36653_14_gram146_right_eq box36653_14_gram147_checked box36653_14_gram158_checked

private def box36653_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram145_right.bind (run row36653Orientation.signs 2 0x60834083))).map Grid.toRows)
private def box36653_14_gram161_run0 : Option (Grid 11) := box36653_14_gram161_run0Rows.map Grid.ofRows
private theorem box36653_14_gram161_run0_eq : (box36653_14_gram145_right.bind (run row36653Orientation.signs 2 0x60834083)) = box36653_14_gram161_run0 := by decide +kernel

private theorem box36653_14_gram161_run : box36653_14_gram145_right.bind (run row36653Orientation.signs 2 0x60834083) = box36653_14_gram161_run0 :=
  box36653_14_gram161_run0_eq

private def box36653_14_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram161_run0 0 0 5 8 (-52726045636846) false).map Grid.toRows)
private def box36653_14_gram161_left : Option (Grid 11) := box36653_14_gram161_leftRows.map Grid.ofRows
private theorem box36653_14_gram161_left_eq : splitChild? row36653Orientation.signs box36653_14_gram161_run0 0 0 5 8 (-52726045636846) false = box36653_14_gram161_left := by decide +kernel

private def box36653_14_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram161_run0 0 0 5 8 (-52726045636846) true).map Grid.toRows)
private def box36653_14_gram161_right : Option (Grid 11) := box36653_14_gram161_rightRows.map Grid.ofRows
private theorem box36653_14_gram161_right_eq : splitChild? row36653Orientation.signs box36653_14_gram161_run0 0 0 5 8 (-52726045636846) true = box36653_14_gram161_right := by decide +kernel

private def box36653_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram161_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_14_gram162_run0 : Option (Grid 11) := box36653_14_gram162_run0Rows.map Grid.ofRows
private theorem box36653_14_gram162_run0_eq : (box36653_14_gram161_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_14_gram162_run0 := by decide +kernel

private theorem box36653_14_gram162_run : box36653_14_gram161_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_14_gram162_run0 :=
  box36653_14_gram162_run0_eq

private def box36653_14_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram162_run0 0 0 0 5 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram162_left : Option (Grid 11) := box36653_14_gram162_leftRows.map Grid.ofRows
private theorem box36653_14_gram162_left_eq : splitChild? row36653Orientation.signs box36653_14_gram162_run0 0 0 0 5 (77382656350752) false = box36653_14_gram162_left := by decide +kernel

private def box36653_14_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram162_run0 0 0 0 5 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram162_right : Option (Grid 11) := box36653_14_gram162_rightRows.map Grid.ofRows
private theorem box36653_14_gram162_right_eq : splitChild? row36653Orientation.signs box36653_14_gram162_run0 0 0 0 5 (77382656350752) true = box36653_14_gram162_right := by decide +kernel

private def box36653_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram162_left.bind (run row36653Orientation.signs 2 0x21505320))).map Grid.toRows)
private def box36653_14_gram163_run0 : Option (Grid 11) := box36653_14_gram163_run0Rows.map Grid.ofRows
private theorem box36653_14_gram163_run0_eq : (box36653_14_gram162_left.bind (run row36653Orientation.signs 2 0x21505320)) = box36653_14_gram163_run0 := by decide +kernel

private theorem box36653_14_gram163_run : box36653_14_gram162_left.bind (run row36653Orientation.signs 2 0x21505320) = box36653_14_gram163_run0 :=
  box36653_14_gram163_run0_eq

private def box36653_14_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram163_run0 0 0 0 8 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram163_left : Option (Grid 11) := box36653_14_gram163_leftRows.map Grid.ofRows
private theorem box36653_14_gram163_left_eq : splitChild? row36653Orientation.signs box36653_14_gram163_run0 0 0 0 8 (176009099206376) false = box36653_14_gram163_left := by decide +kernel

private def box36653_14_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram163_run0 0 0 0 8 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram163_right : Option (Grid 11) := box36653_14_gram163_rightRows.map Grid.ofRows
private theorem box36653_14_gram163_right_eq : splitChild? row36653Orientation.signs box36653_14_gram163_run0 0 0 0 8 (176009099206376) true = box36653_14_gram163_right := by decide +kernel

private def box36653_14_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram163_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_14_gram164_run0 : Option (Grid 11) := box36653_14_gram164_run0Rows.map Grid.ofRows
private theorem box36653_14_gram164_run0_eq : (box36653_14_gram163_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_14_gram164_run0 := by decide +kernel

private theorem box36653_14_gram164_run : box36653_14_gram163_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_14_gram164_run0 :=
  box36653_14_gram164_run0_eq

def box36653_14_gram164 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_14_gram164_checked : box36653_14_gram164.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram163_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram164_run (by decide +kernel)

private def box36653_14_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram163_right.bind (run row36653Orientation.signs 8 0x8350853053a8a342438053604210a2856083408343808250))).map Grid.toRows)
private def box36653_14_gram165_run0 : Option (Grid 11) := box36653_14_gram165_run0Rows.map Grid.ofRows
private theorem box36653_14_gram165_run0_eq : (box36653_14_gram163_right.bind (run row36653Orientation.signs 8 0x8350853053a8a342438053604210a2856083408343808250)) = box36653_14_gram165_run0 := by decide +kernel

private def box36653_14_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram165_run0.bind (run row36653Orientation.signs 4 0x8350853053a8a342))).map Grid.toRows)
private def box36653_14_gram165_run8 : Option (Grid 11) := box36653_14_gram165_run8Rows.map Grid.ofRows
private theorem box36653_14_gram165_run8_eq : (box36653_14_gram165_run0.bind (run row36653Orientation.signs 4 0x8350853053a8a342)) = box36653_14_gram165_run8 := by decide +kernel

private theorem box36653_14_gram165_run : box36653_14_gram163_right.bind (run row36653Orientation.signs 12 0x8350853053a8a342438053604210a2856083408343808250) = box36653_14_gram165_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x8350853053a8a342438053604210a2856083408343808250 box36653_14_gram165_run0_eq (box36653_14_gram165_run8_eq)

def box36653_14_gram165 : Tree 11 := .close 12 0x8350853053a8a342438053604210a2856083408343808250
private theorem box36653_14_gram165_checked : box36653_14_gram165.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram163_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram165_run (by decide +kernel)

def box36653_14_gram163 : Tree 11 := .split 2 0x21505320 0 8 (176009099206376) box36653_14_gram164 box36653_14_gram165
private theorem box36653_14_gram163_checked : box36653_14_gram163.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram162_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram163_run box36653_14_gram163_left_eq box36653_14_gram163_right_eq box36653_14_gram164_checked box36653_14_gram165_checked

private def box36653_14_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram162_right.bind (run row36653Orientation.signs 5 0x81528210815282102150))).map Grid.toRows)
private def box36653_14_gram166_run0 : Option (Grid 11) := box36653_14_gram166_run0Rows.map Grid.ofRows
private theorem box36653_14_gram166_run0_eq : (box36653_14_gram162_right.bind (run row36653Orientation.signs 5 0x81528210815282102150)) = box36653_14_gram166_run0 := by decide +kernel

private theorem box36653_14_gram166_run : box36653_14_gram162_right.bind (run row36653Orientation.signs 5 0x81528210815282102150) = box36653_14_gram166_run0 :=
  box36653_14_gram166_run0_eq

private def box36653_14_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram166_run0 0 0 0 8 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram166_left : Option (Grid 11) := box36653_14_gram166_leftRows.map Grid.ofRows
private theorem box36653_14_gram166_left_eq : splitChild? row36653Orientation.signs box36653_14_gram166_run0 0 0 0 8 (176009099206376) false = box36653_14_gram166_left := by decide +kernel

private def box36653_14_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram166_run0 0 0 0 8 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram166_right : Option (Grid 11) := box36653_14_gram166_rightRows.map Grid.ofRows
private theorem box36653_14_gram166_right_eq : splitChild? row36653Orientation.signs box36653_14_gram166_run0 0 0 0 8 (176009099206376) true = box36653_14_gram166_right := by decide +kernel

private def box36653_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram166_left.bind (run row36653Orientation.signs 4 0x5310821031808150))).map Grid.toRows)
private def box36653_14_gram167_run0 : Option (Grid 11) := box36653_14_gram167_run0Rows.map Grid.ofRows
private theorem box36653_14_gram167_run0_eq : (box36653_14_gram166_left.bind (run row36653Orientation.signs 4 0x5310821031808150)) = box36653_14_gram167_run0 := by decide +kernel

private theorem box36653_14_gram167_run : box36653_14_gram166_left.bind (run row36653Orientation.signs 4 0x5310821031808150) = box36653_14_gram167_run0 :=
  box36653_14_gram167_run0_eq

private def box36653_14_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram167_run0 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram167_left : Option (Grid 11) := box36653_14_gram167_leftRows.map Grid.ofRows
private theorem box36653_14_gram167_left_eq : splitChild? row36653Orientation.signs box36653_14_gram167_run0 0 0 5 8 (-77382656350752) false = box36653_14_gram167_left := by decide +kernel

private def box36653_14_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram167_run0 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram167_right : Option (Grid 11) := box36653_14_gram167_rightRows.map Grid.ofRows
private theorem box36653_14_gram167_right_eq : splitChild? row36653Orientation.signs box36653_14_gram167_run0 0 0 5 8 (-77382656350752) true = box36653_14_gram167_right := by decide +kernel

private def box36653_14_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram167_left.bind (run row36653Orientation.signs 8 0x835053a8a321215031203285508353a8a285a1855380))).map Grid.toRows)
private def box36653_14_gram168_run0 : Option (Grid 11) := box36653_14_gram168_run0Rows.map Grid.ofRows
private theorem box36653_14_gram168_run0_eq : (box36653_14_gram167_left.bind (run row36653Orientation.signs 8 0x835053a8a321215031203285508353a8a285a1855380)) = box36653_14_gram168_run0 := by decide +kernel

private def box36653_14_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram168_run0.bind (run row36653Orientation.signs 3 0x835053a8a321))).map Grid.toRows)
private def box36653_14_gram168_run8 : Option (Grid 11) := box36653_14_gram168_run8Rows.map Grid.ofRows
private theorem box36653_14_gram168_run8_eq : (box36653_14_gram168_run0.bind (run row36653Orientation.signs 3 0x835053a8a321)) = box36653_14_gram168_run8 := by decide +kernel

private theorem box36653_14_gram168_run : box36653_14_gram167_left.bind (run row36653Orientation.signs 11 0x835053a8a321215031203285508353a8a285a1855380) = box36653_14_gram168_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x835053a8a321215031203285508353a8a285a1855380 box36653_14_gram168_run0_eq (box36653_14_gram168_run8_eq)

def box36653_14_gram168 : Tree 11 := .close 11 0x835053a8a321215031203285508353a8a285a1855380
private theorem box36653_14_gram168_checked : box36653_14_gram168.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram167_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram168_run (by decide +kernel)

private def box36653_14_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram167_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_14_gram169_run0 : Option (Grid 11) := box36653_14_gram169_run0Rows.map Grid.ofRows
private theorem box36653_14_gram169_run0_eq : (box36653_14_gram167_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_14_gram169_run0 := by decide +kernel

private theorem box36653_14_gram169_run : box36653_14_gram167_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_14_gram169_run0 :=
  box36653_14_gram169_run0_eq

def box36653_14_gram169 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_14_gram169_checked : box36653_14_gram169.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram167_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram169_run (by decide +kernel)

def box36653_14_gram167 : Tree 11 := .split 4 0x5310821031808150 5 8 (-77382656350752) box36653_14_gram168 box36653_14_gram169
private theorem box36653_14_gram167_checked : box36653_14_gram167.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram166_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram167_run box36653_14_gram167_left_eq box36653_14_gram167_right_eq box36653_14_gram168_checked box36653_14_gram169_checked

private def box36653_14_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram166_right.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554313150312053a83285a3424380536053a84286a28540836582a3424380821042104286a2854083815243803260821060834083))).map Grid.toRows)
private def box36653_14_gram170_run0 : Option (Grid 11) := box36653_14_gram170_run0Rows.map Grid.ofRows
private theorem box36653_14_gram170_run0_eq : (box36653_14_gram166_right.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554313150312053a83285a3424380536053a84286a28540836582a3424380821042104286a2854083815243803260821060834083)) = box36653_14_gram170_run0 := by decide +kernel

private def box36653_14_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram170_run0.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554313150312053a83285a3424380536053a84286a28540836582a3424380821042104286))).map Grid.toRows)
private def box36653_14_gram170_run8 : Option (Grid 11) := box36653_14_gram170_run8Rows.map Grid.ofRows
private theorem box36653_14_gram170_run8_eq : (box36653_14_gram170_run0.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554313150312053a83285a3424380536053a84286a28540836582a3424380821042104286)) = box36653_14_gram170_run8 := by decide +kernel

private def box36653_14_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram170_run8.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554313150312053a83285a3424380536053a84286))).map Grid.toRows)
private def box36653_14_gram170_run16 : Option (Grid 11) := box36653_14_gram170_run16Rows.map Grid.ofRows
private theorem box36653_14_gram170_run16_eq : (box36653_14_gram170_run8.bind (run row36653Orientation.signs 8 0x635053a8a354a342438554313150312053a83285a3424380536053a84286)) = box36653_14_gram170_run16 := by decide +kernel

private def box36653_14_gram170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram170_run16.bind (run row36653Orientation.signs 7 0x635053a8a354a342438554313150))).map Grid.toRows)
private def box36653_14_gram170_run24 : Option (Grid 11) := box36653_14_gram170_run24Rows.map Grid.ofRows
private theorem box36653_14_gram170_run24_eq : (box36653_14_gram170_run16.bind (run row36653Orientation.signs 7 0x635053a8a354a342438554313150)) = box36653_14_gram170_run24 := by decide +kernel

private theorem box36653_14_gram170_run : box36653_14_gram166_right.bind (run row36653Orientation.signs 31 0x635053a8a354a342438554313150312053a83285a3424380536053a84286a28540836582a3424380821042104286a2854083815243803260821060834083) = box36653_14_gram170_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x635053a8a354a342438554313150312053a83285a3424380536053a84286a28540836582a3424380821042104286a2854083815243803260821060834083 box36653_14_gram170_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x635053a8a354a342438554313150312053a83285a3424380536053a84286a28540836582a3424380821042104286 box36653_14_gram170_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x635053a8a354a342438554313150312053a83285a3424380536053a84286 box36653_14_gram170_run16_eq (box36653_14_gram170_run24_eq)))

def box36653_14_gram170 : Tree 11 := .close 31 0x635053a8a354a342438554313150312053a83285a3424380536053a84286a28540836582a3424380821042104286a2854083815243803260821060834083
private theorem box36653_14_gram170_checked : box36653_14_gram170.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram166_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram170_run (by decide +kernel)

def box36653_14_gram166 : Tree 11 := .split 5 0x81528210815282102150 0 8 (176009099206376) box36653_14_gram167 box36653_14_gram170
private theorem box36653_14_gram166_checked : box36653_14_gram166.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram162_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram166_run box36653_14_gram166_left_eq box36653_14_gram166_right_eq box36653_14_gram167_checked box36653_14_gram170_checked

def box36653_14_gram162 : Tree 11 := .split 1 0x53a8 0 5 (77382656350752) box36653_14_gram163 box36653_14_gram166
private theorem box36653_14_gram162_checked : box36653_14_gram162.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram161_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram162_run box36653_14_gram162_left_eq box36653_14_gram162_right_eq box36653_14_gram163_checked box36653_14_gram166_checked

private def box36653_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram161_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_14_gram171_run0 : Option (Grid 11) := box36653_14_gram171_run0Rows.map Grid.ofRows
private theorem box36653_14_gram171_run0_eq : (box36653_14_gram161_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_14_gram171_run0 := by decide +kernel

private theorem box36653_14_gram171_run : box36653_14_gram161_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_14_gram171_run0 :=
  box36653_14_gram171_run0_eq

private def box36653_14_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram171_run0 0 0 0 5 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram171_left : Option (Grid 11) := box36653_14_gram171_leftRows.map Grid.ofRows
private theorem box36653_14_gram171_left_eq : splitChild? row36653Orientation.signs box36653_14_gram171_run0 0 0 0 5 (77382656350752) false = box36653_14_gram171_left := by decide +kernel

private def box36653_14_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram171_run0 0 0 0 5 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram171_right : Option (Grid 11) := box36653_14_gram171_rightRows.map Grid.ofRows
private theorem box36653_14_gram171_right_eq : splitChild? row36653Orientation.signs box36653_14_gram171_run0 0 0 0 5 (77382656350752) true = box36653_14_gram171_right := by decide +kernel

private def box36653_14_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram171_left.bind (run row36653Orientation.signs 4 0x5360658282505320))).map Grid.toRows)
private def box36653_14_gram172_run0 : Option (Grid 11) := box36653_14_gram172_run0Rows.map Grid.ofRows
private theorem box36653_14_gram172_run0_eq : (box36653_14_gram171_left.bind (run row36653Orientation.signs 4 0x5360658282505320)) = box36653_14_gram172_run0 := by decide +kernel

private theorem box36653_14_gram172_run : box36653_14_gram171_left.bind (run row36653Orientation.signs 4 0x5360658282505320) = box36653_14_gram172_run0 :=
  box36653_14_gram172_run0_eq

private def box36653_14_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram172_run0 0 0 0 8 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram172_left : Option (Grid 11) := box36653_14_gram172_leftRows.map Grid.ofRows
private theorem box36653_14_gram172_left_eq : splitChild? row36653Orientation.signs box36653_14_gram172_run0 0 0 0 8 (176009099206376) false = box36653_14_gram172_left := by decide +kernel

private def box36653_14_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram172_run0 0 0 0 8 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram172_right : Option (Grid 11) := box36653_14_gram172_rightRows.map Grid.ofRows
private theorem box36653_14_gram172_right_eq : splitChild? row36653Orientation.signs box36653_14_gram172_run0 0 0 0 8 (176009099206376) true = box36653_14_gram172_right := by decide +kernel

private def box36653_14_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram172_left.bind (run row36653Orientation.signs 8 0x653053a863856085658350836582538082508530))).map Grid.toRows)
private def box36653_14_gram173_run0 : Option (Grid 11) := box36653_14_gram173_run0Rows.map Grid.ofRows
private theorem box36653_14_gram173_run0_eq : (box36653_14_gram172_left.bind (run row36653Orientation.signs 8 0x653053a863856085658350836582538082508530)) = box36653_14_gram173_run0 := by decide +kernel

private def box36653_14_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram173_run0.bind (run row36653Orientation.signs 2 0x653053a8))).map Grid.toRows)
private def box36653_14_gram173_run8 : Option (Grid 11) := box36653_14_gram173_run8Rows.map Grid.ofRows
private theorem box36653_14_gram173_run8_eq : (box36653_14_gram173_run0.bind (run row36653Orientation.signs 2 0x653053a8)) = box36653_14_gram173_run8 := by decide +kernel

private theorem box36653_14_gram173_run : box36653_14_gram172_left.bind (run row36653Orientation.signs 10 0x653053a863856085658350836582538082508530) = box36653_14_gram173_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x653053a863856085658350836582538082508530 box36653_14_gram173_run0_eq (box36653_14_gram173_run8_eq)

def box36653_14_gram173 : Tree 11 := .close 10 0x653053a863856085658350836582538082508530
private theorem box36653_14_gram173_checked : box36653_14_gram173.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram172_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram173_run (by decide +kernel)

private def box36653_14_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram172_right.bind (run row36653Orientation.signs 7 0x32a8a385a2853285538082508530))).map Grid.toRows)
private def box36653_14_gram174_run0 : Option (Grid 11) := box36653_14_gram174_run0Rows.map Grid.ofRows
private theorem box36653_14_gram174_run0_eq : (box36653_14_gram172_right.bind (run row36653Orientation.signs 7 0x32a8a385a2853285538082508530)) = box36653_14_gram174_run0 := by decide +kernel

private theorem box36653_14_gram174_run : box36653_14_gram172_right.bind (run row36653Orientation.signs 7 0x32a8a385a2853285538082508530) = box36653_14_gram174_run0 :=
  box36653_14_gram174_run0_eq

def box36653_14_gram174 : Tree 11 := .close 7 0x32a8a385a2853285538082508530
private theorem box36653_14_gram174_checked : box36653_14_gram174.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram172_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram174_run (by decide +kernel)

def box36653_14_gram172 : Tree 11 := .split 4 0x5360658282505320 0 8 (176009099206376) box36653_14_gram173 box36653_14_gram174
private theorem box36653_14_gram172_checked : box36653_14_gram172.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram171_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram172_run box36653_14_gram172_left_eq box36653_14_gram172_right_eq box36653_14_gram173_checked box36653_14_gram174_checked

private def box36653_14_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram171_right.bind (run row36653Orientation.signs 4 0x8150815282502150))).map Grid.toRows)
private def box36653_14_gram175_run0 : Option (Grid 11) := box36653_14_gram175_run0Rows.map Grid.ofRows
private theorem box36653_14_gram175_run0_eq : (box36653_14_gram171_right.bind (run row36653Orientation.signs 4 0x8150815282502150)) = box36653_14_gram175_run0 := by decide +kernel

private theorem box36653_14_gram175_run : box36653_14_gram171_right.bind (run row36653Orientation.signs 4 0x8150815282502150) = box36653_14_gram175_run0 :=
  box36653_14_gram175_run0_eq

private def box36653_14_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram175_run0 0 0 0 8 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram175_left : Option (Grid 11) := box36653_14_gram175_leftRows.map Grid.ofRows
private theorem box36653_14_gram175_left_eq : splitChild? row36653Orientation.signs box36653_14_gram175_run0 0 0 0 8 (176009099206376) false = box36653_14_gram175_left := by decide +kernel

private def box36653_14_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram175_run0 0 0 0 8 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram175_right : Option (Grid 11) := box36653_14_gram175_rightRows.map Grid.ofRows
private theorem box36653_14_gram175_right_eq : splitChild? row36653Orientation.signs box36653_14_gram175_run0 0 0 0 8 (176009099206376) true = box36653_14_gram175_right := by decide +kernel

private def box36653_14_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram175_left.bind (run row36653Orientation.signs 8 0xa45154a0a450a140541040a5a0544083a043405154a043805410a0544083405154a04380a083a05240515480a385a285408340515480538043808210))).map Grid.toRows)
private def box36653_14_gram176_run0 : Option (Grid 11) := box36653_14_gram176_run0Rows.map Grid.ofRows
private theorem box36653_14_gram176_run0_eq : (box36653_14_gram175_left.bind (run row36653Orientation.signs 8 0xa45154a0a450a140541040a5a0544083a043405154a043805410a0544083405154a04380a083a05240515480a385a285408340515480538043808210)) = box36653_14_gram176_run0 := by decide +kernel

private def box36653_14_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram176_run0.bind (run row36653Orientation.signs 8 0xa45154a0a450a140541040a5a0544083a043405154a043805410a0544083405154a04380a083a05240515480))).map Grid.toRows)
private def box36653_14_gram176_run8 : Option (Grid 11) := box36653_14_gram176_run8Rows.map Grid.ofRows
private theorem box36653_14_gram176_run8_eq : (box36653_14_gram176_run0.bind (run row36653Orientation.signs 8 0xa45154a0a450a140541040a5a0544083a043405154a043805410a0544083405154a04380a083a05240515480)) = box36653_14_gram176_run8 := by decide +kernel

private def box36653_14_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram176_run8.bind (run row36653Orientation.signs 8 0xa45154a0a450a140541040a5a0544083a043405154a043805410a054))).map Grid.toRows)
private def box36653_14_gram176_run16 : Option (Grid 11) := box36653_14_gram176_run16Rows.map Grid.ofRows
private theorem box36653_14_gram176_run16_eq : (box36653_14_gram176_run8.bind (run row36653Orientation.signs 8 0xa45154a0a450a140541040a5a0544083a043405154a043805410a054)) = box36653_14_gram176_run16 := by decide +kernel

private def box36653_14_gram176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram176_run16.bind (run row36653Orientation.signs 6 0xa45154a0a450a140541040a5))).map Grid.toRows)
private def box36653_14_gram176_run24 : Option (Grid 11) := box36653_14_gram176_run24Rows.map Grid.ofRows
private theorem box36653_14_gram176_run24_eq : (box36653_14_gram176_run16.bind (run row36653Orientation.signs 6 0xa45154a0a450a140541040a5)) = box36653_14_gram176_run24 := by decide +kernel

private theorem box36653_14_gram176_run : box36653_14_gram175_left.bind (run row36653Orientation.signs 30 0xa45154a0a450a140541040a5a0544083a043405154a043805410a0544083405154a04380a083a05240515480a385a285408340515480538043808210) = box36653_14_gram176_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0xa45154a0a450a140541040a5a0544083a043405154a043805410a0544083405154a04380a083a05240515480a385a285408340515480538043808210 box36653_14_gram176_run0_eq (run_from_eq row36653Orientation.signs 8 14 0xa45154a0a450a140541040a5a0544083a043405154a043805410a0544083405154a04380a083a05240515480 box36653_14_gram176_run8_eq (run_from_eq row36653Orientation.signs 8 6 0xa45154a0a450a140541040a5a0544083a043405154a043805410a054 box36653_14_gram176_run16_eq (box36653_14_gram176_run24_eq)))

def box36653_14_gram176 : Tree 11 := .close 30 0xa45154a0a450a140541040a5a0544083a043405154a043805410a0544083405154a04380a083a05240515480a385a285408340515480538043808210
private theorem box36653_14_gram176_checked : box36653_14_gram176.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram175_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram176_run (by decide +kernel)

private def box36653_14_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram175_right.bind (run row36653Orientation.signs 8 0x42864083438082104083438031808150))).map Grid.toRows)
private def box36653_14_gram177_run0 : Option (Grid 11) := box36653_14_gram177_run0Rows.map Grid.ofRows
private theorem box36653_14_gram177_run0_eq : (box36653_14_gram175_right.bind (run row36653Orientation.signs 8 0x42864083438082104083438031808150)) = box36653_14_gram177_run0 := by decide +kernel

private theorem box36653_14_gram177_run : box36653_14_gram175_right.bind (run row36653Orientation.signs 8 0x42864083438082104083438031808150) = box36653_14_gram177_run0 :=
  box36653_14_gram177_run0_eq

private def box36653_14_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram177_run0 0 0 5 8 (-28069434922940) false).map Grid.toRows)
private def box36653_14_gram177_left : Option (Grid 11) := box36653_14_gram177_leftRows.map Grid.ofRows
private theorem box36653_14_gram177_left_eq : splitChild? row36653Orientation.signs box36653_14_gram177_run0 0 0 5 8 (-28069434922940) false = box36653_14_gram177_left := by decide +kernel

private def box36653_14_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram177_run0 0 0 5 8 (-28069434922940) true).map Grid.toRows)
private def box36653_14_gram177_right : Option (Grid 11) := box36653_14_gram177_rightRows.map Grid.ofRows
private theorem box36653_14_gram177_right_eq : splitChild? row36653Orientation.signs box36653_14_gram177_run0 0 0 5 8 (-28069434922940) true = box36653_14_gram177_right := by decide +kernel

private def box36653_14_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram177_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_14_gram178_run0 : Option (Grid 11) := box36653_14_gram178_run0Rows.map Grid.ofRows
private theorem box36653_14_gram178_run0_eq : (box36653_14_gram177_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_14_gram178_run0 := by decide +kernel

private theorem box36653_14_gram178_run : box36653_14_gram177_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_14_gram178_run0 :=
  box36653_14_gram178_run0_eq

def box36653_14_gram178 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_14_gram178_checked : box36653_14_gram178.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram177_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram178_run (by decide +kernel)

private def box36653_14_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram177_right.bind (run row36653Orientation.signs 8 0x308553a450838053a38253824382805285305410321054a853a8a385a2854285318440834382815280524251405154805380))).map Grid.toRows)
private def box36653_14_gram179_run0 : Option (Grid 11) := box36653_14_gram179_run0Rows.map Grid.ofRows
private theorem box36653_14_gram179_run0_eq : (box36653_14_gram177_right.bind (run row36653Orientation.signs 8 0x308553a450838053a38253824382805285305410321054a853a8a385a2854285318440834382815280524251405154805380)) = box36653_14_gram179_run0 := by decide +kernel

private def box36653_14_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram179_run0.bind (run row36653Orientation.signs 8 0x308553a450838053a38253824382805285305410321054a853a8a385a28542853184))).map Grid.toRows)
private def box36653_14_gram179_run8 : Option (Grid 11) := box36653_14_gram179_run8Rows.map Grid.ofRows
private theorem box36653_14_gram179_run8_eq : (box36653_14_gram179_run0.bind (run row36653Orientation.signs 8 0x308553a450838053a38253824382805285305410321054a853a8a385a28542853184)) = box36653_14_gram179_run8 := by decide +kernel

private def box36653_14_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram179_run8.bind (run row36653Orientation.signs 8 0x308553a450838053a3825382438280528530))).map Grid.toRows)
private def box36653_14_gram179_run16 : Option (Grid 11) := box36653_14_gram179_run16Rows.map Grid.ofRows
private theorem box36653_14_gram179_run16_eq : (box36653_14_gram179_run8.bind (run row36653Orientation.signs 8 0x308553a450838053a3825382438280528530)) = box36653_14_gram179_run16 := by decide +kernel

private def box36653_14_gram179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram179_run16.bind (run row36653Orientation.signs 1 0x3085))).map Grid.toRows)
private def box36653_14_gram179_run24 : Option (Grid 11) := box36653_14_gram179_run24Rows.map Grid.ofRows
private theorem box36653_14_gram179_run24_eq : (box36653_14_gram179_run16.bind (run row36653Orientation.signs 1 0x3085)) = box36653_14_gram179_run24 := by decide +kernel

private theorem box36653_14_gram179_run : box36653_14_gram177_right.bind (run row36653Orientation.signs 25 0x308553a450838053a38253824382805285305410321054a853a8a385a2854285318440834382815280524251405154805380) = box36653_14_gram179_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x308553a450838053a38253824382805285305410321054a853a8a385a2854285318440834382815280524251405154805380 box36653_14_gram179_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x308553a450838053a38253824382805285305410321054a853a8a385a28542853184 box36653_14_gram179_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x308553a450838053a3825382438280528530 box36653_14_gram179_run16_eq (box36653_14_gram179_run24_eq)))

def box36653_14_gram179 : Tree 11 := .close 25 0x308553a450838053a38253824382805285305410321054a853a8a385a2854285318440834382815280524251405154805380
private theorem box36653_14_gram179_checked : box36653_14_gram179.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram177_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram179_run (by decide +kernel)

def box36653_14_gram177 : Tree 11 := .split 8 0x42864083438082104083438031808150 5 8 (-28069434922940) box36653_14_gram178 box36653_14_gram179
private theorem box36653_14_gram177_checked : box36653_14_gram177.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram175_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram177_run box36653_14_gram177_left_eq box36653_14_gram177_right_eq box36653_14_gram178_checked box36653_14_gram179_checked

def box36653_14_gram175 : Tree 11 := .split 4 0x8150815282502150 0 8 (176009099206376) box36653_14_gram176 box36653_14_gram177
private theorem box36653_14_gram175_checked : box36653_14_gram175.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram171_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram175_run box36653_14_gram175_left_eq box36653_14_gram175_right_eq box36653_14_gram176_checked box36653_14_gram177_checked

def box36653_14_gram171 : Tree 11 := .split 1 0x53a8 0 5 (77382656350752) box36653_14_gram172 box36653_14_gram175
private theorem box36653_14_gram171_checked : box36653_14_gram171.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram161_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram171_run box36653_14_gram171_left_eq box36653_14_gram171_right_eq box36653_14_gram172_checked box36653_14_gram175_checked

def box36653_14_gram161 : Tree 11 := .split 2 0x60834083 5 8 (-52726045636846) box36653_14_gram162 box36653_14_gram171
private theorem box36653_14_gram161_checked : box36653_14_gram161.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram145_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram161_run box36653_14_gram161_left_eq box36653_14_gram161_right_eq box36653_14_gram162_checked box36653_14_gram171_checked

def box36653_14_gram145 : Tree 11 := .split 0 0x0 0 8 (151352488492470) box36653_14_gram146 box36653_14_gram161
private theorem box36653_14_gram145_checked : box36653_14_gram145.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram137_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram145_run box36653_14_gram145_left_eq box36653_14_gram145_right_eq box36653_14_gram146_checked box36653_14_gram161_checked

def box36653_14_gram137 : Tree 11 := .split 0 0x0 0 5 (52726045636846) box36653_14_gram138 box36653_14_gram145
theorem box36653_14_gram137_checked : box36653_14_gram137.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram69_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram137_run box36653_14_gram137_left_eq box36653_14_gram137_right_eq box36653_14_gram138_checked box36653_14_gram145_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
