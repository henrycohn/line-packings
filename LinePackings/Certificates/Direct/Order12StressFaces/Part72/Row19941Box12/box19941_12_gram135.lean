module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.Bounds

/-! # Gram checks for row 19941 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram109_right.bind (run row19941Orientation.signs 11 0x74bab74174bab74174bab74174bab74174bab74174ba))).map Grid.toRows)
private def box19941_12_gram135_run0 : Option (Grid 12) := box19941_12_gram135_run0Rows.map Grid.ofRows
private theorem box19941_12_gram135_run0_eq : (box19941_12_gram109_right.bind (run row19941Orientation.signs 11 0x74bab74174bab74174bab74174bab74174bab74174ba)) = box19941_12_gram135_run0 := by decide +kernel

private theorem box19941_12_gram135_run : box19941_12_gram109_right.bind (run row19941Orientation.signs 11 0x74bab74174bab74174bab74174bab74174bab74174ba) = box19941_12_gram135_run0 :=
  box19941_12_gram135_run0_eq

private def box19941_12_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram135_run0 0 0 3 11 (-148995725131065) false).map Grid.toRows)
private def box19941_12_gram135_left : Option (Grid 12) := box19941_12_gram135_leftRows.map Grid.ofRows
private theorem box19941_12_gram135_left_eq : splitChild? row19941Orientation.signs box19941_12_gram135_run0 0 0 3 11 (-148995725131065) false = box19941_12_gram135_left := by decide +kernel

private def box19941_12_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram135_run0 0 0 3 11 (-148995725131065) true).map Grid.toRows)
private def box19941_12_gram135_right : Option (Grid 12) := box19941_12_gram135_rightRows.map Grid.ofRows
private theorem box19941_12_gram135_right_eq : splitChild? row19941Orientation.signs box19941_12_gram135_run0 0 0 3 11 (-148995725131065) true = box19941_12_gram135_right := by decide +kernel

private def box19941_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram135_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_12_gram136_run0 : Option (Grid 12) := box19941_12_gram136_run0Rows.map Grid.ofRows
private theorem box19941_12_gram136_run0_eq : (box19941_12_gram135_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_12_gram136_run0 := by decide +kernel

private theorem box19941_12_gram136_run : box19941_12_gram135_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_12_gram136_run0 :=
  box19941_12_gram136_run0_eq

def box19941_12_gram136 : Tree 12 := .close 1 0xb031
private theorem box19941_12_gram136_checked : box19941_12_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram135_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram136_run (by decide +kernel)

private def box19941_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram135_right.bind (run row19941Orientation.signs 24 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab741))).map Grid.toRows)
private def box19941_12_gram137_run0 : Option (Grid 12) := box19941_12_gram137_run0Rows.map Grid.ofRows
private theorem box19941_12_gram137_run0_eq : (box19941_12_gram135_right.bind (run row19941Orientation.signs 24 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab741)) = box19941_12_gram137_run0 := by decide +kernel

private theorem box19941_12_gram137_run : box19941_12_gram135_right.bind (run row19941Orientation.signs 24 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab741) = box19941_12_gram137_run0 :=
  box19941_12_gram137_run0_eq

private def box19941_12_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram137_run0 0 0 1 11 (89861023753827) false).map Grid.toRows)
private def box19941_12_gram137_left : Option (Grid 12) := box19941_12_gram137_leftRows.map Grid.ofRows
private theorem box19941_12_gram137_left_eq : splitChild? row19941Orientation.signs box19941_12_gram137_run0 0 0 1 11 (89861023753827) false = box19941_12_gram137_left := by decide +kernel

private def box19941_12_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram137_run0 0 0 1 11 (89861023753827) true).map Grid.toRows)
private def box19941_12_gram137_right : Option (Grid 12) := box19941_12_gram137_rightRows.map Grid.ofRows
private theorem box19941_12_gram137_right_eq : splitChild? row19941Orientation.signs box19941_12_gram137_run0 0 0 1 11 (89861023753827) true = box19941_12_gram137_right := by decide +kernel

private def box19941_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram137_left.bind (run row19941Orientation.signs 9 0xb1a7a1b471b4b7a474b1b47174bab471b741))).map Grid.toRows)
private def box19941_12_gram138_run0 : Option (Grid 12) := box19941_12_gram138_run0Rows.map Grid.ofRows
private theorem box19941_12_gram138_run0_eq : (box19941_12_gram137_left.bind (run row19941Orientation.signs 9 0xb1a7a1b471b4b7a474b1b47174bab471b741)) = box19941_12_gram138_run0 := by decide +kernel

private theorem box19941_12_gram138_run : box19941_12_gram137_left.bind (run row19941Orientation.signs 9 0xb1a7a1b471b4b7a474b1b47174bab471b741) = box19941_12_gram138_run0 :=
  box19941_12_gram138_run0_eq

def box19941_12_gram138 : Tree 12 := .close 9 0xb1a7a1b471b4b7a474b1b47174bab471b741
private theorem box19941_12_gram138_checked : box19941_12_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram137_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram138_run (by decide +kernel)

private def box19941_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram137_right.bind (run row19941Orientation.signs 21 0xb6a7a674847164b06320b6a78173605250b1a67487b3b073b3417081435174ba87b381b354b1b731b031))).map Grid.toRows)
private def box19941_12_gram139_run0 : Option (Grid 12) := box19941_12_gram139_run0Rows.map Grid.ofRows
private theorem box19941_12_gram139_run0_eq : (box19941_12_gram137_right.bind (run row19941Orientation.signs 21 0xb6a7a674847164b06320b6a78173605250b1a67487b3b073b3417081435174ba87b381b354b1b731b031)) = box19941_12_gram139_run0 := by decide +kernel

private theorem box19941_12_gram139_run : box19941_12_gram137_right.bind (run row19941Orientation.signs 21 0xb6a7a674847164b06320b6a78173605250b1a67487b3b073b3417081435174ba87b381b354b1b731b031) = box19941_12_gram139_run0 :=
  box19941_12_gram139_run0_eq

private def box19941_12_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram139_run0 0 0 4 11 (89861023753827) false).map Grid.toRows)
private def box19941_12_gram139_left : Option (Grid 12) := box19941_12_gram139_leftRows.map Grid.ofRows
private theorem box19941_12_gram139_left_eq : splitChild? row19941Orientation.signs box19941_12_gram139_run0 0 0 4 11 (89861023753827) false = box19941_12_gram139_left := by decide +kernel

private def box19941_12_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram139_run0 0 0 4 11 (89861023753827) true).map Grid.toRows)
private def box19941_12_gram139_right : Option (Grid 12) := box19941_12_gram139_rightRows.map Grid.ofRows
private theorem box19941_12_gram139_right_eq : splitChild? row19941Orientation.signs box19941_12_gram139_run0 0 0 4 11 (89861023753827) true = box19941_12_gram139_right := by decide +kernel

private def box19941_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram139_left.bind (run row19941Orientation.signs 32 0x109880949174817380739062605250b18471927197619041612074ba61b460b4b674917487b381b370b371838173b07372536052653264b150b1b671b741b3414031612074ba71bab6a797b475b4a1b461b460b49184b674a67487b381b3b07343b1b34184b064b0))).map Grid.toRows)
private def box19941_12_gram140_run0 : Option (Grid 12) := box19941_12_gram140_run0Rows.map Grid.ofRows
private theorem box19941_12_gram140_run0_eq : (box19941_12_gram139_left.bind (run row19941Orientation.signs 32 0x109880949174817380739062605250b18471927197619041612074ba61b460b4b674917487b381b370b371838173b07372536052653264b150b1b671b741b3414031612074ba71bab6a797b475b4a1b461b460b49184b674a67487b381b3b07343b1b34184b064b0)) = box19941_12_gram140_run0 := by decide +kernel

private def box19941_12_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram140_run0.bind (run row19941Orientation.signs 20 0x109880949174817380739062605250b18471927197619041612074ba61b460b4b674917487b381b3))).map Grid.toRows)
private def box19941_12_gram140_run32 : Option (Grid 12) := box19941_12_gram140_run32Rows.map Grid.ofRows
private theorem box19941_12_gram140_run32_eq : (box19941_12_gram140_run0.bind (run row19941Orientation.signs 20 0x109880949174817380739062605250b18471927197619041612074ba61b460b4b674917487b381b3)) = box19941_12_gram140_run32 := by decide +kernel

private theorem box19941_12_gram140_run : box19941_12_gram139_left.bind (run row19941Orientation.signs 52 0x109880949174817380739062605250b18471927197619041612074ba61b460b4b674917487b381b370b371838173b07372536052653264b150b1b671b741b3414031612074ba71bab6a797b475b4a1b461b460b49184b674a67487b381b3b07343b1b34184b064b0) = box19941_12_gram140_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x109880949174817380739062605250b18471927197619041612074ba61b460b4b674917487b381b370b371838173b07372536052653264b150b1b671b741b3414031612074ba71bab6a797b475b4a1b461b460b49184b674a67487b381b3b07343b1b34184b064b0 box19941_12_gram140_run0_eq (box19941_12_gram140_run32_eq)

def box19941_12_gram140 : Tree 12 := .close 52 0x109880949174817380739062605250b18471927197619041612074ba61b460b4b674917487b381b370b371838173b07372536052653264b150b1b671b741b3414031612074ba71bab6a797b475b4a1b461b460b49184b674a67487b381b3b07343b1b34184b064b0
private theorem box19941_12_gram140_checked : box19941_12_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram139_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram140_run (by decide +kernel)

private def box19941_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram139_right.bind (run row19941Orientation.signs 21 0x61b9b6a761a7a1b471b461b4b974a674917461526532b74164b074bab6a797b49184a674b74184b064b0))).map Grid.toRows)
private def box19941_12_gram141_run0 : Option (Grid 12) := box19941_12_gram141_run0Rows.map Grid.ofRows
private theorem box19941_12_gram141_run0_eq : (box19941_12_gram139_right.bind (run row19941Orientation.signs 21 0x61b9b6a761a7a1b471b461b4b974a674917461526532b74164b074bab6a797b49184a674b74184b064b0)) = box19941_12_gram141_run0 := by decide +kernel

private theorem box19941_12_gram141_run : box19941_12_gram139_right.bind (run row19941Orientation.signs 21 0x61b9b6a761a7a1b471b461b4b974a674917461526532b74164b074bab6a797b49184a674b74184b064b0) = box19941_12_gram141_run0 :=
  box19941_12_gram141_run0_eq

def box19941_12_gram141 : Tree 12 := .close 21 0x61b9b6a761a7a1b471b461b4b974a674917461526532b74164b074bab6a797b49184a674b74184b064b0
private theorem box19941_12_gram141_checked : box19941_12_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram139_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram141_run (by decide +kernel)

def box19941_12_gram139 : Tree 12 := .split 21 0xb6a7a674847164b06320b6a78173605250b1a67487b3b073b3417081435174ba87b381b354b1b731b031 4 11 (89861023753827) box19941_12_gram140 box19941_12_gram141
private theorem box19941_12_gram139_checked : box19941_12_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram137_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram139_run box19941_12_gram139_left_eq box19941_12_gram139_right_eq box19941_12_gram140_checked box19941_12_gram141_checked

def box19941_12_gram137 : Tree 12 := .split 24 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab741 1 11 (89861023753827) box19941_12_gram138 box19941_12_gram139
private theorem box19941_12_gram137_checked : box19941_12_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram135_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram137_run box19941_12_gram137_left_eq box19941_12_gram137_right_eq box19941_12_gram138_checked box19941_12_gram139_checked

def box19941_12_gram135 : Tree 12 := .split 11 0x74bab74174bab74174bab74174bab74174bab74174ba 3 11 (-148995725131065) box19941_12_gram136 box19941_12_gram137
theorem box19941_12_gram135_checked : box19941_12_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram109_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram135_run box19941_12_gram135_left_eq box19941_12_gram135_right_eq box19941_12_gram136_checked box19941_12_gram137_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
