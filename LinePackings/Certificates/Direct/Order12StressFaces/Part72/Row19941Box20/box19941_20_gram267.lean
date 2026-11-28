module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

/-! # Gram checks for row 19941 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_20_gram267_run : box19941_20_gram179_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram179_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram179_right

private def box19941_20_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram179_right 0 0 3 11 (-70221029188515) false).map Grid.toRows)
private def box19941_20_gram267_left : Option (Grid 12) := box19941_20_gram267_leftRows.map Grid.ofRows
private theorem box19941_20_gram267_left_eq : splitChild? row19941Orientation.signs box19941_20_gram179_right 0 0 3 11 (-70221029188515) false = box19941_20_gram267_left := by decide +kernel

private def box19941_20_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram179_right 0 0 3 11 (-70221029188515) true).map Grid.toRows)
private def box19941_20_gram267_right : Option (Grid 12) := box19941_20_gram267_rightRows.map Grid.ofRows
private theorem box19941_20_gram267_right_eq : splitChild? row19941Orientation.signs box19941_20_gram179_right 0 0 3 11 (-70221029188515) true = box19941_20_gram267_right := by decide +kernel

private theorem box19941_20_gram268_run : box19941_20_gram267_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram267_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram267_left

private def box19941_20_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram267_left 0 0 4 11 (161851649837042) false).map Grid.toRows)
private def box19941_20_gram268_left : Option (Grid 12) := box19941_20_gram268_leftRows.map Grid.ofRows
private theorem box19941_20_gram268_left_eq : splitChild? row19941Orientation.signs box19941_20_gram267_left 0 0 4 11 (161851649837042) false = box19941_20_gram268_left := by decide +kernel

private def box19941_20_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram267_left 0 0 4 11 (161851649837042) true).map Grid.toRows)
private def box19941_20_gram268_right : Option (Grid 12) := box19941_20_gram268_rightRows.map Grid.ofRows
private theorem box19941_20_gram268_right_eq : splitChild? row19941Orientation.signs box19941_20_gram267_left 0 0 4 11 (161851649837042) true = box19941_20_gram268_right := by decide +kernel

private theorem box19941_20_gram269_run : box19941_20_gram268_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram268_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram268_left

private def box19941_20_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram268_left 0 0 1 11 (70221029188514) false).map Grid.toRows)
private def box19941_20_gram269_left : Option (Grid 12) := box19941_20_gram269_leftRows.map Grid.ofRows
private theorem box19941_20_gram269_left_eq : splitChild? row19941Orientation.signs box19941_20_gram268_left 0 0 1 11 (70221029188514) false = box19941_20_gram269_left := by decide +kernel

private def box19941_20_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram268_left 0 0 1 11 (70221029188514) true).map Grid.toRows)
private def box19941_20_gram269_right : Option (Grid 12) := box19941_20_gram269_rightRows.map Grid.ofRows
private theorem box19941_20_gram269_right_eq : splitChild? row19941Orientation.signs box19941_20_gram268_left 0 0 1 11 (70221029188514) true = box19941_20_gram269_right := by decide +kernel

private theorem box19941_20_gram270_run : box19941_20_gram269_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram269_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram269_left

private def box19941_20_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram269_left 0 0 1 11 (47313374026382) false).map Grid.toRows)
private def box19941_20_gram270_left : Option (Grid 12) := box19941_20_gram270_leftRows.map Grid.ofRows
private theorem box19941_20_gram270_left_eq : splitChild? row19941Orientation.signs box19941_20_gram269_left 0 0 1 11 (47313374026382) false = box19941_20_gram270_left := by decide +kernel

private def box19941_20_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram269_left 0 0 1 11 (47313374026382) true).map Grid.toRows)
private def box19941_20_gram270_right : Option (Grid 12) := box19941_20_gram270_rightRows.map Grid.ofRows
private theorem box19941_20_gram270_right_eq : splitChild? row19941Orientation.signs box19941_20_gram269_left 0 0 1 11 (47313374026382) true = box19941_20_gram270_right := by decide +kernel

private def box19941_20_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram270_left.bind (run row19941Orientation.signs 18 0xb253b052324065205310431042b5b2535041432143b0b21040b1b03142b5b05254b1b231))).map Grid.toRows)
private def box19941_20_gram271_run0 : Option (Grid 12) := box19941_20_gram271_run0Rows.map Grid.ofRows
private theorem box19941_20_gram271_run0_eq : (box19941_20_gram270_left.bind (run row19941Orientation.signs 18 0xb253b052324065205310431042b5b2535041432143b0b21040b1b03142b5b05254b1b231)) = box19941_20_gram271_run0 := by decide +kernel

private theorem box19941_20_gram271_run : box19941_20_gram270_left.bind (run row19941Orientation.signs 18 0xb253b052324065205310431042b5b2535041432143b0b21040b1b03142b5b05254b1b231) = box19941_20_gram271_run0 :=
  box19941_20_gram271_run0_eq

private def box19941_20_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram271_run0 0 0 4 11 (138943994674910) false).map Grid.toRows)
private def box19941_20_gram271_left : Option (Grid 12) := box19941_20_gram271_leftRows.map Grid.ofRows
private theorem box19941_20_gram271_left_eq : splitChild? row19941Orientation.signs box19941_20_gram271_run0 0 0 4 11 (138943994674910) false = box19941_20_gram271_left := by decide +kernel

private def box19941_20_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram271_run0 0 0 4 11 (138943994674910) true).map Grid.toRows)
private def box19941_20_gram271_right : Option (Grid 12) := box19941_20_gram271_rightRows.map Grid.ofRows
private theorem box19941_20_gram271_right_eq : splitChild? row19941Orientation.signs box19941_20_gram271_run0 0 0 4 11 (138943994674910) true = box19941_20_gram271_right := by decide +kernel

private def box19941_20_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram271_left.bind (run row19941Orientation.signs 12 0xb4535362653243b13240b31042b554b3b253b05243b1b310))).map Grid.toRows)
private def box19941_20_gram272_run0 : Option (Grid 12) := box19941_20_gram272_run0Rows.map Grid.ofRows
private theorem box19941_20_gram272_run0_eq : (box19941_20_gram271_left.bind (run row19941Orientation.signs 12 0xb4535362653243b13240b31042b554b3b253b05243b1b310)) = box19941_20_gram272_run0 := by decide +kernel

private theorem box19941_20_gram272_run : box19941_20_gram271_left.bind (run row19941Orientation.signs 12 0xb4535362653243b13240b31042b554b3b253b05243b1b310) = box19941_20_gram272_run0 :=
  box19941_20_gram272_run0_eq

def box19941_20_gram272 : Tree 12 := .close 12 0xb4535362653243b13240b31042b554b3b253b05243b1b310
private theorem box19941_20_gram272_checked : box19941_20_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram271_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram272_run (by decide +kernel)

private def box19941_20_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram271_right.bind (run row19941Orientation.signs 8 0x4031431043b554b354b143b140b1b310))).map Grid.toRows)
private def box19941_20_gram273_run0 : Option (Grid 12) := box19941_20_gram273_run0Rows.map Grid.ofRows
private theorem box19941_20_gram273_run0_eq : (box19941_20_gram271_right.bind (run row19941Orientation.signs 8 0x4031431043b554b354b143b140b1b310)) = box19941_20_gram273_run0 := by decide +kernel

private theorem box19941_20_gram273_run : box19941_20_gram271_right.bind (run row19941Orientation.signs 8 0x4031431043b554b354b143b140b1b310) = box19941_20_gram273_run0 :=
  box19941_20_gram273_run0_eq

def box19941_20_gram273 : Tree 12 := .close 8 0x4031431043b554b354b143b140b1b310
private theorem box19941_20_gram273_checked : box19941_20_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram271_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram273_run (by decide +kernel)

def box19941_20_gram271 : Tree 12 := .split 18 0xb253b052324065205310431042b5b2535041432143b0b21040b1b03142b5b05254b1b231 4 11 (138943994674910) box19941_20_gram272 box19941_20_gram273
private theorem box19941_20_gram271_checked : box19941_20_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram270_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram271_run box19941_20_gram271_left_eq box19941_20_gram271_right_eq box19941_20_gram272_checked box19941_20_gram273_checked

private def box19941_20_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram270_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_20_gram274_run0 : Option (Grid 12) := box19941_20_gram274_run0Rows.map Grid.ofRows
private theorem box19941_20_gram274_run0_eq : (box19941_20_gram270_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_20_gram274_run0 := by decide +kernel

private theorem box19941_20_gram274_run : box19941_20_gram270_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_20_gram274_run0 :=
  box19941_20_gram274_run0_eq

private def box19941_20_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram274_run0 0 0 3 11 (-93128684350647) false).map Grid.toRows)
private def box19941_20_gram274_left : Option (Grid 12) := box19941_20_gram274_leftRows.map Grid.ofRows
private theorem box19941_20_gram274_left_eq : splitChild? row19941Orientation.signs box19941_20_gram274_run0 0 0 3 11 (-93128684350647) false = box19941_20_gram274_left := by decide +kernel

private def box19941_20_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram274_run0 0 0 3 11 (-93128684350647) true).map Grid.toRows)
private def box19941_20_gram274_right : Option (Grid 12) := box19941_20_gram274_rightRows.map Grid.ofRows
private theorem box19941_20_gram274_right_eq : splitChild? row19941Orientation.signs box19941_20_gram274_run0 0 0 3 11 (-93128684350647) true = box19941_20_gram274_right := by decide +kernel

private def box19941_20_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram274_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_20_gram275_run0 : Option (Grid 12) := box19941_20_gram275_run0Rows.map Grid.ofRows
private theorem box19941_20_gram275_run0_eq : (box19941_20_gram274_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_20_gram275_run0 := by decide +kernel

private theorem box19941_20_gram275_run : box19941_20_gram274_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_20_gram275_run0 :=
  box19941_20_gram275_run0_eq

private def box19941_20_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram275_run0 0 0 4 11 (138943994674910) false).map Grid.toRows)
private def box19941_20_gram275_left : Option (Grid 12) := box19941_20_gram275_leftRows.map Grid.ofRows
private theorem box19941_20_gram275_left_eq : splitChild? row19941Orientation.signs box19941_20_gram275_run0 0 0 4 11 (138943994674910) false = box19941_20_gram275_left := by decide +kernel

private def box19941_20_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram275_run0 0 0 4 11 (138943994674910) true).map Grid.toRows)
private def box19941_20_gram275_right : Option (Grid 12) := box19941_20_gram275_rightRows.map Grid.ofRows
private theorem box19941_20_gram275_right_eq : splitChild? row19941Orientation.signs box19941_20_gram275_run0 0 0 4 11 (138943994674910) true = box19941_20_gram275_right := by decide +kernel

private def box19941_20_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram275_left.bind (run row19941Orientation.signs 8 0x71b575b475a4a5b174b1b7a1a1b454b1))).map Grid.toRows)
private def box19941_20_gram276_run0 : Option (Grid 12) := box19941_20_gram276_run0Rows.map Grid.ofRows
private theorem box19941_20_gram276_run0_eq : (box19941_20_gram275_left.bind (run row19941Orientation.signs 8 0x71b575b475a4a5b174b1b7a1a1b454b1)) = box19941_20_gram276_run0 := by decide +kernel

private theorem box19941_20_gram276_run : box19941_20_gram275_left.bind (run row19941Orientation.signs 8 0x71b575b475a4a5b174b1b7a1a1b454b1) = box19941_20_gram276_run0 :=
  box19941_20_gram276_run0_eq

def box19941_20_gram276 : Tree 12 := .close 8 0x71b575b475a4a5b174b1b7a1a1b454b1
private theorem box19941_20_gram276_checked : box19941_20_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram275_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram276_run (by decide +kernel)

private def box19941_20_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram275_right.bind (run row19941Orientation.signs 9 0x807487b370b3b07370b1b7a174baa1b484b0))).map Grid.toRows)
private def box19941_20_gram277_run0 : Option (Grid 12) := box19941_20_gram277_run0Rows.map Grid.ofRows
private theorem box19941_20_gram277_run0_eq : (box19941_20_gram275_right.bind (run row19941Orientation.signs 9 0x807487b370b3b07370b1b7a174baa1b484b0)) = box19941_20_gram277_run0 := by decide +kernel

private theorem box19941_20_gram277_run : box19941_20_gram275_right.bind (run row19941Orientation.signs 9 0x807487b370b3b07370b1b7a174baa1b484b0) = box19941_20_gram277_run0 :=
  box19941_20_gram277_run0_eq

def box19941_20_gram277 : Tree 12 := .close 9 0x807487b370b3b07370b1b7a174baa1b484b0
private theorem box19941_20_gram277_checked : box19941_20_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram275_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram277_run (by decide +kernel)

def box19941_20_gram275 : Tree 12 := .split 2 0x74bab731 4 11 (138943994674910) box19941_20_gram276 box19941_20_gram277
private theorem box19941_20_gram275_checked : box19941_20_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram274_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram275_run box19941_20_gram275_left_eq box19941_20_gram275_right_eq box19941_20_gram276_checked box19941_20_gram277_checked

private def box19941_20_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram274_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_20_gram278_run0 : Option (Grid 12) := box19941_20_gram278_run0Rows.map Grid.ofRows
private theorem box19941_20_gram278_run0_eq : (box19941_20_gram274_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_20_gram278_run0 := by decide +kernel

private theorem box19941_20_gram278_run : box19941_20_gram274_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_20_gram278_run0 :=
  box19941_20_gram278_run0_eq

def box19941_20_gram278 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_20_gram278_checked : box19941_20_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram274_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram278_run (by decide +kernel)

def box19941_20_gram274 : Tree 12 := .split 1 0xb051 3 11 (-93128684350647) box19941_20_gram275 box19941_20_gram278
private theorem box19941_20_gram274_checked : box19941_20_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram270_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram274_run box19941_20_gram274_left_eq box19941_20_gram274_right_eq box19941_20_gram275_checked box19941_20_gram278_checked

def box19941_20_gram270 : Tree 12 := .split 0 0x0 1 11 (47313374026382) box19941_20_gram271 box19941_20_gram274
private theorem box19941_20_gram270_checked : box19941_20_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram269_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram270_run box19941_20_gram270_left_eq box19941_20_gram270_right_eq box19941_20_gram271_checked box19941_20_gram274_checked

private theorem box19941_20_gram279_run : box19941_20_gram269_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram269_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram269_right

private def box19941_20_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram269_right 0 0 1 11 (93128684350646) false).map Grid.toRows)
private def box19941_20_gram279_left : Option (Grid 12) := box19941_20_gram279_leftRows.map Grid.ofRows
private theorem box19941_20_gram279_left_eq : splitChild? row19941Orientation.signs box19941_20_gram269_right 0 0 1 11 (93128684350646) false = box19941_20_gram279_left := by decide +kernel

private def box19941_20_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram269_right 0 0 1 11 (93128684350646) true).map Grid.toRows)
private def box19941_20_gram279_right : Option (Grid 12) := box19941_20_gram279_rightRows.map Grid.ofRows
private theorem box19941_20_gram279_right_eq : splitChild? row19941Orientation.signs box19941_20_gram269_right 0 0 1 11 (93128684350646) true = box19941_20_gram279_right := by decide +kernel

private def box19941_20_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram279_left.bind (run row19941Orientation.signs 2 0xa1b4b251))).map Grid.toRows)
private def box19941_20_gram280_run0 : Option (Grid 12) := box19941_20_gram280_run0Rows.map Grid.ofRows
private theorem box19941_20_gram280_run0_eq : (box19941_20_gram279_left.bind (run row19941Orientation.signs 2 0xa1b4b251)) = box19941_20_gram280_run0 := by decide +kernel

private theorem box19941_20_gram280_run : box19941_20_gram279_left.bind (run row19941Orientation.signs 2 0xa1b4b251) = box19941_20_gram280_run0 :=
  box19941_20_gram280_run0_eq

private def box19941_20_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram280_run0 0 0 3 11 (-93128684350647) false).map Grid.toRows)
private def box19941_20_gram280_left : Option (Grid 12) := box19941_20_gram280_leftRows.map Grid.ofRows
private theorem box19941_20_gram280_left_eq : splitChild? row19941Orientation.signs box19941_20_gram280_run0 0 0 3 11 (-93128684350647) false = box19941_20_gram280_left := by decide +kernel

private def box19941_20_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram280_run0 0 0 3 11 (-93128684350647) true).map Grid.toRows)
private def box19941_20_gram280_right : Option (Grid 12) := box19941_20_gram280_rightRows.map Grid.ofRows
private theorem box19941_20_gram280_right_eq : splitChild? row19941Orientation.signs box19941_20_gram280_run0 0 0 3 11 (-93128684350647) true = box19941_20_gram280_right := by decide +kernel

private def box19941_20_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram280_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_20_gram281_run0 : Option (Grid 12) := box19941_20_gram281_run0Rows.map Grid.ofRows
private theorem box19941_20_gram281_run0_eq : (box19941_20_gram280_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731)) = box19941_20_gram281_run0 := by decide +kernel

private theorem box19941_20_gram281_run : box19941_20_gram280_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731) = box19941_20_gram281_run0 :=
  box19941_20_gram281_run0_eq

def box19941_20_gram281 : Tree 12 := .close 6 0xb7a474b1b7a1b74174bab731
private theorem box19941_20_gram281_checked : box19941_20_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram280_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram281_run (by decide +kernel)

private def box19941_20_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram280_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1))).map Grid.toRows)
private def box19941_20_gram282_run0 : Option (Grid 12) := box19941_20_gram282_run0Rows.map Grid.ofRows
private theorem box19941_20_gram282_run0_eq : (box19941_20_gram280_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1)) = box19941_20_gram282_run0 := by decide +kernel

private theorem box19941_20_gram282_run : box19941_20_gram280_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1) = box19941_20_gram282_run0 :=
  box19941_20_gram282_run0_eq

def box19941_20_gram282 : Tree 12 := .close 5 0x312021b3b253215353b1
private theorem box19941_20_gram282_checked : box19941_20_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram280_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram282_run (by decide +kernel)

def box19941_20_gram280 : Tree 12 := .split 2 0xa1b4b251 3 11 (-93128684350647) box19941_20_gram281 box19941_20_gram282
private theorem box19941_20_gram280_checked : box19941_20_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram279_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram280_run box19941_20_gram280_left_eq box19941_20_gram280_right_eq box19941_20_gram281_checked box19941_20_gram282_checked

private def box19941_20_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram279_right.bind (run row19941Orientation.signs 32 0x61b9b6a761a7a1b4b7a4b974917461526532a6b1b69163919731612074ba61b993b8b6a7b4a7b7a46194b974a674a17491746032b74174bab4a764a7637597b4b7a471a4b741754174bab74174bab74174baa1b454b1b731))).map Grid.toRows)
private def box19941_20_gram283_run0 : Option (Grid 12) := box19941_20_gram283_run0Rows.map Grid.ofRows
private theorem box19941_20_gram283_run0_eq : (box19941_20_gram279_right.bind (run row19941Orientation.signs 32 0x61b9b6a761a7a1b4b7a4b974917461526532a6b1b69163919731612074ba61b993b8b6a7b4a7b7a46194b974a674a17491746032b74174bab4a764a7637597b4b7a471a4b741754174bab74174bab74174baa1b454b1b731)) = box19941_20_gram283_run0 := by decide +kernel

private def box19941_20_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram283_run0.bind (run row19941Orientation.signs 12 0x61b9b6a761a7a1b4b7a4b974917461526532a6b1b6916391))).map Grid.toRows)
private def box19941_20_gram283_run32 : Option (Grid 12) := box19941_20_gram283_run32Rows.map Grid.ofRows
private theorem box19941_20_gram283_run32_eq : (box19941_20_gram283_run0.bind (run row19941Orientation.signs 12 0x61b9b6a761a7a1b4b7a4b974917461526532a6b1b6916391)) = box19941_20_gram283_run32 := by decide +kernel

private theorem box19941_20_gram283_run : box19941_20_gram279_right.bind (run row19941Orientation.signs 44 0x61b9b6a761a7a1b4b7a4b974917461526532a6b1b69163919731612074ba61b993b8b6a7b4a7b7a46194b974a674a17491746032b74174bab4a764a7637597b4b7a471a4b741754174bab74174bab74174baa1b454b1b731) = box19941_20_gram283_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x61b9b6a761a7a1b4b7a4b974917461526532a6b1b69163919731612074ba61b993b8b6a7b4a7b7a46194b974a674a17491746032b74174bab4a764a7637597b4b7a471a4b741754174bab74174bab74174baa1b454b1b731 box19941_20_gram283_run0_eq (box19941_20_gram283_run32_eq)

def box19941_20_gram283 : Tree 12 := .close 44 0x61b9b6a761a7a1b4b7a4b974917461526532a6b1b69163919731612074ba61b993b8b6a7b4a7b7a46194b974a674a17491746032b74174bab4a764a7637597b4b7a471a4b741754174bab74174bab74174baa1b454b1b731
private theorem box19941_20_gram283_checked : box19941_20_gram283.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram279_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram283_run (by decide +kernel)

def box19941_20_gram279 : Tree 12 := .split 0 0x0 1 11 (93128684350646) box19941_20_gram280 box19941_20_gram283
private theorem box19941_20_gram279_checked : box19941_20_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram269_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram279_run box19941_20_gram279_left_eq box19941_20_gram279_right_eq box19941_20_gram280_checked box19941_20_gram283_checked

def box19941_20_gram269 : Tree 12 := .split 0 0x0 1 11 (70221029188514) box19941_20_gram270 box19941_20_gram279
private theorem box19941_20_gram269_checked : box19941_20_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram268_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram269_run box19941_20_gram269_left_eq box19941_20_gram269_right_eq box19941_20_gram270_checked box19941_20_gram279_checked

private def box19941_20_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram268_right.bind (run row19941Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box19941_20_gram284_run0 : Option (Grid 12) := box19941_20_gram284_run0Rows.map Grid.ofRows
private theorem box19941_20_gram284_run0_eq : (box19941_20_gram268_right.bind (run row19941Orientation.signs 1 0xb1a4)) = box19941_20_gram284_run0 := by decide +kernel

private theorem box19941_20_gram284_run : box19941_20_gram268_right.bind (run row19941Orientation.signs 1 0xb1a4) = box19941_20_gram284_run0 :=
  box19941_20_gram284_run0_eq

private def box19941_20_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram284_run0 0 0 1 11 (73301897237322) false).map Grid.toRows)
private def box19941_20_gram284_left : Option (Grid 12) := box19941_20_gram284_leftRows.map Grid.ofRows
private theorem box19941_20_gram284_left_eq : splitChild? row19941Orientation.signs box19941_20_gram284_run0 0 0 1 11 (73301897237322) false = box19941_20_gram284_left := by decide +kernel

private def box19941_20_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram284_run0 0 0 1 11 (73301897237322) true).map Grid.toRows)
private def box19941_20_gram284_right : Option (Grid 12) := box19941_20_gram284_rightRows.map Grid.ofRows
private theorem box19941_20_gram284_right_eq : splitChild? row19941Orientation.signs box19941_20_gram284_run0 0 0 1 11 (73301897237322) true = box19941_20_gram284_right := by decide +kernel

private theorem box19941_20_gram285_run : box19941_20_gram284_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram284_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram284_left

private def box19941_20_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram284_left 0 0 4 11 (184759304999174) false).map Grid.toRows)
private def box19941_20_gram285_left : Option (Grid 12) := box19941_20_gram285_leftRows.map Grid.ofRows
private theorem box19941_20_gram285_left_eq : splitChild? row19941Orientation.signs box19941_20_gram284_left 0 0 4 11 (184759304999174) false = box19941_20_gram285_left := by decide +kernel

private def box19941_20_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram284_left 0 0 4 11 (184759304999174) true).map Grid.toRows)
private def box19941_20_gram285_right : Option (Grid 12) := box19941_20_gram285_rightRows.map Grid.ofRows
private theorem box19941_20_gram285_right_eq : splitChild? row19941Orientation.signs box19941_20_gram284_left 0 0 4 11 (184759304999174) true = box19941_20_gram285_right := by decide +kernel

private def box19941_20_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram285_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_20_gram286_run0 : Option (Grid 12) := box19941_20_gram286_run0Rows.map Grid.ofRows
private theorem box19941_20_gram286_run0_eq : (box19941_20_gram285_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_20_gram286_run0 := by decide +kernel

private theorem box19941_20_gram286_run : box19941_20_gram285_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_20_gram286_run0 :=
  box19941_20_gram286_run0_eq

private def box19941_20_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram286_run0 0 0 3 11 (-93128684350647) false).map Grid.toRows)
private def box19941_20_gram286_left : Option (Grid 12) := box19941_20_gram286_leftRows.map Grid.ofRows
private theorem box19941_20_gram286_left_eq : splitChild? row19941Orientation.signs box19941_20_gram286_run0 0 0 3 11 (-93128684350647) false = box19941_20_gram286_left := by decide +kernel

private def box19941_20_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram286_run0 0 0 3 11 (-93128684350647) true).map Grid.toRows)
private def box19941_20_gram286_right : Option (Grid 12) := box19941_20_gram286_rightRows.map Grid.ofRows
private theorem box19941_20_gram286_right_eq : splitChild? row19941Orientation.signs box19941_20_gram286_run0 0 0 3 11 (-93128684350647) true = box19941_20_gram286_right := by decide +kernel

private theorem box19941_20_gram287_run : box19941_20_gram286_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram286_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram286_left

private def box19941_20_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram286_left 0 0 1 11 (51934676099594) false).map Grid.toRows)
private def box19941_20_gram287_left : Option (Grid 12) := box19941_20_gram287_leftRows.map Grid.ofRows
private theorem box19941_20_gram287_left_eq : splitChild? row19941Orientation.signs box19941_20_gram286_left 0 0 1 11 (51934676099594) false = box19941_20_gram287_left := by decide +kernel

private def box19941_20_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram286_left 0 0 1 11 (51934676099594) true).map Grid.toRows)
private def box19941_20_gram287_right : Option (Grid 12) := box19941_20_gram287_rightRows.map Grid.ofRows
private theorem box19941_20_gram287_right_eq : splitChild? row19941Orientation.signs box19941_20_gram286_left 0 0 1 11 (51934676099594) true = box19941_20_gram287_right := by decide +kernel

private def box19941_20_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram287_left.bind (run row19941Orientation.signs 6 0x73b0b73070b1b7a1b041b031))).map Grid.toRows)
private def box19941_20_gram288_run0 : Option (Grid 12) := box19941_20_gram288_run0Rows.map Grid.ofRows
private theorem box19941_20_gram288_run0_eq : (box19941_20_gram287_left.bind (run row19941Orientation.signs 6 0x73b0b73070b1b7a1b041b031)) = box19941_20_gram288_run0 := by decide +kernel

private theorem box19941_20_gram288_run : box19941_20_gram287_left.bind (run row19941Orientation.signs 6 0x73b0b73070b1b7a1b041b031) = box19941_20_gram288_run0 :=
  box19941_20_gram288_run0_eq

def box19941_20_gram288 : Tree 12 := .close 6 0x73b0b73070b1b7a1b041b031
private theorem box19941_20_gram288_checked : box19941_20_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram287_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram288_run (by decide +kernel)

private def box19941_20_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram287_right.bind (run row19941Orientation.signs 9 0x807487b370b3b7a174ba84b9a1b4b051b731))).map Grid.toRows)
private def box19941_20_gram289_run0 : Option (Grid 12) := box19941_20_gram289_run0Rows.map Grid.ofRows
private theorem box19941_20_gram289_run0_eq : (box19941_20_gram287_right.bind (run row19941Orientation.signs 9 0x807487b370b3b7a174ba84b9a1b4b051b731)) = box19941_20_gram289_run0 := by decide +kernel

private theorem box19941_20_gram289_run : box19941_20_gram287_right.bind (run row19941Orientation.signs 9 0x807487b370b3b7a174ba84b9a1b4b051b731) = box19941_20_gram289_run0 :=
  box19941_20_gram289_run0_eq

def box19941_20_gram289 : Tree 12 := .close 9 0x807487b370b3b7a174ba84b9a1b4b051b731
private theorem box19941_20_gram289_checked : box19941_20_gram289.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram287_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram289_run (by decide +kernel)

def box19941_20_gram287 : Tree 12 := .split 0 0x0 1 11 (51934676099594) box19941_20_gram288 box19941_20_gram289
private theorem box19941_20_gram287_checked : box19941_20_gram287.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram286_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram287_run box19941_20_gram287_left_eq box19941_20_gram287_right_eq box19941_20_gram288_checked box19941_20_gram289_checked

private def box19941_20_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram286_right.bind (run row19941Orientation.signs 3 0x52b3b253b231))).map Grid.toRows)
private def box19941_20_gram290_run0 : Option (Grid 12) := box19941_20_gram290_run0Rows.map Grid.ofRows
private theorem box19941_20_gram290_run0_eq : (box19941_20_gram286_right.bind (run row19941Orientation.signs 3 0x52b3b253b231)) = box19941_20_gram290_run0 := by decide +kernel

private theorem box19941_20_gram290_run : box19941_20_gram286_right.bind (run row19941Orientation.signs 3 0x52b3b253b231) = box19941_20_gram290_run0 :=
  box19941_20_gram290_run0_eq

def box19941_20_gram290 : Tree 12 := .close 3 0x52b3b253b231
private theorem box19941_20_gram290_checked : box19941_20_gram290.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram286_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram290_run (by decide +kernel)

def box19941_20_gram286 : Tree 12 := .split 1 0xa1b4 3 11 (-93128684350647) box19941_20_gram287 box19941_20_gram290
private theorem box19941_20_gram286_checked : box19941_20_gram286.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram285_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram286_run box19941_20_gram286_left_eq box19941_20_gram286_right_eq box19941_20_gram287_checked box19941_20_gram290_checked

private def box19941_20_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram285_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_20_gram291_run0 : Option (Grid 12) := box19941_20_gram291_run0Rows.map Grid.ofRows
private theorem box19941_20_gram291_run0_eq : (box19941_20_gram285_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_20_gram291_run0 := by decide +kernel

private theorem box19941_20_gram291_run : box19941_20_gram285_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_20_gram291_run0 :=
  box19941_20_gram291_run0_eq

def box19941_20_gram291 : Tree 12 := .close 1 0xb084
private theorem box19941_20_gram291_checked : box19941_20_gram291.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram285_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram291_run (by decide +kernel)

def box19941_20_gram285 : Tree 12 := .split 0 0x0 4 11 (184759304999174) box19941_20_gram286 box19941_20_gram291
private theorem box19941_20_gram285_checked : box19941_20_gram285.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram284_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram285_run box19941_20_gram285_left_eq box19941_20_gram285_right_eq box19941_20_gram286_checked box19941_20_gram291_checked

private theorem box19941_20_gram292_run : box19941_20_gram284_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram284_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram284_right

private def box19941_20_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram284_right 0 0 4 11 (184759304999174) false).map Grid.toRows)
private def box19941_20_gram292_left : Option (Grid 12) := box19941_20_gram292_leftRows.map Grid.ofRows
private theorem box19941_20_gram292_left_eq : splitChild? row19941Orientation.signs box19941_20_gram284_right 0 0 4 11 (184759304999174) false = box19941_20_gram292_left := by decide +kernel

private def box19941_20_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram284_right 0 0 4 11 (184759304999174) true).map Grid.toRows)
private def box19941_20_gram292_right : Option (Grid 12) := box19941_20_gram292_rightRows.map Grid.ofRows
private theorem box19941_20_gram292_right_eq : splitChild? row19941Orientation.signs box19941_20_gram284_right 0 0 4 11 (184759304999174) true = box19941_20_gram292_right := by decide +kernel

private def box19941_20_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram292_left.bind (run row19941Orientation.signs 2 0xa1b491b4))).map Grid.toRows)
private def box19941_20_gram293_run0 : Option (Grid 12) := box19941_20_gram293_run0Rows.map Grid.ofRows
private theorem box19941_20_gram293_run0_eq : (box19941_20_gram292_left.bind (run row19941Orientation.signs 2 0xa1b491b4)) = box19941_20_gram293_run0 := by decide +kernel

private theorem box19941_20_gram293_run : box19941_20_gram292_left.bind (run row19941Orientation.signs 2 0xa1b491b4) = box19941_20_gram293_run0 :=
  box19941_20_gram293_run0_eq

private def box19941_20_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram293_run0 0 0 3 11 (-93128684350647) false).map Grid.toRows)
private def box19941_20_gram293_left : Option (Grid 12) := box19941_20_gram293_leftRows.map Grid.ofRows
private theorem box19941_20_gram293_left_eq : splitChild? row19941Orientation.signs box19941_20_gram293_run0 0 0 3 11 (-93128684350647) false = box19941_20_gram293_left := by decide +kernel

private def box19941_20_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram293_run0 0 0 3 11 (-93128684350647) true).map Grid.toRows)
private def box19941_20_gram293_right : Option (Grid 12) := box19941_20_gram293_rightRows.map Grid.ofRows
private theorem box19941_20_gram293_right_eq : splitChild? row19941Orientation.signs box19941_20_gram293_run0 0 0 3 11 (-93128684350647) true = box19941_20_gram293_right := by decide +kernel

private def box19941_20_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram293_left.bind (run row19941Orientation.signs 6 0xb974b7a1b741974174bab731))).map Grid.toRows)
private def box19941_20_gram294_run0 : Option (Grid 12) := box19941_20_gram294_run0Rows.map Grid.ofRows
private theorem box19941_20_gram294_run0_eq : (box19941_20_gram293_left.bind (run row19941Orientation.signs 6 0xb974b7a1b741974174bab731)) = box19941_20_gram294_run0 := by decide +kernel

private theorem box19941_20_gram294_run : box19941_20_gram293_left.bind (run row19941Orientation.signs 6 0xb974b7a1b741974174bab731) = box19941_20_gram294_run0 :=
  box19941_20_gram294_run0_eq

def box19941_20_gram294 : Tree 12 := .close 6 0xb974b7a1b741974174bab731
private theorem box19941_20_gram294_checked : box19941_20_gram294.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram293_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram294_run (by decide +kernel)

private theorem box19941_20_gram295_run : box19941_20_gram293_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram293_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram293_right

private def box19941_20_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram293_right 0 0 1 11 (94669118375050) false).map Grid.toRows)
private def box19941_20_gram295_left : Option (Grid 12) := box19941_20_gram295_leftRows.map Grid.ofRows
private theorem box19941_20_gram295_left_eq : splitChild? row19941Orientation.signs box19941_20_gram293_right 0 0 1 11 (94669118375050) false = box19941_20_gram295_left := by decide +kernel

private def box19941_20_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram293_right 0 0 1 11 (94669118375050) true).map Grid.toRows)
private def box19941_20_gram295_right : Option (Grid 12) := box19941_20_gram295_rightRows.map Grid.ofRows
private theorem box19941_20_gram295_right_eq : splitChild? row19941Orientation.signs box19941_20_gram293_right 0 0 1 11 (94669118375050) true = box19941_20_gram295_right := by decide +kernel

private def box19941_20_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram295_left.bind (run row19941Orientation.signs 6 0x312021b3b253215353b1b251))).map Grid.toRows)
private def box19941_20_gram296_run0 : Option (Grid 12) := box19941_20_gram296_run0Rows.map Grid.ofRows
private theorem box19941_20_gram296_run0_eq : (box19941_20_gram295_left.bind (run row19941Orientation.signs 6 0x312021b3b253215353b1b251)) = box19941_20_gram296_run0 := by decide +kernel

private theorem box19941_20_gram296_run : box19941_20_gram295_left.bind (run row19941Orientation.signs 6 0x312021b3b253215353b1b251) = box19941_20_gram296_run0 :=
  box19941_20_gram296_run0_eq

def box19941_20_gram296 : Tree 12 := .close 6 0x312021b3b253215353b1b251
private theorem box19941_20_gram296_checked : box19941_20_gram296.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram295_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram296_run (by decide +kernel)

private def box19941_20_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram295_right.bind (run row19941Orientation.signs 10 0xba97a97697b4b7a4b974b7a1b74174baa1b4b731))).map Grid.toRows)
private def box19941_20_gram297_run0 : Option (Grid 12) := box19941_20_gram297_run0Rows.map Grid.ofRows
private theorem box19941_20_gram297_run0_eq : (box19941_20_gram295_right.bind (run row19941Orientation.signs 10 0xba97a97697b4b7a4b974b7a1b74174baa1b4b731)) = box19941_20_gram297_run0 := by decide +kernel

private theorem box19941_20_gram297_run : box19941_20_gram295_right.bind (run row19941Orientation.signs 10 0xba97a97697b4b7a4b974b7a1b74174baa1b4b731) = box19941_20_gram297_run0 :=
  box19941_20_gram297_run0_eq

def box19941_20_gram297 : Tree 12 := .close 10 0xba97a97697b4b7a4b974b7a1b74174baa1b4b731
private theorem box19941_20_gram297_checked : box19941_20_gram297.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram295_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram297_run (by decide +kernel)

def box19941_20_gram295 : Tree 12 := .split 0 0x0 1 11 (94669118375050) box19941_20_gram296 box19941_20_gram297
private theorem box19941_20_gram295_checked : box19941_20_gram295.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram293_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram295_run box19941_20_gram295_left_eq box19941_20_gram295_right_eq box19941_20_gram296_checked box19941_20_gram297_checked

def box19941_20_gram293 : Tree 12 := .split 2 0xa1b491b4 3 11 (-93128684350647) box19941_20_gram294 box19941_20_gram295
private theorem box19941_20_gram293_checked : box19941_20_gram293.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram292_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram293_run box19941_20_gram293_left_eq box19941_20_gram293_right_eq box19941_20_gram294_checked box19941_20_gram295_checked

private def box19941_20_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram292_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_20_gram298_run0 : Option (Grid 12) := box19941_20_gram298_run0Rows.map Grid.ofRows
private theorem box19941_20_gram298_run0_eq : (box19941_20_gram292_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_20_gram298_run0 := by decide +kernel

private theorem box19941_20_gram298_run : box19941_20_gram292_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_20_gram298_run0 :=
  box19941_20_gram298_run0_eq

def box19941_20_gram298 : Tree 12 := .close 1 0xb084
private theorem box19941_20_gram298_checked : box19941_20_gram298.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram292_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram298_run (by decide +kernel)

def box19941_20_gram292 : Tree 12 := .split 0 0x0 4 11 (184759304999174) box19941_20_gram293 box19941_20_gram298
private theorem box19941_20_gram292_checked : box19941_20_gram292.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram284_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram292_run box19941_20_gram292_left_eq box19941_20_gram292_right_eq box19941_20_gram293_checked box19941_20_gram298_checked

def box19941_20_gram284 : Tree 12 := .split 1 0xb1a4 1 11 (73301897237322) box19941_20_gram285 box19941_20_gram292
private theorem box19941_20_gram284_checked : box19941_20_gram284.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram268_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram284_run box19941_20_gram284_left_eq box19941_20_gram284_right_eq box19941_20_gram285_checked box19941_20_gram292_checked

def box19941_20_gram268 : Tree 12 := .split 0 0x0 4 11 (161851649837042) box19941_20_gram269 box19941_20_gram284
private theorem box19941_20_gram268_checked : box19941_20_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram267_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram268_run box19941_20_gram268_left_eq box19941_20_gram268_right_eq box19941_20_gram269_checked box19941_20_gram284_checked

private def box19941_20_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram267_right.bind (run row19941Orientation.signs 5 0xb2312130321021b3b253))).map Grid.toRows)
private def box19941_20_gram299_run0 : Option (Grid 12) := box19941_20_gram299_run0Rows.map Grid.ofRows
private theorem box19941_20_gram299_run0_eq : (box19941_20_gram267_right.bind (run row19941Orientation.signs 5 0xb2312130321021b3b253)) = box19941_20_gram299_run0 := by decide +kernel

private theorem box19941_20_gram299_run : box19941_20_gram267_right.bind (run row19941Orientation.signs 5 0xb2312130321021b3b253) = box19941_20_gram299_run0 :=
  box19941_20_gram299_run0_eq

def box19941_20_gram299 : Tree 12 := .close 5 0xb2312130321021b3b253
private theorem box19941_20_gram299_checked : box19941_20_gram299.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram267_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram299_run (by decide +kernel)

def box19941_20_gram267 : Tree 12 := .split 0 0x0 3 11 (-70221029188515) box19941_20_gram268 box19941_20_gram299
theorem box19941_20_gram267_checked : box19941_20_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram179_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram267_run box19941_20_gram267_left_eq box19941_20_gram267_right_eq box19941_20_gram268_checked box19941_20_gram299_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
