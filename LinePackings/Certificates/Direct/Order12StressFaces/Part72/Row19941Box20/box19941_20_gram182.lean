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
private theorem box19941_20_gram182_run : box19941_20_gram181_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram181_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram181_left

private def box19941_20_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram181_left 0 0 4 11 (70221029188514) false).map Grid.toRows)
private def box19941_20_gram182_left : Option (Grid 12) := box19941_20_gram182_leftRows.map Grid.ofRows
private theorem box19941_20_gram182_left_eq : splitChild? row19941Orientation.signs box19941_20_gram181_left 0 0 4 11 (70221029188514) false = box19941_20_gram182_left := by decide +kernel

private def box19941_20_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram181_left 0 0 4 11 (70221029188514) true).map Grid.toRows)
private def box19941_20_gram182_right : Option (Grid 12) := box19941_20_gram182_rightRows.map Grid.ofRows
private theorem box19941_20_gram182_right_eq : splitChild? row19941Orientation.signs box19941_20_gram181_left 0 0 4 11 (70221029188514) true = box19941_20_gram182_right := by decide +kernel

private theorem box19941_20_gram183_run : box19941_20_gram182_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram182_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram182_left

private def box19941_20_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram182_left 0 0 1 11 (47313374026382) false).map Grid.toRows)
private def box19941_20_gram183_left : Option (Grid 12) := box19941_20_gram183_leftRows.map Grid.ofRows
private theorem box19941_20_gram183_left_eq : splitChild? row19941Orientation.signs box19941_20_gram182_left 0 0 1 11 (47313374026382) false = box19941_20_gram183_left := by decide +kernel

private def box19941_20_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram182_left 0 0 1 11 (47313374026382) true).map Grid.toRows)
private def box19941_20_gram183_right : Option (Grid 12) := box19941_20_gram183_rightRows.map Grid.ofRows
private theorem box19941_20_gram183_right_eq : splitChild? row19941Orientation.signs box19941_20_gram182_left 0 0 1 11 (47313374026382) true = box19941_20_gram183_right := by decide +kernel

private def box19941_20_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram183_left.bind (run row19941Orientation.signs 6 0xb2104371b031b05274b1b231))).map Grid.toRows)
private def box19941_20_gram184_run0 : Option (Grid 12) := box19941_20_gram184_run0Rows.map Grid.ofRows
private theorem box19941_20_gram184_run0_eq : (box19941_20_gram183_left.bind (run row19941Orientation.signs 6 0xb2104371b031b05274b1b231)) = box19941_20_gram184_run0 := by decide +kernel

private theorem box19941_20_gram184_run : box19941_20_gram183_left.bind (run row19941Orientation.signs 6 0xb2104371b031b05274b1b231) = box19941_20_gram184_run0 :=
  box19941_20_gram184_run0_eq

private def box19941_20_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram184_run0 0 0 4 11 (47313374026382) false).map Grid.toRows)
private def box19941_20_gram184_left : Option (Grid 12) := box19941_20_gram184_leftRows.map Grid.ofRows
private theorem box19941_20_gram184_left_eq : splitChild? row19941Orientation.signs box19941_20_gram184_run0 0 0 4 11 (47313374026382) false = box19941_20_gram184_left := by decide +kernel

private def box19941_20_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram184_run0 0 0 4 11 (47313374026382) true).map Grid.toRows)
private def box19941_20_gram184_right : Option (Grid 12) := box19941_20_gram184_rightRows.map Grid.ofRows
private theorem box19941_20_gram184_right_eq : splitChild? row19941Orientation.signs box19941_20_gram184_run0 0 0 4 11 (47313374026382) true = box19941_20_gram184_right := by decide +kernel

private def box19941_20_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram184_left.bind (run row19941Orientation.signs 2 0xb052b253))).map Grid.toRows)
private def box19941_20_gram185_run0 : Option (Grid 12) := box19941_20_gram185_run0Rows.map Grid.ofRows
private theorem box19941_20_gram185_run0_eq : (box19941_20_gram184_left.bind (run row19941Orientation.signs 2 0xb052b253)) = box19941_20_gram185_run0 := by decide +kernel

private theorem box19941_20_gram185_run : box19941_20_gram184_left.bind (run row19941Orientation.signs 2 0xb052b253) = box19941_20_gram185_run0 :=
  box19941_20_gram185_run0_eq

private def box19941_20_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram185_run0 0 0 1 11 (35859546445316) false).map Grid.toRows)
private def box19941_20_gram185_left : Option (Grid 12) := box19941_20_gram185_leftRows.map Grid.ofRows
private theorem box19941_20_gram185_left_eq : splitChild? row19941Orientation.signs box19941_20_gram185_run0 0 0 1 11 (35859546445316) false = box19941_20_gram185_left := by decide +kernel

private def box19941_20_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram185_run0 0 0 1 11 (35859546445316) true).map Grid.toRows)
private def box19941_20_gram185_right : Option (Grid 12) := box19941_20_gram185_rightRows.map Grid.ofRows
private theorem box19941_20_gram185_right_eq : splitChild? row19941Orientation.signs box19941_20_gram185_run0 0 0 1 11 (35859546445316) true = box19941_20_gram185_right := by decide +kernel

private def box19941_20_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram185_left.bind (run row19941Orientation.signs 9 0x312032b52153536265323251532121b0b031))).map Grid.toRows)
private def box19941_20_gram186_run0 : Option (Grid 12) := box19941_20_gram186_run0Rows.map Grid.ofRows
private theorem box19941_20_gram186_run0_eq : (box19941_20_gram185_left.bind (run row19941Orientation.signs 9 0x312032b52153536265323251532121b0b031)) = box19941_20_gram186_run0 := by decide +kernel

private theorem box19941_20_gram186_run : box19941_20_gram185_left.bind (run row19941Orientation.signs 9 0x312032b52153536265323251532121b0b031) = box19941_20_gram186_run0 :=
  box19941_20_gram186_run0_eq

def box19941_20_gram186 : Tree 12 := .close 9 0x312032b52153536265323251532121b0b031
private theorem box19941_20_gram186_checked : box19941_20_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram185_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram186_run (by decide +kernel)

private def box19941_20_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram185_right.bind (run row19941Orientation.signs 5 0xb45354b153b143b1b310))).map Grid.toRows)
private def box19941_20_gram187_run0 : Option (Grid 12) := box19941_20_gram187_run0Rows.map Grid.ofRows
private theorem box19941_20_gram187_run0_eq : (box19941_20_gram185_right.bind (run row19941Orientation.signs 5 0xb45354b153b143b1b310)) = box19941_20_gram187_run0 := by decide +kernel

private theorem box19941_20_gram187_run : box19941_20_gram185_right.bind (run row19941Orientation.signs 5 0xb45354b153b143b1b310) = box19941_20_gram187_run0 :=
  box19941_20_gram187_run0_eq

def box19941_20_gram187 : Tree 12 := .close 5 0xb45354b153b143b1b310
private theorem box19941_20_gram187_checked : box19941_20_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram185_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram187_run (by decide +kernel)

def box19941_20_gram185 : Tree 12 := .split 2 0xb052b253 1 11 (35859546445316) box19941_20_gram186 box19941_20_gram187
private theorem box19941_20_gram185_checked : box19941_20_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram184_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram185_run box19941_20_gram185_left_eq box19941_20_gram185_right_eq box19941_20_gram186_checked box19941_20_gram187_checked

private def box19941_20_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram184_right.bind (run row19941Orientation.signs 2 0xb052b253))).map Grid.toRows)
private def box19941_20_gram188_run0 : Option (Grid 12) := box19941_20_gram188_run0Rows.map Grid.ofRows
private theorem box19941_20_gram188_run0_eq : (box19941_20_gram184_right.bind (run row19941Orientation.signs 2 0xb052b253)) = box19941_20_gram188_run0 := by decide +kernel

private theorem box19941_20_gram188_run : box19941_20_gram184_right.bind (run row19941Orientation.signs 2 0xb052b253) = box19941_20_gram188_run0 :=
  box19941_20_gram188_run0_eq

private def box19941_20_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram188_run0 0 0 1 11 (35859546445316) false).map Grid.toRows)
private def box19941_20_gram188_left : Option (Grid 12) := box19941_20_gram188_leftRows.map Grid.ofRows
private theorem box19941_20_gram188_left_eq : splitChild? row19941Orientation.signs box19941_20_gram188_run0 0 0 1 11 (35859546445316) false = box19941_20_gram188_left := by decide +kernel

private def box19941_20_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram188_run0 0 0 1 11 (35859546445316) true).map Grid.toRows)
private def box19941_20_gram188_right : Option (Grid 12) := box19941_20_gram188_rightRows.map Grid.ofRows
private theorem box19941_20_gram188_right_eq : splitChild? row19941Orientation.signs box19941_20_gram188_run0 0 0 1 11 (35859546445316) true = box19941_20_gram188_right := by decide +kernel

private def box19941_20_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram188_left.bind (run row19941Orientation.signs 9 0x312032b52153536265323251532121b0b031))).map Grid.toRows)
private def box19941_20_gram189_run0 : Option (Grid 12) := box19941_20_gram189_run0Rows.map Grid.ofRows
private theorem box19941_20_gram189_run0_eq : (box19941_20_gram188_left.bind (run row19941Orientation.signs 9 0x312032b52153536265323251532121b0b031)) = box19941_20_gram189_run0 := by decide +kernel

private theorem box19941_20_gram189_run : box19941_20_gram188_left.bind (run row19941Orientation.signs 9 0x312032b52153536265323251532121b0b031) = box19941_20_gram189_run0 :=
  box19941_20_gram189_run0_eq

def box19941_20_gram189 : Tree 12 := .close 9 0x312032b52153536265323251532121b0b031
private theorem box19941_20_gram189_checked : box19941_20_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram188_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram189_run (by decide +kernel)

private def box19941_20_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram188_right.bind (run row19941Orientation.signs 5 0xb45354b153b143b1b310))).map Grid.toRows)
private def box19941_20_gram190_run0 : Option (Grid 12) := box19941_20_gram190_run0Rows.map Grid.ofRows
private theorem box19941_20_gram190_run0_eq : (box19941_20_gram188_right.bind (run row19941Orientation.signs 5 0xb45354b153b143b1b310)) = box19941_20_gram190_run0 := by decide +kernel

private theorem box19941_20_gram190_run : box19941_20_gram188_right.bind (run row19941Orientation.signs 5 0xb45354b153b143b1b310) = box19941_20_gram190_run0 :=
  box19941_20_gram190_run0_eq

def box19941_20_gram190 : Tree 12 := .close 5 0xb45354b153b143b1b310
private theorem box19941_20_gram190_checked : box19941_20_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram188_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram190_run (by decide +kernel)

def box19941_20_gram188 : Tree 12 := .split 2 0xb052b253 1 11 (35859546445316) box19941_20_gram189 box19941_20_gram190
private theorem box19941_20_gram188_checked : box19941_20_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram184_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram188_run box19941_20_gram188_left_eq box19941_20_gram188_right_eq box19941_20_gram189_checked box19941_20_gram190_checked

def box19941_20_gram184 : Tree 12 := .split 6 0xb2104371b031b05274b1b231 4 11 (47313374026382) box19941_20_gram185 box19941_20_gram188
private theorem box19941_20_gram184_checked : box19941_20_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram183_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram184_run box19941_20_gram184_left_eq box19941_20_gram184_right_eq box19941_20_gram185_checked box19941_20_gram188_checked

private def box19941_20_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram183_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_20_gram191_run0 : Option (Grid 12) := box19941_20_gram191_run0Rows.map Grid.ofRows
private theorem box19941_20_gram191_run0_eq : (box19941_20_gram183_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_20_gram191_run0 := by decide +kernel

private theorem box19941_20_gram191_run : box19941_20_gram183_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_20_gram191_run0 :=
  box19941_20_gram191_run0_eq

private def box19941_20_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram191_run0 0 0 3 11 (-93128684350647) false).map Grid.toRows)
private def box19941_20_gram191_left : Option (Grid 12) := box19941_20_gram191_leftRows.map Grid.ofRows
private theorem box19941_20_gram191_left_eq : splitChild? row19941Orientation.signs box19941_20_gram191_run0 0 0 3 11 (-93128684350647) false = box19941_20_gram191_left := by decide +kernel

private def box19941_20_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram191_run0 0 0 3 11 (-93128684350647) true).map Grid.toRows)
private def box19941_20_gram191_right : Option (Grid 12) := box19941_20_gram191_rightRows.map Grid.ofRows
private theorem box19941_20_gram191_right_eq : splitChild? row19941Orientation.signs box19941_20_gram191_run0 0 0 3 11 (-93128684350647) true = box19941_20_gram191_right := by decide +kernel

private theorem box19941_20_gram192_run : box19941_20_gram191_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram191_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram191_left

private def box19941_20_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram191_left 0 0 4 11 (47313374026382) false).map Grid.toRows)
private def box19941_20_gram192_left : Option (Grid 12) := box19941_20_gram192_leftRows.map Grid.ofRows
private theorem box19941_20_gram192_left_eq : splitChild? row19941Orientation.signs box19941_20_gram191_left 0 0 4 11 (47313374026382) false = box19941_20_gram192_left := by decide +kernel

private def box19941_20_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram191_left 0 0 4 11 (47313374026382) true).map Grid.toRows)
private def box19941_20_gram192_right : Option (Grid 12) := box19941_20_gram192_rightRows.map Grid.ofRows
private theorem box19941_20_gram192_right_eq : splitChild? row19941Orientation.signs box19941_20_gram191_left 0 0 4 11 (47313374026382) true = box19941_20_gram192_right := by decide +kernel

private def box19941_20_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram192_left.bind (run row19941Orientation.signs 7 0xb15454b3b45343b143ba43b554b1))).map Grid.toRows)
private def box19941_20_gram193_run0 : Option (Grid 12) := box19941_20_gram193_run0Rows.map Grid.ofRows
private theorem box19941_20_gram193_run0_eq : (box19941_20_gram192_left.bind (run row19941Orientation.signs 7 0xb15454b3b45343b143ba43b554b1)) = box19941_20_gram193_run0 := by decide +kernel

private theorem box19941_20_gram193_run : box19941_20_gram192_left.bind (run row19941Orientation.signs 7 0xb15454b3b45343b143ba43b554b1) = box19941_20_gram193_run0 :=
  box19941_20_gram193_run0_eq

def box19941_20_gram193 : Tree 12 := .close 7 0xb15454b3b45343b143ba43b554b1
private theorem box19941_20_gram193_checked : box19941_20_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram192_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram193_run (by decide +kernel)

private def box19941_20_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram192_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_20_gram194_run0 : Option (Grid 12) := box19941_20_gram194_run0Rows.map Grid.ofRows
private theorem box19941_20_gram194_run0_eq : (box19941_20_gram192_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_20_gram194_run0 := by decide +kernel

private theorem box19941_20_gram194_run : box19941_20_gram192_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_20_gram194_run0 :=
  box19941_20_gram194_run0_eq

private def box19941_20_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram194_run0 0 0 1 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram194_left : Option (Grid 12) := box19941_20_gram194_leftRows.map Grid.ofRows
private theorem box19941_20_gram194_left_eq : splitChild? row19941Orientation.signs box19941_20_gram194_run0 0 0 1 11 (58767201607448) false = box19941_20_gram194_left := by decide +kernel

private def box19941_20_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram194_run0 0 0 1 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram194_right : Option (Grid 12) := box19941_20_gram194_rightRows.map Grid.ofRows
private theorem box19941_20_gram194_right_eq : splitChild? row19941Orientation.signs box19941_20_gram194_run0 0 0 1 11 (58767201607448) true = box19941_20_gram194_right := by decide +kernel

private def box19941_20_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram194_left.bind (run row19941Orientation.signs 2 0xb031b051))).map Grid.toRows)
private def box19941_20_gram195_run0 : Option (Grid 12) := box19941_20_gram195_run0Rows.map Grid.ofRows
private theorem box19941_20_gram195_run0_eq : (box19941_20_gram194_left.bind (run row19941Orientation.signs 2 0xb031b051)) = box19941_20_gram195_run0 := by decide +kernel

private theorem box19941_20_gram195_run : box19941_20_gram194_left.bind (run row19941Orientation.signs 2 0xb031b051) = box19941_20_gram195_run0 :=
  box19941_20_gram195_run0_eq

def box19941_20_gram195 : Tree 12 := .close 2 0xb031b051
private theorem box19941_20_gram195_checked : box19941_20_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram194_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram195_run (by decide +kernel)

private def box19941_20_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram194_right.bind (run row19941Orientation.signs 6 0xb43143ba43b554b1a3b153b1))).map Grid.toRows)
private def box19941_20_gram196_run0 : Option (Grid 12) := box19941_20_gram196_run0Rows.map Grid.ofRows
private theorem box19941_20_gram196_run0_eq : (box19941_20_gram194_right.bind (run row19941Orientation.signs 6 0xb43143ba43b554b1a3b153b1)) = box19941_20_gram196_run0 := by decide +kernel

private theorem box19941_20_gram196_run : box19941_20_gram194_right.bind (run row19941Orientation.signs 6 0xb43143ba43b554b1a3b153b1) = box19941_20_gram196_run0 :=
  box19941_20_gram196_run0_eq

def box19941_20_gram196 : Tree 12 := .close 6 0xb43143ba43b554b1a3b153b1
private theorem box19941_20_gram196_checked : box19941_20_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram194_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram196_run (by decide +kernel)

def box19941_20_gram194 : Tree 12 := .split 1 0xa1b4 1 11 (58767201607448) box19941_20_gram195 box19941_20_gram196
private theorem box19941_20_gram194_checked : box19941_20_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram192_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram194_run box19941_20_gram194_left_eq box19941_20_gram194_right_eq box19941_20_gram195_checked box19941_20_gram196_checked

def box19941_20_gram192 : Tree 12 := .split 0 0x0 4 11 (47313374026382) box19941_20_gram193 box19941_20_gram194
private theorem box19941_20_gram192_checked : box19941_20_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram191_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram192_run box19941_20_gram192_left_eq box19941_20_gram192_right_eq box19941_20_gram193_checked box19941_20_gram194_checked

private def box19941_20_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram191_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_20_gram197_run0 : Option (Grid 12) := box19941_20_gram197_run0Rows.map Grid.ofRows
private theorem box19941_20_gram197_run0_eq : (box19941_20_gram191_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_20_gram197_run0 := by decide +kernel

private theorem box19941_20_gram197_run : box19941_20_gram191_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_20_gram197_run0 :=
  box19941_20_gram197_run0_eq

def box19941_20_gram197 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_20_gram197_checked : box19941_20_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram191_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram197_run (by decide +kernel)

def box19941_20_gram191 : Tree 12 := .split 1 0xb051 3 11 (-93128684350647) box19941_20_gram192 box19941_20_gram197
private theorem box19941_20_gram191_checked : box19941_20_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram183_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram191_run box19941_20_gram191_left_eq box19941_20_gram191_right_eq box19941_20_gram192_checked box19941_20_gram197_checked

def box19941_20_gram183 : Tree 12 := .split 0 0x0 1 11 (47313374026382) box19941_20_gram184 box19941_20_gram191
private theorem box19941_20_gram183_checked : box19941_20_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram182_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram183_run box19941_20_gram183_left_eq box19941_20_gram183_right_eq box19941_20_gram184_checked box19941_20_gram191_checked

private theorem box19941_20_gram198_run : box19941_20_gram182_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram182_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram182_right

private def box19941_20_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram182_right 0 0 1 11 (47313374026382) false).map Grid.toRows)
private def box19941_20_gram198_left : Option (Grid 12) := box19941_20_gram198_leftRows.map Grid.ofRows
private theorem box19941_20_gram198_left_eq : splitChild? row19941Orientation.signs box19941_20_gram182_right 0 0 1 11 (47313374026382) false = box19941_20_gram198_left := by decide +kernel

private def box19941_20_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram182_right 0 0 1 11 (47313374026382) true).map Grid.toRows)
private def box19941_20_gram198_right : Option (Grid 12) := box19941_20_gram198_rightRows.map Grid.ofRows
private theorem box19941_20_gram198_right_eq : splitChild? row19941Orientation.signs box19941_20_gram182_right 0 0 1 11 (47313374026382) true = box19941_20_gram198_right := by decide +kernel

private def box19941_20_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram198_left.bind (run row19941Orientation.signs 5 0xb052b210b031b052b231))).map Grid.toRows)
private def box19941_20_gram199_run0 : Option (Grid 12) := box19941_20_gram199_run0Rows.map Grid.ofRows
private theorem box19941_20_gram199_run0_eq : (box19941_20_gram198_left.bind (run row19941Orientation.signs 5 0xb052b210b031b052b231)) = box19941_20_gram199_run0 := by decide +kernel

private theorem box19941_20_gram199_run : box19941_20_gram198_left.bind (run row19941Orientation.signs 5 0xb052b210b031b052b231) = box19941_20_gram199_run0 :=
  box19941_20_gram199_run0_eq

private def box19941_20_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram199_run0 0 0 4 11 (93128684350646) false).map Grid.toRows)
private def box19941_20_gram199_left : Option (Grid 12) := box19941_20_gram199_leftRows.map Grid.ofRows
private theorem box19941_20_gram199_left_eq : splitChild? row19941Orientation.signs box19941_20_gram199_run0 0 0 4 11 (93128684350646) false = box19941_20_gram199_left := by decide +kernel

private def box19941_20_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram199_run0 0 0 4 11 (93128684350646) true).map Grid.toRows)
private def box19941_20_gram199_right : Option (Grid 12) := box19941_20_gram199_rightRows.map Grid.ofRows
private theorem box19941_20_gram199_right_eq : splitChild? row19941Orientation.signs box19941_20_gram199_run0 0 0 4 11 (93128684350646) true = box19941_20_gram199_right := by decide +kernel

private def box19941_20_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram199_left.bind (run row19941Orientation.signs 4 0xb052b25343b0b310))).map Grid.toRows)
private def box19941_20_gram200_run0 : Option (Grid 12) := box19941_20_gram200_run0Rows.map Grid.ofRows
private theorem box19941_20_gram200_run0_eq : (box19941_20_gram199_left.bind (run row19941Orientation.signs 4 0xb052b25343b0b310)) = box19941_20_gram200_run0 := by decide +kernel

private theorem box19941_20_gram200_run : box19941_20_gram199_left.bind (run row19941Orientation.signs 4 0xb052b25343b0b310) = box19941_20_gram200_run0 :=
  box19941_20_gram200_run0_eq

private def box19941_20_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram200_run0 0 0 1 11 (35859546445316) false).map Grid.toRows)
private def box19941_20_gram200_left : Option (Grid 12) := box19941_20_gram200_leftRows.map Grid.ofRows
private theorem box19941_20_gram200_left_eq : splitChild? row19941Orientation.signs box19941_20_gram200_run0 0 0 1 11 (35859546445316) false = box19941_20_gram200_left := by decide +kernel

private def box19941_20_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram200_run0 0 0 1 11 (35859546445316) true).map Grid.toRows)
private def box19941_20_gram200_right : Option (Grid 12) := box19941_20_gram200_rightRows.map Grid.ofRows
private theorem box19941_20_gram200_right_eq : splitChild? row19941Orientation.signs box19941_20_gram200_run0 0 0 1 11 (35859546445316) true = box19941_20_gram200_right := by decide +kernel

private def box19941_20_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram200_left.bind (run row19941Orientation.signs 9 0x312032b52153536265323251532121b0b031))).map Grid.toRows)
private def box19941_20_gram201_run0 : Option (Grid 12) := box19941_20_gram201_run0Rows.map Grid.ofRows
private theorem box19941_20_gram201_run0_eq : (box19941_20_gram200_left.bind (run row19941Orientation.signs 9 0x312032b52153536265323251532121b0b031)) = box19941_20_gram201_run0 := by decide +kernel

private theorem box19941_20_gram201_run : box19941_20_gram200_left.bind (run row19941Orientation.signs 9 0x312032b52153536265323251532121b0b031) = box19941_20_gram201_run0 :=
  box19941_20_gram201_run0_eq

def box19941_20_gram201 : Tree 12 := .close 9 0x312032b52153536265323251532121b0b031
private theorem box19941_20_gram201_checked : box19941_20_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram200_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram201_run (by decide +kernel)

private def box19941_20_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram200_right.bind (run row19941Orientation.signs 5 0xb45354b153b143b1b310))).map Grid.toRows)
private def box19941_20_gram202_run0 : Option (Grid 12) := box19941_20_gram202_run0Rows.map Grid.ofRows
private theorem box19941_20_gram202_run0_eq : (box19941_20_gram200_right.bind (run row19941Orientation.signs 5 0xb45354b153b143b1b310)) = box19941_20_gram202_run0 := by decide +kernel

private theorem box19941_20_gram202_run : box19941_20_gram200_right.bind (run row19941Orientation.signs 5 0xb45354b153b143b1b310) = box19941_20_gram202_run0 :=
  box19941_20_gram202_run0_eq

def box19941_20_gram202 : Tree 12 := .close 5 0xb45354b153b143b1b310
private theorem box19941_20_gram202_checked : box19941_20_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram200_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram202_run (by decide +kernel)

def box19941_20_gram200 : Tree 12 := .split 4 0xb052b25343b0b310 1 11 (35859546445316) box19941_20_gram201 box19941_20_gram202
private theorem box19941_20_gram200_checked : box19941_20_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram199_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram200_run box19941_20_gram200_left_eq box19941_20_gram200_right_eq box19941_20_gram201_checked box19941_20_gram202_checked

private def box19941_20_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram199_right.bind (run row19941Orientation.signs 4 0xb052b25343b0b310))).map Grid.toRows)
private def box19941_20_gram203_run0 : Option (Grid 12) := box19941_20_gram203_run0Rows.map Grid.ofRows
private theorem box19941_20_gram203_run0_eq : (box19941_20_gram199_right.bind (run row19941Orientation.signs 4 0xb052b25343b0b310)) = box19941_20_gram203_run0 := by decide +kernel

private theorem box19941_20_gram203_run : box19941_20_gram199_right.bind (run row19941Orientation.signs 4 0xb052b25343b0b310) = box19941_20_gram203_run0 :=
  box19941_20_gram203_run0_eq

private def box19941_20_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram203_run0 0 0 1 11 (35859546445316) false).map Grid.toRows)
private def box19941_20_gram203_left : Option (Grid 12) := box19941_20_gram203_leftRows.map Grid.ofRows
private theorem box19941_20_gram203_left_eq : splitChild? row19941Orientation.signs box19941_20_gram203_run0 0 0 1 11 (35859546445316) false = box19941_20_gram203_left := by decide +kernel

private def box19941_20_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram203_run0 0 0 1 11 (35859546445316) true).map Grid.toRows)
private def box19941_20_gram203_right : Option (Grid 12) := box19941_20_gram203_rightRows.map Grid.ofRows
private theorem box19941_20_gram203_right_eq : splitChild? row19941Orientation.signs box19941_20_gram203_run0 0 0 1 11 (35859546445316) true = box19941_20_gram203_right := by decide +kernel

private def box19941_20_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram203_left.bind (run row19941Orientation.signs 9 0x312032b52153536265323251532121b0b031))).map Grid.toRows)
private def box19941_20_gram204_run0 : Option (Grid 12) := box19941_20_gram204_run0Rows.map Grid.ofRows
private theorem box19941_20_gram204_run0_eq : (box19941_20_gram203_left.bind (run row19941Orientation.signs 9 0x312032b52153536265323251532121b0b031)) = box19941_20_gram204_run0 := by decide +kernel

private theorem box19941_20_gram204_run : box19941_20_gram203_left.bind (run row19941Orientation.signs 9 0x312032b52153536265323251532121b0b031) = box19941_20_gram204_run0 :=
  box19941_20_gram204_run0_eq

def box19941_20_gram204 : Tree 12 := .close 9 0x312032b52153536265323251532121b0b031
private theorem box19941_20_gram204_checked : box19941_20_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram203_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram204_run (by decide +kernel)

private def box19941_20_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram203_right.bind (run row19941Orientation.signs 4 0xb45354b153b143b1))).map Grid.toRows)
private def box19941_20_gram205_run0 : Option (Grid 12) := box19941_20_gram205_run0Rows.map Grid.ofRows
private theorem box19941_20_gram205_run0_eq : (box19941_20_gram203_right.bind (run row19941Orientation.signs 4 0xb45354b153b143b1)) = box19941_20_gram205_run0 := by decide +kernel

private theorem box19941_20_gram205_run : box19941_20_gram203_right.bind (run row19941Orientation.signs 4 0xb45354b153b143b1) = box19941_20_gram205_run0 :=
  box19941_20_gram205_run0_eq

def box19941_20_gram205 : Tree 12 := .close 4 0xb45354b153b143b1
private theorem box19941_20_gram205_checked : box19941_20_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram203_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram205_run (by decide +kernel)

def box19941_20_gram203 : Tree 12 := .split 4 0xb052b25343b0b310 1 11 (35859546445316) box19941_20_gram204 box19941_20_gram205
private theorem box19941_20_gram203_checked : box19941_20_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram199_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram203_run box19941_20_gram203_left_eq box19941_20_gram203_right_eq box19941_20_gram204_checked box19941_20_gram205_checked

def box19941_20_gram199 : Tree 12 := .split 5 0xb052b210b031b052b231 4 11 (93128684350646) box19941_20_gram200 box19941_20_gram203
private theorem box19941_20_gram199_checked : box19941_20_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram198_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram199_run box19941_20_gram199_left_eq box19941_20_gram199_right_eq box19941_20_gram200_checked box19941_20_gram203_checked

private def box19941_20_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram198_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_20_gram206_run0 : Option (Grid 12) := box19941_20_gram206_run0Rows.map Grid.ofRows
private theorem box19941_20_gram206_run0_eq : (box19941_20_gram198_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_20_gram206_run0 := by decide +kernel

private theorem box19941_20_gram206_run : box19941_20_gram198_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_20_gram206_run0 :=
  box19941_20_gram206_run0_eq

private def box19941_20_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram206_run0 0 0 3 11 (-93128684350647) false).map Grid.toRows)
private def box19941_20_gram206_left : Option (Grid 12) := box19941_20_gram206_leftRows.map Grid.ofRows
private theorem box19941_20_gram206_left_eq : splitChild? row19941Orientation.signs box19941_20_gram206_run0 0 0 3 11 (-93128684350647) false = box19941_20_gram206_left := by decide +kernel

private def box19941_20_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram206_run0 0 0 3 11 (-93128684350647) true).map Grid.toRows)
private def box19941_20_gram206_right : Option (Grid 12) := box19941_20_gram206_rightRows.map Grid.ofRows
private theorem box19941_20_gram206_right_eq : splitChild? row19941Orientation.signs box19941_20_gram206_run0 0 0 3 11 (-93128684350647) true = box19941_20_gram206_right := by decide +kernel

private theorem box19941_20_gram207_run : box19941_20_gram206_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram206_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram206_left

private def box19941_20_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram206_left 0 0 4 11 (93128684350646) false).map Grid.toRows)
private def box19941_20_gram207_left : Option (Grid 12) := box19941_20_gram207_leftRows.map Grid.ofRows
private theorem box19941_20_gram207_left_eq : splitChild? row19941Orientation.signs box19941_20_gram206_left 0 0 4 11 (93128684350646) false = box19941_20_gram207_left := by decide +kernel

private def box19941_20_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram206_left 0 0 4 11 (93128684350646) true).map Grid.toRows)
private def box19941_20_gram207_right : Option (Grid 12) := box19941_20_gram207_rightRows.map Grid.ofRows
private theorem box19941_20_gram207_right_eq : splitChild? row19941Orientation.signs box19941_20_gram206_left 0 0 4 11 (93128684350646) true = box19941_20_gram207_right := by decide +kernel

private theorem box19941_20_gram208_run : box19941_20_gram207_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram207_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram207_left

private def box19941_20_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram207_left 0 0 1 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram208_left : Option (Grid 12) := box19941_20_gram208_leftRows.map Grid.ofRows
private theorem box19941_20_gram208_left_eq : splitChild? row19941Orientation.signs box19941_20_gram207_left 0 0 1 11 (58767201607448) false = box19941_20_gram208_left := by decide +kernel

private def box19941_20_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram207_left 0 0 1 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram208_right : Option (Grid 12) := box19941_20_gram208_rightRows.map Grid.ofRows
private theorem box19941_20_gram208_right_eq : splitChild? row19941Orientation.signs box19941_20_gram207_left 0 0 1 11 (58767201607448) true = box19941_20_gram208_right := by decide +kernel

private def box19941_20_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram208_left.bind (run row19941Orientation.signs 2 0xb031b051))).map Grid.toRows)
private def box19941_20_gram209_run0 : Option (Grid 12) := box19941_20_gram209_run0Rows.map Grid.ofRows
private theorem box19941_20_gram209_run0_eq : (box19941_20_gram208_left.bind (run row19941Orientation.signs 2 0xb031b051)) = box19941_20_gram209_run0 := by decide +kernel

private theorem box19941_20_gram209_run : box19941_20_gram208_left.bind (run row19941Orientation.signs 2 0xb031b051) = box19941_20_gram209_run0 :=
  box19941_20_gram209_run0_eq

def box19941_20_gram209 : Tree 12 := .close 2 0xb031b051
private theorem box19941_20_gram209_checked : box19941_20_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram208_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram209_run (by decide +kernel)

private def box19941_20_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram208_right.bind (run row19941Orientation.signs 6 0x30b1b05150315021215353b1))).map Grid.toRows)
private def box19941_20_gram210_run0 : Option (Grid 12) := box19941_20_gram210_run0Rows.map Grid.ofRows
private theorem box19941_20_gram210_run0_eq : (box19941_20_gram208_right.bind (run row19941Orientation.signs 6 0x30b1b05150315021215353b1)) = box19941_20_gram210_run0 := by decide +kernel

private theorem box19941_20_gram210_run : box19941_20_gram208_right.bind (run row19941Orientation.signs 6 0x30b1b05150315021215353b1) = box19941_20_gram210_run0 :=
  box19941_20_gram210_run0_eq

def box19941_20_gram210 : Tree 12 := .close 6 0x30b1b05150315021215353b1
private theorem box19941_20_gram210_checked : box19941_20_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram208_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram210_run (by decide +kernel)

def box19941_20_gram208 : Tree 12 := .split 0 0x0 1 11 (58767201607448) box19941_20_gram209 box19941_20_gram210
private theorem box19941_20_gram208_checked : box19941_20_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram207_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram208_run box19941_20_gram208_left_eq box19941_20_gram208_right_eq box19941_20_gram209_checked box19941_20_gram210_checked

private theorem box19941_20_gram211_run : box19941_20_gram207_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram207_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram207_right

private def box19941_20_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram207_right 0 0 1 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram211_left : Option (Grid 12) := box19941_20_gram211_leftRows.map Grid.ofRows
private theorem box19941_20_gram211_left_eq : splitChild? row19941Orientation.signs box19941_20_gram207_right 0 0 1 11 (58767201607448) false = box19941_20_gram211_left := by decide +kernel

private def box19941_20_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram207_right 0 0 1 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram211_right : Option (Grid 12) := box19941_20_gram211_rightRows.map Grid.ofRows
private theorem box19941_20_gram211_right_eq : splitChild? row19941Orientation.signs box19941_20_gram207_right 0 0 1 11 (58767201607448) true = box19941_20_gram211_right := by decide +kernel

private def box19941_20_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram211_left.bind (run row19941Orientation.signs 2 0xb031b051))).map Grid.toRows)
private def box19941_20_gram212_run0 : Option (Grid 12) := box19941_20_gram212_run0Rows.map Grid.ofRows
private theorem box19941_20_gram212_run0_eq : (box19941_20_gram211_left.bind (run row19941Orientation.signs 2 0xb031b051)) = box19941_20_gram212_run0 := by decide +kernel

private theorem box19941_20_gram212_run : box19941_20_gram211_left.bind (run row19941Orientation.signs 2 0xb031b051) = box19941_20_gram212_run0 :=
  box19941_20_gram212_run0_eq

def box19941_20_gram212 : Tree 12 := .close 2 0xb031b051
private theorem box19941_20_gram212_checked : box19941_20_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram211_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram212_run (by decide +kernel)

private def box19941_20_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram211_right.bind (run row19941Orientation.signs 6 0x30b1b05150315021215353b1))).map Grid.toRows)
private def box19941_20_gram213_run0 : Option (Grid 12) := box19941_20_gram213_run0Rows.map Grid.ofRows
private theorem box19941_20_gram213_run0_eq : (box19941_20_gram211_right.bind (run row19941Orientation.signs 6 0x30b1b05150315021215353b1)) = box19941_20_gram213_run0 := by decide +kernel

private theorem box19941_20_gram213_run : box19941_20_gram211_right.bind (run row19941Orientation.signs 6 0x30b1b05150315021215353b1) = box19941_20_gram213_run0 :=
  box19941_20_gram213_run0_eq

def box19941_20_gram213 : Tree 12 := .close 6 0x30b1b05150315021215353b1
private theorem box19941_20_gram213_checked : box19941_20_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram211_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram213_run (by decide +kernel)

def box19941_20_gram211 : Tree 12 := .split 0 0x0 1 11 (58767201607448) box19941_20_gram212 box19941_20_gram213
private theorem box19941_20_gram211_checked : box19941_20_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram207_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram211_run box19941_20_gram211_left_eq box19941_20_gram211_right_eq box19941_20_gram212_checked box19941_20_gram213_checked

def box19941_20_gram207 : Tree 12 := .split 0 0x0 4 11 (93128684350646) box19941_20_gram208 box19941_20_gram211
private theorem box19941_20_gram207_checked : box19941_20_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram206_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram207_run box19941_20_gram207_left_eq box19941_20_gram207_right_eq box19941_20_gram208_checked box19941_20_gram211_checked

private def box19941_20_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram206_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_20_gram214_run0 : Option (Grid 12) := box19941_20_gram214_run0Rows.map Grid.ofRows
private theorem box19941_20_gram214_run0_eq : (box19941_20_gram206_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_20_gram214_run0 := by decide +kernel

private theorem box19941_20_gram214_run : box19941_20_gram206_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_20_gram214_run0 :=
  box19941_20_gram214_run0_eq

def box19941_20_gram214 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_20_gram214_checked : box19941_20_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram206_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram214_run (by decide +kernel)

def box19941_20_gram206 : Tree 12 := .split 1 0xb051 3 11 (-93128684350647) box19941_20_gram207 box19941_20_gram214
private theorem box19941_20_gram206_checked : box19941_20_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram198_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram206_run box19941_20_gram206_left_eq box19941_20_gram206_right_eq box19941_20_gram207_checked box19941_20_gram214_checked

def box19941_20_gram198 : Tree 12 := .split 0 0x0 1 11 (47313374026382) box19941_20_gram199 box19941_20_gram206
private theorem box19941_20_gram198_checked : box19941_20_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram182_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram198_run box19941_20_gram198_left_eq box19941_20_gram198_right_eq box19941_20_gram199_checked box19941_20_gram206_checked

def box19941_20_gram182 : Tree 12 := .split 0 0x0 4 11 (70221029188514) box19941_20_gram183 box19941_20_gram198
theorem box19941_20_gram182_checked : box19941_20_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram181_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram182_run box19941_20_gram182_left_eq box19941_20_gram182_right_eq box19941_20_gram183_checked box19941_20_gram198_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
