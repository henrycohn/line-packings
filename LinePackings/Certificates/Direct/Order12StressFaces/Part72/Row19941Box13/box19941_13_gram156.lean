module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

/-! # Gram checks for row 19941 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_13_gram156_run : box19941_13_gram155_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram155_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram155_left

private def box19941_13_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram155_left 0 0 3 11 (-67047317874558) false).map Grid.toRows)
private def box19941_13_gram156_left : Option (Grid 12) := box19941_13_gram156_leftRows.map Grid.ofRows
private theorem box19941_13_gram156_left_eq : splitChild? row19941Orientation.signs box19941_13_gram155_left 0 0 3 11 (-67047317874558) false = box19941_13_gram156_left := by decide +kernel

private def box19941_13_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram155_left 0 0 3 11 (-67047317874558) true).map Grid.toRows)
private def box19941_13_gram156_right : Option (Grid 12) := box19941_13_gram156_rightRows.map Grid.ofRows
private theorem box19941_13_gram156_right_eq : splitChild? row19941Orientation.signs box19941_13_gram155_left 0 0 3 11 (-67047317874558) true = box19941_13_gram156_right := by decide +kernel

private theorem box19941_13_gram157_run : box19941_13_gram156_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram156_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram156_left

private def box19941_13_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram156_left 0 0 1 11 (67047317874557) false).map Grid.toRows)
private def box19941_13_gram157_left : Option (Grid 12) := box19941_13_gram157_leftRows.map Grid.ofRows
private theorem box19941_13_gram157_left_eq : splitChild? row19941Orientation.signs box19941_13_gram156_left 0 0 1 11 (67047317874557) false = box19941_13_gram157_left := by decide +kernel

private def box19941_13_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram156_left 0 0 1 11 (67047317874557) true).map Grid.toRows)
private def box19941_13_gram157_right : Option (Grid 12) := box19941_13_gram157_rightRows.map Grid.ofRows
private theorem box19941_13_gram157_right_eq : splitChild? row19941Orientation.signs box19941_13_gram156_left 0 0 1 11 (67047317874557) true = box19941_13_gram157_right := by decide +kernel

private theorem box19941_13_gram158_run : box19941_13_gram157_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram157_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram157_left

private def box19941_13_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram157_left 0 0 4 11 (67047317874557) false).map Grid.toRows)
private def box19941_13_gram158_left : Option (Grid 12) := box19941_13_gram158_leftRows.map Grid.ofRows
private theorem box19941_13_gram158_left_eq : splitChild? row19941Orientation.signs box19941_13_gram157_left 0 0 4 11 (67047317874557) false = box19941_13_gram158_left := by decide +kernel

private def box19941_13_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram157_left 0 0 4 11 (67047317874557) true).map Grid.toRows)
private def box19941_13_gram158_right : Option (Grid 12) := box19941_13_gram158_rightRows.map Grid.ofRows
private theorem box19941_13_gram158_right_eq : splitChild? row19941Orientation.signs box19941_13_gram157_left 0 0 4 11 (67047317874557) true = box19941_13_gram158_right := by decide +kernel

private theorem box19941_13_gram159_run : box19941_13_gram158_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram158_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram158_left

private def box19941_13_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram158_left 0 0 1 11 (43826215105809) false).map Grid.toRows)
private def box19941_13_gram159_left : Option (Grid 12) := box19941_13_gram159_leftRows.map Grid.ofRows
private theorem box19941_13_gram159_left_eq : splitChild? row19941Orientation.signs box19941_13_gram158_left 0 0 1 11 (43826215105809) false = box19941_13_gram159_left := by decide +kernel

private def box19941_13_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram158_left 0 0 1 11 (43826215105809) true).map Grid.toRows)
private def box19941_13_gram159_right : Option (Grid 12) := box19941_13_gram159_rightRows.map Grid.ofRows
private theorem box19941_13_gram159_right_eq : splitChild? row19941Orientation.signs box19941_13_gram158_left 0 0 1 11 (43826215105809) true = box19941_13_gram159_right := by decide +kernel

private def box19941_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram159_left.bind (run row19941Orientation.signs 5 0x10b3b052b253b231b031))).map Grid.toRows)
private def box19941_13_gram160_run0 : Option (Grid 12) := box19941_13_gram160_run0Rows.map Grid.ofRows
private theorem box19941_13_gram160_run0_eq : (box19941_13_gram159_left.bind (run row19941Orientation.signs 5 0x10b3b052b253b231b031)) = box19941_13_gram160_run0 := by decide +kernel

private theorem box19941_13_gram160_run : box19941_13_gram159_left.bind (run row19941Orientation.signs 5 0x10b3b052b253b231b031) = box19941_13_gram160_run0 :=
  box19941_13_gram160_run0_eq

def box19941_13_gram160 : Tree 12 := .close 5 0x10b3b052b253b231b031
private theorem box19941_13_gram160_checked : box19941_13_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram159_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram160_run (by decide +kernel)

private theorem box19941_13_gram161_run : box19941_13_gram159_right.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram159_right :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram159_right

private def box19941_13_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram159_right 0 0 4 11 (43826215105809) false).map Grid.toRows)
private def box19941_13_gram161_left : Option (Grid 12) := box19941_13_gram161_leftRows.map Grid.ofRows
private theorem box19941_13_gram161_left_eq : splitChild? row19941Orientation.signs box19941_13_gram159_right 0 0 4 11 (43826215105809) false = box19941_13_gram161_left := by decide +kernel

private def box19941_13_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram159_right 0 0 4 11 (43826215105809) true).map Grid.toRows)
private def box19941_13_gram161_right : Option (Grid 12) := box19941_13_gram161_rightRows.map Grid.ofRows
private theorem box19941_13_gram161_right_eq : splitChild? row19941Orientation.signs box19941_13_gram159_right 0 0 4 11 (43826215105809) true = box19941_13_gram161_right := by decide +kernel

private def box19941_13_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram161_left.bind (run row19941Orientation.signs 3 0xb43143b554b1))).map Grid.toRows)
private def box19941_13_gram162_run0 : Option (Grid 12) := box19941_13_gram162_run0Rows.map Grid.ofRows
private theorem box19941_13_gram162_run0_eq : (box19941_13_gram161_left.bind (run row19941Orientation.signs 3 0xb43143b554b1)) = box19941_13_gram162_run0 := by decide +kernel

private theorem box19941_13_gram162_run : box19941_13_gram161_left.bind (run row19941Orientation.signs 3 0xb43143b554b1) = box19941_13_gram162_run0 :=
  box19941_13_gram162_run0_eq

def box19941_13_gram162 : Tree 12 := .close 3 0xb43143b554b1
private theorem box19941_13_gram162_checked : box19941_13_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram161_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram162_run (by decide +kernel)

private def box19941_13_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram161_right.bind (run row19941Orientation.signs 4 0x704343b143b554b1))).map Grid.toRows)
private def box19941_13_gram163_run0 : Option (Grid 12) := box19941_13_gram163_run0Rows.map Grid.ofRows
private theorem box19941_13_gram163_run0_eq : (box19941_13_gram161_right.bind (run row19941Orientation.signs 4 0x704343b143b554b1)) = box19941_13_gram163_run0 := by decide +kernel

private theorem box19941_13_gram163_run : box19941_13_gram161_right.bind (run row19941Orientation.signs 4 0x704343b143b554b1) = box19941_13_gram163_run0 :=
  box19941_13_gram163_run0_eq

def box19941_13_gram163 : Tree 12 := .close 4 0x704343b143b554b1
private theorem box19941_13_gram163_checked : box19941_13_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram161_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram163_run (by decide +kernel)

def box19941_13_gram161 : Tree 12 := .split 0 0x0 4 11 (43826215105809) box19941_13_gram162 box19941_13_gram163
private theorem box19941_13_gram161_checked : box19941_13_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram159_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram161_run box19941_13_gram161_left_eq box19941_13_gram161_right_eq box19941_13_gram162_checked box19941_13_gram163_checked

def box19941_13_gram159 : Tree 12 := .split 0 0x0 1 11 (43826215105809) box19941_13_gram160 box19941_13_gram161
private theorem box19941_13_gram159_checked : box19941_13_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram158_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram159_run box19941_13_gram159_left_eq box19941_13_gram159_right_eq box19941_13_gram160_checked box19941_13_gram161_checked

private theorem box19941_13_gram164_run : box19941_13_gram158_right.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram158_right :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram158_right

private def box19941_13_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram158_right 0 0 1 11 (43826215105809) false).map Grid.toRows)
private def box19941_13_gram164_left : Option (Grid 12) := box19941_13_gram164_leftRows.map Grid.ofRows
private theorem box19941_13_gram164_left_eq : splitChild? row19941Orientation.signs box19941_13_gram158_right 0 0 1 11 (43826215105809) false = box19941_13_gram164_left := by decide +kernel

private def box19941_13_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram158_right 0 0 1 11 (43826215105809) true).map Grid.toRows)
private def box19941_13_gram164_right : Option (Grid 12) := box19941_13_gram164_rightRows.map Grid.ofRows
private theorem box19941_13_gram164_right_eq : splitChild? row19941Orientation.signs box19941_13_gram158_right 0 0 1 11 (43826215105809) true = box19941_13_gram164_right := by decide +kernel

private def box19941_13_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram164_left.bind (run row19941Orientation.signs 5 0x10b3b052b253b231b031))).map Grid.toRows)
private def box19941_13_gram165_run0 : Option (Grid 12) := box19941_13_gram165_run0Rows.map Grid.ofRows
private theorem box19941_13_gram165_run0_eq : (box19941_13_gram164_left.bind (run row19941Orientation.signs 5 0x10b3b052b253b231b031)) = box19941_13_gram165_run0 := by decide +kernel

private theorem box19941_13_gram165_run : box19941_13_gram164_left.bind (run row19941Orientation.signs 5 0x10b3b052b253b231b031) = box19941_13_gram165_run0 :=
  box19941_13_gram165_run0_eq

def box19941_13_gram165 : Tree 12 := .close 5 0x10b3b052b253b231b031
private theorem box19941_13_gram165_checked : box19941_13_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram164_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram165_run (by decide +kernel)

private def box19941_13_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram164_right.bind (run row19941Orientation.signs 3 0x405154b1b051))).map Grid.toRows)
private def box19941_13_gram166_run0 : Option (Grid 12) := box19941_13_gram166_run0Rows.map Grid.ofRows
private theorem box19941_13_gram166_run0_eq : (box19941_13_gram164_right.bind (run row19941Orientation.signs 3 0x405154b1b051)) = box19941_13_gram166_run0 := by decide +kernel

private theorem box19941_13_gram166_run : box19941_13_gram164_right.bind (run row19941Orientation.signs 3 0x405154b1b051) = box19941_13_gram166_run0 :=
  box19941_13_gram166_run0_eq

private def box19941_13_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram166_run0 0 0 3 11 (-90268420643306) false).map Grid.toRows)
private def box19941_13_gram166_left : Option (Grid 12) := box19941_13_gram166_leftRows.map Grid.ofRows
private theorem box19941_13_gram166_left_eq : splitChild? row19941Orientation.signs box19941_13_gram166_run0 0 0 3 11 (-90268420643306) false = box19941_13_gram166_left := by decide +kernel

private def box19941_13_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram166_run0 0 0 3 11 (-90268420643306) true).map Grid.toRows)
private def box19941_13_gram166_right : Option (Grid 12) := box19941_13_gram166_rightRows.map Grid.ofRows
private theorem box19941_13_gram166_right_eq : splitChild? row19941Orientation.signs box19941_13_gram166_run0 0 0 3 11 (-90268420643306) true = box19941_13_gram166_right := by decide +kernel

private theorem box19941_13_gram167_run : box19941_13_gram166_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram166_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram166_left

private def box19941_13_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram166_left 0 0 4 11 (90268420643304) false).map Grid.toRows)
private def box19941_13_gram167_left : Option (Grid 12) := box19941_13_gram167_leftRows.map Grid.ofRows
private theorem box19941_13_gram167_left_eq : splitChild? row19941Orientation.signs box19941_13_gram166_left 0 0 4 11 (90268420643304) false = box19941_13_gram167_left := by decide +kernel

private def box19941_13_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram166_left 0 0 4 11 (90268420643304) true).map Grid.toRows)
private def box19941_13_gram167_right : Option (Grid 12) := box19941_13_gram167_rightRows.map Grid.ofRows
private theorem box19941_13_gram167_right_eq : splitChild? row19941Orientation.signs box19941_13_gram166_left 0 0 4 11 (90268420643304) true = box19941_13_gram167_right := by decide +kernel

private def box19941_13_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram167_left.bind (run row19941Orientation.signs 22 0x10b3b07370b1b7a1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a4743043b5a1b474b154b1))).map Grid.toRows)
private def box19941_13_gram168_run0 : Option (Grid 12) := box19941_13_gram168_run0Rows.map Grid.ofRows
private theorem box19941_13_gram168_run0_eq : (box19941_13_gram167_left.bind (run row19941Orientation.signs 22 0x10b3b07370b1b7a1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a4743043b5a1b474b154b1)) = box19941_13_gram168_run0 := by decide +kernel

private theorem box19941_13_gram168_run : box19941_13_gram167_left.bind (run row19941Orientation.signs 22 0x10b3b07370b1b7a1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a4743043b5a1b474b154b1) = box19941_13_gram168_run0 :=
  box19941_13_gram168_run0_eq

def box19941_13_gram168 : Tree 12 := .close 22 0x10b3b07370b1b7a1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a474b1b7a4743043b5a1b474b154b1
private theorem box19941_13_gram168_checked : box19941_13_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram167_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram168_run (by decide +kernel)

private def box19941_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram167_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_13_gram169_run0 : Option (Grid 12) := box19941_13_gram169_run0Rows.map Grid.ofRows
private theorem box19941_13_gram169_run0_eq : (box19941_13_gram167_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4)) = box19941_13_gram169_run0 := by decide +kernel

private theorem box19941_13_gram169_run : box19941_13_gram167_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4) = box19941_13_gram169_run0 :=
  box19941_13_gram169_run0_eq

def box19941_13_gram169 : Tree 12 := .close 5 0x10b3b07370b1b7a1a1b4
private theorem box19941_13_gram169_checked : box19941_13_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram167_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram169_run (by decide +kernel)

def box19941_13_gram167 : Tree 12 := .split 0 0x0 4 11 (90268420643304) box19941_13_gram168 box19941_13_gram169
private theorem box19941_13_gram167_checked : box19941_13_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram166_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram167_run box19941_13_gram167_left_eq box19941_13_gram167_right_eq box19941_13_gram168_checked box19941_13_gram169_checked

private def box19941_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram166_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_13_gram170_run0 : Option (Grid 12) := box19941_13_gram170_run0Rows.map Grid.ofRows
private theorem box19941_13_gram170_run0_eq : (box19941_13_gram166_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_13_gram170_run0 := by decide +kernel

private theorem box19941_13_gram170_run : box19941_13_gram166_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_13_gram170_run0 :=
  box19941_13_gram170_run0_eq

def box19941_13_gram170 : Tree 12 := .close 1 0xb031
private theorem box19941_13_gram170_checked : box19941_13_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram166_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram170_run (by decide +kernel)

def box19941_13_gram166 : Tree 12 := .split 3 0x405154b1b051 3 11 (-90268420643306) box19941_13_gram167 box19941_13_gram170
private theorem box19941_13_gram166_checked : box19941_13_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram164_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram166_run box19941_13_gram166_left_eq box19941_13_gram166_right_eq box19941_13_gram167_checked box19941_13_gram170_checked

def box19941_13_gram164 : Tree 12 := .split 0 0x0 1 11 (43826215105809) box19941_13_gram165 box19941_13_gram166
private theorem box19941_13_gram164_checked : box19941_13_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram158_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram164_run box19941_13_gram164_left_eq box19941_13_gram164_right_eq box19941_13_gram165_checked box19941_13_gram166_checked

def box19941_13_gram158 : Tree 12 := .split 0 0x0 4 11 (67047317874557) box19941_13_gram159 box19941_13_gram164
private theorem box19941_13_gram158_checked : box19941_13_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram157_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram158_run box19941_13_gram158_left_eq box19941_13_gram158_right_eq box19941_13_gram159_checked box19941_13_gram164_checked

private theorem box19941_13_gram171_run : box19941_13_gram157_right.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram157_right :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram157_right

private def box19941_13_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram157_right 0 0 4 11 (67047317874557) false).map Grid.toRows)
private def box19941_13_gram171_left : Option (Grid 12) := box19941_13_gram171_leftRows.map Grid.ofRows
private theorem box19941_13_gram171_left_eq : splitChild? row19941Orientation.signs box19941_13_gram157_right 0 0 4 11 (67047317874557) false = box19941_13_gram171_left := by decide +kernel

private def box19941_13_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram157_right 0 0 4 11 (67047317874557) true).map Grid.toRows)
private def box19941_13_gram171_right : Option (Grid 12) := box19941_13_gram171_rightRows.map Grid.ofRows
private theorem box19941_13_gram171_right_eq : splitChild? row19941Orientation.signs box19941_13_gram157_right 0 0 4 11 (67047317874557) true = box19941_13_gram171_right := by decide +kernel

private theorem box19941_13_gram172_run : box19941_13_gram171_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram171_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram171_left

private def box19941_13_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram171_left 0 0 1 11 (90268420643304) false).map Grid.toRows)
private def box19941_13_gram172_left : Option (Grid 12) := box19941_13_gram172_leftRows.map Grid.ofRows
private theorem box19941_13_gram172_left_eq : splitChild? row19941Orientation.signs box19941_13_gram171_left 0 0 1 11 (90268420643304) false = box19941_13_gram172_left := by decide +kernel

private def box19941_13_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram171_left 0 0 1 11 (90268420643304) true).map Grid.toRows)
private def box19941_13_gram172_right : Option (Grid 12) := box19941_13_gram172_rightRows.map Grid.ofRows
private theorem box19941_13_gram172_right_eq : splitChild? row19941Orientation.signs box19941_13_gram171_left 0 0 1 11 (90268420643304) true = box19941_13_gram172_right := by decide +kernel

private def box19941_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram172_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_13_gram173_run0 : Option (Grid 12) := box19941_13_gram173_run0Rows.map Grid.ofRows
private theorem box19941_13_gram173_run0_eq : (box19941_13_gram172_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_13_gram173_run0 := by decide +kernel

private theorem box19941_13_gram173_run : box19941_13_gram172_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_13_gram173_run0 :=
  box19941_13_gram173_run0_eq

private def box19941_13_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram173_run0 0 0 3 11 (-90268420643306) false).map Grid.toRows)
private def box19941_13_gram173_left : Option (Grid 12) := box19941_13_gram173_leftRows.map Grid.ofRows
private theorem box19941_13_gram173_left_eq : splitChild? row19941Orientation.signs box19941_13_gram173_run0 0 0 3 11 (-90268420643306) false = box19941_13_gram173_left := by decide +kernel

private def box19941_13_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram173_run0 0 0 3 11 (-90268420643306) true).map Grid.toRows)
private def box19941_13_gram173_right : Option (Grid 12) := box19941_13_gram173_rightRows.map Grid.ofRows
private theorem box19941_13_gram173_right_eq : splitChild? row19941Orientation.signs box19941_13_gram173_run0 0 0 3 11 (-90268420643306) true = box19941_13_gram173_right := by decide +kernel

private def box19941_13_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram173_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_13_gram174_run0 : Option (Grid 12) := box19941_13_gram174_run0Rows.map Grid.ofRows
private theorem box19941_13_gram174_run0_eq : (box19941_13_gram173_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_13_gram174_run0 := by decide +kernel

private theorem box19941_13_gram174_run : box19941_13_gram173_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_13_gram174_run0 :=
  box19941_13_gram174_run0_eq

private def box19941_13_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram174_run0 0 0 4 11 (43826215105809) false).map Grid.toRows)
private def box19941_13_gram174_left : Option (Grid 12) := box19941_13_gram174_leftRows.map Grid.ofRows
private theorem box19941_13_gram174_left_eq : splitChild? row19941Orientation.signs box19941_13_gram174_run0 0 0 4 11 (43826215105809) false = box19941_13_gram174_left := by decide +kernel

private def box19941_13_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram174_run0 0 0 4 11 (43826215105809) true).map Grid.toRows)
private def box19941_13_gram174_right : Option (Grid 12) := box19941_13_gram174_rightRows.map Grid.ofRows
private theorem box19941_13_gram174_right_eq : splitChild? row19941Orientation.signs box19941_13_gram174_run0 0 0 4 11 (43826215105809) true = box19941_13_gram174_right := by decide +kernel

private def box19941_13_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram174_left.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_13_gram175_run0 : Option (Grid 12) := box19941_13_gram175_run0Rows.map Grid.ofRows
private theorem box19941_13_gram175_run0_eq : (box19941_13_gram174_left.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_13_gram175_run0 := by decide +kernel

private theorem box19941_13_gram175_run : box19941_13_gram174_left.bind (run row19941Orientation.signs 1 0x43ba) = box19941_13_gram175_run0 :=
  box19941_13_gram175_run0_eq

private def box19941_13_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram175_run0 0 0 1 11 (78657869258930) false).map Grid.toRows)
private def box19941_13_gram175_left : Option (Grid 12) := box19941_13_gram175_leftRows.map Grid.ofRows
private theorem box19941_13_gram175_left_eq : splitChild? row19941Orientation.signs box19941_13_gram175_run0 0 0 1 11 (78657869258930) false = box19941_13_gram175_left := by decide +kernel

private def box19941_13_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram175_run0 0 0 1 11 (78657869258930) true).map Grid.toRows)
private def box19941_13_gram175_right : Option (Grid 12) := box19941_13_gram175_rightRows.map Grid.ofRows
private theorem box19941_13_gram175_right_eq : splitChild? row19941Orientation.signs box19941_13_gram175_run0 0 0 1 11 (78657869258930) true = box19941_13_gram175_right := by decide +kernel

private def box19941_13_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram175_left.bind (run row19941Orientation.signs 4 0xb45354b153b143b1))).map Grid.toRows)
private def box19941_13_gram176_run0 : Option (Grid 12) := box19941_13_gram176_run0Rows.map Grid.ofRows
private theorem box19941_13_gram176_run0_eq : (box19941_13_gram175_left.bind (run row19941Orientation.signs 4 0xb45354b153b143b1)) = box19941_13_gram176_run0 := by decide +kernel

private theorem box19941_13_gram176_run : box19941_13_gram175_left.bind (run row19941Orientation.signs 4 0xb45354b153b143b1) = box19941_13_gram176_run0 :=
  box19941_13_gram176_run0_eq

def box19941_13_gram176 : Tree 12 := .close 4 0xb45354b153b143b1
private theorem box19941_13_gram176_checked : box19941_13_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram175_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram176_run (by decide +kernel)

private def box19941_13_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram175_right.bind (run row19941Orientation.signs 29 0xa365a5b365a3a65353626532a5b1a35163203210a1b521b5a5b3b253536260526532a341504140312130321043b521b5a5b4a1b4b25354b1b251))).map Grid.toRows)
private def box19941_13_gram177_run0 : Option (Grid 12) := box19941_13_gram177_run0Rows.map Grid.ofRows
private theorem box19941_13_gram177_run0_eq : (box19941_13_gram175_right.bind (run row19941Orientation.signs 29 0xa365a5b365a3a65353626532a5b1a35163203210a1b521b5a5b3b253536260526532a341504140312130321043b521b5a5b4a1b4b25354b1b251)) = box19941_13_gram177_run0 := by decide +kernel

private theorem box19941_13_gram177_run : box19941_13_gram175_right.bind (run row19941Orientation.signs 29 0xa365a5b365a3a65353626532a5b1a35163203210a1b521b5a5b3b253536260526532a341504140312130321043b521b5a5b4a1b4b25354b1b251) = box19941_13_gram177_run0 :=
  box19941_13_gram177_run0_eq

def box19941_13_gram177 : Tree 12 := .close 29 0xa365a5b365a3a65353626532a5b1a35163203210a1b521b5a5b3b253536260526532a341504140312130321043b521b5a5b4a1b4b25354b1b251
private theorem box19941_13_gram177_checked : box19941_13_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram175_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram177_run (by decide +kernel)

def box19941_13_gram175 : Tree 12 := .split 1 0x43ba 1 11 (78657869258930) box19941_13_gram176 box19941_13_gram177
private theorem box19941_13_gram175_checked : box19941_13_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram174_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram175_run box19941_13_gram175_left_eq box19941_13_gram175_right_eq box19941_13_gram176_checked box19941_13_gram177_checked

private def box19941_13_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram174_right.bind (run row19941Orientation.signs 5 0x75ba74304351a5b454b1))).map Grid.toRows)
private def box19941_13_gram178_run0 : Option (Grid 12) := box19941_13_gram178_run0Rows.map Grid.ofRows
private theorem box19941_13_gram178_run0_eq : (box19941_13_gram174_right.bind (run row19941Orientation.signs 5 0x75ba74304351a5b454b1)) = box19941_13_gram178_run0 := by decide +kernel

private theorem box19941_13_gram178_run : box19941_13_gram174_right.bind (run row19941Orientation.signs 5 0x75ba74304351a5b454b1) = box19941_13_gram178_run0 :=
  box19941_13_gram178_run0_eq

private def box19941_13_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram178_run0 0 0 4 11 (55436766490183) false).map Grid.toRows)
private def box19941_13_gram178_left : Option (Grid 12) := box19941_13_gram178_leftRows.map Grid.ofRows
private theorem box19941_13_gram178_left_eq : splitChild? row19941Orientation.signs box19941_13_gram178_run0 0 0 4 11 (55436766490183) false = box19941_13_gram178_left := by decide +kernel

private def box19941_13_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram178_run0 0 0 4 11 (55436766490183) true).map Grid.toRows)
private def box19941_13_gram178_right : Option (Grid 12) := box19941_13_gram178_rightRows.map Grid.ofRows
private theorem box19941_13_gram178_right_eq : splitChild? row19941Orientation.signs box19941_13_gram178_run0 0 0 4 11 (55436766490183) true = box19941_13_gram178_right := by decide +kernel

private def box19941_13_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram178_left.bind (run row19941Orientation.signs 32 0x21b5a675b054b2535062b26561b460b4b65464b1b65161b46152653264b1b6a7a6756375a653653263756532637565326375653263756052653250b140b1b730632075bab073605250b17051b73075bab754b073705175ba74a5b754a5b375ba43baa3b5a5b4a3b4b75454b1))).map Grid.toRows)
private def box19941_13_gram179_run0 : Option (Grid 12) := box19941_13_gram179_run0Rows.map Grid.ofRows
private theorem box19941_13_gram179_run0_eq : (box19941_13_gram178_left.bind (run row19941Orientation.signs 32 0x21b5a675b054b2535062b26561b460b4b65464b1b65161b46152653264b1b6a7a6756375a653653263756532637565326375653263756052653250b140b1b730632075bab073605250b17051b73075bab754b073705175ba74a5b754a5b375ba43baa3b5a5b4a3b4b75454b1)) = box19941_13_gram179_run0 := by decide +kernel

private def box19941_13_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram179_run0.bind (run row19941Orientation.signs 22 0x21b5a675b054b2535062b26561b460b4b65464b1b65161b46152653264b1b6a7a6756375a653653263756532))).map Grid.toRows)
private def box19941_13_gram179_run32 : Option (Grid 12) := box19941_13_gram179_run32Rows.map Grid.ofRows
private theorem box19941_13_gram179_run32_eq : (box19941_13_gram179_run0.bind (run row19941Orientation.signs 22 0x21b5a675b054b2535062b26561b460b4b65464b1b65161b46152653264b1b6a7a6756375a653653263756532)) = box19941_13_gram179_run32 := by decide +kernel

private theorem box19941_13_gram179_run : box19941_13_gram178_left.bind (run row19941Orientation.signs 54 0x21b5a675b054b2535062b26561b460b4b65464b1b65161b46152653264b1b6a7a6756375a653653263756532637565326375653263756052653250b140b1b730632075bab073605250b17051b73075bab754b073705175ba74a5b754a5b375ba43baa3b5a5b4a3b4b75454b1) = box19941_13_gram179_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x21b5a675b054b2535062b26561b460b4b65464b1b65161b46152653264b1b6a7a6756375a653653263756532637565326375653263756052653250b140b1b730632075bab073605250b17051b73075bab754b073705175ba74a5b754a5b375ba43baa3b5a5b4a3b4b75454b1 box19941_13_gram179_run0_eq (box19941_13_gram179_run32_eq)

private def box19941_13_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram179_run32 0 0 1 11 (78657869258930) false).map Grid.toRows)
private def box19941_13_gram179_left : Option (Grid 12) := box19941_13_gram179_leftRows.map Grid.ofRows
private theorem box19941_13_gram179_left_eq : splitChild? row19941Orientation.signs box19941_13_gram179_run32 0 0 1 11 (78657869258930) false = box19941_13_gram179_left := by decide +kernel

private def box19941_13_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram179_run32 0 0 1 11 (78657869258930) true).map Grid.toRows)
private def box19941_13_gram179_right : Option (Grid 12) := box19941_13_gram179_rightRows.map Grid.ofRows
private theorem box19941_13_gram179_right_eq : splitChild? row19941Orientation.signs box19941_13_gram179_run32 0 0 1 11 (78657869258930) true = box19941_13_gram179_right := by decide +kernel

private def box19941_13_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram179_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_13_gram180_run0 : Option (Grid 12) := box19941_13_gram180_run0Rows.map Grid.ofRows
private theorem box19941_13_gram180_run0_eq : (box19941_13_gram179_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_13_gram180_run0 := by decide +kernel

private theorem box19941_13_gram180_run : box19941_13_gram179_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_13_gram180_run0 :=
  box19941_13_gram180_run0_eq

def box19941_13_gram180 : Tree 12 := .close 1 0xb031
private theorem box19941_13_gram180_checked : box19941_13_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram179_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram180_run (by decide +kernel)

private def box19941_13_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram179_right.bind (run row19941Orientation.signs 16 0xb1a661a5a675a1b461b4a5b3a563b65353626152653264b1b34163b043b03210))).map Grid.toRows)
private def box19941_13_gram181_run0 : Option (Grid 12) := box19941_13_gram181_run0Rows.map Grid.ofRows
private theorem box19941_13_gram181_run0_eq : (box19941_13_gram179_right.bind (run row19941Orientation.signs 16 0xb1a661a5a675a1b461b4a5b3a563b65353626152653264b1b34163b043b03210)) = box19941_13_gram181_run0 := by decide +kernel

private theorem box19941_13_gram181_run : box19941_13_gram179_right.bind (run row19941Orientation.signs 16 0xb1a661a5a675a1b461b4a5b3a563b65353626152653264b1b34163b043b03210) = box19941_13_gram181_run0 :=
  box19941_13_gram181_run0_eq

def box19941_13_gram181 : Tree 12 := .close 16 0xb1a661a5a675a1b461b4a5b3a563b65353626152653264b1b34163b043b03210
private theorem box19941_13_gram181_checked : box19941_13_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram179_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram181_run (by decide +kernel)

def box19941_13_gram179 : Tree 12 := .split 54 0x21b5a675b054b2535062b26561b460b4b65464b1b65161b46152653264b1b6a7a6756375a653653263756532637565326375653263756052653250b140b1b730632075bab073605250b17051b73075bab754b073705175ba74a5b754a5b375ba43baa3b5a5b4a3b4b75454b1 1 11 (78657869258930) box19941_13_gram180 box19941_13_gram181
private theorem box19941_13_gram179_checked : box19941_13_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram178_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram179_run box19941_13_gram179_left_eq box19941_13_gram179_right_eq box19941_13_gram180_checked box19941_13_gram181_checked

private def box19941_13_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram178_right.bind (run row19941Orientation.signs 32 0x631063ba61baa3b761a763b5a365a6b460b4a6b3b6536152653264b1b671b34163b06370b6a761b460b4a65361526532b7a1b6714371b741637074ba60b46152653264b1b671b741637074ba60b4b671b74174bab6a7a65361526532b741637074bab7546052653250b140b17031637074ba71bab754b073703175ba74ba71bab754705175ba74bab754a5b375ba74baa5b4a3b4a1b4b75474b154b1))).map Grid.toRows)
private def box19941_13_gram182_run0 : Option (Grid 12) := box19941_13_gram182_run0Rows.map Grid.ofRows
private theorem box19941_13_gram182_run0_eq : (box19941_13_gram178_right.bind (run row19941Orientation.signs 32 0x631063ba61baa3b761a763b5a365a6b460b4a6b3b6536152653264b1b671b34163b06370b6a761b460b4a65361526532b7a1b6714371b741637074ba60b46152653264b1b671b741637074ba60b4b671b74174bab6a7a65361526532b741637074bab7546052653250b140b17031637074ba71bab754b073703175ba74ba71bab754705175ba74bab754a5b375ba74baa5b4a3b4a1b4b75474b154b1)) = box19941_13_gram182_run0 := by decide +kernel

private def box19941_13_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram182_run0.bind (run row19941Orientation.signs 32 0x631063ba61baa3b761a763b5a365a6b460b4a6b3b6536152653264b1b671b34163b06370b6a761b460b4a65361526532b7a1b6714371b741637074ba60b46152653264b1b671b741637074ba60b4b671b74174bab6a7a65361526532))).map Grid.toRows)
private def box19941_13_gram182_run32 : Option (Grid 12) := box19941_13_gram182_run32Rows.map Grid.ofRows
private theorem box19941_13_gram182_run32_eq : (box19941_13_gram182_run0.bind (run row19941Orientation.signs 32 0x631063ba61baa3b761a763b5a365a6b460b4a6b3b6536152653264b1b671b34163b06370b6a761b460b4a65361526532b7a1b6714371b741637074ba60b46152653264b1b671b741637074ba60b4b671b74174bab6a7a65361526532)) = box19941_13_gram182_run32 := by decide +kernel

private def box19941_13_gram182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram182_run32.bind (run row19941Orientation.signs 14 0x631063ba61baa3b761a763b5a365a6b460b4a6b3b6536152653264b1))).map Grid.toRows)
private def box19941_13_gram182_run64 : Option (Grid 12) := box19941_13_gram182_run64Rows.map Grid.ofRows
private theorem box19941_13_gram182_run64_eq : (box19941_13_gram182_run32.bind (run row19941Orientation.signs 14 0x631063ba61baa3b761a763b5a365a6b460b4a6b3b6536152653264b1)) = box19941_13_gram182_run64 := by decide +kernel

private theorem box19941_13_gram182_run : box19941_13_gram178_right.bind (run row19941Orientation.signs 78 0x631063ba61baa3b761a763b5a365a6b460b4a6b3b6536152653264b1b671b34163b06370b6a761b460b4a65361526532b7a1b6714371b741637074ba60b46152653264b1b671b741637074ba60b4b671b74174bab6a7a65361526532b741637074bab7546052653250b140b17031637074ba71bab754b073703175ba74ba71bab754705175ba74bab754a5b375ba74baa5b4a3b4a1b4b75474b154b1) = box19941_13_gram182_run64 :=
  run_from_eq row19941Orientation.signs 32 46 0x631063ba61baa3b761a763b5a365a6b460b4a6b3b6536152653264b1b671b34163b06370b6a761b460b4a65361526532b7a1b6714371b741637074ba60b46152653264b1b671b741637074ba60b4b671b74174bab6a7a65361526532b741637074bab7546052653250b140b17031637074ba71bab754b073703175ba74ba71bab754705175ba74bab754a5b375ba74baa5b4a3b4a1b4b75474b154b1 box19941_13_gram182_run0_eq (run_from_eq row19941Orientation.signs 32 14 0x631063ba61baa3b761a763b5a365a6b460b4a6b3b6536152653264b1b671b34163b06370b6a761b460b4a65361526532b7a1b6714371b741637074ba60b46152653264b1b671b741637074ba60b4b671b74174bab6a7a65361526532 box19941_13_gram182_run32_eq (box19941_13_gram182_run64_eq))

def box19941_13_gram182 : Tree 12 := .close 78 0x631063ba61baa3b761a763b5a365a6b460b4a6b3b6536152653264b1b671b34163b06370b6a761b460b4a65361526532b7a1b6714371b741637074ba60b46152653264b1b671b741637074ba60b4b671b74174bab6a7a65361526532b741637074bab7546052653250b140b17031637074ba71bab754b073703175ba74ba71bab754705175ba74bab754a5b375ba74baa5b4a3b4a1b4b75474b154b1
private theorem box19941_13_gram182_checked : box19941_13_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram178_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram182_run (by decide +kernel)

def box19941_13_gram178 : Tree 12 := .split 5 0x75ba74304351a5b454b1 4 11 (55436766490183) box19941_13_gram179 box19941_13_gram182
private theorem box19941_13_gram178_checked : box19941_13_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram174_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram178_run box19941_13_gram178_left_eq box19941_13_gram178_right_eq box19941_13_gram179_checked box19941_13_gram182_checked

def box19941_13_gram174 : Tree 12 := .split 1 0xb731 4 11 (43826215105809) box19941_13_gram175 box19941_13_gram178
private theorem box19941_13_gram174_checked : box19941_13_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram173_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram174_run box19941_13_gram174_left_eq box19941_13_gram174_right_eq box19941_13_gram175_checked box19941_13_gram178_checked

private def box19941_13_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram173_right.bind (run row19941Orientation.signs 3 0xb25353b1b231))).map Grid.toRows)
private def box19941_13_gram183_run0 : Option (Grid 12) := box19941_13_gram183_run0Rows.map Grid.ofRows
private theorem box19941_13_gram183_run0_eq : (box19941_13_gram173_right.bind (run row19941Orientation.signs 3 0xb25353b1b231)) = box19941_13_gram183_run0 := by decide +kernel

private theorem box19941_13_gram183_run : box19941_13_gram173_right.bind (run row19941Orientation.signs 3 0xb25353b1b231) = box19941_13_gram183_run0 :=
  box19941_13_gram183_run0_eq

def box19941_13_gram183 : Tree 12 := .close 3 0xb25353b1b231
private theorem box19941_13_gram183_checked : box19941_13_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram173_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram183_run (by decide +kernel)

def box19941_13_gram173 : Tree 12 := .split 1 0xb051 3 11 (-90268420643306) box19941_13_gram174 box19941_13_gram183
private theorem box19941_13_gram173_checked : box19941_13_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram172_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram173_run box19941_13_gram173_left_eq box19941_13_gram173_right_eq box19941_13_gram174_checked box19941_13_gram183_checked

private def box19941_13_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram172_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_13_gram184_run0 : Option (Grid 12) := box19941_13_gram184_run0Rows.map Grid.ofRows
private theorem box19941_13_gram184_run0_eq : (box19941_13_gram172_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051)) = box19941_13_gram184_run0 := by decide +kernel

private theorem box19941_13_gram184_run : box19941_13_gram172_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051) = box19941_13_gram184_run0 :=
  box19941_13_gram184_run0_eq

private def box19941_13_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram184_run0 0 0 3 11 (-90268420643306) false).map Grid.toRows)
private def box19941_13_gram184_left : Option (Grid 12) := box19941_13_gram184_leftRows.map Grid.ofRows
private theorem box19941_13_gram184_left_eq : splitChild? row19941Orientation.signs box19941_13_gram184_run0 0 0 3 11 (-90268420643306) false = box19941_13_gram184_left := by decide +kernel

private def box19941_13_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram184_run0 0 0 3 11 (-90268420643306) true).map Grid.toRows)
private def box19941_13_gram184_right : Option (Grid 12) := box19941_13_gram184_rightRows.map Grid.ofRows
private theorem box19941_13_gram184_right_eq : splitChild? row19941Orientation.signs box19941_13_gram184_run0 0 0 3 11 (-90268420643306) true = box19941_13_gram184_right := by decide +kernel

private def box19941_13_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram184_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_13_gram185_run0 : Option (Grid 12) := box19941_13_gram185_run0Rows.map Grid.ofRows
private theorem box19941_13_gram185_run0_eq : (box19941_13_gram184_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_13_gram185_run0 := by decide +kernel

private theorem box19941_13_gram185_run : box19941_13_gram184_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_13_gram185_run0 :=
  box19941_13_gram185_run0_eq

private def box19941_13_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram185_run0 0 0 4 11 (43826215105809) false).map Grid.toRows)
private def box19941_13_gram185_left : Option (Grid 12) := box19941_13_gram185_leftRows.map Grid.ofRows
private theorem box19941_13_gram185_left_eq : splitChild? row19941Orientation.signs box19941_13_gram185_run0 0 0 4 11 (43826215105809) false = box19941_13_gram185_left := by decide +kernel

private def box19941_13_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram185_run0 0 0 4 11 (43826215105809) true).map Grid.toRows)
private def box19941_13_gram185_right : Option (Grid 12) := box19941_13_gram185_rightRows.map Grid.ofRows
private theorem box19941_13_gram185_right_eq : splitChild? row19941Orientation.signs box19941_13_gram185_run0 0 0 4 11 (43826215105809) true = box19941_13_gram185_right := by decide +kernel

private def box19941_13_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram185_left.bind (run row19941Orientation.signs 32 0x32a6a2b532a5a365b26565a3b2a3a563a263b653a653653263b060b4b654653264b0b6a763756052a6326532a6306375b7547453a2536532632075ba50b4a054a5b3b7a360526532a341b041a041504140316520a043605243515041403143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_13_gram186_run0 : Option (Grid 12) := box19941_13_gram186_run0Rows.map Grid.ofRows
private theorem box19941_13_gram186_run0_eq : (box19941_13_gram185_left.bind (run row19941Orientation.signs 32 0x32a6a2b532a5a365b26565a3b2a3a563a263b653a653653263b060b4b654653264b0b6a763756052a6326532a6306375b7547453a2536532632075ba50b4a054a5b3b7a360526532a341b041a041504140316520a043605243515041403143baa5b4a1b454b1)) = box19941_13_gram186_run0 := by decide +kernel

private def box19941_13_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram186_run0.bind (run row19941Orientation.signs 19 0x32a6a2b532a5a365b26565a3b2a3a563a263b653a653653263b060b4b654653264b0b6a76375))).map Grid.toRows)
private def box19941_13_gram186_run32 : Option (Grid 12) := box19941_13_gram186_run32Rows.map Grid.ofRows
private theorem box19941_13_gram186_run32_eq : (box19941_13_gram186_run0.bind (run row19941Orientation.signs 19 0x32a6a2b532a5a365b26565a3b2a3a563a263b653a653653263b060b4b654653264b0b6a76375)) = box19941_13_gram186_run32 := by decide +kernel

private theorem box19941_13_gram186_run : box19941_13_gram185_left.bind (run row19941Orientation.signs 51 0x32a6a2b532a5a365b26565a3b2a3a563a263b653a653653263b060b4b654653264b0b6a763756052a6326532a6306375b7547453a2536532632075ba50b4a054a5b3b7a360526532a341b041a041504140316520a043605243515041403143baa5b4a1b454b1) = box19941_13_gram186_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x32a6a2b532a5a365b26565a3b2a3a563a263b653a653653263b060b4b654653264b0b6a763756052a6326532a6306375b7547453a2536532632075ba50b4a054a5b3b7a360526532a341b041a041504140316520a043605243515041403143baa5b4a1b454b1 box19941_13_gram186_run0_eq (box19941_13_gram186_run32_eq)

def box19941_13_gram186 : Tree 12 := .close 51 0x32a6a2b532a5a365b26565a3b2a3a563a263b653a653653263b060b4b654653264b0b6a763756052a6326532a6306375b7547453a2536532632075ba50b4a054a5b3b7a360526532a341b041a041504140316520a043605243515041403143baa5b4a1b454b1
private theorem box19941_13_gram186_checked : box19941_13_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram185_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram186_run (by decide +kernel)

private def box19941_13_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram185_right.bind (run row19941Orientation.signs 32 0x74bab73070b4b754b07374ba70b4b754b07375ba74ba70b4b754b07374ba70b4b75475ba74bab75475ba74bab75475ba74bab75475b4a5b3403175ba74ba43baa5b454b1))).map Grid.toRows)
private def box19941_13_gram187_run0 : Option (Grid 12) := box19941_13_gram187_run0Rows.map Grid.ofRows
private theorem box19941_13_gram187_run0_eq : (box19941_13_gram185_right.bind (run row19941Orientation.signs 32 0x74bab73070b4b754b07374ba70b4b754b07375ba74ba70b4b754b07374ba70b4b75475ba74bab75475ba74bab75475ba74bab75475b4a5b3403175ba74ba43baa5b454b1)) = box19941_13_gram187_run0 := by decide +kernel

private def box19941_13_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram187_run0.bind (run row19941Orientation.signs 2 0x74bab730))).map Grid.toRows)
private def box19941_13_gram187_run32 : Option (Grid 12) := box19941_13_gram187_run32Rows.map Grid.ofRows
private theorem box19941_13_gram187_run32_eq : (box19941_13_gram187_run0.bind (run row19941Orientation.signs 2 0x74bab730)) = box19941_13_gram187_run32 := by decide +kernel

private theorem box19941_13_gram187_run : box19941_13_gram185_right.bind (run row19941Orientation.signs 34 0x74bab73070b4b754b07374ba70b4b754b07375ba74ba70b4b754b07374ba70b4b75475ba74bab75475ba74bab75475ba74bab75475b4a5b3403175ba74ba43baa5b454b1) = box19941_13_gram187_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x74bab73070b4b754b07374ba70b4b754b07375ba74ba70b4b754b07374ba70b4b75475ba74bab75475ba74bab75475ba74bab75475b4a5b3403175ba74ba43baa5b454b1 box19941_13_gram187_run0_eq (box19941_13_gram187_run32_eq)

private def box19941_13_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram187_run32 0 0 1 11 (101878972027678) false).map Grid.toRows)
private def box19941_13_gram187_left : Option (Grid 12) := box19941_13_gram187_leftRows.map Grid.ofRows
private theorem box19941_13_gram187_left_eq : splitChild? row19941Orientation.signs box19941_13_gram187_run32 0 0 1 11 (101878972027678) false = box19941_13_gram187_left := by decide +kernel

private def box19941_13_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram187_run32 0 0 1 11 (101878972027678) true).map Grid.toRows)
private def box19941_13_gram187_right : Option (Grid 12) := box19941_13_gram187_rightRows.map Grid.ofRows
private theorem box19941_13_gram187_right_eq : splitChild? row19941Orientation.signs box19941_13_gram187_run32 0 0 1 11 (101878972027678) true = box19941_13_gram187_right := by decide +kernel

private def box19941_13_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram187_left.bind (run row19941Orientation.signs 32 0x64b0b6a7a6536532b2512130632032102130321074ba21b575b4b2536052653250b1b73021306320321074ba70b3b073a34121b570b4b073b2534351b7302130321074ba21b5a1b470b4b754b07354b1b051))).map Grid.toRows)
private def box19941_13_gram188_run0 : Option (Grid 12) := box19941_13_gram188_run0Rows.map Grid.ofRows
private theorem box19941_13_gram188_run0_eq : (box19941_13_gram187_left.bind (run row19941Orientation.signs 32 0x64b0b6a7a6536532b2512130632032102130321074ba21b575b4b2536052653250b1b73021306320321074ba70b3b073a34121b570b4b073b2534351b7302130321074ba21b5a1b470b4b754b07354b1b051)) = box19941_13_gram188_run0 := by decide +kernel

private def box19941_13_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram188_run0.bind (run row19941Orientation.signs 9 0x64b0b6a7a6536532b2512130632032102130))).map Grid.toRows)
private def box19941_13_gram188_run32 : Option (Grid 12) := box19941_13_gram188_run32Rows.map Grid.ofRows
private theorem box19941_13_gram188_run32_eq : (box19941_13_gram188_run0.bind (run row19941Orientation.signs 9 0x64b0b6a7a6536532b2512130632032102130)) = box19941_13_gram188_run32 := by decide +kernel

private theorem box19941_13_gram188_run : box19941_13_gram187_left.bind (run row19941Orientation.signs 41 0x64b0b6a7a6536532b2512130632032102130321074ba21b575b4b2536052653250b1b73021306320321074ba70b3b073a34121b570b4b073b2534351b7302130321074ba21b5a1b470b4b754b07354b1b051) = box19941_13_gram188_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x64b0b6a7a6536532b2512130632032102130321074ba21b575b4b2536052653250b1b73021306320321074ba70b3b073a34121b570b4b073b2534351b7302130321074ba21b5a1b470b4b754b07354b1b051 box19941_13_gram188_run0_eq (box19941_13_gram188_run32_eq)

private def box19941_13_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram188_run32 0 0 4 11 (55436766490183) false).map Grid.toRows)
private def box19941_13_gram188_left : Option (Grid 12) := box19941_13_gram188_leftRows.map Grid.ofRows
private theorem box19941_13_gram188_left_eq : splitChild? row19941Orientation.signs box19941_13_gram188_run32 0 0 4 11 (55436766490183) false = box19941_13_gram188_left := by decide +kernel

private def box19941_13_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram188_run32 0 0 4 11 (55436766490183) true).map Grid.toRows)
private def box19941_13_gram188_right : Option (Grid 12) := box19941_13_gram188_rightRows.map Grid.ofRows
private theorem box19941_13_gram188_right_eq : splitChild? row19941Orientation.signs box19941_13_gram188_run32 0 0 4 11 (55436766490183) true = box19941_13_gram188_right := by decide +kernel

private def box19941_13_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram188_left.bind (run row19941Orientation.signs 32 0x206565b460b450b4b654b054b6a3b063a65350626532a341403164b063b0b630b6a760b4b754b6324351403164b0b68043ba637575b4a1b48694b75454b184b064b0))).map Grid.toRows)
private def box19941_13_gram189_run0 : Option (Grid 12) := box19941_13_gram189_run0Rows.map Grid.ofRows
private theorem box19941_13_gram189_run0_eq : (box19941_13_gram188_left.bind (run row19941Orientation.signs 32 0x206565b460b450b4b654b054b6a3b063a65350626532a341403164b063b0b630b6a760b4b754b6324351403164b0b68043ba637575b4a1b48694b75454b184b064b0)) = box19941_13_gram189_run0 := by decide +kernel

private def box19941_13_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram189_run0.bind (run row19941Orientation.signs 1 0x2065))).map Grid.toRows)
private def box19941_13_gram189_run32 : Option (Grid 12) := box19941_13_gram189_run32Rows.map Grid.ofRows
private theorem box19941_13_gram189_run32_eq : (box19941_13_gram189_run0.bind (run row19941Orientation.signs 1 0x2065)) = box19941_13_gram189_run32 := by decide +kernel

private theorem box19941_13_gram189_run : box19941_13_gram188_left.bind (run row19941Orientation.signs 33 0x206565b460b450b4b654b054b6a3b063a65350626532a341403164b063b0b630b6a760b4b754b6324351403164b0b68043ba637575b4a1b48694b75454b184b064b0) = box19941_13_gram189_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x206565b460b450b4b654b054b6a3b063a65350626532a341403164b063b0b630b6a760b4b754b6324351403164b0b68043ba637575b4a1b48694b75454b184b064b0 box19941_13_gram189_run0_eq (box19941_13_gram189_run32_eq)

def box19941_13_gram189 : Tree 12 := .close 33 0x206565b460b450b4b654b054b6a3b063a65350626532a341403164b063b0b630b6a760b4b754b6324351403164b0b68043ba637575b4a1b48694b75454b184b064b0
private theorem box19941_13_gram189_checked : box19941_13_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram188_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram189_run (by decide +kernel)

private def box19941_13_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram188_right.bind (run row19941Orientation.signs 29 0xb654b6a3a362653264b063b0b630b6a7a675637560b4b754a653a253653275b1a3414031b68074ba43ba71ba6375a5b475b4a1b4869454b184b0))).map Grid.toRows)
private def box19941_13_gram190_run0 : Option (Grid 12) := box19941_13_gram190_run0Rows.map Grid.ofRows
private theorem box19941_13_gram190_run0_eq : (box19941_13_gram188_right.bind (run row19941Orientation.signs 29 0xb654b6a3a362653264b063b0b630b6a7a675637560b4b754a653a253653275b1a3414031b68074ba43ba71ba6375a5b475b4a1b4869454b184b0)) = box19941_13_gram190_run0 := by decide +kernel

private theorem box19941_13_gram190_run : box19941_13_gram188_right.bind (run row19941Orientation.signs 29 0xb654b6a3a362653264b063b0b630b6a7a675637560b4b754a653a253653275b1a3414031b68074ba43ba71ba6375a5b475b4a1b4869454b184b0) = box19941_13_gram190_run0 :=
  box19941_13_gram190_run0_eq

def box19941_13_gram190 : Tree 12 := .close 29 0xb654b6a3a362653264b063b0b630b6a7a675637560b4b754a653a253653275b1a3414031b68074ba43ba71ba6375a5b475b4a1b4869454b184b0
private theorem box19941_13_gram190_checked : box19941_13_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram188_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram190_run (by decide +kernel)

def box19941_13_gram188 : Tree 12 := .split 41 0x64b0b6a7a6536532b2512130632032102130321074ba21b575b4b2536052653250b1b73021306320321074ba70b3b073a34121b570b4b073b2534351b7302130321074ba21b5a1b470b4b754b07354b1b051 4 11 (55436766490183) box19941_13_gram189 box19941_13_gram190
private theorem box19941_13_gram188_checked : box19941_13_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram187_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram188_run box19941_13_gram188_left_eq box19941_13_gram188_right_eq box19941_13_gram189_checked box19941_13_gram190_checked

private def box19941_13_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram187_right.bind (run row19941Orientation.signs 20 0xb671a65361526532632074ba6052653250b1b7306320b07370b4435174ba605254b150b1b051b731))).map Grid.toRows)
private def box19941_13_gram191_run0 : Option (Grid 12) := box19941_13_gram191_run0Rows.map Grid.ofRows
private theorem box19941_13_gram191_run0_eq : (box19941_13_gram187_right.bind (run row19941Orientation.signs 20 0xb671a65361526532632074ba6052653250b1b7306320b07370b4435174ba605254b150b1b051b731)) = box19941_13_gram191_run0 := by decide +kernel

private theorem box19941_13_gram191_run : box19941_13_gram187_right.bind (run row19941Orientation.signs 20 0xb671a65361526532632074ba6052653250b1b7306320b07370b4435174ba605254b150b1b051b731) = box19941_13_gram191_run0 :=
  box19941_13_gram191_run0_eq

private def box19941_13_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram191_run0 0 0 4 11 (55436766490183) false).map Grid.toRows)
private def box19941_13_gram191_left : Option (Grid 12) := box19941_13_gram191_leftRows.map Grid.ofRows
private theorem box19941_13_gram191_left_eq : splitChild? row19941Orientation.signs box19941_13_gram191_run0 0 0 4 11 (55436766490183) false = box19941_13_gram191_left := by decide +kernel

private def box19941_13_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram191_run0 0 0 4 11 (55436766490183) true).map Grid.toRows)
private def box19941_13_gram191_right : Option (Grid 12) := box19941_13_gram191_rightRows.map Grid.ofRows
private theorem box19941_13_gram191_right_eq : splitChild? row19941Orientation.signs box19941_13_gram191_run0 0 0 4 11 (55436766490183) true = box19941_13_gram191_right := by decide +kernel

private def box19941_13_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram191_left.bind (run row19941Orientation.signs 26 0xa36263b0b630b6a7a675637575b460b4b754a6537453a253605265324351a341b0415041403143bab6a76375a5b475b4a1b454b1))).map Grid.toRows)
private def box19941_13_gram192_run0 : Option (Grid 12) := box19941_13_gram192_run0Rows.map Grid.ofRows
private theorem box19941_13_gram192_run0_eq : (box19941_13_gram191_left.bind (run row19941Orientation.signs 26 0xa36263b0b630b6a7a675637575b460b4b754a6537453a253605265324351a341b0415041403143bab6a76375a5b475b4a1b454b1)) = box19941_13_gram192_run0 := by decide +kernel

private theorem box19941_13_gram192_run : box19941_13_gram191_left.bind (run row19941Orientation.signs 26 0xa36263b0b630b6a7a675637575b460b4b754a6537453a253605265324351a341b0415041403143bab6a76375a5b475b4a1b454b1) = box19941_13_gram192_run0 :=
  box19941_13_gram192_run0_eq

def box19941_13_gram192 : Tree 12 := .close 26 0xa36263b0b630b6a7a675637575b460b4b754a6537453a253605265324351a341b0415041403143bab6a76375a5b475b4a1b454b1
private theorem box19941_13_gram192_checked : box19941_13_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram191_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram192_run (by decide +kernel)

private def box19941_13_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram191_right.bind (run row19941Orientation.signs 13 0x1053536265a7637575b4b754a653653274ba6375a5b475b454b1))).map Grid.toRows)
private def box19941_13_gram193_run0 : Option (Grid 12) := box19941_13_gram193_run0Rows.map Grid.ofRows
private theorem box19941_13_gram193_run0_eq : (box19941_13_gram191_right.bind (run row19941Orientation.signs 13 0x1053536265a7637575b4b754a653653274ba6375a5b475b454b1)) = box19941_13_gram193_run0 := by decide +kernel

private theorem box19941_13_gram193_run : box19941_13_gram191_right.bind (run row19941Orientation.signs 13 0x1053536265a7637575b4b754a653653274ba6375a5b475b454b1) = box19941_13_gram193_run0 :=
  box19941_13_gram193_run0_eq

def box19941_13_gram193 : Tree 12 := .close 13 0x1053536265a7637575b4b754a653653274ba6375a5b475b454b1
private theorem box19941_13_gram193_checked : box19941_13_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram191_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram193_run (by decide +kernel)

def box19941_13_gram191 : Tree 12 := .split 20 0xb671a65361526532632074ba6052653250b1b7306320b07370b4435174ba605254b150b1b051b731 4 11 (55436766490183) box19941_13_gram192 box19941_13_gram193
private theorem box19941_13_gram191_checked : box19941_13_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram187_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram191_run box19941_13_gram191_left_eq box19941_13_gram191_right_eq box19941_13_gram192_checked box19941_13_gram193_checked

def box19941_13_gram187 : Tree 12 := .split 34 0x74bab73070b4b754b07374ba70b4b754b07375ba74ba70b4b754b07374ba70b4b75475ba74bab75475ba74bab75475ba74bab75475b4a5b3403175ba74ba43baa5b454b1 1 11 (101878972027678) box19941_13_gram188 box19941_13_gram191
private theorem box19941_13_gram187_checked : box19941_13_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram185_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram187_run box19941_13_gram187_left_eq box19941_13_gram187_right_eq box19941_13_gram188_checked box19941_13_gram191_checked

def box19941_13_gram185 : Tree 12 := .split 1 0xb731 4 11 (43826215105809) box19941_13_gram186 box19941_13_gram187
private theorem box19941_13_gram185_checked : box19941_13_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram184_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram185_run box19941_13_gram185_left_eq box19941_13_gram185_right_eq box19941_13_gram186_checked box19941_13_gram187_checked

private def box19941_13_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram184_right.bind (run row19941Orientation.signs 22 0xa362a632a35163203210a27621b5a5b3a2b372b3a653b25353626052a532653250212130321021b5a2b3b253))).map Grid.toRows)
private def box19941_13_gram194_run0 : Option (Grid 12) := box19941_13_gram194_run0Rows.map Grid.ofRows
private theorem box19941_13_gram194_run0_eq : (box19941_13_gram184_right.bind (run row19941Orientation.signs 22 0xa362a632a35163203210a27621b5a5b3a2b372b3a653b25353626052a532653250212130321021b5a2b3b253)) = box19941_13_gram194_run0 := by decide +kernel

private theorem box19941_13_gram194_run : box19941_13_gram184_right.bind (run row19941Orientation.signs 22 0xa362a632a35163203210a27621b5a5b3a2b372b3a653b25353626052a532653250212130321021b5a2b3b253) = box19941_13_gram194_run0 :=
  box19941_13_gram194_run0_eq

def box19941_13_gram194 : Tree 12 := .close 22 0xa362a632a35163203210a27621b5a5b3a2b372b3a653b25353626052a532653250212130321021b5a2b3b253
private theorem box19941_13_gram194_checked : box19941_13_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram184_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram194_run (by decide +kernel)

def box19941_13_gram184 : Tree 12 := .split 8 0xa3414351a2b5a1b4b25354b1b251b051 3 11 (-90268420643306) box19941_13_gram185 box19941_13_gram194
private theorem box19941_13_gram184_checked : box19941_13_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram172_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram184_run box19941_13_gram184_left_eq box19941_13_gram184_right_eq box19941_13_gram185_checked box19941_13_gram194_checked

def box19941_13_gram172 : Tree 12 := .split 0 0x0 1 11 (90268420643304) box19941_13_gram173 box19941_13_gram184
private theorem box19941_13_gram172_checked : box19941_13_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram171_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram172_run box19941_13_gram172_left_eq box19941_13_gram172_right_eq box19941_13_gram173_checked box19941_13_gram184_checked

private theorem box19941_13_gram195_run : box19941_13_gram171_right.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram171_right :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram171_right

private def box19941_13_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram171_right 0 0 1 11 (90268420643304) false).map Grid.toRows)
private def box19941_13_gram195_left : Option (Grid 12) := box19941_13_gram195_leftRows.map Grid.ofRows
private theorem box19941_13_gram195_left_eq : splitChild? row19941Orientation.signs box19941_13_gram171_right 0 0 1 11 (90268420643304) false = box19941_13_gram195_left := by decide +kernel

private def box19941_13_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram171_right 0 0 1 11 (90268420643304) true).map Grid.toRows)
private def box19941_13_gram195_right : Option (Grid 12) := box19941_13_gram195_rightRows.map Grid.ofRows
private theorem box19941_13_gram195_right_eq : splitChild? row19941Orientation.signs box19941_13_gram171_right 0 0 1 11 (90268420643304) true = box19941_13_gram195_right := by decide +kernel

private theorem box19941_13_gram196_run : box19941_13_gram195_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram195_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram195_left

private def box19941_13_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram195_left 0 0 3 11 (-90268420643306) false).map Grid.toRows)
private def box19941_13_gram196_left : Option (Grid 12) := box19941_13_gram196_leftRows.map Grid.ofRows
private theorem box19941_13_gram196_left_eq : splitChild? row19941Orientation.signs box19941_13_gram195_left 0 0 3 11 (-90268420643306) false = box19941_13_gram196_left := by decide +kernel

private def box19941_13_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram195_left 0 0 3 11 (-90268420643306) true).map Grid.toRows)
private def box19941_13_gram196_right : Option (Grid 12) := box19941_13_gram196_rightRows.map Grid.ofRows
private theorem box19941_13_gram196_right_eq : splitChild? row19941Orientation.signs box19941_13_gram195_left 0 0 3 11 (-90268420643306) true = box19941_13_gram196_right := by decide +kernel

private def box19941_13_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram196_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_13_gram197_run0 : Option (Grid 12) := box19941_13_gram197_run0Rows.map Grid.ofRows
private theorem box19941_13_gram197_run0_eq : (box19941_13_gram196_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_13_gram197_run0 := by decide +kernel

private theorem box19941_13_gram197_run : box19941_13_gram196_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_13_gram197_run0 :=
  box19941_13_gram197_run0_eq

private def box19941_13_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram197_run0 0 0 4 11 (90268420643304) false).map Grid.toRows)
private def box19941_13_gram197_left : Option (Grid 12) := box19941_13_gram197_leftRows.map Grid.ofRows
private theorem box19941_13_gram197_left_eq : splitChild? row19941Orientation.signs box19941_13_gram197_run0 0 0 4 11 (90268420643304) false = box19941_13_gram197_left := by decide +kernel

private def box19941_13_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram197_run0 0 0 4 11 (90268420643304) true).map Grid.toRows)
private def box19941_13_gram197_right : Option (Grid 12) := box19941_13_gram197_rightRows.map Grid.ofRows
private theorem box19941_13_gram197_right_eq : splitChild? row19941Orientation.signs box19941_13_gram197_run0 0 0 4 11 (90268420643304) true = box19941_13_gram197_right := by decide +kernel

private def box19941_13_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram197_left.bind (run row19941Orientation.signs 27 0xba71b74174ba71bab7a1b74174bab74174ba71bab75475b4b75475ba74bab75475ba74bab75475ba74bab75475baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_13_gram198_run0 : Option (Grid 12) := box19941_13_gram198_run0Rows.map Grid.ofRows
private theorem box19941_13_gram198_run0_eq : (box19941_13_gram197_left.bind (run row19941Orientation.signs 27 0xba71b74174ba71bab7a1b74174bab74174ba71bab75475b4b75475ba74bab75475ba74bab75475ba74bab75475baa5b4a1b474b154b1)) = box19941_13_gram198_run0 := by decide +kernel

private theorem box19941_13_gram198_run : box19941_13_gram197_left.bind (run row19941Orientation.signs 27 0xba71b74174ba71bab7a1b74174bab74174ba71bab75475b4b75475ba74bab75475ba74bab75475ba74bab75475baa5b4a1b474b154b1) = box19941_13_gram198_run0 :=
  box19941_13_gram198_run0_eq

def box19941_13_gram198 : Tree 12 := .close 27 0xba71b74174ba71bab7a1b74174bab74174ba71bab75475b4b75475ba74bab75475ba74bab75475ba74bab75475baa5b4a1b474b154b1
private theorem box19941_13_gram198_checked : box19941_13_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram197_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram198_run (by decide +kernel)

private def box19941_13_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram197_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174baa1b4))).map Grid.toRows)
private def box19941_13_gram199_run0 : Option (Grid 12) := box19941_13_gram199_run0Rows.map Grid.ofRows
private theorem box19941_13_gram199_run0_eq : (box19941_13_gram197_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174baa1b4)) = box19941_13_gram199_run0 := by decide +kernel

private theorem box19941_13_gram199_run : box19941_13_gram197_right.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174baa1b4) = box19941_13_gram199_run0 :=
  box19941_13_gram199_run0_eq

def box19941_13_gram199 : Tree 12 := .close 8 0xb7a474b1b7a1b74174bab74174baa1b4
private theorem box19941_13_gram199_checked : box19941_13_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram197_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram199_run (by decide +kernel)

def box19941_13_gram197 : Tree 12 := .split 2 0x74bab731 4 11 (90268420643304) box19941_13_gram198 box19941_13_gram199
private theorem box19941_13_gram197_checked : box19941_13_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram196_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram197_run box19941_13_gram197_left_eq box19941_13_gram197_right_eq box19941_13_gram198_checked box19941_13_gram199_checked

private def box19941_13_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram196_right.bind (run row19941Orientation.signs 3 0xb25353b1b231))).map Grid.toRows)
private def box19941_13_gram200_run0 : Option (Grid 12) := box19941_13_gram200_run0Rows.map Grid.ofRows
private theorem box19941_13_gram200_run0_eq : (box19941_13_gram196_right.bind (run row19941Orientation.signs 3 0xb25353b1b231)) = box19941_13_gram200_run0 := by decide +kernel

private theorem box19941_13_gram200_run : box19941_13_gram196_right.bind (run row19941Orientation.signs 3 0xb25353b1b231) = box19941_13_gram200_run0 :=
  box19941_13_gram200_run0_eq

def box19941_13_gram200 : Tree 12 := .close 3 0xb25353b1b231
private theorem box19941_13_gram200_checked : box19941_13_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram196_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram200_run (by decide +kernel)

def box19941_13_gram196 : Tree 12 := .split 0 0x0 3 11 (-90268420643306) box19941_13_gram197 box19941_13_gram200
private theorem box19941_13_gram196_checked : box19941_13_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram195_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram196_run box19941_13_gram196_left_eq box19941_13_gram196_right_eq box19941_13_gram197_checked box19941_13_gram200_checked

private def box19941_13_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram195_right.bind (run row19941Orientation.signs 9 0xa354a5b14351a2b5a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_13_gram201_run0 : Option (Grid 12) := box19941_13_gram201_run0Rows.map Grid.ofRows
private theorem box19941_13_gram201_run0_eq : (box19941_13_gram195_right.bind (run row19941Orientation.signs 9 0xa354a5b14351a2b5a1b4b25354b1b251b051)) = box19941_13_gram201_run0 := by decide +kernel

private theorem box19941_13_gram201_run : box19941_13_gram195_right.bind (run row19941Orientation.signs 9 0xa354a5b14351a2b5a1b4b25354b1b251b051) = box19941_13_gram201_run0 :=
  box19941_13_gram201_run0_eq

private def box19941_13_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram201_run0 0 0 3 11 (-90268420643306) false).map Grid.toRows)
private def box19941_13_gram201_left : Option (Grid 12) := box19941_13_gram201_leftRows.map Grid.ofRows
private theorem box19941_13_gram201_left_eq : splitChild? row19941Orientation.signs box19941_13_gram201_run0 0 0 3 11 (-90268420643306) false = box19941_13_gram201_left := by decide +kernel

private def box19941_13_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram201_run0 0 0 3 11 (-90268420643306) true).map Grid.toRows)
private def box19941_13_gram201_right : Option (Grid 12) := box19941_13_gram201_rightRows.map Grid.ofRows
private theorem box19941_13_gram201_right_eq : splitChild? row19941Orientation.signs box19941_13_gram201_run0 0 0 3 11 (-90268420643306) true = box19941_13_gram201_right := by decide +kernel

private def box19941_13_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram201_left.bind (run row19941Orientation.signs 32 0x74bab6a7b74174baa653b74174bab74174bab74174baa3b7b74174ba6532b7416320612074ba6153605250b1b74174bab073b74174ba70b4b74174bab73070b4b0737532708174ba87b381b3b731))).map Grid.toRows)
private def box19941_13_gram202_run0 : Option (Grid 12) := box19941_13_gram202_run0Rows.map Grid.ofRows
private theorem box19941_13_gram202_run0_eq : (box19941_13_gram201_left.bind (run row19941Orientation.signs 32 0x74bab6a7b74174baa653b74174bab74174bab74174baa3b7b74174ba6532b7416320612074ba6153605250b1b74174bab073b74174ba70b4b74174bab73070b4b0737532708174ba87b381b3b731)) = box19941_13_gram202_run0 := by decide +kernel

private def box19941_13_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram202_run0.bind (run row19941Orientation.signs 7 0x74bab6a7b74174baa653b74174ba))).map Grid.toRows)
private def box19941_13_gram202_run32 : Option (Grid 12) := box19941_13_gram202_run32Rows.map Grid.ofRows
private theorem box19941_13_gram202_run32_eq : (box19941_13_gram202_run0.bind (run row19941Orientation.signs 7 0x74bab6a7b74174baa653b74174ba)) = box19941_13_gram202_run32 := by decide +kernel

private theorem box19941_13_gram202_run : box19941_13_gram201_left.bind (run row19941Orientation.signs 39 0x74bab6a7b74174baa653b74174bab74174bab74174baa3b7b74174ba6532b7416320612074ba6153605250b1b74174bab073b74174ba70b4b74174bab73070b4b0737532708174ba87b381b3b731) = box19941_13_gram202_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x74bab6a7b74174baa653b74174bab74174bab74174baa3b7b74174ba6532b7416320612074ba6153605250b1b74174bab073b74174ba70b4b74174bab73070b4b0737532708174ba87b381b3b731 box19941_13_gram202_run0_eq (box19941_13_gram202_run32_eq)

private def box19941_13_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram202_run32 0 0 4 11 (90268420643304) false).map Grid.toRows)
private def box19941_13_gram202_left : Option (Grid 12) := box19941_13_gram202_leftRows.map Grid.ofRows
private theorem box19941_13_gram202_left_eq : splitChild? row19941Orientation.signs box19941_13_gram202_run32 0 0 4 11 (90268420643304) false = box19941_13_gram202_left := by decide +kernel

private def box19941_13_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram202_run32 0 0 4 11 (90268420643304) true).map Grid.toRows)
private def box19941_13_gram202_right : Option (Grid 12) := box19941_13_gram202_rightRows.map Grid.ofRows
private theorem box19941_13_gram202_right_eq : splitChild? row19941Orientation.signs box19941_13_gram202_run32 0 0 4 11 (90268420643304) true = box19941_13_gram202_right := by decide +kernel

private def box19941_13_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram202_left.bind (run row19941Orientation.signs 27 0xb3a7a365a6536532b74163b074baa3b7b6a7637560b4a653b632653264b1b671b74174ba63756532b74174ba6375a5b475b454b1b741))).map Grid.toRows)
private def box19941_13_gram203_run0 : Option (Grid 12) := box19941_13_gram203_run0Rows.map Grid.ofRows
private theorem box19941_13_gram203_run0_eq : (box19941_13_gram202_left.bind (run row19941Orientation.signs 27 0xb3a7a365a6536532b74163b074baa3b7b6a7637560b4a653b632653264b1b671b74174ba63756532b74174ba6375a5b475b454b1b741)) = box19941_13_gram203_run0 := by decide +kernel

private theorem box19941_13_gram203_run : box19941_13_gram202_left.bind (run row19941Orientation.signs 27 0xb3a7a365a6536532b74163b074baa3b7b6a7637560b4a653b632653264b1b671b74174ba63756532b74174ba6375a5b475b454b1b741) = box19941_13_gram203_run0 :=
  box19941_13_gram203_run0_eq

def box19941_13_gram203 : Tree 12 := .close 27 0xb3a7a365a6536532b74163b074baa3b7b6a7637560b4a653b632653264b1b671b74174ba63756532b74174ba6375a5b475b454b1b741
private theorem box19941_13_gram203_checked : box19941_13_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram202_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram203_run (by decide +kernel)

private def box19941_13_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram202_right.bind (run row19941Orientation.signs 24 0xb641b62161b9b6a764a761a761b4b974a674917464b1b671b74174ba71bab6a797b4a1b491a4a974a67464b1b671b741))).map Grid.toRows)
private def box19941_13_gram204_run0 : Option (Grid 12) := box19941_13_gram204_run0Rows.map Grid.ofRows
private theorem box19941_13_gram204_run0_eq : (box19941_13_gram202_right.bind (run row19941Orientation.signs 24 0xb641b62161b9b6a764a761a761b4b974a674917464b1b671b74174ba71bab6a797b4a1b491a4a974a67464b1b671b741)) = box19941_13_gram204_run0 := by decide +kernel

private theorem box19941_13_gram204_run : box19941_13_gram202_right.bind (run row19941Orientation.signs 24 0xb641b62161b9b6a764a761a761b4b974a674917464b1b671b74174ba71bab6a797b4a1b491a4a974a67464b1b671b741) = box19941_13_gram204_run0 :=
  box19941_13_gram204_run0_eq

def box19941_13_gram204 : Tree 12 := .close 24 0xb641b62161b9b6a764a761a761b4b974a674917464b1b671b74174ba71bab6a797b4a1b491a4a974a67464b1b671b741
private theorem box19941_13_gram204_checked : box19941_13_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram202_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram204_run (by decide +kernel)

def box19941_13_gram202 : Tree 12 := .split 39 0x74bab6a7b74174baa653b74174bab74174bab74174baa3b7b74174ba6532b7416320612074ba6153605250b1b74174bab073b74174ba70b4b74174bab73070b4b0737532708174ba87b381b3b731 4 11 (90268420643304) box19941_13_gram203 box19941_13_gram204
private theorem box19941_13_gram202_checked : box19941_13_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram201_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram202_run box19941_13_gram202_left_eq box19941_13_gram202_right_eq box19941_13_gram203_checked box19941_13_gram204_checked

private def box19941_13_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram201_right.bind (run row19941Orientation.signs 24 0x32a7a276a365a5b3a2b372b3a653b25353626532a2b172316320321021b5b25353626052653250212130321021b5b253))).map Grid.toRows)
private def box19941_13_gram205_run0 : Option (Grid 12) := box19941_13_gram205_run0Rows.map Grid.ofRows
private theorem box19941_13_gram205_run0_eq : (box19941_13_gram201_right.bind (run row19941Orientation.signs 24 0x32a7a276a365a5b3a2b372b3a653b25353626532a2b172316320321021b5b25353626052653250212130321021b5b253)) = box19941_13_gram205_run0 := by decide +kernel

private theorem box19941_13_gram205_run : box19941_13_gram201_right.bind (run row19941Orientation.signs 24 0x32a7a276a365a5b3a2b372b3a653b25353626532a2b172316320321021b5b25353626052653250212130321021b5b253) = box19941_13_gram205_run0 :=
  box19941_13_gram205_run0_eq

def box19941_13_gram205 : Tree 12 := .close 24 0x32a7a276a365a5b3a2b372b3a653b25353626532a2b172316320321021b5b25353626052653250212130321021b5b253
private theorem box19941_13_gram205_checked : box19941_13_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram201_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram205_run (by decide +kernel)

def box19941_13_gram201 : Tree 12 := .split 9 0xa354a5b14351a2b5a1b4b25354b1b251b051 3 11 (-90268420643306) box19941_13_gram202 box19941_13_gram205
private theorem box19941_13_gram201_checked : box19941_13_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram195_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram201_run box19941_13_gram201_left_eq box19941_13_gram201_right_eq box19941_13_gram202_checked box19941_13_gram205_checked

def box19941_13_gram195 : Tree 12 := .split 0 0x0 1 11 (90268420643304) box19941_13_gram196 box19941_13_gram201
private theorem box19941_13_gram195_checked : box19941_13_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram171_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram195_run box19941_13_gram195_left_eq box19941_13_gram195_right_eq box19941_13_gram196_checked box19941_13_gram201_checked

def box19941_13_gram171 : Tree 12 := .split 0 0x0 4 11 (67047317874557) box19941_13_gram172 box19941_13_gram195
private theorem box19941_13_gram171_checked : box19941_13_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram157_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram171_run box19941_13_gram171_left_eq box19941_13_gram171_right_eq box19941_13_gram172_checked box19941_13_gram195_checked

def box19941_13_gram157 : Tree 12 := .split 0 0x0 1 11 (67047317874557) box19941_13_gram158 box19941_13_gram171
private theorem box19941_13_gram157_checked : box19941_13_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram156_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram157_run box19941_13_gram157_left_eq box19941_13_gram157_right_eq box19941_13_gram158_checked box19941_13_gram171_checked

private def box19941_13_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram156_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_13_gram206_run0 : Option (Grid 12) := box19941_13_gram206_run0Rows.map Grid.ofRows
private theorem box19941_13_gram206_run0_eq : (box19941_13_gram156_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_13_gram206_run0 := by decide +kernel

private theorem box19941_13_gram206_run : box19941_13_gram156_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_13_gram206_run0 :=
  box19941_13_gram206_run0_eq

def box19941_13_gram206 : Tree 12 := .close 2 0xb253b231
private theorem box19941_13_gram206_checked : box19941_13_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram156_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram206_run (by decide +kernel)

def box19941_13_gram156 : Tree 12 := .split 0 0x0 3 11 (-67047317874558) box19941_13_gram157 box19941_13_gram206
theorem box19941_13_gram156_checked : box19941_13_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram155_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram156_run box19941_13_gram156_left_eq box19941_13_gram156_right_eq box19941_13_gram157_checked box19941_13_gram206_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
