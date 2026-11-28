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
private def box19941_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram1_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_12_gram159_run0 : Option (Grid 12) := box19941_12_gram159_run0Rows.map Grid.ofRows
private theorem box19941_12_gram159_run0_eq : (box19941_12_gram1_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_12_gram159_run0 := by decide +kernel

private theorem box19941_12_gram159_run : box19941_12_gram1_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_12_gram159_run0 :=
  box19941_12_gram159_run0_eq

private def box19941_12_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram159_run0 0 0 4 11 (113126662309777) false).map Grid.toRows)
private def box19941_12_gram159_left : Option (Grid 12) := box19941_12_gram159_leftRows.map Grid.ofRows
private theorem box19941_12_gram159_left_eq : splitChild? row19941Orientation.signs box19941_12_gram159_run0 0 0 4 11 (113126662309777) false = box19941_12_gram159_left := by decide +kernel

private def box19941_12_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram159_run0 0 0 4 11 (113126662309777) true).map Grid.toRows)
private def box19941_12_gram159_right : Option (Grid 12) := box19941_12_gram159_rightRows.map Grid.ofRows
private theorem box19941_12_gram159_right_eq : splitChild? row19941Orientation.signs box19941_12_gram159_run0 0 0 4 11 (113126662309777) true = box19941_12_gram159_right := by decide +kernel

private theorem box19941_12_gram160_run : box19941_12_gram159_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram159_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram159_left

private def box19941_12_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram159_left 0 0 1 11 (66595385197877) false).map Grid.toRows)
private def box19941_12_gram160_left : Option (Grid 12) := box19941_12_gram160_leftRows.map Grid.ofRows
private theorem box19941_12_gram160_left_eq : splitChild? row19941Orientation.signs box19941_12_gram159_left 0 0 1 11 (66595385197877) false = box19941_12_gram160_left := by decide +kernel

private def box19941_12_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram159_left 0 0 1 11 (66595385197877) true).map Grid.toRows)
private def box19941_12_gram160_right : Option (Grid 12) := box19941_12_gram160_rightRows.map Grid.ofRows
private theorem box19941_12_gram160_right_eq : splitChild? row19941Orientation.signs box19941_12_gram159_left 0 0 1 11 (66595385197877) true = box19941_12_gram160_right := by decide +kernel

private theorem box19941_12_gram161_run : box19941_12_gram160_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram160_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram160_left

private def box19941_12_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram160_left 0 0 4 11 (66595385197877) false).map Grid.toRows)
private def box19941_12_gram161_left : Option (Grid 12) := box19941_12_gram161_leftRows.map Grid.ofRows
private theorem box19941_12_gram161_left_eq : splitChild? row19941Orientation.signs box19941_12_gram160_left 0 0 4 11 (66595385197877) false = box19941_12_gram161_left := by decide +kernel

private def box19941_12_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram160_left 0 0 4 11 (66595385197877) true).map Grid.toRows)
private def box19941_12_gram161_right : Option (Grid 12) := box19941_12_gram161_rightRows.map Grid.ofRows
private theorem box19941_12_gram161_right_eq : splitChild? row19941Orientation.signs box19941_12_gram160_left 0 0 4 11 (66595385197877) true = box19941_12_gram161_right := by decide +kernel

private theorem box19941_12_gram162_run : box19941_12_gram161_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram161_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram161_left

private def box19941_12_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram161_left 0 0 3 11 (-76066448316259) false).map Grid.toRows)
private def box19941_12_gram162_left : Option (Grid 12) := box19941_12_gram162_leftRows.map Grid.ofRows
private theorem box19941_12_gram162_left_eq : splitChild? row19941Orientation.signs box19941_12_gram161_left 0 0 3 11 (-76066448316259) false = box19941_12_gram162_left := by decide +kernel

private def box19941_12_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram161_left 0 0 3 11 (-76066448316259) true).map Grid.toRows)
private def box19941_12_gram162_right : Option (Grid 12) := box19941_12_gram162_rightRows.map Grid.ofRows
private theorem box19941_12_gram162_right_eq : splitChild? row19941Orientation.signs box19941_12_gram161_left 0 0 3 11 (-76066448316259) true = box19941_12_gram162_right := by decide +kernel

private theorem box19941_12_gram163_run : box19941_12_gram162_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram162_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram162_left

private def box19941_12_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram162_left 0 0 1 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram163_left : Option (Grid 12) := box19941_12_gram163_leftRows.map Grid.ofRows
private theorem box19941_12_gram163_left_eq : splitChild? row19941Orientation.signs box19941_12_gram162_left 0 0 1 11 (43329746641927) false = box19941_12_gram163_left := by decide +kernel

private def box19941_12_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram162_left 0 0 1 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram163_right : Option (Grid 12) := box19941_12_gram163_rightRows.map Grid.ofRows
private theorem box19941_12_gram163_right_eq : splitChild? row19941Orientation.signs box19941_12_gram162_left 0 0 1 11 (43329746641927) true = box19941_12_gram163_right := by decide +kernel

private def box19941_12_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram163_left.bind (run row19941Orientation.signs 7 0x5362653232515321213032b5b231))).map Grid.toRows)
private def box19941_12_gram164_run0 : Option (Grid 12) := box19941_12_gram164_run0Rows.map Grid.ofRows
private theorem box19941_12_gram164_run0_eq : (box19941_12_gram163_left.bind (run row19941Orientation.signs 7 0x5362653232515321213032b5b231)) = box19941_12_gram164_run0 := by decide +kernel

private theorem box19941_12_gram164_run : box19941_12_gram163_left.bind (run row19941Orientation.signs 7 0x5362653232515321213032b5b231) = box19941_12_gram164_run0 :=
  box19941_12_gram164_run0_eq

def box19941_12_gram164 : Tree 12 := .close 7 0x5362653232515321213032b5b231
private theorem box19941_12_gram164_checked : box19941_12_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram163_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram164_run (by decide +kernel)

private def box19941_12_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram163_right.bind (run row19941Orientation.signs 2 0x437174b1))).map Grid.toRows)
private def box19941_12_gram165_run0 : Option (Grid 12) := box19941_12_gram165_run0Rows.map Grid.ofRows
private theorem box19941_12_gram165_run0_eq : (box19941_12_gram163_right.bind (run row19941Orientation.signs 2 0x437174b1)) = box19941_12_gram165_run0 := by decide +kernel

private theorem box19941_12_gram165_run : box19941_12_gram163_right.bind (run row19941Orientation.signs 2 0x437174b1) = box19941_12_gram165_run0 :=
  box19941_12_gram165_run0_eq

private def box19941_12_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram165_run0 0 0 4 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram165_left : Option (Grid 12) := box19941_12_gram165_leftRows.map Grid.ofRows
private theorem box19941_12_gram165_left_eq : splitChild? row19941Orientation.signs box19941_12_gram165_run0 0 0 4 11 (43329746641927) false = box19941_12_gram165_left := by decide +kernel

private def box19941_12_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram165_run0 0 0 4 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram165_right : Option (Grid 12) := box19941_12_gram165_rightRows.map Grid.ofRows
private theorem box19941_12_gram165_right_eq : splitChild? row19941Orientation.signs box19941_12_gram165_run0 0 0 4 11 (43329746641927) true = box19941_12_gram165_right := by decide +kernel

private def box19941_12_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram165_left.bind (run row19941Orientation.signs 3 0xb45354b143b1))).map Grid.toRows)
private def box19941_12_gram166_run0 : Option (Grid 12) := box19941_12_gram166_run0Rows.map Grid.ofRows
private theorem box19941_12_gram166_run0_eq : (box19941_12_gram165_left.bind (run row19941Orientation.signs 3 0xb45354b143b1)) = box19941_12_gram166_run0 := by decide +kernel

private theorem box19941_12_gram166_run : box19941_12_gram165_left.bind (run row19941Orientation.signs 3 0xb45354b143b1) = box19941_12_gram166_run0 :=
  box19941_12_gram166_run0_eq

def box19941_12_gram166 : Tree 12 := .close 3 0xb45354b143b1
private theorem box19941_12_gram166_checked : box19941_12_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram165_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram166_run (by decide +kernel)

private def box19941_12_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram165_right.bind (run row19941Orientation.signs 4 0x704343b143b554b1))).map Grid.toRows)
private def box19941_12_gram167_run0 : Option (Grid 12) := box19941_12_gram167_run0Rows.map Grid.ofRows
private theorem box19941_12_gram167_run0_eq : (box19941_12_gram165_right.bind (run row19941Orientation.signs 4 0x704343b143b554b1)) = box19941_12_gram167_run0 := by decide +kernel

private theorem box19941_12_gram167_run : box19941_12_gram165_right.bind (run row19941Orientation.signs 4 0x704343b143b554b1) = box19941_12_gram167_run0 :=
  box19941_12_gram167_run0_eq

def box19941_12_gram167 : Tree 12 := .close 4 0x704343b143b554b1
private theorem box19941_12_gram167_checked : box19941_12_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram165_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram167_run (by decide +kernel)

def box19941_12_gram165 : Tree 12 := .split 2 0x437174b1 4 11 (43329746641927) box19941_12_gram166 box19941_12_gram167
private theorem box19941_12_gram165_checked : box19941_12_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram163_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram165_run box19941_12_gram165_left_eq box19941_12_gram165_right_eq box19941_12_gram166_checked box19941_12_gram167_checked

def box19941_12_gram163 : Tree 12 := .split 0 0x0 1 11 (43329746641927) box19941_12_gram164 box19941_12_gram165
private theorem box19941_12_gram163_checked : box19941_12_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram162_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram163_run box19941_12_gram163_left_eq box19941_12_gram163_right_eq box19941_12_gram164_checked box19941_12_gram165_checked

private def box19941_12_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram162_right.bind (run row19941Orientation.signs 4 0xb043b05243b1b231))).map Grid.toRows)
private def box19941_12_gram168_run0 : Option (Grid 12) := box19941_12_gram168_run0Rows.map Grid.ofRows
private theorem box19941_12_gram168_run0_eq : (box19941_12_gram162_right.bind (run row19941Orientation.signs 4 0xb043b05243b1b231)) = box19941_12_gram168_run0 := by decide +kernel

private theorem box19941_12_gram168_run : box19941_12_gram162_right.bind (run row19941Orientation.signs 4 0xb043b05243b1b231) = box19941_12_gram168_run0 :=
  box19941_12_gram168_run0_eq

def box19941_12_gram168 : Tree 12 := .close 4 0xb043b05243b1b231
private theorem box19941_12_gram168_checked : box19941_12_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram162_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram168_run (by decide +kernel)

def box19941_12_gram162 : Tree 12 := .split 0 0x0 3 11 (-76066448316259) box19941_12_gram163 box19941_12_gram168
private theorem box19941_12_gram162_checked : box19941_12_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram161_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram162_run box19941_12_gram162_left_eq box19941_12_gram162_right_eq box19941_12_gram163_checked box19941_12_gram168_checked

private theorem box19941_12_gram169_run : box19941_12_gram161_right.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram161_right :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram161_right

private def box19941_12_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram161_right 0 0 3 11 (-76066448316259) false).map Grid.toRows)
private def box19941_12_gram169_left : Option (Grid 12) := box19941_12_gram169_leftRows.map Grid.ofRows
private theorem box19941_12_gram169_left_eq : splitChild? row19941Orientation.signs box19941_12_gram161_right 0 0 3 11 (-76066448316259) false = box19941_12_gram169_left := by decide +kernel

private def box19941_12_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram161_right 0 0 3 11 (-76066448316259) true).map Grid.toRows)
private def box19941_12_gram169_right : Option (Grid 12) := box19941_12_gram169_rightRows.map Grid.ofRows
private theorem box19941_12_gram169_right_eq : splitChild? row19941Orientation.signs box19941_12_gram161_right 0 0 3 11 (-76066448316259) true = box19941_12_gram169_right := by decide +kernel

private theorem box19941_12_gram170_run : box19941_12_gram169_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram169_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram169_left

private def box19941_12_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram169_left 0 0 4 11 (89861023753827) false).map Grid.toRows)
private def box19941_12_gram170_left : Option (Grid 12) := box19941_12_gram170_leftRows.map Grid.ofRows
private theorem box19941_12_gram170_left_eq : splitChild? row19941Orientation.signs box19941_12_gram169_left 0 0 4 11 (89861023753827) false = box19941_12_gram170_left := by decide +kernel

private def box19941_12_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram169_left 0 0 4 11 (89861023753827) true).map Grid.toRows)
private def box19941_12_gram170_right : Option (Grid 12) := box19941_12_gram170_rightRows.map Grid.ofRows
private theorem box19941_12_gram170_right_eq : splitChild? row19941Orientation.signs box19941_12_gram169_left 0 0 4 11 (89861023753827) true = box19941_12_gram170_right := by decide +kernel

private theorem box19941_12_gram171_run : box19941_12_gram170_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram170_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram170_left

private def box19941_12_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram170_left 0 0 1 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram171_left : Option (Grid 12) := box19941_12_gram171_leftRows.map Grid.ofRows
private theorem box19941_12_gram171_left_eq : splitChild? row19941Orientation.signs box19941_12_gram170_left 0 0 1 11 (43329746641927) false = box19941_12_gram171_left := by decide +kernel

private def box19941_12_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram170_left 0 0 1 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram171_right : Option (Grid 12) := box19941_12_gram171_rightRows.map Grid.ofRows
private theorem box19941_12_gram171_right_eq : splitChild? row19941Orientation.signs box19941_12_gram170_left 0 0 1 11 (43329746641927) true = box19941_12_gram171_right := by decide +kernel

private def box19941_12_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram171_left.bind (run row19941Orientation.signs 7 0x5362653232515321213032b5b231))).map Grid.toRows)
private def box19941_12_gram172_run0 : Option (Grid 12) := box19941_12_gram172_run0Rows.map Grid.ofRows
private theorem box19941_12_gram172_run0_eq : (box19941_12_gram171_left.bind (run row19941Orientation.signs 7 0x5362653232515321213032b5b231)) = box19941_12_gram172_run0 := by decide +kernel

private theorem box19941_12_gram172_run : box19941_12_gram171_left.bind (run row19941Orientation.signs 7 0x5362653232515321213032b5b231) = box19941_12_gram172_run0 :=
  box19941_12_gram172_run0_eq

def box19941_12_gram172 : Tree 12 := .close 7 0x5362653232515321213032b5b231
private theorem box19941_12_gram172_checked : box19941_12_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram171_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram172_run (by decide +kernel)

private def box19941_12_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram171_right.bind (run row19941Orientation.signs 15 0x10b3b07370b1b7a1b7a474b1b7a474b1b7a4743043b5a1b474b154b1b051))).map Grid.toRows)
private def box19941_12_gram173_run0 : Option (Grid 12) := box19941_12_gram173_run0Rows.map Grid.ofRows
private theorem box19941_12_gram173_run0_eq : (box19941_12_gram171_right.bind (run row19941Orientation.signs 15 0x10b3b07370b1b7a1b7a474b1b7a474b1b7a4743043b5a1b474b154b1b051)) = box19941_12_gram173_run0 := by decide +kernel

private theorem box19941_12_gram173_run : box19941_12_gram171_right.bind (run row19941Orientation.signs 15 0x10b3b07370b1b7a1b7a474b1b7a474b1b7a4743043b5a1b474b154b1b051) = box19941_12_gram173_run0 :=
  box19941_12_gram173_run0_eq

def box19941_12_gram173 : Tree 12 := .close 15 0x10b3b07370b1b7a1b7a474b1b7a474b1b7a4743043b5a1b474b154b1b051
private theorem box19941_12_gram173_checked : box19941_12_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram171_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram173_run (by decide +kernel)

def box19941_12_gram171 : Tree 12 := .split 0 0x0 1 11 (43329746641927) box19941_12_gram172 box19941_12_gram173
private theorem box19941_12_gram171_checked : box19941_12_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram170_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram171_run box19941_12_gram171_left_eq box19941_12_gram171_right_eq box19941_12_gram172_checked box19941_12_gram173_checked

private theorem box19941_12_gram174_run : box19941_12_gram170_right.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram170_right :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram170_right

private def box19941_12_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram170_right 0 0 1 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram174_left : Option (Grid 12) := box19941_12_gram174_leftRows.map Grid.ofRows
private theorem box19941_12_gram174_left_eq : splitChild? row19941Orientation.signs box19941_12_gram170_right 0 0 1 11 (43329746641927) false = box19941_12_gram174_left := by decide +kernel

private def box19941_12_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram170_right 0 0 1 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram174_right : Option (Grid 12) := box19941_12_gram174_rightRows.map Grid.ofRows
private theorem box19941_12_gram174_right_eq : splitChild? row19941Orientation.signs box19941_12_gram170_right 0 0 1 11 (43329746641927) true = box19941_12_gram174_right := by decide +kernel

private def box19941_12_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram174_left.bind (run row19941Orientation.signs 7 0x5362653232515321213032b5b231))).map Grid.toRows)
private def box19941_12_gram175_run0 : Option (Grid 12) := box19941_12_gram175_run0Rows.map Grid.ofRows
private theorem box19941_12_gram175_run0_eq : (box19941_12_gram174_left.bind (run row19941Orientation.signs 7 0x5362653232515321213032b5b231)) = box19941_12_gram175_run0 := by decide +kernel

private theorem box19941_12_gram175_run : box19941_12_gram174_left.bind (run row19941Orientation.signs 7 0x5362653232515321213032b5b231) = box19941_12_gram175_run0 :=
  box19941_12_gram175_run0_eq

def box19941_12_gram175 : Tree 12 := .close 7 0x5362653232515321213032b5b231
private theorem box19941_12_gram175_checked : box19941_12_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram174_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram175_run (by decide +kernel)

private def box19941_12_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram174_right.bind (run row19941Orientation.signs 6 0x10b3b07370b1b7a1a1b4b051))).map Grid.toRows)
private def box19941_12_gram176_run0 : Option (Grid 12) := box19941_12_gram176_run0Rows.map Grid.ofRows
private theorem box19941_12_gram176_run0_eq : (box19941_12_gram174_right.bind (run row19941Orientation.signs 6 0x10b3b07370b1b7a1a1b4b051)) = box19941_12_gram176_run0 := by decide +kernel

private theorem box19941_12_gram176_run : box19941_12_gram174_right.bind (run row19941Orientation.signs 6 0x10b3b07370b1b7a1a1b4b051) = box19941_12_gram176_run0 :=
  box19941_12_gram176_run0_eq

def box19941_12_gram176 : Tree 12 := .close 6 0x10b3b07370b1b7a1a1b4b051
private theorem box19941_12_gram176_checked : box19941_12_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram174_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram176_run (by decide +kernel)

def box19941_12_gram174 : Tree 12 := .split 0 0x0 1 11 (43329746641927) box19941_12_gram175 box19941_12_gram176
private theorem box19941_12_gram174_checked : box19941_12_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram170_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram174_run box19941_12_gram174_left_eq box19941_12_gram174_right_eq box19941_12_gram175_checked box19941_12_gram176_checked

def box19941_12_gram170 : Tree 12 := .split 0 0x0 4 11 (89861023753827) box19941_12_gram171 box19941_12_gram174
private theorem box19941_12_gram170_checked : box19941_12_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram169_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram170_run box19941_12_gram170_left_eq box19941_12_gram170_right_eq box19941_12_gram171_checked box19941_12_gram174_checked

private def box19941_12_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram169_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_12_gram177_run0 : Option (Grid 12) := box19941_12_gram177_run0Rows.map Grid.ofRows
private theorem box19941_12_gram177_run0_eq : (box19941_12_gram169_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_12_gram177_run0 := by decide +kernel

private theorem box19941_12_gram177_run : box19941_12_gram169_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_12_gram177_run0 :=
  box19941_12_gram177_run0_eq

def box19941_12_gram177 : Tree 12 := .close 2 0xb253b231
private theorem box19941_12_gram177_checked : box19941_12_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram169_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram177_run (by decide +kernel)

def box19941_12_gram169 : Tree 12 := .split 0 0x0 3 11 (-76066448316259) box19941_12_gram170 box19941_12_gram177
private theorem box19941_12_gram169_checked : box19941_12_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram161_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram169_run box19941_12_gram169_left_eq box19941_12_gram169_right_eq box19941_12_gram170_checked box19941_12_gram177_checked

def box19941_12_gram161 : Tree 12 := .split 0 0x0 4 11 (66595385197877) box19941_12_gram162 box19941_12_gram169
private theorem box19941_12_gram161_checked : box19941_12_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram160_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram161_run box19941_12_gram161_left_eq box19941_12_gram161_right_eq box19941_12_gram162_checked box19941_12_gram169_checked

private theorem box19941_12_gram178_run : box19941_12_gram160_right.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram160_right :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram160_right

private def box19941_12_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram160_right 0 0 3 11 (-66595385197878) false).map Grid.toRows)
private def box19941_12_gram178_left : Option (Grid 12) := box19941_12_gram178_leftRows.map Grid.ofRows
private theorem box19941_12_gram178_left_eq : splitChild? row19941Orientation.signs box19941_12_gram160_right 0 0 3 11 (-66595385197878) false = box19941_12_gram178_left := by decide +kernel

private def box19941_12_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram160_right 0 0 3 11 (-66595385197878) true).map Grid.toRows)
private def box19941_12_gram178_right : Option (Grid 12) := box19941_12_gram178_rightRows.map Grid.ofRows
private theorem box19941_12_gram178_right_eq : splitChild? row19941Orientation.signs box19941_12_gram160_right 0 0 3 11 (-66595385197878) true = box19941_12_gram178_right := by decide +kernel

private theorem box19941_12_gram179_run : box19941_12_gram178_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram178_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram178_left

private def box19941_12_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram178_left 0 0 4 11 (66595385197877) false).map Grid.toRows)
private def box19941_12_gram179_left : Option (Grid 12) := box19941_12_gram179_leftRows.map Grid.ofRows
private theorem box19941_12_gram179_left_eq : splitChild? row19941Orientation.signs box19941_12_gram178_left 0 0 4 11 (66595385197877) false = box19941_12_gram179_left := by decide +kernel

private def box19941_12_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram178_left 0 0 4 11 (66595385197877) true).map Grid.toRows)
private def box19941_12_gram179_right : Option (Grid 12) := box19941_12_gram179_rightRows.map Grid.ofRows
private theorem box19941_12_gram179_right_eq : splitChild? row19941Orientation.signs box19941_12_gram178_left 0 0 4 11 (66595385197877) true = box19941_12_gram179_right := by decide +kernel

private theorem box19941_12_gram180_run : box19941_12_gram179_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram179_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram179_left

private def box19941_12_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram179_left 0 0 1 11 (89861023753827) false).map Grid.toRows)
private def box19941_12_gram180_left : Option (Grid 12) := box19941_12_gram180_leftRows.map Grid.ofRows
private theorem box19941_12_gram180_left_eq : splitChild? row19941Orientation.signs box19941_12_gram179_left 0 0 1 11 (89861023753827) false = box19941_12_gram180_left := by decide +kernel

private def box19941_12_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram179_left 0 0 1 11 (89861023753827) true).map Grid.toRows)
private def box19941_12_gram180_right : Option (Grid 12) := box19941_12_gram180_rightRows.map Grid.ofRows
private theorem box19941_12_gram180_right_eq : splitChild? row19941Orientation.signs box19941_12_gram179_left 0 0 1 11 (89861023753827) true = box19941_12_gram180_right := by decide +kernel

private theorem box19941_12_gram181_run : box19941_12_gram180_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram180_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram180_left

private def box19941_12_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram180_left 0 0 3 11 (-89861023753828) false).map Grid.toRows)
private def box19941_12_gram181_left : Option (Grid 12) := box19941_12_gram181_leftRows.map Grid.ofRows
private theorem box19941_12_gram181_left_eq : splitChild? row19941Orientation.signs box19941_12_gram180_left 0 0 3 11 (-89861023753828) false = box19941_12_gram181_left := by decide +kernel

private def box19941_12_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram180_left 0 0 3 11 (-89861023753828) true).map Grid.toRows)
private def box19941_12_gram181_right : Option (Grid 12) := box19941_12_gram181_rightRows.map Grid.ofRows
private theorem box19941_12_gram181_right_eq : splitChild? row19941Orientation.signs box19941_12_gram180_left 0 0 3 11 (-89861023753828) true = box19941_12_gram181_right := by decide +kernel

private theorem box19941_12_gram182_run : box19941_12_gram181_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram181_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram181_left

private def box19941_12_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram181_left 0 0 4 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram182_left : Option (Grid 12) := box19941_12_gram182_leftRows.map Grid.ofRows
private theorem box19941_12_gram182_left_eq : splitChild? row19941Orientation.signs box19941_12_gram181_left 0 0 4 11 (43329746641927) false = box19941_12_gram182_left := by decide +kernel

private def box19941_12_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram181_left 0 0 4 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram182_right : Option (Grid 12) := box19941_12_gram182_rightRows.map Grid.ofRows
private theorem box19941_12_gram182_right_eq : splitChild? row19941Orientation.signs box19941_12_gram181_left 0 0 4 11 (43329746641927) true = box19941_12_gram182_right := by decide +kernel

private def box19941_12_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram182_left.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_12_gram183_run0 : Option (Grid 12) := box19941_12_gram183_run0Rows.map Grid.ofRows
private theorem box19941_12_gram183_run0_eq : (box19941_12_gram182_left.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_12_gram183_run0 := by decide +kernel

private theorem box19941_12_gram183_run : box19941_12_gram182_left.bind (run row19941Orientation.signs 1 0x43ba) = box19941_12_gram183_run0 :=
  box19941_12_gram183_run0_eq

private def box19941_12_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram183_run0 0 0 1 11 (78228204475852) false).map Grid.toRows)
private def box19941_12_gram183_left : Option (Grid 12) := box19941_12_gram183_leftRows.map Grid.ofRows
private theorem box19941_12_gram183_left_eq : splitChild? row19941Orientation.signs box19941_12_gram183_run0 0 0 1 11 (78228204475852) false = box19941_12_gram183_left := by decide +kernel

private def box19941_12_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram183_run0 0 0 1 11 (78228204475852) true).map Grid.toRows)
private def box19941_12_gram183_right : Option (Grid 12) := box19941_12_gram183_rightRows.map Grid.ofRows
private theorem box19941_12_gram183_right_eq : splitChild? row19941Orientation.signs box19941_12_gram183_run0 0 0 1 11 (78228204475852) true = box19941_12_gram183_right := by decide +kernel

private def box19941_12_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram183_left.bind (run row19941Orientation.signs 4 0xb45354b153b143b1))).map Grid.toRows)
private def box19941_12_gram184_run0 : Option (Grid 12) := box19941_12_gram184_run0Rows.map Grid.ofRows
private theorem box19941_12_gram184_run0_eq : (box19941_12_gram183_left.bind (run row19941Orientation.signs 4 0xb45354b153b143b1)) = box19941_12_gram184_run0 := by decide +kernel

private theorem box19941_12_gram184_run : box19941_12_gram183_left.bind (run row19941Orientation.signs 4 0xb45354b153b143b1) = box19941_12_gram184_run0 :=
  box19941_12_gram184_run0_eq

def box19941_12_gram184 : Tree 12 := .close 4 0xb45354b153b143b1
private theorem box19941_12_gram184_checked : box19941_12_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram183_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram184_run (by decide +kernel)

private def box19941_12_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram183_right.bind (run row19941Orientation.signs 30 0xa165a5b365a3a6536153536261526532213063203210a3b5a1b521b5a5b3b253536260526532a34150212130321043b521b5a5b4a1b4b25354b1b251))).map Grid.toRows)
private def box19941_12_gram185_run0 : Option (Grid 12) := box19941_12_gram185_run0Rows.map Grid.ofRows
private theorem box19941_12_gram185_run0_eq : (box19941_12_gram183_right.bind (run row19941Orientation.signs 30 0xa165a5b365a3a6536153536261526532213063203210a3b5a1b521b5a5b3b253536260526532a34150212130321043b521b5a5b4a1b4b25354b1b251)) = box19941_12_gram185_run0 := by decide +kernel

private theorem box19941_12_gram185_run : box19941_12_gram183_right.bind (run row19941Orientation.signs 30 0xa165a5b365a3a6536153536261526532213063203210a3b5a1b521b5a5b3b253536260526532a34150212130321043b521b5a5b4a1b4b25354b1b251) = box19941_12_gram185_run0 :=
  box19941_12_gram185_run0_eq

def box19941_12_gram185 : Tree 12 := .close 30 0xa165a5b365a3a6536153536261526532213063203210a3b5a1b521b5a5b3b253536260526532a34150212130321043b521b5a5b4a1b4b25354b1b251
private theorem box19941_12_gram185_checked : box19941_12_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram183_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram185_run (by decide +kernel)

def box19941_12_gram183 : Tree 12 := .split 1 0x43ba 1 11 (78228204475852) box19941_12_gram184 box19941_12_gram185
private theorem box19941_12_gram183_checked : box19941_12_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram182_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram183_run box19941_12_gram183_left_eq box19941_12_gram183_right_eq box19941_12_gram184_checked box19941_12_gram185_checked

private theorem box19941_12_gram186_run : box19941_12_gram182_right.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram182_right :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram182_right

private def box19941_12_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram182_right 0 0 1 11 (78228204475852) false).map Grid.toRows)
private def box19941_12_gram186_left : Option (Grid 12) := box19941_12_gram186_leftRows.map Grid.ofRows
private theorem box19941_12_gram186_left_eq : splitChild? row19941Orientation.signs box19941_12_gram182_right 0 0 1 11 (78228204475852) false = box19941_12_gram186_left := by decide +kernel

private def box19941_12_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram182_right 0 0 1 11 (78228204475852) true).map Grid.toRows)
private def box19941_12_gram186_right : Option (Grid 12) := box19941_12_gram186_rightRows.map Grid.ofRows
private theorem box19941_12_gram186_right_eq : splitChild? row19941Orientation.signs box19941_12_gram182_right 0 0 1 11 (78228204475852) true = box19941_12_gram186_right := by decide +kernel

private def box19941_12_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram186_left.bind (run row19941Orientation.signs 6 0x312021b3b253215353b1b251))).map Grid.toRows)
private def box19941_12_gram187_run0 : Option (Grid 12) := box19941_12_gram187_run0Rows.map Grid.ofRows
private theorem box19941_12_gram187_run0_eq : (box19941_12_gram186_left.bind (run row19941Orientation.signs 6 0x312021b3b253215353b1b251)) = box19941_12_gram187_run0 := by decide +kernel

private theorem box19941_12_gram187_run : box19941_12_gram186_left.bind (run row19941Orientation.signs 6 0x312021b3b253215353b1b251) = box19941_12_gram187_run0 :=
  box19941_12_gram187_run0_eq

def box19941_12_gram187 : Tree 12 := .close 6 0x312021b3b253215353b1b251
private theorem box19941_12_gram187_checked : box19941_12_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram186_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram187_run (by decide +kernel)

private def box19941_12_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram186_right.bind (run row19941Orientation.signs 27 0xa375a365a5b35362653275316320321075ba21b5a5b3b253536260526532a34150212130321043b521b5a5b4a1b4b25354b1b251b731))).map Grid.toRows)
private def box19941_12_gram188_run0 : Option (Grid 12) := box19941_12_gram188_run0Rows.map Grid.ofRows
private theorem box19941_12_gram188_run0_eq : (box19941_12_gram186_right.bind (run row19941Orientation.signs 27 0xa375a365a5b35362653275316320321075ba21b5a5b3b253536260526532a34150212130321043b521b5a5b4a1b4b25354b1b251b731)) = box19941_12_gram188_run0 := by decide +kernel

private theorem box19941_12_gram188_run : box19941_12_gram186_right.bind (run row19941Orientation.signs 27 0xa375a365a5b35362653275316320321075ba21b5a5b3b253536260526532a34150212130321043b521b5a5b4a1b4b25354b1b251b731) = box19941_12_gram188_run0 :=
  box19941_12_gram188_run0_eq

def box19941_12_gram188 : Tree 12 := .close 27 0xa375a365a5b35362653275316320321075ba21b5a5b3b253536260526532a34150212130321043b521b5a5b4a1b4b25354b1b251b731
private theorem box19941_12_gram188_checked : box19941_12_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram186_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram188_run (by decide +kernel)

def box19941_12_gram186 : Tree 12 := .split 0 0x0 1 11 (78228204475852) box19941_12_gram187 box19941_12_gram188
private theorem box19941_12_gram186_checked : box19941_12_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram182_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram186_run box19941_12_gram186_left_eq box19941_12_gram186_right_eq box19941_12_gram187_checked box19941_12_gram188_checked

def box19941_12_gram182 : Tree 12 := .split 0 0x0 4 11 (43329746641927) box19941_12_gram183 box19941_12_gram186
private theorem box19941_12_gram182_checked : box19941_12_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram181_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram182_run box19941_12_gram182_left_eq box19941_12_gram182_right_eq box19941_12_gram183_checked box19941_12_gram186_checked

private def box19941_12_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram181_right.bind (run row19941Orientation.signs 3 0xb25353b1b231))).map Grid.toRows)
private def box19941_12_gram189_run0 : Option (Grid 12) := box19941_12_gram189_run0Rows.map Grid.ofRows
private theorem box19941_12_gram189_run0_eq : (box19941_12_gram181_right.bind (run row19941Orientation.signs 3 0xb25353b1b231)) = box19941_12_gram189_run0 := by decide +kernel

private theorem box19941_12_gram189_run : box19941_12_gram181_right.bind (run row19941Orientation.signs 3 0xb25353b1b231) = box19941_12_gram189_run0 :=
  box19941_12_gram189_run0_eq

def box19941_12_gram189 : Tree 12 := .close 3 0xb25353b1b231
private theorem box19941_12_gram189_checked : box19941_12_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram181_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram189_run (by decide +kernel)

def box19941_12_gram181 : Tree 12 := .split 0 0x0 3 11 (-89861023753828) box19941_12_gram182 box19941_12_gram189
private theorem box19941_12_gram181_checked : box19941_12_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram180_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram181_run box19941_12_gram181_left_eq box19941_12_gram181_right_eq box19941_12_gram182_checked box19941_12_gram189_checked

private def box19941_12_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram180_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_12_gram190_run0 : Option (Grid 12) := box19941_12_gram190_run0Rows.map Grid.ofRows
private theorem box19941_12_gram190_run0_eq : (box19941_12_gram180_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051)) = box19941_12_gram190_run0 := by decide +kernel

private theorem box19941_12_gram190_run : box19941_12_gram180_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051) = box19941_12_gram190_run0 :=
  box19941_12_gram190_run0_eq

private def box19941_12_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram190_run0 0 0 3 11 (-89861023753828) false).map Grid.toRows)
private def box19941_12_gram190_left : Option (Grid 12) := box19941_12_gram190_leftRows.map Grid.ofRows
private theorem box19941_12_gram190_left_eq : splitChild? row19941Orientation.signs box19941_12_gram190_run0 0 0 3 11 (-89861023753828) false = box19941_12_gram190_left := by decide +kernel

private def box19941_12_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram190_run0 0 0 3 11 (-89861023753828) true).map Grid.toRows)
private def box19941_12_gram190_right : Option (Grid 12) := box19941_12_gram190_rightRows.map Grid.ofRows
private theorem box19941_12_gram190_right_eq : splitChild? row19941Orientation.signs box19941_12_gram190_run0 0 0 3 11 (-89861023753828) true = box19941_12_gram190_right := by decide +kernel

private def box19941_12_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram190_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_12_gram191_run0 : Option (Grid 12) := box19941_12_gram191_run0Rows.map Grid.ofRows
private theorem box19941_12_gram191_run0_eq : (box19941_12_gram190_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_12_gram191_run0 := by decide +kernel

private theorem box19941_12_gram191_run : box19941_12_gram190_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_12_gram191_run0 :=
  box19941_12_gram191_run0_eq

private def box19941_12_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram191_run0 0 0 4 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram191_left : Option (Grid 12) := box19941_12_gram191_leftRows.map Grid.ofRows
private theorem box19941_12_gram191_left_eq : splitChild? row19941Orientation.signs box19941_12_gram191_run0 0 0 4 11 (43329746641927) false = box19941_12_gram191_left := by decide +kernel

private def box19941_12_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram191_run0 0 0 4 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram191_right : Option (Grid 12) := box19941_12_gram191_rightRows.map Grid.ofRows
private theorem box19941_12_gram191_right_eq : splitChild? row19941Orientation.signs box19941_12_gram191_run0 0 0 4 11 (43329746641927) true = box19941_12_gram191_right := by decide +kernel

private def box19941_12_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram191_left.bind (run row19941Orientation.signs 32 0xb2a5b265b6a365a3b2a3a563a263b653a653653263b06375b6326532b6a7a67563756052a6326532637550b4b7547453a2536532a630632075baa054a5b3b7a3a0436052a341b041a041504140316520605243515041403143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_12_gram192_run0 : Option (Grid 12) := box19941_12_gram192_run0Rows.map Grid.ofRows
private theorem box19941_12_gram192_run0_eq : (box19941_12_gram191_left.bind (run row19941Orientation.signs 32 0xb2a5b265b6a365a3b2a3a563a263b653a653653263b06375b6326532b6a7a67563756052a6326532637550b4b7547453a2536532a630632075baa054a5b3b7a3a0436052a341b041a041504140316520605243515041403143baa5b4a1b454b1)) = box19941_12_gram192_run0 := by decide +kernel

private def box19941_12_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram192_run0.bind (run row19941Orientation.signs 16 0xb2a5b265b6a365a3b2a3a563a263b653a653653263b06375b6326532b6a7a675))).map Grid.toRows)
private def box19941_12_gram192_run32 : Option (Grid 12) := box19941_12_gram192_run32Rows.map Grid.ofRows
private theorem box19941_12_gram192_run32_eq : (box19941_12_gram192_run0.bind (run row19941Orientation.signs 16 0xb2a5b265b6a365a3b2a3a563a263b653a653653263b06375b6326532b6a7a675)) = box19941_12_gram192_run32 := by decide +kernel

private theorem box19941_12_gram192_run : box19941_12_gram191_left.bind (run row19941Orientation.signs 48 0xb2a5b265b6a365a3b2a3a563a263b653a653653263b06375b6326532b6a7a67563756052a6326532637550b4b7547453a2536532a630632075baa054a5b3b7a3a0436052a341b041a041504140316520605243515041403143baa5b4a1b454b1) = box19941_12_gram192_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0xb2a5b265b6a365a3b2a3a563a263b653a653653263b06375b6326532b6a7a67563756052a6326532637550b4b7547453a2536532a630632075baa054a5b3b7a3a0436052a341b041a041504140316520605243515041403143baa5b4a1b454b1 box19941_12_gram192_run0_eq (box19941_12_gram192_run32_eq)

def box19941_12_gram192 : Tree 12 := .close 48 0xb2a5b265b6a365a3b2a3a563a263b653a653653263b06375b6326532b6a7a67563756052a6326532637550b4b7547453a2536532a630632075baa054a5b3b7a3a0436052a341b041a041504140316520605243515041403143baa5b4a1b454b1
private theorem box19941_12_gram192_checked : box19941_12_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram191_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram192_run (by decide +kernel)

private def box19941_12_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram191_right.bind (run row19941Orientation.signs 32 0x70b4b073605250b1b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b754b07375ba74ba70b4b754b07375ba74ba70b4b754b07375ba74ba70b4b754a5b375ba74baa5b454b1))).map Grid.toRows)
private def box19941_12_gram193_run0 : Option (Grid 12) := box19941_12_gram193_run0Rows.map Grid.ofRows
private theorem box19941_12_gram193_run0_eq : (box19941_12_gram191_right.bind (run row19941Orientation.signs 32 0x70b4b073605250b1b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b754b07375ba74ba70b4b754b07375ba74ba70b4b754b07375ba74ba70b4b754a5b375ba74baa5b454b1)) = box19941_12_gram193_run0 := by decide +kernel

private def box19941_12_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram193_run0.bind (run row19941Orientation.signs 20 0x70b4b073605250b1b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073))).map Grid.toRows)
private def box19941_12_gram193_run32 : Option (Grid 12) := box19941_12_gram193_run32Rows.map Grid.ofRows
private theorem box19941_12_gram193_run32_eq : (box19941_12_gram193_run0.bind (run row19941Orientation.signs 20 0x70b4b073605250b1b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073)) = box19941_12_gram193_run32 := by decide +kernel

private theorem box19941_12_gram193_run : box19941_12_gram191_right.bind (run row19941Orientation.signs 52 0x70b4b073605250b1b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b754b07375ba74ba70b4b754b07375ba74ba70b4b754b07375ba74ba70b4b754a5b375ba74baa5b454b1) = box19941_12_gram193_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x70b4b073605250b1b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b754b07375ba74ba70b4b754b07375ba74ba70b4b754b07375ba74ba70b4b754a5b375ba74baa5b454b1 box19941_12_gram193_run0_eq (box19941_12_gram193_run32_eq)

private def box19941_12_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram193_run32 0 0 1 11 (101493843031802) false).map Grid.toRows)
private def box19941_12_gram193_left : Option (Grid 12) := box19941_12_gram193_leftRows.map Grid.ofRows
private theorem box19941_12_gram193_left_eq : splitChild? row19941Orientation.signs box19941_12_gram193_run32 0 0 1 11 (101493843031802) false = box19941_12_gram193_left := by decide +kernel

private def box19941_12_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram193_run32 0 0 1 11 (101493843031802) true).map Grid.toRows)
private def box19941_12_gram193_right : Option (Grid 12) := box19941_12_gram193_rightRows.map Grid.ofRows
private theorem box19941_12_gram193_right_eq : splitChild? row19941Orientation.signs box19941_12_gram193_run32 0 0 1 11 (101493843031802) true = box19941_12_gram193_right := by decide +kernel

private def box19941_12_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram193_left.bind (run row19941Orientation.signs 32 0xb1a661b5b6a5a6b3b6a3a563b653653263b0b632b651b25163206120321061b4b6802130321021b58694653264b12130612061b460b3b253b6806320321060b4869464b0b68021303210b6a721b58694b2536052603250b1b671a34184b064b0b73021303210b6a721b5b073a653b2536052653250b1b6714351b730213063206120321021b5a1b470b3b0736052653254b150b1b051b7306320))).map Grid.toRows)
private def box19941_12_gram194_run0 : Option (Grid 12) := box19941_12_gram194_run0Rows.map Grid.ofRows
private theorem box19941_12_gram194_run0_eq : (box19941_12_gram193_left.bind (run row19941Orientation.signs 32 0xb1a661b5b6a5a6b3b6a3a563b653653263b0b632b651b25163206120321061b4b6802130321021b58694653264b12130612061b460b3b253b6806320321060b4869464b0b68021303210b6a721b58694b2536052603250b1b671a34184b064b0b73021303210b6a721b5b073a653b2536052653250b1b6714351b730213063206120321021b5a1b470b3b0736052653254b150b1b051b7306320)) = box19941_12_gram194_run0 := by decide +kernel

private def box19941_12_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram194_run0.bind (run row19941Orientation.signs 32 0xb1a661b5b6a5a6b3b6a3a563b653653263b0b632b651b25163206120321061b4b6802130321021b58694653264b12130612061b460b3b253b6806320321060b4869464b0b68021303210b6a721b58694b2536052603250b1b671))).map Grid.toRows)
private def box19941_12_gram194_run32 : Option (Grid 12) := box19941_12_gram194_run32Rows.map Grid.ofRows
private theorem box19941_12_gram194_run32_eq : (box19941_12_gram194_run0.bind (run row19941Orientation.signs 32 0xb1a661b5b6a5a6b3b6a3a563b653653263b0b632b651b25163206120321061b4b6802130321021b58694653264b12130612061b460b3b253b6806320321060b4869464b0b68021303210b6a721b58694b2536052603250b1b671)) = box19941_12_gram194_run32 := by decide +kernel

private def box19941_12_gram194_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram194_run32.bind (run row19941Orientation.signs 13 0xb1a661b5b6a5a6b3b6a3a563b653653263b0b632b651b2516320))).map Grid.toRows)
private def box19941_12_gram194_run64 : Option (Grid 12) := box19941_12_gram194_run64Rows.map Grid.ofRows
private theorem box19941_12_gram194_run64_eq : (box19941_12_gram194_run32.bind (run row19941Orientation.signs 13 0xb1a661b5b6a5a6b3b6a3a563b653653263b0b632b651b2516320)) = box19941_12_gram194_run64 := by decide +kernel

private theorem box19941_12_gram194_run : box19941_12_gram193_left.bind (run row19941Orientation.signs 77 0xb1a661b5b6a5a6b3b6a3a563b653653263b0b632b651b25163206120321061b4b6802130321021b58694653264b12130612061b460b3b253b6806320321060b4869464b0b68021303210b6a721b58694b2536052603250b1b671a34184b064b0b73021303210b6a721b5b073a653b2536052653250b1b6714351b730213063206120321021b5a1b470b3b0736052653254b150b1b051b7306320) = box19941_12_gram194_run64 :=
  run_from_eq row19941Orientation.signs 32 45 0xb1a661b5b6a5a6b3b6a3a563b653653263b0b632b651b25163206120321061b4b6802130321021b58694653264b12130612061b460b3b253b6806320321060b4869464b0b68021303210b6a721b58694b2536052603250b1b671a34184b064b0b73021303210b6a721b5b073a653b2536052653250b1b6714351b730213063206120321021b5a1b470b3b0736052653254b150b1b051b7306320 box19941_12_gram194_run0_eq (run_from_eq row19941Orientation.signs 32 13 0xb1a661b5b6a5a6b3b6a3a563b653653263b0b632b651b25163206120321061b4b6802130321021b58694653264b12130612061b460b3b253b6806320321060b4869464b0b68021303210b6a721b58694b2536052603250b1b671 box19941_12_gram194_run32_eq (box19941_12_gram194_run64_eq))

def box19941_12_gram194 : Tree 12 := .close 77 0xb1a661b5b6a5a6b3b6a3a563b653653263b0b632b651b25163206120321061b4b6802130321021b58694653264b12130612061b460b3b253b6806320321060b4869464b0b68021303210b6a721b58694b2536052603250b1b671a34184b064b0b73021303210b6a721b5b073a653b2536052653250b1b6714351b730213063206120321021b5a1b470b3b0736052653254b150b1b051b7306320
private theorem box19941_12_gram194_checked : box19941_12_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram193_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram194_run (by decide +kernel)

private def box19941_12_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram193_right.bind (run row19941Orientation.signs 32 0xb2a5b26565b4b654b6a3b2a3a563a263653264b063b0b63060b3a653b6326532b651637561b4653264b0b6a76375a65361526532637565326375653263756532637575b4653274ba637575b46532a341b730632074bab073a2536052653250b14351a341b7306320a1b470b3b07354b1b051b731))).map Grid.toRows)
private def box19941_12_gram195_run0 : Option (Grid 12) := box19941_12_gram195_run0Rows.map Grid.ofRows
private theorem box19941_12_gram195_run0_eq : (box19941_12_gram193_right.bind (run row19941Orientation.signs 32 0xb2a5b26565b4b654b6a3b2a3a563a263653264b063b0b63060b3a653b6326532b651637561b4653264b0b6a76375a65361526532637565326375653263756532637575b4653274ba637575b46532a341b730632074bab073a2536052653250b14351a341b7306320a1b470b3b07354b1b051b731)) = box19941_12_gram195_run0 := by decide +kernel

private def box19941_12_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram195_run0.bind (run row19941Orientation.signs 26 0xb2a5b26565b4b654b6a3b2a3a563a263653264b063b0b63060b3a653b6326532b651637561b4653264b0b6a76375a65361526532))).map Grid.toRows)
private def box19941_12_gram195_run32 : Option (Grid 12) := box19941_12_gram195_run32Rows.map Grid.ofRows
private theorem box19941_12_gram195_run32_eq : (box19941_12_gram195_run0.bind (run row19941Orientation.signs 26 0xb2a5b26565b4b654b6a3b2a3a563a263653264b063b0b63060b3a653b6326532b651637561b4653264b0b6a76375a65361526532)) = box19941_12_gram195_run32 := by decide +kernel

private theorem box19941_12_gram195_run : box19941_12_gram193_right.bind (run row19941Orientation.signs 58 0xb2a5b26565b4b654b6a3b2a3a563a263653264b063b0b63060b3a653b6326532b651637561b4653264b0b6a76375a65361526532637565326375653263756532637575b4653274ba637575b46532a341b730632074bab073a2536052653250b14351a341b7306320a1b470b3b07354b1b051b731) = box19941_12_gram195_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0xb2a5b26565b4b654b6a3b2a3a563a263653264b063b0b63060b3a653b6326532b651637561b4653264b0b6a76375a65361526532637565326375653263756532637575b4653274ba637575b46532a341b730632074bab073a2536052653250b14351a341b7306320a1b470b3b07354b1b051b731 box19941_12_gram195_run0_eq (box19941_12_gram195_run32_eq)

def box19941_12_gram195 : Tree 12 := .close 58 0xb2a5b26565b4b654b6a3b2a3a563a263653264b063b0b63060b3a653b6326532b651637561b4653264b0b6a76375a65361526532637565326375653263756532637575b4653274ba637575b46532a341b730632074bab073a2536052653250b14351a341b7306320a1b470b3b07354b1b051b731
private theorem box19941_12_gram195_checked : box19941_12_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram193_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram195_run (by decide +kernel)

def box19941_12_gram193 : Tree 12 := .split 52 0x70b4b073605250b1b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b073b73074ba70b4b754b07375ba74ba70b4b754b07375ba74ba70b4b754b07375ba74ba70b4b754a5b375ba74baa5b454b1 1 11 (101493843031802) box19941_12_gram194 box19941_12_gram195
private theorem box19941_12_gram193_checked : box19941_12_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram191_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram193_run box19941_12_gram193_left_eq box19941_12_gram193_right_eq box19941_12_gram194_checked box19941_12_gram195_checked

def box19941_12_gram191 : Tree 12 := .split 1 0xb731 4 11 (43329746641927) box19941_12_gram192 box19941_12_gram193
private theorem box19941_12_gram191_checked : box19941_12_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram190_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram191_run box19941_12_gram191_left_eq box19941_12_gram191_right_eq box19941_12_gram192_checked box19941_12_gram193_checked

private def box19941_12_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram190_right.bind (run row19941Orientation.signs 19 0xa362a63263203210a27621b5a2b372b3a653b2535362a532653221306320321021b5a2b3b253))).map Grid.toRows)
private def box19941_12_gram196_run0 : Option (Grid 12) := box19941_12_gram196_run0Rows.map Grid.ofRows
private theorem box19941_12_gram196_run0_eq : (box19941_12_gram190_right.bind (run row19941Orientation.signs 19 0xa362a63263203210a27621b5a2b372b3a653b2535362a532653221306320321021b5a2b3b253)) = box19941_12_gram196_run0 := by decide +kernel

private theorem box19941_12_gram196_run : box19941_12_gram190_right.bind (run row19941Orientation.signs 19 0xa362a63263203210a27621b5a2b372b3a653b2535362a532653221306320321021b5a2b3b253) = box19941_12_gram196_run0 :=
  box19941_12_gram196_run0_eq

def box19941_12_gram196 : Tree 12 := .close 19 0xa362a63263203210a27621b5a2b372b3a653b2535362a532653221306320321021b5a2b3b253
private theorem box19941_12_gram196_checked : box19941_12_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram190_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram196_run (by decide +kernel)

def box19941_12_gram190 : Tree 12 := .split 8 0xa3414351a2b5a1b4b25354b1b251b051 3 11 (-89861023753828) box19941_12_gram191 box19941_12_gram196
private theorem box19941_12_gram190_checked : box19941_12_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram180_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram190_run box19941_12_gram190_left_eq box19941_12_gram190_right_eq box19941_12_gram191_checked box19941_12_gram196_checked

def box19941_12_gram180 : Tree 12 := .split 0 0x0 1 11 (89861023753827) box19941_12_gram181 box19941_12_gram190
private theorem box19941_12_gram180_checked : box19941_12_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram179_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram180_run box19941_12_gram180_left_eq box19941_12_gram180_right_eq box19941_12_gram181_checked box19941_12_gram190_checked

private theorem box19941_12_gram197_run : box19941_12_gram179_right.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram179_right :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram179_right

private def box19941_12_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram179_right 0 0 1 11 (89861023753827) false).map Grid.toRows)
private def box19941_12_gram197_left : Option (Grid 12) := box19941_12_gram197_leftRows.map Grid.ofRows
private theorem box19941_12_gram197_left_eq : splitChild? row19941Orientation.signs box19941_12_gram179_right 0 0 1 11 (89861023753827) false = box19941_12_gram197_left := by decide +kernel

private def box19941_12_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram179_right 0 0 1 11 (89861023753827) true).map Grid.toRows)
private def box19941_12_gram197_right : Option (Grid 12) := box19941_12_gram197_rightRows.map Grid.ofRows
private theorem box19941_12_gram197_right_eq : splitChild? row19941Orientation.signs box19941_12_gram179_right 0 0 1 11 (89861023753827) true = box19941_12_gram197_right := by decide +kernel

private theorem box19941_12_gram198_run : box19941_12_gram197_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram197_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram197_left

private def box19941_12_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram197_left 0 0 4 11 (89861023753827) false).map Grid.toRows)
private def box19941_12_gram198_left : Option (Grid 12) := box19941_12_gram198_leftRows.map Grid.ofRows
private theorem box19941_12_gram198_left_eq : splitChild? row19941Orientation.signs box19941_12_gram197_left 0 0 4 11 (89861023753827) false = box19941_12_gram198_left := by decide +kernel

private def box19941_12_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram197_left 0 0 4 11 (89861023753827) true).map Grid.toRows)
private def box19941_12_gram198_right : Option (Grid 12) := box19941_12_gram198_rightRows.map Grid.ofRows
private theorem box19941_12_gram198_right_eq : splitChild? row19941Orientation.signs box19941_12_gram197_left 0 0 4 11 (89861023753827) true = box19941_12_gram198_right := by decide +kernel

private def box19941_12_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram198_left.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1))).map Grid.toRows)
private def box19941_12_gram199_run0 : Option (Grid 12) := box19941_12_gram199_run0Rows.map Grid.ofRows
private theorem box19941_12_gram199_run0_eq : (box19941_12_gram198_left.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1)) = box19941_12_gram199_run0 := by decide +kernel

private theorem box19941_12_gram199_run : box19941_12_gram198_left.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1) = box19941_12_gram199_run0 :=
  box19941_12_gram199_run0_eq

private def box19941_12_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram199_run0 0 0 3 11 (-89861023753828) false).map Grid.toRows)
private def box19941_12_gram199_left : Option (Grid 12) := box19941_12_gram199_leftRows.map Grid.ofRows
private theorem box19941_12_gram199_left_eq : splitChild? row19941Orientation.signs box19941_12_gram199_run0 0 0 3 11 (-89861023753828) false = box19941_12_gram199_left := by decide +kernel

private def box19941_12_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram199_run0 0 0 3 11 (-89861023753828) true).map Grid.toRows)
private def box19941_12_gram199_right : Option (Grid 12) := box19941_12_gram199_rightRows.map Grid.ofRows
private theorem box19941_12_gram199_right_eq : splitChild? row19941Orientation.signs box19941_12_gram199_run0 0 0 3 11 (-89861023753828) true = box19941_12_gram199_right := by decide +kernel

private def box19941_12_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram199_left.bind (run row19941Orientation.signs 21 0xba71b74174ba71bab7a1b74174bab74174bab75475ba74bab75474bab75474bab75475ba74ba74b1b731))).map Grid.toRows)
private def box19941_12_gram200_run0 : Option (Grid 12) := box19941_12_gram200_run0Rows.map Grid.ofRows
private theorem box19941_12_gram200_run0_eq : (box19941_12_gram199_left.bind (run row19941Orientation.signs 21 0xba71b74174ba71bab7a1b74174bab74174bab75475ba74bab75474bab75474bab75475ba74ba74b1b731)) = box19941_12_gram200_run0 := by decide +kernel

private theorem box19941_12_gram200_run : box19941_12_gram199_left.bind (run row19941Orientation.signs 21 0xba71b74174ba71bab7a1b74174bab74174bab75475ba74bab75474bab75474bab75475ba74ba74b1b731) = box19941_12_gram200_run0 :=
  box19941_12_gram200_run0_eq

def box19941_12_gram200 : Tree 12 := .close 21 0xba71b74174ba71bab7a1b74174bab74174bab75475ba74bab75474bab75474bab75475ba74ba74b1b731
private theorem box19941_12_gram200_checked : box19941_12_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram199_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram200_run (by decide +kernel)

private def box19941_12_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram199_right.bind (run row19941Orientation.signs 3 0xb25353b1b231))).map Grid.toRows)
private def box19941_12_gram201_run0 : Option (Grid 12) := box19941_12_gram201_run0Rows.map Grid.ofRows
private theorem box19941_12_gram201_run0_eq : (box19941_12_gram199_right.bind (run row19941Orientation.signs 3 0xb25353b1b231)) = box19941_12_gram201_run0 := by decide +kernel

private theorem box19941_12_gram201_run : box19941_12_gram199_right.bind (run row19941Orientation.signs 3 0xb25353b1b231) = box19941_12_gram201_run0 :=
  box19941_12_gram201_run0_eq

def box19941_12_gram201 : Tree 12 := .close 3 0xb25353b1b231
private theorem box19941_12_gram201_checked : box19941_12_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram199_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram201_run (by decide +kernel)

def box19941_12_gram199 : Tree 12 := .split 3 0xa5b4a1b454b1 3 11 (-89861023753828) box19941_12_gram200 box19941_12_gram201
private theorem box19941_12_gram199_checked : box19941_12_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram198_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram199_run box19941_12_gram199_left_eq box19941_12_gram199_right_eq box19941_12_gram200_checked box19941_12_gram201_checked

private def box19941_12_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram198_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_12_gram202_run0 : Option (Grid 12) := box19941_12_gram202_run0Rows.map Grid.ofRows
private theorem box19941_12_gram202_run0_eq : (box19941_12_gram198_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_12_gram202_run0 := by decide +kernel

private theorem box19941_12_gram202_run : box19941_12_gram198_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_12_gram202_run0 :=
  box19941_12_gram202_run0_eq

private def box19941_12_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram202_run0 0 0 3 11 (-89861023753828) false).map Grid.toRows)
private def box19941_12_gram202_left : Option (Grid 12) := box19941_12_gram202_leftRows.map Grid.ofRows
private theorem box19941_12_gram202_left_eq : splitChild? row19941Orientation.signs box19941_12_gram202_run0 0 0 3 11 (-89861023753828) false = box19941_12_gram202_left := by decide +kernel

private def box19941_12_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram202_run0 0 0 3 11 (-89861023753828) true).map Grid.toRows)
private def box19941_12_gram202_right : Option (Grid 12) := box19941_12_gram202_rightRows.map Grid.ofRows
private theorem box19941_12_gram202_right_eq : splitChild? row19941Orientation.signs box19941_12_gram202_run0 0 0 3 11 (-89861023753828) true = box19941_12_gram202_right := by decide +kernel

private def box19941_12_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram202_left.bind (run row19941Orientation.signs 10 0xa7b1b7a1b74174ba71bab7a474b1b74174bab731))).map Grid.toRows)
private def box19941_12_gram203_run0 : Option (Grid 12) := box19941_12_gram203_run0Rows.map Grid.ofRows
private theorem box19941_12_gram203_run0_eq : (box19941_12_gram202_left.bind (run row19941Orientation.signs 10 0xa7b1b7a1b74174ba71bab7a474b1b74174bab731)) = box19941_12_gram203_run0 := by decide +kernel

private theorem box19941_12_gram203_run : box19941_12_gram202_left.bind (run row19941Orientation.signs 10 0xa7b1b7a1b74174ba71bab7a474b1b74174bab731) = box19941_12_gram203_run0 :=
  box19941_12_gram203_run0_eq

def box19941_12_gram203 : Tree 12 := .close 10 0xa7b1b7a1b74174ba71bab7a474b1b74174bab731
private theorem box19941_12_gram203_checked : box19941_12_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram202_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram203_run (by decide +kernel)

private def box19941_12_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram202_right.bind (run row19941Orientation.signs 3 0xb25353b1b231))).map Grid.toRows)
private def box19941_12_gram204_run0 : Option (Grid 12) := box19941_12_gram204_run0Rows.map Grid.ofRows
private theorem box19941_12_gram204_run0_eq : (box19941_12_gram202_right.bind (run row19941Orientation.signs 3 0xb25353b1b231)) = box19941_12_gram204_run0 := by decide +kernel

private theorem box19941_12_gram204_run : box19941_12_gram202_right.bind (run row19941Orientation.signs 3 0xb25353b1b231) = box19941_12_gram204_run0 :=
  box19941_12_gram204_run0_eq

def box19941_12_gram204 : Tree 12 := .close 3 0xb25353b1b231
private theorem box19941_12_gram204_checked : box19941_12_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram202_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram204_run (by decide +kernel)

def box19941_12_gram202 : Tree 12 := .split 1 0xa1b4 3 11 (-89861023753828) box19941_12_gram203 box19941_12_gram204
private theorem box19941_12_gram202_checked : box19941_12_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram198_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram202_run box19941_12_gram202_left_eq box19941_12_gram202_right_eq box19941_12_gram203_checked box19941_12_gram204_checked

def box19941_12_gram198 : Tree 12 := .split 0 0x0 4 11 (89861023753827) box19941_12_gram199 box19941_12_gram202
private theorem box19941_12_gram198_checked : box19941_12_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram197_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram198_run box19941_12_gram198_left_eq box19941_12_gram198_right_eq box19941_12_gram199_checked box19941_12_gram202_checked

private def box19941_12_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram197_right.bind (run row19941Orientation.signs 6 0x4351a2b5b25354b1b251b051))).map Grid.toRows)
private def box19941_12_gram205_run0 : Option (Grid 12) := box19941_12_gram205_run0Rows.map Grid.ofRows
private theorem box19941_12_gram205_run0_eq : (box19941_12_gram197_right.bind (run row19941Orientation.signs 6 0x4351a2b5b25354b1b251b051)) = box19941_12_gram205_run0 := by decide +kernel

private theorem box19941_12_gram205_run : box19941_12_gram197_right.bind (run row19941Orientation.signs 6 0x4351a2b5b25354b1b251b051) = box19941_12_gram205_run0 :=
  box19941_12_gram205_run0_eq

private def box19941_12_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram205_run0 0 0 4 11 (89861023753827) false).map Grid.toRows)
private def box19941_12_gram205_left : Option (Grid 12) := box19941_12_gram205_leftRows.map Grid.ofRows
private theorem box19941_12_gram205_left_eq : splitChild? row19941Orientation.signs box19941_12_gram205_run0 0 0 4 11 (89861023753827) false = box19941_12_gram205_left := by decide +kernel

private def box19941_12_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram205_run0 0 0 4 11 (89861023753827) true).map Grid.toRows)
private def box19941_12_gram205_right : Option (Grid 12) := box19941_12_gram205_rightRows.map Grid.ofRows
private theorem box19941_12_gram205_right_eq : splitChild? row19941Orientation.signs box19941_12_gram205_run0 0 0 4 11 (89861023753827) true = box19941_12_gram205_right := by decide +kernel

private def box19941_12_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram205_left.bind (run row19941Orientation.signs 5 0xa3414351a5b4a1b454b1))).map Grid.toRows)
private def box19941_12_gram206_run0 : Option (Grid 12) := box19941_12_gram206_run0Rows.map Grid.ofRows
private theorem box19941_12_gram206_run0_eq : (box19941_12_gram205_left.bind (run row19941Orientation.signs 5 0xa3414351a5b4a1b454b1)) = box19941_12_gram206_run0 := by decide +kernel

private theorem box19941_12_gram206_run : box19941_12_gram205_left.bind (run row19941Orientation.signs 5 0xa3414351a5b4a1b454b1) = box19941_12_gram206_run0 :=
  box19941_12_gram206_run0_eq

private def box19941_12_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram206_run0 0 0 3 11 (-89861023753828) false).map Grid.toRows)
private def box19941_12_gram206_left : Option (Grid 12) := box19941_12_gram206_leftRows.map Grid.ofRows
private theorem box19941_12_gram206_left_eq : splitChild? row19941Orientation.signs box19941_12_gram206_run0 0 0 3 11 (-89861023753828) false = box19941_12_gram206_left := by decide +kernel

private def box19941_12_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram206_run0 0 0 3 11 (-89861023753828) true).map Grid.toRows)
private def box19941_12_gram206_right : Option (Grid 12) := box19941_12_gram206_rightRows.map Grid.ofRows
private theorem box19941_12_gram206_right_eq : splitChild? row19941Orientation.signs box19941_12_gram206_run0 0 0 3 11 (-89861023753828) true = box19941_12_gram206_right := by decide +kernel

private def box19941_12_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram206_left.bind (run row19941Orientation.signs 32 0xb1a6a17661b5a675b16561b4b653a653653264b063b0b6a760b4a653b632b671b74164b074baa3b7b6a7637575b4a65361526532b74174ba637575b46532b741632074ba605250b16571b74174bab754b07374ba71ba75b470b4b754b073708175ba74ba81b3b731))).map Grid.toRows)
private def box19941_12_gram207_run0 : Option (Grid 12) := box19941_12_gram207_run0Rows.map Grid.ofRows
private theorem box19941_12_gram207_run0_eq : (box19941_12_gram206_left.bind (run row19941Orientation.signs 32 0xb1a6a17661b5a675b16561b4b653a653653264b063b0b6a760b4a653b632b671b74164b074baa3b7b6a7637575b4a65361526532b74174ba637575b46532b741632074ba605250b16571b74174bab754b07374ba71ba75b470b4b754b073708175ba74ba81b3b731)) = box19941_12_gram207_run0 := by decide +kernel

private def box19941_12_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram207_run0.bind (run row19941Orientation.signs 20 0xb1a6a17661b5a675b16561b4b653a653653264b063b0b6a760b4a653b632b671b74164b074baa3b7))).map Grid.toRows)
private def box19941_12_gram207_run32 : Option (Grid 12) := box19941_12_gram207_run32Rows.map Grid.ofRows
private theorem box19941_12_gram207_run32_eq : (box19941_12_gram207_run0.bind (run row19941Orientation.signs 20 0xb1a6a17661b5a675b16561b4b653a653653264b063b0b6a760b4a653b632b671b74164b074baa3b7)) = box19941_12_gram207_run32 := by decide +kernel

private theorem box19941_12_gram207_run : box19941_12_gram206_left.bind (run row19941Orientation.signs 52 0xb1a6a17661b5a675b16561b4b653a653653264b063b0b6a760b4a653b632b671b74164b074baa3b7b6a7637575b4a65361526532b74174ba637575b46532b741632074ba605250b16571b74174bab754b07374ba71ba75b470b4b754b073708175ba74ba81b3b731) = box19941_12_gram207_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0xb1a6a17661b5a675b16561b4b653a653653264b063b0b6a760b4a653b632b671b74164b074baa3b7b6a7637575b4a65361526532b74174ba637575b46532b741632074ba605250b16571b74174bab754b07374ba71ba75b470b4b754b073708175ba74ba81b3b731 box19941_12_gram207_run0_eq (box19941_12_gram207_run32_eq)

def box19941_12_gram207 : Tree 12 := .close 52 0xb1a6a17661b5a675b16561b4b653a653653264b063b0b6a760b4a653b632b671b74164b074baa3b7b6a7637575b4a65361526532b74174ba637575b46532b741632074ba605250b16571b74174bab754b07374ba71ba75b470b4b754b073708175ba74ba81b3b731
private theorem box19941_12_gram207_checked : box19941_12_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram206_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram207_run (by decide +kernel)

private def box19941_12_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram206_right.bind (run row19941Orientation.signs 22 0x312032baa276a3b521b5a5b3a2b372b3a653b253725353626532b341a3416320321043ba43b521b5a5b3b253))).map Grid.toRows)
private def box19941_12_gram208_run0 : Option (Grid 12) := box19941_12_gram208_run0Rows.map Grid.ofRows
private theorem box19941_12_gram208_run0_eq : (box19941_12_gram206_right.bind (run row19941Orientation.signs 22 0x312032baa276a3b521b5a5b3a2b372b3a653b253725353626532b341a3416320321043ba43b521b5a5b3b253)) = box19941_12_gram208_run0 := by decide +kernel

private theorem box19941_12_gram208_run : box19941_12_gram206_right.bind (run row19941Orientation.signs 22 0x312032baa276a3b521b5a5b3a2b372b3a653b253725353626532b341a3416320321043ba43b521b5a5b3b253) = box19941_12_gram208_run0 :=
  box19941_12_gram208_run0_eq

def box19941_12_gram208 : Tree 12 := .close 22 0x312032baa276a3b521b5a5b3a2b372b3a653b253725353626532b341a3416320321043ba43b521b5a5b3b253
private theorem box19941_12_gram208_checked : box19941_12_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram206_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram208_run (by decide +kernel)

def box19941_12_gram206 : Tree 12 := .split 5 0xa3414351a5b4a1b454b1 3 11 (-89861023753828) box19941_12_gram207 box19941_12_gram208
private theorem box19941_12_gram206_checked : box19941_12_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram205_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram206_run box19941_12_gram206_left_eq box19941_12_gram206_right_eq box19941_12_gram207_checked box19941_12_gram208_checked

private def box19941_12_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram205_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1))).map Grid.toRows)
private def box19941_12_gram209_run0 : Option (Grid 12) := box19941_12_gram209_run0Rows.map Grid.ofRows
private theorem box19941_12_gram209_run0_eq : (box19941_12_gram205_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1)) = box19941_12_gram209_run0 := by decide +kernel

private theorem box19941_12_gram209_run : box19941_12_gram205_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1) = box19941_12_gram209_run0 :=
  box19941_12_gram209_run0_eq

private def box19941_12_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram209_run0 0 0 3 11 (-89861023753828) false).map Grid.toRows)
private def box19941_12_gram209_left : Option (Grid 12) := box19941_12_gram209_leftRows.map Grid.ofRows
private theorem box19941_12_gram209_left_eq : splitChild? row19941Orientation.signs box19941_12_gram209_run0 0 0 3 11 (-89861023753828) false = box19941_12_gram209_left := by decide +kernel

private def box19941_12_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram209_run0 0 0 3 11 (-89861023753828) true).map Grid.toRows)
private def box19941_12_gram209_right : Option (Grid 12) := box19941_12_gram209_rightRows.map Grid.ofRows
private theorem box19941_12_gram209_right_eq : splitChild? row19941Orientation.signs box19941_12_gram209_run0 0 0 3 11 (-89861023753828) true = box19941_12_gram209_right := by decide +kernel

private def box19941_12_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram209_left.bind (run row19941Orientation.signs 22 0x53626352653263b865a7a5b475b4a67464b1b671b471b741754174ba617575b4b7a1b741754174ba71bab731))).map Grid.toRows)
private def box19941_12_gram210_run0 : Option (Grid 12) := box19941_12_gram210_run0Rows.map Grid.ofRows
private theorem box19941_12_gram210_run0_eq : (box19941_12_gram209_left.bind (run row19941Orientation.signs 22 0x53626352653263b865a7a5b475b4a67464b1b671b471b741754174ba617575b4b7a1b741754174ba71bab731)) = box19941_12_gram210_run0 := by decide +kernel

private theorem box19941_12_gram210_run : box19941_12_gram209_left.bind (run row19941Orientation.signs 22 0x53626352653263b865a7a5b475b4a67464b1b671b471b741754174ba617575b4b7a1b741754174ba71bab731) = box19941_12_gram210_run0 :=
  box19941_12_gram210_run0_eq

def box19941_12_gram210 : Tree 12 := .close 22 0x53626352653263b865a7a5b475b4a67464b1b671b471b741754174ba617575b4b7a1b741754174ba71bab731
private theorem box19941_12_gram210_checked : box19941_12_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram209_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram210_run (by decide +kernel)

private def box19941_12_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram209_right.bind (run row19941Orientation.signs 21 0xa043a362a632a2b163203210a27621b572b3a653b253536260526532502121306320321021b5a354b253))).map Grid.toRows)
private def box19941_12_gram211_run0 : Option (Grid 12) := box19941_12_gram211_run0Rows.map Grid.ofRows
private theorem box19941_12_gram211_run0_eq : (box19941_12_gram209_right.bind (run row19941Orientation.signs 21 0xa043a362a632a2b163203210a27621b572b3a653b253536260526532502121306320321021b5a354b253)) = box19941_12_gram211_run0 := by decide +kernel

private theorem box19941_12_gram211_run : box19941_12_gram209_right.bind (run row19941Orientation.signs 21 0xa043a362a632a2b163203210a27621b572b3a653b253536260526532502121306320321021b5a354b253) = box19941_12_gram211_run0 :=
  box19941_12_gram211_run0_eq

def box19941_12_gram211 : Tree 12 := .close 21 0xa043a362a632a2b163203210a27621b572b3a653b253536260526532502121306320321021b5a354b253
private theorem box19941_12_gram211_checked : box19941_12_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram209_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram211_run (by decide +kernel)

def box19941_12_gram209 : Tree 12 := .split 3 0xa5b4a1b454b1 3 11 (-89861023753828) box19941_12_gram210 box19941_12_gram211
private theorem box19941_12_gram209_checked : box19941_12_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram205_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram209_run box19941_12_gram209_left_eq box19941_12_gram209_right_eq box19941_12_gram210_checked box19941_12_gram211_checked

def box19941_12_gram205 : Tree 12 := .split 6 0x4351a2b5b25354b1b251b051 4 11 (89861023753827) box19941_12_gram206 box19941_12_gram209
private theorem box19941_12_gram205_checked : box19941_12_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram197_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram205_run box19941_12_gram205_left_eq box19941_12_gram205_right_eq box19941_12_gram206_checked box19941_12_gram209_checked

def box19941_12_gram197 : Tree 12 := .split 0 0x0 1 11 (89861023753827) box19941_12_gram198 box19941_12_gram205
private theorem box19941_12_gram197_checked : box19941_12_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram179_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram197_run box19941_12_gram197_left_eq box19941_12_gram197_right_eq box19941_12_gram198_checked box19941_12_gram205_checked

def box19941_12_gram179 : Tree 12 := .split 0 0x0 4 11 (66595385197877) box19941_12_gram180 box19941_12_gram197
private theorem box19941_12_gram179_checked : box19941_12_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram178_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram179_run box19941_12_gram179_left_eq box19941_12_gram179_right_eq box19941_12_gram180_checked box19941_12_gram197_checked

private def box19941_12_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram178_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_12_gram212_run0 : Option (Grid 12) := box19941_12_gram212_run0Rows.map Grid.ofRows
private theorem box19941_12_gram212_run0_eq : (box19941_12_gram178_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_12_gram212_run0 := by decide +kernel

private theorem box19941_12_gram212_run : box19941_12_gram178_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_12_gram212_run0 :=
  box19941_12_gram212_run0_eq

def box19941_12_gram212 : Tree 12 := .close 2 0xb253b231
private theorem box19941_12_gram212_checked : box19941_12_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram178_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram212_run (by decide +kernel)

def box19941_12_gram178 : Tree 12 := .split 0 0x0 3 11 (-66595385197878) box19941_12_gram179 box19941_12_gram212
private theorem box19941_12_gram178_checked : box19941_12_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram160_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram178_run box19941_12_gram178_left_eq box19941_12_gram178_right_eq box19941_12_gram179_checked box19941_12_gram212_checked

def box19941_12_gram160 : Tree 12 := .split 0 0x0 1 11 (66595385197877) box19941_12_gram161 box19941_12_gram178
private theorem box19941_12_gram160_checked : box19941_12_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram159_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram160_run box19941_12_gram160_left_eq box19941_12_gram160_right_eq box19941_12_gram161_checked box19941_12_gram178_checked

private theorem box19941_12_gram213_run : box19941_12_gram159_right.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram159_right :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram159_right

private def box19941_12_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram159_right 0 0 1 11 (66595385197877) false).map Grid.toRows)
private def box19941_12_gram213_left : Option (Grid 12) := box19941_12_gram213_leftRows.map Grid.ofRows
private theorem box19941_12_gram213_left_eq : splitChild? row19941Orientation.signs box19941_12_gram159_right 0 0 1 11 (66595385197877) false = box19941_12_gram213_left := by decide +kernel

private def box19941_12_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram159_right 0 0 1 11 (66595385197877) true).map Grid.toRows)
private def box19941_12_gram213_right : Option (Grid 12) := box19941_12_gram213_rightRows.map Grid.ofRows
private theorem box19941_12_gram213_right_eq : splitChild? row19941Orientation.signs box19941_12_gram159_right 0 0 1 11 (66595385197877) true = box19941_12_gram213_right := by decide +kernel

private theorem box19941_12_gram214_run : box19941_12_gram213_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram213_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram213_left

private def box19941_12_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram213_left 0 0 4 11 (159657939421676) false).map Grid.toRows)
private def box19941_12_gram214_left : Option (Grid 12) := box19941_12_gram214_leftRows.map Grid.ofRows
private theorem box19941_12_gram214_left_eq : splitChild? row19941Orientation.signs box19941_12_gram213_left 0 0 4 11 (159657939421676) false = box19941_12_gram214_left := by decide +kernel

private def box19941_12_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram213_left 0 0 4 11 (159657939421676) true).map Grid.toRows)
private def box19941_12_gram214_right : Option (Grid 12) := box19941_12_gram214_rightRows.map Grid.ofRows
private theorem box19941_12_gram214_right_eq : splitChild? row19941Orientation.signs box19941_12_gram213_left 0 0 4 11 (159657939421676) true = box19941_12_gram214_right := by decide +kernel

private def box19941_12_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram214_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_12_gram215_run0 : Option (Grid 12) := box19941_12_gram215_run0Rows.map Grid.ofRows
private theorem box19941_12_gram215_run0_eq : (box19941_12_gram214_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_12_gram215_run0 := by decide +kernel

private theorem box19941_12_gram215_run : box19941_12_gram214_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_12_gram215_run0 :=
  box19941_12_gram215_run0_eq

private def box19941_12_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram215_run0 0 0 3 11 (-76066448316259) false).map Grid.toRows)
private def box19941_12_gram215_left : Option (Grid 12) := box19941_12_gram215_leftRows.map Grid.ofRows
private theorem box19941_12_gram215_left_eq : splitChild? row19941Orientation.signs box19941_12_gram215_run0 0 0 3 11 (-76066448316259) false = box19941_12_gram215_left := by decide +kernel

private def box19941_12_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram215_run0 0 0 3 11 (-76066448316259) true).map Grid.toRows)
private def box19941_12_gram215_right : Option (Grid 12) := box19941_12_gram215_rightRows.map Grid.ofRows
private theorem box19941_12_gram215_right_eq : splitChild? row19941Orientation.signs box19941_12_gram215_run0 0 0 3 11 (-76066448316259) true = box19941_12_gram215_right := by decide +kernel

private theorem box19941_12_gram216_run : box19941_12_gram215_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram215_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram215_left

private def box19941_12_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram215_left 0 0 1 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram216_left : Option (Grid 12) := box19941_12_gram216_leftRows.map Grid.ofRows
private theorem box19941_12_gram216_left_eq : splitChild? row19941Orientation.signs box19941_12_gram215_left 0 0 1 11 (43329746641927) false = box19941_12_gram216_left := by decide +kernel

private def box19941_12_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram215_left 0 0 1 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram216_right : Option (Grid 12) := box19941_12_gram216_rightRows.map Grid.ofRows
private theorem box19941_12_gram216_right_eq : splitChild? row19941Orientation.signs box19941_12_gram215_left 0 0 1 11 (43329746641927) true = box19941_12_gram216_right := by decide +kernel

private def box19941_12_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram216_left.bind (run row19941Orientation.signs 16 0xb041b4314031b310431043b774b543b5b052753254b172b140b1b7a1b231b031))).map Grid.toRows)
private def box19941_12_gram217_run0 : Option (Grid 12) := box19941_12_gram217_run0Rows.map Grid.ofRows
private theorem box19941_12_gram217_run0_eq : (box19941_12_gram216_left.bind (run row19941Orientation.signs 16 0xb041b4314031b310431043b774b543b5b052753254b172b140b1b7a1b231b031)) = box19941_12_gram217_run0 := by decide +kernel

private theorem box19941_12_gram217_run : box19941_12_gram216_left.bind (run row19941Orientation.signs 16 0xb041b4314031b310431043b774b543b5b052753254b172b140b1b7a1b231b031) = box19941_12_gram217_run0 :=
  box19941_12_gram217_run0_eq

def box19941_12_gram217 : Tree 12 := .close 16 0xb041b4314031b310431043b774b543b5b052753254b172b140b1b7a1b231b031
private theorem box19941_12_gram217_checked : box19941_12_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram216_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram217_run (by decide +kernel)

private def box19941_12_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram216_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_12_gram218_run0 : Option (Grid 12) := box19941_12_gram218_run0Rows.map Grid.ofRows
private theorem box19941_12_gram218_run0_eq : (box19941_12_gram216_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_12_gram218_run0 := by decide +kernel

private theorem box19941_12_gram218_run : box19941_12_gram216_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_12_gram218_run0 :=
  box19941_12_gram218_run0_eq

private def box19941_12_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram218_run0 0 0 4 11 (136392300865726) false).map Grid.toRows)
private def box19941_12_gram218_left : Option (Grid 12) := box19941_12_gram218_leftRows.map Grid.ofRows
private theorem box19941_12_gram218_left_eq : splitChild? row19941Orientation.signs box19941_12_gram218_run0 0 0 4 11 (136392300865726) false = box19941_12_gram218_left := by decide +kernel

private def box19941_12_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram218_run0 0 0 4 11 (136392300865726) true).map Grid.toRows)
private def box19941_12_gram218_right : Option (Grid 12) := box19941_12_gram218_rightRows.map Grid.ofRows
private theorem box19941_12_gram218_right_eq : splitChild? row19941Orientation.signs box19941_12_gram218_run0 0 0 4 11 (136392300865726) true = box19941_12_gram218_right := by decide +kernel

private def box19941_12_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram218_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_12_gram219_run0 : Option (Grid 12) := box19941_12_gram219_run0Rows.map Grid.ofRows
private theorem box19941_12_gram219_run0_eq : (box19941_12_gram218_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4)) = box19941_12_gram219_run0 := by decide +kernel

private theorem box19941_12_gram219_run : box19941_12_gram218_left.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4) = box19941_12_gram219_run0 :=
  box19941_12_gram219_run0_eq

def box19941_12_gram219 : Tree 12 := .close 5 0x10b3b07370b1b7a1a1b4
private theorem box19941_12_gram219_checked : box19941_12_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram218_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram219_run (by decide +kernel)

private def box19941_12_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram218_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_12_gram220_run0 : Option (Grid 12) := box19941_12_gram220_run0Rows.map Grid.ofRows
private theorem box19941_12_gram220_run0_eq : (box19941_12_gram218_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4)) = box19941_12_gram220_run0 := by decide +kernel

private theorem box19941_12_gram220_run : box19941_12_gram218_right.bind (run row19941Orientation.signs 5 0x10b3b07370b1b7a1a1b4) = box19941_12_gram220_run0 :=
  box19941_12_gram220_run0_eq

def box19941_12_gram220 : Tree 12 := .close 5 0x10b3b07370b1b7a1a1b4
private theorem box19941_12_gram220_checked : box19941_12_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram218_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram220_run (by decide +kernel)

def box19941_12_gram218 : Tree 12 := .split 1 0xb051 4 11 (136392300865726) box19941_12_gram219 box19941_12_gram220
private theorem box19941_12_gram218_checked : box19941_12_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram216_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram218_run box19941_12_gram218_left_eq box19941_12_gram218_right_eq box19941_12_gram219_checked box19941_12_gram220_checked

def box19941_12_gram216 : Tree 12 := .split 0 0x0 1 11 (43329746641927) box19941_12_gram217 box19941_12_gram218
private theorem box19941_12_gram216_checked : box19941_12_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram215_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram216_run box19941_12_gram216_left_eq box19941_12_gram216_right_eq box19941_12_gram217_checked box19941_12_gram218_checked

private def box19941_12_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram215_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_12_gram221_run0 : Option (Grid 12) := box19941_12_gram221_run0Rows.map Grid.ofRows
private theorem box19941_12_gram221_run0_eq : (box19941_12_gram215_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_12_gram221_run0 := by decide +kernel

private theorem box19941_12_gram221_run : box19941_12_gram215_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_12_gram221_run0 :=
  box19941_12_gram221_run0_eq

def box19941_12_gram221 : Tree 12 := .close 2 0xb253b231
private theorem box19941_12_gram221_checked : box19941_12_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram215_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram221_run (by decide +kernel)

def box19941_12_gram215 : Tree 12 := .split 1 0xa1b4 3 11 (-76066448316259) box19941_12_gram216 box19941_12_gram221
private theorem box19941_12_gram215_checked : box19941_12_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram214_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram215_run box19941_12_gram215_left_eq box19941_12_gram215_right_eq box19941_12_gram216_checked box19941_12_gram221_checked

private def box19941_12_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram214_right.bind (run row19941Orientation.signs 4 0xb35254b1b231b1a4))).map Grid.toRows)
private def box19941_12_gram222_run0 : Option (Grid 12) := box19941_12_gram222_run0Rows.map Grid.ofRows
private theorem box19941_12_gram222_run0_eq : (box19941_12_gram214_right.bind (run row19941Orientation.signs 4 0xb35254b1b231b1a4)) = box19941_12_gram222_run0 := by decide +kernel

private theorem box19941_12_gram222_run : box19941_12_gram214_right.bind (run row19941Orientation.signs 4 0xb35254b1b231b1a4) = box19941_12_gram222_run0 :=
  box19941_12_gram222_run0_eq

private def box19941_12_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram222_run0 0 0 3 11 (-76772878881980) false).map Grid.toRows)
private def box19941_12_gram222_left : Option (Grid 12) := box19941_12_gram222_leftRows.map Grid.ofRows
private theorem box19941_12_gram222_left_eq : splitChild? row19941Orientation.signs box19941_12_gram222_run0 0 0 3 11 (-76772878881980) false = box19941_12_gram222_left := by decide +kernel

private def box19941_12_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram222_run0 0 0 3 11 (-76772878881980) true).map Grid.toRows)
private def box19941_12_gram222_right : Option (Grid 12) := box19941_12_gram222_rightRows.map Grid.ofRows
private theorem box19941_12_gram222_right_eq : splitChild? row19941Orientation.signs box19941_12_gram222_run0 0 0 3 11 (-76772878881980) true = box19941_12_gram222_right := by decide +kernel

private theorem box19941_12_gram223_run : box19941_12_gram222_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram222_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram222_left

private def box19941_12_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram222_left 0 0 4 11 (182923577977626) false).map Grid.toRows)
private def box19941_12_gram223_left : Option (Grid 12) := box19941_12_gram223_leftRows.map Grid.ofRows
private theorem box19941_12_gram223_left_eq : splitChild? row19941Orientation.signs box19941_12_gram222_left 0 0 4 11 (182923577977626) false = box19941_12_gram223_left := by decide +kernel

private def box19941_12_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram222_left 0 0 4 11 (182923577977626) true).map Grid.toRows)
private def box19941_12_gram223_right : Option (Grid 12) := box19941_12_gram223_rightRows.map Grid.ofRows
private theorem box19941_12_gram223_right_eq : splitChild? row19941Orientation.signs box19941_12_gram222_left 0 0 4 11 (182923577977626) true = box19941_12_gram223_right := by decide +kernel

private def box19941_12_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram223_left.bind (run row19941Orientation.signs 12 0xb041b031b475b17575a1a57175ba74baa5b1b7a1a5b4a1b4))).map Grid.toRows)
private def box19941_12_gram224_run0 : Option (Grid 12) := box19941_12_gram224_run0Rows.map Grid.ofRows
private theorem box19941_12_gram224_run0_eq : (box19941_12_gram223_left.bind (run row19941Orientation.signs 12 0xb041b031b475b17575a1a57175ba74baa5b1b7a1a5b4a1b4)) = box19941_12_gram224_run0 := by decide +kernel

private theorem box19941_12_gram224_run : box19941_12_gram223_left.bind (run row19941Orientation.signs 12 0xb041b031b475b17575a1a57175ba74baa5b1b7a1a5b4a1b4) = box19941_12_gram224_run0 :=
  box19941_12_gram224_run0_eq

def box19941_12_gram224 : Tree 12 := .close 12 0xb041b031b475b17575a1a57175ba74baa5b1b7a1a5b4a1b4
private theorem box19941_12_gram224_checked : box19941_12_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram223_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram224_run (by decide +kernel)

private def box19941_12_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram223_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_12_gram225_run0 : Option (Grid 12) := box19941_12_gram225_run0Rows.map Grid.ofRows
private theorem box19941_12_gram225_run0_eq : (box19941_12_gram223_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_12_gram225_run0 := by decide +kernel

private theorem box19941_12_gram225_run : box19941_12_gram223_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_12_gram225_run0 :=
  box19941_12_gram225_run0_eq

def box19941_12_gram225 : Tree 12 := .close 1 0xb084
private theorem box19941_12_gram225_checked : box19941_12_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram223_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram225_run (by decide +kernel)

def box19941_12_gram223 : Tree 12 := .split 0 0x0 4 11 (182923577977626) box19941_12_gram224 box19941_12_gram225
private theorem box19941_12_gram223_checked : box19941_12_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram222_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram223_run box19941_12_gram223_left_eq box19941_12_gram223_right_eq box19941_12_gram224_checked box19941_12_gram225_checked

private def box19941_12_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram222_right.bind (run row19941Orientation.signs 3 0xb052b231b031))).map Grid.toRows)
private def box19941_12_gram226_run0 : Option (Grid 12) := box19941_12_gram226_run0Rows.map Grid.ofRows
private theorem box19941_12_gram226_run0_eq : (box19941_12_gram222_right.bind (run row19941Orientation.signs 3 0xb052b231b031)) = box19941_12_gram226_run0 := by decide +kernel

private theorem box19941_12_gram226_run : box19941_12_gram222_right.bind (run row19941Orientation.signs 3 0xb052b231b031) = box19941_12_gram226_run0 :=
  box19941_12_gram226_run0_eq

def box19941_12_gram226 : Tree 12 := .close 3 0xb052b231b031
private theorem box19941_12_gram226_checked : box19941_12_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram222_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram226_run (by decide +kernel)

def box19941_12_gram222 : Tree 12 := .split 4 0xb35254b1b231b1a4 3 11 (-76772878881980) box19941_12_gram223 box19941_12_gram226
private theorem box19941_12_gram222_checked : box19941_12_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram214_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram222_run box19941_12_gram222_left_eq box19941_12_gram222_right_eq box19941_12_gram223_checked box19941_12_gram226_checked

def box19941_12_gram214 : Tree 12 := .split 0 0x0 4 11 (159657939421676) box19941_12_gram215 box19941_12_gram222
private theorem box19941_12_gram214_checked : box19941_12_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram213_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram214_run box19941_12_gram214_left_eq box19941_12_gram214_right_eq box19941_12_gram215_checked box19941_12_gram222_checked

private theorem box19941_12_gram227_run : box19941_12_gram213_right.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram213_right :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram213_right

private def box19941_12_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram213_right 0 0 3 11 (-66595385197878) false).map Grid.toRows)
private def box19941_12_gram227_left : Option (Grid 12) := box19941_12_gram227_leftRows.map Grid.ofRows
private theorem box19941_12_gram227_left_eq : splitChild? row19941Orientation.signs box19941_12_gram213_right 0 0 3 11 (-66595385197878) false = box19941_12_gram227_left := by decide +kernel

private def box19941_12_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram213_right 0 0 3 11 (-66595385197878) true).map Grid.toRows)
private def box19941_12_gram227_right : Option (Grid 12) := box19941_12_gram227_rightRows.map Grid.ofRows
private theorem box19941_12_gram227_right_eq : splitChild? row19941Orientation.signs box19941_12_gram213_right 0 0 3 11 (-66595385197878) true = box19941_12_gram227_right := by decide +kernel

private theorem box19941_12_gram228_run : box19941_12_gram227_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram227_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram227_left

private def box19941_12_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram227_left 0 0 4 11 (159657939421676) false).map Grid.toRows)
private def box19941_12_gram228_left : Option (Grid 12) := box19941_12_gram228_leftRows.map Grid.ofRows
private theorem box19941_12_gram228_left_eq : splitChild? row19941Orientation.signs box19941_12_gram227_left 0 0 4 11 (159657939421676) false = box19941_12_gram228_left := by decide +kernel

private def box19941_12_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram227_left 0 0 4 11 (159657939421676) true).map Grid.toRows)
private def box19941_12_gram228_right : Option (Grid 12) := box19941_12_gram228_rightRows.map Grid.ofRows
private theorem box19941_12_gram228_right_eq : splitChild? row19941Orientation.signs box19941_12_gram227_left 0 0 4 11 (159657939421676) true = box19941_12_gram228_right := by decide +kernel

private theorem box19941_12_gram229_run : box19941_12_gram228_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram228_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram228_left

private def box19941_12_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram228_left 0 0 1 11 (89861023753827) false).map Grid.toRows)
private def box19941_12_gram229_left : Option (Grid 12) := box19941_12_gram229_leftRows.map Grid.ofRows
private theorem box19941_12_gram229_left_eq : splitChild? row19941Orientation.signs box19941_12_gram228_left 0 0 1 11 (89861023753827) false = box19941_12_gram229_left := by decide +kernel

private def box19941_12_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram228_left 0 0 1 11 (89861023753827) true).map Grid.toRows)
private def box19941_12_gram229_right : Option (Grid 12) := box19941_12_gram229_rightRows.map Grid.ofRows
private theorem box19941_12_gram229_right_eq : splitChild? row19941Orientation.signs box19941_12_gram228_left 0 0 1 11 (89861023753827) true = box19941_12_gram229_right := by decide +kernel

private def box19941_12_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram229_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_12_gram230_run0 : Option (Grid 12) := box19941_12_gram230_run0Rows.map Grid.ofRows
private theorem box19941_12_gram230_run0_eq : (box19941_12_gram229_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_12_gram230_run0 := by decide +kernel

private theorem box19941_12_gram230_run : box19941_12_gram229_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_12_gram230_run0 :=
  box19941_12_gram230_run0_eq

private def box19941_12_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram230_run0 0 0 3 11 (-89861023753828) false).map Grid.toRows)
private def box19941_12_gram230_left : Option (Grid 12) := box19941_12_gram230_leftRows.map Grid.ofRows
private theorem box19941_12_gram230_left_eq : splitChild? row19941Orientation.signs box19941_12_gram230_run0 0 0 3 11 (-89861023753828) false = box19941_12_gram230_left := by decide +kernel

private def box19941_12_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram230_run0 0 0 3 11 (-89861023753828) true).map Grid.toRows)
private def box19941_12_gram230_right : Option (Grid 12) := box19941_12_gram230_rightRows.map Grid.ofRows
private theorem box19941_12_gram230_right_eq : splitChild? row19941Orientation.signs box19941_12_gram230_run0 0 0 3 11 (-89861023753828) true = box19941_12_gram230_right := by decide +kernel

private def box19941_12_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram230_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_12_gram231_run0 : Option (Grid 12) := box19941_12_gram231_run0Rows.map Grid.ofRows
private theorem box19941_12_gram231_run0_eq : (box19941_12_gram230_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731)) = box19941_12_gram231_run0 := by decide +kernel

private theorem box19941_12_gram231_run : box19941_12_gram230_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731) = box19941_12_gram231_run0 :=
  box19941_12_gram231_run0_eq

def box19941_12_gram231 : Tree 12 := .close 6 0xb7a474b1b7a1b74174bab731
private theorem box19941_12_gram231_checked : box19941_12_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram230_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram231_run (by decide +kernel)

private def box19941_12_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram230_right.bind (run row19941Orientation.signs 3 0xb25353b1b231))).map Grid.toRows)
private def box19941_12_gram232_run0 : Option (Grid 12) := box19941_12_gram232_run0Rows.map Grid.ofRows
private theorem box19941_12_gram232_run0_eq : (box19941_12_gram230_right.bind (run row19941Orientation.signs 3 0xb25353b1b231)) = box19941_12_gram232_run0 := by decide +kernel

private theorem box19941_12_gram232_run : box19941_12_gram230_right.bind (run row19941Orientation.signs 3 0xb25353b1b231) = box19941_12_gram232_run0 :=
  box19941_12_gram232_run0_eq

def box19941_12_gram232 : Tree 12 := .close 3 0xb25353b1b231
private theorem box19941_12_gram232_checked : box19941_12_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram230_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram232_run (by decide +kernel)

def box19941_12_gram230 : Tree 12 := .split 1 0xa1b4 3 11 (-89861023753828) box19941_12_gram231 box19941_12_gram232
private theorem box19941_12_gram230_checked : box19941_12_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram229_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram230_run box19941_12_gram230_left_eq box19941_12_gram230_right_eq box19941_12_gram231_checked box19941_12_gram232_checked

private def box19941_12_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram229_right.bind (run row19941Orientation.signs 13 0x74b1b471b74174ba71bab74174bab74174bab721a1b4b253b251))).map Grid.toRows)
private def box19941_12_gram233_run0 : Option (Grid 12) := box19941_12_gram233_run0Rows.map Grid.ofRows
private theorem box19941_12_gram233_run0_eq : (box19941_12_gram229_right.bind (run row19941Orientation.signs 13 0x74b1b471b74174ba71bab74174bab74174bab721a1b4b253b251)) = box19941_12_gram233_run0 := by decide +kernel

private theorem box19941_12_gram233_run : box19941_12_gram229_right.bind (run row19941Orientation.signs 13 0x74b1b471b74174ba71bab74174bab74174bab721a1b4b253b251) = box19941_12_gram233_run0 :=
  box19941_12_gram233_run0_eq

def box19941_12_gram233 : Tree 12 := .close 13 0x74b1b471b74174ba71bab74174bab74174bab721a1b4b253b251
private theorem box19941_12_gram233_checked : box19941_12_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram229_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram233_run (by decide +kernel)

def box19941_12_gram229 : Tree 12 := .split 0 0x0 1 11 (89861023753827) box19941_12_gram230 box19941_12_gram233
private theorem box19941_12_gram229_checked : box19941_12_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram228_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram229_run box19941_12_gram229_left_eq box19941_12_gram229_right_eq box19941_12_gram230_checked box19941_12_gram233_checked

private def box19941_12_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram228_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_12_gram234_run0 : Option (Grid 12) := box19941_12_gram234_run0Rows.map Grid.ofRows
private theorem box19941_12_gram234_run0_eq : (box19941_12_gram228_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_12_gram234_run0 := by decide +kernel

private theorem box19941_12_gram234_run : box19941_12_gram228_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_12_gram234_run0 :=
  box19941_12_gram234_run0_eq

private def box19941_12_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram234_run0 0 0 1 11 (89861023753827) false).map Grid.toRows)
private def box19941_12_gram234_left : Option (Grid 12) := box19941_12_gram234_leftRows.map Grid.ofRows
private theorem box19941_12_gram234_left_eq : splitChild? row19941Orientation.signs box19941_12_gram234_run0 0 0 1 11 (89861023753827) false = box19941_12_gram234_left := by decide +kernel

private def box19941_12_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram234_run0 0 0 1 11 (89861023753827) true).map Grid.toRows)
private def box19941_12_gram234_right : Option (Grid 12) := box19941_12_gram234_rightRows.map Grid.ofRows
private theorem box19941_12_gram234_right_eq : splitChild? row19941Orientation.signs box19941_12_gram234_run0 0 0 1 11 (89861023753827) true = box19941_12_gram234_right := by decide +kernel

private def box19941_12_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram234_left.bind (run row19941Orientation.signs 2 0x84b0b051))).map Grid.toRows)
private def box19941_12_gram235_run0 : Option (Grid 12) := box19941_12_gram235_run0Rows.map Grid.ofRows
private theorem box19941_12_gram235_run0_eq : (box19941_12_gram234_left.bind (run row19941Orientation.signs 2 0x84b0b051)) = box19941_12_gram235_run0 := by decide +kernel

private theorem box19941_12_gram235_run : box19941_12_gram234_left.bind (run row19941Orientation.signs 2 0x84b0b051) = box19941_12_gram235_run0 :=
  box19941_12_gram235_run0_eq

private def box19941_12_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram235_run0 0 0 4 11 (182923577977626) false).map Grid.toRows)
private def box19941_12_gram235_left : Option (Grid 12) := box19941_12_gram235_leftRows.map Grid.ofRows
private theorem box19941_12_gram235_left_eq : splitChild? row19941Orientation.signs box19941_12_gram235_run0 0 0 4 11 (182923577977626) false = box19941_12_gram235_left := by decide +kernel

private def box19941_12_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram235_run0 0 0 4 11 (182923577977626) true).map Grid.toRows)
private def box19941_12_gram235_right : Option (Grid 12) := box19941_12_gram235_rightRows.map Grid.ofRows
private theorem box19941_12_gram235_right_eq : splitChild? row19941Orientation.signs box19941_12_gram235_run0 0 0 4 11 (182923577977626) true = box19941_12_gram235_right := by decide +kernel

private def box19941_12_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram235_left.bind (run row19941Orientation.signs 8 0x807487b370b3b7a1405174baa1b454b1))).map Grid.toRows)
private def box19941_12_gram236_run0 : Option (Grid 12) := box19941_12_gram236_run0Rows.map Grid.ofRows
private theorem box19941_12_gram236_run0_eq : (box19941_12_gram235_left.bind (run row19941Orientation.signs 8 0x807487b370b3b7a1405174baa1b454b1)) = box19941_12_gram236_run0 := by decide +kernel

private theorem box19941_12_gram236_run : box19941_12_gram235_left.bind (run row19941Orientation.signs 8 0x807487b370b3b7a1405174baa1b454b1) = box19941_12_gram236_run0 :=
  box19941_12_gram236_run0_eq

def box19941_12_gram236 : Tree 12 := .close 8 0x807487b370b3b7a1405174baa1b454b1
private theorem box19941_12_gram236_checked : box19941_12_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram235_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram236_run (by decide +kernel)

private def box19941_12_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram235_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_12_gram237_run0 : Option (Grid 12) := box19941_12_gram237_run0Rows.map Grid.ofRows
private theorem box19941_12_gram237_run0_eq : (box19941_12_gram235_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_12_gram237_run0 := by decide +kernel

private theorem box19941_12_gram237_run : box19941_12_gram235_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_12_gram237_run0 :=
  box19941_12_gram237_run0_eq

def box19941_12_gram237 : Tree 12 := .close 1 0xb084
private theorem box19941_12_gram237_checked : box19941_12_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram235_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram237_run (by decide +kernel)

def box19941_12_gram235 : Tree 12 := .split 2 0x84b0b051 4 11 (182923577977626) box19941_12_gram236 box19941_12_gram237
private theorem box19941_12_gram235_checked : box19941_12_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram234_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram235_run box19941_12_gram235_left_eq box19941_12_gram235_right_eq box19941_12_gram236_checked box19941_12_gram237_checked

private def box19941_12_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram234_right.bind (run row19941Orientation.signs 3 0xa2b5a5b1b251))).map Grid.toRows)
private def box19941_12_gram238_run0 : Option (Grid 12) := box19941_12_gram238_run0Rows.map Grid.ofRows
private theorem box19941_12_gram238_run0_eq : (box19941_12_gram234_right.bind (run row19941Orientation.signs 3 0xa2b5a5b1b251)) = box19941_12_gram238_run0 := by decide +kernel

private theorem box19941_12_gram238_run : box19941_12_gram234_right.bind (run row19941Orientation.signs 3 0xa2b5a5b1b251) = box19941_12_gram238_run0 :=
  box19941_12_gram238_run0_eq

private def box19941_12_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram238_run0 0 0 3 11 (-89861023753828) false).map Grid.toRows)
private def box19941_12_gram238_left : Option (Grid 12) := box19941_12_gram238_leftRows.map Grid.ofRows
private theorem box19941_12_gram238_left_eq : splitChild? row19941Orientation.signs box19941_12_gram238_run0 0 0 3 11 (-89861023753828) false = box19941_12_gram238_left := by decide +kernel

private def box19941_12_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram238_run0 0 0 3 11 (-89861023753828) true).map Grid.toRows)
private def box19941_12_gram238_right : Option (Grid 12) := box19941_12_gram238_rightRows.map Grid.ofRows
private theorem box19941_12_gram238_right_eq : splitChild? row19941Orientation.signs box19941_12_gram238_run0 0 0 3 11 (-89861023753828) true = box19941_12_gram238_right := by decide +kernel

private def box19941_12_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram238_left.bind (run row19941Orientation.signs 8 0x41baa1b7b4a7b7a4b7a1b74174bab731))).map Grid.toRows)
private def box19941_12_gram239_run0 : Option (Grid 12) := box19941_12_gram239_run0Rows.map Grid.ofRows
private theorem box19941_12_gram239_run0_eq : (box19941_12_gram238_left.bind (run row19941Orientation.signs 8 0x41baa1b7b4a7b7a4b7a1b74174bab731)) = box19941_12_gram239_run0 := by decide +kernel

private theorem box19941_12_gram239_run : box19941_12_gram238_left.bind (run row19941Orientation.signs 8 0x41baa1b7b4a7b7a4b7a1b74174bab731) = box19941_12_gram239_run0 :=
  box19941_12_gram239_run0_eq

def box19941_12_gram239 : Tree 12 := .close 8 0x41baa1b7b4a7b7a4b7a1b74174bab731
private theorem box19941_12_gram239_checked : box19941_12_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram238_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram239_run (by decide +kernel)

private def box19941_12_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram238_right.bind (run row19941Orientation.signs 27 0x63a5a375a36575a4a5b3a653536265327541a32121306320321074ba21b5b253536260526532a2b1b72150212130321021b5b25354b1))).map Grid.toRows)
private def box19941_12_gram240_run0 : Option (Grid 12) := box19941_12_gram240_run0Rows.map Grid.ofRows
private theorem box19941_12_gram240_run0_eq : (box19941_12_gram238_right.bind (run row19941Orientation.signs 27 0x63a5a375a36575a4a5b3a653536265327541a32121306320321074ba21b5b253536260526532a2b1b72150212130321021b5b25354b1)) = box19941_12_gram240_run0 := by decide +kernel

private theorem box19941_12_gram240_run : box19941_12_gram238_right.bind (run row19941Orientation.signs 27 0x63a5a375a36575a4a5b3a653536265327541a32121306320321074ba21b5b253536260526532a2b1b72150212130321021b5b25354b1) = box19941_12_gram240_run0 :=
  box19941_12_gram240_run0_eq

def box19941_12_gram240 : Tree 12 := .close 27 0x63a5a375a36575a4a5b3a653536265327541a32121306320321074ba21b5b253536260526532a2b1b72150212130321021b5b25354b1
private theorem box19941_12_gram240_checked : box19941_12_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram238_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram240_run (by decide +kernel)

def box19941_12_gram238 : Tree 12 := .split 3 0xa2b5a5b1b251 3 11 (-89861023753828) box19941_12_gram239 box19941_12_gram240
private theorem box19941_12_gram238_checked : box19941_12_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram234_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram238_run box19941_12_gram238_left_eq box19941_12_gram238_right_eq box19941_12_gram239_checked box19941_12_gram240_checked

def box19941_12_gram234 : Tree 12 := .split 1 0xa1b4 1 11 (89861023753827) box19941_12_gram235 box19941_12_gram238
private theorem box19941_12_gram234_checked : box19941_12_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram228_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram234_run box19941_12_gram234_left_eq box19941_12_gram234_right_eq box19941_12_gram235_checked box19941_12_gram238_checked

def box19941_12_gram228 : Tree 12 := .split 0 0x0 4 11 (159657939421676) box19941_12_gram229 box19941_12_gram234
private theorem box19941_12_gram228_checked : box19941_12_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram227_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram228_run box19941_12_gram228_left_eq box19941_12_gram228_right_eq box19941_12_gram229_checked box19941_12_gram234_checked

private def box19941_12_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram227_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_12_gram241_run0 : Option (Grid 12) := box19941_12_gram241_run0Rows.map Grid.ofRows
private theorem box19941_12_gram241_run0_eq : (box19941_12_gram227_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_12_gram241_run0 := by decide +kernel

private theorem box19941_12_gram241_run : box19941_12_gram227_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_12_gram241_run0 :=
  box19941_12_gram241_run0_eq

def box19941_12_gram241 : Tree 12 := .close 2 0xb253b231
private theorem box19941_12_gram241_checked : box19941_12_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram227_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram241_run (by decide +kernel)

def box19941_12_gram227 : Tree 12 := .split 0 0x0 3 11 (-66595385197878) box19941_12_gram228 box19941_12_gram241
private theorem box19941_12_gram227_checked : box19941_12_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram213_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram227_run box19941_12_gram227_left_eq box19941_12_gram227_right_eq box19941_12_gram228_checked box19941_12_gram241_checked

def box19941_12_gram213 : Tree 12 := .split 0 0x0 1 11 (66595385197877) box19941_12_gram214 box19941_12_gram227
private theorem box19941_12_gram213_checked : box19941_12_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram159_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram213_run box19941_12_gram213_left_eq box19941_12_gram213_right_eq box19941_12_gram214_checked box19941_12_gram227_checked

def box19941_12_gram159 : Tree 12 := .split 1 0xb083 4 11 (113126662309777) box19941_12_gram160 box19941_12_gram213
theorem box19941_12_gram159_checked : box19941_12_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram159_run box19941_12_gram159_left_eq box19941_12_gram159_right_eq box19941_12_gram160_checked box19941_12_gram213_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
