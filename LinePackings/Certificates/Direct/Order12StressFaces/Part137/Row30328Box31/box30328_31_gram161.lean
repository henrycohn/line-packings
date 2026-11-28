module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram27_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_31_gram161_run0 : Option (Grid 12) := box30328_31_gram161_run0Rows.map Grid.ofRows
private theorem box30328_31_gram161_run0_eq : (box30328_31_gram27_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_31_gram161_run0 := by decide +kernel

private theorem box30328_31_gram161_run : box30328_31_gram27_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_31_gram161_run0 :=
  box30328_31_gram161_run0_eq

private def box30328_31_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram161_run0 0 0 0 5 (97653386698533) false).map Grid.toRows)
private def box30328_31_gram161_left : Option (Grid 12) := box30328_31_gram161_leftRows.map Grid.ofRows
private theorem box30328_31_gram161_left_eq : splitChild? row30328Orientation.signs box30328_31_gram161_run0 0 0 0 5 (97653386698533) false = box30328_31_gram161_left := by decide +kernel

private def box30328_31_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram161_run0 0 0 0 5 (97653386698533) true).map Grid.toRows)
private def box30328_31_gram161_right : Option (Grid 12) := box30328_31_gram161_rightRows.map Grid.ofRows
private theorem box30328_31_gram161_right_eq : splitChild? row30328Orientation.signs box30328_31_gram161_run0 0 0 0 5 (97653386698533) true = box30328_31_gram161_right := by decide +kernel

private def box30328_31_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram161_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
private def box30328_31_gram162_run0 : Option (Grid 12) := box30328_31_gram162_run0Rows.map Grid.ofRows
private theorem box30328_31_gram162_run0_eq : (box30328_31_gram161_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_31_gram162_run0 := by decide +kernel

private theorem box30328_31_gram162_run : box30328_31_gram161_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_31_gram162_run0 :=
  box30328_31_gram162_run0_eq

private def box30328_31_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram162_run0 0 0 0 7 (97653386698533) false).map Grid.toRows)
private def box30328_31_gram162_left : Option (Grid 12) := box30328_31_gram162_leftRows.map Grid.ofRows
private theorem box30328_31_gram162_left_eq : splitChild? row30328Orientation.signs box30328_31_gram162_run0 0 0 0 7 (97653386698533) false = box30328_31_gram162_left := by decide +kernel

private def box30328_31_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram162_run0 0 0 0 7 (97653386698533) true).map Grid.toRows)
private def box30328_31_gram162_right : Option (Grid 12) := box30328_31_gram162_rightRows.map Grid.ofRows
private theorem box30328_31_gram162_right_eq : splitChild? row30328Orientation.signs box30328_31_gram162_run0 0 0 0 7 (97653386698533) true = box30328_31_gram162_right := by decide +kernel

private def box30328_31_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram162_left.bind (run row30328Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30328_31_gram163_run0 : Option (Grid 12) := box30328_31_gram163_run0Rows.map Grid.ofRows
private theorem box30328_31_gram163_run0_eq : (box30328_31_gram162_left.bind (run row30328Orientation.signs 1 0xb0a7)) = box30328_31_gram163_run0 := by decide +kernel

private theorem box30328_31_gram163_run : box30328_31_gram162_left.bind (run row30328Orientation.signs 1 0xb0a7) = box30328_31_gram163_run0 :=
  box30328_31_gram163_run0_eq

private def box30328_31_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram163_run0 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram163_left : Option (Grid 12) := box30328_31_gram163_leftRows.map Grid.ofRows
private theorem box30328_31_gram163_left_eq : splitChild? row30328Orientation.signs box30328_31_gram163_run0 0 0 5 7 (-150627160340864) false = box30328_31_gram163_left := by decide +kernel

private def box30328_31_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram163_run0 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram163_right : Option (Grid 12) := box30328_31_gram163_rightRows.map Grid.ofRows
private theorem box30328_31_gram163_right_eq : splitChild? row30328Orientation.signs box30328_31_gram163_run0 0 0 5 7 (-150627160340864) true = box30328_31_gram163_right := by decide +kernel

private def box30328_31_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram163_left.bind (run row30328Orientation.signs 20 0x75217250715021507120721050b7b0a7a0b571a5b0a572a07120a0b7b0a772b5a1b5b2a5ba75a072))).map Grid.toRows)
private def box30328_31_gram164_run0 : Option (Grid 12) := box30328_31_gram164_run0Rows.map Grid.ofRows
private theorem box30328_31_gram164_run0_eq : (box30328_31_gram163_left.bind (run row30328Orientation.signs 20 0x75217250715021507120721050b7b0a7a0b571a5b0a572a07120a0b7b0a772b5a1b5b2a5ba75a072)) = box30328_31_gram164_run0 := by decide +kernel

private theorem box30328_31_gram164_run : box30328_31_gram163_left.bind (run row30328Orientation.signs 20 0x75217250715021507120721050b7b0a7a0b571a5b0a572a07120a0b7b0a772b5a1b5b2a5ba75a072) = box30328_31_gram164_run0 :=
  box30328_31_gram164_run0_eq

def box30328_31_gram164 : Tree 12 := .close 20 0x75217250715021507120721050b7b0a7a0b571a5b0a572a07120a0b7b0a772b5a1b5b2a5ba75a072
private theorem box30328_31_gram164_checked : box30328_31_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram163_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram164_run (by decide +kernel)

private def box30328_31_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram163_right.bind (run row30328Orientation.signs 4 0x75a0a0b7a0b5ba75))).map Grid.toRows)
private def box30328_31_gram165_run0 : Option (Grid 12) := box30328_31_gram165_run0Rows.map Grid.ofRows
private theorem box30328_31_gram165_run0_eq : (box30328_31_gram163_right.bind (run row30328Orientation.signs 4 0x75a0a0b7a0b5ba75)) = box30328_31_gram165_run0 := by decide +kernel

private theorem box30328_31_gram165_run : box30328_31_gram163_right.bind (run row30328Orientation.signs 4 0x75a0a0b7a0b5ba75) = box30328_31_gram165_run0 :=
  box30328_31_gram165_run0_eq

def box30328_31_gram165 : Tree 12 := .close 4 0x75a0a0b7a0b5ba75
private theorem box30328_31_gram165_checked : box30328_31_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram163_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram165_run (by decide +kernel)

def box30328_31_gram163 : Tree 12 := .split 1 0xb0a7 5 7 (-150627160340864) box30328_31_gram164 box30328_31_gram165
private theorem box30328_31_gram163_checked : box30328_31_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram162_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram163_run box30328_31_gram163_left_eq box30328_31_gram163_right_eq box30328_31_gram164_checked box30328_31_gram165_checked

private def box30328_31_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram162_right.bind (run row30328Orientation.signs 6 0xa672712072a6a073a6727230))).map Grid.toRows)
private def box30328_31_gram166_run0 : Option (Grid 12) := box30328_31_gram166_run0Rows.map Grid.ofRows
private theorem box30328_31_gram166_run0_eq : (box30328_31_gram162_right.bind (run row30328Orientation.signs 6 0xa672712072a6a073a6727230)) = box30328_31_gram166_run0 := by decide +kernel

private theorem box30328_31_gram166_run : box30328_31_gram162_right.bind (run row30328Orientation.signs 6 0xa672712072a6a073a6727230) = box30328_31_gram166_run0 :=
  box30328_31_gram166_run0_eq

private def box30328_31_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram166_run0 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram166_left : Option (Grid 12) := box30328_31_gram166_leftRows.map Grid.ofRows
private theorem box30328_31_gram166_left_eq : splitChild? row30328Orientation.signs box30328_31_gram166_run0 0 0 5 7 (-150627160340864) false = box30328_31_gram166_left := by decide +kernel

private def box30328_31_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram166_run0 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram166_right : Option (Grid 12) := box30328_31_gram166_rightRows.map Grid.ofRows
private theorem box30328_31_gram166_right_eq : splitChild? row30328Orientation.signs box30328_31_gram166_run0 0 0 5 7 (-150627160340864) true = box30328_31_gram166_right := by decide +kernel

private def box30328_31_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram166_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_31_gram167_run0 : Option (Grid 12) := box30328_31_gram167_run0Rows.map Grid.ofRows
private theorem box30328_31_gram167_run0_eq : (box30328_31_gram166_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_31_gram167_run0 := by decide +kernel

private theorem box30328_31_gram167_run : box30328_31_gram166_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_31_gram167_run0 :=
  box30328_31_gram167_run0_eq

private def box30328_31_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram167_run0 0 0 0 5 (86448839603442) false).map Grid.toRows)
private def box30328_31_gram167_left : Option (Grid 12) := box30328_31_gram167_leftRows.map Grid.ofRows
private theorem box30328_31_gram167_left_eq : splitChild? row30328Orientation.signs box30328_31_gram167_run0 0 0 0 5 (86448839603442) false = box30328_31_gram167_left := by decide +kernel

private def box30328_31_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram167_run0 0 0 0 5 (86448839603442) true).map Grid.toRows)
private def box30328_31_gram167_right : Option (Grid 12) := box30328_31_gram167_rightRows.map Grid.ofRows
private theorem box30328_31_gram167_right_eq : splitChild? row30328Orientation.signs box30328_31_gram167_run0 0 0 0 5 (86448839603442) true = box30328_31_gram167_right := by decide +kernel

private def box30328_31_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram167_left.bind (run row30328Orientation.signs 10 0x71a5a1b771a5712072a0a0b7a072a052b0512150))).map Grid.toRows)
private def box30328_31_gram168_run0 : Option (Grid 12) := box30328_31_gram168_run0Rows.map Grid.ofRows
private theorem box30328_31_gram168_run0_eq : (box30328_31_gram167_left.bind (run row30328Orientation.signs 10 0x71a5a1b771a5712072a0a0b7a072a052b0512150)) = box30328_31_gram168_run0 := by decide +kernel

private theorem box30328_31_gram168_run : box30328_31_gram167_left.bind (run row30328Orientation.signs 10 0x71a5a1b771a5712072a0a0b7a072a052b0512150) = box30328_31_gram168_run0 :=
  box30328_31_gram168_run0_eq

private def box30328_31_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram168_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram168_left : Option (Grid 12) := box30328_31_gram168_leftRows.map Grid.ofRows
private theorem box30328_31_gram168_left_eq : splitChild? row30328Orientation.signs box30328_31_gram168_run0 0 0 0 7 (108857933793623) false = box30328_31_gram168_left := by decide +kernel

private def box30328_31_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram168_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram168_right : Option (Grid 12) := box30328_31_gram168_rightRows.map Grid.ofRows
private theorem box30328_31_gram168_right_eq : splitChild? row30328Orientation.signs box30328_31_gram168_run0 0 0 0 7 (108857933793623) true = box30328_31_gram168_right := by decide +kernel

private def box30328_31_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram168_left.bind (run row30328Orientation.signs 3 0x217072507210))).map Grid.toRows)
private def box30328_31_gram169_run0 : Option (Grid 12) := box30328_31_gram169_run0Rows.map Grid.ofRows
private theorem box30328_31_gram169_run0_eq : (box30328_31_gram168_left.bind (run row30328Orientation.signs 3 0x217072507210)) = box30328_31_gram169_run0 := by decide +kernel

private theorem box30328_31_gram169_run : box30328_31_gram168_left.bind (run row30328Orientation.signs 3 0x217072507210) = box30328_31_gram169_run0 :=
  box30328_31_gram169_run0_eq

def box30328_31_gram169 : Tree 12 := .close 3 0x217072507210
private theorem box30328_31_gram169_checked : box30328_31_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram168_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram169_run (by decide +kernel)

private def box30328_31_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram168_right.bind (run row30328Orientation.signs 4 0x70a5a075a0727230))).map Grid.toRows)
private def box30328_31_gram170_run0 : Option (Grid 12) := box30328_31_gram170_run0Rows.map Grid.ofRows
private theorem box30328_31_gram170_run0_eq : (box30328_31_gram168_right.bind (run row30328Orientation.signs 4 0x70a5a075a0727230)) = box30328_31_gram170_run0 := by decide +kernel

private theorem box30328_31_gram170_run : box30328_31_gram168_right.bind (run row30328Orientation.signs 4 0x70a5a075a0727230) = box30328_31_gram170_run0 :=
  box30328_31_gram170_run0_eq

def box30328_31_gram170 : Tree 12 := .close 4 0x70a5a075a0727230
private theorem box30328_31_gram170_checked : box30328_31_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram168_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram170_run (by decide +kernel)

def box30328_31_gram168 : Tree 12 := .split 10 0x71a5a1b771a5712072a0a0b7a072a052b0512150 0 7 (108857933793623) box30328_31_gram169 box30328_31_gram170
private theorem box30328_31_gram168_checked : box30328_31_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram167_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram168_run box30328_31_gram168_left_eq box30328_31_gram168_right_eq box30328_31_gram169_checked box30328_31_gram170_checked

private def box30328_31_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram167_right.bind (run row30328Orientation.signs 2 0x71a52150))).map Grid.toRows)
private def box30328_31_gram171_run0 : Option (Grid 12) := box30328_31_gram171_run0Rows.map Grid.ofRows
private theorem box30328_31_gram171_run0_eq : (box30328_31_gram167_right.bind (run row30328Orientation.signs 2 0x71a52150)) = box30328_31_gram171_run0 := by decide +kernel

private theorem box30328_31_gram171_run : box30328_31_gram167_right.bind (run row30328Orientation.signs 2 0x71a52150) = box30328_31_gram171_run0 :=
  box30328_31_gram171_run0_eq

private def box30328_31_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram171_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram171_left : Option (Grid 12) := box30328_31_gram171_leftRows.map Grid.ofRows
private theorem box30328_31_gram171_left_eq : splitChild? row30328Orientation.signs box30328_31_gram171_run0 0 0 0 7 (108857933793623) false = box30328_31_gram171_left := by decide +kernel

private def box30328_31_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram171_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram171_right : Option (Grid 12) := box30328_31_gram171_rightRows.map Grid.ofRows
private theorem box30328_31_gram171_right_eq : splitChild? row30328Orientation.signs box30328_31_gram171_run0 0 0 0 7 (108857933793623) true = box30328_31_gram171_right := by decide +kernel

private def box30328_31_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram171_left.bind (run row30328Orientation.signs 4 0x2170725071507120))).map Grid.toRows)
private def box30328_31_gram172_run0 : Option (Grid 12) := box30328_31_gram172_run0Rows.map Grid.ofRows
private theorem box30328_31_gram172_run0_eq : (box30328_31_gram171_left.bind (run row30328Orientation.signs 4 0x2170725071507120)) = box30328_31_gram172_run0 := by decide +kernel

private theorem box30328_31_gram172_run : box30328_31_gram171_left.bind (run row30328Orientation.signs 4 0x2170725071507120) = box30328_31_gram172_run0 :=
  box30328_31_gram172_run0_eq

def box30328_31_gram172 : Tree 12 := .close 4 0x2170725071507120
private theorem box30328_31_gram172_checked : box30328_31_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram171_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram172_run (by decide +kernel)

private def box30328_31_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram171_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230))).map Grid.toRows)
private def box30328_31_gram173_run0 : Option (Grid 12) := box30328_31_gram173_run0Rows.map Grid.ofRows
private theorem box30328_31_gram173_run0_eq : (box30328_31_gram171_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230)) = box30328_31_gram173_run0 := by decide +kernel

private theorem box30328_31_gram173_run : box30328_31_gram171_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230) = box30328_31_gram173_run0 :=
  box30328_31_gram173_run0_eq

def box30328_31_gram173 : Tree 12 := .close 6 0x70a5a075a073a07272507230
private theorem box30328_31_gram173_checked : box30328_31_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram171_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram173_run (by decide +kernel)

def box30328_31_gram171 : Tree 12 := .split 2 0x71a52150 0 7 (108857933793623) box30328_31_gram172 box30328_31_gram173
private theorem box30328_31_gram171_checked : box30328_31_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram167_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram171_run box30328_31_gram171_left_eq box30328_31_gram171_right_eq box30328_31_gram172_checked box30328_31_gram173_checked

def box30328_31_gram167 : Tree 12 := .split 2 0xa1b5ba75 0 5 (86448839603442) box30328_31_gram168 box30328_31_gram171
private theorem box30328_31_gram167_checked : box30328_31_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram166_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram167_run box30328_31_gram167_left_eq box30328_31_gram167_right_eq box30328_31_gram168_checked box30328_31_gram171_checked

private def box30328_31_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram166_right.bind (run row30328Orientation.signs 16 0x7052725175a0725071207210a0b772b5a0b571a5b052a1b7b0a7b2a671a5ba75))).map Grid.toRows)
private def box30328_31_gram174_run0 : Option (Grid 12) := box30328_31_gram174_run0Rows.map Grid.ofRows
private theorem box30328_31_gram174_run0_eq : (box30328_31_gram166_right.bind (run row30328Orientation.signs 16 0x7052725175a0725071207210a0b772b5a0b571a5b052a1b7b0a7b2a671a5ba75)) = box30328_31_gram174_run0 := by decide +kernel

private theorem box30328_31_gram174_run : box30328_31_gram166_right.bind (run row30328Orientation.signs 16 0x7052725175a0725071207210a0b772b5a0b571a5b052a1b7b0a7b2a671a5ba75) = box30328_31_gram174_run0 :=
  box30328_31_gram174_run0_eq

def box30328_31_gram174 : Tree 12 := .close 16 0x7052725175a0725071207210a0b772b5a0b571a5b052a1b7b0a7b2a671a5ba75
private theorem box30328_31_gram174_checked : box30328_31_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram166_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram174_run (by decide +kernel)

def box30328_31_gram166 : Tree 12 := .split 6 0xa672712072a6a073a6727230 5 7 (-150627160340864) box30328_31_gram167 box30328_31_gram174
private theorem box30328_31_gram166_checked : box30328_31_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram162_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram166_run box30328_31_gram166_left_eq box30328_31_gram166_right_eq box30328_31_gram167_checked box30328_31_gram174_checked

def box30328_31_gram162 : Tree 12 := .split 3 0xa052b0512150 0 7 (97653386698533) box30328_31_gram163 box30328_31_gram166
private theorem box30328_31_gram162_checked : box30328_31_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram161_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram162_run box30328_31_gram162_left_eq box30328_31_gram162_right_eq box30328_31_gram163_checked box30328_31_gram166_checked

private def box30328_31_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram161_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_31_gram175_run0 : Option (Grid 12) := box30328_31_gram175_run0Rows.map Grid.ofRows
private theorem box30328_31_gram175_run0_eq : (box30328_31_gram161_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_31_gram175_run0 := by decide +kernel

private theorem box30328_31_gram175_run : box30328_31_gram161_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_31_gram175_run0 :=
  box30328_31_gram175_run0_eq

private def box30328_31_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram175_run0 0 0 0 7 (97653386698533) false).map Grid.toRows)
private def box30328_31_gram175_left : Option (Grid 12) := box30328_31_gram175_leftRows.map Grid.ofRows
private theorem box30328_31_gram175_left_eq : splitChild? row30328Orientation.signs box30328_31_gram175_run0 0 0 0 7 (97653386698533) false = box30328_31_gram175_left := by decide +kernel

private def box30328_31_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram175_run0 0 0 0 7 (97653386698533) true).map Grid.toRows)
private def box30328_31_gram175_right : Option (Grid 12) := box30328_31_gram175_rightRows.map Grid.ofRows
private theorem box30328_31_gram175_right_eq : splitChild? row30328Orientation.signs box30328_31_gram175_run0 0 0 0 7 (97653386698533) true = box30328_31_gram175_right := by decide +kernel

private theorem box30328_31_gram176_run : box30328_31_gram175_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram175_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram175_left

private def box30328_31_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram175_left 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram176_left : Option (Grid 12) := box30328_31_gram176_leftRows.map Grid.ofRows
private theorem box30328_31_gram176_left_eq : splitChild? row30328Orientation.signs box30328_31_gram175_left 0 0 5 7 (-150627160340864) false = box30328_31_gram176_left := by decide +kernel

private def box30328_31_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram175_left 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram176_right : Option (Grid 12) := box30328_31_gram176_rightRows.map Grid.ofRows
private theorem box30328_31_gram176_right_eq : splitChild? row30328Orientation.signs box30328_31_gram175_left 0 0 5 7 (-150627160340864) true = box30328_31_gram176_right := by decide +kernel

private def box30328_31_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram176_left.bind (run row30328Orientation.signs 19 0x20a7a2b572b5b275a075a051b2107210a1b7a0b7b0a771a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram177_run0 : Option (Grid 12) := box30328_31_gram177_run0Rows.map Grid.ofRows
private theorem box30328_31_gram177_run0_eq : (box30328_31_gram176_left.bind (run row30328Orientation.signs 19 0x20a7a2b572b5b275a075a051b2107210a1b7a0b7b0a771a5b052a051712072b5a1b5b2a5ba75)) = box30328_31_gram177_run0 := by decide +kernel

private theorem box30328_31_gram177_run : box30328_31_gram176_left.bind (run row30328Orientation.signs 19 0x20a7a2b572b5b275a075a051b2107210a1b7a0b7b0a771a5b052a051712072b5a1b5b2a5ba75) = box30328_31_gram177_run0 :=
  box30328_31_gram177_run0_eq

def box30328_31_gram177 : Tree 12 := .close 19 0x20a7a2b572b5b275a075a051b2107210a1b7a0b7b0a771a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_31_gram177_checked : box30328_31_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram176_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram177_run (by decide +kernel)

private def box30328_31_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram176_right.bind (run row30328Orientation.signs 8 0xb0a7a0b6b0756075b05265a7b2a6ba75))).map Grid.toRows)
private def box30328_31_gram178_run0 : Option (Grid 12) := box30328_31_gram178_run0Rows.map Grid.ofRows
private theorem box30328_31_gram178_run0_eq : (box30328_31_gram176_right.bind (run row30328Orientation.signs 8 0xb0a7a0b6b0756075b05265a7b2a6ba75)) = box30328_31_gram178_run0 := by decide +kernel

private theorem box30328_31_gram178_run : box30328_31_gram176_right.bind (run row30328Orientation.signs 8 0xb0a7a0b6b0756075b05265a7b2a6ba75) = box30328_31_gram178_run0 :=
  box30328_31_gram178_run0_eq

def box30328_31_gram178 : Tree 12 := .close 8 0xb0a7a0b6b0756075b05265a7b2a6ba75
private theorem box30328_31_gram178_checked : box30328_31_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram176_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram178_run (by decide +kernel)

def box30328_31_gram176 : Tree 12 := .split 0 0x0 5 7 (-150627160340864) box30328_31_gram177 box30328_31_gram178
private theorem box30328_31_gram176_checked : box30328_31_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram175_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram176_run box30328_31_gram176_left_eq box30328_31_gram176_right_eq box30328_31_gram177_checked box30328_31_gram178_checked

private def box30328_31_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram175_right.bind (run row30328Orientation.signs 6 0x72a6a67272a6a07332707230))).map Grid.toRows)
private def box30328_31_gram179_run0 : Option (Grid 12) := box30328_31_gram179_run0Rows.map Grid.ofRows
private theorem box30328_31_gram179_run0_eq : (box30328_31_gram175_right.bind (run row30328Orientation.signs 6 0x72a6a67272a6a07332707230)) = box30328_31_gram179_run0 := by decide +kernel

private theorem box30328_31_gram179_run : box30328_31_gram175_right.bind (run row30328Orientation.signs 6 0x72a6a67272a6a07332707230) = box30328_31_gram179_run0 :=
  box30328_31_gram179_run0_eq

private def box30328_31_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram179_run0 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram179_left : Option (Grid 12) := box30328_31_gram179_leftRows.map Grid.ofRows
private theorem box30328_31_gram179_left_eq : splitChild? row30328Orientation.signs box30328_31_gram179_run0 0 0 5 7 (-150627160340864) false = box30328_31_gram179_left := by decide +kernel

private def box30328_31_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram179_run0 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram179_right : Option (Grid 12) := box30328_31_gram179_rightRows.map Grid.ofRows
private theorem box30328_31_gram179_right_eq : splitChild? row30328Orientation.signs box30328_31_gram179_run0 0 0 5 7 (-150627160340864) true = box30328_31_gram179_right := by decide +kernel

private def box30328_31_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram179_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_31_gram180_run0 : Option (Grid 12) := box30328_31_gram180_run0Rows.map Grid.ofRows
private theorem box30328_31_gram180_run0_eq : (box30328_31_gram179_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_31_gram180_run0 := by decide +kernel

private theorem box30328_31_gram180_run : box30328_31_gram179_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_31_gram180_run0 :=
  box30328_31_gram180_run0_eq

private def box30328_31_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram180_run0 0 0 0 5 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram180_left : Option (Grid 12) := box30328_31_gram180_leftRows.map Grid.ofRows
private theorem box30328_31_gram180_left_eq : splitChild? row30328Orientation.signs box30328_31_gram180_run0 0 0 0 5 (108857933793623) false = box30328_31_gram180_left := by decide +kernel

private def box30328_31_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram180_run0 0 0 0 5 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram180_right : Option (Grid 12) := box30328_31_gram180_rightRows.map Grid.ofRows
private theorem box30328_31_gram180_right_eq : splitChild? row30328Orientation.signs box30328_31_gram180_run0 0 0 0 5 (108857933793623) true = box30328_31_gram180_right := by decide +kernel

private def box30328_31_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram180_left.bind (run row30328Orientation.signs 16 0x71a5a1b77120721071a5a1b77120721071a5a1b77120721071a5a1b771202150))).map Grid.toRows)
private def box30328_31_gram181_run0 : Option (Grid 12) := box30328_31_gram181_run0Rows.map Grid.ofRows
private theorem box30328_31_gram181_run0_eq : (box30328_31_gram180_left.bind (run row30328Orientation.signs 16 0x71a5a1b77120721071a5a1b77120721071a5a1b77120721071a5a1b771202150)) = box30328_31_gram181_run0 := by decide +kernel

private theorem box30328_31_gram181_run : box30328_31_gram180_left.bind (run row30328Orientation.signs 16 0x71a5a1b77120721071a5a1b77120721071a5a1b77120721071a5a1b771202150) = box30328_31_gram181_run0 :=
  box30328_31_gram181_run0_eq

private def box30328_31_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram181_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram181_left : Option (Grid 12) := box30328_31_gram181_leftRows.map Grid.ofRows
private theorem box30328_31_gram181_left_eq : splitChild? row30328Orientation.signs box30328_31_gram181_run0 0 0 0 7 (108857933793623) false = box30328_31_gram181_left := by decide +kernel

private def box30328_31_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram181_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram181_right : Option (Grid 12) := box30328_31_gram181_rightRows.map Grid.ofRows
private theorem box30328_31_gram181_right_eq : splitChild? row30328Orientation.signs box30328_31_gram181_run0 0 0 0 7 (108857933793623) true = box30328_31_gram181_right := by decide +kernel

private def box30328_31_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram181_left.bind (run row30328Orientation.signs 3 0x517071507120))).map Grid.toRows)
private def box30328_31_gram182_run0 : Option (Grid 12) := box30328_31_gram182_run0Rows.map Grid.ofRows
private theorem box30328_31_gram182_run0_eq : (box30328_31_gram181_left.bind (run row30328Orientation.signs 3 0x517071507120)) = box30328_31_gram182_run0 := by decide +kernel

private theorem box30328_31_gram182_run : box30328_31_gram181_left.bind (run row30328Orientation.signs 3 0x517071507120) = box30328_31_gram182_run0 :=
  box30328_31_gram182_run0_eq

def box30328_31_gram182 : Tree 12 := .close 3 0x517071507120
private theorem box30328_31_gram182_checked : box30328_31_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram181_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram182_run (by decide +kernel)

private def box30328_31_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram181_right.bind (run row30328Orientation.signs 10 0x70a5a075a0727251a0517150a1207120a0727230))).map Grid.toRows)
private def box30328_31_gram183_run0 : Option (Grid 12) := box30328_31_gram183_run0Rows.map Grid.ofRows
private theorem box30328_31_gram183_run0_eq : (box30328_31_gram181_right.bind (run row30328Orientation.signs 10 0x70a5a075a0727251a0517150a1207120a0727230)) = box30328_31_gram183_run0 := by decide +kernel

private theorem box30328_31_gram183_run : box30328_31_gram181_right.bind (run row30328Orientation.signs 10 0x70a5a075a0727251a0517150a1207120a0727230) = box30328_31_gram183_run0 :=
  box30328_31_gram183_run0_eq

def box30328_31_gram183 : Tree 12 := .close 10 0x70a5a075a0727251a0517150a1207120a0727230
private theorem box30328_31_gram183_checked : box30328_31_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram181_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram183_run (by decide +kernel)

def box30328_31_gram181 : Tree 12 := .split 16 0x71a5a1b77120721071a5a1b77120721071a5a1b77120721071a5a1b771202150 0 7 (108857933793623) box30328_31_gram182 box30328_31_gram183
private theorem box30328_31_gram181_checked : box30328_31_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram180_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram181_run box30328_31_gram181_left_eq box30328_31_gram181_right_eq box30328_31_gram182_checked box30328_31_gram183_checked

private def box30328_31_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram180_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_31_gram184_run0 : Option (Grid 12) := box30328_31_gram184_run0Rows.map Grid.ofRows
private theorem box30328_31_gram184_run0_eq : (box30328_31_gram180_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_31_gram184_run0 := by decide +kernel

private theorem box30328_31_gram184_run : box30328_31_gram180_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_31_gram184_run0 :=
  box30328_31_gram184_run0_eq

private def box30328_31_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram184_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram184_left : Option (Grid 12) := box30328_31_gram184_leftRows.map Grid.ofRows
private theorem box30328_31_gram184_left_eq : splitChild? row30328Orientation.signs box30328_31_gram184_run0 0 0 0 7 (108857933793623) false = box30328_31_gram184_left := by decide +kernel

private def box30328_31_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram184_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram184_right : Option (Grid 12) := box30328_31_gram184_rightRows.map Grid.ofRows
private theorem box30328_31_gram184_right_eq : splitChild? row30328Orientation.signs box30328_31_gram184_run0 0 0 0 7 (108857933793623) true = box30328_31_gram184_right := by decide +kernel

private def box30328_31_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram184_left.bind (run row30328Orientation.signs 7 0x52707250721071a5a17271207210))).map Grid.toRows)
private def box30328_31_gram185_run0 : Option (Grid 12) := box30328_31_gram185_run0Rows.map Grid.ofRows
private theorem box30328_31_gram185_run0_eq : (box30328_31_gram184_left.bind (run row30328Orientation.signs 7 0x52707250721071a5a17271207210)) = box30328_31_gram185_run0 := by decide +kernel

private theorem box30328_31_gram185_run : box30328_31_gram184_left.bind (run row30328Orientation.signs 7 0x52707250721071a5a17271207210) = box30328_31_gram185_run0 :=
  box30328_31_gram185_run0_eq

def box30328_31_gram185 : Tree 12 := .close 7 0x52707250721071a5a17271207210
private theorem box30328_31_gram185_checked : box30328_31_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram184_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram185_run (by decide +kernel)

private def box30328_31_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram184_right.bind (run row30328Orientation.signs 32 0x827676b565838673875382536372725165b053707150823071305320321053b7b3a5b0738073a372b3a031705320321053a7a3723172a0726072b052b27132707210b0a771a5a051a1b771207230))).map Grid.toRows)
private def box30328_31_gram186_run0 : Option (Grid 12) := box30328_31_gram186_run0Rows.map Grid.ofRows
private theorem box30328_31_gram186_run0_eq : (box30328_31_gram184_right.bind (run row30328Orientation.signs 32 0x827676b565838673875382536372725165b053707150823071305320321053b7b3a5b0738073a372b3a031705320321053a7a3723172a0726072b052b27132707210b0a771a5a051a1b771207230)) = box30328_31_gram186_run0 := by decide +kernel

private def box30328_31_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram186_run0.bind (run row30328Orientation.signs 7 0x827676b565838673875382536372))).map Grid.toRows)
private def box30328_31_gram186_run32 : Option (Grid 12) := box30328_31_gram186_run32Rows.map Grid.ofRows
private theorem box30328_31_gram186_run32_eq : (box30328_31_gram186_run0.bind (run row30328Orientation.signs 7 0x827676b565838673875382536372)) = box30328_31_gram186_run32 := by decide +kernel

private theorem box30328_31_gram186_run : box30328_31_gram184_right.bind (run row30328Orientation.signs 39 0x827676b565838673875382536372725165b053707150823071305320321053b7b3a5b0738073a372b3a031705320321053a7a3723172a0726072b052b27132707210b0a771a5a051a1b771207230) = box30328_31_gram186_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x827676b565838673875382536372725165b053707150823071305320321053b7b3a5b0738073a372b3a031705320321053a7a3723172a0726072b052b27132707210b0a771a5a051a1b771207230 box30328_31_gram186_run0_eq (box30328_31_gram186_run32_eq)

def box30328_31_gram186 : Tree 12 := .close 39 0x827676b565838673875382536372725165b053707150823071305320321053b7b3a5b0738073a372b3a031705320321053a7a3723172a0726072b052b27132707210b0a771a5a051a1b771207230
private theorem box30328_31_gram186_checked : box30328_31_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram184_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram186_run (by decide +kernel)

def box30328_31_gram184 : Tree 12 := .split 2 0x31202150 0 7 (108857933793623) box30328_31_gram185 box30328_31_gram186
private theorem box30328_31_gram184_checked : box30328_31_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram180_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram184_run box30328_31_gram184_left_eq box30328_31_gram184_right_eq box30328_31_gram185_checked box30328_31_gram186_checked

def box30328_31_gram180 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (108857933793623) box30328_31_gram181 box30328_31_gram184
private theorem box30328_31_gram180_checked : box30328_31_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram179_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram180_run box30328_31_gram180_left_eq box30328_31_gram180_right_eq box30328_31_gram181_checked box30328_31_gram184_checked

private def box30328_31_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram179_right.bind (run row30328Orientation.signs 17 0xa07575a0a0b7a0b5b0a5a0b7b0a7b0a5a051a120a0b7b0a7b052a051b2a6a1b5ba75))).map Grid.toRows)
private def box30328_31_gram187_run0 : Option (Grid 12) := box30328_31_gram187_run0Rows.map Grid.ofRows
private theorem box30328_31_gram187_run0_eq : (box30328_31_gram179_right.bind (run row30328Orientation.signs 17 0xa07575a0a0b7a0b5b0a5a0b7b0a7b0a5a051a120a0b7b0a7b052a051b2a6a1b5ba75)) = box30328_31_gram187_run0 := by decide +kernel

private theorem box30328_31_gram187_run : box30328_31_gram179_right.bind (run row30328Orientation.signs 17 0xa07575a0a0b7a0b5b0a5a0b7b0a7b0a5a051a120a0b7b0a7b052a051b2a6a1b5ba75) = box30328_31_gram187_run0 :=
  box30328_31_gram187_run0_eq

def box30328_31_gram187 : Tree 12 := .close 17 0xa07575a0a0b7a0b5b0a5a0b7b0a7b0a5a051a120a0b7b0a7b052a051b2a6a1b5ba75
private theorem box30328_31_gram187_checked : box30328_31_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram179_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram187_run (by decide +kernel)

def box30328_31_gram179 : Tree 12 := .split 6 0x72a6a67272a6a07332707230 5 7 (-150627160340864) box30328_31_gram180 box30328_31_gram187
private theorem box30328_31_gram179_checked : box30328_31_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram175_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram179_run box30328_31_gram179_left_eq box30328_31_gram179_right_eq box30328_31_gram180_checked box30328_31_gram187_checked

def box30328_31_gram175 : Tree 12 := .split 1 0x2150 0 7 (97653386698533) box30328_31_gram176 box30328_31_gram179
private theorem box30328_31_gram175_checked : box30328_31_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram161_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram175_run box30328_31_gram175_left_eq box30328_31_gram175_right_eq box30328_31_gram176_checked box30328_31_gram179_checked

def box30328_31_gram161 : Tree 12 := .split 2 0xa1b5ba75 0 5 (97653386698533) box30328_31_gram162 box30328_31_gram175
theorem box30328_31_gram161_checked : box30328_31_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram27_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram161_run box30328_31_gram161_left_eq box30328_31_gram161_right_eq box30328_31_gram162_checked box30328_31_gram175_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
