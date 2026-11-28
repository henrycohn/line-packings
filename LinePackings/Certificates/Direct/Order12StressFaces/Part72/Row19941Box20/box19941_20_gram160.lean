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
private theorem box19941_20_gram160_run : box19941_20_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram2_right

private def box19941_20_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram2_right 0 0 4 11 (161851649837042) false).map Grid.toRows)
private def box19941_20_gram160_left : Option (Grid 12) := box19941_20_gram160_leftRows.map Grid.ofRows
private theorem box19941_20_gram160_left_eq : splitChild? row19941Orientation.signs box19941_20_gram2_right 0 0 4 11 (161851649837042) false = box19941_20_gram160_left := by decide +kernel

private def box19941_20_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram2_right 0 0 4 11 (161851649837042) true).map Grid.toRows)
private def box19941_20_gram160_right : Option (Grid 12) := box19941_20_gram160_rightRows.map Grid.ofRows
private theorem box19941_20_gram160_right_eq : splitChild? row19941Orientation.signs box19941_20_gram2_right 0 0 4 11 (161851649837042) true = box19941_20_gram160_right := by decide +kernel

private theorem box19941_20_gram161_run : box19941_20_gram160_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram160_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram160_left

private def box19941_20_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram160_left 0 0 1 11 (70221029188514) false).map Grid.toRows)
private def box19941_20_gram161_left : Option (Grid 12) := box19941_20_gram161_leftRows.map Grid.ofRows
private theorem box19941_20_gram161_left_eq : splitChild? row19941Orientation.signs box19941_20_gram160_left 0 0 1 11 (70221029188514) false = box19941_20_gram161_left := by decide +kernel

private def box19941_20_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram160_left 0 0 1 11 (70221029188514) true).map Grid.toRows)
private def box19941_20_gram161_right : Option (Grid 12) := box19941_20_gram161_rightRows.map Grid.ofRows
private theorem box19941_20_gram161_right_eq : splitChild? row19941Orientation.signs box19941_20_gram160_left 0 0 1 11 (70221029188514) true = box19941_20_gram161_right := by decide +kernel

private def box19941_20_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram161_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_20_gram162_run0 : Option (Grid 12) := box19941_20_gram162_run0Rows.map Grid.ofRows
private theorem box19941_20_gram162_run0_eq : (box19941_20_gram161_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_20_gram162_run0 := by decide +kernel

private theorem box19941_20_gram162_run : box19941_20_gram161_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_20_gram162_run0 :=
  box19941_20_gram162_run0_eq

private def box19941_20_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram162_run0 0 0 3 11 (-161851649837043) false).map Grid.toRows)
private def box19941_20_gram162_left : Option (Grid 12) := box19941_20_gram162_leftRows.map Grid.ofRows
private theorem box19941_20_gram162_left_eq : splitChild? row19941Orientation.signs box19941_20_gram162_run0 0 0 3 11 (-161851649837043) false = box19941_20_gram162_left := by decide +kernel

private def box19941_20_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram162_run0 0 0 3 11 (-161851649837043) true).map Grid.toRows)
private def box19941_20_gram162_right : Option (Grid 12) := box19941_20_gram162_rightRows.map Grid.ofRows
private theorem box19941_20_gram162_right_eq : splitChild? row19941Orientation.signs box19941_20_gram162_run0 0 0 3 11 (-161851649837043) true = box19941_20_gram162_right := by decide +kernel

private def box19941_20_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram162_left.bind (run row19941Orientation.signs 5 0x41baa1b7b1a7b7a1b731))).map Grid.toRows)
private def box19941_20_gram163_run0 : Option (Grid 12) := box19941_20_gram163_run0Rows.map Grid.ofRows
private theorem box19941_20_gram163_run0_eq : (box19941_20_gram162_left.bind (run row19941Orientation.signs 5 0x41baa1b7b1a7b7a1b731)) = box19941_20_gram163_run0 := by decide +kernel

private theorem box19941_20_gram163_run : box19941_20_gram162_left.bind (run row19941Orientation.signs 5 0x41baa1b7b1a7b7a1b731) = box19941_20_gram163_run0 :=
  box19941_20_gram163_run0_eq

def box19941_20_gram163 : Tree 12 := .close 5 0x41baa1b7b1a7b7a1b731
private theorem box19941_20_gram163_checked : box19941_20_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram162_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram163_run (by decide +kernel)

private theorem box19941_20_gram164_run : box19941_20_gram162_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram162_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram162_right

private def box19941_20_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram162_right 0 0 1 11 (47313374026382) false).map Grid.toRows)
private def box19941_20_gram164_left : Option (Grid 12) := box19941_20_gram164_leftRows.map Grid.ofRows
private theorem box19941_20_gram164_left_eq : splitChild? row19941Orientation.signs box19941_20_gram162_right 0 0 1 11 (47313374026382) false = box19941_20_gram164_left := by decide +kernel

private def box19941_20_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram162_right 0 0 1 11 (47313374026382) true).map Grid.toRows)
private def box19941_20_gram164_right : Option (Grid 12) := box19941_20_gram164_rightRows.map Grid.ofRows
private theorem box19941_20_gram164_right_eq : splitChild? row19941Orientation.signs box19941_20_gram162_right 0 0 1 11 (47313374026382) true = box19941_20_gram164_right := by decide +kernel

private def box19941_20_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram164_left.bind (run row19941Orientation.signs 4 0x74baa1b454b1b731))).map Grid.toRows)
private def box19941_20_gram165_run0 : Option (Grid 12) := box19941_20_gram165_run0Rows.map Grid.ofRows
private theorem box19941_20_gram165_run0_eq : (box19941_20_gram164_left.bind (run row19941Orientation.signs 4 0x74baa1b454b1b731)) = box19941_20_gram165_run0 := by decide +kernel

private theorem box19941_20_gram165_run : box19941_20_gram164_left.bind (run row19941Orientation.signs 4 0x74baa1b454b1b731) = box19941_20_gram165_run0 :=
  box19941_20_gram165_run0_eq

private def box19941_20_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram165_run0 0 0 3 11 (-138943994674911) false).map Grid.toRows)
private def box19941_20_gram165_left : Option (Grid 12) := box19941_20_gram165_leftRows.map Grid.ofRows
private theorem box19941_20_gram165_left_eq : splitChild? row19941Orientation.signs box19941_20_gram165_run0 0 0 3 11 (-138943994674911) false = box19941_20_gram165_left := by decide +kernel

private def box19941_20_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram165_run0 0 0 3 11 (-138943994674911) true).map Grid.toRows)
private def box19941_20_gram165_right : Option (Grid 12) := box19941_20_gram165_rightRows.map Grid.ofRows
private theorem box19941_20_gram165_right_eq : splitChild? row19941Orientation.signs box19941_20_gram165_run0 0 0 3 11 (-138943994674911) true = box19941_20_gram165_right := by decide +kernel

private def box19941_20_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram165_left.bind (run row19941Orientation.signs 2 0x71bab731))).map Grid.toRows)
private def box19941_20_gram166_run0 : Option (Grid 12) := box19941_20_gram166_run0Rows.map Grid.ofRows
private theorem box19941_20_gram166_run0_eq : (box19941_20_gram165_left.bind (run row19941Orientation.signs 2 0x71bab731)) = box19941_20_gram166_run0 := by decide +kernel

private theorem box19941_20_gram166_run : box19941_20_gram165_left.bind (run row19941Orientation.signs 2 0x71bab731) = box19941_20_gram166_run0 :=
  box19941_20_gram166_run0_eq

def box19941_20_gram166 : Tree 12 := .close 2 0x71bab731
private theorem box19941_20_gram166_checked : box19941_20_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram165_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram166_run (by decide +kernel)

private theorem box19941_20_gram167_run : box19941_20_gram165_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram165_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram165_right

private def box19941_20_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram165_right 0 0 4 11 (138943994674910) false).map Grid.toRows)
private def box19941_20_gram167_left : Option (Grid 12) := box19941_20_gram167_leftRows.map Grid.ofRows
private theorem box19941_20_gram167_left_eq : splitChild? row19941Orientation.signs box19941_20_gram165_right 0 0 4 11 (138943994674910) false = box19941_20_gram167_left := by decide +kernel

private def box19941_20_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram165_right 0 0 4 11 (138943994674910) true).map Grid.toRows)
private def box19941_20_gram167_right : Option (Grid 12) := box19941_20_gram167_rightRows.map Grid.ofRows
private theorem box19941_20_gram167_right_eq : splitChild? row19941Orientation.signs box19941_20_gram165_right 0 0 4 11 (138943994674910) true = box19941_20_gram167_right := by decide +kernel

private def box19941_20_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram167_left.bind (run row19941Orientation.signs 12 0xb75454717451b741754154b7b47575b475b371b3b7a1a1b4))).map Grid.toRows)
private def box19941_20_gram168_run0 : Option (Grid 12) := box19941_20_gram168_run0Rows.map Grid.ofRows
private theorem box19941_20_gram168_run0_eq : (box19941_20_gram167_left.bind (run row19941Orientation.signs 12 0xb75454717451b741754154b7b47575b475b371b3b7a1a1b4)) = box19941_20_gram168_run0 := by decide +kernel

private theorem box19941_20_gram168_run : box19941_20_gram167_left.bind (run row19941Orientation.signs 12 0xb75454717451b741754154b7b47575b475b371b3b7a1a1b4) = box19941_20_gram168_run0 :=
  box19941_20_gram168_run0_eq

def box19941_20_gram168 : Tree 12 := .close 12 0xb75454717451b741754154b7b47575b475b371b3b7a1a1b4
private theorem box19941_20_gram168_checked : box19941_20_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram167_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram168_run (by decide +kernel)

private def box19941_20_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram167_right.bind (run row19941Orientation.signs 6 0xb75475b3b7a1754174baa1b4))).map Grid.toRows)
private def box19941_20_gram169_run0 : Option (Grid 12) := box19941_20_gram169_run0Rows.map Grid.ofRows
private theorem box19941_20_gram169_run0_eq : (box19941_20_gram167_right.bind (run row19941Orientation.signs 6 0xb75475b3b7a1754174baa1b4)) = box19941_20_gram169_run0 := by decide +kernel

private theorem box19941_20_gram169_run : box19941_20_gram167_right.bind (run row19941Orientation.signs 6 0xb75475b3b7a1754174baa1b4) = box19941_20_gram169_run0 :=
  box19941_20_gram169_run0_eq

def box19941_20_gram169 : Tree 12 := .close 6 0xb75475b3b7a1754174baa1b4
private theorem box19941_20_gram169_checked : box19941_20_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram167_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram169_run (by decide +kernel)

def box19941_20_gram167 : Tree 12 := .split 0 0x0 4 11 (138943994674910) box19941_20_gram168 box19941_20_gram169
private theorem box19941_20_gram167_checked : box19941_20_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram165_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram167_run box19941_20_gram167_left_eq box19941_20_gram167_right_eq box19941_20_gram168_checked box19941_20_gram169_checked

def box19941_20_gram165 : Tree 12 := .split 4 0x74baa1b454b1b731 3 11 (-138943994674911) box19941_20_gram166 box19941_20_gram167
private theorem box19941_20_gram165_checked : box19941_20_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram164_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram165_run box19941_20_gram165_left_eq box19941_20_gram165_right_eq box19941_20_gram166_checked box19941_20_gram167_checked

private def box19941_20_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram164_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71ba74b1b731))).map Grid.toRows)
private def box19941_20_gram170_run0 : Option (Grid 12) := box19941_20_gram170_run0Rows.map Grid.ofRows
private theorem box19941_20_gram170_run0_eq : (box19941_20_gram164_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71ba74b1b731)) = box19941_20_gram170_run0 := by decide +kernel

private theorem box19941_20_gram170_run : box19941_20_gram164_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71ba74b1b731) = box19941_20_gram170_run0 :=
  box19941_20_gram170_run0_eq

def box19941_20_gram170 : Tree 12 := .close 8 0x74b1b7a1b471b74174ba71ba74b1b731
private theorem box19941_20_gram170_checked : box19941_20_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram164_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram170_run (by decide +kernel)

def box19941_20_gram164 : Tree 12 := .split 0 0x0 1 11 (47313374026382) box19941_20_gram165 box19941_20_gram170
private theorem box19941_20_gram164_checked : box19941_20_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram162_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram164_run box19941_20_gram164_left_eq box19941_20_gram164_right_eq box19941_20_gram165_checked box19941_20_gram170_checked

def box19941_20_gram162 : Tree 12 := .split 1 0xa1b4 3 11 (-161851649837043) box19941_20_gram163 box19941_20_gram164
private theorem box19941_20_gram162_checked : box19941_20_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram161_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram162_run box19941_20_gram162_left_eq box19941_20_gram162_right_eq box19941_20_gram163_checked box19941_20_gram164_checked

private def box19941_20_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram161_right.bind (run row19941Orientation.signs 32 0x926121306120321061b960b9b6a72196b974a674917490749062647192719761b051b741904161b9b6a7b7a46194b974b674a674b1749174b74174ba71ba64b964a797b4a1b4b7a4b974b674b174b74174bab74174bab731))).map Grid.toRows)
private def box19941_20_gram171_run0 : Option (Grid 12) := box19941_20_gram171_run0Rows.map Grid.ofRows
private theorem box19941_20_gram171_run0_eq : (box19941_20_gram161_right.bind (run row19941Orientation.signs 32 0x926121306120321061b960b9b6a72196b974a674917490749062647192719761b051b741904161b9b6a7b7a46194b974b674a674b1749174b74174ba71ba64b964a797b4a1b4b7a4b974b674b174b74174bab74174bab731)) = box19941_20_gram171_run0 := by decide +kernel

private def box19941_20_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram171_run0.bind (run row19941Orientation.signs 12 0x926121306120321061b960b9b6a72196b974a67491749074))).map Grid.toRows)
private def box19941_20_gram171_run32 : Option (Grid 12) := box19941_20_gram171_run32Rows.map Grid.ofRows
private theorem box19941_20_gram171_run32_eq : (box19941_20_gram171_run0.bind (run row19941Orientation.signs 12 0x926121306120321061b960b9b6a72196b974a67491749074)) = box19941_20_gram171_run32 := by decide +kernel

private theorem box19941_20_gram171_run : box19941_20_gram161_right.bind (run row19941Orientation.signs 44 0x926121306120321061b960b9b6a72196b974a674917490749062647192719761b051b741904161b9b6a7b7a46194b974b674a674b1749174b74174ba71ba64b964a797b4a1b4b7a4b974b674b174b74174bab74174bab731) = box19941_20_gram171_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x926121306120321061b960b9b6a72196b974a674917490749062647192719761b051b741904161b9b6a7b7a46194b974b674a674b1749174b74174ba71ba64b964a797b4a1b4b7a4b974b674b174b74174bab74174bab731 box19941_20_gram171_run0_eq (box19941_20_gram171_run32_eq)

def box19941_20_gram171 : Tree 12 := .close 44 0x926121306120321061b960b9b6a72196b974a674917490749062647192719761b051b741904161b9b6a7b7a46194b974b674a674b1749174b74174ba71ba64b964a797b4a1b4b7a4b974b674b174b74174bab74174bab731
private theorem box19941_20_gram171_checked : box19941_20_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram161_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram171_run (by decide +kernel)

def box19941_20_gram161 : Tree 12 := .split 0 0x0 1 11 (70221029188514) box19941_20_gram162 box19941_20_gram171
private theorem box19941_20_gram161_checked : box19941_20_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram160_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram161_run box19941_20_gram161_left_eq box19941_20_gram161_right_eq box19941_20_gram162_checked box19941_20_gram171_checked

private def box19941_20_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram160_right.bind (run row19941Orientation.signs 2 0x91b4b1a4))).map Grid.toRows)
private def box19941_20_gram172_run0 : Option (Grid 12) := box19941_20_gram172_run0Rows.map Grid.ofRows
private theorem box19941_20_gram172_run0_eq : (box19941_20_gram160_right.bind (run row19941Orientation.signs 2 0x91b4b1a4)) = box19941_20_gram172_run0 := by decide +kernel

private theorem box19941_20_gram172_run : box19941_20_gram160_right.bind (run row19941Orientation.signs 2 0x91b4b1a4) = box19941_20_gram172_run0 :=
  box19941_20_gram172_run0_eq

private def box19941_20_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram172_run0 0 0 3 11 (-161851649837043) false).map Grid.toRows)
private def box19941_20_gram172_left : Option (Grid 12) := box19941_20_gram172_leftRows.map Grid.ofRows
private theorem box19941_20_gram172_left_eq : splitChild? row19941Orientation.signs box19941_20_gram172_run0 0 0 3 11 (-161851649837043) false = box19941_20_gram172_left := by decide +kernel

private def box19941_20_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram172_run0 0 0 3 11 (-161851649837043) true).map Grid.toRows)
private def box19941_20_gram172_right : Option (Grid 12) := box19941_20_gram172_rightRows.map Grid.ofRows
private theorem box19941_20_gram172_right_eq : splitChild? row19941Orientation.signs box19941_20_gram172_run0 0 0 3 11 (-161851649837043) true = box19941_20_gram172_right := by decide +kernel

private def box19941_20_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram172_left.bind (run row19941Orientation.signs 3 0x74ba74b9b731))).map Grid.toRows)
private def box19941_20_gram173_run0 : Option (Grid 12) := box19941_20_gram173_run0Rows.map Grid.ofRows
private theorem box19941_20_gram173_run0_eq : (box19941_20_gram172_left.bind (run row19941Orientation.signs 3 0x74ba74b9b731)) = box19941_20_gram173_run0 := by decide +kernel

private theorem box19941_20_gram173_run : box19941_20_gram172_left.bind (run row19941Orientation.signs 3 0x74ba74b9b731) = box19941_20_gram173_run0 :=
  box19941_20_gram173_run0_eq

def box19941_20_gram173 : Tree 12 := .close 3 0x74ba74b9b731
private theorem box19941_20_gram173_checked : box19941_20_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram172_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram173_run (by decide +kernel)

private theorem box19941_20_gram174_run : box19941_20_gram172_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram172_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram172_right

private def box19941_20_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram172_right 0 0 1 11 (73301897237322) false).map Grid.toRows)
private def box19941_20_gram174_left : Option (Grid 12) := box19941_20_gram174_leftRows.map Grid.ofRows
private theorem box19941_20_gram174_left_eq : splitChild? row19941Orientation.signs box19941_20_gram172_right 0 0 1 11 (73301897237322) false = box19941_20_gram174_left := by decide +kernel

private def box19941_20_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram172_right 0 0 1 11 (73301897237322) true).map Grid.toRows)
private def box19941_20_gram174_right : Option (Grid 12) := box19941_20_gram174_rightRows.map Grid.ofRows
private theorem box19941_20_gram174_right_eq : splitChild? row19941Orientation.signs box19941_20_gram172_right 0 0 1 11 (73301897237322) true = box19941_20_gram174_right := by decide +kernel

private def box19941_20_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram174_left.bind (run row19941Orientation.signs 3 0x74ba54b1b731))).map Grid.toRows)
private def box19941_20_gram175_run0 : Option (Grid 12) := box19941_20_gram175_run0Rows.map Grid.ofRows
private theorem box19941_20_gram175_run0_eq : (box19941_20_gram174_left.bind (run row19941Orientation.signs 3 0x74ba54b1b731)) = box19941_20_gram175_run0 := by decide +kernel

private theorem box19941_20_gram175_run : box19941_20_gram174_left.bind (run row19941Orientation.signs 3 0x74ba54b1b731) = box19941_20_gram175_run0 :=
  box19941_20_gram175_run0_eq

private def box19941_20_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram175_run0 0 0 4 11 (184759304999174) false).map Grid.toRows)
private def box19941_20_gram175_left : Option (Grid 12) := box19941_20_gram175_leftRows.map Grid.ofRows
private theorem box19941_20_gram175_left_eq : splitChild? row19941Orientation.signs box19941_20_gram175_run0 0 0 4 11 (184759304999174) false = box19941_20_gram175_left := by decide +kernel

private def box19941_20_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram175_run0 0 0 4 11 (184759304999174) true).map Grid.toRows)
private def box19941_20_gram175_right : Option (Grid 12) := box19941_20_gram175_rightRows.map Grid.ofRows
private theorem box19941_20_gram175_right_eq : splitChild? row19941Orientation.signs box19941_20_gram175_run0 0 0 4 11 (184759304999174) true = box19941_20_gram175_right := by decide +kernel

private def box19941_20_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram175_left.bind (run row19941Orientation.signs 8 0xb75475b374b1b7a1754174baa1b4b7a4))).map Grid.toRows)
private def box19941_20_gram176_run0 : Option (Grid 12) := box19941_20_gram176_run0Rows.map Grid.ofRows
private theorem box19941_20_gram176_run0_eq : (box19941_20_gram175_left.bind (run row19941Orientation.signs 8 0xb75475b374b1b7a1754174baa1b4b7a4)) = box19941_20_gram176_run0 := by decide +kernel

private theorem box19941_20_gram176_run : box19941_20_gram175_left.bind (run row19941Orientation.signs 8 0xb75475b374b1b7a1754174baa1b4b7a4) = box19941_20_gram176_run0 :=
  box19941_20_gram176_run0_eq

def box19941_20_gram176 : Tree 12 := .close 8 0xb75475b374b1b7a1754174baa1b4b7a4
private theorem box19941_20_gram176_checked : box19941_20_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram175_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram176_run (by decide +kernel)

private def box19941_20_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram175_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_20_gram177_run0 : Option (Grid 12) := box19941_20_gram177_run0Rows.map Grid.ofRows
private theorem box19941_20_gram177_run0_eq : (box19941_20_gram175_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_20_gram177_run0 := by decide +kernel

private theorem box19941_20_gram177_run : box19941_20_gram175_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_20_gram177_run0 :=
  box19941_20_gram177_run0_eq

def box19941_20_gram177 : Tree 12 := .close 1 0xb084
private theorem box19941_20_gram177_checked : box19941_20_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram175_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram177_run (by decide +kernel)

def box19941_20_gram175 : Tree 12 := .split 3 0x74ba54b1b731 4 11 (184759304999174) box19941_20_gram176 box19941_20_gram177
private theorem box19941_20_gram175_checked : box19941_20_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram174_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram175_run box19941_20_gram175_left_eq box19941_20_gram175_right_eq box19941_20_gram176_checked box19941_20_gram177_checked

private def box19941_20_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram174_right.bind (run row19941Orientation.signs 5 0xb974974174ba74b9b731))).map Grid.toRows)
private def box19941_20_gram178_run0 : Option (Grid 12) := box19941_20_gram178_run0Rows.map Grid.ofRows
private theorem box19941_20_gram178_run0_eq : (box19941_20_gram174_right.bind (run row19941Orientation.signs 5 0xb974974174ba74b9b731)) = box19941_20_gram178_run0 := by decide +kernel

private theorem box19941_20_gram178_run : box19941_20_gram174_right.bind (run row19941Orientation.signs 5 0xb974974174ba74b9b731) = box19941_20_gram178_run0 :=
  box19941_20_gram178_run0_eq

def box19941_20_gram178 : Tree 12 := .close 5 0xb974974174ba74b9b731
private theorem box19941_20_gram178_checked : box19941_20_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram174_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram178_run (by decide +kernel)

def box19941_20_gram174 : Tree 12 := .split 0 0x0 1 11 (73301897237322) box19941_20_gram175 box19941_20_gram178
private theorem box19941_20_gram174_checked : box19941_20_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram172_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram174_run box19941_20_gram174_left_eq box19941_20_gram174_right_eq box19941_20_gram175_checked box19941_20_gram178_checked

def box19941_20_gram172 : Tree 12 := .split 2 0x91b4b1a4 3 11 (-161851649837043) box19941_20_gram173 box19941_20_gram174
private theorem box19941_20_gram172_checked : box19941_20_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram160_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram172_run box19941_20_gram172_left_eq box19941_20_gram172_right_eq box19941_20_gram173_checked box19941_20_gram174_checked

def box19941_20_gram160 : Tree 12 := .split 0 0x0 4 11 (161851649837042) box19941_20_gram161 box19941_20_gram172
theorem box19941_20_gram160_checked : box19941_20_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram160_run box19941_20_gram160_left_eq box19941_20_gram160_right_eq box19941_20_gram161_checked box19941_20_gram172_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
