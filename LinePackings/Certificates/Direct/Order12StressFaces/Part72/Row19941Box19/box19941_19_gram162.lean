module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

/-! # Gram checks for row 19941 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_19_gram162_run : box19941_19_gram161_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram161_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram161_left

private def box19941_19_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram161_left 0 0 4 11 (69766550867536) false).map Grid.toRows)
private def box19941_19_gram162_left : Option (Grid 12) := box19941_19_gram162_leftRows.map Grid.ofRows
private theorem box19941_19_gram162_left_eq : splitChild? row19941Orientation.signs box19941_19_gram161_left 0 0 4 11 (69766550867536) false = box19941_19_gram162_left := by decide +kernel

private def box19941_19_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram161_left 0 0 4 11 (69766550867536) true).map Grid.toRows)
private def box19941_19_gram162_right : Option (Grid 12) := box19941_19_gram162_rightRows.map Grid.ofRows
private theorem box19941_19_gram162_right_eq : splitChild? row19941Orientation.signs box19941_19_gram161_left 0 0 4 11 (69766550867536) true = box19941_19_gram162_right := by decide +kernel

private theorem box19941_19_gram163_run : box19941_19_gram162_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram162_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram162_left

private def box19941_19_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram162_left 0 0 1 11 (46813935644152) false).map Grid.toRows)
private def box19941_19_gram163_left : Option (Grid 12) := box19941_19_gram163_leftRows.map Grid.ofRows
private theorem box19941_19_gram163_left_eq : splitChild? row19941Orientation.signs box19941_19_gram162_left 0 0 1 11 (46813935644152) false = box19941_19_gram163_left := by decide +kernel

private def box19941_19_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram162_left 0 0 1 11 (46813935644152) true).map Grid.toRows)
private def box19941_19_gram163_right : Option (Grid 12) := box19941_19_gram163_rightRows.map Grid.ofRows
private theorem box19941_19_gram163_right_eq : splitChild? row19941Orientation.signs box19941_19_gram162_left 0 0 1 11 (46813935644152) true = box19941_19_gram163_right := by decide +kernel

private def box19941_19_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram163_left.bind (run row19941Orientation.signs 4 0xb210b052b231b031))).map Grid.toRows)
private def box19941_19_gram164_run0 : Option (Grid 12) := box19941_19_gram164_run0Rows.map Grid.ofRows
private theorem box19941_19_gram164_run0_eq : (box19941_19_gram163_left.bind (run row19941Orientation.signs 4 0xb210b052b231b031)) = box19941_19_gram164_run0 := by decide +kernel

private theorem box19941_19_gram164_run : box19941_19_gram163_left.bind (run row19941Orientation.signs 4 0xb210b052b231b031) = box19941_19_gram164_run0 :=
  box19941_19_gram164_run0_eq

private def box19941_19_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram164_run0 0 0 4 11 (46813935644152) false).map Grid.toRows)
private def box19941_19_gram164_left : Option (Grid 12) := box19941_19_gram164_leftRows.map Grid.ofRows
private theorem box19941_19_gram164_left_eq : splitChild? row19941Orientation.signs box19941_19_gram164_run0 0 0 4 11 (46813935644152) false = box19941_19_gram164_left := by decide +kernel

private def box19941_19_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram164_run0 0 0 4 11 (46813935644152) true).map Grid.toRows)
private def box19941_19_gram164_right : Option (Grid 12) := box19941_19_gram164_rightRows.map Grid.ofRows
private theorem box19941_19_gram164_right_eq : splitChild? row19941Orientation.signs box19941_19_gram164_run0 0 0 4 11 (46813935644152) true = box19941_19_gram164_right := by decide +kernel

private def box19941_19_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram164_left.bind (run row19941Orientation.signs 3 0x50b2b052b253))).map Grid.toRows)
private def box19941_19_gram165_run0 : Option (Grid 12) := box19941_19_gram165_run0Rows.map Grid.ofRows
private theorem box19941_19_gram165_run0_eq : (box19941_19_gram164_left.bind (run row19941Orientation.signs 3 0x50b2b052b253)) = box19941_19_gram165_run0 := by decide +kernel

private theorem box19941_19_gram165_run : box19941_19_gram164_left.bind (run row19941Orientation.signs 3 0x50b2b052b253) = box19941_19_gram165_run0 :=
  box19941_19_gram165_run0_eq

private def box19941_19_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram165_run0 0 0 1 11 (35337628032460) false).map Grid.toRows)
private def box19941_19_gram165_left : Option (Grid 12) := box19941_19_gram165_leftRows.map Grid.ofRows
private theorem box19941_19_gram165_left_eq : splitChild? row19941Orientation.signs box19941_19_gram165_run0 0 0 1 11 (35337628032460) false = box19941_19_gram165_left := by decide +kernel

private def box19941_19_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram165_run0 0 0 1 11 (35337628032460) true).map Grid.toRows)
private def box19941_19_gram165_right : Option (Grid 12) := box19941_19_gram165_rightRows.map Grid.ofRows
private theorem box19941_19_gram165_right_eq : splitChild? row19941Orientation.signs box19941_19_gram165_run0 0 0 1 11 (35337628032460) true = box19941_19_gram165_right := by decide +kernel

private def box19941_19_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram165_left.bind (run row19941Orientation.signs 8 0x52b3b253536265323251532121b0b031))).map Grid.toRows)
private def box19941_19_gram166_run0 : Option (Grid 12) := box19941_19_gram166_run0Rows.map Grid.ofRows
private theorem box19941_19_gram166_run0_eq : (box19941_19_gram165_left.bind (run row19941Orientation.signs 8 0x52b3b253536265323251532121b0b031)) = box19941_19_gram166_run0 := by decide +kernel

private theorem box19941_19_gram166_run : box19941_19_gram165_left.bind (run row19941Orientation.signs 8 0x52b3b253536265323251532121b0b031) = box19941_19_gram166_run0 :=
  box19941_19_gram166_run0_eq

def box19941_19_gram166 : Tree 12 := .close 8 0x52b3b253536265323251532121b0b031
private theorem box19941_19_gram166_checked : box19941_19_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram165_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram166_run (by decide +kernel)

private def box19941_19_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram165_right.bind (run row19941Orientation.signs 6 0x105353b150b1b051b031b310))).map Grid.toRows)
private def box19941_19_gram167_run0 : Option (Grid 12) := box19941_19_gram167_run0Rows.map Grid.ofRows
private theorem box19941_19_gram167_run0_eq : (box19941_19_gram165_right.bind (run row19941Orientation.signs 6 0x105353b150b1b051b031b310)) = box19941_19_gram167_run0 := by decide +kernel

private theorem box19941_19_gram167_run : box19941_19_gram165_right.bind (run row19941Orientation.signs 6 0x105353b150b1b051b031b310) = box19941_19_gram167_run0 :=
  box19941_19_gram167_run0_eq

def box19941_19_gram167 : Tree 12 := .close 6 0x105353b150b1b051b031b310
private theorem box19941_19_gram167_checked : box19941_19_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram165_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram167_run (by decide +kernel)

def box19941_19_gram165 : Tree 12 := .split 3 0x50b2b052b253 1 11 (35337628032460) box19941_19_gram166 box19941_19_gram167
private theorem box19941_19_gram165_checked : box19941_19_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram164_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram165_run box19941_19_gram165_left_eq box19941_19_gram165_right_eq box19941_19_gram166_checked box19941_19_gram167_checked

private def box19941_19_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram164_right.bind (run row19941Orientation.signs 3 0x50b2b052b253))).map Grid.toRows)
private def box19941_19_gram168_run0 : Option (Grid 12) := box19941_19_gram168_run0Rows.map Grid.ofRows
private theorem box19941_19_gram168_run0_eq : (box19941_19_gram164_right.bind (run row19941Orientation.signs 3 0x50b2b052b253)) = box19941_19_gram168_run0 := by decide +kernel

private theorem box19941_19_gram168_run : box19941_19_gram164_right.bind (run row19941Orientation.signs 3 0x50b2b052b253) = box19941_19_gram168_run0 :=
  box19941_19_gram168_run0_eq

private def box19941_19_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram168_run0 0 0 1 11 (35337628032460) false).map Grid.toRows)
private def box19941_19_gram168_left : Option (Grid 12) := box19941_19_gram168_leftRows.map Grid.ofRows
private theorem box19941_19_gram168_left_eq : splitChild? row19941Orientation.signs box19941_19_gram168_run0 0 0 1 11 (35337628032460) false = box19941_19_gram168_left := by decide +kernel

private def box19941_19_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram168_run0 0 0 1 11 (35337628032460) true).map Grid.toRows)
private def box19941_19_gram168_right : Option (Grid 12) := box19941_19_gram168_rightRows.map Grid.ofRows
private theorem box19941_19_gram168_right_eq : splitChild? row19941Orientation.signs box19941_19_gram168_run0 0 0 1 11 (35337628032460) true = box19941_19_gram168_right := by decide +kernel

private def box19941_19_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram168_left.bind (run row19941Orientation.signs 8 0x52b3b253536265323251532121b0b031))).map Grid.toRows)
private def box19941_19_gram169_run0 : Option (Grid 12) := box19941_19_gram169_run0Rows.map Grid.ofRows
private theorem box19941_19_gram169_run0_eq : (box19941_19_gram168_left.bind (run row19941Orientation.signs 8 0x52b3b253536265323251532121b0b031)) = box19941_19_gram169_run0 := by decide +kernel

private theorem box19941_19_gram169_run : box19941_19_gram168_left.bind (run row19941Orientation.signs 8 0x52b3b253536265323251532121b0b031) = box19941_19_gram169_run0 :=
  box19941_19_gram169_run0_eq

def box19941_19_gram169 : Tree 12 := .close 8 0x52b3b253536265323251532121b0b031
private theorem box19941_19_gram169_checked : box19941_19_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram168_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram169_run (by decide +kernel)

private def box19941_19_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram168_right.bind (run row19941Orientation.signs 6 0x105353b150b1b051b031b310))).map Grid.toRows)
private def box19941_19_gram170_run0 : Option (Grid 12) := box19941_19_gram170_run0Rows.map Grid.ofRows
private theorem box19941_19_gram170_run0_eq : (box19941_19_gram168_right.bind (run row19941Orientation.signs 6 0x105353b150b1b051b031b310)) = box19941_19_gram170_run0 := by decide +kernel

private theorem box19941_19_gram170_run : box19941_19_gram168_right.bind (run row19941Orientation.signs 6 0x105353b150b1b051b031b310) = box19941_19_gram170_run0 :=
  box19941_19_gram170_run0_eq

def box19941_19_gram170 : Tree 12 := .close 6 0x105353b150b1b051b031b310
private theorem box19941_19_gram170_checked : box19941_19_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram168_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram170_run (by decide +kernel)

def box19941_19_gram168 : Tree 12 := .split 3 0x50b2b052b253 1 11 (35337628032460) box19941_19_gram169 box19941_19_gram170
private theorem box19941_19_gram168_checked : box19941_19_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram164_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram168_run box19941_19_gram168_left_eq box19941_19_gram168_right_eq box19941_19_gram169_checked box19941_19_gram170_checked

def box19941_19_gram164 : Tree 12 := .split 4 0xb210b052b231b031 4 11 (46813935644152) box19941_19_gram165 box19941_19_gram168
private theorem box19941_19_gram164_checked : box19941_19_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram163_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram164_run box19941_19_gram164_left_eq box19941_19_gram164_right_eq box19941_19_gram165_checked box19941_19_gram168_checked

private def box19941_19_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram163_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_19_gram171_run0 : Option (Grid 12) := box19941_19_gram171_run0Rows.map Grid.ofRows
private theorem box19941_19_gram171_run0_eq : (box19941_19_gram163_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_19_gram171_run0 := by decide +kernel

private theorem box19941_19_gram171_run : box19941_19_gram163_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_19_gram171_run0 :=
  box19941_19_gram171_run0_eq

private def box19941_19_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram171_run0 0 0 3 11 (-92719166090921) false).map Grid.toRows)
private def box19941_19_gram171_left : Option (Grid 12) := box19941_19_gram171_leftRows.map Grid.ofRows
private theorem box19941_19_gram171_left_eq : splitChild? row19941Orientation.signs box19941_19_gram171_run0 0 0 3 11 (-92719166090921) false = box19941_19_gram171_left := by decide +kernel

private def box19941_19_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram171_run0 0 0 3 11 (-92719166090921) true).map Grid.toRows)
private def box19941_19_gram171_right : Option (Grid 12) := box19941_19_gram171_rightRows.map Grid.ofRows
private theorem box19941_19_gram171_right_eq : splitChild? row19941Orientation.signs box19941_19_gram171_run0 0 0 3 11 (-92719166090921) true = box19941_19_gram171_right := by decide +kernel

private theorem box19941_19_gram172_run : box19941_19_gram171_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram171_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram171_left

private def box19941_19_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram171_left 0 0 4 11 (46813935644152) false).map Grid.toRows)
private def box19941_19_gram172_left : Option (Grid 12) := box19941_19_gram172_leftRows.map Grid.ofRows
private theorem box19941_19_gram172_left_eq : splitChild? row19941Orientation.signs box19941_19_gram171_left 0 0 4 11 (46813935644152) false = box19941_19_gram172_left := by decide +kernel

private def box19941_19_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram171_left 0 0 4 11 (46813935644152) true).map Grid.toRows)
private def box19941_19_gram172_right : Option (Grid 12) := box19941_19_gram172_rightRows.map Grid.ofRows
private theorem box19941_19_gram172_right_eq : splitChild? row19941Orientation.signs box19941_19_gram171_left 0 0 4 11 (46813935644152) true = box19941_19_gram172_right := by decide +kernel

private def box19941_19_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram172_left.bind (run row19941Orientation.signs 5 0x54b343b143ba43b554b1))).map Grid.toRows)
private def box19941_19_gram173_run0 : Option (Grid 12) := box19941_19_gram173_run0Rows.map Grid.ofRows
private theorem box19941_19_gram173_run0_eq : (box19941_19_gram172_left.bind (run row19941Orientation.signs 5 0x54b343b143ba43b554b1)) = box19941_19_gram173_run0 := by decide +kernel

private theorem box19941_19_gram173_run : box19941_19_gram172_left.bind (run row19941Orientation.signs 5 0x54b343b143ba43b554b1) = box19941_19_gram173_run0 :=
  box19941_19_gram173_run0_eq

def box19941_19_gram173 : Tree 12 := .close 5 0x54b343b143ba43b554b1
private theorem box19941_19_gram173_checked : box19941_19_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram172_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram173_run (by decide +kernel)

private def box19941_19_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram172_right.bind (run row19941Orientation.signs 5 0x437143b5a1b474b154b1))).map Grid.toRows)
private def box19941_19_gram174_run0 : Option (Grid 12) := box19941_19_gram174_run0Rows.map Grid.ofRows
private theorem box19941_19_gram174_run0_eq : (box19941_19_gram172_right.bind (run row19941Orientation.signs 5 0x437143b5a1b474b154b1)) = box19941_19_gram174_run0 := by decide +kernel

private theorem box19941_19_gram174_run : box19941_19_gram172_right.bind (run row19941Orientation.signs 5 0x437143b5a1b474b154b1) = box19941_19_gram174_run0 :=
  box19941_19_gram174_run0_eq

private def box19941_19_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram174_run0 0 0 1 11 (58290243255844) false).map Grid.toRows)
private def box19941_19_gram174_left : Option (Grid 12) := box19941_19_gram174_leftRows.map Grid.ofRows
private theorem box19941_19_gram174_left_eq : splitChild? row19941Orientation.signs box19941_19_gram174_run0 0 0 1 11 (58290243255844) false = box19941_19_gram174_left := by decide +kernel

private def box19941_19_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram174_run0 0 0 1 11 (58290243255844) true).map Grid.toRows)
private def box19941_19_gram174_right : Option (Grid 12) := box19941_19_gram174_rightRows.map Grid.ofRows
private theorem box19941_19_gram174_right_eq : splitChild? row19941Orientation.signs box19941_19_gram174_run0 0 0 1 11 (58290243255844) true = box19941_19_gram174_right := by decide +kernel

private def box19941_19_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram174_left.bind (run row19941Orientation.signs 6 0x321032b5215353b1b341b231))).map Grid.toRows)
private def box19941_19_gram175_run0 : Option (Grid 12) := box19941_19_gram175_run0Rows.map Grid.ofRows
private theorem box19941_19_gram175_run0_eq : (box19941_19_gram174_left.bind (run row19941Orientation.signs 6 0x321032b5215353b1b341b231)) = box19941_19_gram175_run0 := by decide +kernel

private theorem box19941_19_gram175_run : box19941_19_gram174_left.bind (run row19941Orientation.signs 6 0x321032b5215353b1b341b231) = box19941_19_gram175_run0 :=
  box19941_19_gram175_run0_eq

def box19941_19_gram175 : Tree 12 := .close 6 0x321032b5215353b1b341b231
private theorem box19941_19_gram175_checked : box19941_19_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram174_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram175_run (by decide +kernel)

private def box19941_19_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram174_right.bind (run row19941Orientation.signs 5 0xb43143ba43b5a3b153b1))).map Grid.toRows)
private def box19941_19_gram176_run0 : Option (Grid 12) := box19941_19_gram176_run0Rows.map Grid.ofRows
private theorem box19941_19_gram176_run0_eq : (box19941_19_gram174_right.bind (run row19941Orientation.signs 5 0xb43143ba43b5a3b153b1)) = box19941_19_gram176_run0 := by decide +kernel

private theorem box19941_19_gram176_run : box19941_19_gram174_right.bind (run row19941Orientation.signs 5 0xb43143ba43b5a3b153b1) = box19941_19_gram176_run0 :=
  box19941_19_gram176_run0_eq

def box19941_19_gram176 : Tree 12 := .close 5 0xb43143ba43b5a3b153b1
private theorem box19941_19_gram176_checked : box19941_19_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram174_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram176_run (by decide +kernel)

def box19941_19_gram174 : Tree 12 := .split 5 0x437143b5a1b474b154b1 1 11 (58290243255844) box19941_19_gram175 box19941_19_gram176
private theorem box19941_19_gram174_checked : box19941_19_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram172_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram174_run box19941_19_gram174_left_eq box19941_19_gram174_right_eq box19941_19_gram175_checked box19941_19_gram176_checked

def box19941_19_gram172 : Tree 12 := .split 0 0x0 4 11 (46813935644152) box19941_19_gram173 box19941_19_gram174
private theorem box19941_19_gram172_checked : box19941_19_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram171_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram172_run box19941_19_gram172_left_eq box19941_19_gram172_right_eq box19941_19_gram173_checked box19941_19_gram174_checked

private def box19941_19_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram171_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_19_gram177_run0 : Option (Grid 12) := box19941_19_gram177_run0Rows.map Grid.ofRows
private theorem box19941_19_gram177_run0_eq : (box19941_19_gram171_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_19_gram177_run0 := by decide +kernel

private theorem box19941_19_gram177_run : box19941_19_gram171_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_19_gram177_run0 :=
  box19941_19_gram177_run0_eq

def box19941_19_gram177 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_19_gram177_checked : box19941_19_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram171_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram177_run (by decide +kernel)

def box19941_19_gram171 : Tree 12 := .split 1 0xb051 3 11 (-92719166090921) box19941_19_gram172 box19941_19_gram177
private theorem box19941_19_gram171_checked : box19941_19_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram163_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram171_run box19941_19_gram171_left_eq box19941_19_gram171_right_eq box19941_19_gram172_checked box19941_19_gram177_checked

def box19941_19_gram163 : Tree 12 := .split 0 0x0 1 11 (46813935644152) box19941_19_gram164 box19941_19_gram171
private theorem box19941_19_gram163_checked : box19941_19_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram162_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram163_run box19941_19_gram163_left_eq box19941_19_gram163_right_eq box19941_19_gram164_checked box19941_19_gram171_checked

private theorem box19941_19_gram178_run : box19941_19_gram162_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram162_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram162_right

private def box19941_19_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram162_right 0 0 1 11 (46813935644152) false).map Grid.toRows)
private def box19941_19_gram178_left : Option (Grid 12) := box19941_19_gram178_leftRows.map Grid.ofRows
private theorem box19941_19_gram178_left_eq : splitChild? row19941Orientation.signs box19941_19_gram162_right 0 0 1 11 (46813935644152) false = box19941_19_gram178_left := by decide +kernel

private def box19941_19_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram162_right 0 0 1 11 (46813935644152) true).map Grid.toRows)
private def box19941_19_gram178_right : Option (Grid 12) := box19941_19_gram178_rightRows.map Grid.ofRows
private theorem box19941_19_gram178_right_eq : splitChild? row19941Orientation.signs box19941_19_gram162_right 0 0 1 11 (46813935644152) true = box19941_19_gram178_right := by decide +kernel

private def box19941_19_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram178_left.bind (run row19941Orientation.signs 4 0xb210b051b231b031))).map Grid.toRows)
private def box19941_19_gram179_run0 : Option (Grid 12) := box19941_19_gram179_run0Rows.map Grid.ofRows
private theorem box19941_19_gram179_run0_eq : (box19941_19_gram178_left.bind (run row19941Orientation.signs 4 0xb210b051b231b031)) = box19941_19_gram179_run0 := by decide +kernel

private theorem box19941_19_gram179_run : box19941_19_gram178_left.bind (run row19941Orientation.signs 4 0xb210b051b231b031) = box19941_19_gram179_run0 :=
  box19941_19_gram179_run0_eq

private def box19941_19_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram179_run0 0 0 4 11 (92719166090920) false).map Grid.toRows)
private def box19941_19_gram179_left : Option (Grid 12) := box19941_19_gram179_leftRows.map Grid.ofRows
private theorem box19941_19_gram179_left_eq : splitChild? row19941Orientation.signs box19941_19_gram179_run0 0 0 4 11 (92719166090920) false = box19941_19_gram179_left := by decide +kernel

private def box19941_19_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram179_run0 0 0 4 11 (92719166090920) true).map Grid.toRows)
private def box19941_19_gram179_right : Option (Grid 12) := box19941_19_gram179_rightRows.map Grid.ofRows
private theorem box19941_19_gram179_right_eq : splitChild? row19941Orientation.signs box19941_19_gram179_run0 0 0 4 11 (92719166090920) true = box19941_19_gram179_right := by decide +kernel

private def box19941_19_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram179_left.bind (run row19941Orientation.signs 3 0x50b2b052b253))).map Grid.toRows)
private def box19941_19_gram180_run0 : Option (Grid 12) := box19941_19_gram180_run0Rows.map Grid.ofRows
private theorem box19941_19_gram180_run0_eq : (box19941_19_gram179_left.bind (run row19941Orientation.signs 3 0x50b2b052b253)) = box19941_19_gram180_run0 := by decide +kernel

private theorem box19941_19_gram180_run : box19941_19_gram179_left.bind (run row19941Orientation.signs 3 0x50b2b052b253) = box19941_19_gram180_run0 :=
  box19941_19_gram180_run0_eq

private def box19941_19_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram180_run0 0 0 1 11 (35337628032460) false).map Grid.toRows)
private def box19941_19_gram180_left : Option (Grid 12) := box19941_19_gram180_leftRows.map Grid.ofRows
private theorem box19941_19_gram180_left_eq : splitChild? row19941Orientation.signs box19941_19_gram180_run0 0 0 1 11 (35337628032460) false = box19941_19_gram180_left := by decide +kernel

private def box19941_19_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram180_run0 0 0 1 11 (35337628032460) true).map Grid.toRows)
private def box19941_19_gram180_right : Option (Grid 12) := box19941_19_gram180_rightRows.map Grid.ofRows
private theorem box19941_19_gram180_right_eq : splitChild? row19941Orientation.signs box19941_19_gram180_run0 0 0 1 11 (35337628032460) true = box19941_19_gram180_right := by decide +kernel

private def box19941_19_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram180_left.bind (run row19941Orientation.signs 8 0x52b3b253536265323251532121b0b031))).map Grid.toRows)
private def box19941_19_gram181_run0 : Option (Grid 12) := box19941_19_gram181_run0Rows.map Grid.ofRows
private theorem box19941_19_gram181_run0_eq : (box19941_19_gram180_left.bind (run row19941Orientation.signs 8 0x52b3b253536265323251532121b0b031)) = box19941_19_gram181_run0 := by decide +kernel

private theorem box19941_19_gram181_run : box19941_19_gram180_left.bind (run row19941Orientation.signs 8 0x52b3b253536265323251532121b0b031) = box19941_19_gram181_run0 :=
  box19941_19_gram181_run0_eq

def box19941_19_gram181 : Tree 12 := .close 8 0x52b3b253536265323251532121b0b031
private theorem box19941_19_gram181_checked : box19941_19_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram180_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram181_run (by decide +kernel)

private def box19941_19_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram180_right.bind (run row19941Orientation.signs 6 0x105353b150b1b051b031b310))).map Grid.toRows)
private def box19941_19_gram182_run0 : Option (Grid 12) := box19941_19_gram182_run0Rows.map Grid.ofRows
private theorem box19941_19_gram182_run0_eq : (box19941_19_gram180_right.bind (run row19941Orientation.signs 6 0x105353b150b1b051b031b310)) = box19941_19_gram182_run0 := by decide +kernel

private theorem box19941_19_gram182_run : box19941_19_gram180_right.bind (run row19941Orientation.signs 6 0x105353b150b1b051b031b310) = box19941_19_gram182_run0 :=
  box19941_19_gram182_run0_eq

def box19941_19_gram182 : Tree 12 := .close 6 0x105353b150b1b051b031b310
private theorem box19941_19_gram182_checked : box19941_19_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram180_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram182_run (by decide +kernel)

def box19941_19_gram180 : Tree 12 := .split 3 0x50b2b052b253 1 11 (35337628032460) box19941_19_gram181 box19941_19_gram182
private theorem box19941_19_gram180_checked : box19941_19_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram179_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram180_run box19941_19_gram180_left_eq box19941_19_gram180_right_eq box19941_19_gram181_checked box19941_19_gram182_checked

private def box19941_19_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram179_right.bind (run row19941Orientation.signs 3 0x50b2b052b253))).map Grid.toRows)
private def box19941_19_gram183_run0 : Option (Grid 12) := box19941_19_gram183_run0Rows.map Grid.ofRows
private theorem box19941_19_gram183_run0_eq : (box19941_19_gram179_right.bind (run row19941Orientation.signs 3 0x50b2b052b253)) = box19941_19_gram183_run0 := by decide +kernel

private theorem box19941_19_gram183_run : box19941_19_gram179_right.bind (run row19941Orientation.signs 3 0x50b2b052b253) = box19941_19_gram183_run0 :=
  box19941_19_gram183_run0_eq

private def box19941_19_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram183_run0 0 0 1 11 (35337628032460) false).map Grid.toRows)
private def box19941_19_gram183_left : Option (Grid 12) := box19941_19_gram183_leftRows.map Grid.ofRows
private theorem box19941_19_gram183_left_eq : splitChild? row19941Orientation.signs box19941_19_gram183_run0 0 0 1 11 (35337628032460) false = box19941_19_gram183_left := by decide +kernel

private def box19941_19_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram183_run0 0 0 1 11 (35337628032460) true).map Grid.toRows)
private def box19941_19_gram183_right : Option (Grid 12) := box19941_19_gram183_rightRows.map Grid.ofRows
private theorem box19941_19_gram183_right_eq : splitChild? row19941Orientation.signs box19941_19_gram183_run0 0 0 1 11 (35337628032460) true = box19941_19_gram183_right := by decide +kernel

private def box19941_19_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram183_left.bind (run row19941Orientation.signs 8 0x52b3b253536265323251532121b0b031))).map Grid.toRows)
private def box19941_19_gram184_run0 : Option (Grid 12) := box19941_19_gram184_run0Rows.map Grid.ofRows
private theorem box19941_19_gram184_run0_eq : (box19941_19_gram183_left.bind (run row19941Orientation.signs 8 0x52b3b253536265323251532121b0b031)) = box19941_19_gram184_run0 := by decide +kernel

private theorem box19941_19_gram184_run : box19941_19_gram183_left.bind (run row19941Orientation.signs 8 0x52b3b253536265323251532121b0b031) = box19941_19_gram184_run0 :=
  box19941_19_gram184_run0_eq

def box19941_19_gram184 : Tree 12 := .close 8 0x52b3b253536265323251532121b0b031
private theorem box19941_19_gram184_checked : box19941_19_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram183_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram184_run (by decide +kernel)

private def box19941_19_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram183_right.bind (run row19941Orientation.signs 6 0x105353b150b1b051b031b310))).map Grid.toRows)
private def box19941_19_gram185_run0 : Option (Grid 12) := box19941_19_gram185_run0Rows.map Grid.ofRows
private theorem box19941_19_gram185_run0_eq : (box19941_19_gram183_right.bind (run row19941Orientation.signs 6 0x105353b150b1b051b031b310)) = box19941_19_gram185_run0 := by decide +kernel

private theorem box19941_19_gram185_run : box19941_19_gram183_right.bind (run row19941Orientation.signs 6 0x105353b150b1b051b031b310) = box19941_19_gram185_run0 :=
  box19941_19_gram185_run0_eq

def box19941_19_gram185 : Tree 12 := .close 6 0x105353b150b1b051b031b310
private theorem box19941_19_gram185_checked : box19941_19_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram183_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram185_run (by decide +kernel)

def box19941_19_gram183 : Tree 12 := .split 3 0x50b2b052b253 1 11 (35337628032460) box19941_19_gram184 box19941_19_gram185
private theorem box19941_19_gram183_checked : box19941_19_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram179_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram183_run box19941_19_gram183_left_eq box19941_19_gram183_right_eq box19941_19_gram184_checked box19941_19_gram185_checked

def box19941_19_gram179 : Tree 12 := .split 4 0xb210b051b231b031 4 11 (92719166090920) box19941_19_gram180 box19941_19_gram183
private theorem box19941_19_gram179_checked : box19941_19_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram178_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram179_run box19941_19_gram179_left_eq box19941_19_gram179_right_eq box19941_19_gram180_checked box19941_19_gram183_checked

private def box19941_19_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram178_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_19_gram186_run0 : Option (Grid 12) := box19941_19_gram186_run0Rows.map Grid.ofRows
private theorem box19941_19_gram186_run0_eq : (box19941_19_gram178_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_19_gram186_run0 := by decide +kernel

private theorem box19941_19_gram186_run : box19941_19_gram178_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_19_gram186_run0 :=
  box19941_19_gram186_run0_eq

private def box19941_19_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram186_run0 0 0 3 11 (-92719166090921) false).map Grid.toRows)
private def box19941_19_gram186_left : Option (Grid 12) := box19941_19_gram186_leftRows.map Grid.ofRows
private theorem box19941_19_gram186_left_eq : splitChild? row19941Orientation.signs box19941_19_gram186_run0 0 0 3 11 (-92719166090921) false = box19941_19_gram186_left := by decide +kernel

private def box19941_19_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram186_run0 0 0 3 11 (-92719166090921) true).map Grid.toRows)
private def box19941_19_gram186_right : Option (Grid 12) := box19941_19_gram186_rightRows.map Grid.ofRows
private theorem box19941_19_gram186_right_eq : splitChild? row19941Orientation.signs box19941_19_gram186_run0 0 0 3 11 (-92719166090921) true = box19941_19_gram186_right := by decide +kernel

private theorem box19941_19_gram187_run : box19941_19_gram186_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram186_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram186_left

private def box19941_19_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram186_left 0 0 4 11 (92719166090920) false).map Grid.toRows)
private def box19941_19_gram187_left : Option (Grid 12) := box19941_19_gram187_leftRows.map Grid.ofRows
private theorem box19941_19_gram187_left_eq : splitChild? row19941Orientation.signs box19941_19_gram186_left 0 0 4 11 (92719166090920) false = box19941_19_gram187_left := by decide +kernel

private def box19941_19_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram186_left 0 0 4 11 (92719166090920) true).map Grid.toRows)
private def box19941_19_gram187_right : Option (Grid 12) := box19941_19_gram187_rightRows.map Grid.ofRows
private theorem box19941_19_gram187_right_eq : splitChild? row19941Orientation.signs box19941_19_gram186_left 0 0 4 11 (92719166090920) true = box19941_19_gram187_right := by decide +kernel

private theorem box19941_19_gram188_run : box19941_19_gram187_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram187_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram187_left

private def box19941_19_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram187_left 0 0 1 11 (58290243255844) false).map Grid.toRows)
private def box19941_19_gram188_left : Option (Grid 12) := box19941_19_gram188_leftRows.map Grid.ofRows
private theorem box19941_19_gram188_left_eq : splitChild? row19941Orientation.signs box19941_19_gram187_left 0 0 1 11 (58290243255844) false = box19941_19_gram188_left := by decide +kernel

private def box19941_19_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram187_left 0 0 1 11 (58290243255844) true).map Grid.toRows)
private def box19941_19_gram188_right : Option (Grid 12) := box19941_19_gram188_rightRows.map Grid.ofRows
private theorem box19941_19_gram188_right_eq : splitChild? row19941Orientation.signs box19941_19_gram187_left 0 0 1 11 (58290243255844) true = box19941_19_gram188_right := by decide +kernel

private def box19941_19_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram188_left.bind (run row19941Orientation.signs 2 0xb031b051))).map Grid.toRows)
private def box19941_19_gram189_run0 : Option (Grid 12) := box19941_19_gram189_run0Rows.map Grid.ofRows
private theorem box19941_19_gram189_run0_eq : (box19941_19_gram188_left.bind (run row19941Orientation.signs 2 0xb031b051)) = box19941_19_gram189_run0 := by decide +kernel

private theorem box19941_19_gram189_run : box19941_19_gram188_left.bind (run row19941Orientation.signs 2 0xb031b051) = box19941_19_gram189_run0 :=
  box19941_19_gram189_run0_eq

def box19941_19_gram189 : Tree 12 := .close 2 0xb031b051
private theorem box19941_19_gram189_checked : box19941_19_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram188_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram189_run (by decide +kernel)

private def box19941_19_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram188_right.bind (run row19941Orientation.signs 6 0x30b1b05150315021215353b1))).map Grid.toRows)
private def box19941_19_gram190_run0 : Option (Grid 12) := box19941_19_gram190_run0Rows.map Grid.ofRows
private theorem box19941_19_gram190_run0_eq : (box19941_19_gram188_right.bind (run row19941Orientation.signs 6 0x30b1b05150315021215353b1)) = box19941_19_gram190_run0 := by decide +kernel

private theorem box19941_19_gram190_run : box19941_19_gram188_right.bind (run row19941Orientation.signs 6 0x30b1b05150315021215353b1) = box19941_19_gram190_run0 :=
  box19941_19_gram190_run0_eq

def box19941_19_gram190 : Tree 12 := .close 6 0x30b1b05150315021215353b1
private theorem box19941_19_gram190_checked : box19941_19_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram188_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram190_run (by decide +kernel)

def box19941_19_gram188 : Tree 12 := .split 0 0x0 1 11 (58290243255844) box19941_19_gram189 box19941_19_gram190
private theorem box19941_19_gram188_checked : box19941_19_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram187_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram188_run box19941_19_gram188_left_eq box19941_19_gram188_right_eq box19941_19_gram189_checked box19941_19_gram190_checked

private theorem box19941_19_gram191_run : box19941_19_gram187_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram187_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram187_right

private def box19941_19_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram187_right 0 0 1 11 (58290243255844) false).map Grid.toRows)
private def box19941_19_gram191_left : Option (Grid 12) := box19941_19_gram191_leftRows.map Grid.ofRows
private theorem box19941_19_gram191_left_eq : splitChild? row19941Orientation.signs box19941_19_gram187_right 0 0 1 11 (58290243255844) false = box19941_19_gram191_left := by decide +kernel

private def box19941_19_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram187_right 0 0 1 11 (58290243255844) true).map Grid.toRows)
private def box19941_19_gram191_right : Option (Grid 12) := box19941_19_gram191_rightRows.map Grid.ofRows
private theorem box19941_19_gram191_right_eq : splitChild? row19941Orientation.signs box19941_19_gram187_right 0 0 1 11 (58290243255844) true = box19941_19_gram191_right := by decide +kernel

private def box19941_19_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram191_left.bind (run row19941Orientation.signs 2 0xb031b051))).map Grid.toRows)
private def box19941_19_gram192_run0 : Option (Grid 12) := box19941_19_gram192_run0Rows.map Grid.ofRows
private theorem box19941_19_gram192_run0_eq : (box19941_19_gram191_left.bind (run row19941Orientation.signs 2 0xb031b051)) = box19941_19_gram192_run0 := by decide +kernel

private theorem box19941_19_gram192_run : box19941_19_gram191_left.bind (run row19941Orientation.signs 2 0xb031b051) = box19941_19_gram192_run0 :=
  box19941_19_gram192_run0_eq

def box19941_19_gram192 : Tree 12 := .close 2 0xb031b051
private theorem box19941_19_gram192_checked : box19941_19_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram191_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram192_run (by decide +kernel)

private def box19941_19_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram191_right.bind (run row19941Orientation.signs 6 0x30b1b05150315021215353b1))).map Grid.toRows)
private def box19941_19_gram193_run0 : Option (Grid 12) := box19941_19_gram193_run0Rows.map Grid.ofRows
private theorem box19941_19_gram193_run0_eq : (box19941_19_gram191_right.bind (run row19941Orientation.signs 6 0x30b1b05150315021215353b1)) = box19941_19_gram193_run0 := by decide +kernel

private theorem box19941_19_gram193_run : box19941_19_gram191_right.bind (run row19941Orientation.signs 6 0x30b1b05150315021215353b1) = box19941_19_gram193_run0 :=
  box19941_19_gram193_run0_eq

def box19941_19_gram193 : Tree 12 := .close 6 0x30b1b05150315021215353b1
private theorem box19941_19_gram193_checked : box19941_19_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram191_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram193_run (by decide +kernel)

def box19941_19_gram191 : Tree 12 := .split 0 0x0 1 11 (58290243255844) box19941_19_gram192 box19941_19_gram193
private theorem box19941_19_gram191_checked : box19941_19_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram187_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram191_run box19941_19_gram191_left_eq box19941_19_gram191_right_eq box19941_19_gram192_checked box19941_19_gram193_checked

def box19941_19_gram187 : Tree 12 := .split 0 0x0 4 11 (92719166090920) box19941_19_gram188 box19941_19_gram191
private theorem box19941_19_gram187_checked : box19941_19_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram186_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram187_run box19941_19_gram187_left_eq box19941_19_gram187_right_eq box19941_19_gram188_checked box19941_19_gram191_checked

private def box19941_19_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram186_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_19_gram194_run0 : Option (Grid 12) := box19941_19_gram194_run0Rows.map Grid.ofRows
private theorem box19941_19_gram194_run0_eq : (box19941_19_gram186_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_19_gram194_run0 := by decide +kernel

private theorem box19941_19_gram194_run : box19941_19_gram186_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_19_gram194_run0 :=
  box19941_19_gram194_run0_eq

def box19941_19_gram194 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_19_gram194_checked : box19941_19_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram186_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram194_run (by decide +kernel)

def box19941_19_gram186 : Tree 12 := .split 1 0xb051 3 11 (-92719166090921) box19941_19_gram187 box19941_19_gram194
private theorem box19941_19_gram186_checked : box19941_19_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram178_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram186_run box19941_19_gram186_left_eq box19941_19_gram186_right_eq box19941_19_gram187_checked box19941_19_gram194_checked

def box19941_19_gram178 : Tree 12 := .split 0 0x0 1 11 (46813935644152) box19941_19_gram179 box19941_19_gram186
private theorem box19941_19_gram178_checked : box19941_19_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram162_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram178_run box19941_19_gram178_left_eq box19941_19_gram178_right_eq box19941_19_gram179_checked box19941_19_gram186_checked

def box19941_19_gram162 : Tree 12 := .split 0 0x0 4 11 (69766550867536) box19941_19_gram163 box19941_19_gram178
theorem box19941_19_gram162_checked : box19941_19_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram161_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram162_run box19941_19_gram162_left_eq box19941_19_gram162_right_eq box19941_19_gram163_checked box19941_19_gram178_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
