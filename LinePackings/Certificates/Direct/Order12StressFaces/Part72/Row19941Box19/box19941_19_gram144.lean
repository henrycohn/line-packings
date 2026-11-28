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
private theorem box19941_19_gram144_run : box19941_19_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram2_right

private def box19941_19_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram2_right 0 0 4 11 (161577011761072) false).map Grid.toRows)
private def box19941_19_gram144_left : Option (Grid 12) := box19941_19_gram144_leftRows.map Grid.ofRows
private theorem box19941_19_gram144_left_eq : splitChild? row19941Orientation.signs box19941_19_gram2_right 0 0 4 11 (161577011761072) false = box19941_19_gram144_left := by decide +kernel

private def box19941_19_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram2_right 0 0 4 11 (161577011761072) true).map Grid.toRows)
private def box19941_19_gram144_right : Option (Grid 12) := box19941_19_gram144_rightRows.map Grid.ofRows
private theorem box19941_19_gram144_right_eq : splitChild? row19941Orientation.signs box19941_19_gram2_right 0 0 4 11 (161577011761072) true = box19941_19_gram144_right := by decide +kernel

private theorem box19941_19_gram145_run : box19941_19_gram144_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram144_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram144_left

private def box19941_19_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram144_left 0 0 1 11 (69766550867536) false).map Grid.toRows)
private def box19941_19_gram145_left : Option (Grid 12) := box19941_19_gram145_leftRows.map Grid.ofRows
private theorem box19941_19_gram145_left_eq : splitChild? row19941Orientation.signs box19941_19_gram144_left 0 0 1 11 (69766550867536) false = box19941_19_gram145_left := by decide +kernel

private def box19941_19_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram144_left 0 0 1 11 (69766550867536) true).map Grid.toRows)
private def box19941_19_gram145_right : Option (Grid 12) := box19941_19_gram145_rightRows.map Grid.ofRows
private theorem box19941_19_gram145_right_eq : splitChild? row19941Orientation.signs box19941_19_gram144_left 0 0 1 11 (69766550867536) true = box19941_19_gram145_right := by decide +kernel

private def box19941_19_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram145_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_19_gram146_run0 : Option (Grid 12) := box19941_19_gram146_run0Rows.map Grid.ofRows
private theorem box19941_19_gram146_run0_eq : (box19941_19_gram145_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_19_gram146_run0 := by decide +kernel

private theorem box19941_19_gram146_run : box19941_19_gram145_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_19_gram146_run0 :=
  box19941_19_gram146_run0_eq

private def box19941_19_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram146_run0 0 0 3 11 (-161577011761073) false).map Grid.toRows)
private def box19941_19_gram146_left : Option (Grid 12) := box19941_19_gram146_leftRows.map Grid.ofRows
private theorem box19941_19_gram146_left_eq : splitChild? row19941Orientation.signs box19941_19_gram146_run0 0 0 3 11 (-161577011761073) false = box19941_19_gram146_left := by decide +kernel

private def box19941_19_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram146_run0 0 0 3 11 (-161577011761073) true).map Grid.toRows)
private def box19941_19_gram146_right : Option (Grid 12) := box19941_19_gram146_rightRows.map Grid.ofRows
private theorem box19941_19_gram146_right_eq : splitChild? row19941Orientation.signs box19941_19_gram146_run0 0 0 3 11 (-161577011761073) true = box19941_19_gram146_right := by decide +kernel

private def box19941_19_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram146_left.bind (run row19941Orientation.signs 5 0x41baa1b7b1a7b7a1b731))).map Grid.toRows)
private def box19941_19_gram147_run0 : Option (Grid 12) := box19941_19_gram147_run0Rows.map Grid.ofRows
private theorem box19941_19_gram147_run0_eq : (box19941_19_gram146_left.bind (run row19941Orientation.signs 5 0x41baa1b7b1a7b7a1b731)) = box19941_19_gram147_run0 := by decide +kernel

private theorem box19941_19_gram147_run : box19941_19_gram146_left.bind (run row19941Orientation.signs 5 0x41baa1b7b1a7b7a1b731) = box19941_19_gram147_run0 :=
  box19941_19_gram147_run0_eq

def box19941_19_gram147 : Tree 12 := .close 5 0x41baa1b7b1a7b7a1b731
private theorem box19941_19_gram147_checked : box19941_19_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram146_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram147_run (by decide +kernel)

private theorem box19941_19_gram148_run : box19941_19_gram146_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram146_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram146_right

private def box19941_19_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram146_right 0 0 1 11 (46813935644152) false).map Grid.toRows)
private def box19941_19_gram148_left : Option (Grid 12) := box19941_19_gram148_leftRows.map Grid.ofRows
private theorem box19941_19_gram148_left_eq : splitChild? row19941Orientation.signs box19941_19_gram146_right 0 0 1 11 (46813935644152) false = box19941_19_gram148_left := by decide +kernel

private def box19941_19_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram146_right 0 0 1 11 (46813935644152) true).map Grid.toRows)
private def box19941_19_gram148_right : Option (Grid 12) := box19941_19_gram148_rightRows.map Grid.ofRows
private theorem box19941_19_gram148_right_eq : splitChild? row19941Orientation.signs box19941_19_gram146_right 0 0 1 11 (46813935644152) true = box19941_19_gram148_right := by decide +kernel

private def box19941_19_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram148_left.bind (run row19941Orientation.signs 30 0x5362653253717541324043b774b542b571b45471b74154b7b47575b471b3b7a1745175b4a1b4b47575b475ba74b5b7a174baa1b4a5b154b1b251b731))).map Grid.toRows)
private def box19941_19_gram149_run0 : Option (Grid 12) := box19941_19_gram149_run0Rows.map Grid.ofRows
private theorem box19941_19_gram149_run0_eq : (box19941_19_gram148_left.bind (run row19941Orientation.signs 30 0x5362653253717541324043b774b542b571b45471b74154b7b47575b471b3b7a1745175b4a1b4b47575b475ba74b5b7a174baa1b4a5b154b1b251b731)) = box19941_19_gram149_run0 := by decide +kernel

private theorem box19941_19_gram149_run : box19941_19_gram148_left.bind (run row19941Orientation.signs 30 0x5362653253717541324043b774b542b571b45471b74154b7b47575b471b3b7a1745175b4a1b4b47575b475ba74b5b7a174baa1b4a5b154b1b251b731) = box19941_19_gram149_run0 :=
  box19941_19_gram149_run0_eq

def box19941_19_gram149 : Tree 12 := .close 30 0x5362653253717541324043b774b542b571b45471b74154b7b47575b471b3b7a1745175b4a1b4b47575b475ba74b5b7a174baa1b4a5b154b1b251b731
private theorem box19941_19_gram149_checked : box19941_19_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram148_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram149_run (by decide +kernel)

private def box19941_19_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram148_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71ba74b1b731))).map Grid.toRows)
private def box19941_19_gram150_run0 : Option (Grid 12) := box19941_19_gram150_run0Rows.map Grid.ofRows
private theorem box19941_19_gram150_run0_eq : (box19941_19_gram148_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71ba74b1b731)) = box19941_19_gram150_run0 := by decide +kernel

private theorem box19941_19_gram150_run : box19941_19_gram148_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71ba74b1b731) = box19941_19_gram150_run0 :=
  box19941_19_gram150_run0_eq

def box19941_19_gram150 : Tree 12 := .close 8 0x74b1b7a1b471b74174ba71ba74b1b731
private theorem box19941_19_gram150_checked : box19941_19_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram148_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram150_run (by decide +kernel)

def box19941_19_gram148 : Tree 12 := .split 0 0x0 1 11 (46813935644152) box19941_19_gram149 box19941_19_gram150
private theorem box19941_19_gram148_checked : box19941_19_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram146_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram148_run box19941_19_gram148_left_eq box19941_19_gram148_right_eq box19941_19_gram149_checked box19941_19_gram150_checked

def box19941_19_gram146 : Tree 12 := .split 1 0xa1b4 3 11 (-161577011761073) box19941_19_gram147 box19941_19_gram148
private theorem box19941_19_gram146_checked : box19941_19_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram145_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram146_run box19941_19_gram146_left_eq box19941_19_gram146_right_eq box19941_19_gram147_checked box19941_19_gram148_checked

private def box19941_19_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram145_right.bind (run row19941Orientation.signs 32 0x926121306120321061b9b6a7219660849174a6b1b6918691849164719271976181b961b9b6a7b7a46194b974b674a6749174b74171ba86b984b964a797b4b174a174b671b74174bab974b74174baa1b4b731))).map Grid.toRows)
private def box19941_19_gram151_run0 : Option (Grid 12) := box19941_19_gram151_run0Rows.map Grid.ofRows
private theorem box19941_19_gram151_run0_eq : (box19941_19_gram145_right.bind (run row19941Orientation.signs 32 0x926121306120321061b9b6a7219660849174a6b1b6918691849164719271976181b961b9b6a7b7a46194b974b674a6749174b74171ba86b984b964a797b4b174a174b671b74174bab974b74174baa1b4b731)) = box19941_19_gram151_run0 := by decide +kernel

private def box19941_19_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram151_run0.bind (run row19941Orientation.signs 9 0x926121306120321061b9b6a7219660849174))).map Grid.toRows)
private def box19941_19_gram151_run32 : Option (Grid 12) := box19941_19_gram151_run32Rows.map Grid.ofRows
private theorem box19941_19_gram151_run32_eq : (box19941_19_gram151_run0.bind (run row19941Orientation.signs 9 0x926121306120321061b9b6a7219660849174)) = box19941_19_gram151_run32 := by decide +kernel

private theorem box19941_19_gram151_run : box19941_19_gram145_right.bind (run row19941Orientation.signs 41 0x926121306120321061b9b6a7219660849174a6b1b6918691849164719271976181b961b9b6a7b7a46194b974b674a6749174b74171ba86b984b964a797b4b174a174b671b74174bab974b74174baa1b4b731) = box19941_19_gram151_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x926121306120321061b9b6a7219660849174a6b1b6918691849164719271976181b961b9b6a7b7a46194b974b674a6749174b74171ba86b984b964a797b4b174a174b671b74174bab974b74174baa1b4b731 box19941_19_gram151_run0_eq (box19941_19_gram151_run32_eq)

def box19941_19_gram151 : Tree 12 := .close 41 0x926121306120321061b9b6a7219660849174a6b1b6918691849164719271976181b961b9b6a7b7a46194b974b674a6749174b74171ba86b984b964a797b4b174a174b671b74174bab974b74174baa1b4b731
private theorem box19941_19_gram151_checked : box19941_19_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram145_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram151_run (by decide +kernel)

def box19941_19_gram145 : Tree 12 := .split 0 0x0 1 11 (69766550867536) box19941_19_gram146 box19941_19_gram151
private theorem box19941_19_gram145_checked : box19941_19_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram144_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram145_run box19941_19_gram145_left_eq box19941_19_gram145_right_eq box19941_19_gram146_checked box19941_19_gram151_checked

private def box19941_19_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram144_right.bind (run row19941Orientation.signs 3 0x91b4b9a4b1a4))).map Grid.toRows)
private def box19941_19_gram152_run0 : Option (Grid 12) := box19941_19_gram152_run0Rows.map Grid.ofRows
private theorem box19941_19_gram152_run0_eq : (box19941_19_gram144_right.bind (run row19941Orientation.signs 3 0x91b4b9a4b1a4)) = box19941_19_gram152_run0 := by decide +kernel

private theorem box19941_19_gram152_run : box19941_19_gram144_right.bind (run row19941Orientation.signs 3 0x91b4b9a4b1a4) = box19941_19_gram152_run0 :=
  box19941_19_gram152_run0_eq

private def box19941_19_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram152_run0 0 0 3 11 (-161577011761073) false).map Grid.toRows)
private def box19941_19_gram152_left : Option (Grid 12) := box19941_19_gram152_leftRows.map Grid.ofRows
private theorem box19941_19_gram152_left_eq : splitChild? row19941Orientation.signs box19941_19_gram152_run0 0 0 3 11 (-161577011761073) false = box19941_19_gram152_left := by decide +kernel

private def box19941_19_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram152_run0 0 0 3 11 (-161577011761073) true).map Grid.toRows)
private def box19941_19_gram152_right : Option (Grid 12) := box19941_19_gram152_rightRows.map Grid.ofRows
private theorem box19941_19_gram152_right_eq : splitChild? row19941Orientation.signs box19941_19_gram152_run0 0 0 3 11 (-161577011761073) true = box19941_19_gram152_right := by decide +kernel

private def box19941_19_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram152_left.bind (run row19941Orientation.signs 10 0x7243427172514251754174ba43b993b854b3b731))).map Grid.toRows)
private def box19941_19_gram153_run0 : Option (Grid 12) := box19941_19_gram153_run0Rows.map Grid.ofRows
private theorem box19941_19_gram153_run0_eq : (box19941_19_gram152_left.bind (run row19941Orientation.signs 10 0x7243427172514251754174ba43b993b854b3b731)) = box19941_19_gram153_run0 := by decide +kernel

private theorem box19941_19_gram153_run : box19941_19_gram152_left.bind (run row19941Orientation.signs 10 0x7243427172514251754174ba43b993b854b3b731) = box19941_19_gram153_run0 :=
  box19941_19_gram153_run0_eq

def box19941_19_gram153 : Tree 12 := .close 10 0x7243427172514251754174ba43b993b854b3b731
private theorem box19941_19_gram153_checked : box19941_19_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram152_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram153_run (by decide +kernel)

private theorem box19941_19_gram154_run : box19941_19_gram152_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram152_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram152_right

private def box19941_19_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram152_right 0 0 1 11 (72903802017700) false).map Grid.toRows)
private def box19941_19_gram154_left : Option (Grid 12) := box19941_19_gram154_leftRows.map Grid.ofRows
private theorem box19941_19_gram154_left_eq : splitChild? row19941Orientation.signs box19941_19_gram152_right 0 0 1 11 (72903802017700) false = box19941_19_gram154_left := by decide +kernel

private def box19941_19_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram152_right 0 0 1 11 (72903802017700) true).map Grid.toRows)
private def box19941_19_gram154_right : Option (Grid 12) := box19941_19_gram154_rightRows.map Grid.ofRows
private theorem box19941_19_gram154_right_eq : splitChild? row19941Orientation.signs box19941_19_gram152_right 0 0 1 11 (72903802017700) true = box19941_19_gram154_right := by decide +kernel

private def box19941_19_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram154_left.bind (run row19941Orientation.signs 3 0x74ba54b1b731))).map Grid.toRows)
private def box19941_19_gram155_run0 : Option (Grid 12) := box19941_19_gram155_run0Rows.map Grid.ofRows
private theorem box19941_19_gram155_run0_eq : (box19941_19_gram154_left.bind (run row19941Orientation.signs 3 0x74ba54b1b731)) = box19941_19_gram155_run0 := by decide +kernel

private theorem box19941_19_gram155_run : box19941_19_gram154_left.bind (run row19941Orientation.signs 3 0x74ba54b1b731) = box19941_19_gram155_run0 :=
  box19941_19_gram155_run0_eq

private def box19941_19_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram155_run0 0 0 4 11 (184529626984456) false).map Grid.toRows)
private def box19941_19_gram155_left : Option (Grid 12) := box19941_19_gram155_leftRows.map Grid.ofRows
private theorem box19941_19_gram155_left_eq : splitChild? row19941Orientation.signs box19941_19_gram155_run0 0 0 4 11 (184529626984456) false = box19941_19_gram155_left := by decide +kernel

private def box19941_19_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram155_run0 0 0 4 11 (184529626984456) true).map Grid.toRows)
private def box19941_19_gram155_right : Option (Grid 12) := box19941_19_gram155_rightRows.map Grid.ofRows
private theorem box19941_19_gram155_right_eq : splitChild? row19941Orientation.signs box19941_19_gram155_run0 0 0 4 11 (184529626984456) true = box19941_19_gram155_right := by decide +kernel

private def box19941_19_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram155_left.bind (run row19941Orientation.signs 8 0xb75475b374b1b7a1754174baa1b4b7a4))).map Grid.toRows)
private def box19941_19_gram156_run0 : Option (Grid 12) := box19941_19_gram156_run0Rows.map Grid.ofRows
private theorem box19941_19_gram156_run0_eq : (box19941_19_gram155_left.bind (run row19941Orientation.signs 8 0xb75475b374b1b7a1754174baa1b4b7a4)) = box19941_19_gram156_run0 := by decide +kernel

private theorem box19941_19_gram156_run : box19941_19_gram155_left.bind (run row19941Orientation.signs 8 0xb75475b374b1b7a1754174baa1b4b7a4) = box19941_19_gram156_run0 :=
  box19941_19_gram156_run0_eq

def box19941_19_gram156 : Tree 12 := .close 8 0xb75475b374b1b7a1754174baa1b4b7a4
private theorem box19941_19_gram156_checked : box19941_19_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram155_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram156_run (by decide +kernel)

private def box19941_19_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram155_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_19_gram157_run0 : Option (Grid 12) := box19941_19_gram157_run0Rows.map Grid.ofRows
private theorem box19941_19_gram157_run0_eq : (box19941_19_gram155_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_19_gram157_run0 := by decide +kernel

private theorem box19941_19_gram157_run : box19941_19_gram155_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_19_gram157_run0 :=
  box19941_19_gram157_run0_eq

def box19941_19_gram157 : Tree 12 := .close 1 0xb084
private theorem box19941_19_gram157_checked : box19941_19_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram155_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram157_run (by decide +kernel)

def box19941_19_gram155 : Tree 12 := .split 3 0x74ba54b1b731 4 11 (184529626984456) box19941_19_gram156 box19941_19_gram157
private theorem box19941_19_gram155_checked : box19941_19_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram154_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram155_run box19941_19_gram155_left_eq box19941_19_gram155_right_eq box19941_19_gram156_checked box19941_19_gram157_checked

private def box19941_19_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram154_right.bind (run row19941Orientation.signs 10 0xb974b7839741874184b074ba74b981b3b051b731))).map Grid.toRows)
private def box19941_19_gram158_run0 : Option (Grid 12) := box19941_19_gram158_run0Rows.map Grid.ofRows
private theorem box19941_19_gram158_run0_eq : (box19941_19_gram154_right.bind (run row19941Orientation.signs 10 0xb974b7839741874184b074ba74b981b3b051b731)) = box19941_19_gram158_run0 := by decide +kernel

private theorem box19941_19_gram158_run : box19941_19_gram154_right.bind (run row19941Orientation.signs 10 0xb974b7839741874184b074ba74b981b3b051b731) = box19941_19_gram158_run0 :=
  box19941_19_gram158_run0_eq

def box19941_19_gram158 : Tree 12 := .close 10 0xb974b7839741874184b074ba74b981b3b051b731
private theorem box19941_19_gram158_checked : box19941_19_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram154_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram158_run (by decide +kernel)

def box19941_19_gram154 : Tree 12 := .split 0 0x0 1 11 (72903802017700) box19941_19_gram155 box19941_19_gram158
private theorem box19941_19_gram154_checked : box19941_19_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram152_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram154_run box19941_19_gram154_left_eq box19941_19_gram154_right_eq box19941_19_gram155_checked box19941_19_gram158_checked

def box19941_19_gram152 : Tree 12 := .split 3 0x91b4b9a4b1a4 3 11 (-161577011761073) box19941_19_gram153 box19941_19_gram154
private theorem box19941_19_gram152_checked : box19941_19_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram144_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram152_run box19941_19_gram152_left_eq box19941_19_gram152_right_eq box19941_19_gram153_checked box19941_19_gram154_checked

def box19941_19_gram144 : Tree 12 := .split 0 0x0 4 11 (161577011761072) box19941_19_gram145 box19941_19_gram152
theorem box19941_19_gram144_checked : box19941_19_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram144_run box19941_19_gram144_left_eq box19941_19_gram144_right_eq box19941_19_gram145_checked box19941_19_gram152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
