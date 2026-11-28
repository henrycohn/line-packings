module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

/-! # Gram checks for row 19941 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_17_gram144_run : box19941_17_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram2_right

private def box19941_17_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram2_right 0 0 1 11 (68858685215994) false).map Grid.toRows)
private def box19941_17_gram144_left : Option (Grid 12) := box19941_17_gram144_leftRows.map Grid.ofRows
private theorem box19941_17_gram144_left_eq : splitChild? row19941Orientation.signs box19941_17_gram2_right 0 0 1 11 (68858685215994) false = box19941_17_gram144_left := by decide +kernel

private def box19941_17_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram2_right 0 0 1 11 (68858685215994) true).map Grid.toRows)
private def box19941_17_gram144_right : Option (Grid 12) := box19941_17_gram144_rightRows.map Grid.ofRows
private theorem box19941_17_gram144_right_eq : splitChild? row19941Orientation.signs box19941_17_gram2_right 0 0 1 11 (68858685215994) true = box19941_17_gram144_right := by decide +kernel

private def box19941_17_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram144_left.bind (run row19941Orientation.signs 2 0x54b1b731))).map Grid.toRows)
private def box19941_17_gram145_run0 : Option (Grid 12) := box19941_17_gram145_run0Rows.map Grid.ofRows
private theorem box19941_17_gram145_run0_eq : (box19941_17_gram144_left.bind (run row19941Orientation.signs 2 0x54b1b731)) = box19941_17_gram145_run0 := by decide +kernel

private theorem box19941_17_gram145_run : box19941_17_gram144_left.bind (run row19941Orientation.signs 2 0x54b1b731) = box19941_17_gram145_run0 :=
  box19941_17_gram145_run0_eq

private def box19941_17_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram145_run0 0 0 3 11 (-161028099272604) false).map Grid.toRows)
private def box19941_17_gram145_left : Option (Grid 12) := box19941_17_gram145_leftRows.map Grid.ofRows
private theorem box19941_17_gram145_left_eq : splitChild? row19941Orientation.signs box19941_17_gram145_run0 0 0 3 11 (-161028099272604) false = box19941_17_gram145_left := by decide +kernel

private def box19941_17_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram145_run0 0 0 3 11 (-161028099272604) true).map Grid.toRows)
private def box19941_17_gram145_right : Option (Grid 12) := box19941_17_gram145_rightRows.map Grid.ofRows
private theorem box19941_17_gram145_right_eq : splitChild? row19941Orientation.signs box19941_17_gram145_run0 0 0 3 11 (-161028099272604) true = box19941_17_gram145_right := by decide +kernel

private def box19941_17_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram145_left.bind (run row19941Orientation.signs 11 0x31202153536232102153536263756571754174bab731))).map Grid.toRows)
private def box19941_17_gram146_run0 : Option (Grid 12) := box19941_17_gram146_run0Rows.map Grid.ofRows
private theorem box19941_17_gram146_run0_eq : (box19941_17_gram145_left.bind (run row19941Orientation.signs 11 0x31202153536232102153536263756571754174bab731)) = box19941_17_gram146_run0 := by decide +kernel

private theorem box19941_17_gram146_run : box19941_17_gram145_left.bind (run row19941Orientation.signs 11 0x31202153536232102153536263756571754174bab731) = box19941_17_gram146_run0 :=
  box19941_17_gram146_run0_eq

def box19941_17_gram146 : Tree 12 := .close 11 0x31202153536232102153536263756571754174bab731
private theorem box19941_17_gram146_checked : box19941_17_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram145_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram146_run (by decide +kernel)

private theorem box19941_17_gram147_run : box19941_17_gram145_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram145_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram145_right

private def box19941_17_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram145_right 0 0 4 11 (161028099272603) false).map Grid.toRows)
private def box19941_17_gram147_left : Option (Grid 12) := box19941_17_gram147_leftRows.map Grid.ofRows
private theorem box19941_17_gram147_left_eq : splitChild? row19941Orientation.signs box19941_17_gram145_right 0 0 4 11 (161028099272603) false = box19941_17_gram147_left := by decide +kernel

private def box19941_17_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram145_right 0 0 4 11 (161028099272603) true).map Grid.toRows)
private def box19941_17_gram147_right : Option (Grid 12) := box19941_17_gram147_rightRows.map Grid.ofRows
private theorem box19941_17_gram147_right_eq : splitChild? row19941Orientation.signs box19941_17_gram145_right 0 0 4 11 (161028099272603) true = box19941_17_gram147_right := by decide +kernel

private def box19941_17_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram147_left.bind (run row19941Orientation.signs 2 0x74baa1b4))).map Grid.toRows)
private def box19941_17_gram148_run0 : Option (Grid 12) := box19941_17_gram148_run0Rows.map Grid.ofRows
private theorem box19941_17_gram148_run0_eq : (box19941_17_gram147_left.bind (run row19941Orientation.signs 2 0x74baa1b4)) = box19941_17_gram148_run0 := by decide +kernel

private theorem box19941_17_gram148_run : box19941_17_gram147_left.bind (run row19941Orientation.signs 2 0x74baa1b4) = box19941_17_gram148_run0 :=
  box19941_17_gram148_run0_eq

private def box19941_17_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram148_run0 0 0 3 11 (-137985745758452) false).map Grid.toRows)
private def box19941_17_gram148_left : Option (Grid 12) := box19941_17_gram148_leftRows.map Grid.ofRows
private theorem box19941_17_gram148_left_eq : splitChild? row19941Orientation.signs box19941_17_gram148_run0 0 0 3 11 (-137985745758452) false = box19941_17_gram148_left := by decide +kernel

private def box19941_17_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram148_run0 0 0 3 11 (-137985745758452) true).map Grid.toRows)
private def box19941_17_gram148_right : Option (Grid 12) := box19941_17_gram148_rightRows.map Grid.ofRows
private theorem box19941_17_gram148_right_eq : splitChild? row19941Orientation.signs box19941_17_gram148_run0 0 0 3 11 (-137985745758452) true = box19941_17_gram148_right := by decide +kernel

private def box19941_17_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram148_left.bind (run row19941Orientation.signs 5 0xb1a7b74174ba71bab731))).map Grid.toRows)
private def box19941_17_gram149_run0 : Option (Grid 12) := box19941_17_gram149_run0Rows.map Grid.ofRows
private theorem box19941_17_gram149_run0_eq : (box19941_17_gram148_left.bind (run row19941Orientation.signs 5 0xb1a7b74174ba71bab731)) = box19941_17_gram149_run0 := by decide +kernel

private theorem box19941_17_gram149_run : box19941_17_gram148_left.bind (run row19941Orientation.signs 5 0xb1a7b74174ba71bab731) = box19941_17_gram149_run0 :=
  box19941_17_gram149_run0_eq

def box19941_17_gram149 : Tree 12 := .close 5 0xb1a7b74174ba71bab731
private theorem box19941_17_gram149_checked : box19941_17_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram148_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram149_run (by decide +kernel)

private theorem box19941_17_gram150_run : box19941_17_gram148_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram148_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram148_right

private def box19941_17_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram148_right 0 0 1 11 (45816331701842) false).map Grid.toRows)
private def box19941_17_gram150_left : Option (Grid 12) := box19941_17_gram150_leftRows.map Grid.ofRows
private theorem box19941_17_gram150_left_eq : splitChild? row19941Orientation.signs box19941_17_gram148_right 0 0 1 11 (45816331701842) false = box19941_17_gram150_left := by decide +kernel

private def box19941_17_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram148_right 0 0 1 11 (45816331701842) true).map Grid.toRows)
private def box19941_17_gram150_right : Option (Grid 12) := box19941_17_gram150_rightRows.map Grid.ofRows
private theorem box19941_17_gram150_right_eq : splitChild? row19941Orientation.signs box19941_17_gram148_right 0 0 1 11 (45816331701842) true = box19941_17_gram150_right := by decide +kernel

private def box19941_17_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram150_left.bind (run row19941Orientation.signs 24 0x51745471754154b774b5b47575b471b3b7a1745175b4a1b4b47575b471b375ba74b575b3b7a174baa1b4a5b154b1b731))).map Grid.toRows)
private def box19941_17_gram151_run0 : Option (Grid 12) := box19941_17_gram151_run0Rows.map Grid.ofRows
private theorem box19941_17_gram151_run0_eq : (box19941_17_gram150_left.bind (run row19941Orientation.signs 24 0x51745471754154b774b5b47575b471b3b7a1745175b4a1b4b47575b471b375ba74b575b3b7a174baa1b4a5b154b1b731)) = box19941_17_gram151_run0 := by decide +kernel

private theorem box19941_17_gram151_run : box19941_17_gram150_left.bind (run row19941Orientation.signs 24 0x51745471754154b774b5b47575b471b3b7a1745175b4a1b4b47575b471b375ba74b575b3b7a174baa1b4a5b154b1b731) = box19941_17_gram151_run0 :=
  box19941_17_gram151_run0_eq

def box19941_17_gram151 : Tree 12 := .close 24 0x51745471754154b774b5b47575b471b3b7a1745175b4a1b4b47575b471b375ba74b575b3b7a174baa1b4a5b154b1b731
private theorem box19941_17_gram151_checked : box19941_17_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram150_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram151_run (by decide +kernel)

private def box19941_17_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram150_right.bind (run row19941Orientation.signs 8 0xb7a1b74174ba71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_17_gram152_run0 : Option (Grid 12) := box19941_17_gram152_run0Rows.map Grid.ofRows
private theorem box19941_17_gram152_run0_eq : (box19941_17_gram150_right.bind (run row19941Orientation.signs 8 0xb7a1b74174ba71baa1b4b7a474b1b731)) = box19941_17_gram152_run0 := by decide +kernel

private theorem box19941_17_gram152_run : box19941_17_gram150_right.bind (run row19941Orientation.signs 8 0xb7a1b74174ba71baa1b4b7a474b1b731) = box19941_17_gram152_run0 :=
  box19941_17_gram152_run0_eq

def box19941_17_gram152 : Tree 12 := .close 8 0xb7a1b74174ba71baa1b4b7a474b1b731
private theorem box19941_17_gram152_checked : box19941_17_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram150_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram152_run (by decide +kernel)

def box19941_17_gram150 : Tree 12 := .split 0 0x0 1 11 (45816331701842) box19941_17_gram151 box19941_17_gram152
private theorem box19941_17_gram150_checked : box19941_17_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram148_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram150_run box19941_17_gram150_left_eq box19941_17_gram150_right_eq box19941_17_gram151_checked box19941_17_gram152_checked

def box19941_17_gram148 : Tree 12 := .split 2 0x74baa1b4 3 11 (-137985745758452) box19941_17_gram149 box19941_17_gram150
private theorem box19941_17_gram148_checked : box19941_17_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram147_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram148_run box19941_17_gram148_left_eq box19941_17_gram148_right_eq box19941_17_gram149_checked box19941_17_gram150_checked

private def box19941_17_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram147_right.bind (run row19941Orientation.signs 9 0x74ba84b9b051b941b731a1b491b4b1a454b1))).map Grid.toRows)
private def box19941_17_gram153_run0 : Option (Grid 12) := box19941_17_gram153_run0Rows.map Grid.ofRows
private theorem box19941_17_gram153_run0_eq : (box19941_17_gram147_right.bind (run row19941Orientation.signs 9 0x74ba84b9b051b941b731a1b491b4b1a454b1)) = box19941_17_gram153_run0 := by decide +kernel

private theorem box19941_17_gram153_run : box19941_17_gram147_right.bind (run row19941Orientation.signs 9 0x74ba84b9b051b941b731a1b491b4b1a454b1) = box19941_17_gram153_run0 :=
  box19941_17_gram153_run0_eq

private def box19941_17_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram153_run0 0 0 3 11 (-137985745758452) false).map Grid.toRows)
private def box19941_17_gram153_left : Option (Grid 12) := box19941_17_gram153_leftRows.map Grid.ofRows
private theorem box19941_17_gram153_left_eq : splitChild? row19941Orientation.signs box19941_17_gram153_run0 0 0 3 11 (-137985745758452) false = box19941_17_gram153_left := by decide +kernel

private def box19941_17_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram153_run0 0 0 3 11 (-137985745758452) true).map Grid.toRows)
private def box19941_17_gram153_right : Option (Grid 12) := box19941_17_gram153_rightRows.map Grid.ofRows
private theorem box19941_17_gram153_right_eq : splitChild? row19941Orientation.signs box19941_17_gram153_run0 0 0 3 11 (-137985745758452) true = box19941_17_gram153_right := by decide +kernel

private def box19941_17_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram153_left.bind (run row19941Orientation.signs 16 0x8174817381434372427172517541874074ba71ba43b993b887b3425343b1b731))).map Grid.toRows)
private def box19941_17_gram154_run0 : Option (Grid 12) := box19941_17_gram154_run0Rows.map Grid.ofRows
private theorem box19941_17_gram154_run0_eq : (box19941_17_gram153_left.bind (run row19941Orientation.signs 16 0x8174817381434372427172517541874074ba71ba43b993b887b3425343b1b731)) = box19941_17_gram154_run0 := by decide +kernel

private theorem box19941_17_gram154_run : box19941_17_gram153_left.bind (run row19941Orientation.signs 16 0x8174817381434372427172517541874074ba71ba43b993b887b3425343b1b731) = box19941_17_gram154_run0 :=
  box19941_17_gram154_run0_eq

def box19941_17_gram154 : Tree 12 := .close 16 0x8174817381434372427172517541874074ba71ba43b993b887b3425343b1b731
private theorem box19941_17_gram154_checked : box19941_17_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram153_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram154_run (by decide +kernel)

private def box19941_17_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram153_right.bind (run row19941Orientation.signs 4 0x84b0b073708487b3))).map Grid.toRows)
private def box19941_17_gram155_run0 : Option (Grid 12) := box19941_17_gram155_run0Rows.map Grid.ofRows
private theorem box19941_17_gram155_run0_eq : (box19941_17_gram153_right.bind (run row19941Orientation.signs 4 0x84b0b073708487b3)) = box19941_17_gram155_run0 := by decide +kernel

private theorem box19941_17_gram155_run : box19941_17_gram153_right.bind (run row19941Orientation.signs 4 0x84b0b073708487b3) = box19941_17_gram155_run0 :=
  box19941_17_gram155_run0_eq

private def box19941_17_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram155_run0 0 0 4 11 (184070452786755) false).map Grid.toRows)
private def box19941_17_gram155_left : Option (Grid 12) := box19941_17_gram155_leftRows.map Grid.ofRows
private theorem box19941_17_gram155_left_eq : splitChild? row19941Orientation.signs box19941_17_gram155_run0 0 0 4 11 (184070452786755) false = box19941_17_gram155_left := by decide +kernel

private def box19941_17_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram155_run0 0 0 4 11 (184070452786755) true).map Grid.toRows)
private def box19941_17_gram155_right : Option (Grid 12) := box19941_17_gram155_rightRows.map Grid.ofRows
private theorem box19941_17_gram155_right_eq : splitChild? row19941Orientation.signs box19941_17_gram155_run0 0 0 4 11 (184070452786755) true = box19941_17_gram155_right := by decide +kernel

private def box19941_17_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram155_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4))).map Grid.toRows)
private def box19941_17_gram156_run0 : Option (Grid 12) := box19941_17_gram156_run0Rows.map Grid.ofRows
private theorem box19941_17_gram156_run0_eq : (box19941_17_gram155_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4)) = box19941_17_gram156_run0 := by decide +kernel

private theorem box19941_17_gram156_run : box19941_17_gram155_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4) = box19941_17_gram156_run0 :=
  box19941_17_gram156_run0_eq

def box19941_17_gram156 : Tree 12 := .close 5 0xb783b7a1874074baa1b4
private theorem box19941_17_gram156_checked : box19941_17_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram155_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram156_run (by decide +kernel)

private def box19941_17_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram155_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_17_gram157_run0 : Option (Grid 12) := box19941_17_gram157_run0Rows.map Grid.ofRows
private theorem box19941_17_gram157_run0_eq : (box19941_17_gram155_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_17_gram157_run0 := by decide +kernel

private theorem box19941_17_gram157_run : box19941_17_gram155_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_17_gram157_run0 :=
  box19941_17_gram157_run0_eq

def box19941_17_gram157 : Tree 12 := .close 1 0xb084
private theorem box19941_17_gram157_checked : box19941_17_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram155_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram157_run (by decide +kernel)

def box19941_17_gram155 : Tree 12 := .split 4 0x84b0b073708487b3 4 11 (184070452786755) box19941_17_gram156 box19941_17_gram157
private theorem box19941_17_gram155_checked : box19941_17_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram153_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram155_run box19941_17_gram155_left_eq box19941_17_gram155_right_eq box19941_17_gram156_checked box19941_17_gram157_checked

def box19941_17_gram153 : Tree 12 := .split 9 0x74ba84b9b051b941b731a1b491b4b1a454b1 3 11 (-137985745758452) box19941_17_gram154 box19941_17_gram155
private theorem box19941_17_gram153_checked : box19941_17_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram147_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram153_run box19941_17_gram153_left_eq box19941_17_gram153_right_eq box19941_17_gram154_checked box19941_17_gram155_checked

def box19941_17_gram147 : Tree 12 := .split 0 0x0 4 11 (161028099272603) box19941_17_gram148 box19941_17_gram153
private theorem box19941_17_gram147_checked : box19941_17_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram145_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram147_run box19941_17_gram147_left_eq box19941_17_gram147_right_eq box19941_17_gram148_checked box19941_17_gram153_checked

def box19941_17_gram145 : Tree 12 := .split 2 0x54b1b731 3 11 (-161028099272604) box19941_17_gram146 box19941_17_gram147
private theorem box19941_17_gram145_checked : box19941_17_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram144_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram145_run box19941_17_gram145_left_eq box19941_17_gram145_right_eq box19941_17_gram146_checked box19941_17_gram147_checked

private def box19941_17_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram144_right.bind (run row19941Orientation.signs 3 0x74bab051b731))).map Grid.toRows)
private def box19941_17_gram158_run0 : Option (Grid 12) := box19941_17_gram158_run0Rows.map Grid.ofRows
private theorem box19941_17_gram158_run0_eq : (box19941_17_gram144_right.bind (run row19941Orientation.signs 3 0x74bab051b731)) = box19941_17_gram158_run0 := by decide +kernel

private theorem box19941_17_gram158_run : box19941_17_gram144_right.bind (run row19941Orientation.signs 3 0x74bab051b731) = box19941_17_gram158_run0 :=
  box19941_17_gram158_run0_eq

private def box19941_17_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram158_run0 0 0 4 11 (161028099272603) false).map Grid.toRows)
private def box19941_17_gram158_left : Option (Grid 12) := box19941_17_gram158_leftRows.map Grid.ofRows
private theorem box19941_17_gram158_left_eq : splitChild? row19941Orientation.signs box19941_17_gram158_run0 0 0 4 11 (161028099272603) false = box19941_17_gram158_left := by decide +kernel

private def box19941_17_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram158_run0 0 0 4 11 (161028099272603) true).map Grid.toRows)
private def box19941_17_gram158_right : Option (Grid 12) := box19941_17_gram158_rightRows.map Grid.ofRows
private theorem box19941_17_gram158_right_eq : splitChild? row19941Orientation.signs box19941_17_gram158_run0 0 0 4 11 (161028099272603) true = box19941_17_gram158_right := by decide +kernel

private def box19941_17_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram158_left.bind (run row19941Orientation.signs 32 0x612061b960b9b6a72196b7a4b974917490749062a6b1b69192719761b741903174ba71ba61b9b6a7b4a7a1b4b7a46194b974a674a1749174b051b74164a797b4b174b74174bab741))).map Grid.toRows)
private def box19941_17_gram159_run0 : Option (Grid 12) := box19941_17_gram159_run0Rows.map Grid.ofRows
private theorem box19941_17_gram159_run0_eq : (box19941_17_gram158_left.bind (run row19941Orientation.signs 32 0x612061b960b9b6a72196b7a4b974917490749062a6b1b69192719761b741903174ba71ba61b9b6a7b4a7a1b4b7a46194b974a674a1749174b051b74164a797b4b174b74174bab741)) = box19941_17_gram159_run0 := by decide +kernel

private def box19941_17_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram159_run0.bind (run row19941Orientation.signs 4 0x612061b960b9b6a7))).map Grid.toRows)
private def box19941_17_gram159_run32 : Option (Grid 12) := box19941_17_gram159_run32Rows.map Grid.ofRows
private theorem box19941_17_gram159_run32_eq : (box19941_17_gram159_run0.bind (run row19941Orientation.signs 4 0x612061b960b9b6a7)) = box19941_17_gram159_run32 := by decide +kernel

private theorem box19941_17_gram159_run : box19941_17_gram158_left.bind (run row19941Orientation.signs 36 0x612061b960b9b6a72196b7a4b974917490749062a6b1b69192719761b741903174ba71ba61b9b6a7b4a7a1b4b7a46194b974a674a1749174b051b74164a797b4b174b74174bab741) = box19941_17_gram159_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x612061b960b9b6a72196b7a4b974917490749062a6b1b69192719761b741903174ba71ba61b9b6a7b4a7a1b4b7a46194b974a674a1749174b051b74164a797b4b174b74174bab741 box19941_17_gram159_run0_eq (box19941_17_gram159_run32_eq)

def box19941_17_gram159 : Tree 12 := .close 36 0x612061b960b9b6a72196b7a4b974917490749062a6b1b69192719761b741903174ba71ba61b9b6a7b4a7a1b4b7a46194b974a674a1749174b051b74164a797b4b174b74174bab741
private theorem box19941_17_gram159_checked : box19941_17_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram158_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram159_run (by decide +kernel)

private def box19941_17_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram158_right.bind (run row19941Orientation.signs 12 0x817487b38173b37181b0874074ba71ba84b9a1b4b7a4b974))).map Grid.toRows)
private def box19941_17_gram160_run0 : Option (Grid 12) := box19941_17_gram160_run0Rows.map Grid.ofRows
private theorem box19941_17_gram160_run0_eq : (box19941_17_gram158_right.bind (run row19941Orientation.signs 12 0x817487b38173b37181b0874074ba71ba84b9a1b4b7a4b974)) = box19941_17_gram160_run0 := by decide +kernel

private theorem box19941_17_gram160_run : box19941_17_gram158_right.bind (run row19941Orientation.signs 12 0x817487b38173b37181b0874074ba71ba84b9a1b4b7a4b974) = box19941_17_gram160_run0 :=
  box19941_17_gram160_run0_eq

def box19941_17_gram160 : Tree 12 := .close 12 0x817487b38173b37181b0874074ba71ba84b9a1b4b7a4b974
private theorem box19941_17_gram160_checked : box19941_17_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram158_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram160_run (by decide +kernel)

def box19941_17_gram158 : Tree 12 := .split 3 0x74bab051b731 4 11 (161028099272603) box19941_17_gram159 box19941_17_gram160
private theorem box19941_17_gram158_checked : box19941_17_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram144_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram158_run box19941_17_gram158_left_eq box19941_17_gram158_right_eq box19941_17_gram159_checked box19941_17_gram160_checked

def box19941_17_gram144 : Tree 12 := .split 0 0x0 1 11 (68858685215994) box19941_17_gram145 box19941_17_gram158
theorem box19941_17_gram144_checked : box19941_17_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram144_run box19941_17_gram144_left_eq box19941_17_gram144_right_eq box19941_17_gram145_checked box19941_17_gram158_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
