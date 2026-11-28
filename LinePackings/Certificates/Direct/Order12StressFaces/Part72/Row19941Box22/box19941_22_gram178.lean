module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

/-! # Gram checks for row 19941 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_22_gram178_run : box19941_22_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram2_right

private def box19941_22_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram2_right 0 0 1 11 (71131076820883) false).map Grid.toRows)
private def box19941_22_gram178_left : Option (Grid 12) := box19941_22_gram178_leftRows.map Grid.ofRows
private theorem box19941_22_gram178_left_eq : splitChild? row19941Orientation.signs box19941_22_gram2_right 0 0 1 11 (71131076820883) false = box19941_22_gram178_left := by decide +kernel

private def box19941_22_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram2_right 0 0 1 11 (71131076820883) true).map Grid.toRows)
private def box19941_22_gram178_right : Option (Grid 12) := box19941_22_gram178_rightRows.map Grid.ofRows
private theorem box19941_22_gram178_right_eq : splitChild? row19941Orientation.signs box19941_22_gram2_right 0 0 1 11 (71131076820883) true = box19941_22_gram178_right := by decide +kernel

private def box19941_22_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram178_left.bind (run row19941Orientation.signs 2 0x54b1b051))).map Grid.toRows)
private def box19941_22_gram179_run0 : Option (Grid 12) := box19941_22_gram179_run0Rows.map Grid.ofRows
private theorem box19941_22_gram179_run0_eq : (box19941_22_gram178_left.bind (run row19941Orientation.signs 2 0x54b1b051)) = box19941_22_gram179_run0 := by decide +kernel

private theorem box19941_22_gram179_run : box19941_22_gram178_left.bind (run row19941Orientation.signs 2 0x54b1b051) = box19941_22_gram179_run0 :=
  box19941_22_gram179_run0_eq

private def box19941_22_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram179_run0 0 0 3 11 (-162401289652455) false).map Grid.toRows)
private def box19941_22_gram179_left : Option (Grid 12) := box19941_22_gram179_leftRows.map Grid.ofRows
private theorem box19941_22_gram179_left_eq : splitChild? row19941Orientation.signs box19941_22_gram179_run0 0 0 3 11 (-162401289652455) false = box19941_22_gram179_left := by decide +kernel

private def box19941_22_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram179_run0 0 0 3 11 (-162401289652455) true).map Grid.toRows)
private def box19941_22_gram179_right : Option (Grid 12) := box19941_22_gram179_rightRows.map Grid.ofRows
private theorem box19941_22_gram179_right_eq : splitChild? row19941Orientation.signs box19941_22_gram179_run0 0 0 3 11 (-162401289652455) true = box19941_22_gram179_right := by decide +kernel

private def box19941_22_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram179_left.bind (run row19941Orientation.signs 32 0xb184b174817487b3b783b1535362b352b47184718741b480321074ba71ba84b9b4a7a1b4b974b483b073b2532153536265718471874074bab4a7637570848173754184b074ba87b381b343b1b731b031))).map Grid.toRows)
private def box19941_22_gram180_run0 : Option (Grid 12) := box19941_22_gram180_run0Rows.map Grid.ofRows
private theorem box19941_22_gram180_run0_eq : (box19941_22_gram179_left.bind (run row19941Orientation.signs 32 0xb184b174817487b3b783b1535362b352b47184718741b480321074ba71ba84b9b4a7a1b4b974b483b073b2532153536265718471874074bab4a7637570848173754184b074ba87b381b343b1b731b031)) = box19941_22_gram180_run0 := by decide +kernel

private def box19941_22_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram180_run0.bind (run row19941Orientation.signs 8 0xb184b174817487b3b783b1535362b352))).map Grid.toRows)
private def box19941_22_gram180_run32 : Option (Grid 12) := box19941_22_gram180_run32Rows.map Grid.ofRows
private theorem box19941_22_gram180_run32_eq : (box19941_22_gram180_run0.bind (run row19941Orientation.signs 8 0xb184b174817487b3b783b1535362b352)) = box19941_22_gram180_run32 := by decide +kernel

private theorem box19941_22_gram180_run : box19941_22_gram179_left.bind (run row19941Orientation.signs 40 0xb184b174817487b3b783b1535362b352b47184718741b480321074ba71ba84b9b4a7a1b4b974b483b073b2532153536265718471874074bab4a7637570848173754184b074ba87b381b343b1b731b031) = box19941_22_gram180_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0xb184b174817487b3b783b1535362b352b47184718741b480321074ba71ba84b9b4a7a1b4b974b483b073b2532153536265718471874074bab4a7637570848173754184b074ba87b381b343b1b731b031 box19941_22_gram180_run0_eq (box19941_22_gram180_run32_eq)

def box19941_22_gram180 : Tree 12 := .close 40 0xb184b174817487b3b783b1535362b352b47184718741b480321074ba71ba84b9b4a7a1b4b974b483b073b2532153536265718471874074bab4a7637570848173754184b074ba87b381b343b1b731b031
private theorem box19941_22_gram180_checked : box19941_22_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram179_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram180_run (by decide +kernel)

private theorem box19941_22_gram181_run : box19941_22_gram179_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram179_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram179_right

private def box19941_22_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram179_right 0 0 4 11 (162401289652454) false).map Grid.toRows)
private def box19941_22_gram181_left : Option (Grid 12) := box19941_22_gram181_leftRows.map Grid.ofRows
private theorem box19941_22_gram181_left_eq : splitChild? row19941Orientation.signs box19941_22_gram179_right 0 0 4 11 (162401289652454) false = box19941_22_gram181_left := by decide +kernel

private def box19941_22_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram179_right 0 0 4 11 (162401289652454) true).map Grid.toRows)
private def box19941_22_gram181_right : Option (Grid 12) := box19941_22_gram181_rightRows.map Grid.ofRows
private theorem box19941_22_gram181_right_eq : splitChild? row19941Orientation.signs box19941_22_gram179_right 0 0 4 11 (162401289652454) true = box19941_22_gram181_right := by decide +kernel

private def box19941_22_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram181_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_22_gram182_run0 : Option (Grid 12) := box19941_22_gram182_run0Rows.map Grid.ofRows
private theorem box19941_22_gram182_run0_eq : (box19941_22_gram181_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_22_gram182_run0 := by decide +kernel

private theorem box19941_22_gram182_run : box19941_22_gram181_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_22_gram182_run0 :=
  box19941_22_gram182_run0_eq

private def box19941_22_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram182_run0 0 0 3 11 (-139583736444562) false).map Grid.toRows)
private def box19941_22_gram182_left : Option (Grid 12) := box19941_22_gram182_leftRows.map Grid.ofRows
private theorem box19941_22_gram182_left_eq : splitChild? row19941Orientation.signs box19941_22_gram182_run0 0 0 3 11 (-139583736444562) false = box19941_22_gram182_left := by decide +kernel

private def box19941_22_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram182_run0 0 0 3 11 (-139583736444562) true).map Grid.toRows)
private def box19941_22_gram182_right : Option (Grid 12) := box19941_22_gram182_rightRows.map Grid.ofRows
private theorem box19941_22_gram182_right_eq : splitChild? row19941Orientation.signs box19941_22_gram182_run0 0 0 3 11 (-139583736444562) true = box19941_22_gram182_right := by decide +kernel

private def box19941_22_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram182_left.bind (run row19941Orientation.signs 7 0xb17474b1b471b74174ba71bab731))).map Grid.toRows)
private def box19941_22_gram183_run0 : Option (Grid 12) := box19941_22_gram183_run0Rows.map Grid.ofRows
private theorem box19941_22_gram183_run0_eq : (box19941_22_gram182_left.bind (run row19941Orientation.signs 7 0xb17474b1b471b74174ba71bab731)) = box19941_22_gram183_run0 := by decide +kernel

private theorem box19941_22_gram183_run : box19941_22_gram182_left.bind (run row19941Orientation.signs 7 0xb17474b1b471b74174ba71bab731) = box19941_22_gram183_run0 :=
  box19941_22_gram183_run0_eq

def box19941_22_gram183 : Tree 12 := .close 7 0xb17474b1b471b74174ba71bab731
private theorem box19941_22_gram183_checked : box19941_22_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram182_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram183_run (by decide +kernel)

private theorem box19941_22_gram184_run : box19941_22_gram182_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram182_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram182_right

private def box19941_22_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram182_right 0 0 1 11 (48313523612990) false).map Grid.toRows)
private def box19941_22_gram184_left : Option (Grid 12) := box19941_22_gram184_leftRows.map Grid.ofRows
private theorem box19941_22_gram184_left_eq : splitChild? row19941Orientation.signs box19941_22_gram182_right 0 0 1 11 (48313523612990) false = box19941_22_gram184_left := by decide +kernel

private def box19941_22_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram182_right 0 0 1 11 (48313523612990) true).map Grid.toRows)
private def box19941_22_gram184_right : Option (Grid 12) := box19941_22_gram184_rightRows.map Grid.ofRows
private theorem box19941_22_gram184_right_eq : splitChild? row19941Orientation.signs box19941_22_gram182_right 0 0 1 11 (48313523612990) true = box19941_22_gram184_right := by decide +kernel

private def box19941_22_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram184_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_22_gram185_run0 : Option (Grid 12) := box19941_22_gram185_run0Rows.map Grid.ofRows
private theorem box19941_22_gram185_run0_eq : (box19941_22_gram184_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_22_gram185_run0 := by decide +kernel

private theorem box19941_22_gram185_run : box19941_22_gram184_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_22_gram185_run0 :=
  box19941_22_gram185_run0_eq

private def box19941_22_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram185_run0 0 0 4 11 (139583736444561) false).map Grid.toRows)
private def box19941_22_gram185_left : Option (Grid 12) := box19941_22_gram185_leftRows.map Grid.ofRows
private theorem box19941_22_gram185_left_eq : splitChild? row19941Orientation.signs box19941_22_gram185_run0 0 0 4 11 (139583736444561) false = box19941_22_gram185_left := by decide +kernel

private def box19941_22_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram185_run0 0 0 4 11 (139583736444561) true).map Grid.toRows)
private def box19941_22_gram185_right : Option (Grid 12) := box19941_22_gram185_rightRows.map Grid.ofRows
private theorem box19941_22_gram185_right_eq : splitChild? row19941Orientation.signs box19941_22_gram185_run0 0 0 4 11 (139583736444561) true = box19941_22_gram185_right := by decide +kernel

private def box19941_22_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram185_left.bind (run row19941Orientation.signs 8 0x754154b774b575b471b475b3b7a1a1b4))).map Grid.toRows)
private def box19941_22_gram186_run0 : Option (Grid 12) := box19941_22_gram186_run0Rows.map Grid.ofRows
private theorem box19941_22_gram186_run0_eq : (box19941_22_gram185_left.bind (run row19941Orientation.signs 8 0x754154b774b575b471b475b3b7a1a1b4)) = box19941_22_gram186_run0 := by decide +kernel

private theorem box19941_22_gram186_run : box19941_22_gram185_left.bind (run row19941Orientation.signs 8 0x754154b774b575b471b475b3b7a1a1b4) = box19941_22_gram186_run0 :=
  box19941_22_gram186_run0_eq

def box19941_22_gram186 : Tree 12 := .close 8 0x754154b774b575b471b475b3b7a1a1b4
private theorem box19941_22_gram186_checked : box19941_22_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram185_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram186_run (by decide +kernel)

private def box19941_22_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram185_right.bind (run row19941Orientation.signs 6 0xb754b7a1754174baa1b454b1))).map Grid.toRows)
private def box19941_22_gram187_run0 : Option (Grid 12) := box19941_22_gram187_run0Rows.map Grid.ofRows
private theorem box19941_22_gram187_run0_eq : (box19941_22_gram185_right.bind (run row19941Orientation.signs 6 0xb754b7a1754174baa1b454b1)) = box19941_22_gram187_run0 := by decide +kernel

private theorem box19941_22_gram187_run : box19941_22_gram185_right.bind (run row19941Orientation.signs 6 0xb754b7a1754174baa1b454b1) = box19941_22_gram187_run0 :=
  box19941_22_gram187_run0_eq

def box19941_22_gram187 : Tree 12 := .close 6 0xb754b7a1754174baa1b454b1
private theorem box19941_22_gram187_checked : box19941_22_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram185_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram187_run (by decide +kernel)

def box19941_22_gram185 : Tree 12 := .split 2 0x74bab731 4 11 (139583736444561) box19941_22_gram186 box19941_22_gram187
private theorem box19941_22_gram185_checked : box19941_22_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram184_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram185_run box19941_22_gram185_left_eq box19941_22_gram185_right_eq box19941_22_gram186_checked box19941_22_gram187_checked

private def box19941_22_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram184_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_22_gram188_run0 : Option (Grid 12) := box19941_22_gram188_run0Rows.map Grid.ofRows
private theorem box19941_22_gram188_run0_eq : (box19941_22_gram184_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731)) = box19941_22_gram188_run0 := by decide +kernel

private theorem box19941_22_gram188_run : box19941_22_gram184_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731) = box19941_22_gram188_run0 :=
  box19941_22_gram188_run0_eq

def box19941_22_gram188 : Tree 12 := .close 8 0x74b1b7a1b471b74174ba71baa1b4b731
private theorem box19941_22_gram188_checked : box19941_22_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram184_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram188_run (by decide +kernel)

def box19941_22_gram184 : Tree 12 := .split 0 0x0 1 11 (48313523612990) box19941_22_gram185 box19941_22_gram188
private theorem box19941_22_gram184_checked : box19941_22_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram182_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram184_run box19941_22_gram184_left_eq box19941_22_gram184_right_eq box19941_22_gram185_checked box19941_22_gram188_checked

def box19941_22_gram182 : Tree 12 := .split 1 0xa1b4 3 11 (-139583736444562) box19941_22_gram183 box19941_22_gram184
private theorem box19941_22_gram182_checked : box19941_22_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram181_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram182_run box19941_22_gram182_left_eq box19941_22_gram182_right_eq box19941_22_gram183_checked box19941_22_gram184_checked

private def box19941_22_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram181_right.bind (run row19941Orientation.signs 18 0x5362653263516120321021535362213032102153536263756571754174ba54b1b731b1a4))).map Grid.toRows)
private def box19941_22_gram189_run0 : Option (Grid 12) := box19941_22_gram189_run0Rows.map Grid.ofRows
private theorem box19941_22_gram189_run0_eq : (box19941_22_gram181_right.bind (run row19941Orientation.signs 18 0x5362653263516120321021535362213032102153536263756571754174ba54b1b731b1a4)) = box19941_22_gram189_run0 := by decide +kernel

private theorem box19941_22_gram189_run : box19941_22_gram181_right.bind (run row19941Orientation.signs 18 0x5362653263516120321021535362213032102153536263756571754174ba54b1b731b1a4) = box19941_22_gram189_run0 :=
  box19941_22_gram189_run0_eq

def box19941_22_gram189 : Tree 12 := .close 18 0x5362653263516120321021535362213032102153536263756571754174ba54b1b731b1a4
private theorem box19941_22_gram189_checked : box19941_22_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram181_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram189_run (by decide +kernel)

def box19941_22_gram181 : Tree 12 := .split 0 0x0 4 11 (162401289652454) box19941_22_gram182 box19941_22_gram189
private theorem box19941_22_gram181_checked : box19941_22_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram179_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram181_run box19941_22_gram181_left_eq box19941_22_gram181_right_eq box19941_22_gram182_checked box19941_22_gram189_checked

def box19941_22_gram179 : Tree 12 := .split 2 0x54b1b051 3 11 (-162401289652455) box19941_22_gram180 box19941_22_gram181
private theorem box19941_22_gram179_checked : box19941_22_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram178_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram179_run box19941_22_gram179_left_eq box19941_22_gram179_right_eq box19941_22_gram180_checked box19941_22_gram181_checked

private def box19941_22_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram178_right.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_22_gram190_run0 : Option (Grid 12) := box19941_22_gram190_run0Rows.map Grid.ofRows
private theorem box19941_22_gram190_run0_eq : (box19941_22_gram178_right.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_22_gram190_run0 := by decide +kernel

private theorem box19941_22_gram190_run : box19941_22_gram178_right.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_22_gram190_run0 :=
  box19941_22_gram190_run0_eq

private def box19941_22_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram190_run0 0 0 4 11 (162401289652454) false).map Grid.toRows)
private def box19941_22_gram190_left : Option (Grid 12) := box19941_22_gram190_leftRows.map Grid.ofRows
private theorem box19941_22_gram190_left_eq : splitChild? row19941Orientation.signs box19941_22_gram190_run0 0 0 4 11 (162401289652454) false = box19941_22_gram190_left := by decide +kernel

private def box19941_22_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram190_run0 0 0 4 11 (162401289652454) true).map Grid.toRows)
private def box19941_22_gram190_right : Option (Grid 12) := box19941_22_gram190_rightRows.map Grid.ofRows
private theorem box19941_22_gram190_right_eq : splitChild? row19941Orientation.signs box19941_22_gram190_run0 0 0 4 11 (162401289652454) true = box19941_22_gram190_right := by decide +kernel

private def box19941_22_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram190_left.bind (run row19941Orientation.signs 32 0x729197619261726121306120321061b960b9b6a72196b974917490749062a6b1608192719761b051b74174ba86b961b9b6a78194b974a67464b1b691b741903184b9b6a76194b974a674b174917464a797b4a1b4b7a4b74174bab74174ba))).map Grid.toRows)
private def box19941_22_gram191_run0 : Option (Grid 12) := box19941_22_gram191_run0Rows.map Grid.ofRows
private theorem box19941_22_gram191_run0_eq : (box19941_22_gram190_left.bind (run row19941Orientation.signs 32 0x729197619261726121306120321061b960b9b6a72196b974917490749062a6b1608192719761b051b74174ba86b961b9b6a78194b974a67464b1b691b741903184b9b6a76194b974a674b174917464a797b4a1b4b7a4b74174bab74174ba)) = box19941_22_gram191_run0 := by decide +kernel

private def box19941_22_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram191_run0.bind (run row19941Orientation.signs 15 0x729197619261726121306120321061b960b9b6a72196b974917490749062))).map Grid.toRows)
private def box19941_22_gram191_run32 : Option (Grid 12) := box19941_22_gram191_run32Rows.map Grid.ofRows
private theorem box19941_22_gram191_run32_eq : (box19941_22_gram191_run0.bind (run row19941Orientation.signs 15 0x729197619261726121306120321061b960b9b6a72196b974917490749062)) = box19941_22_gram191_run32 := by decide +kernel

private theorem box19941_22_gram191_run : box19941_22_gram190_left.bind (run row19941Orientation.signs 47 0x729197619261726121306120321061b960b9b6a72196b974917490749062a6b1608192719761b051b74174ba86b961b9b6a78194b974a67464b1b691b741903184b9b6a76194b974a674b174917464a797b4a1b4b7a4b74174bab74174ba) = box19941_22_gram191_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x729197619261726121306120321061b960b9b6a72196b974917490749062a6b1608192719761b051b74174ba86b961b9b6a78194b974a67464b1b691b741903184b9b6a76194b974a674b174917464a797b4a1b4b7a4b74174bab74174ba box19941_22_gram191_run0_eq (box19941_22_gram191_run32_eq)

def box19941_22_gram191 : Tree 12 := .close 47 0x729197619261726121306120321061b960b9b6a72196b974917490749062a6b1608192719761b051b74174ba86b961b9b6a78194b974a67464b1b691b741903184b9b6a76194b974a674b174917464a797b4a1b4b7a4b74174bab74174ba
private theorem box19941_22_gram191_checked : box19941_22_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram190_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram191_run (by decide +kernel)

private def box19941_22_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram190_right.bind (run row19941Orientation.signs 6 0x74ba74b9b49797b4b794b974))).map Grid.toRows)
private def box19941_22_gram192_run0 : Option (Grid 12) := box19941_22_gram192_run0Rows.map Grid.ofRows
private theorem box19941_22_gram192_run0_eq : (box19941_22_gram190_right.bind (run row19941Orientation.signs 6 0x74ba74b9b49797b4b794b974)) = box19941_22_gram192_run0 := by decide +kernel

private theorem box19941_22_gram192_run : box19941_22_gram190_right.bind (run row19941Orientation.signs 6 0x74ba74b9b49797b4b794b974) = box19941_22_gram192_run0 :=
  box19941_22_gram192_run0_eq

def box19941_22_gram192 : Tree 12 := .close 6 0x74ba74b9b49797b4b794b974
private theorem box19941_22_gram192_checked : box19941_22_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram190_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram192_run (by decide +kernel)

def box19941_22_gram190 : Tree 12 := .split 2 0x74bab731 4 11 (162401289652454) box19941_22_gram191 box19941_22_gram192
private theorem box19941_22_gram190_checked : box19941_22_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram178_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram190_run box19941_22_gram190_left_eq box19941_22_gram190_right_eq box19941_22_gram191_checked box19941_22_gram192_checked

def box19941_22_gram178 : Tree 12 := .split 0 0x0 1 11 (71131076820883) box19941_22_gram179 box19941_22_gram190
theorem box19941_22_gram178_checked : box19941_22_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram178_run box19941_22_gram178_left_eq box19941_22_gram178_right_eq box19941_22_gram179_checked box19941_22_gram190_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
