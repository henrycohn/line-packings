module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

/-! # Gram checks for row 8141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8141_15_gram187_run : box8141_15_gram93_right.bind (run row8141Orientation.signs 0 0x0) = box8141_15_gram93_right :=
  run_from_zero row8141Orientation.signs 0 box8141_15_gram93_right

private def box8141_15_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram93_right 0 0 1 9 (181882857344653) false).map Grid.toRows)
private def box8141_15_gram187_left : Option (Grid 12) := box8141_15_gram187_leftRows.map Grid.ofRows
private theorem box8141_15_gram187_left_eq : splitChild? row8141Orientation.signs box8141_15_gram93_right 0 0 1 9 (181882857344653) false = box8141_15_gram187_left := by decide +kernel

private def box8141_15_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram93_right 0 0 1 9 (181882857344653) true).map Grid.toRows)
private def box8141_15_gram187_right : Option (Grid 12) := box8141_15_gram187_rightRows.map Grid.ofRows
private theorem box8141_15_gram187_right_eq : splitChild? row8141Orientation.signs box8141_15_gram93_right 0 0 1 9 (181882857344653) true = box8141_15_gram187_right := by decide +kernel

private def box8141_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram187_left.bind (run row8141Orientation.signs 1 0x5194))).map Grid.toRows)
private def box8141_15_gram188_run0 : Option (Grid 12) := box8141_15_gram188_run0Rows.map Grid.ofRows
private theorem box8141_15_gram188_run0_eq : (box8141_15_gram187_left.bind (run row8141Orientation.signs 1 0x5194)) = box8141_15_gram188_run0 := by decide +kernel

private theorem box8141_15_gram188_run : box8141_15_gram187_left.bind (run row8141Orientation.signs 1 0x5194) = box8141_15_gram188_run0 :=
  box8141_15_gram188_run0_eq

private def box8141_15_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram188_run0 0 0 1 7 (40459626681888) false).map Grid.toRows)
private def box8141_15_gram188_left : Option (Grid 12) := box8141_15_gram188_leftRows.map Grid.ofRows
private theorem box8141_15_gram188_left_eq : splitChild? row8141Orientation.signs box8141_15_gram188_run0 0 0 1 7 (40459626681888) false = box8141_15_gram188_left := by decide +kernel

private def box8141_15_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram188_run0 0 0 1 7 (40459626681888) true).map Grid.toRows)
private def box8141_15_gram188_right : Option (Grid 12) := box8141_15_gram188_rightRows.map Grid.ofRows
private theorem box8141_15_gram188_right_eq : splitChild? row8141Orientation.signs box8141_15_gram188_run0 0 0 1 7 (40459626681888) true = box8141_15_gram188_right := by decide +kernel

private def box8141_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram188_left.bind (run row8141Orientation.signs 12 0x76b1a1b551b8b1948164b471b49696b7617476b1b1977491))).map Grid.toRows)
private def box8141_15_gram189_run0 : Option (Grid 12) := box8141_15_gram189_run0Rows.map Grid.ofRows
private theorem box8141_15_gram189_run0_eq : (box8141_15_gram188_left.bind (run row8141Orientation.signs 12 0x76b1a1b551b8b1948164b471b49696b7617476b1b1977491)) = box8141_15_gram189_run0 := by decide +kernel

private theorem box8141_15_gram189_run : box8141_15_gram188_left.bind (run row8141Orientation.signs 12 0x76b1a1b551b8b1948164b471b49696b7617476b1b1977491) = box8141_15_gram189_run0 :=
  box8141_15_gram189_run0_eq

private def box8141_15_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram189_run0 0 0 1 9 (172418330407209) false).map Grid.toRows)
private def box8141_15_gram189_left : Option (Grid 12) := box8141_15_gram189_leftRows.map Grid.ofRows
private theorem box8141_15_gram189_left_eq : splitChild? row8141Orientation.signs box8141_15_gram189_run0 0 0 1 9 (172418330407209) false = box8141_15_gram189_left := by decide +kernel

private def box8141_15_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram189_run0 0 0 1 9 (172418330407209) true).map Grid.toRows)
private def box8141_15_gram189_right : Option (Grid 12) := box8141_15_gram189_rightRows.map Grid.ofRows
private theorem box8141_15_gram189_right_eq : splitChild? row8141Orientation.signs box8141_15_gram189_run0 0 0 1 9 (172418330407209) true = box8141_15_gram189_right := by decide +kernel

private def box8141_15_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram189_left.bind (run row8141Orientation.signs 16 0x64a8a671a1b88197b194a1848764816476b1b4718197b19461748764b4917491))).map Grid.toRows)
private def box8141_15_gram190_run0 : Option (Grid 12) := box8141_15_gram190_run0Rows.map Grid.ofRows
private theorem box8141_15_gram190_run0_eq : (box8141_15_gram189_left.bind (run row8141Orientation.signs 16 0x64a8a671a1b88197b194a1848764816476b1b4718197b19461748764b4917491)) = box8141_15_gram190_run0 := by decide +kernel

private theorem box8141_15_gram190_run : box8141_15_gram189_left.bind (run row8141Orientation.signs 16 0x64a8a671a1b88197b194a1848764816476b1b4718197b19461748764b4917491) = box8141_15_gram190_run0 :=
  box8141_15_gram190_run0_eq

def box8141_15_gram190 : Tree 12 := .close 16 0x64a8a671a1b88197b194a1848764816476b1b4718197b19461748764b4917491
private theorem box8141_15_gram190_checked : box8141_15_gram190.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram189_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram190_run (by decide +kernel)

private def box8141_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram189_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_15_gram191_run0 : Option (Grid 12) := box8141_15_gram191_run0Rows.map Grid.ofRows
private theorem box8141_15_gram191_run0_eq : (box8141_15_gram189_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_15_gram191_run0 := by decide +kernel

private theorem box8141_15_gram191_run : box8141_15_gram189_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_15_gram191_run0 :=
  box8141_15_gram191_run0_eq

def box8141_15_gram191 : Tree 12 := .close 1 0x9031
private theorem box8141_15_gram191_checked : box8141_15_gram191.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram189_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram191_run (by decide +kernel)

def box8141_15_gram189 : Tree 12 := .split 12 0x76b1a1b551b8b1948164b471b49696b7617476b1b1977491 1 9 (172418330407209) box8141_15_gram190 box8141_15_gram191
private theorem box8141_15_gram189_checked : box8141_15_gram189.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram188_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram189_run box8141_15_gram189_left_eq box8141_15_gram189_right_eq box8141_15_gram190_checked box8141_15_gram191_checked

private def box8141_15_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram188_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_15_gram192_run0 : Option (Grid 12) := box8141_15_gram192_run0Rows.map Grid.ofRows
private theorem box8141_15_gram192_run0_eq : (box8141_15_gram188_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_15_gram192_run0 := by decide +kernel

private theorem box8141_15_gram192_run : box8141_15_gram188_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_15_gram192_run0 :=
  box8141_15_gram192_run0_eq

def box8141_15_gram192 : Tree 12 := .close 1 0x9071
private theorem box8141_15_gram192_checked : box8141_15_gram192.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram188_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram192_run (by decide +kernel)

def box8141_15_gram188 : Tree 12 := .split 1 0x5194 1 7 (40459626681888) box8141_15_gram189 box8141_15_gram192
private theorem box8141_15_gram188_checked : box8141_15_gram188.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram187_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram188_run box8141_15_gram188_left_eq box8141_15_gram188_right_eq box8141_15_gram189_checked box8141_15_gram192_checked

private def box8141_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram187_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_15_gram193_run0 : Option (Grid 12) := box8141_15_gram193_run0Rows.map Grid.ofRows
private theorem box8141_15_gram193_run0_eq : (box8141_15_gram187_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_15_gram193_run0 := by decide +kernel

private theorem box8141_15_gram193_run : box8141_15_gram187_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_15_gram193_run0 :=
  box8141_15_gram193_run0_eq

def box8141_15_gram193 : Tree 12 := .close 1 0x9031
private theorem box8141_15_gram193_checked : box8141_15_gram193.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram187_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram193_run (by decide +kernel)

def box8141_15_gram187 : Tree 12 := .split 0 0x0 1 9 (181882857344653) box8141_15_gram188 box8141_15_gram193
theorem box8141_15_gram187_checked : box8141_15_gram187.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram93_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram187_run box8141_15_gram187_left_eq box8141_15_gram187_right_eq box8141_15_gram188_checked box8141_15_gram193_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
