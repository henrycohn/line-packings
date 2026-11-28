module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box12.Bounds

/-! # Gram checks for row 29713 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29713_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1))).map Grid.toRows)
private def box29713_12_gram32_run0 : Option (Grid 12) := box29713_12_gram32_run0Rows.map Grid.ofRows
private theorem box29713_12_gram32_run0_eq : (box29713_12_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1)) = box29713_12_gram32_run0 := by decide +kernel

private theorem box29713_12_gram32_run : box29713_12_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1) = box29713_12_gram32_run0 :=
  box29713_12_gram32_run0_eq

private def box29713_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram32_run0 0 0 5 10 (-72104491414942) false).map Grid.toRows)
private def box29713_12_gram32_left : Option (Grid 12) := box29713_12_gram32_leftRows.map Grid.ofRows
private theorem box29713_12_gram32_left_eq : splitChild? row29713Orientation.signs box29713_12_gram32_run0 0 0 5 10 (-72104491414942) false = box29713_12_gram32_left := by decide +kernel

private def box29713_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram32_run0 0 0 5 10 (-72104491414942) true).map Grid.toRows)
private def box29713_12_gram32_right : Option (Grid 12) := box29713_12_gram32_rightRows.map Grid.ofRows
private theorem box29713_12_gram32_right_eq : splitChild? row29713Orientation.signs box29713_12_gram32_run0 0 0 5 10 (-72104491414942) true = box29713_12_gram32_right := by decide +kernel

private def box29713_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram32_left.bind (run row29713Orientation.signs 4 0x872171a591a3a153))).map Grid.toRows)
private def box29713_12_gram33_run0 : Option (Grid 12) := box29713_12_gram33_run0Rows.map Grid.ofRows
private theorem box29713_12_gram33_run0_eq : (box29713_12_gram32_left.bind (run row29713Orientation.signs 4 0x872171a591a3a153)) = box29713_12_gram33_run0 := by decide +kernel

private theorem box29713_12_gram33_run : box29713_12_gram32_left.bind (run row29713Orientation.signs 4 0x872171a591a3a153) = box29713_12_gram33_run0 :=
  box29713_12_gram33_run0_eq

private def box29713_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram33_run0 0 0 1 10 (142612087938956) false).map Grid.toRows)
private def box29713_12_gram33_left : Option (Grid 12) := box29713_12_gram33_leftRows.map Grid.ofRows
private theorem box29713_12_gram33_left_eq : splitChild? row29713Orientation.signs box29713_12_gram33_run0 0 0 1 10 (142612087938956) false = box29713_12_gram33_left := by decide +kernel

private def box29713_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram33_run0 0 0 1 10 (142612087938956) true).map Grid.toRows)
private def box29713_12_gram33_right : Option (Grid 12) := box29713_12_gram33_rightRows.map Grid.ofRows
private theorem box29713_12_gram33_right_eq : splitChild? row29713Orientation.signs box29713_12_gram33_run0 0 0 1 10 (142612087938956) true = box29713_12_gram33_right := by decide +kernel

private theorem box29713_12_gram34_run : box29713_12_gram33_left.bind (run row29713Orientation.signs 0 0x0) = box29713_12_gram33_left :=
  run_from_zero row29713Orientation.signs 0 box29713_12_gram33_left

private def box29713_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram33_left 0 0 5 10 (-85584827705605) false).map Grid.toRows)
private def box29713_12_gram34_left : Option (Grid 12) := box29713_12_gram34_leftRows.map Grid.ofRows
private theorem box29713_12_gram34_left_eq : splitChild? row29713Orientation.signs box29713_12_gram33_left 0 0 5 10 (-85584827705605) false = box29713_12_gram34_left := by decide +kernel

private def box29713_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram33_left 0 0 5 10 (-85584827705605) true).map Grid.toRows)
private def box29713_12_gram34_right : Option (Grid 12) := box29713_12_gram34_rightRows.map Grid.ofRows
private theorem box29713_12_gram34_right_eq : splitChild? row29713Orientation.signs box29713_12_gram33_left 0 0 5 10 (-85584827705605) true = box29713_12_gram34_right := by decide +kernel

private def box29713_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram34_left.bind (run row29713Orientation.signs 1 0x41a5))).map Grid.toRows)
private def box29713_12_gram35_run0 : Option (Grid 12) := box29713_12_gram35_run0Rows.map Grid.ofRows
private theorem box29713_12_gram35_run0_eq : (box29713_12_gram34_left.bind (run row29713Orientation.signs 1 0x41a5)) = box29713_12_gram35_run0 := by decide +kernel

private theorem box29713_12_gram35_run : box29713_12_gram34_left.bind (run row29713Orientation.signs 1 0x41a5) = box29713_12_gram35_run0 :=
  box29713_12_gram35_run0_eq

def box29713_12_gram35 : Tree 12 := .close 1 0x41a5
private theorem box29713_12_gram35_checked : box29713_12_gram35.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box29713_12_gram35_run (by decide +kernel)

private def box29713_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram34_right.bind (run row29713Orientation.signs 8 0x64b5b461b36596b1b6a5b4a573a561a5))).map Grid.toRows)
private def box29713_12_gram36_run0 : Option (Grid 12) := box29713_12_gram36_run0Rows.map Grid.ofRows
private theorem box29713_12_gram36_run0_eq : (box29713_12_gram34_right.bind (run row29713Orientation.signs 8 0x64b5b461b36596b1b6a5b4a573a561a5)) = box29713_12_gram36_run0 := by decide +kernel

private theorem box29713_12_gram36_run : box29713_12_gram34_right.bind (run row29713Orientation.signs 8 0x64b5b461b36596b1b6a5b4a573a561a5) = box29713_12_gram36_run0 :=
  box29713_12_gram36_run0_eq

private def box29713_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram36_run0 0 0 1 10 (129181650261031) false).map Grid.toRows)
private def box29713_12_gram36_left : Option (Grid 12) := box29713_12_gram36_leftRows.map Grid.ofRows
private theorem box29713_12_gram36_left_eq : splitChild? row29713Orientation.signs box29713_12_gram36_run0 0 0 1 10 (129181650261031) false = box29713_12_gram36_left := by decide +kernel

private def box29713_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram36_run0 0 0 1 10 (129181650261031) true).map Grid.toRows)
private def box29713_12_gram36_right : Option (Grid 12) := box29713_12_gram36_rightRows.map Grid.ofRows
private theorem box29713_12_gram36_right_eq : splitChild? row29713Orientation.signs box29713_12_gram36_run0 0 0 1 10 (129181650261031) true = box29713_12_gram36_right := by decide +kernel

private def box29713_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram36_left.bind (run row29713Orientation.signs 16 0x85b4a87443a1a47073a1b891b861405176a071a0604343a150a140a1a451a031))).map Grid.toRows)
private def box29713_12_gram37_run0 : Option (Grid 12) := box29713_12_gram37_run0Rows.map Grid.ofRows
private theorem box29713_12_gram37_run0_eq : (box29713_12_gram36_left.bind (run row29713Orientation.signs 16 0x85b4a87443a1a47073a1b891b861405176a071a0604343a150a140a1a451a031)) = box29713_12_gram37_run0 := by decide +kernel

private theorem box29713_12_gram37_run : box29713_12_gram36_left.bind (run row29713Orientation.signs 16 0x85b4a87443a1a47073a1b891b861405176a071a0604343a150a140a1a451a031) = box29713_12_gram37_run0 :=
  box29713_12_gram37_run0_eq

private def box29713_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram37_run0 0 0 5 10 (-78844659560274) false).map Grid.toRows)
private def box29713_12_gram37_left : Option (Grid 12) := box29713_12_gram37_leftRows.map Grid.ofRows
private theorem box29713_12_gram37_left_eq : splitChild? row29713Orientation.signs box29713_12_gram37_run0 0 0 5 10 (-78844659560274) false = box29713_12_gram37_left := by decide +kernel

private def box29713_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram37_run0 0 0 5 10 (-78844659560274) true).map Grid.toRows)
private def box29713_12_gram37_right : Option (Grid 12) := box29713_12_gram37_rightRows.map Grid.ofRows
private theorem box29713_12_gram37_right_eq : splitChild? row29713Orientation.signs box29713_12_gram37_run0 0 0 5 10 (-78844659560274) true = box29713_12_gram37_right := by decide +kernel

private def box29713_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram37_left.bind (run row29713Orientation.signs 22 0x439894b69486968483649463867296b187a19681a83163ba83b964b5b6a576a5b4a5b3a561a543a1a45175a0))).map Grid.toRows)
private def box29713_12_gram38_run0 : Option (Grid 12) := box29713_12_gram38_run0Rows.map Grid.ofRows
private theorem box29713_12_gram38_run0_eq : (box29713_12_gram37_left.bind (run row29713Orientation.signs 22 0x439894b69486968483649463867296b187a19681a83163ba83b964b5b6a576a5b4a5b3a561a543a1a45175a0)) = box29713_12_gram38_run0 := by decide +kernel

private theorem box29713_12_gram38_run : box29713_12_gram37_left.bind (run row29713Orientation.signs 22 0x439894b69486968483649463867296b187a19681a83163ba83b964b5b6a576a5b4a5b3a561a543a1a45175a0) = box29713_12_gram38_run0 :=
  box29713_12_gram38_run0_eq

def box29713_12_gram38 : Tree 12 := .close 22 0x439894b69486968483649463867296b187a19681a83163ba83b964b5b6a576a5b4a5b3a561a543a1a45175a0
private theorem box29713_12_gram38_checked : box29713_12_gram38.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box29713_12_gram38_run (by decide +kernel)

private def box29713_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram37_right.bind (run row29713Orientation.signs 30 0x63b9b398b3a59681b861534163bab398b8a6438664b58174a864836487538543867296b187a19681b461a83163ba83b964b5b6a576a5b4a5b3a561a5))).map Grid.toRows)
private def box29713_12_gram39_run0 : Option (Grid 12) := box29713_12_gram39_run0Rows.map Grid.ofRows
private theorem box29713_12_gram39_run0_eq : (box29713_12_gram37_right.bind (run row29713Orientation.signs 30 0x63b9b398b3a59681b861534163bab398b8a6438664b58174a864836487538543867296b187a19681b461a83163ba83b964b5b6a576a5b4a5b3a561a5)) = box29713_12_gram39_run0 := by decide +kernel

private theorem box29713_12_gram39_run : box29713_12_gram37_right.bind (run row29713Orientation.signs 30 0x63b9b398b3a59681b861534163bab398b8a6438664b58174a864836487538543867296b187a19681b461a83163ba83b964b5b6a576a5b4a5b3a561a5) = box29713_12_gram39_run0 :=
  box29713_12_gram39_run0_eq

def box29713_12_gram39 : Tree 12 := .close 30 0x63b9b398b3a59681b861534163bab398b8a6438664b58174a864836487538543867296b187a19681b461a83163ba83b964b5b6a576a5b4a5b3a561a5
private theorem box29713_12_gram39_checked : box29713_12_gram39.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box29713_12_gram39_run (by decide +kernel)

def box29713_12_gram37 : Tree 12 := .split 16 0x85b4a87443a1a47073a1b891b861405176a071a0604343a150a140a1a451a031 5 10 (-78844659560274) box29713_12_gram38 box29713_12_gram39
private theorem box29713_12_gram37_checked : box29713_12_gram37.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box29713_12_gram37_run box29713_12_gram37_left_eq box29713_12_gram37_right_eq box29713_12_gram38_checked box29713_12_gram39_checked

private def box29713_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram36_right.bind (run row29713Orientation.signs 1 0x41a5))).map Grid.toRows)
private def box29713_12_gram40_run0 : Option (Grid 12) := box29713_12_gram40_run0Rows.map Grid.ofRows
private theorem box29713_12_gram40_run0_eq : (box29713_12_gram36_right.bind (run row29713Orientation.signs 1 0x41a5)) = box29713_12_gram40_run0 := by decide +kernel

private theorem box29713_12_gram40_run : box29713_12_gram36_right.bind (run row29713Orientation.signs 1 0x41a5) = box29713_12_gram40_run0 :=
  box29713_12_gram40_run0_eq

def box29713_12_gram40 : Tree 12 := .close 1 0x41a5
private theorem box29713_12_gram40_checked : box29713_12_gram40.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box29713_12_gram40_run (by decide +kernel)

def box29713_12_gram36 : Tree 12 := .split 8 0x64b5b461b36596b1b6a5b4a573a561a5 1 10 (129181650261031) box29713_12_gram37 box29713_12_gram40
private theorem box29713_12_gram36_checked : box29713_12_gram36.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box29713_12_gram36_run box29713_12_gram36_left_eq box29713_12_gram36_right_eq box29713_12_gram37_checked box29713_12_gram40_checked

def box29713_12_gram34 : Tree 12 := .split 0 0x0 5 10 (-85584827705605) box29713_12_gram35 box29713_12_gram36
private theorem box29713_12_gram34_checked : box29713_12_gram34.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box29713_12_gram34_run box29713_12_gram34_left_eq box29713_12_gram34_right_eq box29713_12_gram35_checked box29713_12_gram36_checked

private def box29713_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram33_right.bind (run row29713Orientation.signs 1 0xa051))).map Grid.toRows)
private def box29713_12_gram41_run0 : Option (Grid 12) := box29713_12_gram41_run0Rows.map Grid.ofRows
private theorem box29713_12_gram41_run0_eq : (box29713_12_gram33_right.bind (run row29713Orientation.signs 1 0xa051)) = box29713_12_gram41_run0 := by decide +kernel

private theorem box29713_12_gram41_run : box29713_12_gram33_right.bind (run row29713Orientation.signs 1 0xa051) = box29713_12_gram41_run0 :=
  box29713_12_gram41_run0_eq

def box29713_12_gram41 : Tree 12 := .close 1 0xa051
private theorem box29713_12_gram41_checked : box29713_12_gram41.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box29713_12_gram41_run (by decide +kernel)

def box29713_12_gram33 : Tree 12 := .split 4 0x872171a591a3a153 1 10 (142612087938956) box29713_12_gram34 box29713_12_gram41
private theorem box29713_12_gram33_checked : box29713_12_gram33.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box29713_12_gram33_run box29713_12_gram33_left_eq box29713_12_gram33_right_eq box29713_12_gram34_checked box29713_12_gram41_checked

private def box29713_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram32_right.bind (run row29713Orientation.signs 32 0x51848154856381638672534163ba83b9438664b576a5b4a5b3a561a5875385438672b861b461436183b9a5b6b6a576a561a587638563b86163ba83b9a5b6b6a576a5b3a573a561a5b365b861a5b676b5b6a561a5a5b6b6a5))).map Grid.toRows)
private def box29713_12_gram42_run0 : Option (Grid 12) := box29713_12_gram42_run0Rows.map Grid.ofRows
private theorem box29713_12_gram42_run0_eq : (box29713_12_gram32_right.bind (run row29713Orientation.signs 32 0x51848154856381638672534163ba83b9438664b576a5b4a5b3a561a5875385438672b861b461436183b9a5b6b6a576a561a587638563b86163ba83b9a5b6b6a576a5b3a573a561a5b365b861a5b676b5b6a561a5a5b6b6a5)) = box29713_12_gram42_run0 := by decide +kernel

private def box29713_12_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram42_run0.bind (run row29713Orientation.signs 12 0x51848154856381638672534163ba83b9438664b576a5b4a5))).map Grid.toRows)
private def box29713_12_gram42_run32 : Option (Grid 12) := box29713_12_gram42_run32Rows.map Grid.ofRows
private theorem box29713_12_gram42_run32_eq : (box29713_12_gram42_run0.bind (run row29713Orientation.signs 12 0x51848154856381638672534163ba83b9438664b576a5b4a5)) = box29713_12_gram42_run32 := by decide +kernel

private theorem box29713_12_gram42_run : box29713_12_gram32_right.bind (run row29713Orientation.signs 44 0x51848154856381638672534163ba83b9438664b576a5b4a5b3a561a5875385438672b861b461436183b9a5b6b6a576a561a587638563b86163ba83b9a5b6b6a576a5b3a573a561a5b365b861a5b676b5b6a561a5a5b6b6a5) = box29713_12_gram42_run32 :=
  run_from_eq row29713Orientation.signs 32 12 0x51848154856381638672534163ba83b9438664b576a5b4a5b3a561a5875385438672b861b461436183b9a5b6b6a576a561a587638563b86163ba83b9a5b6b6a576a5b3a573a561a5b365b861a5b676b5b6a561a5a5b6b6a5 box29713_12_gram42_run0_eq (box29713_12_gram42_run32_eq)

def box29713_12_gram42 : Tree 12 := .close 44 0x51848154856381638672534163ba83b9438664b576a5b4a5b3a561a5875385438672b861b461436183b9a5b6b6a576a561a587638563b86163ba83b9a5b6b6a576a5b3a573a561a5b365b861a5b676b5b6a561a5a5b6b6a5
private theorem box29713_12_gram42_checked : box29713_12_gram42.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box29713_12_gram42_run (by decide +kernel)

def box29713_12_gram32 : Tree 12 := .split 1 0xa9b1 5 10 (-72104491414942) box29713_12_gram33 box29713_12_gram42
theorem box29713_12_gram32_checked : box29713_12_gram32.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box29713_12_gram32_run box29713_12_gram32_left_eq box29713_12_gram32_right_eq box29713_12_gram33_checked box29713_12_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
