module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box03.Bounds

/-! # Gram checks for row 27928 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_3_gram32_run : box27928_3_gram0_right.bind (run row27928Orientation.signs 0 0x0) = box27928_3_gram0_right :=
  run_from_zero row27928Orientation.signs 0 box27928_3_gram0_right

private def box27928_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram0_right 0 0 1 6 (76029679927042) false).map Grid.toRows)
private def box27928_3_gram32_left : Option (Grid 12) := box27928_3_gram32_leftRows.map Grid.ofRows
private theorem box27928_3_gram32_left_eq : splitChild? row27928Orientation.signs box27928_3_gram0_right 0 0 1 6 (76029679927042) false = box27928_3_gram32_left := by decide +kernel

private def box27928_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram0_right 0 0 1 6 (76029679927042) true).map Grid.toRows)
private def box27928_3_gram32_right : Option (Grid 12) := box27928_3_gram32_rightRows.map Grid.ofRows
private theorem box27928_3_gram32_right_eq : splitChild? row27928Orientation.signs box27928_3_gram0_right 0 0 1 6 (76029679927042) true = box27928_3_gram32_right := by decide +kernel

private theorem box27928_3_gram33_run : box27928_3_gram32_left.bind (run row27928Orientation.signs 0 0x0) = box27928_3_gram32_left :=
  run_from_zero row27928Orientation.signs 0 box27928_3_gram32_left

private def box27928_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram32_left 0 0 1 9 (159321850168625) false).map Grid.toRows)
private def box27928_3_gram33_left : Option (Grid 12) := box27928_3_gram33_leftRows.map Grid.ofRows
private theorem box27928_3_gram33_left_eq : splitChild? row27928Orientation.signs box27928_3_gram32_left 0 0 1 9 (159321850168625) false = box27928_3_gram33_left := by decide +kernel

private def box27928_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram32_left 0 0 1 9 (159321850168625) true).map Grid.toRows)
private def box27928_3_gram33_right : Option (Grid 12) := box27928_3_gram33_rightRows.map Grid.ofRows
private theorem box27928_3_gram33_right_eq : splitChild? row27928Orientation.signs box27928_3_gram32_left 0 0 1 9 (159321850168625) true = box27928_3_gram33_right := by decide +kernel

private def box27928_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram33_left.bind (run row27928Orientation.signs 9 0x932132102193913232102193321032912190))).map Grid.toRows)
private def box27928_3_gram34_run0 : Option (Grid 12) := box27928_3_gram34_run0Rows.map Grid.ofRows
private theorem box27928_3_gram34_run0_eq : (box27928_3_gram33_left.bind (run row27928Orientation.signs 9 0x932132102193913232102193321032912190)) = box27928_3_gram34_run0 := by decide +kernel

private theorem box27928_3_gram34_run : box27928_3_gram33_left.bind (run row27928Orientation.signs 9 0x932132102193913232102193321032912190) = box27928_3_gram34_run0 :=
  box27928_3_gram34_run0_eq

def box27928_3_gram34 : Tree 12 := .close 9 0x932132102193913232102193321032912190
private theorem box27928_3_gram34_checked : box27928_3_gram34.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box27928_3_gram34_run (by decide +kernel)

private def box27928_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram33_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531))).map Grid.toRows)
private def box27928_3_gram35_run0 : Option (Grid 12) := box27928_3_gram35_run0Rows.map Grid.ofRows
private theorem box27928_3_gram35_run0_eq : (box27928_3_gram33_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531)) = box27928_3_gram35_run0 := by decide +kernel

private theorem box27928_3_gram35_run : box27928_3_gram33_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531) = box27928_3_gram35_run0 :=
  box27928_3_gram35_run0_eq

def box27928_3_gram35 : Tree 12 := .close 6 0x321032a62196a395a2959531
private theorem box27928_3_gram35_checked : box27928_3_gram35.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box27928_3_gram35_run (by decide +kernel)

def box27928_3_gram33 : Tree 12 := .split 0 0x0 1 9 (159321850168625) box27928_3_gram34 box27928_3_gram35
private theorem box27928_3_gram33_checked : box27928_3_gram33.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box27928_3_gram33_run box27928_3_gram33_left_eq box27928_3_gram33_right_eq box27928_3_gram34_checked box27928_3_gram35_checked

private def box27928_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram32_right.bind (run row27928Orientation.signs 2 0x31202196))).map Grid.toRows)
private def box27928_3_gram36_run0 : Option (Grid 12) := box27928_3_gram36_run0Rows.map Grid.ofRows
private theorem box27928_3_gram36_run0_eq : (box27928_3_gram32_right.bind (run row27928Orientation.signs 2 0x31202196)) = box27928_3_gram36_run0 := by decide +kernel

private theorem box27928_3_gram36_run : box27928_3_gram32_right.bind (run row27928Orientation.signs 2 0x31202196) = box27928_3_gram36_run0 :=
  box27928_3_gram36_run0_eq

def box27928_3_gram36 : Tree 12 := .close 2 0x31202196
private theorem box27928_3_gram36_checked : box27928_3_gram36.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box27928_3_gram36_run (by decide +kernel)

def box27928_3_gram32 : Tree 12 := .split 0 0x0 1 6 (76029679927042) box27928_3_gram33 box27928_3_gram36
theorem box27928_3_gram32_checked : box27928_3_gram32.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27928_3_gram32_run box27928_3_gram32_left_eq box27928_3_gram32_right_eq box27928_3_gram33_checked box27928_3_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
