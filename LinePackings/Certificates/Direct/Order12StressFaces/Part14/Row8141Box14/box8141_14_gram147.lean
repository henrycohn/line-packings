module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

/-! # Gram checks for row 8141 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8141_14_gram147_run : box8141_14_gram71_right.bind (run row8141Orientation.signs 0 0x0) = box8141_14_gram71_right :=
  run_from_zero row8141Orientation.signs 0 box8141_14_gram71_right

private def box8141_14_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram71_right 0 0 1 9 (182413314495646) false).map Grid.toRows)
private def box8141_14_gram147_left : Option (Grid 12) := box8141_14_gram147_leftRows.map Grid.ofRows
private theorem box8141_14_gram147_left_eq : splitChild? row8141Orientation.signs box8141_14_gram71_right 0 0 1 9 (182413314495646) false = box8141_14_gram147_left := by decide +kernel

private def box8141_14_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram71_right 0 0 1 9 (182413314495646) true).map Grid.toRows)
private def box8141_14_gram147_right : Option (Grid 12) := box8141_14_gram147_rightRows.map Grid.ofRows
private theorem box8141_14_gram147_right_eq : splitChild? row8141Orientation.signs box8141_14_gram71_right 0 0 1 9 (182413314495646) true = box8141_14_gram147_right := by decide +kernel

private theorem box8141_14_gram148_run : box8141_14_gram147_left.bind (run row8141Orientation.signs 0 0x0) = box8141_14_gram147_left :=
  run_from_zero row8141Orientation.signs 0 box8141_14_gram147_left

private def box8141_14_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram147_left 0 0 1 7 (45378664448418) false).map Grid.toRows)
private def box8141_14_gram148_left : Option (Grid 12) := box8141_14_gram148_leftRows.map Grid.ofRows
private theorem box8141_14_gram148_left_eq : splitChild? row8141Orientation.signs box8141_14_gram147_left 0 0 1 7 (45378664448418) false = box8141_14_gram148_left := by decide +kernel

private def box8141_14_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram147_left 0 0 1 7 (45378664448418) true).map Grid.toRows)
private def box8141_14_gram148_right : Option (Grid 12) := box8141_14_gram148_rightRows.map Grid.ofRows
private theorem box8141_14_gram148_right_eq : splitChild? row8141Orientation.signs box8141_14_gram147_left 0 0 1 7 (45378664448418) true = box8141_14_gram148_right := by decide +kernel

private def box8141_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram148_left.bind (run row8141Orientation.signs 3 0x96b776b1b197))).map Grid.toRows)
private def box8141_14_gram149_run0 : Option (Grid 12) := box8141_14_gram149_run0Rows.map Grid.ofRows
private theorem box8141_14_gram149_run0_eq : (box8141_14_gram148_left.bind (run row8141Orientation.signs 3 0x96b776b1b197)) = box8141_14_gram149_run0 := by decide +kernel

private theorem box8141_14_gram149_run : box8141_14_gram148_left.bind (run row8141Orientation.signs 3 0x96b776b1b197) = box8141_14_gram149_run0 :=
  box8141_14_gram149_run0_eq

private def box8141_14_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram149_run0 0 0 1 9 (172728948514026) false).map Grid.toRows)
private def box8141_14_gram149_left : Option (Grid 12) := box8141_14_gram149_leftRows.map Grid.ofRows
private theorem box8141_14_gram149_left_eq : splitChild? row8141Orientation.signs box8141_14_gram149_run0 0 0 1 9 (172728948514026) false = box8141_14_gram149_left := by decide +kernel

private def box8141_14_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram149_run0 0 0 1 9 (172728948514026) true).map Grid.toRows)
private def box8141_14_gram149_right : Option (Grid 12) := box8141_14_gram149_rightRows.map Grid.ofRows
private theorem box8141_14_gram149_right_eq : splitChild? row8141Orientation.signs box8141_14_gram149_run0 0 0 1 9 (172728948514026) true = box8141_14_gram149_right := by decide +kernel

private def box8141_14_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram149_left.bind (run row8141Orientation.signs 11 0xb194b471b194b49696b776b1b1945194b49696747491))).map Grid.toRows)
private def box8141_14_gram150_run0 : Option (Grid 12) := box8141_14_gram150_run0Rows.map Grid.ofRows
private theorem box8141_14_gram150_run0_eq : (box8141_14_gram149_left.bind (run row8141Orientation.signs 11 0xb194b471b194b49696b776b1b1945194b49696747491)) = box8141_14_gram150_run0 := by decide +kernel

private theorem box8141_14_gram150_run : box8141_14_gram149_left.bind (run row8141Orientation.signs 11 0xb194b471b194b49696b776b1b1945194b49696747491) = box8141_14_gram150_run0 :=
  box8141_14_gram150_run0_eq

private def box8141_14_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram150_run0 0 0 1 7 (37078513353564) false).map Grid.toRows)
private def box8141_14_gram150_left : Option (Grid 12) := box8141_14_gram150_leftRows.map Grid.ofRows
private theorem box8141_14_gram150_left_eq : splitChild? row8141Orientation.signs box8141_14_gram150_run0 0 0 1 7 (37078513353564) false = box8141_14_gram150_left := by decide +kernel

private def box8141_14_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram150_run0 0 0 1 7 (37078513353564) true).map Grid.toRows)
private def box8141_14_gram150_right : Option (Grid 12) := box8141_14_gram150_rightRows.map Grid.ofRows
private theorem box8141_14_gram150_right_eq : splitChild? row8141Orientation.signs box8141_14_gram150_run0 0 0 1 7 (37078513353564) true = box8141_14_gram150_right := by decide +kernel

private def box8141_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram150_left.bind (run row8141Orientation.signs 21 0x64a8a671a1b88197a1b5b194a1848764816476b1b47151b874a8b1978197b1946174876476b17491b471))).map Grid.toRows)
private def box8141_14_gram151_run0 : Option (Grid 12) := box8141_14_gram151_run0Rows.map Grid.ofRows
private theorem box8141_14_gram151_run0_eq : (box8141_14_gram150_left.bind (run row8141Orientation.signs 21 0x64a8a671a1b88197a1b5b194a1848764816476b1b47151b874a8b1978197b1946174876476b17491b471)) = box8141_14_gram151_run0 := by decide +kernel

private theorem box8141_14_gram151_run : box8141_14_gram150_left.bind (run row8141Orientation.signs 21 0x64a8a671a1b88197a1b5b194a1848764816476b1b47151b874a8b1978197b1946174876476b17491b471) = box8141_14_gram151_run0 :=
  box8141_14_gram151_run0_eq

def box8141_14_gram151 : Tree 12 := .close 21 0x64a8a671a1b88197a1b5b194a1848764816476b1b47151b874a8b1978197b1946174876476b17491b471
private theorem box8141_14_gram151_checked : box8141_14_gram151.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram150_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram151_run (by decide +kernel)

private def box8141_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram150_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_14_gram152_run0 : Option (Grid 12) := box8141_14_gram152_run0Rows.map Grid.ofRows
private theorem box8141_14_gram152_run0_eq : (box8141_14_gram150_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_14_gram152_run0 := by decide +kernel

private theorem box8141_14_gram152_run : box8141_14_gram150_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_14_gram152_run0 :=
  box8141_14_gram152_run0_eq

def box8141_14_gram152 : Tree 12 := .close 1 0x9071
private theorem box8141_14_gram152_checked : box8141_14_gram152.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram150_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram152_run (by decide +kernel)

def box8141_14_gram150 : Tree 12 := .split 11 0xb194b471b194b49696b776b1b1945194b49696747491 1 7 (37078513353564) box8141_14_gram151 box8141_14_gram152
private theorem box8141_14_gram150_checked : box8141_14_gram150.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram149_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram150_run box8141_14_gram150_left_eq box8141_14_gram150_right_eq box8141_14_gram151_checked box8141_14_gram152_checked

private def box8141_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram149_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_14_gram153_run0 : Option (Grid 12) := box8141_14_gram153_run0Rows.map Grid.ofRows
private theorem box8141_14_gram153_run0_eq : (box8141_14_gram149_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_14_gram153_run0 := by decide +kernel

private theorem box8141_14_gram153_run : box8141_14_gram149_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_14_gram153_run0 :=
  box8141_14_gram153_run0_eq

def box8141_14_gram153 : Tree 12 := .close 1 0x9031
private theorem box8141_14_gram153_checked : box8141_14_gram153.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram149_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram153_run (by decide +kernel)

def box8141_14_gram149 : Tree 12 := .split 3 0x96b776b1b197 1 9 (172728948514026) box8141_14_gram150 box8141_14_gram153
private theorem box8141_14_gram149_checked : box8141_14_gram149.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram148_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram149_run box8141_14_gram149_left_eq box8141_14_gram149_right_eq box8141_14_gram150_checked box8141_14_gram153_checked

private def box8141_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram148_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_14_gram154_run0 : Option (Grid 12) := box8141_14_gram154_run0Rows.map Grid.ofRows
private theorem box8141_14_gram154_run0_eq : (box8141_14_gram148_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_14_gram154_run0 := by decide +kernel

private theorem box8141_14_gram154_run : box8141_14_gram148_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_14_gram154_run0 :=
  box8141_14_gram154_run0_eq

def box8141_14_gram154 : Tree 12 := .close 1 0x9071
private theorem box8141_14_gram154_checked : box8141_14_gram154.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram148_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram154_run (by decide +kernel)

def box8141_14_gram148 : Tree 12 := .split 0 0x0 1 7 (45378664448418) box8141_14_gram149 box8141_14_gram154
private theorem box8141_14_gram148_checked : box8141_14_gram148.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram147_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram148_run box8141_14_gram148_left_eq box8141_14_gram148_right_eq box8141_14_gram149_checked box8141_14_gram154_checked

private def box8141_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram147_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_14_gram155_run0 : Option (Grid 12) := box8141_14_gram155_run0Rows.map Grid.ofRows
private theorem box8141_14_gram155_run0_eq : (box8141_14_gram147_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_14_gram155_run0 := by decide +kernel

private theorem box8141_14_gram155_run : box8141_14_gram147_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_14_gram155_run0 :=
  box8141_14_gram155_run0_eq

def box8141_14_gram155 : Tree 12 := .close 1 0x9031
private theorem box8141_14_gram155_checked : box8141_14_gram155.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram147_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram155_run (by decide +kernel)

def box8141_14_gram147 : Tree 12 := .split 0 0x0 1 9 (182413314495646) box8141_14_gram148 box8141_14_gram155
theorem box8141_14_gram147_checked : box8141_14_gram147.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram71_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram147_run box8141_14_gram147_left_eq box8141_14_gram147_right_eq box8141_14_gram148_checked box8141_14_gram155_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
