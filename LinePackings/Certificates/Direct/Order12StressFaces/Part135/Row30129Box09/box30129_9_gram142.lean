module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09.Bounds

/-! # Gram checks for row 30129 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_9_gram142_run : box30129_9_gram0_right.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram0_right :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram0_right

private def box30129_9_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram0_right 0 0 4 5 (117001101917044) false).map Grid.toRows)
private def box30129_9_gram142_left : Option (Grid 12) := box30129_9_gram142_leftRows.map Grid.ofRows
private theorem box30129_9_gram142_left_eq : splitChild? row30129Orientation.signs box30129_9_gram0_right 0 0 4 5 (117001101917044) false = box30129_9_gram142_left := by decide +kernel

private def box30129_9_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram0_right 0 0 4 5 (117001101917044) true).map Grid.toRows)
private def box30129_9_gram142_right : Option (Grid 12) := box30129_9_gram142_rightRows.map Grid.ofRows
private theorem box30129_9_gram142_right_eq : splitChild? row30129Orientation.signs box30129_9_gram0_right 0 0 4 5 (117001101917044) true = box30129_9_gram142_right := by decide +kernel

private def box30129_9_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram142_left.bind (run row30129Orientation.signs 2 0xb4954295))).map Grid.toRows)
private def box30129_9_gram143_run0 : Option (Grid 12) := box30129_9_gram143_run0Rows.map Grid.ofRows
private theorem box30129_9_gram143_run0_eq : (box30129_9_gram142_left.bind (run row30129Orientation.signs 2 0xb4954295)) = box30129_9_gram143_run0 := by decide +kernel

private theorem box30129_9_gram143_run : box30129_9_gram142_left.bind (run row30129Orientation.signs 2 0xb4954295) = box30129_9_gram143_run0 :=
  box30129_9_gram143_run0_eq

private def box30129_9_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram143_run0 0 0 2 8 (9157891317178) false).map Grid.toRows)
private def box30129_9_gram143_left : Option (Grid 12) := box30129_9_gram143_leftRows.map Grid.ofRows
private theorem box30129_9_gram143_left_eq : splitChild? row30129Orientation.signs box30129_9_gram143_run0 0 0 2 8 (9157891317178) false = box30129_9_gram143_left := by decide +kernel

private def box30129_9_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram143_run0 0 0 2 8 (9157891317178) true).map Grid.toRows)
private def box30129_9_gram143_right : Option (Grid 12) := box30129_9_gram143_rightRows.map Grid.ofRows
private theorem box30129_9_gram143_right_eq : splitChild? row30129Orientation.signs box30129_9_gram143_run0 0 0 2 8 (9157891317178) true = box30129_9_gram143_right := by decide +kernel

private def box30129_9_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram143_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_9_gram144_run0 : Option (Grid 12) := box30129_9_gram144_run0Rows.map Grid.ofRows
private theorem box30129_9_gram144_run0_eq : (box30129_9_gram143_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_9_gram144_run0 := by decide +kernel

private theorem box30129_9_gram144_run : box30129_9_gram143_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_9_gram144_run0 :=
  box30129_9_gram144_run0_eq

private def box30129_9_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram144_run0 0 0 5 8 (-84206047216767) false).map Grid.toRows)
private def box30129_9_gram144_left : Option (Grid 12) := box30129_9_gram144_leftRows.map Grid.ofRows
private theorem box30129_9_gram144_left_eq : splitChild? row30129Orientation.signs box30129_9_gram144_run0 0 0 5 8 (-84206047216767) false = box30129_9_gram144_left := by decide +kernel

private def box30129_9_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram144_run0 0 0 5 8 (-84206047216767) true).map Grid.toRows)
private def box30129_9_gram144_right : Option (Grid 12) := box30129_9_gram144_rightRows.map Grid.ofRows
private theorem box30129_9_gram144_right_eq : splitChild? row30129Orientation.signs box30129_9_gram144_run0 0 0 5 8 (-84206047216767) true = box30129_9_gram144_right := by decide +kernel

private def box30129_9_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram144_left.bind (run row30129Orientation.signs 19 0x82b5b284425142b882b5b2845492425142b8b28521949154549285ba42b8b498ba85b2859852))).map Grid.toRows)
private def box30129_9_gram145_run0 : Option (Grid 12) := box30129_9_gram145_run0Rows.map Grid.ofRows
private theorem box30129_9_gram145_run0_eq : (box30129_9_gram144_left.bind (run row30129Orientation.signs 19 0x82b5b284425142b882b5b2845492425142b8b28521949154549285ba42b8b498ba85b2859852)) = box30129_9_gram145_run0 := by decide +kernel

private theorem box30129_9_gram145_run : box30129_9_gram144_left.bind (run row30129Orientation.signs 19 0x82b5b284425142b882b5b2845492425142b8b28521949154549285ba42b8b498ba85b2859852) = box30129_9_gram145_run0 :=
  box30129_9_gram145_run0_eq

def box30129_9_gram145 : Tree 12 := .close 19 0x82b5b284425142b882b5b2845492425142b8b28521949154549285ba42b8b498ba85b2859852
private theorem box30129_9_gram145_checked : box30129_9_gram145.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram144_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram145_run (by decide +kernel)

private def box30129_9_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram144_right.bind (run row30129Orientation.signs 3 0x42b8ba85b285))).map Grid.toRows)
private def box30129_9_gram146_run0 : Option (Grid 12) := box30129_9_gram146_run0Rows.map Grid.ofRows
private theorem box30129_9_gram146_run0_eq : (box30129_9_gram144_right.bind (run row30129Orientation.signs 3 0x42b8ba85b285)) = box30129_9_gram146_run0 := by decide +kernel

private theorem box30129_9_gram146_run : box30129_9_gram144_right.bind (run row30129Orientation.signs 3 0x42b8ba85b285) = box30129_9_gram146_run0 :=
  box30129_9_gram146_run0_eq

private def box30129_9_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram146_run0 0 0 4 5 (72287998934570) false).map Grid.toRows)
private def box30129_9_gram146_left : Option (Grid 12) := box30129_9_gram146_leftRows.map Grid.ofRows
private theorem box30129_9_gram146_left_eq : splitChild? row30129Orientation.signs box30129_9_gram146_run0 0 0 4 5 (72287998934570) false = box30129_9_gram146_left := by decide +kernel

private def box30129_9_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram146_run0 0 0 4 5 (72287998934570) true).map Grid.toRows)
private def box30129_9_gram146_right : Option (Grid 12) := box30129_9_gram146_rightRows.map Grid.ofRows
private theorem box30129_9_gram146_right_eq : splitChild? row30129Orientation.signs box30129_9_gram146_run0 0 0 4 5 (72287998934570) true = box30129_9_gram146_right := by decide +kernel

private def box30129_9_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram146_left.bind (run row30129Orientation.signs 4 0xb98498424295b485))).map Grid.toRows)
private def box30129_9_gram147_run0 : Option (Grid 12) := box30129_9_gram147_run0Rows.map Grid.ofRows
private theorem box30129_9_gram147_run0_eq : (box30129_9_gram146_left.bind (run row30129Orientation.signs 4 0xb98498424295b485)) = box30129_9_gram147_run0 := by decide +kernel

private theorem box30129_9_gram147_run : box30129_9_gram146_left.bind (run row30129Orientation.signs 4 0xb98498424295b485) = box30129_9_gram147_run0 :=
  box30129_9_gram147_run0_eq

def box30129_9_gram147 : Tree 12 := .close 4 0xb98498424295b485
private theorem box30129_9_gram147_checked : box30129_9_gram147.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram146_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram147_run (by decide +kernel)

private def box30129_9_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram146_right.bind (run row30129Orientation.signs 16 0xb284b49898424251a4b8b49821949842425142b8b49821949842425121949154))).map Grid.toRows)
private def box30129_9_gram148_run0 : Option (Grid 12) := box30129_9_gram148_run0Rows.map Grid.ofRows
private theorem box30129_9_gram148_run0_eq : (box30129_9_gram146_right.bind (run row30129Orientation.signs 16 0xb284b49898424251a4b8b49821949842425142b8b49821949842425121949154)) = box30129_9_gram148_run0 := by decide +kernel

private theorem box30129_9_gram148_run : box30129_9_gram146_right.bind (run row30129Orientation.signs 16 0xb284b49898424251a4b8b49821949842425142b8b49821949842425121949154) = box30129_9_gram148_run0 :=
  box30129_9_gram148_run0_eq

private def box30129_9_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram148_run0 0 0 2 8 (-26948797603659) false).map Grid.toRows)
private def box30129_9_gram148_left : Option (Grid 12) := box30129_9_gram148_leftRows.map Grid.ofRows
private theorem box30129_9_gram148_left_eq : splitChild? row30129Orientation.signs box30129_9_gram148_run0 0 0 2 8 (-26948797603659) false = box30129_9_gram148_left := by decide +kernel

private def box30129_9_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram148_run0 0 0 2 8 (-26948797603659) true).map Grid.toRows)
private def box30129_9_gram148_right : Option (Grid 12) := box30129_9_gram148_rightRows.map Grid.ofRows
private theorem box30129_9_gram148_right_eq : splitChild? row30129Orientation.signs box30129_9_gram148_run0 0 0 2 8 (-26948797603659) true = box30129_9_gram148_right := by decide +kernel

private def box30129_9_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram148_left.bind (run row30129Orientation.signs 3 0xb984984242b8))).map Grid.toRows)
private def box30129_9_gram149_run0 : Option (Grid 12) := box30129_9_gram149_run0Rows.map Grid.ofRows
private theorem box30129_9_gram149_run0_eq : (box30129_9_gram148_left.bind (run row30129Orientation.signs 3 0xb984984242b8)) = box30129_9_gram149_run0 := by decide +kernel

private theorem box30129_9_gram149_run : box30129_9_gram148_left.bind (run row30129Orientation.signs 3 0xb984984242b8) = box30129_9_gram149_run0 :=
  box30129_9_gram149_run0_eq

def box30129_9_gram149 : Tree 12 := .close 3 0xb984984242b8
private theorem box30129_9_gram149_checked : box30129_9_gram149.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram148_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram149_run (by decide +kernel)

private def box30129_9_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram148_right.bind (run row30129Orientation.signs 8 0x42a8429882b58594b284928498b29842))).map Grid.toRows)
private def box30129_9_gram150_run0 : Option (Grid 12) := box30129_9_gram150_run0Rows.map Grid.ofRows
private theorem box30129_9_gram150_run0_eq : (box30129_9_gram148_right.bind (run row30129Orientation.signs 8 0x42a8429882b58594b284928498b29842)) = box30129_9_gram150_run0 := by decide +kernel

private theorem box30129_9_gram150_run : box30129_9_gram148_right.bind (run row30129Orientation.signs 8 0x42a8429882b58594b284928498b29842) = box30129_9_gram150_run0 :=
  box30129_9_gram150_run0_eq

def box30129_9_gram150 : Tree 12 := .close 8 0x42a8429882b58594b284928498b29842
private theorem box30129_9_gram150_checked : box30129_9_gram150.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram148_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram150_run (by decide +kernel)

def box30129_9_gram148 : Tree 12 := .split 16 0xb284b49898424251a4b8b49821949842425142b8b49821949842425121949154 2 8 (-26948797603659) box30129_9_gram149 box30129_9_gram150
private theorem box30129_9_gram148_checked : box30129_9_gram148.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram146_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram148_run box30129_9_gram148_left_eq box30129_9_gram148_right_eq box30129_9_gram149_checked box30129_9_gram150_checked

def box30129_9_gram146 : Tree 12 := .split 3 0x42b8ba85b285 4 5 (72287998934570) box30129_9_gram147 box30129_9_gram148
private theorem box30129_9_gram146_checked : box30129_9_gram146.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram144_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram146_run box30129_9_gram146_left_eq box30129_9_gram146_right_eq box30129_9_gram147_checked box30129_9_gram148_checked

def box30129_9_gram144 : Tree 12 := .split 1 0x9852 5 8 (-84206047216767) box30129_9_gram145 box30129_9_gram146
private theorem box30129_9_gram144_checked : box30129_9_gram144.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram143_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram144_run box30129_9_gram144_left_eq box30129_9_gram144_right_eq box30129_9_gram145_checked box30129_9_gram146_checked

private def box30129_9_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram143_right.bind (run row30129Orientation.signs 24 0x84b2b482b2514251542142b882b521b5b294b1945492b15242b9b498b2852194915485b2984242b8b498b28585929852))).map Grid.toRows)
private def box30129_9_gram151_run0 : Option (Grid 12) := box30129_9_gram151_run0Rows.map Grid.ofRows
private theorem box30129_9_gram151_run0_eq : (box30129_9_gram143_right.bind (run row30129Orientation.signs 24 0x84b2b482b2514251542142b882b521b5b294b1945492b15242b9b498b2852194915485b2984242b8b498b28585929852)) = box30129_9_gram151_run0 := by decide +kernel

private theorem box30129_9_gram151_run : box30129_9_gram143_right.bind (run row30129Orientation.signs 24 0x84b2b482b2514251542142b882b521b5b294b1945492b15242b9b498b2852194915485b2984242b8b498b28585929852) = box30129_9_gram151_run0 :=
  box30129_9_gram151_run0_eq

def box30129_9_gram151 : Tree 12 := .close 24 0x84b2b482b2514251542142b882b521b5b294b1945492b15242b9b498b2852194915485b2984242b8b498b28585929852
private theorem box30129_9_gram151_checked : box30129_9_gram151.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram143_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram151_run (by decide +kernel)

def box30129_9_gram143 : Tree 12 := .split 2 0xb4954295 2 8 (9157891317178) box30129_9_gram144 box30129_9_gram151
private theorem box30129_9_gram143_checked : box30129_9_gram143.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram142_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram143_run box30129_9_gram143_left_eq box30129_9_gram143_right_eq box30129_9_gram144_checked box30129_9_gram151_checked

private def box30129_9_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram142_right.bind (run row30129Orientation.signs 3 0xb48581a4a451))).map Grid.toRows)
private def box30129_9_gram152_run0 : Option (Grid 12) := box30129_9_gram152_run0Rows.map Grid.ofRows
private theorem box30129_9_gram152_run0_eq : (box30129_9_gram142_right.bind (run row30129Orientation.signs 3 0xb48581a4a451)) = box30129_9_gram152_run0 := by decide +kernel

private theorem box30129_9_gram152_run : box30129_9_gram142_right.bind (run row30129Orientation.signs 3 0xb48581a4a451) = box30129_9_gram152_run0 :=
  box30129_9_gram152_run0_eq

private def box30129_9_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram152_run0 0 0 2 8 (9157891317178) false).map Grid.toRows)
private def box30129_9_gram152_left : Option (Grid 12) := box30129_9_gram152_leftRows.map Grid.ofRows
private theorem box30129_9_gram152_left_eq : splitChild? row30129Orientation.signs box30129_9_gram152_run0 0 0 2 8 (9157891317178) false = box30129_9_gram152_left := by decide +kernel

private def box30129_9_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram152_run0 0 0 2 8 (9157891317178) true).map Grid.toRows)
private def box30129_9_gram152_right : Option (Grid 12) := box30129_9_gram152_rightRows.map Grid.ofRows
private theorem box30129_9_gram152_right_eq : splitChild? row30129Orientation.signs box30129_9_gram152_run0 0 0 2 8 (9157891317178) true = box30129_9_gram152_right := by decide +kernel

private theorem box30129_9_gram153_run : box30129_9_gram152_left.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram152_left :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram152_left

private def box30129_9_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram152_left 0 0 5 8 (-84206047216767) false).map Grid.toRows)
private def box30129_9_gram153_left : Option (Grid 12) := box30129_9_gram153_leftRows.map Grid.ofRows
private theorem box30129_9_gram153_left_eq : splitChild? row30129Orientation.signs box30129_9_gram152_left 0 0 5 8 (-84206047216767) false = box30129_9_gram153_left := by decide +kernel

private def box30129_9_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram152_left 0 0 5 8 (-84206047216767) true).map Grid.toRows)
private def box30129_9_gram153_right : Option (Grid 12) := box30129_9_gram153_rightRows.map Grid.ofRows
private theorem box30129_9_gram153_right_eq : splitChild? row30129Orientation.signs box30129_9_gram152_left 0 0 5 8 (-84206047216767) true = box30129_9_gram153_right := by decide +kernel

private def box30129_9_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram153_left.bind (run row30129Orientation.signs 9 0x82b5b2848254425154b821a5b485a2854285))).map Grid.toRows)
private def box30129_9_gram154_run0 : Option (Grid 12) := box30129_9_gram154_run0Rows.map Grid.ofRows
private theorem box30129_9_gram154_run0_eq : (box30129_9_gram153_left.bind (run row30129Orientation.signs 9 0x82b5b2848254425154b821a5b485a2854285)) = box30129_9_gram154_run0 := by decide +kernel

private theorem box30129_9_gram154_run : box30129_9_gram153_left.bind (run row30129Orientation.signs 9 0x82b5b2848254425154b821a5b485a2854285) = box30129_9_gram154_run0 :=
  box30129_9_gram154_run0_eq

def box30129_9_gram154 : Tree 12 := .close 9 0x82b5b2848254425154b821a5b485a2854285
private theorem box30129_9_gram154_checked : box30129_9_gram154.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram153_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram154_run (by decide +kernel)

private def box30129_9_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram153_right.bind (run row30129Orientation.signs 1 0xb285))).map Grid.toRows)
private def box30129_9_gram155_run0 : Option (Grid 12) := box30129_9_gram155_run0Rows.map Grid.ofRows
private theorem box30129_9_gram155_run0_eq : (box30129_9_gram153_right.bind (run row30129Orientation.signs 1 0xb285)) = box30129_9_gram155_run0 := by decide +kernel

private theorem box30129_9_gram155_run : box30129_9_gram153_right.bind (run row30129Orientation.signs 1 0xb285) = box30129_9_gram155_run0 :=
  box30129_9_gram155_run0_eq

private def box30129_9_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram155_run0 0 0 4 5 (161714204899518) false).map Grid.toRows)
private def box30129_9_gram155_left : Option (Grid 12) := box30129_9_gram155_leftRows.map Grid.ofRows
private theorem box30129_9_gram155_left_eq : splitChild? row30129Orientation.signs box30129_9_gram155_run0 0 0 4 5 (161714204899518) false = box30129_9_gram155_left := by decide +kernel

private def box30129_9_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram155_run0 0 0 4 5 (161714204899518) true).map Grid.toRows)
private def box30129_9_gram155_right : Option (Grid 12) := box30129_9_gram155_rightRows.map Grid.ofRows
private theorem box30129_9_gram155_right_eq : splitChild? row30129Orientation.signs box30129_9_gram155_run0 0 0 4 5 (161714204899518) true = box30129_9_gram155_right := by decide +kernel

private def box30129_9_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram155_left.bind (run row30129Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30129_9_gram156_run0 : Option (Grid 12) := box30129_9_gram156_run0Rows.map Grid.ofRows
private theorem box30129_9_gram156_run0_eq : (box30129_9_gram155_left.bind (run row30129Orientation.signs 1 0x9154)) = box30129_9_gram156_run0 := by decide +kernel

private theorem box30129_9_gram156_run : box30129_9_gram155_left.bind (run row30129Orientation.signs 1 0x9154) = box30129_9_gram156_run0 :=
  box30129_9_gram156_run0_eq

private def box30129_9_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram156_run0 0 0 2 8 (-26948797603659) false).map Grid.toRows)
private def box30129_9_gram156_left : Option (Grid 12) := box30129_9_gram156_leftRows.map Grid.ofRows
private theorem box30129_9_gram156_left_eq : splitChild? row30129Orientation.signs box30129_9_gram156_run0 0 0 2 8 (-26948797603659) false = box30129_9_gram156_left := by decide +kernel

private def box30129_9_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram156_run0 0 0 2 8 (-26948797603659) true).map Grid.toRows)
private def box30129_9_gram156_right : Option (Grid 12) := box30129_9_gram156_rightRows.map Grid.ofRows
private theorem box30129_9_gram156_right_eq : splitChild? row30129Orientation.signs box30129_9_gram156_run0 0 0 2 8 (-26948797603659) true = box30129_9_gram156_right := by decide +kernel

private def box30129_9_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram156_left.bind (run row30129Orientation.signs 13 0xb9849842425142b8b4982198984242512194425142b821989852))).map Grid.toRows)
private def box30129_9_gram157_run0 : Option (Grid 12) := box30129_9_gram157_run0Rows.map Grid.ofRows
private theorem box30129_9_gram157_run0_eq : (box30129_9_gram156_left.bind (run row30129Orientation.signs 13 0xb9849842425142b8b4982198984242512194425142b821989852)) = box30129_9_gram157_run0 := by decide +kernel

private theorem box30129_9_gram157_run : box30129_9_gram156_left.bind (run row30129Orientation.signs 13 0xb9849842425142b8b4982198984242512194425142b821989852) = box30129_9_gram157_run0 :=
  box30129_9_gram157_run0_eq

def box30129_9_gram157 : Tree 12 := .close 13 0xb9849842425142b8b4982198984242512194425142b821989852
private theorem box30129_9_gram157_checked : box30129_9_gram157.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram156_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram157_run (by decide +kernel)

private def box30129_9_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram156_right.bind (run row30129Orientation.signs 7 0xb9849842425142b8219891829852))).map Grid.toRows)
private def box30129_9_gram158_run0 : Option (Grid 12) := box30129_9_gram158_run0Rows.map Grid.ofRows
private theorem box30129_9_gram158_run0_eq : (box30129_9_gram156_right.bind (run row30129Orientation.signs 7 0xb9849842425142b8219891829852)) = box30129_9_gram158_run0 := by decide +kernel

private theorem box30129_9_gram158_run : box30129_9_gram156_right.bind (run row30129Orientation.signs 7 0xb9849842425142b8219891829852) = box30129_9_gram158_run0 :=
  box30129_9_gram158_run0_eq

def box30129_9_gram158 : Tree 12 := .close 7 0xb9849842425142b8219891829852
private theorem box30129_9_gram158_checked : box30129_9_gram158.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram156_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram158_run (by decide +kernel)

def box30129_9_gram156 : Tree 12 := .split 1 0x9154 2 8 (-26948797603659) box30129_9_gram157 box30129_9_gram158
private theorem box30129_9_gram156_checked : box30129_9_gram156.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram155_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram156_run box30129_9_gram156_left_eq box30129_9_gram156_right_eq box30129_9_gram157_checked box30129_9_gram158_checked

private def box30129_9_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram155_right.bind (run row30129Orientation.signs 9 0x215050414051504181a49154a45140515041))).map Grid.toRows)
private def box30129_9_gram159_run0 : Option (Grid 12) := box30129_9_gram159_run0Rows.map Grid.ofRows
private theorem box30129_9_gram159_run0_eq : (box30129_9_gram155_right.bind (run row30129Orientation.signs 9 0x215050414051504181a49154a45140515041)) = box30129_9_gram159_run0 := by decide +kernel

private theorem box30129_9_gram159_run : box30129_9_gram155_right.bind (run row30129Orientation.signs 9 0x215050414051504181a49154a45140515041) = box30129_9_gram159_run0 :=
  box30129_9_gram159_run0_eq

private def box30129_9_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram159_run0 0 0 2 8 (-26948797603659) false).map Grid.toRows)
private def box30129_9_gram159_left : Option (Grid 12) := box30129_9_gram159_leftRows.map Grid.ofRows
private theorem box30129_9_gram159_left_eq : splitChild? row30129Orientation.signs box30129_9_gram159_run0 0 0 2 8 (-26948797603659) false = box30129_9_gram159_left := by decide +kernel

private def box30129_9_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram159_run0 0 0 2 8 (-26948797603659) true).map Grid.toRows)
private def box30129_9_gram159_right : Option (Grid 12) := box30129_9_gram159_rightRows.map Grid.ofRows
private theorem box30129_9_gram159_right_eq : splitChild? row30129Orientation.signs box30129_9_gram159_run0 0 0 2 8 (-26948797603659) true = box30129_9_gram159_right := by decide +kernel

private theorem box30129_9_gram160_run : box30129_9_gram159_left.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram159_left :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram159_left

private def box30129_9_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram159_left 0 0 5 8 (-53761727039341) false).map Grid.toRows)
private def box30129_9_gram160_left : Option (Grid 12) := box30129_9_gram160_leftRows.map Grid.ofRows
private theorem box30129_9_gram160_left_eq : splitChild? row30129Orientation.signs box30129_9_gram159_left 0 0 5 8 (-53761727039341) false = box30129_9_gram160_left := by decide +kernel

private def box30129_9_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram159_left 0 0 5 8 (-53761727039341) true).map Grid.toRows)
private def box30129_9_gram160_right : Option (Grid 12) := box30129_9_gram160_rightRows.map Grid.ofRows
private theorem box30129_9_gram160_right_eq : splitChild? row30129Orientation.signs box30129_9_gram159_left 0 0 5 8 (-53761727039341) true = box30129_9_gram160_right := by decide +kernel

private def box30129_9_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram160_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_9_gram161_run0 : Option (Grid 12) := box30129_9_gram161_run0Rows.map Grid.ofRows
private theorem box30129_9_gram161_run0_eq : (box30129_9_gram160_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_9_gram161_run0 := by decide +kernel

private theorem box30129_9_gram161_run : box30129_9_gram160_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_9_gram161_run0 :=
  box30129_9_gram161_run0_eq

def box30129_9_gram161 : Tree 12 := .close 1 0x8054
private theorem box30129_9_gram161_checked : box30129_9_gram161.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram160_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram161_run (by decide +kernel)

private def box30129_9_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram160_right.bind (run row30129Orientation.signs 1 0x4285))).map Grid.toRows)
private def box30129_9_gram162_run0 : Option (Grid 12) := box30129_9_gram162_run0Rows.map Grid.ofRows
private theorem box30129_9_gram162_run0_eq : (box30129_9_gram160_right.bind (run row30129Orientation.signs 1 0x4285)) = box30129_9_gram162_run0 := by decide +kernel

private theorem box30129_9_gram162_run : box30129_9_gram160_right.bind (run row30129Orientation.signs 1 0x4285) = box30129_9_gram162_run0 :=
  box30129_9_gram162_run0_eq

private def box30129_9_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram162_run0 0 0 4 5 (184070756390755) false).map Grid.toRows)
private def box30129_9_gram162_left : Option (Grid 12) := box30129_9_gram162_leftRows.map Grid.ofRows
private theorem box30129_9_gram162_left_eq : splitChild? row30129Orientation.signs box30129_9_gram162_run0 0 0 4 5 (184070756390755) false = box30129_9_gram162_left := by decide +kernel

private def box30129_9_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram162_run0 0 0 4 5 (184070756390755) true).map Grid.toRows)
private def box30129_9_gram162_right : Option (Grid 12) := box30129_9_gram162_rightRows.map Grid.ofRows
private theorem box30129_9_gram162_right_eq : splitChild? row30129Orientation.signs box30129_9_gram162_run0 0 0 4 5 (184070756390755) true = box30129_9_gram162_right := by decide +kernel

private def box30129_9_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram162_left.bind (run row30129Orientation.signs 8 0xb984b498984242512185219491544251))).map Grid.toRows)
private def box30129_9_gram163_run0 : Option (Grid 12) := box30129_9_gram163_run0Rows.map Grid.ofRows
private theorem box30129_9_gram163_run0_eq : (box30129_9_gram162_left.bind (run row30129Orientation.signs 8 0xb984b498984242512185219491544251)) = box30129_9_gram163_run0 := by decide +kernel

private theorem box30129_9_gram163_run : box30129_9_gram162_left.bind (run row30129Orientation.signs 8 0xb984b498984242512185219491544251) = box30129_9_gram163_run0 :=
  box30129_9_gram163_run0_eq

def box30129_9_gram163 : Tree 12 := .close 8 0xb984b498984242512185219491544251
private theorem box30129_9_gram163_checked : box30129_9_gram163.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram162_left = true :=
  Tree.checkToFrom_close_eq box30129_9_gram163_run (by decide +kernel)

private def box30129_9_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram162_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_9_gram164_run0 : Option (Grid 12) := box30129_9_gram164_run0Rows.map Grid.ofRows
private theorem box30129_9_gram164_run0_eq : (box30129_9_gram162_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_9_gram164_run0 := by decide +kernel

private theorem box30129_9_gram164_run : box30129_9_gram162_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_9_gram164_run0 :=
  box30129_9_gram164_run0_eq

def box30129_9_gram164 : Tree 12 := .close 1 0x8054
private theorem box30129_9_gram164_checked : box30129_9_gram164.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram162_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram164_run (by decide +kernel)

def box30129_9_gram162 : Tree 12 := .split 1 0x4285 4 5 (184070756390755) box30129_9_gram163 box30129_9_gram164
private theorem box30129_9_gram162_checked : box30129_9_gram162.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram160_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram162_run box30129_9_gram162_left_eq box30129_9_gram162_right_eq box30129_9_gram163_checked box30129_9_gram164_checked

def box30129_9_gram160 : Tree 12 := .split 0 0x0 5 8 (-53761727039341) box30129_9_gram161 box30129_9_gram162
private theorem box30129_9_gram160_checked : box30129_9_gram160.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram159_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram160_run box30129_9_gram160_left_eq box30129_9_gram160_right_eq box30129_9_gram161_checked box30129_9_gram162_checked

private def box30129_9_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram159_right.bind (run row30129Orientation.signs 9 0x519454829182984242512198428581929852))).map Grid.toRows)
private def box30129_9_gram165_run0 : Option (Grid 12) := box30129_9_gram165_run0Rows.map Grid.ofRows
private theorem box30129_9_gram165_run0_eq : (box30129_9_gram159_right.bind (run row30129Orientation.signs 9 0x519454829182984242512198428581929852)) = box30129_9_gram165_run0 := by decide +kernel

private theorem box30129_9_gram165_run : box30129_9_gram159_right.bind (run row30129Orientation.signs 9 0x519454829182984242512198428581929852) = box30129_9_gram165_run0 :=
  box30129_9_gram165_run0_eq

def box30129_9_gram165 : Tree 12 := .close 9 0x519454829182984242512198428581929852
private theorem box30129_9_gram165_checked : box30129_9_gram165.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram159_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram165_run (by decide +kernel)

def box30129_9_gram159 : Tree 12 := .split 9 0x215050414051504181a49154a45140515041 2 8 (-26948797603659) box30129_9_gram160 box30129_9_gram165
private theorem box30129_9_gram159_checked : box30129_9_gram159.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram155_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram159_run box30129_9_gram159_left_eq box30129_9_gram159_right_eq box30129_9_gram160_checked box30129_9_gram165_checked

def box30129_9_gram155 : Tree 12 := .split 1 0xb285 4 5 (161714204899518) box30129_9_gram156 box30129_9_gram159
private theorem box30129_9_gram155_checked : box30129_9_gram155.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram153_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram155_run box30129_9_gram155_left_eq box30129_9_gram155_right_eq box30129_9_gram156_checked box30129_9_gram159_checked

def box30129_9_gram153 : Tree 12 := .split 0 0x0 5 8 (-84206047216767) box30129_9_gram154 box30129_9_gram155
private theorem box30129_9_gram153_checked : box30129_9_gram153.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram152_left = true :=
  Tree.checkToFrom_split_eq box30129_9_gram153_run box30129_9_gram153_left_eq box30129_9_gram153_right_eq box30129_9_gram154_checked box30129_9_gram155_checked

private def box30129_9_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram152_right.bind (run row30129Orientation.signs 27 0x42b8b29882b5b29498b2b4929842b251425142b9b49821b5b285b194219485b29182b1529842425142a8b4982198b285859291829852))).map Grid.toRows)
private def box30129_9_gram166_run0 : Option (Grid 12) := box30129_9_gram166_run0Rows.map Grid.ofRows
private theorem box30129_9_gram166_run0_eq : (box30129_9_gram152_right.bind (run row30129Orientation.signs 27 0x42b8b29882b5b29498b2b4929842b251425142b9b49821b5b285b194219485b29182b1529842425142a8b4982198b285859291829852)) = box30129_9_gram166_run0 := by decide +kernel

private theorem box30129_9_gram166_run : box30129_9_gram152_right.bind (run row30129Orientation.signs 27 0x42b8b29882b5b29498b2b4929842b251425142b9b49821b5b285b194219485b29182b1529842425142a8b4982198b285859291829852) = box30129_9_gram166_run0 :=
  box30129_9_gram166_run0_eq

def box30129_9_gram166 : Tree 12 := .close 27 0x42b8b29882b5b29498b2b4929842b251425142b9b49821b5b285b194219485b29182b1529842425142a8b4982198b285859291829852
private theorem box30129_9_gram166_checked : box30129_9_gram166.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram152_right = true :=
  Tree.checkToFrom_close_eq box30129_9_gram166_run (by decide +kernel)

def box30129_9_gram152 : Tree 12 := .split 3 0xb48581a4a451 2 8 (9157891317178) box30129_9_gram153 box30129_9_gram166
private theorem box30129_9_gram152_checked : box30129_9_gram152.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram142_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram152_run box30129_9_gram152_left_eq box30129_9_gram152_right_eq box30129_9_gram153_checked box30129_9_gram166_checked

def box30129_9_gram142 : Tree 12 := .split 0 0x0 4 5 (117001101917044) box30129_9_gram143 box30129_9_gram152
theorem box30129_9_gram142_checked : box30129_9_gram142.checkToFrom row30129Orientation.signs (fun _ => false) box30129_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30129_9_gram142_run box30129_9_gram142_left_eq box30129_9_gram142_right_eq box30129_9_gram143_checked box30129_9_gram152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
