module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05.Bounds

/-! # Gram checks for row 30129 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram3_right.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_5_gram41_run0 : Option (Grid 12) := box30129_5_gram41_run0Rows.map Grid.ofRows
private theorem box30129_5_gram41_run0_eq : (box30129_5_gram3_right.bind (run row30129Orientation.signs 1 0x8652)) = box30129_5_gram41_run0 := by decide +kernel

private theorem box30129_5_gram41_run : box30129_5_gram3_right.bind (run row30129Orientation.signs 1 0x8652) = box30129_5_gram41_run0 :=
  box30129_5_gram41_run0_eq

private def box30129_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram41_run0 0 0 4 5 (69132184190016) false).map Grid.toRows)
private def box30129_5_gram41_left : Option (Grid 12) := box30129_5_gram41_leftRows.map Grid.ofRows
private theorem box30129_5_gram41_left_eq : splitChild? row30129Orientation.signs box30129_5_gram41_run0 0 0 4 5 (69132184190016) false = box30129_5_gram41_left := by decide +kernel

private def box30129_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram41_run0 0 0 4 5 (69132184190016) true).map Grid.toRows)
private def box30129_5_gram41_right : Option (Grid 12) := box30129_5_gram41_rightRows.map Grid.ofRows
private theorem box30129_5_gram41_right_eq : splitChild? row30129Orientation.signs box30129_5_gram41_run0 0 0 4 5 (69132184190016) true = box30129_5_gram41_right := by decide +kernel

private def box30129_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram41_left.bind (run row30129Orientation.signs 11 0x74b5748587b475b4b784b754875454b9b495b4857594))).map Grid.toRows)
private def box30129_5_gram42_run0 : Option (Grid 12) := box30129_5_gram42_run0Rows.map Grid.ofRows
private theorem box30129_5_gram42_run0_eq : (box30129_5_gram41_left.bind (run row30129Orientation.signs 11 0x74b5748587b475b4b784b754875454b9b495b4857594)) = box30129_5_gram42_run0 := by decide +kernel

private theorem box30129_5_gram42_run : box30129_5_gram41_left.bind (run row30129Orientation.signs 11 0x74b5748587b475b4b784b754875454b9b495b4857594) = box30129_5_gram42_run0 :=
  box30129_5_gram42_run0_eq

def box30129_5_gram42 : Tree 12 := .close 11 0x74b5748587b475b4b784b754875454b9b495b4857594
private theorem box30129_5_gram42_checked : box30129_5_gram42.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram41_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram42_run (by decide +kernel)

private def box30129_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram41_right.bind (run row30129Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30129_5_gram43_run0 : Option (Grid 12) := box30129_5_gram43_run0Rows.map Grid.ofRows
private theorem box30129_5_gram43_run0_eq : (box30129_5_gram41_right.bind (run row30129Orientation.signs 1 0x9154)) = box30129_5_gram43_run0 := by decide +kernel

private theorem box30129_5_gram43_run : box30129_5_gram41_right.bind (run row30129Orientation.signs 1 0x9154) = box30129_5_gram43_run0 :=
  box30129_5_gram43_run0_eq

private def box30129_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram43_run0 0 0 2 8 (-168389833083593) false).map Grid.toRows)
private def box30129_5_gram43_left : Option (Grid 12) := box30129_5_gram43_leftRows.map Grid.ofRows
private theorem box30129_5_gram43_left_eq : splitChild? row30129Orientation.signs box30129_5_gram43_run0 0 0 2 8 (-168389833083593) false = box30129_5_gram43_left := by decide +kernel

private def box30129_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_5_gram43_run0 0 0 2 8 (-168389833083593) true).map Grid.toRows)
private def box30129_5_gram43_right : Option (Grid 12) := box30129_5_gram43_rightRows.map Grid.ofRows
private theorem box30129_5_gram43_right_eq : splitChild? row30129Orientation.signs box30129_5_gram43_run0 0 0 2 8 (-168389833083593) true = box30129_5_gram43_right := by decide +kernel

private def box30129_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram43_left.bind (run row30129Orientation.signs 8 0x865265b865828562865265b885628652))).map Grid.toRows)
private def box30129_5_gram44_run0 : Option (Grid 12) := box30129_5_gram44_run0Rows.map Grid.ofRows
private theorem box30129_5_gram44_run0_eq : (box30129_5_gram43_left.bind (run row30129Orientation.signs 8 0x865265b865828562865265b885628652)) = box30129_5_gram44_run0 := by decide +kernel

private theorem box30129_5_gram44_run : box30129_5_gram43_left.bind (run row30129Orientation.signs 8 0x865265b865828562865265b885628652) = box30129_5_gram44_run0 :=
  box30129_5_gram44_run0_eq

def box30129_5_gram44 : Tree 12 := .close 8 0x865265b865828562865265b885628652
private theorem box30129_5_gram44_checked : box30129_5_gram44.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram43_left = true :=
  Tree.checkToFrom_close_eq box30129_5_gram44_run (by decide +kernel)

private def box30129_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram43_right.bind (run row30129Orientation.signs 32 0x654161ba65b864b8b1a6ba8686b5a685b18565828562865261526142425165b864b842b8b58686b5b485b285b1942194658285628652425186b5219465828562865242b8b28686b5b48565828562865286b5b285a68265828562865286b565828562865286b56582865286b56582))).map Grid.toRows)
private def box30129_5_gram45_run0 : Option (Grid 12) := box30129_5_gram45_run0Rows.map Grid.ofRows
private theorem box30129_5_gram45_run0_eq : (box30129_5_gram43_right.bind (run row30129Orientation.signs 32 0x654161ba65b864b8b1a6ba8686b5a685b18565828562865261526142425165b864b842b8b58686b5b485b285b1942194658285628652425186b5219465828562865242b8b28686b5b48565828562865286b5b285a68265828562865286b565828562865286b56582865286b56582)) = box30129_5_gram45_run0 := by decide +kernel

private def box30129_5_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_5_gram45_run0.bind (run row30129Orientation.signs 23 0x654161ba65b864b8b1a6ba8686b5a685b18565828562865261526142425165b864b842b8b58686b5b485b285b194))).map Grid.toRows)
private def box30129_5_gram45_run32 : Option (Grid 12) := box30129_5_gram45_run32Rows.map Grid.ofRows
private theorem box30129_5_gram45_run32_eq : (box30129_5_gram45_run0.bind (run row30129Orientation.signs 23 0x654161ba65b864b8b1a6ba8686b5a685b18565828562865261526142425165b864b842b8b58686b5b485b285b194)) = box30129_5_gram45_run32 := by decide +kernel

private theorem box30129_5_gram45_run : box30129_5_gram43_right.bind (run row30129Orientation.signs 55 0x654161ba65b864b8b1a6ba8686b5a685b18565828562865261526142425165b864b842b8b58686b5b485b285b1942194658285628652425186b5219465828562865242b8b28686b5b48565828562865286b5b285a68265828562865286b565828562865286b56582865286b56582) = box30129_5_gram45_run32 :=
  run_from_eq row30129Orientation.signs 32 23 0x654161ba65b864b8b1a6ba8686b5a685b18565828562865261526142425165b864b842b8b58686b5b485b285b1942194658285628652425186b5219465828562865242b8b28686b5b48565828562865286b5b285a68265828562865286b565828562865286b56582865286b56582 box30129_5_gram45_run0_eq (box30129_5_gram45_run32_eq)

def box30129_5_gram45 : Tree 12 := .close 55 0x654161ba65b864b8b1a6ba8686b5a685b18565828562865261526142425165b864b842b8b58686b5b485b285b1942194658285628652425186b5219465828562865242b8b28686b5b48565828562865286b5b285a68265828562865286b565828562865286b56582865286b56582
private theorem box30129_5_gram45_checked : box30129_5_gram45.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box30129_5_gram45_run (by decide +kernel)

def box30129_5_gram43 : Tree 12 := .split 1 0x9154 2 8 (-168389833083593) box30129_5_gram44 box30129_5_gram45
private theorem box30129_5_gram43_checked : box30129_5_gram43.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram43_run box30129_5_gram43_left_eq box30129_5_gram43_right_eq box30129_5_gram44_checked box30129_5_gram45_checked

def box30129_5_gram41 : Tree 12 := .split 1 0x8652 4 5 (69132184190016) box30129_5_gram42 box30129_5_gram43
theorem box30129_5_gram41_checked : box30129_5_gram41.checkToFrom row30129Orientation.signs (fun _ => false) box30129_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box30129_5_gram41_run box30129_5_gram41_left_eq box30129_5_gram41_right_eq box30129_5_gram42_checked box30129_5_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
