module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.Bounds

/-! # Gram checks for row 30129 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_7_gram35_run : box30129_7_gram3_right.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram3_right :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram3_right

private def box30129_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram3_right 0 0 4 5 (70838004121503) false).map Grid.toRows)
private def box30129_7_gram35_left : Option (Grid 12) := box30129_7_gram35_leftRows.map Grid.ofRows
private theorem box30129_7_gram35_left_eq : splitChild? row30129Orientation.signs box30129_7_gram3_right 0 0 4 5 (70838004121503) false = box30129_7_gram35_left := by decide +kernel

private def box30129_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram3_right 0 0 4 5 (70838004121503) true).map Grid.toRows)
private def box30129_7_gram35_right : Option (Grid 12) := box30129_7_gram35_rightRows.map Grid.ofRows
private theorem box30129_7_gram35_right_eq : splitChild? row30129Orientation.signs box30129_7_gram3_right 0 0 4 5 (70838004121503) true = box30129_7_gram35_right := by decide +kernel

private def box30129_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram35_left.bind (run row30129Orientation.signs 13 0x875487b974b9b48798b475b4b784b754875454b9b495b4857594))).map Grid.toRows)
private def box30129_7_gram36_run0 : Option (Grid 12) := box30129_7_gram36_run0Rows.map Grid.ofRows
private theorem box30129_7_gram36_run0_eq : (box30129_7_gram35_left.bind (run row30129Orientation.signs 13 0x875487b974b9b48798b475b4b784b754875454b9b495b4857594)) = box30129_7_gram36_run0 := by decide +kernel

private theorem box30129_7_gram36_run : box30129_7_gram35_left.bind (run row30129Orientation.signs 13 0x875487b974b9b48798b475b4b784b754875454b9b495b4857594) = box30129_7_gram36_run0 :=
  box30129_7_gram36_run0_eq

def box30129_7_gram36 : Tree 12 := .close 13 0x875487b974b9b48798b475b4b784b754875454b9b495b4857594
private theorem box30129_7_gram36_checked : box30129_7_gram36.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram36_run (by decide +kernel)

private theorem box30129_7_gram37_run : box30129_7_gram35_right.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram35_right :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram35_right

private def box30129_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram35_right 0 0 2 8 (-169868133004791) false).map Grid.toRows)
private def box30129_7_gram37_left : Option (Grid 12) := box30129_7_gram37_leftRows.map Grid.ofRows
private theorem box30129_7_gram37_left_eq : splitChild? row30129Orientation.signs box30129_7_gram35_right 0 0 2 8 (-169868133004791) false = box30129_7_gram37_left := by decide +kernel

private def box30129_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram35_right 0 0 2 8 (-169868133004791) true).map Grid.toRows)
private def box30129_7_gram37_right : Option (Grid 12) := box30129_7_gram37_rightRows.map Grid.ofRows
private theorem box30129_7_gram37_right_eq : splitChild? row30129Orientation.signs box30129_7_gram35_right 0 0 2 8 (-169868133004791) true = box30129_7_gram37_right := by decide +kernel

private def box30129_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram37_left.bind (run row30129Orientation.signs 10 0x865265b886b56582856265b88652658285628652))).map Grid.toRows)
private def box30129_7_gram38_run0 : Option (Grid 12) := box30129_7_gram38_run0Rows.map Grid.ofRows
private theorem box30129_7_gram38_run0_eq : (box30129_7_gram37_left.bind (run row30129Orientation.signs 10 0x865265b886b56582856265b88652658285628652)) = box30129_7_gram38_run0 := by decide +kernel

private theorem box30129_7_gram38_run : box30129_7_gram37_left.bind (run row30129Orientation.signs 10 0x865265b886b56582856265b88652658285628652) = box30129_7_gram38_run0 :=
  box30129_7_gram38_run0_eq

def box30129_7_gram38 : Tree 12 := .close 10 0x865265b886b56582856265b88652658285628652
private theorem box30129_7_gram38_checked : box30129_7_gram38.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram38_run (by decide +kernel)

private def box30129_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram37_right.bind (run row30129Orientation.signs 28 0x42b8b28686b5b485b2856582856286b56582856286b56582856286b56582856286b56582856286b56582865286b56582865286b565828652))).map Grid.toRows)
private def box30129_7_gram39_run0 : Option (Grid 12) := box30129_7_gram39_run0Rows.map Grid.ofRows
private theorem box30129_7_gram39_run0_eq : (box30129_7_gram37_right.bind (run row30129Orientation.signs 28 0x42b8b28686b5b485b2856582856286b56582856286b56582856286b56582856286b56582856286b56582865286b56582865286b565828652)) = box30129_7_gram39_run0 := by decide +kernel

private theorem box30129_7_gram39_run : box30129_7_gram37_right.bind (run row30129Orientation.signs 28 0x42b8b28686b5b485b2856582856286b56582856286b56582856286b56582856286b56582856286b56582865286b56582865286b565828652) = box30129_7_gram39_run0 :=
  box30129_7_gram39_run0_eq

private def box30129_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram39_run0 0 0 4 5 (93488898500248) false).map Grid.toRows)
private def box30129_7_gram39_left : Option (Grid 12) := box30129_7_gram39_leftRows.map Grid.ofRows
private theorem box30129_7_gram39_left_eq : splitChild? row30129Orientation.signs box30129_7_gram39_run0 0 0 4 5 (93488898500248) false = box30129_7_gram39_left := by decide +kernel

private def box30129_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram39_run0 0 0 4 5 (93488898500248) true).map Grid.toRows)
private def box30129_7_gram39_right : Option (Grid 12) := box30129_7_gram39_rightRows.map Grid.ofRows
private theorem box30129_7_gram39_right_eq : splitChild? row30129Orientation.signs box30129_7_gram39_run0 0 0 4 5 (93488898500248) true = box30129_7_gram39_right := by decide +kernel

private def box30129_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram39_left.bind (run row30129Orientation.signs 32 0x86b565828562865286b565828562865286b565828562865286b565828562865286b565828562865286b56582856286b565828562865286b56582856286b5658285628652425186b5219465828562425142b886b5b495b485b285219491546582856286524251))).map Grid.toRows)
private def box30129_7_gram40_run0 : Option (Grid 12) := box30129_7_gram40_run0Rows.map Grid.ofRows
private theorem box30129_7_gram40_run0_eq : (box30129_7_gram39_left.bind (run row30129Orientation.signs 32 0x86b565828562865286b565828562865286b565828562865286b565828562865286b565828562865286b56582856286b565828562865286b56582856286b5658285628652425186b5219465828562425142b886b5b495b485b285219491546582856286524251)) = box30129_7_gram40_run0 := by decide +kernel

private def box30129_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram40_run0.bind (run row30129Orientation.signs 19 0x86b565828562865286b565828562865286b565828562865286b565828562865286b565828562))).map Grid.toRows)
private def box30129_7_gram40_run32 : Option (Grid 12) := box30129_7_gram40_run32Rows.map Grid.ofRows
private theorem box30129_7_gram40_run32_eq : (box30129_7_gram40_run0.bind (run row30129Orientation.signs 19 0x86b565828562865286b565828562865286b565828562865286b565828562865286b565828562)) = box30129_7_gram40_run32 := by decide +kernel

private theorem box30129_7_gram40_run : box30129_7_gram39_left.bind (run row30129Orientation.signs 51 0x86b565828562865286b565828562865286b565828562865286b565828562865286b565828562865286b56582856286b565828562865286b56582856286b5658285628652425186b5219465828562425142b886b5b495b485b285219491546582856286524251) = box30129_7_gram40_run32 :=
  run_from_eq row30129Orientation.signs 32 19 0x86b565828562865286b565828562865286b565828562865286b565828562865286b565828562865286b56582856286b565828562865286b56582856286b5658285628652425186b5219465828562425142b886b5b495b485b285219491546582856286524251 box30129_7_gram40_run0_eq (box30129_7_gram40_run32_eq)

private def box30129_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram40_run32 0 0 2 8 (-151430514310198) false).map Grid.toRows)
private def box30129_7_gram40_left : Option (Grid 12) := box30129_7_gram40_leftRows.map Grid.ofRows
private theorem box30129_7_gram40_left_eq : splitChild? row30129Orientation.signs box30129_7_gram40_run32 0 0 2 8 (-151430514310198) false = box30129_7_gram40_left := by decide +kernel

private def box30129_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram40_run32 0 0 2 8 (-151430514310198) true).map Grid.toRows)
private def box30129_7_gram40_right : Option (Grid 12) := box30129_7_gram40_rightRows.map Grid.ofRows
private theorem box30129_7_gram40_right_eq : splitChild? row30129Orientation.signs box30129_7_gram40_run32 0 0 2 8 (-151430514310198) true = box30129_7_gram40_right := by decide +kernel

private def box30129_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram40_left.bind (run row30129Orientation.signs 4 0x86b5658285628652))).map Grid.toRows)
private def box30129_7_gram41_run0 : Option (Grid 12) := box30129_7_gram41_run0Rows.map Grid.ofRows
private theorem box30129_7_gram41_run0_eq : (box30129_7_gram40_left.bind (run row30129Orientation.signs 4 0x86b5658285628652)) = box30129_7_gram41_run0 := by decide +kernel

private theorem box30129_7_gram41_run : box30129_7_gram40_left.bind (run row30129Orientation.signs 4 0x86b5658285628652) = box30129_7_gram41_run0 :=
  box30129_7_gram41_run0_eq

def box30129_7_gram41 : Tree 12 := .close 4 0x86b5658285628652
private theorem box30129_7_gram41_checked : box30129_7_gram41.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram41_run (by decide +kernel)

private def box30129_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram40_right.bind (run row30129Orientation.signs 11 0x54b2b492b45242b8b586b28686b5b285658285628652))).map Grid.toRows)
private def box30129_7_gram42_run0 : Option (Grid 12) := box30129_7_gram42_run0Rows.map Grid.ofRows
private theorem box30129_7_gram42_run0_eq : (box30129_7_gram40_right.bind (run row30129Orientation.signs 11 0x54b2b492b45242b8b586b28686b5b285658285628652)) = box30129_7_gram42_run0 := by decide +kernel

private theorem box30129_7_gram42_run : box30129_7_gram40_right.bind (run row30129Orientation.signs 11 0x54b2b492b45242b8b586b28686b5b285658285628652) = box30129_7_gram42_run0 :=
  box30129_7_gram42_run0_eq

def box30129_7_gram42 : Tree 12 := .close 11 0x54b2b492b45242b8b586b28686b5b285658285628652
private theorem box30129_7_gram42_checked : box30129_7_gram42.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram42_run (by decide +kernel)

def box30129_7_gram40 : Tree 12 := .split 51 0x86b565828562865286b565828562865286b565828562865286b565828562865286b565828562865286b56582856286b565828562865286b56582856286b5658285628652425186b5219465828562425142b886b5b495b485b285219491546582856286524251 2 8 (-151430514310198) box30129_7_gram41 box30129_7_gram42
private theorem box30129_7_gram40_checked : box30129_7_gram40.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram40_run box30129_7_gram40_left_eq box30129_7_gram40_right_eq box30129_7_gram41_checked box30129_7_gram42_checked

private def box30129_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram39_right.bind (run row30129Orientation.signs 21 0x86b565828562865286b5658285628652425186b5219465828562865242b886b5b4859154658285628652))).map Grid.toRows)
private def box30129_7_gram43_run0 : Option (Grid 12) := box30129_7_gram43_run0Rows.map Grid.ofRows
private theorem box30129_7_gram43_run0_eq : (box30129_7_gram39_right.bind (run row30129Orientation.signs 21 0x86b565828562865286b5658285628652425186b5219465828562865242b886b5b4859154658285628652)) = box30129_7_gram43_run0 := by decide +kernel

private theorem box30129_7_gram43_run : box30129_7_gram39_right.bind (run row30129Orientation.signs 21 0x86b565828562865286b5658285628652425186b5219465828562865242b886b5b4859154658285628652) = box30129_7_gram43_run0 :=
  box30129_7_gram43_run0_eq

private def box30129_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram43_run0 0 0 2 8 (-151430514310198) false).map Grid.toRows)
private def box30129_7_gram43_left : Option (Grid 12) := box30129_7_gram43_leftRows.map Grid.ofRows
private theorem box30129_7_gram43_left_eq : splitChild? row30129Orientation.signs box30129_7_gram43_run0 0 0 2 8 (-151430514310198) false = box30129_7_gram43_left := by decide +kernel

private def box30129_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram43_run0 0 0 2 8 (-151430514310198) true).map Grid.toRows)
private def box30129_7_gram43_right : Option (Grid 12) := box30129_7_gram43_rightRows.map Grid.ofRows
private theorem box30129_7_gram43_right_eq : splitChild? row30129Orientation.signs box30129_7_gram43_run0 0 0 2 8 (-151430514310198) true = box30129_7_gram43_right := by decide +kernel

private def box30129_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram43_left.bind (run row30129Orientation.signs 4 0x86b5658285628652))).map Grid.toRows)
private def box30129_7_gram44_run0 : Option (Grid 12) := box30129_7_gram44_run0Rows.map Grid.ofRows
private theorem box30129_7_gram44_run0_eq : (box30129_7_gram43_left.bind (run row30129Orientation.signs 4 0x86b5658285628652)) = box30129_7_gram44_run0 := by decide +kernel

private theorem box30129_7_gram44_run : box30129_7_gram43_left.bind (run row30129Orientation.signs 4 0x86b5658285628652) = box30129_7_gram44_run0 :=
  box30129_7_gram44_run0_eq

def box30129_7_gram44 : Tree 12 := .close 4 0x86b5658285628652
private theorem box30129_7_gram44_checked : box30129_7_gram44.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram43_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram44_run (by decide +kernel)

private def box30129_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram43_right.bind (run row30129Orientation.signs 11 0x42b8b495b485b2858562b586b28686b5658285628652))).map Grid.toRows)
private def box30129_7_gram45_run0 : Option (Grid 12) := box30129_7_gram45_run0Rows.map Grid.ofRows
private theorem box30129_7_gram45_run0_eq : (box30129_7_gram43_right.bind (run row30129Orientation.signs 11 0x42b8b495b485b2858562b586b28686b5658285628652)) = box30129_7_gram45_run0 := by decide +kernel

private theorem box30129_7_gram45_run : box30129_7_gram43_right.bind (run row30129Orientation.signs 11 0x42b8b495b485b2858562b586b28686b5658285628652) = box30129_7_gram45_run0 :=
  box30129_7_gram45_run0_eq

def box30129_7_gram45 : Tree 12 := .close 11 0x42b8b495b485b2858562b586b28686b5658285628652
private theorem box30129_7_gram45_checked : box30129_7_gram45.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram45_run (by decide +kernel)

def box30129_7_gram43 : Tree 12 := .split 21 0x86b565828562865286b5658285628652425186b5219465828562865242b886b5b4859154658285628652 2 8 (-151430514310198) box30129_7_gram44 box30129_7_gram45
private theorem box30129_7_gram43_checked : box30129_7_gram43.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram43_run box30129_7_gram43_left_eq box30129_7_gram43_right_eq box30129_7_gram44_checked box30129_7_gram45_checked

def box30129_7_gram39 : Tree 12 := .split 28 0x42b8b28686b5b485b2856582856286b56582856286b56582856286b56582856286b56582856286b56582865286b56582865286b565828652 4 5 (93488898500248) box30129_7_gram40 box30129_7_gram43
private theorem box30129_7_gram39_checked : box30129_7_gram39.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram37_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram39_run box30129_7_gram39_left_eq box30129_7_gram39_right_eq box30129_7_gram40_checked box30129_7_gram43_checked

def box30129_7_gram37 : Tree 12 := .split 0 0x0 2 8 (-169868133004791) box30129_7_gram38 box30129_7_gram39
private theorem box30129_7_gram37_checked : box30129_7_gram37.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram37_run box30129_7_gram37_left_eq box30129_7_gram37_right_eq box30129_7_gram38_checked box30129_7_gram39_checked

def box30129_7_gram35 : Tree 12 := .split 0 0x0 4 5 (70838004121503) box30129_7_gram36 box30129_7_gram37
theorem box30129_7_gram35_checked : box30129_7_gram35.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram35_run box30129_7_gram35_left_eq box30129_7_gram35_right_eq box30129_7_gram36_checked box30129_7_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
