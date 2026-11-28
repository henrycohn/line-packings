module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box09.Bounds

/-! # Gram checks for row 11156 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11156_9_gram1_run : box11156_9_gram0_left.bind (run row11156Orientation.signs 0 0x0) = box11156_9_gram0_left :=
  run_from_zero row11156Orientation.signs 0 box11156_9_gram0_left

private def box11156_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram0_left 0 0 3 4 (103172542534525) false).map Grid.toRows)
private def box11156_9_gram1_left : Option (Grid 12) := box11156_9_gram1_leftRows.map Grid.ofRows
private theorem box11156_9_gram1_left_eq : splitChild? row11156Orientation.signs box11156_9_gram0_left 0 0 3 4 (103172542534525) false = box11156_9_gram1_left := by decide +kernel

private def box11156_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram0_left 0 0 3 4 (103172542534525) true).map Grid.toRows)
private def box11156_9_gram1_right : Option (Grid 12) := box11156_9_gram1_rightRows.map Grid.ofRows
private theorem box11156_9_gram1_right_eq : splitChild? row11156Orientation.signs box11156_9_gram0_left 0 0 3 4 (103172542534525) true = box11156_9_gram1_right := by decide +kernel

private def box11156_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram1_left.bind (run row11156Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11156_9_gram2_run0 : Option (Grid 12) := box11156_9_gram2_run0Rows.map Grid.ofRows
private theorem box11156_9_gram2_run0_eq : (box11156_9_gram1_left.bind (run row11156Orientation.signs 1 0x3210)) = box11156_9_gram2_run0 := by decide +kernel

private theorem box11156_9_gram2_run : box11156_9_gram1_left.bind (run row11156Orientation.signs 1 0x3210) = box11156_9_gram2_run0 :=
  box11156_9_gram2_run0_eq

private def box11156_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram2_run0 0 0 3 6 (68442217470092) false).map Grid.toRows)
private def box11156_9_gram2_left : Option (Grid 12) := box11156_9_gram2_leftRows.map Grid.ofRows
private theorem box11156_9_gram2_left_eq : splitChild? row11156Orientation.signs box11156_9_gram2_run0 0 0 3 6 (68442217470092) false = box11156_9_gram2_left := by decide +kernel

private def box11156_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram2_run0 0 0 3 6 (68442217470092) true).map Grid.toRows)
private def box11156_9_gram2_right : Option (Grid 12) := box11156_9_gram2_rightRows.map Grid.ofRows
private theorem box11156_9_gram2_right_eq : splitChild? row11156Orientation.signs box11156_9_gram2_run0 0 0 3 6 (68442217470092) true = box11156_9_gram2_right := by decide +kernel

private theorem box11156_9_gram3_run : box11156_9_gram2_left.bind (run row11156Orientation.signs 0 0x0) = box11156_9_gram2_left :=
  run_from_zero row11156Orientation.signs 0 box11156_9_gram2_left

private def box11156_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram2_left 0 0 3 4 (63244974698219) false).map Grid.toRows)
private def box11156_9_gram3_left : Option (Grid 12) := box11156_9_gram3_leftRows.map Grid.ofRows
private theorem box11156_9_gram3_left_eq : splitChild? row11156Orientation.signs box11156_9_gram2_left 0 0 3 4 (63244974698219) false = box11156_9_gram3_left := by decide +kernel

private def box11156_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram2_left 0 0 3 4 (63244974698219) true).map Grid.toRows)
private def box11156_9_gram3_right : Option (Grid 12) := box11156_9_gram3_rightRows.map Grid.ofRows
private theorem box11156_9_gram3_right_eq : splitChild? row11156Orientation.signs box11156_9_gram2_left 0 0 3 4 (63244974698219) true = box11156_9_gram3_right := by decide +kernel

private theorem box11156_9_gram4_run : box11156_9_gram3_left.bind (run row11156Orientation.signs 0 0x0) = box11156_9_gram3_left :=
  run_from_zero row11156Orientation.signs 0 box11156_9_gram3_left

private def box11156_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram3_left 0 0 3 6 (45879812166003) false).map Grid.toRows)
private def box11156_9_gram4_left : Option (Grid 12) := box11156_9_gram4_leftRows.map Grid.ofRows
private theorem box11156_9_gram4_left_eq : splitChild? row11156Orientation.signs box11156_9_gram3_left 0 0 3 6 (45879812166003) false = box11156_9_gram4_left := by decide +kernel

private def box11156_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram3_left 0 0 3 6 (45879812166003) true).map Grid.toRows)
private def box11156_9_gram4_right : Option (Grid 12) := box11156_9_gram4_rightRows.map Grid.ofRows
private theorem box11156_9_gram4_right_eq : splitChild? row11156Orientation.signs box11156_9_gram3_left 0 0 3 6 (45879812166003) true = box11156_9_gram4_right := by decide +kernel

private def box11156_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram4_left.bind (run row11156Orientation.signs 2 0x91439364))).map Grid.toRows)
private def box11156_9_gram5_run0 : Option (Grid 12) := box11156_9_gram5_run0Rows.map Grid.ofRows
private theorem box11156_9_gram5_run0_eq : (box11156_9_gram4_left.bind (run row11156Orientation.signs 2 0x91439364)) = box11156_9_gram5_run0 := by decide +kernel

private theorem box11156_9_gram5_run : box11156_9_gram4_left.bind (run row11156Orientation.signs 2 0x91439364) = box11156_9_gram5_run0 :=
  box11156_9_gram5_run0_eq

private def box11156_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram5_run0 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11156_9_gram5_left : Option (Grid 12) := box11156_9_gram5_leftRows.map Grid.ofRows
private theorem box11156_9_gram5_left_eq : splitChild? row11156Orientation.signs box11156_9_gram5_run0 0 0 3 4 (43281190780066) false = box11156_9_gram5_left := by decide +kernel

private def box11156_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram5_run0 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11156_9_gram5_right : Option (Grid 12) := box11156_9_gram5_rightRows.map Grid.ofRows
private theorem box11156_9_gram5_right_eq : splitChild? row11156Orientation.signs box11156_9_gram5_run0 0 0 3 4 (43281190780066) true = box11156_9_gram5_right := by decide +kernel

private def box11156_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram5_left.bind (run row11156Orientation.signs 24 0xa361a641a631a690a130a398a198a09881939043934190316031a340a098a39493649164814361439043634190414031))).map Grid.toRows)
private def box11156_9_gram6_run0 : Option (Grid 12) := box11156_9_gram6_run0Rows.map Grid.ofRows
private theorem box11156_9_gram6_run0_eq : (box11156_9_gram5_left.bind (run row11156Orientation.signs 24 0xa361a641a631a690a130a398a198a09881939043934190316031a340a098a39493649164814361439043634190414031)) = box11156_9_gram6_run0 := by decide +kernel

private theorem box11156_9_gram6_run : box11156_9_gram5_left.bind (run row11156Orientation.signs 24 0xa361a641a631a690a130a398a198a09881939043934190316031a340a098a39493649164814361439043634190414031) = box11156_9_gram6_run0 :=
  box11156_9_gram6_run0_eq

def box11156_9_gram6 : Tree 12 := .close 24 0xa361a641a631a690a130a398a198a09881939043934190316031a340a098a39493649164814361439043634190414031
private theorem box11156_9_gram6_checked : box11156_9_gram6.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box11156_9_gram6_run (by decide +kernel)

private def box11156_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram5_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031))).map Grid.toRows)
private def box11156_9_gram7_run0 : Option (Grid 12) := box11156_9_gram7_run0Rows.map Grid.ofRows
private theorem box11156_9_gram7_run0_eq : (box11156_9_gram5_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031)) = box11156_9_gram7_run0 := by decide +kernel

private theorem box11156_9_gram7_run : box11156_9_gram5_right.bind (run row11156Orientation.signs 9 0xa398a341a340a140a0989364904390414031) = box11156_9_gram7_run0 :=
  box11156_9_gram7_run0_eq

def box11156_9_gram7 : Tree 12 := .close 9 0xa398a341a340a140a0989364904390414031
private theorem box11156_9_gram7_checked : box11156_9_gram7.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram7_run (by decide +kernel)

def box11156_9_gram5 : Tree 12 := .split 2 0x91439364 3 4 (43281190780066) box11156_9_gram6 box11156_9_gram7
private theorem box11156_9_gram5_checked : box11156_9_gram5.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram5_run box11156_9_gram5_left_eq box11156_9_gram5_right_eq box11156_9_gram6_checked box11156_9_gram7_checked

private def box11156_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram4_right.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_9_gram8_run0 : Option (Grid 12) := box11156_9_gram8_run0Rows.map Grid.ofRows
private theorem box11156_9_gram8_run0_eq : (box11156_9_gram4_right.bind (run row11156Orientation.signs 1 0x9364)) = box11156_9_gram8_run0 := by decide +kernel

private theorem box11156_9_gram8_run : box11156_9_gram4_right.bind (run row11156Orientation.signs 1 0x9364) = box11156_9_gram8_run0 :=
  box11156_9_gram8_run0_eq

private def box11156_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram8_run0 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11156_9_gram8_left : Option (Grid 12) := box11156_9_gram8_leftRows.map Grid.ofRows
private theorem box11156_9_gram8_left_eq : splitChild? row11156Orientation.signs box11156_9_gram8_run0 0 0 3 4 (43281190780066) false = box11156_9_gram8_left := by decide +kernel

private def box11156_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram8_run0 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11156_9_gram8_right : Option (Grid 12) := box11156_9_gram8_rightRows.map Grid.ofRows
private theorem box11156_9_gram8_right_eq : splitChild? row11156Orientation.signs box11156_9_gram8_run0 0 0 3 4 (43281190780066) true = box11156_9_gram8_right := by decide +kernel

private def box11156_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram8_left.bind (run row11156Orientation.signs 13 0xa340a098619491439043903160319364914361436043a3414031))).map Grid.toRows)
private def box11156_9_gram9_run0 : Option (Grid 12) := box11156_9_gram9_run0Rows.map Grid.ofRows
private theorem box11156_9_gram9_run0_eq : (box11156_9_gram8_left.bind (run row11156Orientation.signs 13 0xa340a098619491439043903160319364914361436043a3414031)) = box11156_9_gram9_run0 := by decide +kernel

private theorem box11156_9_gram9_run : box11156_9_gram8_left.bind (run row11156Orientation.signs 13 0xa340a098619491439043903160319364914361436043a3414031) = box11156_9_gram9_run0 :=
  box11156_9_gram9_run0_eq

private def box11156_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram9_run0 0 0 3 6 (57161014818047) false).map Grid.toRows)
private def box11156_9_gram9_left : Option (Grid 12) := box11156_9_gram9_leftRows.map Grid.ofRows
private theorem box11156_9_gram9_left_eq : splitChild? row11156Orientation.signs box11156_9_gram9_run0 0 0 3 6 (57161014818047) false = box11156_9_gram9_left := by decide +kernel

private def box11156_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram9_run0 0 0 3 6 (57161014818047) true).map Grid.toRows)
private def box11156_9_gram9_right : Option (Grid 12) := box11156_9_gram9_rightRows.map Grid.ofRows
private theorem box11156_9_gram9_right_eq : splitChild? row11156Orientation.signs box11156_9_gram9_run0 0 0 3 6 (57161014818047) true = box11156_9_gram9_right := by decide +kernel

private def box11156_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram9_left.bind (run row11156Orientation.signs 32 0x5432321054ba539895a797a6b4a6b4a542a521a5b6a475a451a4a254a763a263a163a64321433240743054baa398426370634063b43260313260a340b4a5a394936474635463426340636143604360313260))).map Grid.toRows)
private def box11156_9_gram10_run0 : Option (Grid 12) := box11156_9_gram10_run0Rows.map Grid.ofRows
private theorem box11156_9_gram10_run0_eq : (box11156_9_gram9_left.bind (run row11156Orientation.signs 32 0x5432321054ba539895a797a6b4a6b4a542a521a5b6a475a451a4a254a763a263a163a64321433240743054baa398426370634063b43260313260a340b4a5a394936474635463426340636143604360313260)) = box11156_9_gram10_run0 := by decide +kernel

private def box11156_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram10_run0.bind (run row11156Orientation.signs 9 0x5432321054ba539895a797a6b4a6b4a542a5))).map Grid.toRows)
private def box11156_9_gram10_run32 : Option (Grid 12) := box11156_9_gram10_run32Rows.map Grid.ofRows
private theorem box11156_9_gram10_run32_eq : (box11156_9_gram10_run0.bind (run row11156Orientation.signs 9 0x5432321054ba539895a797a6b4a6b4a542a5)) = box11156_9_gram10_run32 := by decide +kernel

private theorem box11156_9_gram10_run : box11156_9_gram9_left.bind (run row11156Orientation.signs 41 0x5432321054ba539895a797a6b4a6b4a542a521a5b6a475a451a4a254a763a263a163a64321433240743054baa398426370634063b43260313260a340b4a5a394936474635463426340636143604360313260) = box11156_9_gram10_run32 :=
  run_from_eq row11156Orientation.signs 32 9 0x5432321054ba539895a797a6b4a6b4a542a521a5b6a475a451a4a254a763a263a163a64321433240743054baa398426370634063b43260313260a340b4a5a394936474635463426340636143604360313260 box11156_9_gram10_run0_eq (box11156_9_gram10_run32_eq)

def box11156_9_gram10 : Tree 12 := .close 41 0x5432321054ba539895a797a6b4a6b4a542a521a5b6a475a451a4a254a763a263a163a64321433240743054baa398426370634063b43260313260a340b4a5a394936474635463426340636143604360313260
private theorem box11156_9_gram10_checked : box11156_9_gram10.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box11156_9_gram10_run (by decide +kernel)

private def box11156_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram9_right.bind (run row11156Orientation.signs 24 0x3120328682a521a551a4a184a25486a3a8638463a2638163a6438243a361326054ba86a9b4a68493a163a643a3989364))).map Grid.toRows)
private def box11156_9_gram11_run0 : Option (Grid 12) := box11156_9_gram11_run0Rows.map Grid.ofRows
private theorem box11156_9_gram11_run0_eq : (box11156_9_gram9_right.bind (run row11156Orientation.signs 24 0x3120328682a521a551a4a184a25486a3a8638463a2638163a6438243a361326054ba86a9b4a68493a163a643a3989364)) = box11156_9_gram11_run0 := by decide +kernel

private theorem box11156_9_gram11_run : box11156_9_gram9_right.bind (run row11156Orientation.signs 24 0x3120328682a521a551a4a184a25486a3a8638463a2638163a6438243a361326054ba86a9b4a68493a163a643a3989364) = box11156_9_gram11_run0 :=
  box11156_9_gram11_run0_eq

def box11156_9_gram11 : Tree 12 := .close 24 0x3120328682a521a551a4a184a25486a3a8638463a2638163a6438243a361326054ba86a9b4a68493a163a643a3989364
private theorem box11156_9_gram11_checked : box11156_9_gram11.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram11_run (by decide +kernel)

def box11156_9_gram9 : Tree 12 := .split 13 0xa340a098619491439043903160319364914361436043a3414031 3 6 (57161014818047) box11156_9_gram10 box11156_9_gram11
private theorem box11156_9_gram9_checked : box11156_9_gram9.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram9_run box11156_9_gram9_left_eq box11156_9_gram9_right_eq box11156_9_gram10_checked box11156_9_gram11_checked

private def box11156_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram8_right.bind (run row11156Orientation.signs 21 0x64988496869486a384a3a643a3418490a140a398a098904380438490a340a09893648493904390414031))).map Grid.toRows)
private def box11156_9_gram12_run0 : Option (Grid 12) := box11156_9_gram12_run0Rows.map Grid.ofRows
private theorem box11156_9_gram12_run0_eq : (box11156_9_gram8_right.bind (run row11156Orientation.signs 21 0x64988496869486a384a3a643a3418490a140a398a098904380438490a340a09893648493904390414031)) = box11156_9_gram12_run0 := by decide +kernel

private theorem box11156_9_gram12_run : box11156_9_gram8_right.bind (run row11156Orientation.signs 21 0x64988496869486a384a3a643a3418490a140a398a098904380438490a340a09893648493904390414031) = box11156_9_gram12_run0 :=
  box11156_9_gram12_run0_eq

def box11156_9_gram12 : Tree 12 := .close 21 0x64988496869486a384a3a643a3418490a140a398a098904380438490a340a09893648493904390414031
private theorem box11156_9_gram12_checked : box11156_9_gram12.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram12_run (by decide +kernel)

def box11156_9_gram8 : Tree 12 := .split 1 0x9364 3 4 (43281190780066) box11156_9_gram9 box11156_9_gram12
private theorem box11156_9_gram8_checked : box11156_9_gram8.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box11156_9_gram8_run box11156_9_gram8_left_eq box11156_9_gram8_right_eq box11156_9_gram9_checked box11156_9_gram12_checked

def box11156_9_gram4 : Tree 12 := .split 0 0x0 3 6 (45879812166003) box11156_9_gram5 box11156_9_gram8
private theorem box11156_9_gram4_checked : box11156_9_gram4.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram4_run box11156_9_gram4_left_eq box11156_9_gram4_right_eq box11156_9_gram5_checked box11156_9_gram8_checked

private def box11156_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram3_right.bind (run row11156Orientation.signs 2 0xa1424031))).map Grid.toRows)
private def box11156_9_gram13_run0 : Option (Grid 12) := box11156_9_gram13_run0Rows.map Grid.ofRows
private theorem box11156_9_gram13_run0_eq : (box11156_9_gram3_right.bind (run row11156Orientation.signs 2 0xa1424031)) = box11156_9_gram13_run0 := by decide +kernel

private theorem box11156_9_gram13_run : box11156_9_gram3_right.bind (run row11156Orientation.signs 2 0xa1424031) = box11156_9_gram13_run0 :=
  box11156_9_gram13_run0_eq

private def box11156_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram13_run0 0 0 3 6 (45879812166003) false).map Grid.toRows)
private def box11156_9_gram13_left : Option (Grid 12) := box11156_9_gram13_leftRows.map Grid.ofRows
private theorem box11156_9_gram13_left_eq : splitChild? row11156Orientation.signs box11156_9_gram13_run0 0 0 3 6 (45879812166003) false = box11156_9_gram13_left := by decide +kernel

private def box11156_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram13_run0 0 0 3 6 (45879812166003) true).map Grid.toRows)
private def box11156_9_gram13_right : Option (Grid 12) := box11156_9_gram13_rightRows.map Grid.ofRows
private theorem box11156_9_gram13_right_eq : splitChild? row11156Orientation.signs box11156_9_gram13_run0 0 0 3 6 (45879812166003) true = box11156_9_gram13_right := by decide +kernel

private def box11156_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram13_left.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_9_gram14_run0 : Option (Grid 12) := box11156_9_gram14_run0Rows.map Grid.ofRows
private theorem box11156_9_gram14_run0_eq : (box11156_9_gram13_left.bind (run row11156Orientation.signs 1 0x9364)) = box11156_9_gram14_run0 := by decide +kernel

private theorem box11156_9_gram14_run : box11156_9_gram13_left.bind (run row11156Orientation.signs 1 0x9364) = box11156_9_gram14_run0 :=
  box11156_9_gram14_run0_eq

private def box11156_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram14_run0 0 0 3 4 (83208758616372) false).map Grid.toRows)
private def box11156_9_gram14_left : Option (Grid 12) := box11156_9_gram14_leftRows.map Grid.ofRows
private theorem box11156_9_gram14_left_eq : splitChild? row11156Orientation.signs box11156_9_gram14_run0 0 0 3 4 (83208758616372) false = box11156_9_gram14_left := by decide +kernel

private def box11156_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram14_run0 0 0 3 4 (83208758616372) true).map Grid.toRows)
private def box11156_9_gram14_right : Option (Grid 12) := box11156_9_gram14_rightRows.map Grid.ofRows
private theorem box11156_9_gram14_right_eq : splitChild? row11156Orientation.signs box11156_9_gram14_run0 0 0 3 4 (83208758616372) true = box11156_9_gram14_right := by decide +kernel

private def box11156_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram14_left.bind (run row11156Orientation.signs 8 0xa398a341a340a140a098904393649041))).map Grid.toRows)
private def box11156_9_gram15_run0 : Option (Grid 12) := box11156_9_gram15_run0Rows.map Grid.ofRows
private theorem box11156_9_gram15_run0_eq : (box11156_9_gram14_left.bind (run row11156Orientation.signs 8 0xa398a341a340a140a098904393649041)) = box11156_9_gram15_run0 := by decide +kernel

private theorem box11156_9_gram15_run : box11156_9_gram14_left.bind (run row11156Orientation.signs 8 0xa398a341a340a140a098904393649041) = box11156_9_gram15_run0 :=
  box11156_9_gram15_run0_eq

def box11156_9_gram15 : Tree 12 := .close 8 0xa398a341a340a140a098904393649041
private theorem box11156_9_gram15_checked : box11156_9_gram15.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box11156_9_gram15_run (by decide +kernel)

private def box11156_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram14_right.bind (run row11156Orientation.signs 12 0xa341a130a398a340a140a09893649043a341a04190414031))).map Grid.toRows)
private def box11156_9_gram16_run0 : Option (Grid 12) := box11156_9_gram16_run0Rows.map Grid.ofRows
private theorem box11156_9_gram16_run0_eq : (box11156_9_gram14_right.bind (run row11156Orientation.signs 12 0xa341a130a398a340a140a09893649043a341a04190414031)) = box11156_9_gram16_run0 := by decide +kernel

private theorem box11156_9_gram16_run : box11156_9_gram14_right.bind (run row11156Orientation.signs 12 0xa341a130a398a340a140a09893649043a341a04190414031) = box11156_9_gram16_run0 :=
  box11156_9_gram16_run0_eq

def box11156_9_gram16 : Tree 12 := .close 12 0xa341a130a398a340a140a09893649043a341a04190414031
private theorem box11156_9_gram16_checked : box11156_9_gram16.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram16_run (by decide +kernel)

def box11156_9_gram14 : Tree 12 := .split 1 0x9364 3 4 (83208758616372) box11156_9_gram15 box11156_9_gram16
private theorem box11156_9_gram14_checked : box11156_9_gram14.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram14_run box11156_9_gram14_left_eq box11156_9_gram14_right_eq box11156_9_gram15_checked box11156_9_gram16_checked

private theorem box11156_9_gram17_run : box11156_9_gram13_right.bind (run row11156Orientation.signs 0 0x0) = box11156_9_gram13_right :=
  run_from_zero row11156Orientation.signs 0 box11156_9_gram13_right

private def box11156_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram13_right 0 0 3 4 (83208758616372) false).map Grid.toRows)
private def box11156_9_gram17_left : Option (Grid 12) := box11156_9_gram17_leftRows.map Grid.ofRows
private theorem box11156_9_gram17_left_eq : splitChild? row11156Orientation.signs box11156_9_gram13_right 0 0 3 4 (83208758616372) false = box11156_9_gram17_left := by decide +kernel

private def box11156_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram13_right 0 0 3 4 (83208758616372) true).map Grid.toRows)
private def box11156_9_gram17_right : Option (Grid 12) := box11156_9_gram17_rightRows.map Grid.ofRows
private theorem box11156_9_gram17_right_eq : splitChild? row11156Orientation.signs box11156_9_gram13_right 0 0 3 4 (83208758616372) true = box11156_9_gram17_right := by decide +kernel

private def box11156_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram17_left.bind (run row11156Orientation.signs 24 0xa983a943a341a14093a8a398a098804390626032a3418490a3403240a140a09892644263924390433240936490414031))).map Grid.toRows)
private def box11156_9_gram18_run0 : Option (Grid 12) := box11156_9_gram18_run0Rows.map Grid.ofRows
private theorem box11156_9_gram18_run0_eq : (box11156_9_gram17_left.bind (run row11156Orientation.signs 24 0xa983a943a341a14093a8a398a098804390626032a3418490a3403240a140a09892644263924390433240936490414031)) = box11156_9_gram18_run0 := by decide +kernel

private theorem box11156_9_gram18_run : box11156_9_gram17_left.bind (run row11156Orientation.signs 24 0xa983a943a341a14093a8a398a098804390626032a3418490a3403240a140a09892644263924390433240936490414031) = box11156_9_gram18_run0 :=
  box11156_9_gram18_run0_eq

def box11156_9_gram18 : Tree 12 := .close 24 0xa983a943a341a14093a8a398a098804390626032a3418490a3403240a140a09892644263924390433240936490414031
private theorem box11156_9_gram18_checked : box11156_9_gram18.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box11156_9_gram18_run (by decide +kernel)

private def box11156_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram17_right.bind (run row11156Orientation.signs 32 0xa094908484a3a983a943a043804393629062a3418490324093a86094926484a3426390439062a1326032a34132402130a39893649264a2545463426392439362a34240313240))).map Grid.toRows)
private def box11156_9_gram19_run0 : Option (Grid 12) := box11156_9_gram19_run0Rows.map Grid.ofRows
private theorem box11156_9_gram19_run0_eq : (box11156_9_gram17_right.bind (run row11156Orientation.signs 32 0xa094908484a3a983a943a043804393629062a3418490324093a86094926484a3426390439062a1326032a34132402130a39893649264a2545463426392439362a34240313240)) = box11156_9_gram19_run0 := by decide +kernel

private def box11156_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram19_run0.bind (run row11156Orientation.signs 3 0xa094908484a3))).map Grid.toRows)
private def box11156_9_gram19_run32 : Option (Grid 12) := box11156_9_gram19_run32Rows.map Grid.ofRows
private theorem box11156_9_gram19_run32_eq : (box11156_9_gram19_run0.bind (run row11156Orientation.signs 3 0xa094908484a3)) = box11156_9_gram19_run32 := by decide +kernel

private theorem box11156_9_gram19_run : box11156_9_gram17_right.bind (run row11156Orientation.signs 35 0xa094908484a3a983a943a043804393629062a3418490324093a86094926484a3426390439062a1326032a34132402130a39893649264a2545463426392439362a34240313240) = box11156_9_gram19_run32 :=
  run_from_eq row11156Orientation.signs 32 3 0xa094908484a3a983a943a043804393629062a3418490324093a86094926484a3426390439062a1326032a34132402130a39893649264a2545463426392439362a34240313240 box11156_9_gram19_run0_eq (box11156_9_gram19_run32_eq)

def box11156_9_gram19 : Tree 12 := .close 35 0xa094908484a3a983a943a043804393629062a3418490324093a86094926484a3426390439062a1326032a34132402130a39893649264a2545463426392439362a34240313240
private theorem box11156_9_gram19_checked : box11156_9_gram19.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram19_run (by decide +kernel)

def box11156_9_gram17 : Tree 12 := .split 0 0x0 3 4 (83208758616372) box11156_9_gram18 box11156_9_gram19
private theorem box11156_9_gram17_checked : box11156_9_gram17.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box11156_9_gram17_run box11156_9_gram17_left_eq box11156_9_gram17_right_eq box11156_9_gram18_checked box11156_9_gram19_checked

def box11156_9_gram13 : Tree 12 := .split 2 0xa1424031 3 6 (45879812166003) box11156_9_gram14 box11156_9_gram17
private theorem box11156_9_gram13_checked : box11156_9_gram13.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box11156_9_gram13_run box11156_9_gram13_left_eq box11156_9_gram13_right_eq box11156_9_gram14_checked box11156_9_gram17_checked

def box11156_9_gram3 : Tree 12 := .split 0 0x0 3 4 (63244974698219) box11156_9_gram4 box11156_9_gram13
private theorem box11156_9_gram3_checked : box11156_9_gram3.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram3_run box11156_9_gram3_left_eq box11156_9_gram3_right_eq box11156_9_gram4_checked box11156_9_gram13_checked

private theorem box11156_9_gram20_run : box11156_9_gram2_right.bind (run row11156Orientation.signs 0 0x0) = box11156_9_gram2_right :=
  run_from_zero row11156Orientation.signs 0 box11156_9_gram2_right

private def box11156_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram2_right 0 0 3 4 (63244974698219) false).map Grid.toRows)
private def box11156_9_gram20_left : Option (Grid 12) := box11156_9_gram20_leftRows.map Grid.ofRows
private theorem box11156_9_gram20_left_eq : splitChild? row11156Orientation.signs box11156_9_gram2_right 0 0 3 4 (63244974698219) false = box11156_9_gram20_left := by decide +kernel

private def box11156_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram2_right 0 0 3 4 (63244974698219) true).map Grid.toRows)
private def box11156_9_gram20_right : Option (Grid 12) := box11156_9_gram20_rightRows.map Grid.ofRows
private theorem box11156_9_gram20_right_eq : splitChild? row11156Orientation.signs box11156_9_gram2_right 0 0 3 4 (63244974698219) true = box11156_9_gram20_right := by decide +kernel

private theorem box11156_9_gram21_run : box11156_9_gram20_left.bind (run row11156Orientation.signs 0 0x0) = box11156_9_gram20_left :=
  run_from_zero row11156Orientation.signs 0 box11156_9_gram20_left

private def box11156_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram20_left 0 0 3 6 (91004622774181) false).map Grid.toRows)
private def box11156_9_gram21_left : Option (Grid 12) := box11156_9_gram21_leftRows.map Grid.ofRows
private theorem box11156_9_gram21_left_eq : splitChild? row11156Orientation.signs box11156_9_gram20_left 0 0 3 6 (91004622774181) false = box11156_9_gram21_left := by decide +kernel

private def box11156_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram20_left 0 0 3 6 (91004622774181) true).map Grid.toRows)
private def box11156_9_gram21_right : Option (Grid 12) := box11156_9_gram21_rightRows.map Grid.ofRows
private theorem box11156_9_gram21_right_eq : splitChild? row11156Orientation.signs box11156_9_gram20_left 0 0 3 6 (91004622774181) true = box11156_9_gram21_right := by decide +kernel

private theorem box11156_9_gram22_run : box11156_9_gram21_left.bind (run row11156Orientation.signs 0 0x0) = box11156_9_gram21_left :=
  run_from_zero row11156Orientation.signs 0 box11156_9_gram21_left

private def box11156_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram21_left 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11156_9_gram22_left : Option (Grid 12) := box11156_9_gram22_leftRows.map Grid.ofRows
private theorem box11156_9_gram22_left_eq : splitChild? row11156Orientation.signs box11156_9_gram21_left 0 0 3 4 (43281190780066) false = box11156_9_gram22_left := by decide +kernel

private def box11156_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram21_left 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11156_9_gram22_right : Option (Grid 12) := box11156_9_gram22_rightRows.map Grid.ofRows
private theorem box11156_9_gram22_right_eq : splitChild? row11156Orientation.signs box11156_9_gram21_left 0 0 3 4 (43281190780066) true = box11156_9_gram22_right := by decide +kernel

private def box11156_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram22_left.bind (run row11156Orientation.signs 6 0xa09890439364a34190414031))).map Grid.toRows)
private def box11156_9_gram23_run0 : Option (Grid 12) := box11156_9_gram23_run0Rows.map Grid.ofRows
private theorem box11156_9_gram23_run0_eq : (box11156_9_gram22_left.bind (run row11156Orientation.signs 6 0xa09890439364a34190414031)) = box11156_9_gram23_run0 := by decide +kernel

private theorem box11156_9_gram23_run : box11156_9_gram22_left.bind (run row11156Orientation.signs 6 0xa09890439364a34190414031) = box11156_9_gram23_run0 :=
  box11156_9_gram23_run0_eq

private def box11156_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram23_run0 0 0 3 6 (79723420122136) false).map Grid.toRows)
private def box11156_9_gram23_left : Option (Grid 12) := box11156_9_gram23_leftRows.map Grid.ofRows
private theorem box11156_9_gram23_left_eq : splitChild? row11156Orientation.signs box11156_9_gram23_run0 0 0 3 6 (79723420122136) false = box11156_9_gram23_left := by decide +kernel

private def box11156_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram23_run0 0 0 3 6 (79723420122136) true).map Grid.toRows)
private def box11156_9_gram23_right : Option (Grid 12) := box11156_9_gram23_rightRows.map Grid.ofRows
private theorem box11156_9_gram23_right_eq : splitChild? row11156Orientation.signs box11156_9_gram23_run0 0 0 3 6 (79723420122136) true = box11156_9_gram23_right := by decide +kernel

private def box11156_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram23_left.bind (run row11156Orientation.signs 32 0x61525142213065ba54ba32b6b4a5b2a5b485a254b673b342b63254bab4a5b2a542a5b485b3a451a4a254b87387638463a263a163a6438643b342a36154ba86a9b4a6b4a542a5b6a487648463a263a643a36154ba86a9b4a6b6a4a163a6433260a3986031a3406194a084a6748493746391437430b4a593645463706360436031))).map Grid.toRows)
private def box11156_9_gram24_run0 : Option (Grid 12) := box11156_9_gram24_run0Rows.map Grid.ofRows
private theorem box11156_9_gram24_run0_eq : (box11156_9_gram23_left.bind (run row11156Orientation.signs 32 0x61525142213065ba54ba32b6b4a5b2a5b485a254b673b342b63254bab4a5b2a542a5b485b3a451a4a254b87387638463a263a163a6438643b342a36154ba86a9b4a6b4a542a5b6a487648463a263a643a36154ba86a9b4a6b6a4a163a6433260a3986031a3406194a084a6748493746391437430b4a593645463706360436031)) = box11156_9_gram24_run0 := by decide +kernel

private def box11156_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram24_run0.bind (run row11156Orientation.signs 32 0x61525142213065ba54ba32b6b4a5b2a5b485a254b673b342b63254bab4a5b2a542a5b485b3a451a4a254b87387638463a263a163a6438643b342a36154ba86a9))).map Grid.toRows)
private def box11156_9_gram24_run32 : Option (Grid 12) := box11156_9_gram24_run32Rows.map Grid.ofRows
private theorem box11156_9_gram24_run32_eq : (box11156_9_gram24_run0.bind (run row11156Orientation.signs 32 0x61525142213065ba54ba32b6b4a5b2a5b485a254b673b342b63254bab4a5b2a542a5b485b3a451a4a254b87387638463a263a163a6438643b342a36154ba86a9)) = box11156_9_gram24_run32 := by decide +kernel

private theorem box11156_9_gram24_run : box11156_9_gram23_left.bind (run row11156Orientation.signs 64 0x61525142213065ba54ba32b6b4a5b2a5b485a254b673b342b63254bab4a5b2a542a5b485b3a451a4a254b87387638463a263a163a6438643b342a36154ba86a9b4a6b4a542a5b6a487648463a263a643a36154ba86a9b4a6b6a4a163a6433260a3986031a3406194a084a6748493746391437430b4a593645463706360436031) = box11156_9_gram24_run32 :=
  run_from_eq row11156Orientation.signs 32 32 0x61525142213065ba54ba32b6b4a5b2a5b485a254b673b342b63254bab4a5b2a542a5b485b3a451a4a254b87387638463a263a163a6438643b342a36154ba86a9b4a6b4a542a5b6a487648463a263a643a36154ba86a9b4a6b6a4a163a6433260a3986031a3406194a084a6748493746391437430b4a593645463706360436031 box11156_9_gram24_run0_eq (box11156_9_gram24_run32_eq)

def box11156_9_gram24 : Tree 12 := .close 64 0x61525142213065ba54ba32b6b4a5b2a5b485a254b673b342b63254bab4a5b2a542a5b485b3a451a4a254b87387638463a263a163a6438643b342a36154ba86a9b4a6b4a542a5b6a487648463a263a643a36154ba86a9b4a6b6a4a163a6433260a3986031a3406194a084a6748493746391437430b4a593645463706360436031
private theorem box11156_9_gram24_checked : box11156_9_gram24.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box11156_9_gram24_run (by decide +kernel)

private def box11156_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram23_right.bind (run row11156Orientation.signs 9 0x6031a3406194a08484939143b4a593645463))).map Grid.toRows)
private def box11156_9_gram25_run0 : Option (Grid 12) := box11156_9_gram25_run0Rows.map Grid.ofRows
private theorem box11156_9_gram25_run0_eq : (box11156_9_gram23_right.bind (run row11156Orientation.signs 9 0x6031a3406194a08484939143b4a593645463)) = box11156_9_gram25_run0 := by decide +kernel

private theorem box11156_9_gram25_run : box11156_9_gram23_right.bind (run row11156Orientation.signs 9 0x6031a3406194a08484939143b4a593645463) = box11156_9_gram25_run0 :=
  box11156_9_gram25_run0_eq

private def box11156_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram25_run0 0 0 3 4 (33299298820990) false).map Grid.toRows)
private def box11156_9_gram25_left : Option (Grid 12) := box11156_9_gram25_leftRows.map Grid.ofRows
private theorem box11156_9_gram25_left_eq : splitChild? row11156Orientation.signs box11156_9_gram25_run0 0 0 3 4 (33299298820990) false = box11156_9_gram25_left := by decide +kernel

private def box11156_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram25_run0 0 0 3 4 (33299298820990) true).map Grid.toRows)
private def box11156_9_gram25_right : Option (Grid 12) := box11156_9_gram25_rightRows.map Grid.ofRows
private theorem box11156_9_gram25_right_eq : splitChild? row11156Orientation.signs box11156_9_gram25_run0 0 0 3 4 (33299298820990) true = box11156_9_gram25_right := by decide +kernel

private def box11156_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram25_left.bind (run row11156Orientation.signs 32 0xb762b65272b1b2717261b6216521213065ba32b6b1a6b2a5b3a451a4a164a254b483b1837183b873b673876381635143b342b63254ba86a9b4a6a296b4a5b2a5b3a4a254b6734263a943a643a2439243b3428761a361326054ba86a9b4a653a6a16484938193b673a6438143b34260313260a398a67493647463716361436043a34174314031))).map Grid.toRows)
private def box11156_9_gram26_run0 : Option (Grid 12) := box11156_9_gram26_run0Rows.map Grid.ofRows
private theorem box11156_9_gram26_run0_eq : (box11156_9_gram25_left.bind (run row11156Orientation.signs 32 0xb762b65272b1b2717261b6216521213065ba32b6b1a6b2a5b3a451a4a164a254b483b1837183b873b673876381635143b342b63254ba86a9b4a6a296b4a5b2a5b3a4a254b6734263a943a643a2439243b3428761a361326054ba86a9b4a653a6a16484938193b673a6438143b34260313260a398a67493647463716361436043a34174314031)) = box11156_9_gram26_run0 := by decide +kernel

private def box11156_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram26_run0.bind (run row11156Orientation.signs 32 0xb762b65272b1b2717261b6216521213065ba32b6b1a6b2a5b3a451a4a164a254b483b1837183b873b673876381635143b342b63254ba86a9b4a6a296b4a5b2a5b3a4a254b673))).map Grid.toRows)
private def box11156_9_gram26_run32 : Option (Grid 12) := box11156_9_gram26_run32Rows.map Grid.ofRows
private theorem box11156_9_gram26_run32_eq : (box11156_9_gram26_run0.bind (run row11156Orientation.signs 32 0xb762b65272b1b2717261b6216521213065ba32b6b1a6b2a5b3a451a4a164a254b483b1837183b873b673876381635143b342b63254ba86a9b4a6a296b4a5b2a5b3a4a254b673)) = box11156_9_gram26_run32 := by decide +kernel

private def box11156_9_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram26_run32.bind (run row11156Orientation.signs 3 0xb762b65272b1))).map Grid.toRows)
private def box11156_9_gram26_run64 : Option (Grid 12) := box11156_9_gram26_run64Rows.map Grid.ofRows
private theorem box11156_9_gram26_run64_eq : (box11156_9_gram26_run32.bind (run row11156Orientation.signs 3 0xb762b65272b1)) = box11156_9_gram26_run64 := by decide +kernel

private theorem box11156_9_gram26_run : box11156_9_gram25_left.bind (run row11156Orientation.signs 67 0xb762b65272b1b2717261b6216521213065ba32b6b1a6b2a5b3a451a4a164a254b483b1837183b873b673876381635143b342b63254ba86a9b4a6a296b4a5b2a5b3a4a254b6734263a943a643a2439243b3428761a361326054ba86a9b4a653a6a16484938193b673a6438143b34260313260a398a67493647463716361436043a34174314031) = box11156_9_gram26_run64 :=
  run_from_eq row11156Orientation.signs 32 35 0xb762b65272b1b2717261b6216521213065ba32b6b1a6b2a5b3a451a4a164a254b483b1837183b873b673876381635143b342b63254ba86a9b4a6a296b4a5b2a5b3a4a254b6734263a943a643a2439243b3428761a361326054ba86a9b4a653a6a16484938193b673a6438143b34260313260a398a67493647463716361436043a34174314031 box11156_9_gram26_run0_eq (run_from_eq row11156Orientation.signs 32 3 0xb762b65272b1b2717261b6216521213065ba32b6b1a6b2a5b3a451a4a164a254b483b1837183b873b673876381635143b342b63254ba86a9b4a6a296b4a5b2a5b3a4a254b673 box11156_9_gram26_run32_eq (box11156_9_gram26_run64_eq))

def box11156_9_gram26 : Tree 12 := .close 67 0xb762b65272b1b2717261b6216521213065ba32b6b1a6b2a5b3a451a4a164a254b483b1837183b873b673876381635143b342b63254ba86a9b4a6a296b4a5b2a5b3a4a254b6734263a943a643a2439243b3428761a361326054ba86a9b4a653a6a16484938193b673a6438143b34260313260a398a67493647463716361436043a34174314031
private theorem box11156_9_gram26_checked : box11156_9_gram26.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box11156_9_gram26_run (by decide +kernel)

private def box11156_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram25_right.bind (run row11156Orientation.signs 12 0x32b7b2a5a2637263a243b342a3413240a140a39893644031))).map Grid.toRows)
private def box11156_9_gram27_run0 : Option (Grid 12) := box11156_9_gram27_run0Rows.map Grid.ofRows
private theorem box11156_9_gram27_run0_eq : (box11156_9_gram25_right.bind (run row11156Orientation.signs 12 0x32b7b2a5a2637263a243b342a3413240a140a39893644031)) = box11156_9_gram27_run0 := by decide +kernel

private theorem box11156_9_gram27_run : box11156_9_gram25_right.bind (run row11156Orientation.signs 12 0x32b7b2a5a2637263a243b342a3413240a140a39893644031) = box11156_9_gram27_run0 :=
  box11156_9_gram27_run0_eq

def box11156_9_gram27 : Tree 12 := .close 12 0x32b7b2a5a2637263a243b342a3413240a140a39893644031
private theorem box11156_9_gram27_checked : box11156_9_gram27.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram27_run (by decide +kernel)

def box11156_9_gram25 : Tree 12 := .split 9 0x6031a3406194a08484939143b4a593645463 3 4 (33299298820990) box11156_9_gram26 box11156_9_gram27
private theorem box11156_9_gram25_checked : box11156_9_gram25.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box11156_9_gram25_run box11156_9_gram25_left_eq box11156_9_gram25_right_eq box11156_9_gram26_checked box11156_9_gram27_checked

def box11156_9_gram23 : Tree 12 := .split 6 0xa09890439364a34190414031 3 6 (79723420122136) box11156_9_gram24 box11156_9_gram25
private theorem box11156_9_gram23_checked : box11156_9_gram23.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram23_run box11156_9_gram23_left_eq box11156_9_gram23_right_eq box11156_9_gram24_checked box11156_9_gram25_checked

private def box11156_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram22_right.bind (run row11156Orientation.signs 14 0x32b7b376b6737263b342b632b4a554bab342b4323240b4a554634031))).map Grid.toRows)
private def box11156_9_gram28_run0 : Option (Grid 12) := box11156_9_gram28_run0Rows.map Grid.ofRows
private theorem box11156_9_gram28_run0_eq : (box11156_9_gram22_right.bind (run row11156Orientation.signs 14 0x32b7b376b6737263b342b632b4a554bab342b4323240b4a554634031)) = box11156_9_gram28_run0 := by decide +kernel

private theorem box11156_9_gram28_run : box11156_9_gram22_right.bind (run row11156Orientation.signs 14 0x32b7b376b6737263b342b632b4a554bab342b4323240b4a554634031) = box11156_9_gram28_run0 :=
  box11156_9_gram28_run0_eq

def box11156_9_gram28 : Tree 12 := .close 14 0x32b7b376b6737263b342b632b4a554bab342b4323240b4a554634031
private theorem box11156_9_gram28_checked : box11156_9_gram28.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram28_run (by decide +kernel)

def box11156_9_gram22 : Tree 12 := .split 0 0x0 3 4 (43281190780066) box11156_9_gram23 box11156_9_gram28
private theorem box11156_9_gram22_checked : box11156_9_gram22.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram22_run box11156_9_gram22_left_eq box11156_9_gram22_right_eq box11156_9_gram23_checked box11156_9_gram28_checked

private theorem box11156_9_gram29_run : box11156_9_gram21_right.bind (run row11156Orientation.signs 0 0x0) = box11156_9_gram21_right :=
  run_from_zero row11156Orientation.signs 0 box11156_9_gram21_right

private def box11156_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram21_right 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11156_9_gram29_left : Option (Grid 12) := box11156_9_gram29_leftRows.map Grid.ofRows
private theorem box11156_9_gram29_left_eq : splitChild? row11156Orientation.signs box11156_9_gram21_right 0 0 3 4 (43281190780066) false = box11156_9_gram29_left := by decide +kernel

private def box11156_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram21_right 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11156_9_gram29_right : Option (Grid 12) := box11156_9_gram29_rightRows.map Grid.ofRows
private theorem box11156_9_gram29_right_eq : splitChild? row11156Orientation.signs box11156_9_gram21_right 0 0 3 4 (43281190780066) true = box11156_9_gram29_right := by decide +kernel

private def box11156_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram29_left.bind (run row11156Orientation.signs 3 0x324090414031))).map Grid.toRows)
private def box11156_9_gram30_run0 : Option (Grid 12) := box11156_9_gram30_run0Rows.map Grid.ofRows
private theorem box11156_9_gram30_run0_eq : (box11156_9_gram29_left.bind (run row11156Orientation.signs 3 0x324090414031)) = box11156_9_gram30_run0 := by decide +kernel

private theorem box11156_9_gram30_run : box11156_9_gram29_left.bind (run row11156Orientation.signs 3 0x324090414031) = box11156_9_gram30_run0 :=
  box11156_9_gram30_run0_eq

private def box11156_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram30_run0 0 0 3 6 (102285825426226) false).map Grid.toRows)
private def box11156_9_gram30_left : Option (Grid 12) := box11156_9_gram30_leftRows.map Grid.ofRows
private theorem box11156_9_gram30_left_eq : splitChild? row11156Orientation.signs box11156_9_gram30_run0 0 0 3 6 (102285825426226) false = box11156_9_gram30_left := by decide +kernel

private def box11156_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram30_run0 0 0 3 6 (102285825426226) true).map Grid.toRows)
private def box11156_9_gram30_right : Option (Grid 12) := box11156_9_gram30_rightRows.map Grid.ofRows
private theorem box11156_9_gram30_right_eq : splitChild? row11156Orientation.signs box11156_9_gram30_run0 0 0 3 6 (102285825426226) true = box11156_9_gram30_right := by decide +kernel

private def box11156_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram30_left.bind (run row11156Orientation.signs 5 0xa0989043b4a593645463))).map Grid.toRows)
private def box11156_9_gram31_run0 : Option (Grid 12) := box11156_9_gram31_run0Rows.map Grid.ofRows
private theorem box11156_9_gram31_run0_eq : (box11156_9_gram30_left.bind (run row11156Orientation.signs 5 0xa0989043b4a593645463)) = box11156_9_gram31_run0 := by decide +kernel

private theorem box11156_9_gram31_run : box11156_9_gram30_left.bind (run row11156Orientation.signs 5 0xa0989043b4a593645463) = box11156_9_gram31_run0 :=
  box11156_9_gram31_run0_eq

private def box11156_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram31_run0 0 0 3 4 (33299298820990) false).map Grid.toRows)
private def box11156_9_gram31_left : Option (Grid 12) := box11156_9_gram31_leftRows.map Grid.ofRows
private theorem box11156_9_gram31_left_eq : splitChild? row11156Orientation.signs box11156_9_gram31_run0 0 0 3 4 (33299298820990) false = box11156_9_gram31_left := by decide +kernel

private def box11156_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram31_run0 0 0 3 4 (33299298820990) true).map Grid.toRows)
private def box11156_9_gram31_right : Option (Grid 12) := box11156_9_gram31_rightRows.map Grid.ofRows
private theorem box11156_9_gram31_right_eq : splitChild? row11156Orientation.signs box11156_9_gram31_run0 0 0 3 4 (33299298820990) true = box11156_9_gram31_right := by decide +kernel

private def box11156_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram31_left.bind (run row11156Orientation.signs 20 0x876486a9a6438143a398619484939143b342a3403240a084a6749364849374636543a34174314031))).map Grid.toRows)
private def box11156_9_gram32_run0 : Option (Grid 12) := box11156_9_gram32_run0Rows.map Grid.ofRows
private theorem box11156_9_gram32_run0_eq : (box11156_9_gram31_left.bind (run row11156Orientation.signs 20 0x876486a9a6438143a398619484939143b342a3403240a084a6749364849374636543a34174314031)) = box11156_9_gram32_run0 := by decide +kernel

private theorem box11156_9_gram32_run : box11156_9_gram31_left.bind (run row11156Orientation.signs 20 0x876486a9a6438143a398619484939143b342a3403240a084a6749364849374636543a34174314031) = box11156_9_gram32_run0 :=
  box11156_9_gram32_run0_eq

private def box11156_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram32_run0 0 0 3 6 (96645224100203) false).map Grid.toRows)
private def box11156_9_gram32_left : Option (Grid 12) := box11156_9_gram32_leftRows.map Grid.ofRows
private theorem box11156_9_gram32_left_eq : splitChild? row11156Orientation.signs box11156_9_gram32_run0 0 0 3 6 (96645224100203) false = box11156_9_gram32_left := by decide +kernel

private def box11156_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram32_run0 0 0 3 6 (96645224100203) true).map Grid.toRows)
private def box11156_9_gram32_right : Option (Grid 12) := box11156_9_gram32_rightRows.map Grid.ofRows
private theorem box11156_9_gram32_right_eq : splitChild? row11156Orientation.signs box11156_9_gram32_run0 0 0 3 6 (96645224100203) true = box11156_9_gram32_right := by decide +kernel

private def box11156_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram32_left.bind (run row11156Orientation.signs 32 0x42b7b476b4a5b2a5b68565a4a254b873b673a643b342a3616521217054baa2965186b476b4a5b685b873876372639243b34265212170326054ba86a9b4a65186b4a551a4a1647063a643a3617261603154baa398b4a69364a164b67374637263a64361436043))).map Grid.toRows)
private def box11156_9_gram33_run0 : Option (Grid 12) := box11156_9_gram33_run0Rows.map Grid.ofRows
private theorem box11156_9_gram33_run0_eq : (box11156_9_gram32_left.bind (run row11156Orientation.signs 32 0x42b7b476b4a5b2a5b68565a4a254b873b673a643b342a3616521217054baa2965186b476b4a5b685b873876372639243b34265212170326054ba86a9b4a65186b4a551a4a1647063a643a3617261603154baa398b4a69364a164b67374637263a64361436043)) = box11156_9_gram33_run0 := by decide +kernel

private def box11156_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram33_run0.bind (run row11156Orientation.signs 19 0x42b7b476b4a5b2a5b68565a4a254b873b673a643b342a3616521217054baa2965186b476b4a5))).map Grid.toRows)
private def box11156_9_gram33_run32 : Option (Grid 12) := box11156_9_gram33_run32Rows.map Grid.ofRows
private theorem box11156_9_gram33_run32_eq : (box11156_9_gram33_run0.bind (run row11156Orientation.signs 19 0x42b7b476b4a5b2a5b68565a4a254b873b673a643b342a3616521217054baa2965186b476b4a5)) = box11156_9_gram33_run32 := by decide +kernel

private theorem box11156_9_gram33_run : box11156_9_gram32_left.bind (run row11156Orientation.signs 51 0x42b7b476b4a5b2a5b68565a4a254b873b673a643b342a3616521217054baa2965186b476b4a5b685b873876372639243b34265212170326054ba86a9b4a65186b4a551a4a1647063a643a3617261603154baa398b4a69364a164b67374637263a64361436043) = box11156_9_gram33_run32 :=
  run_from_eq row11156Orientation.signs 32 19 0x42b7b476b4a5b2a5b68565a4a254b873b673a643b342a3616521217054baa2965186b476b4a5b685b873876372639243b34265212170326054ba86a9b4a65186b4a551a4a1647063a643a3617261603154baa398b4a69364a164b67374637263a64361436043 box11156_9_gram33_run0_eq (box11156_9_gram33_run32_eq)

def box11156_9_gram33 : Tree 12 := .close 51 0x42b7b476b4a5b2a5b68565a4a254b873b673a643b342a3616521217054baa2965186b476b4a5b685b873876372639243b34265212170326054ba86a9b4a65186b4a551a4a1647063a643a3617261603154baa398b4a69364a164b67374637263a64361436043
private theorem box11156_9_gram33_checked : box11156_9_gram33.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box11156_9_gram33_run (by decide +kernel)

private def box11156_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram32_right.bind (run row11156Orientation.signs 32 0x432042b732b732b6b476b376b2a5b685a254b873b673b342652165ba54bab4a5b2a5b485a254b6735143b34254bab476b4a5b2a5b6855384a254b873b34265ba54bab476b4a5b685b873b342b67154bab4a6b4a5b685b873b342b142b671652154bab4a6b1a65186b4a58763b6716521217054ba86a9b4a653a6b1a6518651a4a16471637063a643a243b67172616031b1a66194a3848493b673b1439143b342b4a587649364a1647463546372637163a64365436043))).map Grid.toRows)
private def box11156_9_gram34_run0 : Option (Grid 12) := box11156_9_gram34_run0Rows.map Grid.ofRows
private theorem box11156_9_gram34_run0_eq : (box11156_9_gram32_right.bind (run row11156Orientation.signs 32 0x432042b732b732b6b476b376b2a5b685a254b873b673b342652165ba54bab4a5b2a5b485a254b6735143b34254bab476b4a5b2a5b6855384a254b873b34265ba54bab476b4a5b685b873b342b67154bab4a6b4a5b685b873b342b142b671652154bab4a6b1a65186b4a58763b6716521217054ba86a9b4a653a6b1a6518651a4a16471637063a643a243b67172616031b1a66194a3848493b673b1439143b342b4a587649364a1647463546372637163a64365436043)) = box11156_9_gram34_run0 := by decide +kernel

private def box11156_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram34_run0.bind (run row11156Orientation.signs 32 0x432042b732b732b6b476b376b2a5b685a254b873b673b342652165ba54bab4a5b2a5b485a254b6735143b34254bab476b4a5b2a5b6855384a254b873b34265ba54bab476b4a5b685b873b342b67154bab4a6b4a5b685b873b342b142b671652154bab4a6b1a65186b4a58763b6716521217054ba86a9))).map Grid.toRows)
private def box11156_9_gram34_run32 : Option (Grid 12) := box11156_9_gram34_run32Rows.map Grid.ofRows
private theorem box11156_9_gram34_run32_eq : (box11156_9_gram34_run0.bind (run row11156Orientation.signs 32 0x432042b732b732b6b476b376b2a5b685a254b873b673b342652165ba54bab4a5b2a5b485a254b6735143b34254bab476b4a5b2a5b6855384a254b873b34265ba54bab476b4a5b685b873b342b67154bab4a6b4a5b685b873b342b142b671652154bab4a6b1a65186b4a58763b6716521217054ba86a9)) = box11156_9_gram34_run32 := by decide +kernel

private def box11156_9_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram34_run32.bind (run row11156Orientation.signs 27 0x432042b732b732b6b476b376b2a5b685a254b873b673b342652165ba54bab4a5b2a5b485a254b6735143b34254bab476b4a5b2a5b685))).map Grid.toRows)
private def box11156_9_gram34_run64 : Option (Grid 12) := box11156_9_gram34_run64Rows.map Grid.ofRows
private theorem box11156_9_gram34_run64_eq : (box11156_9_gram34_run32.bind (run row11156Orientation.signs 27 0x432042b732b732b6b476b376b2a5b685a254b873b673b342652165ba54bab4a5b2a5b485a254b6735143b34254bab476b4a5b2a5b685)) = box11156_9_gram34_run64 := by decide +kernel

private theorem box11156_9_gram34_run : box11156_9_gram32_right.bind (run row11156Orientation.signs 91 0x432042b732b732b6b476b376b2a5b685a254b873b673b342652165ba54bab4a5b2a5b485a254b6735143b34254bab476b4a5b2a5b6855384a254b873b34265ba54bab476b4a5b685b873b342b67154bab4a6b4a5b685b873b342b142b671652154bab4a6b1a65186b4a58763b6716521217054ba86a9b4a653a6b1a6518651a4a16471637063a643a243b67172616031b1a66194a3848493b673b1439143b342b4a587649364a1647463546372637163a64365436043) = box11156_9_gram34_run64 :=
  run_from_eq row11156Orientation.signs 32 59 0x432042b732b732b6b476b376b2a5b685a254b873b673b342652165ba54bab4a5b2a5b485a254b6735143b34254bab476b4a5b2a5b6855384a254b873b34265ba54bab476b4a5b685b873b342b67154bab4a6b4a5b685b873b342b142b671652154bab4a6b1a65186b4a58763b6716521217054ba86a9b4a653a6b1a6518651a4a16471637063a643a243b67172616031b1a66194a3848493b673b1439143b342b4a587649364a1647463546372637163a64365436043 box11156_9_gram34_run0_eq (run_from_eq row11156Orientation.signs 32 27 0x432042b732b732b6b476b376b2a5b685a254b873b673b342652165ba54bab4a5b2a5b485a254b6735143b34254bab476b4a5b2a5b6855384a254b873b34265ba54bab476b4a5b685b873b342b67154bab4a6b4a5b685b873b342b142b671652154bab4a6b1a65186b4a58763b6716521217054ba86a9 box11156_9_gram34_run32_eq (box11156_9_gram34_run64_eq))

def box11156_9_gram34 : Tree 12 := .close 91 0x432042b732b732b6b476b376b2a5b685a254b873b673b342652165ba54bab4a5b2a5b485a254b6735143b34254bab476b4a5b2a5b6855384a254b873b34265ba54bab476b4a5b685b873b342b67154bab4a6b4a5b685b873b342b142b671652154bab4a6b1a65186b4a58763b6716521217054ba86a9b4a653a6b1a6518651a4a16471637063a643a243b67172616031b1a66194a3848493b673b1439143b342b4a587649364a1647463546372637163a64365436043
private theorem box11156_9_gram34_checked : box11156_9_gram34.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram34_run (by decide +kernel)

def box11156_9_gram32 : Tree 12 := .split 20 0x876486a9a6438143a398619484939143b342a3403240a084a6749364849374636543a34174314031 3 6 (96645224100203) box11156_9_gram33 box11156_9_gram34
private theorem box11156_9_gram32_checked : box11156_9_gram32.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram32_run box11156_9_gram32_left_eq box11156_9_gram32_right_eq box11156_9_gram33_checked box11156_9_gram34_checked

private def box11156_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram31_right.bind (run row11156Orientation.signs 5 0x32b77263b34232404031))).map Grid.toRows)
private def box11156_9_gram35_run0 : Option (Grid 12) := box11156_9_gram35_run0Rows.map Grid.ofRows
private theorem box11156_9_gram35_run0_eq : (box11156_9_gram31_right.bind (run row11156Orientation.signs 5 0x32b77263b34232404031)) = box11156_9_gram35_run0 := by decide +kernel

private theorem box11156_9_gram35_run : box11156_9_gram31_right.bind (run row11156Orientation.signs 5 0x32b77263b34232404031) = box11156_9_gram35_run0 :=
  box11156_9_gram35_run0_eq

def box11156_9_gram35 : Tree 12 := .close 5 0x32b77263b34232404031
private theorem box11156_9_gram35_checked : box11156_9_gram35.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram35_run (by decide +kernel)

def box11156_9_gram31 : Tree 12 := .split 5 0xa0989043b4a593645463 3 4 (33299298820990) box11156_9_gram32 box11156_9_gram35
private theorem box11156_9_gram31_checked : box11156_9_gram31.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram31_run box11156_9_gram31_left_eq box11156_9_gram31_right_eq box11156_9_gram32_checked box11156_9_gram35_checked

private def box11156_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram30_right.bind (run row11156Orientation.signs 4 0x7432b4a554637263))).map Grid.toRows)
private def box11156_9_gram36_run0 : Option (Grid 12) := box11156_9_gram36_run0Rows.map Grid.ofRows
private theorem box11156_9_gram36_run0_eq : (box11156_9_gram30_right.bind (run row11156Orientation.signs 4 0x7432b4a554637263)) = box11156_9_gram36_run0 := by decide +kernel

private theorem box11156_9_gram36_run : box11156_9_gram30_right.bind (run row11156Orientation.signs 4 0x7432b4a554637263) = box11156_9_gram36_run0 :=
  box11156_9_gram36_run0_eq

private def box11156_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram36_run0 0 0 3 4 (33299298820990) false).map Grid.toRows)
private def box11156_9_gram36_left : Option (Grid 12) := box11156_9_gram36_leftRows.map Grid.ofRows
private theorem box11156_9_gram36_left_eq : splitChild? row11156Orientation.signs box11156_9_gram36_run0 0 0 3 4 (33299298820990) false = box11156_9_gram36_left := by decide +kernel

private def box11156_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram36_run0 0 0 3 4 (33299298820990) true).map Grid.toRows)
private def box11156_9_gram36_right : Option (Grid 12) := box11156_9_gram36_rightRows.map Grid.ofRows
private theorem box11156_9_gram36_right_eq : splitChild? row11156Orientation.signs box11156_9_gram36_run0 0 0 3 4 (33299298820990) true = box11156_9_gram36_right := by decide +kernel

private def box11156_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram36_left.bind (run row11156Orientation.signs 13 0xa398a364849390433240a674a7649364746386436543a3414031))).map Grid.toRows)
private def box11156_9_gram37_run0 : Option (Grid 12) := box11156_9_gram37_run0Rows.map Grid.ofRows
private theorem box11156_9_gram37_run0_eq : (box11156_9_gram36_left.bind (run row11156Orientation.signs 13 0xa398a364849390433240a674a7649364746386436543a3414031)) = box11156_9_gram37_run0 := by decide +kernel

private theorem box11156_9_gram37_run : box11156_9_gram36_left.bind (run row11156Orientation.signs 13 0xa398a364849390433240a674a7649364746386436543a3414031) = box11156_9_gram37_run0 :=
  box11156_9_gram37_run0_eq

private def box11156_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram37_run0 0 0 3 6 (107926426752248) false).map Grid.toRows)
private def box11156_9_gram37_left : Option (Grid 12) := box11156_9_gram37_leftRows.map Grid.ofRows
private theorem box11156_9_gram37_left_eq : splitChild? row11156Orientation.signs box11156_9_gram37_run0 0 0 3 6 (107926426752248) false = box11156_9_gram37_left := by decide +kernel

private def box11156_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram37_run0 0 0 3 6 (107926426752248) true).map Grid.toRows)
private def box11156_9_gram37_right : Option (Grid 12) := box11156_9_gram37_rightRows.map Grid.ofRows
private theorem box11156_9_gram37_right_eq : splitChild? row11156Orientation.signs box11156_9_gram37_run0 0 0 3 6 (107926426752248) true = box11156_9_gram37_right := by decide +kernel

private def box11156_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram37_left.bind (run row11156Orientation.signs 32 0x71b2b162b13272613240213042b732b732b6b376b2a5b685b485a254b873b673b34254bab4a5b2a5a25454bab1a6b476b685a164b8737163a6438643a243a384879384938763b3427261879086a9b4a5976493647463546372637063a64361436043))).map Grid.toRows)
private def box11156_9_gram38_run0 : Option (Grid 12) := box11156_9_gram38_run0Rows.map Grid.ofRows
private theorem box11156_9_gram38_run0_eq : (box11156_9_gram37_left.bind (run row11156Orientation.signs 32 0x71b2b162b13272613240213042b732b732b6b376b2a5b685b485a254b873b673b34254bab4a5b2a5a25454bab1a6b476b685a164b8737163a6438643a243a384879384938763b3427261879086a9b4a5976493647463546372637063a64361436043)) = box11156_9_gram38_run0 := by decide +kernel

private def box11156_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram38_run0.bind (run row11156Orientation.signs 17 0x71b2b162b13272613240213042b732b732b6b376b2a5b685b485a254b873b673b342))).map Grid.toRows)
private def box11156_9_gram38_run32 : Option (Grid 12) := box11156_9_gram38_run32Rows.map Grid.ofRows
private theorem box11156_9_gram38_run32_eq : (box11156_9_gram38_run0.bind (run row11156Orientation.signs 17 0x71b2b162b13272613240213042b732b732b6b376b2a5b685b485a254b873b673b342)) = box11156_9_gram38_run32 := by decide +kernel

private theorem box11156_9_gram38_run : box11156_9_gram37_left.bind (run row11156Orientation.signs 49 0x71b2b162b13272613240213042b732b732b6b376b2a5b685b485a254b873b673b34254bab4a5b2a5a25454bab1a6b476b685a164b8737163a6438643a243a384879384938763b3427261879086a9b4a5976493647463546372637063a64361436043) = box11156_9_gram38_run32 :=
  run_from_eq row11156Orientation.signs 32 17 0x71b2b162b13272613240213042b732b732b6b376b2a5b685b485a254b873b673b34254bab4a5b2a5a25454bab1a6b476b685a164b8737163a6438643a243a384879384938763b3427261879086a9b4a5976493647463546372637063a64361436043 box11156_9_gram38_run0_eq (box11156_9_gram38_run32_eq)

def box11156_9_gram38 : Tree 12 := .close 49 0x71b2b162b13272613240213042b732b732b6b376b2a5b685b485a254b873b673b34254bab4a5b2a5a25454bab1a6b476b685a164b8737163a6438643a243a384879384938763b3427261879086a9b4a5976493647463546372637063a64361436043
private theorem box11156_9_gram38_checked : box11156_9_gram38.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box11156_9_gram38_run (by decide +kernel)

private def box11156_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram37_right.bind (run row11156Orientation.signs 25 0x42b7b4a5b2a5a2547263a24354bab476b685b8738643a384879384938763b342879097649364326474637063864365436043))).map Grid.toRows)
private def box11156_9_gram39_run0 : Option (Grid 12) := box11156_9_gram39_run0Rows.map Grid.ofRows
private theorem box11156_9_gram39_run0_eq : (box11156_9_gram37_right.bind (run row11156Orientation.signs 25 0x42b7b4a5b2a5a2547263a24354bab476b685b8738643a384879384938763b342879097649364326474637063864365436043)) = box11156_9_gram39_run0 := by decide +kernel

private theorem box11156_9_gram39_run : box11156_9_gram37_right.bind (run row11156Orientation.signs 25 0x42b7b4a5b2a5a2547263a24354bab476b685b8738643a384879384938763b342879097649364326474637063864365436043) = box11156_9_gram39_run0 :=
  box11156_9_gram39_run0_eq

def box11156_9_gram39 : Tree 12 := .close 25 0x42b7b4a5b2a5a2547263a24354bab476b685b8738643a384879384938763b342879097649364326474637063864365436043
private theorem box11156_9_gram39_checked : box11156_9_gram39.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram39_run (by decide +kernel)

def box11156_9_gram37 : Tree 12 := .split 13 0xa398a364849390433240a674a7649364746386436543a3414031 3 6 (107926426752248) box11156_9_gram38 box11156_9_gram39
private theorem box11156_9_gram37_checked : box11156_9_gram37.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram37_run box11156_9_gram37_left_eq box11156_9_gram37_right_eq box11156_9_gram38_checked box11156_9_gram39_checked

private def box11156_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram36_right.bind (run row11156Orientation.signs 12 0x32b6b376b673b342b6323240b4a532645463b34240313240))).map Grid.toRows)
private def box11156_9_gram40_run0 : Option (Grid 12) := box11156_9_gram40_run0Rows.map Grid.ofRows
private theorem box11156_9_gram40_run0_eq : (box11156_9_gram36_right.bind (run row11156Orientation.signs 12 0x32b6b376b673b342b6323240b4a532645463b34240313240)) = box11156_9_gram40_run0 := by decide +kernel

private theorem box11156_9_gram40_run : box11156_9_gram36_right.bind (run row11156Orientation.signs 12 0x32b6b376b673b342b6323240b4a532645463b34240313240) = box11156_9_gram40_run0 :=
  box11156_9_gram40_run0_eq

def box11156_9_gram40 : Tree 12 := .close 12 0x32b6b376b673b342b6323240b4a532645463b34240313240
private theorem box11156_9_gram40_checked : box11156_9_gram40.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram40_run (by decide +kernel)

def box11156_9_gram36 : Tree 12 := .split 4 0x7432b4a554637263 3 4 (33299298820990) box11156_9_gram37 box11156_9_gram40
private theorem box11156_9_gram36_checked : box11156_9_gram36.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box11156_9_gram36_run box11156_9_gram36_left_eq box11156_9_gram36_right_eq box11156_9_gram37_checked box11156_9_gram40_checked

def box11156_9_gram30 : Tree 12 := .split 3 0x324090414031 3 6 (102285825426226) box11156_9_gram31 box11156_9_gram36
private theorem box11156_9_gram30_checked : box11156_9_gram30.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram30_run box11156_9_gram30_left_eq box11156_9_gram30_right_eq box11156_9_gram31_checked box11156_9_gram36_checked

private def box11156_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram29_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031))).map Grid.toRows)
private def box11156_9_gram41_run0 : Option (Grid 12) := box11156_9_gram41_run0Rows.map Grid.ofRows
private theorem box11156_9_gram41_run0_eq : (box11156_9_gram29_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031)) = box11156_9_gram41_run0 := by decide +kernel

private theorem box11156_9_gram41_run : box11156_9_gram29_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031) = box11156_9_gram41_run0 :=
  box11156_9_gram41_run0_eq

def box11156_9_gram41 : Tree 12 := .close 7 0x32b77263b3423240b4a554634031
private theorem box11156_9_gram41_checked : box11156_9_gram41.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram41_run (by decide +kernel)

def box11156_9_gram29 : Tree 12 := .split 0 0x0 3 4 (43281190780066) box11156_9_gram30 box11156_9_gram41
private theorem box11156_9_gram29_checked : box11156_9_gram29.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box11156_9_gram29_run box11156_9_gram29_left_eq box11156_9_gram29_right_eq box11156_9_gram30_checked box11156_9_gram41_checked

def box11156_9_gram21 : Tree 12 := .split 0 0x0 3 6 (91004622774181) box11156_9_gram22 box11156_9_gram29
private theorem box11156_9_gram21_checked : box11156_9_gram21.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram21_run box11156_9_gram21_left_eq box11156_9_gram21_right_eq box11156_9_gram22_checked box11156_9_gram29_checked

private def box11156_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram20_right.bind (run row11156Orientation.signs 4 0x9243324093644031))).map Grid.toRows)
private def box11156_9_gram42_run0 : Option (Grid 12) := box11156_9_gram42_run0Rows.map Grid.ofRows
private theorem box11156_9_gram42_run0_eq : (box11156_9_gram20_right.bind (run row11156Orientation.signs 4 0x9243324093644031)) = box11156_9_gram42_run0 := by decide +kernel

private theorem box11156_9_gram42_run : box11156_9_gram20_right.bind (run row11156Orientation.signs 4 0x9243324093644031) = box11156_9_gram42_run0 :=
  box11156_9_gram42_run0_eq

private def box11156_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram42_run0 0 0 3 6 (91004622774181) false).map Grid.toRows)
private def box11156_9_gram42_left : Option (Grid 12) := box11156_9_gram42_leftRows.map Grid.ofRows
private theorem box11156_9_gram42_left_eq : splitChild? row11156Orientation.signs box11156_9_gram42_run0 0 0 3 6 (91004622774181) false = box11156_9_gram42_left := by decide +kernel

private def box11156_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram42_run0 0 0 3 6 (91004622774181) true).map Grid.toRows)
private def box11156_9_gram42_right : Option (Grid 12) := box11156_9_gram42_rightRows.map Grid.ofRows
private theorem box11156_9_gram42_right_eq : splitChild? row11156Orientation.signs box11156_9_gram42_run0 0 0 3 6 (91004622774181) true = box11156_9_gram42_right := by decide +kernel

private def box11156_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram42_left.bind (run row11156Orientation.signs 18 0xa09880438490904393a8a341a340a09893629062a142604260323240b4a5926454634263))).map Grid.toRows)
private def box11156_9_gram43_run0 : Option (Grid 12) := box11156_9_gram43_run0Rows.map Grid.ofRows
private theorem box11156_9_gram43_run0_eq : (box11156_9_gram42_left.bind (run row11156Orientation.signs 18 0xa09880438490904393a8a341a340a09893629062a142604260323240b4a5926454634263)) = box11156_9_gram43_run0 := by decide +kernel

private theorem box11156_9_gram43_run : box11156_9_gram42_left.bind (run row11156Orientation.signs 18 0xa09880438490904393a8a341a340a09893629062a142604260323240b4a5926454634263) = box11156_9_gram43_run0 :=
  box11156_9_gram43_run0_eq

private def box11156_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram43_run0 0 0 3 4 (83208758616372) false).map Grid.toRows)
private def box11156_9_gram43_left : Option (Grid 12) := box11156_9_gram43_leftRows.map Grid.ofRows
private theorem box11156_9_gram43_left_eq : splitChild? row11156Orientation.signs box11156_9_gram43_run0 0 0 3 4 (83208758616372) false = box11156_9_gram43_left := by decide +kernel

private def box11156_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_9_gram43_run0 0 0 3 4 (83208758616372) true).map Grid.toRows)
private def box11156_9_gram43_right : Option (Grid 12) := box11156_9_gram43_rightRows.map Grid.ofRows
private theorem box11156_9_gram43_right_eq : splitChild? row11156Orientation.signs box11156_9_gram43_run0 0 0 3 4 (83208758616372) true = box11156_9_gram43_right := by decide +kernel

private def box11156_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram43_left.bind (run row11156Orientation.signs 21 0xb372b3427261b376b4a5b2a5a254b673a2432143b342b63254baa398936472634263b342b432a3403240))).map Grid.toRows)
private def box11156_9_gram44_run0 : Option (Grid 12) := box11156_9_gram44_run0Rows.map Grid.ofRows
private theorem box11156_9_gram44_run0_eq : (box11156_9_gram43_left.bind (run row11156Orientation.signs 21 0xb372b3427261b376b4a5b2a5a254b673a2432143b342b63254baa398936472634263b342b432a3403240)) = box11156_9_gram44_run0 := by decide +kernel

private theorem box11156_9_gram44_run : box11156_9_gram43_left.bind (run row11156Orientation.signs 21 0xb372b3427261b376b4a5b2a5a254b673a2432143b342b63254baa398936472634263b342b432a3403240) = box11156_9_gram44_run0 :=
  box11156_9_gram44_run0_eq

def box11156_9_gram44 : Tree 12 := .close 21 0xb372b3427261b376b4a5b2a5a254b673a2432143b342b63254baa398936472634263b342b432a3403240
private theorem box11156_9_gram44_checked : box11156_9_gram44.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box11156_9_gram44_run (by decide +kernel)

private def box11156_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram43_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_9_gram45_run0 : Option (Grid 12) := box11156_9_gram45_run0Rows.map Grid.ofRows
private theorem box11156_9_gram45_run0_eq : (box11156_9_gram43_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_9_gram45_run0 := by decide +kernel

private theorem box11156_9_gram45_run : box11156_9_gram43_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_9_gram45_run0 :=
  box11156_9_gram45_run0_eq

def box11156_9_gram45 : Tree 12 := .close 3 0x432032644031
private theorem box11156_9_gram45_checked : box11156_9_gram45.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram45_run (by decide +kernel)

def box11156_9_gram43 : Tree 12 := .split 18 0xa09880438490904393a8a341a340a09893629062a142604260323240b4a5926454634263 3 4 (83208758616372) box11156_9_gram44 box11156_9_gram45
private theorem box11156_9_gram43_checked : box11156_9_gram43.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram43_run box11156_9_gram43_left_eq box11156_9_gram43_right_eq box11156_9_gram44_checked box11156_9_gram45_checked

private def box11156_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram42_right.bind (run row11156Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11156_9_gram46_run0 : Option (Grid 12) := box11156_9_gram46_run0Rows.map Grid.ofRows
private theorem box11156_9_gram46_run0_eq : (box11156_9_gram42_right.bind (run row11156Orientation.signs 4 0x3120326421434362)) = box11156_9_gram46_run0 := by decide +kernel

private theorem box11156_9_gram46_run : box11156_9_gram42_right.bind (run row11156Orientation.signs 4 0x3120326421434362) = box11156_9_gram46_run0 :=
  box11156_9_gram46_run0_eq

def box11156_9_gram46 : Tree 12 := .close 4 0x3120326421434362
private theorem box11156_9_gram46_checked : box11156_9_gram46.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram46_run (by decide +kernel)

def box11156_9_gram42 : Tree 12 := .split 4 0x9243324093644031 3 6 (91004622774181) box11156_9_gram43 box11156_9_gram46
private theorem box11156_9_gram42_checked : box11156_9_gram42.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box11156_9_gram42_run box11156_9_gram42_left_eq box11156_9_gram42_right_eq box11156_9_gram43_checked box11156_9_gram46_checked

def box11156_9_gram20 : Tree 12 := .split 0 0x0 3 4 (63244974698219) box11156_9_gram21 box11156_9_gram42
private theorem box11156_9_gram20_checked : box11156_9_gram20.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box11156_9_gram20_run box11156_9_gram20_left_eq box11156_9_gram20_right_eq box11156_9_gram21_checked box11156_9_gram42_checked

def box11156_9_gram2 : Tree 12 := .split 1 0x3210 3 6 (68442217470092) box11156_9_gram3 box11156_9_gram20
private theorem box11156_9_gram2_checked : box11156_9_gram2.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram2_run box11156_9_gram2_left_eq box11156_9_gram2_right_eq box11156_9_gram3_checked box11156_9_gram20_checked

private def box11156_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_9_gram1_right.bind (run row11156Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11156_9_gram47_run0 : Option (Grid 12) := box11156_9_gram47_run0Rows.map Grid.ofRows
private theorem box11156_9_gram47_run0_eq : (box11156_9_gram1_right.bind (run row11156Orientation.signs 1 0x3041)) = box11156_9_gram47_run0 := by decide +kernel

private theorem box11156_9_gram47_run : box11156_9_gram1_right.bind (run row11156Orientation.signs 1 0x3041) = box11156_9_gram47_run0 :=
  box11156_9_gram47_run0_eq

def box11156_9_gram47 : Tree 12 := .close 1 0x3041
private theorem box11156_9_gram47_checked : box11156_9_gram47.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box11156_9_gram47_run (by decide +kernel)

def box11156_9_gram1 : Tree 12 := .split 0 0x0 3 4 (103172542534525) box11156_9_gram2 box11156_9_gram47
theorem box11156_9_gram1_checked : box11156_9_gram1.checkToFrom row11156Orientation.signs (fun _ => false) box11156_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11156_9_gram1_run box11156_9_gram1_left_eq box11156_9_gram1_right_eq box11156_9_gram2_checked box11156_9_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
