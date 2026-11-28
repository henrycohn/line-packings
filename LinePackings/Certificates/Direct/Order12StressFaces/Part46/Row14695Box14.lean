module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14695 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14695_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14695Pattern row14695Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box14695_14_start : Option (Grid 12) := box14695_14_startRows.map Grid.ofRows
private theorem box14695_14_start_eq : (some (angleStart row14695Pattern row14695Cuts (208959985835573, 209329421742506))) = box14695_14_start := by decide +kernel

private def box14695_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_start.bind (run row14695Orientation.signs 9 0xa097a58440313260a69784a5425343817230))).map Grid.toRows)
private def box14695_14_gram0_run0 : Option (Grid 12) := box14695_14_gram0_run0Rows.map Grid.ofRows
private theorem box14695_14_gram0_run0_eq : (box14695_14_start.bind (run row14695Orientation.signs 9 0xa097a58440313260a69784a5425343817230)) = box14695_14_gram0_run0 := by decide +kernel

private theorem box14695_14_gram0_run : box14695_14_start.bind (run row14695Orientation.signs 9 0xa097a58440313260a69784a5425343817230) = box14695_14_gram0_run0 :=
  box14695_14_gram0_run0_eq

private def box14695_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram0_run0 0 0 2 9 (-119053892000608) false).map Grid.toRows)
private def box14695_14_gram0_left : Option (Grid 12) := box14695_14_gram0_leftRows.map Grid.ofRows
private theorem box14695_14_gram0_left_eq : splitChild? row14695Orientation.signs box14695_14_gram0_run0 0 0 2 9 (-119053892000608) false = box14695_14_gram0_left := by decide +kernel

private def box14695_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram0_run0 0 0 2 9 (-119053892000608) true).map Grid.toRows)
private def box14695_14_gram0_right : Option (Grid 12) := box14695_14_gram0_rightRows.map Grid.ofRows
private theorem box14695_14_gram0_right_eq : splitChild? row14695Orientation.signs box14695_14_gram0_run0 0 0 2 9 (-119053892000608) true = box14695_14_gram0_right := by decide +kernel

private def box14695_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram0_left.bind (run row14695Orientation.signs 4 0xa297a29672933290))).map Grid.toRows)
private def box14695_14_gram1_run0 : Option (Grid 12) := box14695_14_gram1_run0Rows.map Grid.ofRows
private theorem box14695_14_gram1_run0_eq : (box14695_14_gram0_left.bind (run row14695Orientation.signs 4 0xa297a29672933290)) = box14695_14_gram1_run0 := by decide +kernel

private theorem box14695_14_gram1_run : box14695_14_gram0_left.bind (run row14695Orientation.signs 4 0xa297a29672933290) = box14695_14_gram1_run0 :=
  box14695_14_gram1_run0_eq

private def box14695_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram1_run0 0 0 2 3 (76359526014517) false).map Grid.toRows)
private def box14695_14_gram1_left : Option (Grid 12) := box14695_14_gram1_leftRows.map Grid.ofRows
private theorem box14695_14_gram1_left_eq : splitChild? row14695Orientation.signs box14695_14_gram1_run0 0 0 2 3 (76359526014517) false = box14695_14_gram1_left := by decide +kernel

private def box14695_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram1_run0 0 0 2 3 (76359526014517) true).map Grid.toRows)
private def box14695_14_gram1_right : Option (Grid 12) := box14695_14_gram1_rightRows.map Grid.ofRows
private theorem box14695_14_gram1_right_eq : splitChild? row14695Orientation.signs box14695_14_gram1_run0 0 0 2 3 (76359526014517) true = box14695_14_gram1_right := by decide +kernel

private theorem box14695_14_gram2_run : box14695_14_gram1_left.bind (run row14695Orientation.signs 0 0x0) = box14695_14_gram1_left :=
  run_from_zero row14695Orientation.signs 0 box14695_14_gram1_left

private def box14695_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram1_left 0 0 2 9 (-164191656871557) false).map Grid.toRows)
private def box14695_14_gram2_left : Option (Grid 12) := box14695_14_gram2_leftRows.map Grid.ofRows
private theorem box14695_14_gram2_left_eq : splitChild? row14695Orientation.signs box14695_14_gram1_left 0 0 2 9 (-164191656871557) false = box14695_14_gram2_left := by decide +kernel

private def box14695_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram1_left 0 0 2 9 (-164191656871557) true).map Grid.toRows)
private def box14695_14_gram2_right : Option (Grid 12) := box14695_14_gram2_rightRows.map Grid.ofRows
private theorem box14695_14_gram2_right_eq : splitChild? row14695Orientation.signs box14695_14_gram1_left 0 0 2 9 (-164191656871557) true = box14695_14_gram2_right := by decide +kernel

private def box14695_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram2_left.bind (run row14695Orientation.signs 1 0x9120))).map Grid.toRows)
private def box14695_14_gram3_run0 : Option (Grid 12) := box14695_14_gram3_run0Rows.map Grid.ofRows
private theorem box14695_14_gram3_run0_eq : (box14695_14_gram2_left.bind (run row14695Orientation.signs 1 0x9120)) = box14695_14_gram3_run0 := by decide +kernel

private theorem box14695_14_gram3_run : box14695_14_gram2_left.bind (run row14695Orientation.signs 1 0x9120) = box14695_14_gram3_run0 :=
  box14695_14_gram3_run0_eq

def box14695_14_gram3 : Tree 12 := .close 1 0x9120
private theorem box14695_14_gram3_checked : box14695_14_gram3.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box14695_14_gram3_run (by decide +kernel)

private def box14695_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram2_right.bind (run row14695Orientation.signs 1 0xa296))).map Grid.toRows)
private def box14695_14_gram4_run0 : Option (Grid 12) := box14695_14_gram4_run0Rows.map Grid.ofRows
private theorem box14695_14_gram4_run0_eq : (box14695_14_gram2_right.bind (run row14695Orientation.signs 1 0xa296)) = box14695_14_gram4_run0 := by decide +kernel

private theorem box14695_14_gram4_run : box14695_14_gram2_right.bind (run row14695Orientation.signs 1 0xa296) = box14695_14_gram4_run0 :=
  box14695_14_gram4_run0_eq

private def box14695_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram4_run0 0 0 2 3 (52568944136613) false).map Grid.toRows)
private def box14695_14_gram4_left : Option (Grid 12) := box14695_14_gram4_leftRows.map Grid.ofRows
private theorem box14695_14_gram4_left_eq : splitChild? row14695Orientation.signs box14695_14_gram4_run0 0 0 2 3 (52568944136613) false = box14695_14_gram4_left := by decide +kernel

private def box14695_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram4_run0 0 0 2 3 (52568944136613) true).map Grid.toRows)
private def box14695_14_gram4_right : Option (Grid 12) := box14695_14_gram4_rightRows.map Grid.ofRows
private theorem box14695_14_gram4_right_eq : splitChild? row14695Orientation.signs box14695_14_gram4_run0 0 0 2 3 (52568944136613) true = box14695_14_gram4_right := by decide +kernel

private def box14695_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram4_left.bind (run row14695Orientation.signs 13 0xa632a081a296a632a132a281a180a397a793a392a09282732130))).map Grid.toRows)
private def box14695_14_gram5_run0 : Option (Grid 12) := box14695_14_gram5_run0Rows.map Grid.ofRows
private theorem box14695_14_gram5_run0_eq : (box14695_14_gram4_left.bind (run row14695Orientation.signs 13 0xa632a081a296a632a132a281a180a397a793a392a09282732130)) = box14695_14_gram5_run0 := by decide +kernel

private theorem box14695_14_gram5_run : box14695_14_gram4_left.bind (run row14695Orientation.signs 13 0xa632a081a296a632a132a281a180a397a793a392a09282732130) = box14695_14_gram5_run0 :=
  box14695_14_gram5_run0_eq

private def box14695_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram5_run0 0 0 2 9 (-141622774436083) false).map Grid.toRows)
private def box14695_14_gram5_left : Option (Grid 12) := box14695_14_gram5_leftRows.map Grid.ofRows
private theorem box14695_14_gram5_left_eq : splitChild? row14695Orientation.signs box14695_14_gram5_run0 0 0 2 9 (-141622774436083) false = box14695_14_gram5_left := by decide +kernel

private def box14695_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram5_run0 0 0 2 9 (-141622774436083) true).map Grid.toRows)
private def box14695_14_gram5_right : Option (Grid 12) := box14695_14_gram5_rightRows.map Grid.ofRows
private theorem box14695_14_gram5_right_eq : splitChild? row14695Orientation.signs box14695_14_gram5_run0 0 0 2 9 (-141622774436083) true = box14695_14_gram5_right := by decide +kernel

private def box14695_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram5_left.bind (run row14695Orientation.signs 15 0xa362a632a231a32163a921a8a397a296a7938293a193a692a39282a0a290))).map Grid.toRows)
private def box14695_14_gram6_run0 : Option (Grid 12) := box14695_14_gram6_run0Rows.map Grid.ofRows
private theorem box14695_14_gram6_run0_eq : (box14695_14_gram5_left.bind (run row14695Orientation.signs 15 0xa362a632a231a32163a921a8a397a296a7938293a193a692a39282a0a290)) = box14695_14_gram6_run0 := by decide +kernel

private theorem box14695_14_gram6_run : box14695_14_gram5_left.bind (run row14695Orientation.signs 15 0xa362a632a231a32163a921a8a397a296a7938293a193a692a39282a0a290) = box14695_14_gram6_run0 :=
  box14695_14_gram6_run0_eq

def box14695_14_gram6 : Tree 12 := .close 15 0xa362a632a231a32163a921a8a397a296a7938293a193a692a39282a0a290
private theorem box14695_14_gram6_checked : box14695_14_gram6.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box14695_14_gram6_run (by decide +kernel)

private def box14695_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram5_right.bind (run row14695Orientation.signs 18 0x218551a421a3a532a1325132a32121a8a132a23182a0a397a793a392a092a132a296a392))).map Grid.toRows)
private def box14695_14_gram7_run0 : Option (Grid 12) := box14695_14_gram7_run0Rows.map Grid.ofRows
private theorem box14695_14_gram7_run0_eq : (box14695_14_gram5_right.bind (run row14695Orientation.signs 18 0x218551a421a3a532a1325132a32121a8a132a23182a0a397a793a392a092a132a296a392)) = box14695_14_gram7_run0 := by decide +kernel

private theorem box14695_14_gram7_run : box14695_14_gram5_right.bind (run row14695Orientation.signs 18 0x218551a421a3a532a1325132a32121a8a132a23182a0a397a793a392a092a132a296a392) = box14695_14_gram7_run0 :=
  box14695_14_gram7_run0_eq

def box14695_14_gram7 : Tree 12 := .close 18 0x218551a421a3a532a1325132a32121a8a132a23182a0a397a793a392a092a132a296a392
private theorem box14695_14_gram7_checked : box14695_14_gram7.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box14695_14_gram7_run (by decide +kernel)

def box14695_14_gram5 : Tree 12 := .split 13 0xa632a081a296a632a132a281a180a397a793a392a09282732130 2 9 (-141622774436083) box14695_14_gram6 box14695_14_gram7
private theorem box14695_14_gram5_checked : box14695_14_gram5.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box14695_14_gram5_run box14695_14_gram5_left_eq box14695_14_gram5_right_eq box14695_14_gram6_checked box14695_14_gram7_checked

private def box14695_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram4_right.bind (run row14695Orientation.signs 3 0xa28182312130))).map Grid.toRows)
private def box14695_14_gram8_run0 : Option (Grid 12) := box14695_14_gram8_run0Rows.map Grid.ofRows
private theorem box14695_14_gram8_run0_eq : (box14695_14_gram4_right.bind (run row14695Orientation.signs 3 0xa28182312130)) = box14695_14_gram8_run0 := by decide +kernel

private theorem box14695_14_gram8_run : box14695_14_gram4_right.bind (run row14695Orientation.signs 3 0xa28182312130) = box14695_14_gram8_run0 :=
  box14695_14_gram8_run0_eq

def box14695_14_gram8 : Tree 12 := .close 3 0xa28182312130
private theorem box14695_14_gram8_checked : box14695_14_gram8.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box14695_14_gram8_run (by decide +kernel)

def box14695_14_gram4 : Tree 12 := .split 1 0xa296 2 3 (52568944136613) box14695_14_gram5 box14695_14_gram8
private theorem box14695_14_gram4_checked : box14695_14_gram4.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box14695_14_gram4_run box14695_14_gram4_left_eq box14695_14_gram4_right_eq box14695_14_gram5_checked box14695_14_gram8_checked

def box14695_14_gram2 : Tree 12 := .split 0 0x0 2 9 (-164191656871557) box14695_14_gram3 box14695_14_gram4
private theorem box14695_14_gram2_checked : box14695_14_gram2.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box14695_14_gram2_run box14695_14_gram2_left_eq box14695_14_gram2_right_eq box14695_14_gram3_checked box14695_14_gram4_checked

private def box14695_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram1_right.bind (run row14695Orientation.signs 13 0xa263a653a253a392a352a5326532a28132419231823121304320))).map Grid.toRows)
private def box14695_14_gram9_run0 : Option (Grid 12) := box14695_14_gram9_run0Rows.map Grid.ofRows
private theorem box14695_14_gram9_run0_eq : (box14695_14_gram1_right.bind (run row14695Orientation.signs 13 0xa263a653a253a392a352a5326532a28132419231823121304320)) = box14695_14_gram9_run0 := by decide +kernel

private theorem box14695_14_gram9_run : box14695_14_gram1_right.bind (run row14695Orientation.signs 13 0xa263a653a253a392a352a5326532a28132419231823121304320) = box14695_14_gram9_run0 :=
  box14695_14_gram9_run0_eq

def box14695_14_gram9 : Tree 12 := .close 13 0xa263a653a253a392a352a5326532a28132419231823121304320
private theorem box14695_14_gram9_checked : box14695_14_gram9.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box14695_14_gram9_run (by decide +kernel)

def box14695_14_gram1 : Tree 12 := .split 4 0xa297a29672933290 2 3 (76359526014517) box14695_14_gram2 box14695_14_gram9
private theorem box14695_14_gram1_checked : box14695_14_gram1.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box14695_14_gram1_run box14695_14_gram1_left_eq box14695_14_gram1_right_eq box14695_14_gram2_checked box14695_14_gram9_checked

private theorem box14695_14_gram10_run : box14695_14_gram0_right.bind (run row14695Orientation.signs 0 0x0) = box14695_14_gram0_right :=
  run_from_zero row14695Orientation.signs 0 box14695_14_gram0_right

private def box14695_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram0_right 0 0 2 3 (82542570343543) false).map Grid.toRows)
private def box14695_14_gram10_left : Option (Grid 12) := box14695_14_gram10_leftRows.map Grid.ofRows
private theorem box14695_14_gram10_left_eq : splitChild? row14695Orientation.signs box14695_14_gram0_right 0 0 2 3 (82542570343543) false = box14695_14_gram10_left := by decide +kernel

private def box14695_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram0_right 0 0 2 3 (82542570343543) true).map Grid.toRows)
private def box14695_14_gram10_right : Option (Grid 12) := box14695_14_gram10_rightRows.map Grid.ofRows
private theorem box14695_14_gram10_right_eq : splitChild? row14695Orientation.signs box14695_14_gram0_right 0 0 2 3 (82542570343543) true = box14695_14_gram10_right := by decide +kernel

private def box14695_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram10_left.bind (run row14695Orientation.signs 2 0x51322130))).map Grid.toRows)
private def box14695_14_gram11_run0 : Option (Grid 12) := box14695_14_gram11_run0Rows.map Grid.ofRows
private theorem box14695_14_gram11_run0_eq : (box14695_14_gram10_left.bind (run row14695Orientation.signs 2 0x51322130)) = box14695_14_gram11_run0 := by decide +kernel

private theorem box14695_14_gram11_run : box14695_14_gram10_left.bind (run row14695Orientation.signs 2 0x51322130) = box14695_14_gram11_run0 :=
  box14695_14_gram11_run0_eq

private def box14695_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram11_run0 0 0 2 9 (-73916127129659) false).map Grid.toRows)
private def box14695_14_gram11_left : Option (Grid 12) := box14695_14_gram11_leftRows.map Grid.ofRows
private theorem box14695_14_gram11_left_eq : splitChild? row14695Orientation.signs box14695_14_gram11_run0 0 0 2 9 (-73916127129659) false = box14695_14_gram11_left := by decide +kernel

private def box14695_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram11_run0 0 0 2 9 (-73916127129659) true).map Grid.toRows)
private def box14695_14_gram11_right : Option (Grid 12) := box14695_14_gram11_rightRows.map Grid.ofRows
private theorem box14695_14_gram11_right_eq : splitChild? row14695Orientation.signs box14695_14_gram11_run0 0 0 2 9 (-73916127129659) true = box14695_14_gram11_right := by decide +kernel

private def box14695_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram11_left.bind (run row14695Orientation.signs 4 0xa180a092a297a296))).map Grid.toRows)
private def box14695_14_gram12_run0 : Option (Grid 12) := box14695_14_gram12_run0Rows.map Grid.ofRows
private theorem box14695_14_gram12_run0_eq : (box14695_14_gram11_left.bind (run row14695Orientation.signs 4 0xa180a092a297a296)) = box14695_14_gram12_run0 := by decide +kernel

private theorem box14695_14_gram12_run : box14695_14_gram11_left.bind (run row14695Orientation.signs 4 0xa180a092a297a296) = box14695_14_gram12_run0 :=
  box14695_14_gram12_run0_eq

private def box14695_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram12_run0 0 0 2 3 (55660466301126) false).map Grid.toRows)
private def box14695_14_gram12_left : Option (Grid 12) := box14695_14_gram12_leftRows.map Grid.ofRows
private theorem box14695_14_gram12_left_eq : splitChild? row14695Orientation.signs box14695_14_gram12_run0 0 0 2 3 (55660466301126) false = box14695_14_gram12_left := by decide +kernel

private def box14695_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram12_run0 0 0 2 3 (55660466301126) true).map Grid.toRows)
private def box14695_14_gram12_right : Option (Grid 12) := box14695_14_gram12_rightRows.map Grid.ofRows
private theorem box14695_14_gram12_right_eq : splitChild? row14695Orientation.signs box14695_14_gram12_run0 0 0 2 3 (55660466301126) true = box14695_14_gram12_right := by decide +kernel

private def box14695_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram12_left.bind (run row14695Orientation.signs 5 0x72937298829382732130))).map Grid.toRows)
private def box14695_14_gram13_run0 : Option (Grid 12) := box14695_14_gram13_run0Rows.map Grid.ofRows
private theorem box14695_14_gram13_run0_eq : (box14695_14_gram12_left.bind (run row14695Orientation.signs 5 0x72937298829382732130)) = box14695_14_gram13_run0 := by decide +kernel

private theorem box14695_14_gram13_run : box14695_14_gram12_left.bind (run row14695Orientation.signs 5 0x72937298829382732130) = box14695_14_gram13_run0 :=
  box14695_14_gram13_run0_eq

private def box14695_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram13_run0 0 0 2 9 (-96485009565134) false).map Grid.toRows)
private def box14695_14_gram13_left : Option (Grid 12) := box14695_14_gram13_leftRows.map Grid.ofRows
private theorem box14695_14_gram13_left_eq : splitChild? row14695Orientation.signs box14695_14_gram13_run0 0 0 2 9 (-96485009565134) false = box14695_14_gram13_left := by decide +kernel

private def box14695_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram13_run0 0 0 2 9 (-96485009565134) true).map Grid.toRows)
private def box14695_14_gram13_right : Option (Grid 12) := box14695_14_gram13_rightRows.map Grid.ofRows
private theorem box14695_14_gram13_right_eq : splitChild? row14695Orientation.signs box14695_14_gram13_run0 0 0 2 9 (-96485009565134) true = box14695_14_gram13_right := by decide +kernel

private def box14695_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram13_left.bind (run row14695Orientation.signs 25 0x21a8a296a392a632a132a281a392a172a281a290a132a081a792a392a132a397a2972197a296a19381937193a792a3929132))).map Grid.toRows)
private def box14695_14_gram14_run0 : Option (Grid 12) := box14695_14_gram14_run0Rows.map Grid.ofRows
private theorem box14695_14_gram14_run0_eq : (box14695_14_gram13_left.bind (run row14695Orientation.signs 25 0x21a8a296a392a632a132a281a392a172a281a290a132a081a792a392a132a397a2972197a296a19381937193a792a3929132)) = box14695_14_gram14_run0 := by decide +kernel

private theorem box14695_14_gram14_run : box14695_14_gram13_left.bind (run row14695Orientation.signs 25 0x21a8a296a392a632a132a281a392a172a281a290a132a081a792a392a132a397a2972197a296a19381937193a792a3929132) = box14695_14_gram14_run0 :=
  box14695_14_gram14_run0_eq

private def box14695_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram14_run0 0 0 2 3 (42219414279918) false).map Grid.toRows)
private def box14695_14_gram14_left : Option (Grid 12) := box14695_14_gram14_leftRows.map Grid.ofRows
private theorem box14695_14_gram14_left_eq : splitChild? row14695Orientation.signs box14695_14_gram14_run0 0 0 2 3 (42219414279918) false = box14695_14_gram14_left := by decide +kernel

private def box14695_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_14_gram14_run0 0 0 2 3 (42219414279918) true).map Grid.toRows)
private def box14695_14_gram14_right : Option (Grid 12) := box14695_14_gram14_rightRows.map Grid.ofRows
private theorem box14695_14_gram14_right_eq : splitChild? row14695Orientation.signs box14695_14_gram14_run0 0 0 2 3 (42219414279918) true = box14695_14_gram14_right := by decide +kernel

private def box14695_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram14_left.bind (run row14695Orientation.signs 7 0x218551a4a532a1325132a3212130))).map Grid.toRows)
private def box14695_14_gram15_run0 : Option (Grid 12) := box14695_14_gram15_run0Rows.map Grid.ofRows
private theorem box14695_14_gram15_run0_eq : (box14695_14_gram14_left.bind (run row14695Orientation.signs 7 0x218551a4a532a1325132a3212130)) = box14695_14_gram15_run0 := by decide +kernel

private theorem box14695_14_gram15_run : box14695_14_gram14_left.bind (run row14695Orientation.signs 7 0x218551a4a532a1325132a3212130) = box14695_14_gram15_run0 :=
  box14695_14_gram15_run0_eq

def box14695_14_gram15 : Tree 12 := .close 7 0x218551a4a532a1325132a3212130
private theorem box14695_14_gram15_checked : box14695_14_gram15.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box14695_14_gram15_run (by decide +kernel)

private def box14695_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram14_right.bind (run row14695Orientation.signs 2 0xa3212130))).map Grid.toRows)
private def box14695_14_gram16_run0 : Option (Grid 12) := box14695_14_gram16_run0Rows.map Grid.ofRows
private theorem box14695_14_gram16_run0_eq : (box14695_14_gram14_right.bind (run row14695Orientation.signs 2 0xa3212130)) = box14695_14_gram16_run0 := by decide +kernel

private theorem box14695_14_gram16_run : box14695_14_gram14_right.bind (run row14695Orientation.signs 2 0xa3212130) = box14695_14_gram16_run0 :=
  box14695_14_gram16_run0_eq

def box14695_14_gram16 : Tree 12 := .close 2 0xa3212130
private theorem box14695_14_gram16_checked : box14695_14_gram16.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box14695_14_gram16_run (by decide +kernel)

def box14695_14_gram14 : Tree 12 := .split 25 0x21a8a296a392a632a132a281a392a172a281a290a132a081a792a392a132a397a2972197a296a19381937193a792a3929132 2 3 (42219414279918) box14695_14_gram15 box14695_14_gram16
private theorem box14695_14_gram14_checked : box14695_14_gram14.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box14695_14_gram14_run box14695_14_gram14_left_eq box14695_14_gram14_right_eq box14695_14_gram15_checked box14695_14_gram16_checked

private def box14695_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram13_right.bind (run row14695Orientation.signs 25 0x215442a3a3925132a281a241923143212130321082972197a296428582937293a172213032102197729381937193a7929132))).map Grid.toRows)
private def box14695_14_gram17_run0 : Option (Grid 12) := box14695_14_gram17_run0Rows.map Grid.ofRows
private theorem box14695_14_gram17_run0_eq : (box14695_14_gram13_right.bind (run row14695Orientation.signs 25 0x215442a3a3925132a281a241923143212130321082972197a296428582937293a172213032102197729381937193a7929132)) = box14695_14_gram17_run0 := by decide +kernel

private theorem box14695_14_gram17_run : box14695_14_gram13_right.bind (run row14695Orientation.signs 25 0x215442a3a3925132a281a241923143212130321082972197a296428582937293a172213032102197729381937193a7929132) = box14695_14_gram17_run0 :=
  box14695_14_gram17_run0_eq

def box14695_14_gram17 : Tree 12 := .close 25 0x215442a3a3925132a281a241923143212130321082972197a296428582937293a172213032102197729381937193a7929132
private theorem box14695_14_gram17_checked : box14695_14_gram17.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box14695_14_gram17_run (by decide +kernel)

def box14695_14_gram13 : Tree 12 := .split 5 0x72937298829382732130 2 9 (-96485009565134) box14695_14_gram14 box14695_14_gram17
private theorem box14695_14_gram13_checked : box14695_14_gram13.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box14695_14_gram13_run box14695_14_gram13_left_eq box14695_14_gram13_right_eq box14695_14_gram14_checked box14695_14_gram17_checked

private def box14695_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram12_right.bind (run row14695Orientation.signs 11 0xa062a0526032a281a041823140315021402121304320))).map Grid.toRows)
private def box14695_14_gram18_run0 : Option (Grid 12) := box14695_14_gram18_run0Rows.map Grid.ofRows
private theorem box14695_14_gram18_run0_eq : (box14695_14_gram12_right.bind (run row14695Orientation.signs 11 0xa062a0526032a281a041823140315021402121304320)) = box14695_14_gram18_run0 := by decide +kernel

private theorem box14695_14_gram18_run : box14695_14_gram12_right.bind (run row14695Orientation.signs 11 0xa062a0526032a281a041823140315021402121304320) = box14695_14_gram18_run0 :=
  box14695_14_gram18_run0_eq

def box14695_14_gram18 : Tree 12 := .close 11 0xa062a0526032a281a041823140315021402121304320
private theorem box14695_14_gram18_checked : box14695_14_gram18.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box14695_14_gram18_run (by decide +kernel)

def box14695_14_gram12 : Tree 12 := .split 4 0xa180a092a297a296 2 3 (55660466301126) box14695_14_gram13 box14695_14_gram18
private theorem box14695_14_gram12_checked : box14695_14_gram12.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box14695_14_gram12_run box14695_14_gram12_left_eq box14695_14_gram12_right_eq box14695_14_gram13_checked box14695_14_gram18_checked

private def box14695_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram11_right.bind (run row14695Orientation.signs 7 0x7293729121303210729821939132))).map Grid.toRows)
private def box14695_14_gram19_run0 : Option (Grid 12) := box14695_14_gram19_run0Rows.map Grid.ofRows
private theorem box14695_14_gram19_run0_eq : (box14695_14_gram11_right.bind (run row14695Orientation.signs 7 0x7293729121303210729821939132)) = box14695_14_gram19_run0 := by decide +kernel

private theorem box14695_14_gram19_run : box14695_14_gram11_right.bind (run row14695Orientation.signs 7 0x7293729121303210729821939132) = box14695_14_gram19_run0 :=
  box14695_14_gram19_run0_eq

def box14695_14_gram19 : Tree 12 := .close 7 0x7293729121303210729821939132
private theorem box14695_14_gram19_checked : box14695_14_gram19.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box14695_14_gram19_run (by decide +kernel)

def box14695_14_gram11 : Tree 12 := .split 2 0x51322130 2 9 (-73916127129659) box14695_14_gram12 box14695_14_gram19
private theorem box14695_14_gram11_checked : box14695_14_gram11.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box14695_14_gram11_run box14695_14_gram11_left_eq box14695_14_gram11_right_eq box14695_14_gram12_checked box14695_14_gram19_checked

private def box14695_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_14_gram10_right.bind (run row14695Orientation.signs 3 0x324121304320))).map Grid.toRows)
private def box14695_14_gram20_run0 : Option (Grid 12) := box14695_14_gram20_run0Rows.map Grid.ofRows
private theorem box14695_14_gram20_run0_eq : (box14695_14_gram10_right.bind (run row14695Orientation.signs 3 0x324121304320)) = box14695_14_gram20_run0 := by decide +kernel

private theorem box14695_14_gram20_run : box14695_14_gram10_right.bind (run row14695Orientation.signs 3 0x324121304320) = box14695_14_gram20_run0 :=
  box14695_14_gram20_run0_eq

def box14695_14_gram20 : Tree 12 := .close 3 0x324121304320
private theorem box14695_14_gram20_checked : box14695_14_gram20.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box14695_14_gram20_run (by decide +kernel)

def box14695_14_gram10 : Tree 12 := .split 0 0x0 2 3 (82542570343543) box14695_14_gram11 box14695_14_gram20
private theorem box14695_14_gram10_checked : box14695_14_gram10.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box14695_14_gram10_run box14695_14_gram10_left_eq box14695_14_gram10_right_eq box14695_14_gram11_checked box14695_14_gram20_checked

def box14695_14_gram0 : Tree 12 := .split 9 0xa097a58440313260a69784a5425343817230 2 9 (-119053892000608) box14695_14_gram1 box14695_14_gram10
private theorem box14695_14_gram0_checked : box14695_14_gram0.checkToFrom row14695Orientation.signs (fun _ => false) box14695_14_start = true :=
  Tree.checkToFrom_split_eq box14695_14_gram0_run box14695_14_gram0_left_eq box14695_14_gram0_right_eq box14695_14_gram1_checked box14695_14_gram10_checked

def box14695_14 : CoherenceTree 12 := .box box14695_14_gram0

theorem box14695_14_checked : box14695_14.withAngles row14695Pattern row14695Orientation.signs row14695Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14695Pattern) (s := row14695Orientation.signs) (cuts := row14695Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box14695_14_gram0)
    box14695_14_start_eq box14695_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
