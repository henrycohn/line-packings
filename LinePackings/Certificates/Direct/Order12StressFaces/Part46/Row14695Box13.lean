module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14695 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14695_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14695Pattern row14695Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box14695_13_start : Option (Grid 12) := box14695_13_startRows.map Grid.ofRows
private theorem box14695_13_start_eq : (some (angleStart row14695Pattern row14695Cuts (208590549928640, 208959985835573))) = box14695_13_start := by decide +kernel

private def box14695_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_13_start.bind (run row14695Orientation.signs 12 0xa097a58440313260a798a69784a5a5847683425343817230))).map Grid.toRows)
private def box14695_13_gram0_run0 : Option (Grid 12) := box14695_13_gram0_run0Rows.map Grid.ofRows
private theorem box14695_13_gram0_run0_eq : (box14695_13_start.bind (run row14695Orientation.signs 12 0xa097a58440313260a798a69784a5a5847683425343817230)) = box14695_13_gram0_run0 := by decide +kernel

private theorem box14695_13_gram0_run : box14695_13_start.bind (run row14695Orientation.signs 12 0xa097a58440313260a798a69784a5a5847683425343817230) = box14695_13_gram0_run0 :=
  box14695_13_gram0_run0_eq

private def box14695_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram0_run0 0 0 2 9 (-118321138968951) false).map Grid.toRows)
private def box14695_13_gram0_left : Option (Grid 12) := box14695_13_gram0_leftRows.map Grid.ofRows
private theorem box14695_13_gram0_left_eq : splitChild? row14695Orientation.signs box14695_13_gram0_run0 0 0 2 9 (-118321138968951) false = box14695_13_gram0_left := by decide +kernel

private def box14695_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram0_run0 0 0 2 9 (-118321138968951) true).map Grid.toRows)
private def box14695_13_gram0_right : Option (Grid 12) := box14695_13_gram0_rightRows.map Grid.ofRows
private theorem box14695_13_gram0_right_eq : splitChild? row14695Orientation.signs box14695_13_gram0_run0 0 0 2 9 (-118321138968951) true = box14695_13_gram0_right := by decide +kernel

private def box14695_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_13_gram0_left.bind (run row14695Orientation.signs 4 0xa297a29672933290))).map Grid.toRows)
private def box14695_13_gram1_run0 : Option (Grid 12) := box14695_13_gram1_run0Rows.map Grid.ofRows
private theorem box14695_13_gram1_run0_eq : (box14695_13_gram0_left.bind (run row14695Orientation.signs 4 0xa297a29672933290)) = box14695_13_gram1_run0 := by decide +kernel

private theorem box14695_13_gram1_run : box14695_13_gram0_left.bind (run row14695Orientation.signs 4 0xa297a29672933290) = box14695_13_gram1_run0 :=
  box14695_13_gram1_run0_eq

private def box14695_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram1_run0 0 0 2 3 (76393712520299) false).map Grid.toRows)
private def box14695_13_gram1_left : Option (Grid 12) := box14695_13_gram1_leftRows.map Grid.ofRows
private theorem box14695_13_gram1_left_eq : splitChild? row14695Orientation.signs box14695_13_gram1_run0 0 0 2 3 (76393712520299) false = box14695_13_gram1_left := by decide +kernel

private def box14695_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram1_run0 0 0 2 3 (76393712520299) true).map Grid.toRows)
private def box14695_13_gram1_right : Option (Grid 12) := box14695_13_gram1_rightRows.map Grid.ofRows
private theorem box14695_13_gram1_right_eq : splitChild? row14695Orientation.signs box14695_13_gram1_run0 0 0 2 3 (76393712520299) true = box14695_13_gram1_right := by decide +kernel

private theorem box14695_13_gram2_run : box14695_13_gram1_left.bind (run row14695Orientation.signs 0 0x0) = box14695_13_gram1_left :=
  run_from_zero row14695Orientation.signs 0 box14695_13_gram1_left

private def box14695_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram1_left 0 0 2 9 (-163640562402262) false).map Grid.toRows)
private def box14695_13_gram2_left : Option (Grid 12) := box14695_13_gram2_leftRows.map Grid.ofRows
private theorem box14695_13_gram2_left_eq : splitChild? row14695Orientation.signs box14695_13_gram1_left 0 0 2 9 (-163640562402262) false = box14695_13_gram2_left := by decide +kernel

private def box14695_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram1_left 0 0 2 9 (-163640562402262) true).map Grid.toRows)
private def box14695_13_gram2_right : Option (Grid 12) := box14695_13_gram2_rightRows.map Grid.ofRows
private theorem box14695_13_gram2_right_eq : splitChild? row14695Orientation.signs box14695_13_gram1_left 0 0 2 9 (-163640562402262) true = box14695_13_gram2_right := by decide +kernel

private def box14695_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_13_gram2_left.bind (run row14695Orientation.signs 15 0x629060a990737092a6727632a08172903290a297a7937293a193a392a092))).map Grid.toRows)
private def box14695_13_gram3_run0 : Option (Grid 12) := box14695_13_gram3_run0Rows.map Grid.ofRows
private theorem box14695_13_gram3_run0_eq : (box14695_13_gram2_left.bind (run row14695Orientation.signs 15 0x629060a990737092a6727632a08172903290a297a7937293a193a392a092)) = box14695_13_gram3_run0 := by decide +kernel

private theorem box14695_13_gram3_run : box14695_13_gram2_left.bind (run row14695Orientation.signs 15 0x629060a990737092a6727632a08172903290a297a7937293a193a392a092) = box14695_13_gram3_run0 :=
  box14695_13_gram3_run0_eq

def box14695_13_gram3 : Tree 12 := .close 15 0x629060a990737092a6727632a08172903290a297a7937293a193a392a092
private theorem box14695_13_gram3_checked : box14695_13_gram3.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box14695_13_gram3_run (by decide +kernel)

private def box14695_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_13_gram2_right.bind (run row14695Orientation.signs 1 0xa296))).map Grid.toRows)
private def box14695_13_gram4_run0 : Option (Grid 12) := box14695_13_gram4_run0Rows.map Grid.ofRows
private theorem box14695_13_gram4_run0_eq : (box14695_13_gram2_right.bind (run row14695Orientation.signs 1 0xa296)) = box14695_13_gram4_run0 := by decide +kernel

private theorem box14695_13_gram4_run : box14695_13_gram2_right.bind (run row14695Orientation.signs 1 0xa296) = box14695_13_gram4_run0 :=
  box14695_13_gram4_run0_eq

private def box14695_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram4_run0 0 0 2 3 (52038002311313) false).map Grid.toRows)
private def box14695_13_gram4_left : Option (Grid 12) := box14695_13_gram4_leftRows.map Grid.ofRows
private theorem box14695_13_gram4_left_eq : splitChild? row14695Orientation.signs box14695_13_gram4_run0 0 0 2 3 (52038002311313) false = box14695_13_gram4_left := by decide +kernel

private def box14695_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram4_run0 0 0 2 3 (52038002311313) true).map Grid.toRows)
private def box14695_13_gram4_right : Option (Grid 12) := box14695_13_gram4_rightRows.map Grid.ofRows
private theorem box14695_13_gram4_right_eq : splitChild? row14695Orientation.signs box14695_13_gram4_run0 0 0 2 3 (52038002311313) true = box14695_13_gram4_right := by decide +kernel

private def box14695_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_13_gram4_left.bind (run row14695Orientation.signs 16 0x82a0a296a632a081a397a296a793a632a132a281a180a092a3978273a3922130))).map Grid.toRows)
private def box14695_13_gram5_run0 : Option (Grid 12) := box14695_13_gram5_run0Rows.map Grid.ofRows
private theorem box14695_13_gram5_run0_eq : (box14695_13_gram4_left.bind (run row14695Orientation.signs 16 0x82a0a296a632a081a397a296a793a632a132a281a180a092a3978273a3922130)) = box14695_13_gram5_run0 := by decide +kernel

private theorem box14695_13_gram5_run : box14695_13_gram4_left.bind (run row14695Orientation.signs 16 0x82a0a296a632a081a397a296a793a632a132a281a180a092a3978273a3922130) = box14695_13_gram5_run0 :=
  box14695_13_gram5_run0_eq

private def box14695_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram5_run0 0 0 2 9 (-140980850685607) false).map Grid.toRows)
private def box14695_13_gram5_left : Option (Grid 12) := box14695_13_gram5_leftRows.map Grid.ofRows
private theorem box14695_13_gram5_left_eq : splitChild? row14695Orientation.signs box14695_13_gram5_run0 0 0 2 9 (-140980850685607) false = box14695_13_gram5_left := by decide +kernel

private def box14695_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram5_run0 0 0 2 9 (-140980850685607) true).map Grid.toRows)
private def box14695_13_gram5_right : Option (Grid 12) := box14695_13_gram5_rightRows.map Grid.ofRows
private theorem box14695_13_gram5_right_eq : splitChild? row14695Orientation.signs box14695_13_gram5_run0 0 0 2 9 (-140980850685607) true = box14695_13_gram5_right := by decide +kernel

private def box14695_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_13_gram5_left.bind (run row14695Orientation.signs 16 0xa362a632a231a321a18063a921a8a397a296a7938293a193a692a392a092a290))).map Grid.toRows)
private def box14695_13_gram6_run0 : Option (Grid 12) := box14695_13_gram6_run0Rows.map Grid.ofRows
private theorem box14695_13_gram6_run0_eq : (box14695_13_gram5_left.bind (run row14695Orientation.signs 16 0xa362a632a231a321a18063a921a8a397a296a7938293a193a692a392a092a290)) = box14695_13_gram6_run0 := by decide +kernel

private theorem box14695_13_gram6_run : box14695_13_gram5_left.bind (run row14695Orientation.signs 16 0xa362a632a231a321a18063a921a8a397a296a7938293a193a692a392a092a290) = box14695_13_gram6_run0 :=
  box14695_13_gram6_run0_eq

def box14695_13_gram6 : Tree 12 := .close 16 0xa362a632a231a321a18063a921a8a397a296a7938293a193a692a392a092a290
private theorem box14695_13_gram6_checked : box14695_13_gram6.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box14695_13_gram6_run (by decide +kernel)

private def box14695_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_13_gram5_right.bind (run row14695Orientation.signs 19 0x218551a4a532a32121a8a132a23182a0a397a793a392a092a1325132a72121a87298a296a392))).map Grid.toRows)
private def box14695_13_gram7_run0 : Option (Grid 12) := box14695_13_gram7_run0Rows.map Grid.ofRows
private theorem box14695_13_gram7_run0_eq : (box14695_13_gram5_right.bind (run row14695Orientation.signs 19 0x218551a4a532a32121a8a132a23182a0a397a793a392a092a1325132a72121a87298a296a392)) = box14695_13_gram7_run0 := by decide +kernel

private theorem box14695_13_gram7_run : box14695_13_gram5_right.bind (run row14695Orientation.signs 19 0x218551a4a532a32121a8a132a23182a0a397a793a392a092a1325132a72121a87298a296a392) = box14695_13_gram7_run0 :=
  box14695_13_gram7_run0_eq

def box14695_13_gram7 : Tree 12 := .close 19 0x218551a4a532a32121a8a132a23182a0a397a793a392a092a1325132a72121a87298a296a392
private theorem box14695_13_gram7_checked : box14695_13_gram7.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box14695_13_gram7_run (by decide +kernel)

def box14695_13_gram5 : Tree 12 := .split 16 0x82a0a296a632a081a397a296a793a632a132a281a180a092a3978273a3922130 2 9 (-140980850685607) box14695_13_gram6 box14695_13_gram7
private theorem box14695_13_gram5_checked : box14695_13_gram5.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box14695_13_gram5_run box14695_13_gram5_left_eq box14695_13_gram5_right_eq box14695_13_gram6_checked box14695_13_gram7_checked

private def box14695_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_13_gram4_right.bind (run row14695Orientation.signs 3 0xa28182312130))).map Grid.toRows)
private def box14695_13_gram8_run0 : Option (Grid 12) := box14695_13_gram8_run0Rows.map Grid.ofRows
private theorem box14695_13_gram8_run0_eq : (box14695_13_gram4_right.bind (run row14695Orientation.signs 3 0xa28182312130)) = box14695_13_gram8_run0 := by decide +kernel

private theorem box14695_13_gram8_run : box14695_13_gram4_right.bind (run row14695Orientation.signs 3 0xa28182312130) = box14695_13_gram8_run0 :=
  box14695_13_gram8_run0_eq

def box14695_13_gram8 : Tree 12 := .close 3 0xa28182312130
private theorem box14695_13_gram8_checked : box14695_13_gram8.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box14695_13_gram8_run (by decide +kernel)

def box14695_13_gram4 : Tree 12 := .split 1 0xa296 2 3 (52038002311313) box14695_13_gram5 box14695_13_gram8
private theorem box14695_13_gram4_checked : box14695_13_gram4.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box14695_13_gram4_run box14695_13_gram4_left_eq box14695_13_gram4_right_eq box14695_13_gram5_checked box14695_13_gram8_checked

def box14695_13_gram2 : Tree 12 := .split 0 0x0 2 9 (-163640562402262) box14695_13_gram3 box14695_13_gram4
private theorem box14695_13_gram2_checked : box14695_13_gram2.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box14695_13_gram2_run box14695_13_gram2_left_eq box14695_13_gram2_right_eq box14695_13_gram3_checked box14695_13_gram4_checked

private def box14695_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_13_gram1_right.bind (run row14695Orientation.signs 14 0xa263a653a25353a26592a392a352a532a28132419231823121304320))).map Grid.toRows)
private def box14695_13_gram9_run0 : Option (Grid 12) := box14695_13_gram9_run0Rows.map Grid.ofRows
private theorem box14695_13_gram9_run0_eq : (box14695_13_gram1_right.bind (run row14695Orientation.signs 14 0xa263a653a25353a26592a392a352a532a28132419231823121304320)) = box14695_13_gram9_run0 := by decide +kernel

private theorem box14695_13_gram9_run : box14695_13_gram1_right.bind (run row14695Orientation.signs 14 0xa263a653a25353a26592a392a352a532a28132419231823121304320) = box14695_13_gram9_run0 :=
  box14695_13_gram9_run0_eq

def box14695_13_gram9 : Tree 12 := .close 14 0xa263a653a25353a26592a392a352a532a28132419231823121304320
private theorem box14695_13_gram9_checked : box14695_13_gram9.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box14695_13_gram9_run (by decide +kernel)

def box14695_13_gram1 : Tree 12 := .split 4 0xa297a29672933290 2 3 (76393712520299) box14695_13_gram2 box14695_13_gram9
private theorem box14695_13_gram1_checked : box14695_13_gram1.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box14695_13_gram1_run box14695_13_gram1_left_eq box14695_13_gram1_right_eq box14695_13_gram2_checked box14695_13_gram9_checked

private theorem box14695_13_gram10_run : box14695_13_gram0_right.bind (run row14695Orientation.signs 0 0x0) = box14695_13_gram0_right :=
  run_from_zero row14695Orientation.signs 0 box14695_13_gram0_right

private def box14695_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram0_right 0 0 2 3 (82138144704290) false).map Grid.toRows)
private def box14695_13_gram10_left : Option (Grid 12) := box14695_13_gram10_leftRows.map Grid.ofRows
private theorem box14695_13_gram10_left_eq : splitChild? row14695Orientation.signs box14695_13_gram0_right 0 0 2 3 (82138144704290) false = box14695_13_gram10_left := by decide +kernel

private def box14695_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram0_right 0 0 2 3 (82138144704290) true).map Grid.toRows)
private def box14695_13_gram10_right : Option (Grid 12) := box14695_13_gram10_rightRows.map Grid.ofRows
private theorem box14695_13_gram10_right_eq : splitChild? row14695Orientation.signs box14695_13_gram0_right 0 0 2 3 (82138144704290) true = box14695_13_gram10_right := by decide +kernel

private def box14695_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_13_gram10_left.bind (run row14695Orientation.signs 2 0x51322130))).map Grid.toRows)
private def box14695_13_gram11_run0 : Option (Grid 12) := box14695_13_gram11_run0Rows.map Grid.ofRows
private theorem box14695_13_gram11_run0_eq : (box14695_13_gram10_left.bind (run row14695Orientation.signs 2 0x51322130)) = box14695_13_gram11_run0 := by decide +kernel

private theorem box14695_13_gram11_run : box14695_13_gram10_left.bind (run row14695Orientation.signs 2 0x51322130) = box14695_13_gram11_run0 :=
  box14695_13_gram11_run0_eq

private def box14695_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram11_run0 0 0 2 9 (-73001715535640) false).map Grid.toRows)
private def box14695_13_gram11_left : Option (Grid 12) := box14695_13_gram11_leftRows.map Grid.ofRows
private theorem box14695_13_gram11_left_eq : splitChild? row14695Orientation.signs box14695_13_gram11_run0 0 0 2 9 (-73001715535640) false = box14695_13_gram11_left := by decide +kernel

private def box14695_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram11_run0 0 0 2 9 (-73001715535640) true).map Grid.toRows)
private def box14695_13_gram11_right : Option (Grid 12) := box14695_13_gram11_rightRows.map Grid.ofRows
private theorem box14695_13_gram11_right_eq : splitChild? row14695Orientation.signs box14695_13_gram11_run0 0 0 2 9 (-73001715535640) true = box14695_13_gram11_right := by decide +kernel

private def box14695_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_13_gram11_left.bind (run row14695Orientation.signs 4 0xa180a092a297a296))).map Grid.toRows)
private def box14695_13_gram12_run0 : Option (Grid 12) := box14695_13_gram12_run0Rows.map Grid.ofRows
private theorem box14695_13_gram12_run0_eq : (box14695_13_gram11_left.bind (run row14695Orientation.signs 4 0xa180a092a297a296)) = box14695_13_gram12_run0 := by decide +kernel

private theorem box14695_13_gram12_run : box14695_13_gram11_left.bind (run row14695Orientation.signs 4 0xa180a092a297a296) = box14695_13_gram12_run0 :=
  box14695_13_gram12_run0_eq

private def box14695_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram12_run0 0 0 2 3 (54910218403309) false).map Grid.toRows)
private def box14695_13_gram12_left : Option (Grid 12) := box14695_13_gram12_leftRows.map Grid.ofRows
private theorem box14695_13_gram12_left_eq : splitChild? row14695Orientation.signs box14695_13_gram12_run0 0 0 2 3 (54910218403309) false = box14695_13_gram12_left := by decide +kernel

private def box14695_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram12_run0 0 0 2 3 (54910218403309) true).map Grid.toRows)
private def box14695_13_gram12_right : Option (Grid 12) := box14695_13_gram12_rightRows.map Grid.ofRows
private theorem box14695_13_gram12_right_eq : splitChild? row14695Orientation.signs box14695_13_gram12_run0 0 0 2 3 (54910218403309) true = box14695_13_gram12_right := by decide +kernel

private def box14695_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_13_gram12_left.bind (run row14695Orientation.signs 11 0x82737293438161207298829381936532913260322130))).map Grid.toRows)
private def box14695_13_gram13_run0 : Option (Grid 12) := box14695_13_gram13_run0Rows.map Grid.ofRows
private theorem box14695_13_gram13_run0_eq : (box14695_13_gram12_left.bind (run row14695Orientation.signs 11 0x82737293438161207298829381936532913260322130)) = box14695_13_gram13_run0 := by decide +kernel

private theorem box14695_13_gram13_run : box14695_13_gram12_left.bind (run row14695Orientation.signs 11 0x82737293438161207298829381936532913260322130) = box14695_13_gram13_run0 :=
  box14695_13_gram13_run0_eq

private def box14695_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram13_run0 0 0 2 9 (-95661427252296) false).map Grid.toRows)
private def box14695_13_gram13_left : Option (Grid 12) := box14695_13_gram13_leftRows.map Grid.ofRows
private theorem box14695_13_gram13_left_eq : splitChild? row14695Orientation.signs box14695_13_gram13_run0 0 0 2 9 (-95661427252296) false = box14695_13_gram13_left := by decide +kernel

private def box14695_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_13_gram13_run0 0 0 2 9 (-95661427252296) true).map Grid.toRows)
private def box14695_13_gram13_right : Option (Grid 12) := box14695_13_gram13_rightRows.map Grid.ofRows
private theorem box14695_13_gram13_right_eq : splitChild? row14695Orientation.signs box14695_13_gram13_run0 0 0 2 9 (-95661427252296) true = box14695_13_gram13_right := by decide +kernel

private def box14695_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_13_gram13_left.bind (run row14695Orientation.signs 31 0x3120218551a482a3a532a1325132a32121a8a132a296a392a681a281a29061a9a132a081a031a397a297a193a792a392613261802197a296819386929132))).map Grid.toRows)
private def box14695_13_gram14_run0 : Option (Grid 12) := box14695_13_gram14_run0Rows.map Grid.ofRows
private theorem box14695_13_gram14_run0_eq : (box14695_13_gram13_left.bind (run row14695Orientation.signs 31 0x3120218551a482a3a532a1325132a32121a8a132a296a392a681a281a29061a9a132a081a031a397a297a193a792a392613261802197a296819386929132)) = box14695_13_gram14_run0 := by decide +kernel

private theorem box14695_13_gram14_run : box14695_13_gram13_left.bind (run row14695Orientation.signs 31 0x3120218551a482a3a532a1325132a32121a8a132a296a392a681a281a29061a9a132a081a031a397a297a193a792a392613261802197a296819386929132) = box14695_13_gram14_run0 :=
  box14695_13_gram14_run0_eq

def box14695_13_gram14 : Tree 12 := .close 31 0x3120218551a482a3a532a1325132a32121a8a132a296a392a681a281a29061a9a132a081a031a397a297a193a792a392613261802197a296819386929132
private theorem box14695_13_gram14_checked : box14695_13_gram14.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box14695_13_gram14_run (by decide +kernel)

private def box14695_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_13_gram13_right.bind (run row14695Orientation.signs 30 0xa543a592a3929532a281a241923143212130321082972197a2967293819371934253913292314321213032102197428582937293a193719395629132))).map Grid.toRows)
private def box14695_13_gram15_run0 : Option (Grid 12) := box14695_13_gram15_run0Rows.map Grid.ofRows
private theorem box14695_13_gram15_run0_eq : (box14695_13_gram13_right.bind (run row14695Orientation.signs 30 0xa543a592a3929532a281a241923143212130321082972197a2967293819371934253913292314321213032102197428582937293a193719395629132)) = box14695_13_gram15_run0 := by decide +kernel

private theorem box14695_13_gram15_run : box14695_13_gram13_right.bind (run row14695Orientation.signs 30 0xa543a592a3929532a281a241923143212130321082972197a2967293819371934253913292314321213032102197428582937293a193719395629132) = box14695_13_gram15_run0 :=
  box14695_13_gram15_run0_eq

def box14695_13_gram15 : Tree 12 := .close 30 0xa543a592a3929532a281a241923143212130321082972197a2967293819371934253913292314321213032102197428582937293a193719395629132
private theorem box14695_13_gram15_checked : box14695_13_gram15.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box14695_13_gram15_run (by decide +kernel)

def box14695_13_gram13 : Tree 12 := .split 11 0x82737293438161207298829381936532913260322130 2 9 (-95661427252296) box14695_13_gram14 box14695_13_gram15
private theorem box14695_13_gram13_checked : box14695_13_gram13.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box14695_13_gram13_run box14695_13_gram13_left_eq box14695_13_gram13_right_eq box14695_13_gram14_checked box14695_13_gram15_checked

private def box14695_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_13_gram12_right.bind (run row14695Orientation.signs 11 0xa062a0526032a281a041823140315021402121304320))).map Grid.toRows)
private def box14695_13_gram16_run0 : Option (Grid 12) := box14695_13_gram16_run0Rows.map Grid.ofRows
private theorem box14695_13_gram16_run0_eq : (box14695_13_gram12_right.bind (run row14695Orientation.signs 11 0xa062a0526032a281a041823140315021402121304320)) = box14695_13_gram16_run0 := by decide +kernel

private theorem box14695_13_gram16_run : box14695_13_gram12_right.bind (run row14695Orientation.signs 11 0xa062a0526032a281a041823140315021402121304320) = box14695_13_gram16_run0 :=
  box14695_13_gram16_run0_eq

def box14695_13_gram16 : Tree 12 := .close 11 0xa062a0526032a281a041823140315021402121304320
private theorem box14695_13_gram16_checked : box14695_13_gram16.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box14695_13_gram16_run (by decide +kernel)

def box14695_13_gram12 : Tree 12 := .split 4 0xa180a092a297a296 2 3 (54910218403309) box14695_13_gram13 box14695_13_gram16
private theorem box14695_13_gram12_checked : box14695_13_gram12.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box14695_13_gram12_run box14695_13_gram12_left_eq box14695_13_gram12_right_eq box14695_13_gram13_checked box14695_13_gram16_checked

private def box14695_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_13_gram11_right.bind (run row14695Orientation.signs 9 0x973272919231729021303210729882932193))).map Grid.toRows)
private def box14695_13_gram17_run0 : Option (Grid 12) := box14695_13_gram17_run0Rows.map Grid.ofRows
private theorem box14695_13_gram17_run0_eq : (box14695_13_gram11_right.bind (run row14695Orientation.signs 9 0x973272919231729021303210729882932193)) = box14695_13_gram17_run0 := by decide +kernel

private theorem box14695_13_gram17_run : box14695_13_gram11_right.bind (run row14695Orientation.signs 9 0x973272919231729021303210729882932193) = box14695_13_gram17_run0 :=
  box14695_13_gram17_run0_eq

def box14695_13_gram17 : Tree 12 := .close 9 0x973272919231729021303210729882932193
private theorem box14695_13_gram17_checked : box14695_13_gram17.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box14695_13_gram17_run (by decide +kernel)

def box14695_13_gram11 : Tree 12 := .split 2 0x51322130 2 9 (-73001715535640) box14695_13_gram12 box14695_13_gram17
private theorem box14695_13_gram11_checked : box14695_13_gram11.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box14695_13_gram11_run box14695_13_gram11_left_eq box14695_13_gram11_right_eq box14695_13_gram12_checked box14695_13_gram17_checked

private def box14695_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_13_gram10_right.bind (run row14695Orientation.signs 3 0x324121304320))).map Grid.toRows)
private def box14695_13_gram18_run0 : Option (Grid 12) := box14695_13_gram18_run0Rows.map Grid.ofRows
private theorem box14695_13_gram18_run0_eq : (box14695_13_gram10_right.bind (run row14695Orientation.signs 3 0x324121304320)) = box14695_13_gram18_run0 := by decide +kernel

private theorem box14695_13_gram18_run : box14695_13_gram10_right.bind (run row14695Orientation.signs 3 0x324121304320) = box14695_13_gram18_run0 :=
  box14695_13_gram18_run0_eq

def box14695_13_gram18 : Tree 12 := .close 3 0x324121304320
private theorem box14695_13_gram18_checked : box14695_13_gram18.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box14695_13_gram18_run (by decide +kernel)

def box14695_13_gram10 : Tree 12 := .split 0 0x0 2 3 (82138144704290) box14695_13_gram11 box14695_13_gram18
private theorem box14695_13_gram10_checked : box14695_13_gram10.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box14695_13_gram10_run box14695_13_gram10_left_eq box14695_13_gram10_right_eq box14695_13_gram11_checked box14695_13_gram18_checked

def box14695_13_gram0 : Tree 12 := .split 12 0xa097a58440313260a798a69784a5a5847683425343817230 2 9 (-118321138968951) box14695_13_gram1 box14695_13_gram10
private theorem box14695_13_gram0_checked : box14695_13_gram0.checkToFrom row14695Orientation.signs (fun _ => false) box14695_13_start = true :=
  Tree.checkToFrom_split_eq box14695_13_gram0_run box14695_13_gram0_left_eq box14695_13_gram0_right_eq box14695_13_gram1_checked box14695_13_gram10_checked

def box14695_13 : CoherenceTree 12 := .box box14695_13_gram0

theorem box14695_13_checked : box14695_13.withAngles row14695Pattern row14695Orientation.signs row14695Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14695Pattern) (s := row14695Orientation.signs) (cuts := row14695Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box14695_13_gram0)
    box14695_13_start_eq box14695_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
