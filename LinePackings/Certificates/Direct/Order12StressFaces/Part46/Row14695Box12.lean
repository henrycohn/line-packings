module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14695 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14695_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14695Pattern row14695Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box14695_12_start : Option (Grid 12) := box14695_12_startRows.map Grid.ofRows
private theorem box14695_12_start_eq : (some (angleStart row14695Pattern row14695Cuts (208221114021707, 208590549928640))) = box14695_12_start := by decide +kernel

private def box14695_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_start.bind (run row14695Orientation.signs 8 0xa5844031326095a8a697425343817230))).map Grid.toRows)
private def box14695_12_gram0_run0 : Option (Grid 12) := box14695_12_gram0_run0Rows.map Grid.ofRows
private theorem box14695_12_gram0_run0_eq : (box14695_12_start.bind (run row14695Orientation.signs 8 0xa5844031326095a8a697425343817230)) = box14695_12_gram0_run0 := by decide +kernel

private theorem box14695_12_gram0_run : box14695_12_start.bind (run row14695Orientation.signs 8 0xa5844031326095a8a697425343817230) = box14695_12_gram0_run0 :=
  box14695_12_gram0_run0_eq

private def box14695_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram0_run0 0 0 2 9 (-117589355706549) false).map Grid.toRows)
private def box14695_12_gram0_left : Option (Grid 12) := box14695_12_gram0_leftRows.map Grid.ofRows
private theorem box14695_12_gram0_left_eq : splitChild? row14695Orientation.signs box14695_12_gram0_run0 0 0 2 9 (-117589355706549) false = box14695_12_gram0_left := by decide +kernel

private def box14695_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram0_run0 0 0 2 9 (-117589355706549) true).map Grid.toRows)
private def box14695_12_gram0_right : Option (Grid 12) := box14695_12_gram0_rightRows.map Grid.ofRows
private theorem box14695_12_gram0_right_eq : splitChild? row14695Orientation.signs box14695_12_gram0_run0 0 0 2 9 (-117589355706549) true = box14695_12_gram0_right := by decide +kernel

private def box14695_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram0_left.bind (run row14695Orientation.signs 4 0xa297a29672933290))).map Grid.toRows)
private def box14695_12_gram1_run0 : Option (Grid 12) := box14695_12_gram1_run0Rows.map Grid.ofRows
private theorem box14695_12_gram1_run0_eq : (box14695_12_gram0_left.bind (run row14695Orientation.signs 4 0xa297a29672933290)) = box14695_12_gram1_run0 := by decide +kernel

private theorem box14695_12_gram1_run : box14695_12_gram0_left.bind (run row14695Orientation.signs 4 0xa297a29672933290) = box14695_12_gram1_run0 :=
  box14695_12_gram1_run0_eq

private def box14695_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram1_run0 0 0 2 3 (76414490325758) false).map Grid.toRows)
private def box14695_12_gram1_left : Option (Grid 12) := box14695_12_gram1_leftRows.map Grid.ofRows
private theorem box14695_12_gram1_left_eq : splitChild? row14695Orientation.signs box14695_12_gram1_run0 0 0 2 3 (76414490325758) false = box14695_12_gram1_left := by decide +kernel

private def box14695_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram1_run0 0 0 2 3 (76414490325758) true).map Grid.toRows)
private def box14695_12_gram1_right : Option (Grid 12) := box14695_12_gram1_rightRows.map Grid.ofRows
private theorem box14695_12_gram1_right_eq : splitChild? row14695Orientation.signs box14695_12_gram1_run0 0 0 2 3 (76414490325758) true = box14695_12_gram1_right := by decide +kernel

private theorem box14695_12_gram2_run : box14695_12_gram1_left.bind (run row14695Orientation.signs 0 0x0) = box14695_12_gram1_left :=
  run_from_zero row14695Orientation.signs 0 box14695_12_gram1_left

private def box14695_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram1_left 0 0 2 9 (-163089952817595) false).map Grid.toRows)
private def box14695_12_gram2_left : Option (Grid 12) := box14695_12_gram2_leftRows.map Grid.ofRows
private theorem box14695_12_gram2_left_eq : splitChild? row14695Orientation.signs box14695_12_gram1_left 0 0 2 9 (-163089952817595) false = box14695_12_gram2_left := by decide +kernel

private def box14695_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram1_left 0 0 2 9 (-163089952817595) true).map Grid.toRows)
private def box14695_12_gram2_right : Option (Grid 12) := box14695_12_gram2_rightRows.map Grid.ofRows
private theorem box14695_12_gram2_right_eq : splitChild? row14695Orientation.signs box14695_12_gram1_left 0 0 2 9 (-163089952817595) true = box14695_12_gram2_right := by decide +kernel

private def box14695_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram2_left.bind (run row14695Orientation.signs 32 0x629060a9a0629062a29060a9a296a68290526032a08195a0a290a18050988697827390738073765370926532a081a03132a975985398a397a2978296a7937293a193a392a09295323290))).map Grid.toRows)
private def box14695_12_gram3_run0 : Option (Grid 12) := box14695_12_gram3_run0Rows.map Grid.ofRows
private theorem box14695_12_gram3_run0_eq : (box14695_12_gram2_left.bind (run row14695Orientation.signs 32 0x629060a9a0629062a29060a9a296a68290526032a08195a0a290a18050988697827390738073765370926532a081a03132a975985398a397a2978296a7937293a193a392a09295323290)) = box14695_12_gram3_run0 := by decide +kernel

private def box14695_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram3_run0.bind (run row14695Orientation.signs 5 0x629060a9a0629062a290))).map Grid.toRows)
private def box14695_12_gram3_run32 : Option (Grid 12) := box14695_12_gram3_run32Rows.map Grid.ofRows
private theorem box14695_12_gram3_run32_eq : (box14695_12_gram3_run0.bind (run row14695Orientation.signs 5 0x629060a9a0629062a290)) = box14695_12_gram3_run32 := by decide +kernel

private theorem box14695_12_gram3_run : box14695_12_gram2_left.bind (run row14695Orientation.signs 37 0x629060a9a0629062a29060a9a296a68290526032a08195a0a290a18050988697827390738073765370926532a081a03132a975985398a397a2978296a7937293a193a392a09295323290) = box14695_12_gram3_run32 :=
  run_from_eq row14695Orientation.signs 32 5 0x629060a9a0629062a29060a9a296a68290526032a08195a0a290a18050988697827390738073765370926532a081a03132a975985398a397a2978296a7937293a193a392a09295323290 box14695_12_gram3_run0_eq (box14695_12_gram3_run32_eq)

def box14695_12_gram3 : Tree 12 := .close 37 0x629060a9a0629062a29060a9a296a68290526032a08195a0a290a18050988697827390738073765370926532a081a03132a975985398a397a2978296a7937293a193a392a09295323290
private theorem box14695_12_gram3_checked : box14695_12_gram3.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box14695_12_gram3_run (by decide +kernel)

private def box14695_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram2_right.bind (run row14695Orientation.signs 1 0xa296))).map Grid.toRows)
private def box14695_12_gram4_run0 : Option (Grid 12) := box14695_12_gram4_run0Rows.map Grid.ofRows
private theorem box14695_12_gram4_run0_eq : (box14695_12_gram2_right.bind (run row14695Orientation.signs 1 0xa296)) = box14695_12_gram4_run0 := by decide +kernel

private theorem box14695_12_gram4_run : box14695_12_gram2_right.bind (run row14695Orientation.signs 1 0xa296) = box14695_12_gram4_run0 :=
  box14695_12_gram4_run0_eq

private def box14695_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram4_run0 0 0 2 3 (51501325905108) false).map Grid.toRows)
private def box14695_12_gram4_left : Option (Grid 12) := box14695_12_gram4_leftRows.map Grid.ofRows
private theorem box14695_12_gram4_left_eq : splitChild? row14695Orientation.signs box14695_12_gram4_run0 0 0 2 3 (51501325905108) false = box14695_12_gram4_left := by decide +kernel

private def box14695_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram4_run0 0 0 2 3 (51501325905108) true).map Grid.toRows)
private def box14695_12_gram4_right : Option (Grid 12) := box14695_12_gram4_rightRows.map Grid.ofRows
private theorem box14695_12_gram4_right_eq : splitChild? row14695Orientation.signs box14695_12_gram4_run0 0 0 2 3 (51501325905108) true = box14695_12_gram4_right := by decide +kernel

private def box14695_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram4_left.bind (run row14695Orientation.signs 19 0xa296a63282a0a392a281a081a296a632a132a281a180a397a793a392a092a097a79382732130))).map Grid.toRows)
private def box14695_12_gram5_run0 : Option (Grid 12) := box14695_12_gram5_run0Rows.map Grid.ofRows
private theorem box14695_12_gram5_run0_eq : (box14695_12_gram4_left.bind (run row14695Orientation.signs 19 0xa296a63282a0a392a281a081a296a632a132a281a180a397a793a392a092a097a79382732130)) = box14695_12_gram5_run0 := by decide +kernel

private theorem box14695_12_gram5_run : box14695_12_gram4_left.bind (run row14695Orientation.signs 19 0xa296a63282a0a392a281a081a296a632a132a281a180a397a793a392a092a097a79382732130) = box14695_12_gram5_run0 :=
  box14695_12_gram5_run0_eq

private def box14695_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram5_run0 0 0 2 9 (-140339654262072) false).map Grid.toRows)
private def box14695_12_gram5_left : Option (Grid 12) := box14695_12_gram5_leftRows.map Grid.ofRows
private theorem box14695_12_gram5_left_eq : splitChild? row14695Orientation.signs box14695_12_gram5_run0 0 0 2 9 (-140339654262072) false = box14695_12_gram5_left := by decide +kernel

private def box14695_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram5_run0 0 0 2 9 (-140339654262072) true).map Grid.toRows)
private def box14695_12_gram5_right : Option (Grid 12) := box14695_12_gram5_rightRows.map Grid.ofRows
private theorem box14695_12_gram5_right_eq : splitChild? row14695Orientation.signs box14695_12_gram5_run0 0 0 2 9 (-140339654262072) true = box14695_12_gram5_right := by decide +kernel

private def box14695_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram5_left.bind (run row14695Orientation.signs 17 0xa362a632a231a321a18063a921a8a397a296a7938293a193a692a392a09282a0a290))).map Grid.toRows)
private def box14695_12_gram6_run0 : Option (Grid 12) := box14695_12_gram6_run0Rows.map Grid.ofRows
private theorem box14695_12_gram6_run0_eq : (box14695_12_gram5_left.bind (run row14695Orientation.signs 17 0xa362a632a231a321a18063a921a8a397a296a7938293a193a692a392a09282a0a290)) = box14695_12_gram6_run0 := by decide +kernel

private theorem box14695_12_gram6_run : box14695_12_gram5_left.bind (run row14695Orientation.signs 17 0xa362a632a231a321a18063a921a8a397a296a7938293a193a692a392a09282a0a290) = box14695_12_gram6_run0 :=
  box14695_12_gram6_run0_eq

def box14695_12_gram6 : Tree 12 := .close 17 0xa362a632a231a321a18063a921a8a397a296a7938293a193a692a392a09282a0a290
private theorem box14695_12_gram6_checked : box14695_12_gram6.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box14695_12_gram6_run (by decide +kernel)

private def box14695_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram5_right.bind (run row14695Orientation.signs 16 0xa154a532a1325132a231a32121a8a397a132a72121a8a397a793a3927298a296))).map Grid.toRows)
private def box14695_12_gram7_run0 : Option (Grid 12) := box14695_12_gram7_run0Rows.map Grid.ofRows
private theorem box14695_12_gram7_run0_eq : (box14695_12_gram5_right.bind (run row14695Orientation.signs 16 0xa154a532a1325132a231a32121a8a397a132a72121a8a397a793a3927298a296)) = box14695_12_gram7_run0 := by decide +kernel

private theorem box14695_12_gram7_run : box14695_12_gram5_right.bind (run row14695Orientation.signs 16 0xa154a532a1325132a231a32121a8a397a132a72121a8a397a793a3927298a296) = box14695_12_gram7_run0 :=
  box14695_12_gram7_run0_eq

def box14695_12_gram7 : Tree 12 := .close 16 0xa154a532a1325132a231a32121a8a397a132a72121a8a397a793a3927298a296
private theorem box14695_12_gram7_checked : box14695_12_gram7.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box14695_12_gram7_run (by decide +kernel)

def box14695_12_gram5 : Tree 12 := .split 19 0xa296a63282a0a392a281a081a296a632a132a281a180a397a793a392a092a097a79382732130 2 9 (-140339654262072) box14695_12_gram6 box14695_12_gram7
private theorem box14695_12_gram5_checked : box14695_12_gram5.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box14695_12_gram5_run box14695_12_gram5_left_eq box14695_12_gram5_right_eq box14695_12_gram6_checked box14695_12_gram7_checked

private def box14695_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram4_right.bind (run row14695Orientation.signs 3 0xa28182312130))).map Grid.toRows)
private def box14695_12_gram8_run0 : Option (Grid 12) := box14695_12_gram8_run0Rows.map Grid.ofRows
private theorem box14695_12_gram8_run0_eq : (box14695_12_gram4_right.bind (run row14695Orientation.signs 3 0xa28182312130)) = box14695_12_gram8_run0 := by decide +kernel

private theorem box14695_12_gram8_run : box14695_12_gram4_right.bind (run row14695Orientation.signs 3 0xa28182312130) = box14695_12_gram8_run0 :=
  box14695_12_gram8_run0_eq

def box14695_12_gram8 : Tree 12 := .close 3 0xa28182312130
private theorem box14695_12_gram8_checked : box14695_12_gram8.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box14695_12_gram8_run (by decide +kernel)

def box14695_12_gram4 : Tree 12 := .split 1 0xa296 2 3 (51501325905108) box14695_12_gram5 box14695_12_gram8
private theorem box14695_12_gram4_checked : box14695_12_gram4.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box14695_12_gram4_run box14695_12_gram4_left_eq box14695_12_gram4_right_eq box14695_12_gram5_checked box14695_12_gram8_checked

def box14695_12_gram2 : Tree 12 := .split 0 0x0 2 9 (-163089952817595) box14695_12_gram3 box14695_12_gram4
private theorem box14695_12_gram2_checked : box14695_12_gram2.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box14695_12_gram2_run box14695_12_gram2_left_eq box14695_12_gram2_right_eq box14695_12_gram3_checked box14695_12_gram4_checked

private def box14695_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram1_right.bind (run row14695Orientation.signs 14 0xa263a653a25353a2a392a352a5326532a28132419231823121304320))).map Grid.toRows)
private def box14695_12_gram9_run0 : Option (Grid 12) := box14695_12_gram9_run0Rows.map Grid.ofRows
private theorem box14695_12_gram9_run0_eq : (box14695_12_gram1_right.bind (run row14695Orientation.signs 14 0xa263a653a25353a2a392a352a5326532a28132419231823121304320)) = box14695_12_gram9_run0 := by decide +kernel

private theorem box14695_12_gram9_run : box14695_12_gram1_right.bind (run row14695Orientation.signs 14 0xa263a653a25353a2a392a352a5326532a28132419231823121304320) = box14695_12_gram9_run0 :=
  box14695_12_gram9_run0_eq

def box14695_12_gram9 : Tree 12 := .close 14 0xa263a653a25353a2a392a352a5326532a28132419231823121304320
private theorem box14695_12_gram9_checked : box14695_12_gram9.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box14695_12_gram9_run (by decide +kernel)

def box14695_12_gram1 : Tree 12 := .split 4 0xa297a29672933290 2 3 (76414490325758) box14695_12_gram2 box14695_12_gram9
private theorem box14695_12_gram1_checked : box14695_12_gram1.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box14695_12_gram1_run box14695_12_gram1_left_eq box14695_12_gram1_right_eq box14695_12_gram2_checked box14695_12_gram9_checked

private theorem box14695_12_gram10_run : box14695_12_gram0_right.bind (run row14695Orientation.signs 0 0x0) = box14695_12_gram0_right :=
  run_from_zero row14695Orientation.signs 0 box14695_12_gram0_right

private def box14695_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram0_right 0 0 2 3 (81729521715704) false).map Grid.toRows)
private def box14695_12_gram10_left : Option (Grid 12) := box14695_12_gram10_leftRows.map Grid.ofRows
private theorem box14695_12_gram10_left_eq : splitChild? row14695Orientation.signs box14695_12_gram0_right 0 0 2 3 (81729521715704) false = box14695_12_gram10_left := by decide +kernel

private def box14695_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram0_right 0 0 2 3 (81729521715704) true).map Grid.toRows)
private def box14695_12_gram10_right : Option (Grid 12) := box14695_12_gram10_rightRows.map Grid.ofRows
private theorem box14695_12_gram10_right_eq : splitChild? row14695Orientation.signs box14695_12_gram0_right 0 0 2 3 (81729521715704) true = box14695_12_gram10_right := by decide +kernel

private def box14695_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram10_left.bind (run row14695Orientation.signs 1 0x2130))).map Grid.toRows)
private def box14695_12_gram11_run0 : Option (Grid 12) := box14695_12_gram11_run0Rows.map Grid.ofRows
private theorem box14695_12_gram11_run0_eq : (box14695_12_gram10_left.bind (run row14695Orientation.signs 1 0x2130)) = box14695_12_gram11_run0 := by decide +kernel

private theorem box14695_12_gram11_run : box14695_12_gram10_left.bind (run row14695Orientation.signs 1 0x2130) = box14695_12_gram11_run0 :=
  box14695_12_gram11_run0_eq

private def box14695_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram11_run0 0 0 2 9 (-72088758595504) false).map Grid.toRows)
private def box14695_12_gram11_left : Option (Grid 12) := box14695_12_gram11_leftRows.map Grid.ofRows
private theorem box14695_12_gram11_left_eq : splitChild? row14695Orientation.signs box14695_12_gram11_run0 0 0 2 9 (-72088758595504) false = box14695_12_gram11_left := by decide +kernel

private def box14695_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram11_run0 0 0 2 9 (-72088758595504) true).map Grid.toRows)
private def box14695_12_gram11_right : Option (Grid 12) := box14695_12_gram11_rightRows.map Grid.ofRows
private theorem box14695_12_gram11_right_eq : splitChild? row14695Orientation.signs box14695_12_gram11_run0 0 0 2 9 (-72088758595504) true = box14695_12_gram11_right := by decide +kernel

private def box14695_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram11_left.bind (run row14695Orientation.signs 1 0xa296))).map Grid.toRows)
private def box14695_12_gram12_run0 : Option (Grid 12) := box14695_12_gram12_run0Rows.map Grid.ofRows
private theorem box14695_12_gram12_run0_eq : (box14695_12_gram11_left.bind (run row14695Orientation.signs 1 0xa296)) = box14695_12_gram12_run0 := by decide +kernel

private theorem box14695_12_gram12_run : box14695_12_gram11_left.bind (run row14695Orientation.signs 1 0xa296) = box14695_12_gram12_run0 :=
  box14695_12_gram12_run0_eq

private def box14695_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram12_run0 0 0 2 3 (54158841600081) false).map Grid.toRows)
private def box14695_12_gram12_left : Option (Grid 12) := box14695_12_gram12_leftRows.map Grid.ofRows
private theorem box14695_12_gram12_left_eq : splitChild? row14695Orientation.signs box14695_12_gram12_run0 0 0 2 3 (54158841600081) false = box14695_12_gram12_left := by decide +kernel

private def box14695_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram12_run0 0 0 2 3 (54158841600081) true).map Grid.toRows)
private def box14695_12_gram12_right : Option (Grid 12) := box14695_12_gram12_rightRows.map Grid.ofRows
private theorem box14695_12_gram12_right_eq : splitChild? row14695Orientation.signs box14695_12_gram12_run0 0 0 2 3 (54158841600081) true = box14695_12_gram12_right := by decide +kernel

private def box14695_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram12_left.bind (run row14695Orientation.signs 18 0x613261808697827380736172763270322197729361307298829381936532913260322130))).map Grid.toRows)
private def box14695_12_gram13_run0 : Option (Grid 12) := box14695_12_gram13_run0Rows.map Grid.ofRows
private theorem box14695_12_gram13_run0_eq : (box14695_12_gram12_left.bind (run row14695Orientation.signs 18 0x613261808697827380736172763270322197729361307298829381936532913260322130)) = box14695_12_gram13_run0 := by decide +kernel

private theorem box14695_12_gram13_run : box14695_12_gram12_left.bind (run row14695Orientation.signs 18 0x613261808697827380736172763270322197729361307298829381936532913260322130) = box14695_12_gram13_run0 :=
  box14695_12_gram13_run0_eq

private def box14695_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram13_run0 0 0 2 9 (-94839057151027) false).map Grid.toRows)
private def box14695_12_gram13_left : Option (Grid 12) := box14695_12_gram13_leftRows.map Grid.ofRows
private theorem box14695_12_gram13_left_eq : splitChild? row14695Orientation.signs box14695_12_gram13_run0 0 0 2 9 (-94839057151027) false = box14695_12_gram13_left := by decide +kernel

private def box14695_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_12_gram13_run0 0 0 2 9 (-94839057151027) true).map Grid.toRows)
private def box14695_12_gram13_right : Option (Grid 12) := box14695_12_gram13_rightRows.map Grid.ofRows
private theorem box14695_12_gram13_right_eq : splitChild? row14695Orientation.signs box14695_12_gram13_run0 0 0 2 9 (-94839057151027) true = box14695_12_gram13_right := by decide +kernel

private def box14695_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram13_left.bind (run row14695Orientation.signs 25 0x218551a4a532a1325132a32121a8a392a172a281a290a180a296a092a681a081a03161a9a397a193a792a392a29686929132))).map Grid.toRows)
private def box14695_12_gram14_run0 : Option (Grid 12) := box14695_12_gram14_run0Rows.map Grid.ofRows
private theorem box14695_12_gram14_run0_eq : (box14695_12_gram13_left.bind (run row14695Orientation.signs 25 0x218551a4a532a1325132a32121a8a392a172a281a290a180a296a092a681a081a03161a9a397a193a792a392a29686929132)) = box14695_12_gram14_run0 := by decide +kernel

private theorem box14695_12_gram14_run : box14695_12_gram13_left.bind (run row14695Orientation.signs 25 0x218551a4a532a1325132a32121a8a392a172a281a290a180a296a092a681a081a03161a9a397a193a792a392a29686929132) = box14695_12_gram14_run0 :=
  box14695_12_gram14_run0_eq

def box14695_12_gram14 : Tree 12 := .close 25 0x218551a4a532a1325132a32121a8a392a172a281a290a180a296a092a681a081a03161a9a397a193a792a392a29686929132
private theorem box14695_12_gram14_checked : box14695_12_gram14.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box14695_12_gram14_run (by decide +kernel)

private def box14695_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram13_right.bind (run row14695Orientation.signs 32 0xa4324251a241a3214321a290a180213051203210a39721975187a2967293719380734253a7927592a092509295329132a681a081a04192319031a7214321702140212130321061a92197a296428582937293a19381937193869295629132))).map Grid.toRows)
private def box14695_12_gram15_run0 : Option (Grid 12) := box14695_12_gram15_run0Rows.map Grid.ofRows
private theorem box14695_12_gram15_run0_eq : (box14695_12_gram13_right.bind (run row14695Orientation.signs 32 0xa4324251a241a3214321a290a180213051203210a39721975187a2967293719380734253a7927592a092509295329132a681a081a04192319031a7214321702140212130321061a92197a296428582937293a19381937193869295629132)) = box14695_12_gram15_run0 := by decide +kernel

private def box14695_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram15_run0.bind (run row14695Orientation.signs 15 0xa4324251a241a3214321a290a180213051203210a39721975187a2967293))).map Grid.toRows)
private def box14695_12_gram15_run32 : Option (Grid 12) := box14695_12_gram15_run32Rows.map Grid.ofRows
private theorem box14695_12_gram15_run32_eq : (box14695_12_gram15_run0.bind (run row14695Orientation.signs 15 0xa4324251a241a3214321a290a180213051203210a39721975187a2967293)) = box14695_12_gram15_run32 := by decide +kernel

private theorem box14695_12_gram15_run : box14695_12_gram13_right.bind (run row14695Orientation.signs 47 0xa4324251a241a3214321a290a180213051203210a39721975187a2967293719380734253a7927592a092509295329132a681a081a04192319031a7214321702140212130321061a92197a296428582937293a19381937193869295629132) = box14695_12_gram15_run32 :=
  run_from_eq row14695Orientation.signs 32 15 0xa4324251a241a3214321a290a180213051203210a39721975187a2967293719380734253a7927592a092509295329132a681a081a04192319031a7214321702140212130321061a92197a296428582937293a19381937193869295629132 box14695_12_gram15_run0_eq (box14695_12_gram15_run32_eq)

def box14695_12_gram15 : Tree 12 := .close 47 0xa4324251a241a3214321a290a180213051203210a39721975187a2967293719380734253a7927592a092509295329132a681a081a04192319031a7214321702140212130321061a92197a296428582937293a19381937193869295629132
private theorem box14695_12_gram15_checked : box14695_12_gram15.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box14695_12_gram15_run (by decide +kernel)

def box14695_12_gram13 : Tree 12 := .split 18 0x613261808697827380736172763270322197729361307298829381936532913260322130 2 9 (-94839057151027) box14695_12_gram14 box14695_12_gram15
private theorem box14695_12_gram13_checked : box14695_12_gram13.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box14695_12_gram13_run box14695_12_gram13_left_eq box14695_12_gram13_right_eq box14695_12_gram14_checked box14695_12_gram15_checked

private def box14695_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram12_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130))).map Grid.toRows)
private def box14695_12_gram16_run0 : Option (Grid 12) := box14695_12_gram16_run0Rows.map Grid.ofRows
private theorem box14695_12_gram16_run0_eq : (box14695_12_gram12_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130)) = box14695_12_gram16_run0 := by decide +kernel

private theorem box14695_12_gram16_run : box14695_12_gram12_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130) = box14695_12_gram16_run0 :=
  box14695_12_gram16_run0_eq

def box14695_12_gram16 : Tree 12 := .close 5 0xa792a281823172302130
private theorem box14695_12_gram16_checked : box14695_12_gram16.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box14695_12_gram16_run (by decide +kernel)

def box14695_12_gram12 : Tree 12 := .split 1 0xa296 2 3 (54158841600081) box14695_12_gram13 box14695_12_gram16
private theorem box14695_12_gram12_checked : box14695_12_gram12.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box14695_12_gram12_run box14695_12_gram12_left_eq box14695_12_gram12_right_eq box14695_12_gram13_checked box14695_12_gram16_checked

private def box14695_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram11_right.bind (run row14695Orientation.signs 8 0x97327291729021303210729882932193))).map Grid.toRows)
private def box14695_12_gram17_run0 : Option (Grid 12) := box14695_12_gram17_run0Rows.map Grid.ofRows
private theorem box14695_12_gram17_run0_eq : (box14695_12_gram11_right.bind (run row14695Orientation.signs 8 0x97327291729021303210729882932193)) = box14695_12_gram17_run0 := by decide +kernel

private theorem box14695_12_gram17_run : box14695_12_gram11_right.bind (run row14695Orientation.signs 8 0x97327291729021303210729882932193) = box14695_12_gram17_run0 :=
  box14695_12_gram17_run0_eq

def box14695_12_gram17 : Tree 12 := .close 8 0x97327291729021303210729882932193
private theorem box14695_12_gram17_checked : box14695_12_gram17.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box14695_12_gram17_run (by decide +kernel)

def box14695_12_gram11 : Tree 12 := .split 1 0x2130 2 9 (-72088758595504) box14695_12_gram12 box14695_12_gram17
private theorem box14695_12_gram11_checked : box14695_12_gram11.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box14695_12_gram11_run box14695_12_gram11_left_eq box14695_12_gram11_right_eq box14695_12_gram12_checked box14695_12_gram17_checked

private def box14695_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_12_gram10_right.bind (run row14695Orientation.signs 3 0x324121304320))).map Grid.toRows)
private def box14695_12_gram18_run0 : Option (Grid 12) := box14695_12_gram18_run0Rows.map Grid.ofRows
private theorem box14695_12_gram18_run0_eq : (box14695_12_gram10_right.bind (run row14695Orientation.signs 3 0x324121304320)) = box14695_12_gram18_run0 := by decide +kernel

private theorem box14695_12_gram18_run : box14695_12_gram10_right.bind (run row14695Orientation.signs 3 0x324121304320) = box14695_12_gram18_run0 :=
  box14695_12_gram18_run0_eq

def box14695_12_gram18 : Tree 12 := .close 3 0x324121304320
private theorem box14695_12_gram18_checked : box14695_12_gram18.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box14695_12_gram18_run (by decide +kernel)

def box14695_12_gram10 : Tree 12 := .split 0 0x0 2 3 (81729521715704) box14695_12_gram11 box14695_12_gram18
private theorem box14695_12_gram10_checked : box14695_12_gram10.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box14695_12_gram10_run box14695_12_gram10_left_eq box14695_12_gram10_right_eq box14695_12_gram11_checked box14695_12_gram18_checked

def box14695_12_gram0 : Tree 12 := .split 8 0xa5844031326095a8a697425343817230 2 9 (-117589355706549) box14695_12_gram1 box14695_12_gram10
private theorem box14695_12_gram0_checked : box14695_12_gram0.checkToFrom row14695Orientation.signs (fun _ => false) box14695_12_start = true :=
  Tree.checkToFrom_split_eq box14695_12_gram0_run box14695_12_gram0_left_eq box14695_12_gram0_right_eq box14695_12_gram1_checked box14695_12_gram10_checked

def box14695_12 : CoherenceTree 12 := .box box14695_12_gram0

theorem box14695_12_checked : box14695_12.withAngles row14695Pattern row14695Orientation.signs row14695Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14695Pattern) (s := row14695Orientation.signs) (cuts := row14695Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box14695_12_gram0)
    box14695_12_start_eq box14695_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
