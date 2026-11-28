module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

/-! # Gram checks for row 11104 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram58_right.bind (run row11104Orientation.signs 6 0x726392433240936465434031))).map Grid.toRows)
private def box11104_14_gram106_run0 : Option (Grid 12) := box11104_14_gram106_run0Rows.map Grid.ofRows
private theorem box11104_14_gram106_run0_eq : (box11104_14_gram58_right.bind (run row11104Orientation.signs 6 0x726392433240936465434031)) = box11104_14_gram106_run0 := by decide +kernel

private theorem box11104_14_gram106_run : box11104_14_gram58_right.bind (run row11104Orientation.signs 6 0x726392433240936465434031) = box11104_14_gram106_run0 :=
  box11104_14_gram106_run0_eq

private def box11104_14_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram106_run0 0 0 3 6 (90566692638290) false).map Grid.toRows)
private def box11104_14_gram106_left : Option (Grid 12) := box11104_14_gram106_leftRows.map Grid.ofRows
private theorem box11104_14_gram106_left_eq : splitChild? row11104Orientation.signs box11104_14_gram106_run0 0 0 3 6 (90566692638290) false = box11104_14_gram106_left := by decide +kernel

private def box11104_14_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram106_run0 0 0 3 6 (90566692638290) true).map Grid.toRows)
private def box11104_14_gram106_right : Option (Grid 12) := box11104_14_gram106_rightRows.map Grid.ofRows
private theorem box11104_14_gram106_right_eq : splitChild? row11104Orientation.signs box11104_14_gram106_run0 0 0 3 6 (90566692638290) true = box11104_14_gram106_right := by decide +kernel

private def box11104_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram106_left.bind (run row11104Orientation.signs 4 0xa254546375626532))).map Grid.toRows)
private def box11104_14_gram107_run0 : Option (Grid 12) := box11104_14_gram107_run0Rows.map Grid.ofRows
private theorem box11104_14_gram107_run0_eq : (box11104_14_gram106_left.bind (run row11104Orientation.signs 4 0xa254546375626532)) = box11104_14_gram107_run0 := by decide +kernel

private theorem box11104_14_gram107_run : box11104_14_gram106_left.bind (run row11104Orientation.signs 4 0xa254546375626532) = box11104_14_gram107_run0 :=
  box11104_14_gram107_run0_eq

private def box11104_14_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram107_run0 0 0 3 4 (86370567182594) false).map Grid.toRows)
private def box11104_14_gram107_left : Option (Grid 12) := box11104_14_gram107_leftRows.map Grid.ofRows
private theorem box11104_14_gram107_left_eq : splitChild? row11104Orientation.signs box11104_14_gram107_run0 0 0 3 4 (86370567182594) false = box11104_14_gram107_left := by decide +kernel

private def box11104_14_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram107_run0 0 0 3 4 (86370567182594) true).map Grid.toRows)
private def box11104_14_gram107_right : Option (Grid 12) := box11104_14_gram107_rightRows.map Grid.ofRows
private theorem box11104_14_gram107_right_eq : splitChild? row11104Orientation.signs box11104_14_gram107_run0 0 0 3 4 (86370567182594) true = box11104_14_gram107_right := by decide +kernel

private def box11104_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram107_left.bind (run row11104Orientation.signs 32 0x80438490804384908043b4908490b0979264b0734263706387539062604232407430b09892647563426370639043804390626532603260313240b3989364426384536143504340313240))).map Grid.toRows)
private def box11104_14_gram108_run0 : Option (Grid 12) := box11104_14_gram108_run0Rows.map Grid.ofRows
private theorem box11104_14_gram108_run0_eq : (box11104_14_gram107_left.bind (run row11104Orientation.signs 32 0x80438490804384908043b4908490b0979264b0734263706387539062604232407430b09892647563426370639043804390626532603260313240b3989364426384536143504340313240)) = box11104_14_gram108_run0 := by decide +kernel

private def box11104_14_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram108_run0.bind (run row11104Orientation.signs 5 0x80438490804384908043))).map Grid.toRows)
private def box11104_14_gram108_run32 : Option (Grid 12) := box11104_14_gram108_run32Rows.map Grid.ofRows
private theorem box11104_14_gram108_run32_eq : (box11104_14_gram108_run0.bind (run row11104Orientation.signs 5 0x80438490804384908043)) = box11104_14_gram108_run32 := by decide +kernel

private theorem box11104_14_gram108_run : box11104_14_gram107_left.bind (run row11104Orientation.signs 37 0x80438490804384908043b4908490b0979264b0734263706387539062604232407430b09892647563426370639043804390626532603260313240b3989364426384536143504340313240) = box11104_14_gram108_run32 :=
  run_from_eq row11104Orientation.signs 32 5 0x80438490804384908043b4908490b0979264b0734263706387539062604232407430b09892647563426370639043804390626532603260313240b3989364426384536143504340313240 box11104_14_gram108_run0_eq (box11104_14_gram108_run32_eq)

private def box11104_14_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram108_run32 0 0 3 6 (80268637575026) false).map Grid.toRows)
private def box11104_14_gram108_left : Option (Grid 12) := box11104_14_gram108_leftRows.map Grid.ofRows
private theorem box11104_14_gram108_left_eq : splitChild? row11104Orientation.signs box11104_14_gram108_run32 0 0 3 6 (80268637575026) false = box11104_14_gram108_left := by decide +kernel

private def box11104_14_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram108_run32 0 0 3 6 (80268637575026) true).map Grid.toRows)
private def box11104_14_gram108_right : Option (Grid 12) := box11104_14_gram108_rightRows.map Grid.ofRows
private theorem box11104_14_gram108_right_eq : splitChild? row11104Orientation.signs box11104_14_gram108_run32 0 0 3 6 (80268637575026) true = box11104_14_gram108_right := by decide +kernel

private def box11104_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram108_left.bind (run row11104Orientation.signs 32 0xb2a3a243a3b2b372b376b685b285b673b573b3a2a37275b8b297b285a274b57387638753a25386438243a3418490b540a34075b8b097a09775637063875380439062653260318490b480b5403240a7b9b497a197b09797649264b273876375637463546372634263716370639143614360439362906265326031))).map Grid.toRows)
private def box11104_14_gram109_run0 : Option (Grid 12) := box11104_14_gram109_run0Rows.map Grid.ofRows
private theorem box11104_14_gram109_run0_eq : (box11104_14_gram108_left.bind (run row11104Orientation.signs 32 0xb2a3a243a3b2b372b376b685b285b673b573b3a2a37275b8b297b285a274b57387638753a25386438243a3418490b540a34075b8b097a09775637063875380439062653260318490b480b5403240a7b9b497a197b09797649264b273876375637463546372634263716370639143614360439362906265326031)) = box11104_14_gram109_run0 := by decide +kernel

private def box11104_14_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram109_run0.bind (run row11104Orientation.signs 29 0xb2a3a243a3b2b372b376b685b285b673b573b3a2a37275b8b297b285a274b57387638753a25386438243a3418490b540a34075b8b097a0977563))).map Grid.toRows)
private def box11104_14_gram109_run32 : Option (Grid 12) := box11104_14_gram109_run32Rows.map Grid.ofRows
private theorem box11104_14_gram109_run32_eq : (box11104_14_gram109_run0.bind (run row11104Orientation.signs 29 0xb2a3a243a3b2b372b376b685b285b673b573b3a2a37275b8b297b285a274b57387638753a25386438243a3418490b540a34075b8b097a0977563)) = box11104_14_gram109_run32 := by decide +kernel

private theorem box11104_14_gram109_run : box11104_14_gram108_left.bind (run row11104Orientation.signs 61 0xb2a3a243a3b2b372b376b685b285b673b573b3a2a37275b8b297b285a274b57387638753a25386438243a3418490b540a34075b8b097a09775637063875380439062653260318490b480b5403240a7b9b497a197b09797649264b273876375637463546372634263716370639143614360439362906265326031) = box11104_14_gram109_run32 :=
  run_from_eq row11104Orientation.signs 32 29 0xb2a3a243a3b2b372b376b685b285b673b573b3a2a37275b8b297b285a274b57387638753a25386438243a3418490b540a34075b8b097a09775637063875380439062653260318490b480b5403240a7b9b497a197b09797649264b273876375637463546372634263716370639143614360439362906265326031 box11104_14_gram109_run0_eq (box11104_14_gram109_run32_eq)

def box11104_14_gram109 : Tree 12 := .close 61 0xb2a3a243a3b2b372b376b685b285b673b573b3a2a37275b8b297b285a274b57387638753a25386438243a3418490b540a34075b8b097a09775637063875380439062653260318490b480b5403240a7b9b497a197b09797649264b273876375637463546372634263716370639143614360439362906265326031
private theorem box11104_14_gram109_checked : box11104_14_gram109.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram108_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram109_run (by decide +kernel)

private def box11104_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram108_right.bind (run row11104Orientation.signs 29 0x32b7b386b685b2853264b5737563726386438243436265328490b540324075b8b398b097b58493643264b4838763846342637063906260326031))).map Grid.toRows)
private def box11104_14_gram110_run0 : Option (Grid 12) := box11104_14_gram110_run0Rows.map Grid.ofRows
private theorem box11104_14_gram110_run0_eq : (box11104_14_gram108_right.bind (run row11104Orientation.signs 29 0x32b7b386b685b2853264b5737563726386438243436265328490b540324075b8b398b097b58493643264b4838763846342637063906260326031)) = box11104_14_gram110_run0 := by decide +kernel

private theorem box11104_14_gram110_run : box11104_14_gram108_right.bind (run row11104Orientation.signs 29 0x32b7b386b685b2853264b5737563726386438243436265328490b540324075b8b398b097b58493643264b4838763846342637063906260326031) = box11104_14_gram110_run0 :=
  box11104_14_gram110_run0_eq

def box11104_14_gram110 : Tree 12 := .close 29 0x32b7b386b685b2853264b5737563726386438243436265328490b540324075b8b398b097b58493643264b4838763846342637063906260326031
private theorem box11104_14_gram110_checked : box11104_14_gram110.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram108_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram110_run (by decide +kernel)

def box11104_14_gram108 : Tree 12 := .split 37 0x80438490804384908043b4908490b0979264b0734263706387539062604232407430b09892647563426370639043804390626532603260313240b3989364426384536143504340313240 3 6 (80268637575026) box11104_14_gram109 box11104_14_gram110
private theorem box11104_14_gram108_checked : box11104_14_gram108.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram107_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram108_run box11104_14_gram108_left_eq box11104_14_gram108_right_eq box11104_14_gram109_checked box11104_14_gram110_checked

private def box11104_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram107_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_14_gram111_run0 : Option (Grid 12) := box11104_14_gram111_run0Rows.map Grid.ofRows
private theorem box11104_14_gram111_run0_eq : (box11104_14_gram107_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_14_gram111_run0 := by decide +kernel

private theorem box11104_14_gram111_run : box11104_14_gram107_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_14_gram111_run0 :=
  box11104_14_gram111_run0_eq

def box11104_14_gram111 : Tree 12 := .close 3 0x432032644031
private theorem box11104_14_gram111_checked : box11104_14_gram111.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram107_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram111_run (by decide +kernel)

def box11104_14_gram107 : Tree 12 := .split 4 0xa254546375626532 3 4 (86370567182594) box11104_14_gram108 box11104_14_gram111
private theorem box11104_14_gram107_checked : box11104_14_gram107.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram106_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram107_run box11104_14_gram107_left_eq box11104_14_gram107_right_eq box11104_14_gram108_checked box11104_14_gram111_checked

private def box11104_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram106_right.bind (run row11104Orientation.signs 2 0x43203264))).map Grid.toRows)
private def box11104_14_gram112_run0 : Option (Grid 12) := box11104_14_gram112_run0Rows.map Grid.ofRows
private theorem box11104_14_gram112_run0_eq : (box11104_14_gram106_right.bind (run row11104Orientation.signs 2 0x43203264)) = box11104_14_gram112_run0 := by decide +kernel

private theorem box11104_14_gram112_run : box11104_14_gram106_right.bind (run row11104Orientation.signs 2 0x43203264) = box11104_14_gram112_run0 :=
  box11104_14_gram112_run0_eq

def box11104_14_gram112 : Tree 12 := .close 2 0x43203264
private theorem box11104_14_gram112_checked : box11104_14_gram112.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram106_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram112_run (by decide +kernel)

def box11104_14_gram106 : Tree 12 := .split 6 0x726392433240936465434031 3 6 (90566692638290) box11104_14_gram107 box11104_14_gram112
theorem box11104_14_gram106_checked : box11104_14_gram106.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram106_run box11104_14_gram106_left_eq box11104_14_gram106_right_eq box11104_14_gram107_checked box11104_14_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
