module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

/-! # Gram checks for row 19941 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_17_gram243_run : box19941_17_gram161_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram161_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram161_right

private def box19941_17_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram161_right 0 0 1 11 (68858685215994) false).map Grid.toRows)
private def box19941_17_gram243_left : Option (Grid 12) := box19941_17_gram243_leftRows.map Grid.ofRows
private theorem box19941_17_gram243_left_eq : splitChild? row19941Orientation.signs box19941_17_gram161_right 0 0 1 11 (68858685215994) false = box19941_17_gram243_left := by decide +kernel

private def box19941_17_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram161_right 0 0 1 11 (68858685215994) true).map Grid.toRows)
private def box19941_17_gram243_right : Option (Grid 12) := box19941_17_gram243_rightRows.map Grid.ofRows
private theorem box19941_17_gram243_right_eq : splitChild? row19941Orientation.signs box19941_17_gram161_right 0 0 1 11 (68858685215994) true = box19941_17_gram243_right := by decide +kernel

private theorem box19941_17_gram244_run : box19941_17_gram243_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram243_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram243_left

private def box19941_17_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram243_left 0 0 3 11 (-68858685215995) false).map Grid.toRows)
private def box19941_17_gram244_left : Option (Grid 12) := box19941_17_gram244_leftRows.map Grid.ofRows
private theorem box19941_17_gram244_left_eq : splitChild? row19941Orientation.signs box19941_17_gram243_left 0 0 3 11 (-68858685215995) false = box19941_17_gram244_left := by decide +kernel

private def box19941_17_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram243_left 0 0 3 11 (-68858685215995) true).map Grid.toRows)
private def box19941_17_gram244_right : Option (Grid 12) := box19941_17_gram244_rightRows.map Grid.ofRows
private theorem box19941_17_gram244_right_eq : splitChild? row19941Orientation.signs box19941_17_gram243_left 0 0 3 11 (-68858685215995) true = box19941_17_gram244_right := by decide +kernel

private theorem box19941_17_gram245_run : box19941_17_gram244_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram244_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram244_left

private def box19941_17_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram244_left 0 0 4 11 (161028099272603) false).map Grid.toRows)
private def box19941_17_gram245_left : Option (Grid 12) := box19941_17_gram245_leftRows.map Grid.ofRows
private theorem box19941_17_gram245_left_eq : splitChild? row19941Orientation.signs box19941_17_gram244_left 0 0 4 11 (161028099272603) false = box19941_17_gram245_left := by decide +kernel

private def box19941_17_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram244_left 0 0 4 11 (161028099272603) true).map Grid.toRows)
private def box19941_17_gram245_right : Option (Grid 12) := box19941_17_gram245_rightRows.map Grid.ofRows
private theorem box19941_17_gram245_right_eq : splitChild? row19941Orientation.signs box19941_17_gram244_left 0 0 4 11 (161028099272603) true = box19941_17_gram245_right := by decide +kernel

private theorem box19941_17_gram246_run : box19941_17_gram245_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram245_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram245_left

private def box19941_17_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram245_left 0 0 1 11 (45816331701842) false).map Grid.toRows)
private def box19941_17_gram246_left : Option (Grid 12) := box19941_17_gram246_leftRows.map Grid.ofRows
private theorem box19941_17_gram246_left_eq : splitChild? row19941Orientation.signs box19941_17_gram245_left 0 0 1 11 (45816331701842) false = box19941_17_gram246_left := by decide +kernel

private def box19941_17_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram245_left 0 0 1 11 (45816331701842) true).map Grid.toRows)
private def box19941_17_gram246_right : Option (Grid 12) := box19941_17_gram246_rightRows.map Grid.ofRows
private theorem box19941_17_gram246_right_eq : splitChild? row19941Orientation.signs box19941_17_gram245_left 0 0 1 11 (45816331701842) true = box19941_17_gram246_right := by decide +kernel

private def box19941_17_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram246_left.bind (run row19941Orientation.signs 25 0x43b554b3b453536265323240632043b542b554b3b253b31053104310b0526052504143b0b310b210b05254b140b1b231b031))).map Grid.toRows)
private def box19941_17_gram247_run0 : Option (Grid 12) := box19941_17_gram247_run0Rows.map Grid.ofRows
private theorem box19941_17_gram247_run0_eq : (box19941_17_gram246_left.bind (run row19941Orientation.signs 25 0x43b554b3b453536265323240632043b542b554b3b253b31053104310b0526052504143b0b310b210b05254b140b1b231b031)) = box19941_17_gram247_run0 := by decide +kernel

private theorem box19941_17_gram247_run : box19941_17_gram246_left.bind (run row19941Orientation.signs 25 0x43b554b3b453536265323240632043b542b554b3b253b31053104310b0526052504143b0b310b210b05254b140b1b231b031) = box19941_17_gram247_run0 :=
  box19941_17_gram247_run0_eq

def box19941_17_gram247 : Tree 12 := .close 25 0x43b554b3b453536265323240632043b542b554b3b253b31053104310b0526052504143b0b310b210b05254b140b1b231b031
private theorem box19941_17_gram247_checked : box19941_17_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram246_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram247_run (by decide +kernel)

private def box19941_17_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram246_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_17_gram248_run0 : Option (Grid 12) := box19941_17_gram248_run0Rows.map Grid.ofRows
private theorem box19941_17_gram248_run0_eq : (box19941_17_gram246_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_17_gram248_run0 := by decide +kernel

private theorem box19941_17_gram248_run : box19941_17_gram246_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_17_gram248_run0 :=
  box19941_17_gram248_run0_eq

private def box19941_17_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram248_run0 0 0 3 11 (-91901038730147) false).map Grid.toRows)
private def box19941_17_gram248_left : Option (Grid 12) := box19941_17_gram248_leftRows.map Grid.ofRows
private theorem box19941_17_gram248_left_eq : splitChild? row19941Orientation.signs box19941_17_gram248_run0 0 0 3 11 (-91901038730147) false = box19941_17_gram248_left := by decide +kernel

private def box19941_17_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram248_run0 0 0 3 11 (-91901038730147) true).map Grid.toRows)
private def box19941_17_gram248_right : Option (Grid 12) := box19941_17_gram248_rightRows.map Grid.ofRows
private theorem box19941_17_gram248_right_eq : splitChild? row19941Orientation.signs box19941_17_gram248_run0 0 0 3 11 (-91901038730147) true = box19941_17_gram248_right := by decide +kernel

private def box19941_17_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram248_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_17_gram249_run0 : Option (Grid 12) := box19941_17_gram249_run0Rows.map Grid.ofRows
private theorem box19941_17_gram249_run0_eq : (box19941_17_gram248_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_17_gram249_run0 := by decide +kernel

private theorem box19941_17_gram249_run : box19941_17_gram248_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_17_gram249_run0 :=
  box19941_17_gram249_run0_eq

private def box19941_17_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram249_run0 0 0 4 11 (137985745758451) false).map Grid.toRows)
private def box19941_17_gram249_left : Option (Grid 12) := box19941_17_gram249_leftRows.map Grid.ofRows
private theorem box19941_17_gram249_left_eq : splitChild? row19941Orientation.signs box19941_17_gram249_run0 0 0 4 11 (137985745758451) false = box19941_17_gram249_left := by decide +kernel

private def box19941_17_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram249_run0 0 0 4 11 (137985745758451) true).map Grid.toRows)
private def box19941_17_gram249_right : Option (Grid 12) := box19941_17_gram249_rightRows.map Grid.ofRows
private theorem box19941_17_gram249_right_eq : splitChild? row19941Orientation.signs box19941_17_gram249_run0 0 0 4 11 (137985745758451) true = box19941_17_gram249_right := by decide +kernel

private def box19941_17_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram249_left.bind (run row19941Orientation.signs 6 0xb07470b3b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_17_gram250_run0 : Option (Grid 12) := box19941_17_gram250_run0Rows.map Grid.ofRows
private theorem box19941_17_gram250_run0_eq : (box19941_17_gram249_left.bind (run row19941Orientation.signs 6 0xb07470b3b07370b1b7a1a1b4)) = box19941_17_gram250_run0 := by decide +kernel

private theorem box19941_17_gram250_run : box19941_17_gram249_left.bind (run row19941Orientation.signs 6 0xb07470b3b07370b1b7a1a1b4) = box19941_17_gram250_run0 :=
  box19941_17_gram250_run0_eq

def box19941_17_gram250 : Tree 12 := .close 6 0xb07470b3b07370b1b7a1a1b4
private theorem box19941_17_gram250_checked : box19941_17_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram249_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram250_run (by decide +kernel)

private def box19941_17_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram249_right.bind (run row19941Orientation.signs 7 0x807487b370b3b7a174baa1b484b0))).map Grid.toRows)
private def box19941_17_gram251_run0 : Option (Grid 12) := box19941_17_gram251_run0Rows.map Grid.ofRows
private theorem box19941_17_gram251_run0_eq : (box19941_17_gram249_right.bind (run row19941Orientation.signs 7 0x807487b370b3b7a174baa1b484b0)) = box19941_17_gram251_run0 := by decide +kernel

private theorem box19941_17_gram251_run : box19941_17_gram249_right.bind (run row19941Orientation.signs 7 0x807487b370b3b7a174baa1b484b0) = box19941_17_gram251_run0 :=
  box19941_17_gram251_run0_eq

def box19941_17_gram251 : Tree 12 := .close 7 0x807487b370b3b7a174baa1b484b0
private theorem box19941_17_gram251_checked : box19941_17_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram249_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram251_run (by decide +kernel)

def box19941_17_gram249 : Tree 12 := .split 2 0x74bab731 4 11 (137985745758451) box19941_17_gram250 box19941_17_gram251
private theorem box19941_17_gram249_checked : box19941_17_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram248_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram249_run box19941_17_gram249_left_eq box19941_17_gram249_right_eq box19941_17_gram250_checked box19941_17_gram251_checked

private def box19941_17_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram248_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_17_gram252_run0 : Option (Grid 12) := box19941_17_gram252_run0Rows.map Grid.ofRows
private theorem box19941_17_gram252_run0_eq : (box19941_17_gram248_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_17_gram252_run0 := by decide +kernel

private theorem box19941_17_gram252_run : box19941_17_gram248_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_17_gram252_run0 :=
  box19941_17_gram252_run0_eq

def box19941_17_gram252 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_17_gram252_checked : box19941_17_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram248_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram252_run (by decide +kernel)

def box19941_17_gram248 : Tree 12 := .split 1 0xb051 3 11 (-91901038730147) box19941_17_gram249 box19941_17_gram252
private theorem box19941_17_gram248_checked : box19941_17_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram246_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram248_run box19941_17_gram248_left_eq box19941_17_gram248_right_eq box19941_17_gram249_checked box19941_17_gram252_checked

def box19941_17_gram246 : Tree 12 := .split 0 0x0 1 11 (45816331701842) box19941_17_gram247 box19941_17_gram248
private theorem box19941_17_gram246_checked : box19941_17_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram245_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram246_run box19941_17_gram246_left_eq box19941_17_gram246_right_eq box19941_17_gram247_checked box19941_17_gram248_checked

private def box19941_17_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram245_right.bind (run row19941Orientation.signs 2 0xb1a454b1))).map Grid.toRows)
private def box19941_17_gram253_run0 : Option (Grid 12) := box19941_17_gram253_run0Rows.map Grid.ofRows
private theorem box19941_17_gram253_run0_eq : (box19941_17_gram245_right.bind (run row19941Orientation.signs 2 0xb1a454b1)) = box19941_17_gram253_run0 := by decide +kernel

private theorem box19941_17_gram253_run : box19941_17_gram245_right.bind (run row19941Orientation.signs 2 0xb1a454b1) = box19941_17_gram253_run0 :=
  box19941_17_gram253_run0_eq

private def box19941_17_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram253_run0 0 0 4 11 (184070452786755) false).map Grid.toRows)
private def box19941_17_gram253_left : Option (Grid 12) := box19941_17_gram253_leftRows.map Grid.ofRows
private theorem box19941_17_gram253_left_eq : splitChild? row19941Orientation.signs box19941_17_gram253_run0 0 0 4 11 (184070452786755) false = box19941_17_gram253_left := by decide +kernel

private def box19941_17_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram253_run0 0 0 4 11 (184070452786755) true).map Grid.toRows)
private def box19941_17_gram253_right : Option (Grid 12) := box19941_17_gram253_rightRows.map Grid.ofRows
private theorem box19941_17_gram253_right_eq : splitChild? row19941Orientation.signs box19941_17_gram253_run0 0 0 4 11 (184070452786755) true = box19941_17_gram253_right := by decide +kernel

private def box19941_17_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram253_left.bind (run row19941Orientation.signs 16 0xb47575b4b7a4b74354b174b5b17575b4745175ba74ba43b774b1b7a1a5b4a1b4))).map Grid.toRows)
private def box19941_17_gram254_run0 : Option (Grid 12) := box19941_17_gram254_run0Rows.map Grid.ofRows
private theorem box19941_17_gram254_run0_eq : (box19941_17_gram253_left.bind (run row19941Orientation.signs 16 0xb47575b4b7a4b74354b174b5b17575b4745175ba74ba43b774b1b7a1a5b4a1b4)) = box19941_17_gram254_run0 := by decide +kernel

private theorem box19941_17_gram254_run : box19941_17_gram253_left.bind (run row19941Orientation.signs 16 0xb47575b4b7a4b74354b174b5b17575b4745175ba74ba43b774b1b7a1a5b4a1b4) = box19941_17_gram254_run0 :=
  box19941_17_gram254_run0_eq

def box19941_17_gram254 : Tree 12 := .close 16 0xb47575b4b7a4b74354b174b5b17575b4745175ba74ba43b774b1b7a1a5b4a1b4
private theorem box19941_17_gram254_checked : box19941_17_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram253_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram254_run (by decide +kernel)

private def box19941_17_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram253_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_17_gram255_run0 : Option (Grid 12) := box19941_17_gram255_run0Rows.map Grid.ofRows
private theorem box19941_17_gram255_run0_eq : (box19941_17_gram253_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_17_gram255_run0 := by decide +kernel

private theorem box19941_17_gram255_run : box19941_17_gram253_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_17_gram255_run0 :=
  box19941_17_gram255_run0_eq

def box19941_17_gram255 : Tree 12 := .close 1 0xb084
private theorem box19941_17_gram255_checked : box19941_17_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram253_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram255_run (by decide +kernel)

def box19941_17_gram253 : Tree 12 := .split 2 0xb1a454b1 4 11 (184070452786755) box19941_17_gram254 box19941_17_gram255
private theorem box19941_17_gram253_checked : box19941_17_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram245_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram253_run box19941_17_gram253_left_eq box19941_17_gram253_right_eq box19941_17_gram254_checked box19941_17_gram255_checked

def box19941_17_gram245 : Tree 12 := .split 0 0x0 4 11 (161028099272603) box19941_17_gram246 box19941_17_gram253
private theorem box19941_17_gram245_checked : box19941_17_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram244_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram245_run box19941_17_gram245_left_eq box19941_17_gram245_right_eq box19941_17_gram246_checked box19941_17_gram253_checked

private def box19941_17_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram244_right.bind (run row19941Orientation.signs 3 0xb35232b1b231))).map Grid.toRows)
private def box19941_17_gram256_run0 : Option (Grid 12) := box19941_17_gram256_run0Rows.map Grid.ofRows
private theorem box19941_17_gram256_run0_eq : (box19941_17_gram244_right.bind (run row19941Orientation.signs 3 0xb35232b1b231)) = box19941_17_gram256_run0 := by decide +kernel

private theorem box19941_17_gram256_run : box19941_17_gram244_right.bind (run row19941Orientation.signs 3 0xb35232b1b231) = box19941_17_gram256_run0 :=
  box19941_17_gram256_run0_eq

def box19941_17_gram256 : Tree 12 := .close 3 0xb35232b1b231
private theorem box19941_17_gram256_checked : box19941_17_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram244_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram256_run (by decide +kernel)

def box19941_17_gram244 : Tree 12 := .split 0 0x0 3 11 (-68858685215995) box19941_17_gram245 box19941_17_gram256
private theorem box19941_17_gram244_checked : box19941_17_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram243_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram244_run box19941_17_gram244_left_eq box19941_17_gram244_right_eq box19941_17_gram245_checked box19941_17_gram256_checked

private theorem box19941_17_gram257_run : box19941_17_gram243_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram243_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram243_right

private def box19941_17_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram243_right 0 0 3 11 (-68858685215995) false).map Grid.toRows)
private def box19941_17_gram257_left : Option (Grid 12) := box19941_17_gram257_leftRows.map Grid.ofRows
private theorem box19941_17_gram257_left_eq : splitChild? row19941Orientation.signs box19941_17_gram243_right 0 0 3 11 (-68858685215995) false = box19941_17_gram257_left := by decide +kernel

private def box19941_17_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram243_right 0 0 3 11 (-68858685215995) true).map Grid.toRows)
private def box19941_17_gram257_right : Option (Grid 12) := box19941_17_gram257_rightRows.map Grid.ofRows
private theorem box19941_17_gram257_right_eq : splitChild? row19941Orientation.signs box19941_17_gram243_right 0 0 3 11 (-68858685215995) true = box19941_17_gram257_right := by decide +kernel

private theorem box19941_17_gram258_run : box19941_17_gram257_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram257_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram257_left

private def box19941_17_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram257_left 0 0 4 11 (161028099272603) false).map Grid.toRows)
private def box19941_17_gram258_left : Option (Grid 12) := box19941_17_gram258_leftRows.map Grid.ofRows
private theorem box19941_17_gram258_left_eq : splitChild? row19941Orientation.signs box19941_17_gram257_left 0 0 4 11 (161028099272603) false = box19941_17_gram258_left := by decide +kernel

private def box19941_17_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram257_left 0 0 4 11 (161028099272603) true).map Grid.toRows)
private def box19941_17_gram258_right : Option (Grid 12) := box19941_17_gram258_rightRows.map Grid.ofRows
private theorem box19941_17_gram258_right_eq : splitChild? row19941Orientation.signs box19941_17_gram257_left 0 0 4 11 (161028099272603) true = box19941_17_gram258_right := by decide +kernel

private theorem box19941_17_gram259_run : box19941_17_gram258_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram258_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram258_left

private def box19941_17_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram258_left 0 0 1 11 (91901038730146) false).map Grid.toRows)
private def box19941_17_gram259_left : Option (Grid 12) := box19941_17_gram259_leftRows.map Grid.ofRows
private theorem box19941_17_gram259_left_eq : splitChild? row19941Orientation.signs box19941_17_gram258_left 0 0 1 11 (91901038730146) false = box19941_17_gram259_left := by decide +kernel

private def box19941_17_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram258_left 0 0 1 11 (91901038730146) true).map Grid.toRows)
private def box19941_17_gram259_right : Option (Grid 12) := box19941_17_gram259_rightRows.map Grid.ofRows
private theorem box19941_17_gram259_right_eq : splitChild? row19941Orientation.signs box19941_17_gram258_left 0 0 1 11 (91901038730146) true = box19941_17_gram259_right := by decide +kernel

private def box19941_17_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram259_left.bind (run row19941Orientation.signs 2 0xa1b4b251))).map Grid.toRows)
private def box19941_17_gram260_run0 : Option (Grid 12) := box19941_17_gram260_run0Rows.map Grid.ofRows
private theorem box19941_17_gram260_run0_eq : (box19941_17_gram259_left.bind (run row19941Orientation.signs 2 0xa1b4b251)) = box19941_17_gram260_run0 := by decide +kernel

private theorem box19941_17_gram260_run : box19941_17_gram259_left.bind (run row19941Orientation.signs 2 0xa1b4b251) = box19941_17_gram260_run0 :=
  box19941_17_gram260_run0_eq

private def box19941_17_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram260_run0 0 0 3 11 (-91901038730147) false).map Grid.toRows)
private def box19941_17_gram260_left : Option (Grid 12) := box19941_17_gram260_leftRows.map Grid.ofRows
private theorem box19941_17_gram260_left_eq : splitChild? row19941Orientation.signs box19941_17_gram260_run0 0 0 3 11 (-91901038730147) false = box19941_17_gram260_left := by decide +kernel

private def box19941_17_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram260_run0 0 0 3 11 (-91901038730147) true).map Grid.toRows)
private def box19941_17_gram260_right : Option (Grid 12) := box19941_17_gram260_rightRows.map Grid.ofRows
private theorem box19941_17_gram260_right_eq : splitChild? row19941Orientation.signs box19941_17_gram260_run0 0 0 3 11 (-91901038730147) true = box19941_17_gram260_right := by decide +kernel

private def box19941_17_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram260_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_17_gram261_run0 : Option (Grid 12) := box19941_17_gram261_run0Rows.map Grid.ofRows
private theorem box19941_17_gram261_run0_eq : (box19941_17_gram260_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731)) = box19941_17_gram261_run0 := by decide +kernel

private theorem box19941_17_gram261_run : box19941_17_gram260_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731) = box19941_17_gram261_run0 :=
  box19941_17_gram261_run0_eq

def box19941_17_gram261 : Tree 12 := .close 6 0xb7a474b1b7a1b74174bab731
private theorem box19941_17_gram261_checked : box19941_17_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram260_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram261_run (by decide +kernel)

private def box19941_17_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram260_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231))).map Grid.toRows)
private def box19941_17_gram262_run0 : Option (Grid 12) := box19941_17_gram262_run0Rows.map Grid.ofRows
private theorem box19941_17_gram262_run0_eq : (box19941_17_gram260_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231)) = box19941_17_gram262_run0 := by decide +kernel

private theorem box19941_17_gram262_run : box19941_17_gram260_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231) = box19941_17_gram262_run0 :=
  box19941_17_gram262_run0_eq

def box19941_17_gram262 : Tree 12 := .close 4 0x21b3b25353b1b231
private theorem box19941_17_gram262_checked : box19941_17_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram260_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram262_run (by decide +kernel)

def box19941_17_gram260 : Tree 12 := .split 2 0xa1b4b251 3 11 (-91901038730147) box19941_17_gram261 box19941_17_gram262
private theorem box19941_17_gram260_checked : box19941_17_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram259_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram260_run box19941_17_gram260_left_eq box19941_17_gram260_right_eq box19941_17_gram261_checked box19941_17_gram262_checked

private def box19941_17_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram259_right.bind (run row19941Orientation.signs 32 0x30616051652163215021213063206120321061b921b9b6a7b7a4b974a674917492b36532603264b1b671b74174ba71bab6a7b4a7637597b4b7a4b974a674a1746571b741754174ba71bab7a1b74174bab74174baa1b4b25354b1b251b731))).map Grid.toRows)
private def box19941_17_gram263_run0 : Option (Grid 12) := box19941_17_gram263_run0Rows.map Grid.ofRows
private theorem box19941_17_gram263_run0_eq : (box19941_17_gram259_right.bind (run row19941Orientation.signs 32 0x30616051652163215021213063206120321061b921b9b6a7b7a4b974a674917492b36532603264b1b671b74174ba71bab6a7b4a7637597b4b7a4b974a674a1746571b741754174ba71bab7a1b74174bab74174baa1b4b25354b1b251b731)) = box19941_17_gram263_run0 := by decide +kernel

private def box19941_17_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram263_run0.bind (run row19941Orientation.signs 15 0x30616051652163215021213063206120321061b921b9b6a7b7a4b974a674))).map Grid.toRows)
private def box19941_17_gram263_run32 : Option (Grid 12) := box19941_17_gram263_run32Rows.map Grid.ofRows
private theorem box19941_17_gram263_run32_eq : (box19941_17_gram263_run0.bind (run row19941Orientation.signs 15 0x30616051652163215021213063206120321061b921b9b6a7b7a4b974a674)) = box19941_17_gram263_run32 := by decide +kernel

private theorem box19941_17_gram263_run : box19941_17_gram259_right.bind (run row19941Orientation.signs 47 0x30616051652163215021213063206120321061b921b9b6a7b7a4b974a674917492b36532603264b1b671b74174ba71bab6a7b4a7637597b4b7a4b974a674a1746571b741754174ba71bab7a1b74174bab74174baa1b4b25354b1b251b731) = box19941_17_gram263_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x30616051652163215021213063206120321061b921b9b6a7b7a4b974a674917492b36532603264b1b671b74174ba71bab6a7b4a7637597b4b7a4b974a674a1746571b741754174ba71bab7a1b74174bab74174baa1b4b25354b1b251b731 box19941_17_gram263_run0_eq (box19941_17_gram263_run32_eq)

def box19941_17_gram263 : Tree 12 := .close 47 0x30616051652163215021213063206120321061b921b9b6a7b7a4b974a674917492b36532603264b1b671b74174ba71bab6a7b4a7637597b4b7a4b974a674a1746571b741754174ba71bab7a1b74174bab74174baa1b4b25354b1b251b731
private theorem box19941_17_gram263_checked : box19941_17_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram259_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram263_run (by decide +kernel)

def box19941_17_gram259 : Tree 12 := .split 0 0x0 1 11 (91901038730146) box19941_17_gram260 box19941_17_gram263
private theorem box19941_17_gram259_checked : box19941_17_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram258_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram259_run box19941_17_gram259_left_eq box19941_17_gram259_right_eq box19941_17_gram260_checked box19941_17_gram263_checked

private theorem box19941_17_gram264_run : box19941_17_gram258_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram258_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram258_right

private def box19941_17_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram258_right 0 0 1 11 (91901038730146) false).map Grid.toRows)
private def box19941_17_gram264_left : Option (Grid 12) := box19941_17_gram264_leftRows.map Grid.ofRows
private theorem box19941_17_gram264_left_eq : splitChild? row19941Orientation.signs box19941_17_gram258_right 0 0 1 11 (91901038730146) false = box19941_17_gram264_left := by decide +kernel

private def box19941_17_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram258_right 0 0 1 11 (91901038730146) true).map Grid.toRows)
private def box19941_17_gram264_right : Option (Grid 12) := box19941_17_gram264_rightRows.map Grid.ofRows
private theorem box19941_17_gram264_right_eq : splitChild? row19941Orientation.signs box19941_17_gram258_right 0 0 1 11 (91901038730146) true = box19941_17_gram264_right := by decide +kernel

private def box19941_17_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram264_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_17_gram265_run0 : Option (Grid 12) := box19941_17_gram265_run0Rows.map Grid.ofRows
private theorem box19941_17_gram265_run0_eq : (box19941_17_gram264_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_17_gram265_run0 := by decide +kernel

private theorem box19941_17_gram265_run : box19941_17_gram264_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_17_gram265_run0 :=
  box19941_17_gram265_run0_eq

private def box19941_17_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram265_run0 0 0 4 11 (184070452786755) false).map Grid.toRows)
private def box19941_17_gram265_left : Option (Grid 12) := box19941_17_gram265_leftRows.map Grid.ofRows
private theorem box19941_17_gram265_left_eq : splitChild? row19941Orientation.signs box19941_17_gram265_run0 0 0 4 11 (184070452786755) false = box19941_17_gram265_left := by decide +kernel

private def box19941_17_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram265_run0 0 0 4 11 (184070452786755) true).map Grid.toRows)
private def box19941_17_gram265_right : Option (Grid 12) := box19941_17_gram265_rightRows.map Grid.ofRows
private theorem box19941_17_gram265_right_eq : splitChild? row19941Orientation.signs box19941_17_gram265_run0 0 0 4 11 (184070452786755) true = box19941_17_gram265_right := by decide +kernel

private def box19941_17_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram265_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_17_gram266_run0 : Option (Grid 12) := box19941_17_gram266_run0Rows.map Grid.ofRows
private theorem box19941_17_gram266_run0_eq : (box19941_17_gram265_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_17_gram266_run0 := by decide +kernel

private theorem box19941_17_gram266_run : box19941_17_gram265_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_17_gram266_run0 :=
  box19941_17_gram266_run0_eq

private def box19941_17_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram266_run0 0 0 3 11 (-91901038730147) false).map Grid.toRows)
private def box19941_17_gram266_left : Option (Grid 12) := box19941_17_gram266_leftRows.map Grid.ofRows
private theorem box19941_17_gram266_left_eq : splitChild? row19941Orientation.signs box19941_17_gram266_run0 0 0 3 11 (-91901038730147) false = box19941_17_gram266_left := by decide +kernel

private def box19941_17_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram266_run0 0 0 3 11 (-91901038730147) true).map Grid.toRows)
private def box19941_17_gram266_right : Option (Grid 12) := box19941_17_gram266_rightRows.map Grid.ofRows
private theorem box19941_17_gram266_right_eq : splitChild? row19941Orientation.signs box19941_17_gram266_run0 0 0 3 11 (-91901038730147) true = box19941_17_gram266_right := by decide +kernel

private def box19941_17_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram266_left.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174ba71bab731))).map Grid.toRows)
private def box19941_17_gram267_run0 : Option (Grid 12) := box19941_17_gram267_run0Rows.map Grid.ofRows
private theorem box19941_17_gram267_run0_eq : (box19941_17_gram266_left.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174ba71bab731)) = box19941_17_gram267_run0 := by decide +kernel

private theorem box19941_17_gram267_run : box19941_17_gram266_left.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174ba71bab731) = box19941_17_gram267_run0 :=
  box19941_17_gram267_run0_eq

def box19941_17_gram267 : Tree 12 := .close 6 0xa7b1b7a1b74174ba71bab731
private theorem box19941_17_gram267_checked : box19941_17_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram266_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram267_run (by decide +kernel)

private def box19941_17_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram266_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231))).map Grid.toRows)
private def box19941_17_gram268_run0 : Option (Grid 12) := box19941_17_gram268_run0Rows.map Grid.ofRows
private theorem box19941_17_gram268_run0_eq : (box19941_17_gram266_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231)) = box19941_17_gram268_run0 := by decide +kernel

private theorem box19941_17_gram268_run : box19941_17_gram266_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231) = box19941_17_gram268_run0 :=
  box19941_17_gram268_run0_eq

def box19941_17_gram268 : Tree 12 := .close 4 0x21b3b25353b1b231
private theorem box19941_17_gram268_checked : box19941_17_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram266_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram268_run (by decide +kernel)

def box19941_17_gram266 : Tree 12 := .split 1 0xa1b4 3 11 (-91901038730147) box19941_17_gram267 box19941_17_gram268
private theorem box19941_17_gram266_checked : box19941_17_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram265_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram266_run box19941_17_gram266_left_eq box19941_17_gram266_right_eq box19941_17_gram267_checked box19941_17_gram268_checked

private def box19941_17_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram265_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_17_gram269_run0 : Option (Grid 12) := box19941_17_gram269_run0Rows.map Grid.ofRows
private theorem box19941_17_gram269_run0_eq : (box19941_17_gram265_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_17_gram269_run0 := by decide +kernel

private theorem box19941_17_gram269_run : box19941_17_gram265_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_17_gram269_run0 :=
  box19941_17_gram269_run0_eq

def box19941_17_gram269 : Tree 12 := .close 1 0xb084
private theorem box19941_17_gram269_checked : box19941_17_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram265_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram269_run (by decide +kernel)

def box19941_17_gram265 : Tree 12 := .split 1 0xb251 4 11 (184070452786755) box19941_17_gram266 box19941_17_gram269
private theorem box19941_17_gram265_checked : box19941_17_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram264_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram265_run box19941_17_gram265_left_eq box19941_17_gram265_right_eq box19941_17_gram266_checked box19941_17_gram269_checked

private def box19941_17_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram264_right.bind (run row19941Orientation.signs 6 0x4051a2b5b25354b1b251b051))).map Grid.toRows)
private def box19941_17_gram270_run0 : Option (Grid 12) := box19941_17_gram270_run0Rows.map Grid.ofRows
private theorem box19941_17_gram270_run0_eq : (box19941_17_gram264_right.bind (run row19941Orientation.signs 6 0x4051a2b5b25354b1b251b051)) = box19941_17_gram270_run0 := by decide +kernel

private theorem box19941_17_gram270_run : box19941_17_gram264_right.bind (run row19941Orientation.signs 6 0x4051a2b5b25354b1b251b051) = box19941_17_gram270_run0 :=
  box19941_17_gram270_run0_eq

private def box19941_17_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram270_run0 0 0 3 11 (-91901038730147) false).map Grid.toRows)
private def box19941_17_gram270_left : Option (Grid 12) := box19941_17_gram270_leftRows.map Grid.ofRows
private theorem box19941_17_gram270_left_eq : splitChild? row19941Orientation.signs box19941_17_gram270_run0 0 0 3 11 (-91901038730147) false = box19941_17_gram270_left := by decide +kernel

private def box19941_17_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram270_run0 0 0 3 11 (-91901038730147) true).map Grid.toRows)
private def box19941_17_gram270_right : Option (Grid 12) := box19941_17_gram270_rightRows.map Grid.ofRows
private theorem box19941_17_gram270_right_eq : splitChild? row19941Orientation.signs box19941_17_gram270_run0 0 0 3 11 (-91901038730147) true = box19941_17_gram270_right := by decide +kernel

private def box19941_17_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram270_left.bind (run row19941Orientation.signs 9 0xb974b7a1b741974174baa1b491b4b731b480))).map Grid.toRows)
private def box19941_17_gram271_run0 : Option (Grid 12) := box19941_17_gram271_run0Rows.map Grid.ofRows
private theorem box19941_17_gram271_run0_eq : (box19941_17_gram270_left.bind (run row19941Orientation.signs 9 0xb974b7a1b741974174baa1b491b4b731b480)) = box19941_17_gram271_run0 := by decide +kernel

private theorem box19941_17_gram271_run : box19941_17_gram270_left.bind (run row19941Orientation.signs 9 0xb974b7a1b741974174baa1b491b4b731b480) = box19941_17_gram271_run0 :=
  box19941_17_gram271_run0_eq

def box19941_17_gram271 : Tree 12 := .close 9 0xb974b7a1b741974174baa1b491b4b731b480
private theorem box19941_17_gram271_checked : box19941_17_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram270_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram271_run (by decide +kernel)

private def box19941_17_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram270_right.bind (run row19941Orientation.signs 32 0xa632a2b1a671b2516320321071baa3b7a27621b56375a1b4b7a472b3a653b253725361535362615260526532b74175415021b48021306320321074ba21b5b253536260526532a5b14051b721502121306320321021b5a1b472b3b083b25354b1b480))).map Grid.toRows)
private def box19941_17_gram272_run0 : Option (Grid 12) := box19941_17_gram272_run0Rows.map Grid.ofRows
private theorem box19941_17_gram272_run0_eq : (box19941_17_gram270_right.bind (run row19941Orientation.signs 32 0xa632a2b1a671b2516320321071baa3b7a27621b56375a1b4b7a472b3a653b253725361535362615260526532b74175415021b48021306320321074ba21b5b253536260526532a5b14051b721502121306320321021b5a1b472b3b083b25354b1b480)) = box19941_17_gram272_run0 := by decide +kernel

private def box19941_17_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram272_run0.bind (run row19941Orientation.signs 17 0xa632a2b1a671b2516320321071baa3b7a27621b56375a1b4b7a472b3a653b2537253))).map Grid.toRows)
private def box19941_17_gram272_run32 : Option (Grid 12) := box19941_17_gram272_run32Rows.map Grid.ofRows
private theorem box19941_17_gram272_run32_eq : (box19941_17_gram272_run0.bind (run row19941Orientation.signs 17 0xa632a2b1a671b2516320321071baa3b7a27621b56375a1b4b7a472b3a653b2537253)) = box19941_17_gram272_run32 := by decide +kernel

private theorem box19941_17_gram272_run : box19941_17_gram270_right.bind (run row19941Orientation.signs 49 0xa632a2b1a671b2516320321071baa3b7a27621b56375a1b4b7a472b3a653b253725361535362615260526532b74175415021b48021306320321074ba21b5b253536260526532a5b14051b721502121306320321021b5a1b472b3b083b25354b1b480) = box19941_17_gram272_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xa632a2b1a671b2516320321071baa3b7a27621b56375a1b4b7a472b3a653b253725361535362615260526532b74175415021b48021306320321074ba21b5b253536260526532a5b14051b721502121306320321021b5a1b472b3b083b25354b1b480 box19941_17_gram272_run0_eq (box19941_17_gram272_run32_eq)

def box19941_17_gram272 : Tree 12 := .close 49 0xa632a2b1a671b2516320321071baa3b7a27621b56375a1b4b7a472b3a653b253725361535362615260526532b74175415021b48021306320321074ba21b5b253536260526532a5b14051b721502121306320321021b5a1b472b3b083b25354b1b480
private theorem box19941_17_gram272_checked : box19941_17_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram270_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram272_run (by decide +kernel)

def box19941_17_gram270 : Tree 12 := .split 6 0x4051a2b5b25354b1b251b051 3 11 (-91901038730147) box19941_17_gram271 box19941_17_gram272
private theorem box19941_17_gram270_checked : box19941_17_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram264_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram270_run box19941_17_gram270_left_eq box19941_17_gram270_right_eq box19941_17_gram271_checked box19941_17_gram272_checked

def box19941_17_gram264 : Tree 12 := .split 0 0x0 1 11 (91901038730146) box19941_17_gram265 box19941_17_gram270
private theorem box19941_17_gram264_checked : box19941_17_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram258_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram264_run box19941_17_gram264_left_eq box19941_17_gram264_right_eq box19941_17_gram265_checked box19941_17_gram270_checked

def box19941_17_gram258 : Tree 12 := .split 0 0x0 4 11 (161028099272603) box19941_17_gram259 box19941_17_gram264
private theorem box19941_17_gram258_checked : box19941_17_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram257_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram258_run box19941_17_gram258_left_eq box19941_17_gram258_right_eq box19941_17_gram259_checked box19941_17_gram264_checked

private def box19941_17_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram257_right.bind (run row19941Orientation.signs 2 0x32b5b231))).map Grid.toRows)
private def box19941_17_gram273_run0 : Option (Grid 12) := box19941_17_gram273_run0Rows.map Grid.ofRows
private theorem box19941_17_gram273_run0_eq : (box19941_17_gram257_right.bind (run row19941Orientation.signs 2 0x32b5b231)) = box19941_17_gram273_run0 := by decide +kernel

private theorem box19941_17_gram273_run : box19941_17_gram257_right.bind (run row19941Orientation.signs 2 0x32b5b231) = box19941_17_gram273_run0 :=
  box19941_17_gram273_run0_eq

def box19941_17_gram273 : Tree 12 := .close 2 0x32b5b231
private theorem box19941_17_gram273_checked : box19941_17_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram257_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram273_run (by decide +kernel)

def box19941_17_gram257 : Tree 12 := .split 0 0x0 3 11 (-68858685215995) box19941_17_gram258 box19941_17_gram273
private theorem box19941_17_gram257_checked : box19941_17_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram243_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram257_run box19941_17_gram257_left_eq box19941_17_gram257_right_eq box19941_17_gram258_checked box19941_17_gram273_checked

def box19941_17_gram243 : Tree 12 := .split 0 0x0 1 11 (68858685215994) box19941_17_gram244 box19941_17_gram257
theorem box19941_17_gram243_checked : box19941_17_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram161_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram243_run box19941_17_gram243_left_eq box19941_17_gram243_right_eq box19941_17_gram244_checked box19941_17_gram257_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
