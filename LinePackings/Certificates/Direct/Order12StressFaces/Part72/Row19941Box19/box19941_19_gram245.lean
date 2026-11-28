module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

/-! # Gram checks for row 19941 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_19_gram245_run : box19941_19_gram159_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram159_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram159_right

private def box19941_19_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram159_right 0 0 3 11 (-69766550867537) false).map Grid.toRows)
private def box19941_19_gram245_left : Option (Grid 12) := box19941_19_gram245_leftRows.map Grid.ofRows
private theorem box19941_19_gram245_left_eq : splitChild? row19941Orientation.signs box19941_19_gram159_right 0 0 3 11 (-69766550867537) false = box19941_19_gram245_left := by decide +kernel

private def box19941_19_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram159_right 0 0 3 11 (-69766550867537) true).map Grid.toRows)
private def box19941_19_gram245_right : Option (Grid 12) := box19941_19_gram245_rightRows.map Grid.ofRows
private theorem box19941_19_gram245_right_eq : splitChild? row19941Orientation.signs box19941_19_gram159_right 0 0 3 11 (-69766550867537) true = box19941_19_gram245_right := by decide +kernel

private theorem box19941_19_gram246_run : box19941_19_gram245_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram245_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram245_left

private def box19941_19_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram245_left 0 0 4 11 (161577011761072) false).map Grid.toRows)
private def box19941_19_gram246_left : Option (Grid 12) := box19941_19_gram246_leftRows.map Grid.ofRows
private theorem box19941_19_gram246_left_eq : splitChild? row19941Orientation.signs box19941_19_gram245_left 0 0 4 11 (161577011761072) false = box19941_19_gram246_left := by decide +kernel

private def box19941_19_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram245_left 0 0 4 11 (161577011761072) true).map Grid.toRows)
private def box19941_19_gram246_right : Option (Grid 12) := box19941_19_gram246_rightRows.map Grid.ofRows
private theorem box19941_19_gram246_right_eq : splitChild? row19941Orientation.signs box19941_19_gram245_left 0 0 4 11 (161577011761072) true = box19941_19_gram246_right := by decide +kernel

private theorem box19941_19_gram247_run : box19941_19_gram246_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram246_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram246_left

private def box19941_19_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram246_left 0 0 1 11 (69766550867536) false).map Grid.toRows)
private def box19941_19_gram247_left : Option (Grid 12) := box19941_19_gram247_leftRows.map Grid.ofRows
private theorem box19941_19_gram247_left_eq : splitChild? row19941Orientation.signs box19941_19_gram246_left 0 0 1 11 (69766550867536) false = box19941_19_gram247_left := by decide +kernel

private def box19941_19_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram246_left 0 0 1 11 (69766550867536) true).map Grid.toRows)
private def box19941_19_gram247_right : Option (Grid 12) := box19941_19_gram247_rightRows.map Grid.ofRows
private theorem box19941_19_gram247_right_eq : splitChild? row19941Orientation.signs box19941_19_gram246_left 0 0 1 11 (69766550867536) true = box19941_19_gram247_right := by decide +kernel

private theorem box19941_19_gram248_run : box19941_19_gram247_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram247_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram247_left

private def box19941_19_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram247_left 0 0 1 11 (46813935644152) false).map Grid.toRows)
private def box19941_19_gram248_left : Option (Grid 12) := box19941_19_gram248_leftRows.map Grid.ofRows
private theorem box19941_19_gram248_left_eq : splitChild? row19941Orientation.signs box19941_19_gram247_left 0 0 1 11 (46813935644152) false = box19941_19_gram248_left := by decide +kernel

private def box19941_19_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram247_left 0 0 1 11 (46813935644152) true).map Grid.toRows)
private def box19941_19_gram248_right : Option (Grid 12) := box19941_19_gram248_rightRows.map Grid.ofRows
private theorem box19941_19_gram248_right_eq : splitChild? row19941Orientation.signs box19941_19_gram247_left 0 0 1 11 (46813935644152) true = box19941_19_gram248_right := by decide +kernel

private def box19941_19_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram248_left.bind (run row19941Orientation.signs 19 0xb052b2533240b31042b5b05253104310b2535041432143b0b21042b5b05254b140b1b231b031))).map Grid.toRows)
private def box19941_19_gram249_run0 : Option (Grid 12) := box19941_19_gram249_run0Rows.map Grid.ofRows
private theorem box19941_19_gram249_run0_eq : (box19941_19_gram248_left.bind (run row19941Orientation.signs 19 0xb052b2533240b31042b5b05253104310b2535041432143b0b21042b5b05254b140b1b231b031)) = box19941_19_gram249_run0 := by decide +kernel

private theorem box19941_19_gram249_run : box19941_19_gram248_left.bind (run row19941Orientation.signs 19 0xb052b2533240b31042b5b05253104310b2535041432143b0b21042b5b05254b140b1b231b031) = box19941_19_gram249_run0 :=
  box19941_19_gram249_run0_eq

private def box19941_19_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram249_run0 0 0 4 11 (138624396537688) false).map Grid.toRows)
private def box19941_19_gram249_left : Option (Grid 12) := box19941_19_gram249_leftRows.map Grid.ofRows
private theorem box19941_19_gram249_left_eq : splitChild? row19941Orientation.signs box19941_19_gram249_run0 0 0 4 11 (138624396537688) false = box19941_19_gram249_left := by decide +kernel

private def box19941_19_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram249_run0 0 0 4 11 (138624396537688) true).map Grid.toRows)
private def box19941_19_gram249_right : Option (Grid 12) := box19941_19_gram249_rightRows.map Grid.ofRows
private theorem box19941_19_gram249_right_eq : splitChild? row19941Orientation.signs box19941_19_gram249_run0 0 0 4 11 (138624396537688) true = box19941_19_gram249_right := by decide +kernel

private def box19941_19_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram249_left.bind (run row19941Orientation.signs 8 0x536265325341324043b542b554b343b1))).map Grid.toRows)
private def box19941_19_gram250_run0 : Option (Grid 12) := box19941_19_gram250_run0Rows.map Grid.ofRows
private theorem box19941_19_gram250_run0_eq : (box19941_19_gram249_left.bind (run row19941Orientation.signs 8 0x536265325341324043b542b554b343b1)) = box19941_19_gram250_run0 := by decide +kernel

private theorem box19941_19_gram250_run : box19941_19_gram249_left.bind (run row19941Orientation.signs 8 0x536265325341324043b542b554b343b1) = box19941_19_gram250_run0 :=
  box19941_19_gram250_run0_eq

def box19941_19_gram250 : Tree 12 := .close 8 0x536265325341324043b542b554b343b1
private theorem box19941_19_gram250_checked : box19941_19_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram249_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram250_run (by decide +kernel)

private def box19941_19_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram249_right.bind (run row19941Orientation.signs 7 0x43b553b454b3b45354b143b1b310))).map Grid.toRows)
private def box19941_19_gram251_run0 : Option (Grid 12) := box19941_19_gram251_run0Rows.map Grid.ofRows
private theorem box19941_19_gram251_run0_eq : (box19941_19_gram249_right.bind (run row19941Orientation.signs 7 0x43b553b454b3b45354b143b1b310)) = box19941_19_gram251_run0 := by decide +kernel

private theorem box19941_19_gram251_run : box19941_19_gram249_right.bind (run row19941Orientation.signs 7 0x43b553b454b3b45354b143b1b310) = box19941_19_gram251_run0 :=
  box19941_19_gram251_run0_eq

def box19941_19_gram251 : Tree 12 := .close 7 0x43b553b454b3b45354b143b1b310
private theorem box19941_19_gram251_checked : box19941_19_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram249_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram251_run (by decide +kernel)

def box19941_19_gram249 : Tree 12 := .split 19 0xb052b2533240b31042b5b05253104310b2535041432143b0b21042b5b05254b140b1b231b031 4 11 (138624396537688) box19941_19_gram250 box19941_19_gram251
private theorem box19941_19_gram249_checked : box19941_19_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram248_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram249_run box19941_19_gram249_left_eq box19941_19_gram249_right_eq box19941_19_gram250_checked box19941_19_gram251_checked

private def box19941_19_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram248_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_19_gram252_run0 : Option (Grid 12) := box19941_19_gram252_run0Rows.map Grid.ofRows
private theorem box19941_19_gram252_run0_eq : (box19941_19_gram248_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_19_gram252_run0 := by decide +kernel

private theorem box19941_19_gram252_run : box19941_19_gram248_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_19_gram252_run0 :=
  box19941_19_gram252_run0_eq

private def box19941_19_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram252_run0 0 0 3 11 (-92719166090921) false).map Grid.toRows)
private def box19941_19_gram252_left : Option (Grid 12) := box19941_19_gram252_leftRows.map Grid.ofRows
private theorem box19941_19_gram252_left_eq : splitChild? row19941Orientation.signs box19941_19_gram252_run0 0 0 3 11 (-92719166090921) false = box19941_19_gram252_left := by decide +kernel

private def box19941_19_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram252_run0 0 0 3 11 (-92719166090921) true).map Grid.toRows)
private def box19941_19_gram252_right : Option (Grid 12) := box19941_19_gram252_rightRows.map Grid.ofRows
private theorem box19941_19_gram252_right_eq : splitChild? row19941Orientation.signs box19941_19_gram252_run0 0 0 3 11 (-92719166090921) true = box19941_19_gram252_right := by decide +kernel

private def box19941_19_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram252_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_19_gram253_run0 : Option (Grid 12) := box19941_19_gram253_run0Rows.map Grid.ofRows
private theorem box19941_19_gram253_run0_eq : (box19941_19_gram252_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_19_gram253_run0 := by decide +kernel

private theorem box19941_19_gram253_run : box19941_19_gram252_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_19_gram253_run0 :=
  box19941_19_gram253_run0_eq

private def box19941_19_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram253_run0 0 0 4 11 (138624396537688) false).map Grid.toRows)
private def box19941_19_gram253_left : Option (Grid 12) := box19941_19_gram253_leftRows.map Grid.ofRows
private theorem box19941_19_gram253_left_eq : splitChild? row19941Orientation.signs box19941_19_gram253_run0 0 0 4 11 (138624396537688) false = box19941_19_gram253_left := by decide +kernel

private def box19941_19_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram253_run0 0 0 4 11 (138624396537688) true).map Grid.toRows)
private def box19941_19_gram253_right : Option (Grid 12) := box19941_19_gram253_rightRows.map Grid.ofRows
private theorem box19941_19_gram253_right_eq : splitChild? row19941Orientation.signs box19941_19_gram253_run0 0 0 4 11 (138624396537688) true = box19941_19_gram253_right := by decide +kernel

private def box19941_19_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram253_left.bind (run row19941Orientation.signs 6 0xb07470b3b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_19_gram254_run0 : Option (Grid 12) := box19941_19_gram254_run0Rows.map Grid.ofRows
private theorem box19941_19_gram254_run0_eq : (box19941_19_gram253_left.bind (run row19941Orientation.signs 6 0xb07470b3b07370b1b7a1a1b4)) = box19941_19_gram254_run0 := by decide +kernel

private theorem box19941_19_gram254_run : box19941_19_gram253_left.bind (run row19941Orientation.signs 6 0xb07470b3b07370b1b7a1a1b4) = box19941_19_gram254_run0 :=
  box19941_19_gram254_run0_eq

def box19941_19_gram254 : Tree 12 := .close 6 0xb07470b3b07370b1b7a1a1b4
private theorem box19941_19_gram254_checked : box19941_19_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram253_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram254_run (by decide +kernel)

private def box19941_19_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram253_right.bind (run row19941Orientation.signs 7 0x807487b370b3b7a174baa1b484b0))).map Grid.toRows)
private def box19941_19_gram255_run0 : Option (Grid 12) := box19941_19_gram255_run0Rows.map Grid.ofRows
private theorem box19941_19_gram255_run0_eq : (box19941_19_gram253_right.bind (run row19941Orientation.signs 7 0x807487b370b3b7a174baa1b484b0)) = box19941_19_gram255_run0 := by decide +kernel

private theorem box19941_19_gram255_run : box19941_19_gram253_right.bind (run row19941Orientation.signs 7 0x807487b370b3b7a174baa1b484b0) = box19941_19_gram255_run0 :=
  box19941_19_gram255_run0_eq

def box19941_19_gram255 : Tree 12 := .close 7 0x807487b370b3b7a174baa1b484b0
private theorem box19941_19_gram255_checked : box19941_19_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram253_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram255_run (by decide +kernel)

def box19941_19_gram253 : Tree 12 := .split 2 0x74bab731 4 11 (138624396537688) box19941_19_gram254 box19941_19_gram255
private theorem box19941_19_gram253_checked : box19941_19_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram252_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram253_run box19941_19_gram253_left_eq box19941_19_gram253_right_eq box19941_19_gram254_checked box19941_19_gram255_checked

private def box19941_19_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram252_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_19_gram256_run0 : Option (Grid 12) := box19941_19_gram256_run0Rows.map Grid.ofRows
private theorem box19941_19_gram256_run0_eq : (box19941_19_gram252_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_19_gram256_run0 := by decide +kernel

private theorem box19941_19_gram256_run : box19941_19_gram252_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_19_gram256_run0 :=
  box19941_19_gram256_run0_eq

def box19941_19_gram256 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_19_gram256_checked : box19941_19_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram252_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram256_run (by decide +kernel)

def box19941_19_gram252 : Tree 12 := .split 1 0xb051 3 11 (-92719166090921) box19941_19_gram253 box19941_19_gram256
private theorem box19941_19_gram252_checked : box19941_19_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram248_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram252_run box19941_19_gram252_left_eq box19941_19_gram252_right_eq box19941_19_gram253_checked box19941_19_gram256_checked

def box19941_19_gram248 : Tree 12 := .split 0 0x0 1 11 (46813935644152) box19941_19_gram249 box19941_19_gram252
private theorem box19941_19_gram248_checked : box19941_19_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram247_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram248_run box19941_19_gram248_left_eq box19941_19_gram248_right_eq box19941_19_gram249_checked box19941_19_gram252_checked

private theorem box19941_19_gram257_run : box19941_19_gram247_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram247_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram247_right

private def box19941_19_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram247_right 0 0 1 11 (92719166090920) false).map Grid.toRows)
private def box19941_19_gram257_left : Option (Grid 12) := box19941_19_gram257_leftRows.map Grid.ofRows
private theorem box19941_19_gram257_left_eq : splitChild? row19941Orientation.signs box19941_19_gram247_right 0 0 1 11 (92719166090920) false = box19941_19_gram257_left := by decide +kernel

private def box19941_19_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram247_right 0 0 1 11 (92719166090920) true).map Grid.toRows)
private def box19941_19_gram257_right : Option (Grid 12) := box19941_19_gram257_rightRows.map Grid.ofRows
private theorem box19941_19_gram257_right_eq : splitChild? row19941Orientation.signs box19941_19_gram247_right 0 0 1 11 (92719166090920) true = box19941_19_gram257_right := by decide +kernel

private def box19941_19_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram257_left.bind (run row19941Orientation.signs 2 0xa1b4b251))).map Grid.toRows)
private def box19941_19_gram258_run0 : Option (Grid 12) := box19941_19_gram258_run0Rows.map Grid.ofRows
private theorem box19941_19_gram258_run0_eq : (box19941_19_gram257_left.bind (run row19941Orientation.signs 2 0xa1b4b251)) = box19941_19_gram258_run0 := by decide +kernel

private theorem box19941_19_gram258_run : box19941_19_gram257_left.bind (run row19941Orientation.signs 2 0xa1b4b251) = box19941_19_gram258_run0 :=
  box19941_19_gram258_run0_eq

private def box19941_19_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram258_run0 0 0 3 11 (-92719166090921) false).map Grid.toRows)
private def box19941_19_gram258_left : Option (Grid 12) := box19941_19_gram258_leftRows.map Grid.ofRows
private theorem box19941_19_gram258_left_eq : splitChild? row19941Orientation.signs box19941_19_gram258_run0 0 0 3 11 (-92719166090921) false = box19941_19_gram258_left := by decide +kernel

private def box19941_19_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram258_run0 0 0 3 11 (-92719166090921) true).map Grid.toRows)
private def box19941_19_gram258_right : Option (Grid 12) := box19941_19_gram258_rightRows.map Grid.ofRows
private theorem box19941_19_gram258_right_eq : splitChild? row19941Orientation.signs box19941_19_gram258_run0 0 0 3 11 (-92719166090921) true = box19941_19_gram258_right := by decide +kernel

private def box19941_19_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram258_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_19_gram259_run0 : Option (Grid 12) := box19941_19_gram259_run0Rows.map Grid.ofRows
private theorem box19941_19_gram259_run0_eq : (box19941_19_gram258_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731)) = box19941_19_gram259_run0 := by decide +kernel

private theorem box19941_19_gram259_run : box19941_19_gram258_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731) = box19941_19_gram259_run0 :=
  box19941_19_gram259_run0_eq

def box19941_19_gram259 : Tree 12 := .close 6 0xb7a474b1b7a1b74174bab731
private theorem box19941_19_gram259_checked : box19941_19_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram258_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram259_run (by decide +kernel)

private def box19941_19_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram258_right.bind (run row19941Orientation.signs 5 0x21b3b253215353b1b231))).map Grid.toRows)
private def box19941_19_gram260_run0 : Option (Grid 12) := box19941_19_gram260_run0Rows.map Grid.ofRows
private theorem box19941_19_gram260_run0_eq : (box19941_19_gram258_right.bind (run row19941Orientation.signs 5 0x21b3b253215353b1b231)) = box19941_19_gram260_run0 := by decide +kernel

private theorem box19941_19_gram260_run : box19941_19_gram258_right.bind (run row19941Orientation.signs 5 0x21b3b253215353b1b231) = box19941_19_gram260_run0 :=
  box19941_19_gram260_run0_eq

def box19941_19_gram260 : Tree 12 := .close 5 0x21b3b253215353b1b231
private theorem box19941_19_gram260_checked : box19941_19_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram258_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram260_run (by decide +kernel)

def box19941_19_gram258 : Tree 12 := .split 2 0xa1b4b251 3 11 (-92719166090921) box19941_19_gram259 box19941_19_gram260
private theorem box19941_19_gram258_checked : box19941_19_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram257_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram258_run box19941_19_gram258_left_eq box19941_19_gram258_right_eq box19941_19_gram259_checked box19941_19_gram260_checked

private def box19941_19_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram257_right.bind (run row19941Orientation.signs 32 0x975295b17291927197617261612071ba61b9b6a7b7a4b974a67495749174603264b1b671b74174ba71bab6a7b4a764a76375617597b475b4a674a174b741754174ba71bab74174bab74174ba95b4a1b454b1b731))).map Grid.toRows)
private def box19941_19_gram261_run0 : Option (Grid 12) := box19941_19_gram261_run0Rows.map Grid.ofRows
private theorem box19941_19_gram261_run0_eq : (box19941_19_gram257_right.bind (run row19941Orientation.signs 32 0x975295b17291927197617261612071ba61b9b6a7b7a4b974a67495749174603264b1b671b74174ba71bab6a7b4a764a76375617597b475b4a674a174b741754174ba71bab74174bab74174ba95b4a1b454b1b731)) = box19941_19_gram261_run0 := by decide +kernel

private def box19941_19_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram261_run0.bind (run row19941Orientation.signs 10 0x975295b17291927197617261612071ba61b9b6a7))).map Grid.toRows)
private def box19941_19_gram261_run32 : Option (Grid 12) := box19941_19_gram261_run32Rows.map Grid.ofRows
private theorem box19941_19_gram261_run32_eq : (box19941_19_gram261_run0.bind (run row19941Orientation.signs 10 0x975295b17291927197617261612071ba61b9b6a7)) = box19941_19_gram261_run32 := by decide +kernel

private theorem box19941_19_gram261_run : box19941_19_gram257_right.bind (run row19941Orientation.signs 42 0x975295b17291927197617261612071ba61b9b6a7b7a4b974a67495749174603264b1b671b74174ba71bab6a7b4a764a76375617597b475b4a674a174b741754174ba71bab74174bab74174ba95b4a1b454b1b731) = box19941_19_gram261_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x975295b17291927197617261612071ba61b9b6a7b7a4b974a67495749174603264b1b671b74174ba71bab6a7b4a764a76375617597b475b4a674a174b741754174ba71bab74174bab74174ba95b4a1b454b1b731 box19941_19_gram261_run0_eq (box19941_19_gram261_run32_eq)

def box19941_19_gram261 : Tree 12 := .close 42 0x975295b17291927197617261612071ba61b9b6a7b7a4b974a67495749174603264b1b671b74174ba71bab6a7b4a764a76375617597b475b4a674a174b741754174ba71bab74174bab74174ba95b4a1b454b1b731
private theorem box19941_19_gram261_checked : box19941_19_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram257_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram261_run (by decide +kernel)

def box19941_19_gram257 : Tree 12 := .split 0 0x0 1 11 (92719166090920) box19941_19_gram258 box19941_19_gram261
private theorem box19941_19_gram257_checked : box19941_19_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram247_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram257_run box19941_19_gram257_left_eq box19941_19_gram257_right_eq box19941_19_gram258_checked box19941_19_gram261_checked

def box19941_19_gram247 : Tree 12 := .split 0 0x0 1 11 (69766550867536) box19941_19_gram248 box19941_19_gram257
private theorem box19941_19_gram247_checked : box19941_19_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram246_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram247_run box19941_19_gram247_left_eq box19941_19_gram247_right_eq box19941_19_gram248_checked box19941_19_gram257_checked

private theorem box19941_19_gram262_run : box19941_19_gram246_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram246_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram246_right

private def box19941_19_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram246_right 0 0 1 11 (72903802017700) false).map Grid.toRows)
private def box19941_19_gram262_left : Option (Grid 12) := box19941_19_gram262_leftRows.map Grid.ofRows
private theorem box19941_19_gram262_left_eq : splitChild? row19941Orientation.signs box19941_19_gram246_right 0 0 1 11 (72903802017700) false = box19941_19_gram262_left := by decide +kernel

private def box19941_19_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram246_right 0 0 1 11 (72903802017700) true).map Grid.toRows)
private def box19941_19_gram262_right : Option (Grid 12) := box19941_19_gram262_rightRows.map Grid.ofRows
private theorem box19941_19_gram262_right_eq : splitChild? row19941Orientation.signs box19941_19_gram246_right 0 0 1 11 (72903802017700) true = box19941_19_gram262_right := by decide +kernel

private theorem box19941_19_gram263_run : box19941_19_gram262_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram262_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram262_left

private def box19941_19_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram262_left 0 0 4 11 (184529626984456) false).map Grid.toRows)
private def box19941_19_gram263_left : Option (Grid 12) := box19941_19_gram263_leftRows.map Grid.ofRows
private theorem box19941_19_gram263_left_eq : splitChild? row19941Orientation.signs box19941_19_gram262_left 0 0 4 11 (184529626984456) false = box19941_19_gram263_left := by decide +kernel

private def box19941_19_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram262_left 0 0 4 11 (184529626984456) true).map Grid.toRows)
private def box19941_19_gram263_right : Option (Grid 12) := box19941_19_gram263_rightRows.map Grid.ofRows
private theorem box19941_19_gram263_right_eq : splitChild? row19941Orientation.signs box19941_19_gram262_left 0 0 4 11 (184529626984456) true = box19941_19_gram263_right := by decide +kernel

private theorem box19941_19_gram264_run : box19941_19_gram263_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram263_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram263_left

private def box19941_19_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram263_left 0 0 3 11 (-92719166090921) false).map Grid.toRows)
private def box19941_19_gram264_left : Option (Grid 12) := box19941_19_gram264_leftRows.map Grid.ofRows
private theorem box19941_19_gram264_left_eq : splitChild? row19941Orientation.signs box19941_19_gram263_left 0 0 3 11 (-92719166090921) false = box19941_19_gram264_left := by decide +kernel

private def box19941_19_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram263_left 0 0 3 11 (-92719166090921) true).map Grid.toRows)
private def box19941_19_gram264_right : Option (Grid 12) := box19941_19_gram264_rightRows.map Grid.ofRows
private theorem box19941_19_gram264_right_eq : splitChild? row19941Orientation.signs box19941_19_gram263_left 0 0 3 11 (-92719166090921) true = box19941_19_gram264_right := by decide +kernel

private theorem box19941_19_gram265_run : box19941_19_gram264_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram264_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram264_left

private def box19941_19_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram264_left 0 0 1 11 (51519812369398) false).map Grid.toRows)
private def box19941_19_gram265_left : Option (Grid 12) := box19941_19_gram265_leftRows.map Grid.ofRows
private theorem box19941_19_gram265_left_eq : splitChild? row19941Orientation.signs box19941_19_gram264_left 0 0 1 11 (51519812369398) false = box19941_19_gram265_left := by decide +kernel

private def box19941_19_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram264_left 0 0 1 11 (51519812369398) true).map Grid.toRows)
private def box19941_19_gram265_right : Option (Grid 12) := box19941_19_gram265_rightRows.map Grid.ofRows
private theorem box19941_19_gram265_right_eq : splitChild? row19941Orientation.signs box19941_19_gram264_left 0 0 1 11 (51519812369398) true = box19941_19_gram265_right := by decide +kernel

private def box19941_19_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram265_left.bind (run row19941Orientation.signs 3 0x10b3b041b031))).map Grid.toRows)
private def box19941_19_gram266_run0 : Option (Grid 12) := box19941_19_gram266_run0Rows.map Grid.ofRows
private theorem box19941_19_gram266_run0_eq : (box19941_19_gram265_left.bind (run row19941Orientation.signs 3 0x10b3b041b031)) = box19941_19_gram266_run0 := by decide +kernel

private theorem box19941_19_gram266_run : box19941_19_gram265_left.bind (run row19941Orientation.signs 3 0x10b3b041b031) = box19941_19_gram266_run0 :=
  box19941_19_gram266_run0_eq

def box19941_19_gram266 : Tree 12 := .close 3 0x10b3b041b031
private theorem box19941_19_gram266_checked : box19941_19_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram265_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram266_run (by decide +kernel)

private def box19941_19_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram265_right.bind (run row19941Orientation.signs 9 0x807487b370b3b7a174ba84b9a1b4b051b731))).map Grid.toRows)
private def box19941_19_gram267_run0 : Option (Grid 12) := box19941_19_gram267_run0Rows.map Grid.ofRows
private theorem box19941_19_gram267_run0_eq : (box19941_19_gram265_right.bind (run row19941Orientation.signs 9 0x807487b370b3b7a174ba84b9a1b4b051b731)) = box19941_19_gram267_run0 := by decide +kernel

private theorem box19941_19_gram267_run : box19941_19_gram265_right.bind (run row19941Orientation.signs 9 0x807487b370b3b7a174ba84b9a1b4b051b731) = box19941_19_gram267_run0 :=
  box19941_19_gram267_run0_eq

def box19941_19_gram267 : Tree 12 := .close 9 0x807487b370b3b7a174ba84b9a1b4b051b731
private theorem box19941_19_gram267_checked : box19941_19_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram265_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram267_run (by decide +kernel)

def box19941_19_gram265 : Tree 12 := .split 0 0x0 1 11 (51519812369398) box19941_19_gram266 box19941_19_gram267
private theorem box19941_19_gram265_checked : box19941_19_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram264_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram265_run box19941_19_gram265_left_eq box19941_19_gram265_right_eq box19941_19_gram266_checked box19941_19_gram267_checked

private def box19941_19_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram264_right.bind (run row19941Orientation.signs 3 0x52b3b253b231))).map Grid.toRows)
private def box19941_19_gram268_run0 : Option (Grid 12) := box19941_19_gram268_run0Rows.map Grid.ofRows
private theorem box19941_19_gram268_run0_eq : (box19941_19_gram264_right.bind (run row19941Orientation.signs 3 0x52b3b253b231)) = box19941_19_gram268_run0 := by decide +kernel

private theorem box19941_19_gram268_run : box19941_19_gram264_right.bind (run row19941Orientation.signs 3 0x52b3b253b231) = box19941_19_gram268_run0 :=
  box19941_19_gram268_run0_eq

def box19941_19_gram268 : Tree 12 := .close 3 0x52b3b253b231
private theorem box19941_19_gram268_checked : box19941_19_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram264_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram268_run (by decide +kernel)

def box19941_19_gram264 : Tree 12 := .split 0 0x0 3 11 (-92719166090921) box19941_19_gram265 box19941_19_gram268
private theorem box19941_19_gram264_checked : box19941_19_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram263_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram264_run box19941_19_gram264_left_eq box19941_19_gram264_right_eq box19941_19_gram265_checked box19941_19_gram268_checked

private def box19941_19_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram263_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_19_gram269_run0 : Option (Grid 12) := box19941_19_gram269_run0Rows.map Grid.ofRows
private theorem box19941_19_gram269_run0_eq : (box19941_19_gram263_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_19_gram269_run0 := by decide +kernel

private theorem box19941_19_gram269_run : box19941_19_gram263_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_19_gram269_run0 :=
  box19941_19_gram269_run0_eq

def box19941_19_gram269 : Tree 12 := .close 1 0xb084
private theorem box19941_19_gram269_checked : box19941_19_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram263_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram269_run (by decide +kernel)

def box19941_19_gram263 : Tree 12 := .split 0 0x0 4 11 (184529626984456) box19941_19_gram264 box19941_19_gram269
private theorem box19941_19_gram263_checked : box19941_19_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram262_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram263_run box19941_19_gram263_left_eq box19941_19_gram263_right_eq box19941_19_gram264_checked box19941_19_gram269_checked

private theorem box19941_19_gram270_run : box19941_19_gram262_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram262_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram262_right

private def box19941_19_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram262_right 0 0 4 11 (184529626984456) false).map Grid.toRows)
private def box19941_19_gram270_left : Option (Grid 12) := box19941_19_gram270_leftRows.map Grid.ofRows
private theorem box19941_19_gram270_left_eq : splitChild? row19941Orientation.signs box19941_19_gram262_right 0 0 4 11 (184529626984456) false = box19941_19_gram270_left := by decide +kernel

private def box19941_19_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram262_right 0 0 4 11 (184529626984456) true).map Grid.toRows)
private def box19941_19_gram270_right : Option (Grid 12) := box19941_19_gram270_rightRows.map Grid.ofRows
private theorem box19941_19_gram270_right_eq : splitChild? row19941Orientation.signs box19941_19_gram262_right 0 0 4 11 (184529626984456) true = box19941_19_gram270_right := by decide +kernel

private def box19941_19_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram270_left.bind (run row19941Orientation.signs 2 0xa1b491b4))).map Grid.toRows)
private def box19941_19_gram271_run0 : Option (Grid 12) := box19941_19_gram271_run0Rows.map Grid.ofRows
private theorem box19941_19_gram271_run0_eq : (box19941_19_gram270_left.bind (run row19941Orientation.signs 2 0xa1b491b4)) = box19941_19_gram271_run0 := by decide +kernel

private theorem box19941_19_gram271_run : box19941_19_gram270_left.bind (run row19941Orientation.signs 2 0xa1b491b4) = box19941_19_gram271_run0 :=
  box19941_19_gram271_run0_eq

private def box19941_19_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram271_run0 0 0 3 11 (-92719166090921) false).map Grid.toRows)
private def box19941_19_gram271_left : Option (Grid 12) := box19941_19_gram271_leftRows.map Grid.ofRows
private theorem box19941_19_gram271_left_eq : splitChild? row19941Orientation.signs box19941_19_gram271_run0 0 0 3 11 (-92719166090921) false = box19941_19_gram271_left := by decide +kernel

private def box19941_19_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram271_run0 0 0 3 11 (-92719166090921) true).map Grid.toRows)
private def box19941_19_gram271_right : Option (Grid 12) := box19941_19_gram271_rightRows.map Grid.ofRows
private theorem box19941_19_gram271_right_eq : splitChild? row19941Orientation.signs box19941_19_gram271_run0 0 0 3 11 (-92719166090921) true = box19941_19_gram271_right := by decide +kernel

private def box19941_19_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram271_left.bind (run row19941Orientation.signs 6 0xb974b7a1b741974174bab731))).map Grid.toRows)
private def box19941_19_gram272_run0 : Option (Grid 12) := box19941_19_gram272_run0Rows.map Grid.ofRows
private theorem box19941_19_gram272_run0_eq : (box19941_19_gram271_left.bind (run row19941Orientation.signs 6 0xb974b7a1b741974174bab731)) = box19941_19_gram272_run0 := by decide +kernel

private theorem box19941_19_gram272_run : box19941_19_gram271_left.bind (run row19941Orientation.signs 6 0xb974b7a1b741974174bab731) = box19941_19_gram272_run0 :=
  box19941_19_gram272_run0_eq

def box19941_19_gram272 : Tree 12 := .close 6 0xb974b7a1b741974174bab731
private theorem box19941_19_gram272_checked : box19941_19_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram271_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram272_run (by decide +kernel)

private theorem box19941_19_gram273_run : box19941_19_gram271_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram271_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram271_right

private def box19941_19_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram271_right 0 0 1 11 (94287791666002) false).map Grid.toRows)
private def box19941_19_gram273_left : Option (Grid 12) := box19941_19_gram273_leftRows.map Grid.ofRows
private theorem box19941_19_gram273_left_eq : splitChild? row19941Orientation.signs box19941_19_gram271_right 0 0 1 11 (94287791666002) false = box19941_19_gram273_left := by decide +kernel

private def box19941_19_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram271_right 0 0 1 11 (94287791666002) true).map Grid.toRows)
private def box19941_19_gram273_right : Option (Grid 12) := box19941_19_gram273_rightRows.map Grid.ofRows
private theorem box19941_19_gram273_right_eq : splitChild? row19941Orientation.signs box19941_19_gram271_right 0 0 1 11 (94287791666002) true = box19941_19_gram273_right := by decide +kernel

private def box19941_19_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram273_left.bind (run row19941Orientation.signs 6 0x312021b3b253215353b1b251))).map Grid.toRows)
private def box19941_19_gram274_run0 : Option (Grid 12) := box19941_19_gram274_run0Rows.map Grid.ofRows
private theorem box19941_19_gram274_run0_eq : (box19941_19_gram273_left.bind (run row19941Orientation.signs 6 0x312021b3b253215353b1b251)) = box19941_19_gram274_run0 := by decide +kernel

private theorem box19941_19_gram274_run : box19941_19_gram273_left.bind (run row19941Orientation.signs 6 0x312021b3b253215353b1b251) = box19941_19_gram274_run0 :=
  box19941_19_gram274_run0_eq

def box19941_19_gram274 : Tree 12 := .close 6 0x312021b3b253215353b1b251
private theorem box19941_19_gram274_checked : box19941_19_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram273_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram274_run (by decide +kernel)

private def box19941_19_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram273_right.bind (run row19941Orientation.signs 20 0x61a7a697a975617597b475a47194978487b3a5b1b7a1b7419541754184b074baa1b454b1b051b731))).map Grid.toRows)
private def box19941_19_gram275_run0 : Option (Grid 12) := box19941_19_gram275_run0Rows.map Grid.ofRows
private theorem box19941_19_gram275_run0_eq : (box19941_19_gram273_right.bind (run row19941Orientation.signs 20 0x61a7a697a975617597b475a47194978487b3a5b1b7a1b7419541754184b074baa1b454b1b051b731)) = box19941_19_gram275_run0 := by decide +kernel

private theorem box19941_19_gram275_run : box19941_19_gram273_right.bind (run row19941Orientation.signs 20 0x61a7a697a975617597b475a47194978487b3a5b1b7a1b7419541754184b074baa1b454b1b051b731) = box19941_19_gram275_run0 :=
  box19941_19_gram275_run0_eq

def box19941_19_gram275 : Tree 12 := .close 20 0x61a7a697a975617597b475a47194978487b3a5b1b7a1b7419541754184b074baa1b454b1b051b731
private theorem box19941_19_gram275_checked : box19941_19_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram273_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram275_run (by decide +kernel)

def box19941_19_gram273 : Tree 12 := .split 0 0x0 1 11 (94287791666002) box19941_19_gram274 box19941_19_gram275
private theorem box19941_19_gram273_checked : box19941_19_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram271_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram273_run box19941_19_gram273_left_eq box19941_19_gram273_right_eq box19941_19_gram274_checked box19941_19_gram275_checked

def box19941_19_gram271 : Tree 12 := .split 2 0xa1b491b4 3 11 (-92719166090921) box19941_19_gram272 box19941_19_gram273
private theorem box19941_19_gram271_checked : box19941_19_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram270_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram271_run box19941_19_gram271_left_eq box19941_19_gram271_right_eq box19941_19_gram272_checked box19941_19_gram273_checked

private def box19941_19_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram270_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_19_gram276_run0 : Option (Grid 12) := box19941_19_gram276_run0Rows.map Grid.ofRows
private theorem box19941_19_gram276_run0_eq : (box19941_19_gram270_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_19_gram276_run0 := by decide +kernel

private theorem box19941_19_gram276_run : box19941_19_gram270_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_19_gram276_run0 :=
  box19941_19_gram276_run0_eq

def box19941_19_gram276 : Tree 12 := .close 1 0xb084
private theorem box19941_19_gram276_checked : box19941_19_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram270_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram276_run (by decide +kernel)

def box19941_19_gram270 : Tree 12 := .split 0 0x0 4 11 (184529626984456) box19941_19_gram271 box19941_19_gram276
private theorem box19941_19_gram270_checked : box19941_19_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram262_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram270_run box19941_19_gram270_left_eq box19941_19_gram270_right_eq box19941_19_gram271_checked box19941_19_gram276_checked

def box19941_19_gram262 : Tree 12 := .split 0 0x0 1 11 (72903802017700) box19941_19_gram263 box19941_19_gram270
private theorem box19941_19_gram262_checked : box19941_19_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram246_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram262_run box19941_19_gram262_left_eq box19941_19_gram262_right_eq box19941_19_gram263_checked box19941_19_gram270_checked

def box19941_19_gram246 : Tree 12 := .split 0 0x0 4 11 (161577011761072) box19941_19_gram247 box19941_19_gram262
private theorem box19941_19_gram246_checked : box19941_19_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram245_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram246_run box19941_19_gram246_left_eq box19941_19_gram246_right_eq box19941_19_gram247_checked box19941_19_gram262_checked

private def box19941_19_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram245_right.bind (run row19941Orientation.signs 5 0xb2312130321021b3b253))).map Grid.toRows)
private def box19941_19_gram277_run0 : Option (Grid 12) := box19941_19_gram277_run0Rows.map Grid.ofRows
private theorem box19941_19_gram277_run0_eq : (box19941_19_gram245_right.bind (run row19941Orientation.signs 5 0xb2312130321021b3b253)) = box19941_19_gram277_run0 := by decide +kernel

private theorem box19941_19_gram277_run : box19941_19_gram245_right.bind (run row19941Orientation.signs 5 0xb2312130321021b3b253) = box19941_19_gram277_run0 :=
  box19941_19_gram277_run0_eq

def box19941_19_gram277 : Tree 12 := .close 5 0xb2312130321021b3b253
private theorem box19941_19_gram277_checked : box19941_19_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram245_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram277_run (by decide +kernel)

def box19941_19_gram245 : Tree 12 := .split 0 0x0 3 11 (-69766550867537) box19941_19_gram246 box19941_19_gram277
theorem box19941_19_gram245_checked : box19941_19_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram159_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram245_run box19941_19_gram245_left_eq box19941_19_gram245_right_eq box19941_19_gram246_checked box19941_19_gram277_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
