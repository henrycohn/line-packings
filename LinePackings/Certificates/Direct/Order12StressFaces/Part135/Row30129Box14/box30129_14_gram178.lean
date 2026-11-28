module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.Bounds

/-! # Gram checks for row 30129 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_14_gram178_run : box30129_14_gram0_right.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram0_right :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram0_right

private def box30129_14_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram0_right 0 0 4 5 (117249782644779) false).map Grid.toRows)
private def box30129_14_gram178_left : Option (Grid 12) := box30129_14_gram178_leftRows.map Grid.ofRows
private theorem box30129_14_gram178_left_eq : splitChild? row30129Orientation.signs box30129_14_gram0_right 0 0 4 5 (117249782644779) false = box30129_14_gram178_left := by decide +kernel

private def box30129_14_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram0_right 0 0 4 5 (117249782644779) true).map Grid.toRows)
private def box30129_14_gram178_right : Option (Grid 12) := box30129_14_gram178_rightRows.map Grid.ofRows
private theorem box30129_14_gram178_right_eq : splitChild? row30129Orientation.signs box30129_14_gram0_right 0 0 4 5 (117249782644779) true = box30129_14_gram178_right := by decide +kernel

private def box30129_14_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram178_left.bind (run row30129Orientation.signs 1 0x4295))).map Grid.toRows)
private def box30129_14_gram179_run0 : Option (Grid 12) := box30129_14_gram179_run0Rows.map Grid.ofRows
private theorem box30129_14_gram179_run0_eq : (box30129_14_gram178_left.bind (run row30129Orientation.signs 1 0x4295)) = box30129_14_gram179_run0 := by decide +kernel

private theorem box30129_14_gram179_run : box30129_14_gram178_left.bind (run row30129Orientation.signs 1 0x4295) = box30129_14_gram179_run0 :=
  box30129_14_gram179_run0_eq

private def box30129_14_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram179_run0 0 0 2 8 (-5021993654727) false).map Grid.toRows)
private def box30129_14_gram179_left : Option (Grid 12) := box30129_14_gram179_leftRows.map Grid.ofRows
private theorem box30129_14_gram179_left_eq : splitChild? row30129Orientation.signs box30129_14_gram179_run0 0 0 2 8 (-5021993654727) false = box30129_14_gram179_left := by decide +kernel

private def box30129_14_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram179_run0 0 0 2 8 (-5021993654727) true).map Grid.toRows)
private def box30129_14_gram179_right : Option (Grid 12) := box30129_14_gram179_rightRows.map Grid.ofRows
private theorem box30129_14_gram179_right_eq : splitChild? row30129Orientation.signs box30129_14_gram179_run0 0 0 2 8 (-5021993654727) true = box30129_14_gram179_right := by decide +kernel

private def box30129_14_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram179_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_14_gram180_run0 : Option (Grid 12) := box30129_14_gram180_run0Rows.map Grid.ofRows
private theorem box30129_14_gram180_run0_eq : (box30129_14_gram179_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_14_gram180_run0 := by decide +kernel

private theorem box30129_14_gram180_run : box30129_14_gram179_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_14_gram180_run0 :=
  box30129_14_gram180_run0_eq

private def box30129_14_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram180_run0 0 0 5 8 (-87143645002853) false).map Grid.toRows)
private def box30129_14_gram180_left : Option (Grid 12) := box30129_14_gram180_leftRows.map Grid.ofRows
private theorem box30129_14_gram180_left_eq : splitChild? row30129Orientation.signs box30129_14_gram180_run0 0 0 5 8 (-87143645002853) false = box30129_14_gram180_left := by decide +kernel

private def box30129_14_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram180_run0 0 0 5 8 (-87143645002853) true).map Grid.toRows)
private def box30129_14_gram180_right : Option (Grid 12) := box30129_14_gram180_rightRows.map Grid.ofRows
private theorem box30129_14_gram180_right_eq : splitChild? row30129Orientation.signs box30129_14_gram180_run0 0 0 5 8 (-87143645002853) true = box30129_14_gram180_right := by decide +kernel

private def box30129_14_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram180_left.bind (run row30129Orientation.signs 24 0x5241542142b882b52194b2845492425142b882b5b285b2845492425185ba219491545492ba8242b8b498b285a2859852))).map Grid.toRows)
private def box30129_14_gram181_run0 : Option (Grid 12) := box30129_14_gram181_run0Rows.map Grid.ofRows
private theorem box30129_14_gram181_run0_eq : (box30129_14_gram180_left.bind (run row30129Orientation.signs 24 0x5241542142b882b52194b2845492425142b882b5b285b2845492425185ba219491545492ba8242b8b498b285a2859852)) = box30129_14_gram181_run0 := by decide +kernel

private theorem box30129_14_gram181_run : box30129_14_gram180_left.bind (run row30129Orientation.signs 24 0x5241542142b882b52194b2845492425142b882b5b285b2845492425185ba219491545492ba8242b8b498b285a2859852) = box30129_14_gram181_run0 :=
  box30129_14_gram181_run0_eq

def box30129_14_gram181 : Tree 12 := .close 24 0x5241542142b882b52194b2845492425142b882b5b285b2845492425185ba219491545492ba8242b8b498b285a2859852
private theorem box30129_14_gram181_checked : box30129_14_gram181.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram180_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram181_run (by decide +kernel)

private def box30129_14_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram180_right.bind (run row30129Orientation.signs 1 0xb285))).map Grid.toRows)
private def box30129_14_gram182_run0 : Option (Grid 12) := box30129_14_gram182_run0Rows.map Grid.ofRows
private theorem box30129_14_gram182_run0_eq : (box30129_14_gram180_right.bind (run row30129Orientation.signs 1 0xb285)) = box30129_14_gram182_run0 := by decide +kernel

private theorem box30129_14_gram182_run : box30129_14_gram180_right.bind (run row30129Orientation.signs 1 0xb285) = box30129_14_gram182_run0 :=
  box30129_14_gram182_run0_eq

private def box30129_14_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram182_run0 0 0 4 5 (74983650737726) false).map Grid.toRows)
private def box30129_14_gram182_left : Option (Grid 12) := box30129_14_gram182_leftRows.map Grid.ofRows
private theorem box30129_14_gram182_left_eq : splitChild? row30129Orientation.signs box30129_14_gram182_run0 0 0 4 5 (74983650737726) false = box30129_14_gram182_left := by decide +kernel

private def box30129_14_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram182_run0 0 0 4 5 (74983650737726) true).map Grid.toRows)
private def box30129_14_gram182_right : Option (Grid 12) := box30129_14_gram182_rightRows.map Grid.ofRows
private theorem box30129_14_gram182_right_eq : splitChild? row30129Orientation.signs box30129_14_gram182_run0 0 0 4 5 (74983650737726) true = box30129_14_gram182_right := by decide +kernel

private def box30129_14_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram182_left.bind (run row30129Orientation.signs 7 0xb498b4858594984242b8b4954295))).map Grid.toRows)
private def box30129_14_gram183_run0 : Option (Grid 12) := box30129_14_gram183_run0Rows.map Grid.ofRows
private theorem box30129_14_gram183_run0_eq : (box30129_14_gram182_left.bind (run row30129Orientation.signs 7 0xb498b4858594984242b8b4954295)) = box30129_14_gram183_run0 := by decide +kernel

private theorem box30129_14_gram183_run : box30129_14_gram182_left.bind (run row30129Orientation.signs 7 0xb498b4858594984242b8b4954295) = box30129_14_gram183_run0 :=
  box30129_14_gram183_run0_eq

def box30129_14_gram183 : Tree 12 := .close 7 0xb498b4858594984242b8b4954295
private theorem box30129_14_gram183_checked : box30129_14_gram183.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram182_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram183_run (by decide +kernel)

private def box30129_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram182_right.bind (run row30129Orientation.signs 10 0x4251219442b8b49898424251219442b8b4859154))).map Grid.toRows)
private def box30129_14_gram184_run0 : Option (Grid 12) := box30129_14_gram184_run0Rows.map Grid.ofRows
private theorem box30129_14_gram184_run0_eq : (box30129_14_gram182_right.bind (run row30129Orientation.signs 10 0x4251219442b8b49898424251219442b8b4859154)) = box30129_14_gram184_run0 := by decide +kernel

private theorem box30129_14_gram184_run : box30129_14_gram182_right.bind (run row30129Orientation.signs 10 0x4251219442b8b49898424251219442b8b4859154) = box30129_14_gram184_run0 :=
  box30129_14_gram184_run0_eq

private def box30129_14_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram184_run0 0 0 2 8 (-39073231669357) false).map Grid.toRows)
private def box30129_14_gram184_left : Option (Grid 12) := box30129_14_gram184_leftRows.map Grid.ofRows
private theorem box30129_14_gram184_left_eq : splitChild? row30129Orientation.signs box30129_14_gram184_run0 0 0 2 8 (-39073231669357) false = box30129_14_gram184_left := by decide +kernel

private def box30129_14_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram184_run0 0 0 2 8 (-39073231669357) true).map Grid.toRows)
private def box30129_14_gram184_right : Option (Grid 12) := box30129_14_gram184_rightRows.map Grid.ofRows
private theorem box30129_14_gram184_right_eq : splitChild? row30129Orientation.signs box30129_14_gram184_run0 0 0 2 8 (-39073231669357) true = box30129_14_gram184_right := by decide +kernel

private def box30129_14_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram184_left.bind (run row30129Orientation.signs 9 0xb984984292b842b8b498b298b284984242b8))).map Grid.toRows)
private def box30129_14_gram185_run0 : Option (Grid 12) := box30129_14_gram185_run0Rows.map Grid.ofRows
private theorem box30129_14_gram185_run0_eq : (box30129_14_gram184_left.bind (run row30129Orientation.signs 9 0xb984984292b842b8b498b298b284984242b8)) = box30129_14_gram185_run0 := by decide +kernel

private theorem box30129_14_gram185_run : box30129_14_gram184_left.bind (run row30129Orientation.signs 9 0xb984984292b842b8b498b298b284984242b8) = box30129_14_gram185_run0 :=
  box30129_14_gram185_run0_eq

def box30129_14_gram185 : Tree 12 := .close 9 0xb984984292b842b8b498b298b284984242b8
private theorem box30129_14_gram185_checked : box30129_14_gram185.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram184_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram185_run (by decide +kernel)

private def box30129_14_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram184_right.bind (run row30129Orientation.signs 4 0x42b882b5b285b284))).map Grid.toRows)
private def box30129_14_gram186_run0 : Option (Grid 12) := box30129_14_gram186_run0Rows.map Grid.ofRows
private theorem box30129_14_gram186_run0_eq : (box30129_14_gram184_right.bind (run row30129Orientation.signs 4 0x42b882b5b285b284)) = box30129_14_gram186_run0 := by decide +kernel

private theorem box30129_14_gram186_run : box30129_14_gram184_right.bind (run row30129Orientation.signs 4 0x42b882b5b285b284) = box30129_14_gram186_run0 :=
  box30129_14_gram186_run0_eq

def box30129_14_gram186 : Tree 12 := .close 4 0x42b882b5b285b284
private theorem box30129_14_gram186_checked : box30129_14_gram186.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram184_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram186_run (by decide +kernel)

def box30129_14_gram184 : Tree 12 := .split 10 0x4251219442b8b49898424251219442b8b4859154 2 8 (-39073231669357) box30129_14_gram185 box30129_14_gram186
private theorem box30129_14_gram184_checked : box30129_14_gram184.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram182_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram184_run box30129_14_gram184_left_eq box30129_14_gram184_right_eq box30129_14_gram185_checked box30129_14_gram186_checked

def box30129_14_gram182 : Tree 12 := .split 1 0xb285 4 5 (74983650737726) box30129_14_gram183 box30129_14_gram184
private theorem box30129_14_gram182_checked : box30129_14_gram182.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram180_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram182_run box30129_14_gram182_left_eq box30129_14_gram182_right_eq box30129_14_gram183_checked box30129_14_gram184_checked

def box30129_14_gram180 : Tree 12 := .split 1 0x9852 5 8 (-87143645002853) box30129_14_gram181 box30129_14_gram182
private theorem box30129_14_gram180_checked : box30129_14_gram180.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram179_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram180_run box30129_14_gram180_left_eq box30129_14_gram180_right_eq box30129_14_gram181_checked box30129_14_gram182_checked

private def box30129_14_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram179_right.bind (run row30129Orientation.signs 25 0x928498b24251542142b882b521b5b1942194b2845492425142b9b498b2852194915485b25492984242b8b498b28585929852))).map Grid.toRows)
private def box30129_14_gram187_run0 : Option (Grid 12) := box30129_14_gram187_run0Rows.map Grid.ofRows
private theorem box30129_14_gram187_run0_eq : (box30129_14_gram179_right.bind (run row30129Orientation.signs 25 0x928498b24251542142b882b521b5b1942194b2845492425142b9b498b2852194915485b25492984242b8b498b28585929852)) = box30129_14_gram187_run0 := by decide +kernel

private theorem box30129_14_gram187_run : box30129_14_gram179_right.bind (run row30129Orientation.signs 25 0x928498b24251542142b882b521b5b1942194b2845492425142b9b498b2852194915485b25492984242b8b498b28585929852) = box30129_14_gram187_run0 :=
  box30129_14_gram187_run0_eq

def box30129_14_gram187 : Tree 12 := .close 25 0x928498b24251542142b882b521b5b1942194b2845492425142b9b498b2852194915485b25492984242b8b498b28585929852
private theorem box30129_14_gram187_checked : box30129_14_gram187.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram179_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram187_run (by decide +kernel)

def box30129_14_gram179 : Tree 12 := .split 1 0x4295 2 8 (-5021993654727) box30129_14_gram180 box30129_14_gram187
private theorem box30129_14_gram179_checked : box30129_14_gram179.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram178_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram179_run box30129_14_gram179_left_eq box30129_14_gram179_right_eq box30129_14_gram180_checked box30129_14_gram187_checked

private def box30129_14_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram178_right.bind (run row30129Orientation.signs 3 0xb48581a4a451))).map Grid.toRows)
private def box30129_14_gram188_run0 : Option (Grid 12) := box30129_14_gram188_run0Rows.map Grid.ofRows
private theorem box30129_14_gram188_run0_eq : (box30129_14_gram178_right.bind (run row30129Orientation.signs 3 0xb48581a4a451)) = box30129_14_gram188_run0 := by decide +kernel

private theorem box30129_14_gram188_run : box30129_14_gram178_right.bind (run row30129Orientation.signs 3 0xb48581a4a451) = box30129_14_gram188_run0 :=
  box30129_14_gram188_run0_eq

private def box30129_14_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram188_run0 0 0 2 8 (-5021993654727) false).map Grid.toRows)
private def box30129_14_gram188_left : Option (Grid 12) := box30129_14_gram188_leftRows.map Grid.ofRows
private theorem box30129_14_gram188_left_eq : splitChild? row30129Orientation.signs box30129_14_gram188_run0 0 0 2 8 (-5021993654727) false = box30129_14_gram188_left := by decide +kernel

private def box30129_14_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram188_run0 0 0 2 8 (-5021993654727) true).map Grid.toRows)
private def box30129_14_gram188_right : Option (Grid 12) := box30129_14_gram188_rightRows.map Grid.ofRows
private theorem box30129_14_gram188_right_eq : splitChild? row30129Orientation.signs box30129_14_gram188_run0 0 0 2 8 (-5021993654727) true = box30129_14_gram188_right := by decide +kernel

private def box30129_14_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram188_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_14_gram189_run0 : Option (Grid 12) := box30129_14_gram189_run0Rows.map Grid.ofRows
private theorem box30129_14_gram189_run0_eq : (box30129_14_gram188_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_14_gram189_run0 := by decide +kernel

private theorem box30129_14_gram189_run : box30129_14_gram188_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_14_gram189_run0 :=
  box30129_14_gram189_run0_eq

private def box30129_14_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram189_run0 0 0 5 8 (-87143645002853) false).map Grid.toRows)
private def box30129_14_gram189_left : Option (Grid 12) := box30129_14_gram189_leftRows.map Grid.ofRows
private theorem box30129_14_gram189_left_eq : splitChild? row30129Orientation.signs box30129_14_gram189_run0 0 0 5 8 (-87143645002853) false = box30129_14_gram189_left := by decide +kernel

private def box30129_14_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram189_run0 0 0 5 8 (-87143645002853) true).map Grid.toRows)
private def box30129_14_gram189_right : Option (Grid 12) := box30129_14_gram189_rightRows.map Grid.ofRows
private theorem box30129_14_gram189_right_eq : splitChild? row30129Orientation.signs box30129_14_gram189_run0 0 0 5 8 (-87143645002853) true = box30129_14_gram189_right := by decide +kernel

private def box30129_14_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram189_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_14_gram190_run0 : Option (Grid 12) := box30129_14_gram190_run0Rows.map Grid.ofRows
private theorem box30129_14_gram190_run0_eq : (box30129_14_gram189_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_14_gram190_run0 := by decide +kernel

private theorem box30129_14_gram190_run : box30129_14_gram189_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_14_gram190_run0 :=
  box30129_14_gram190_run0_eq

def box30129_14_gram190 : Tree 12 := .close 1 0x8054
private theorem box30129_14_gram190_checked : box30129_14_gram190.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram189_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram190_run (by decide +kernel)

private def box30129_14_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram189_right.bind (run row30129Orientation.signs 3 0x42b8b285a285))).map Grid.toRows)
private def box30129_14_gram191_run0 : Option (Grid 12) := box30129_14_gram191_run0Rows.map Grid.ofRows
private theorem box30129_14_gram191_run0_eq : (box30129_14_gram189_right.bind (run row30129Orientation.signs 3 0x42b8b285a285)) = box30129_14_gram191_run0 := by decide +kernel

private theorem box30129_14_gram191_run : box30129_14_gram189_right.bind (run row30129Orientation.signs 3 0x42b8b285a285) = box30129_14_gram191_run0 :=
  box30129_14_gram191_run0_eq

private def box30129_14_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram191_run0 0 0 4 5 (159515914551832) false).map Grid.toRows)
private def box30129_14_gram191_left : Option (Grid 12) := box30129_14_gram191_leftRows.map Grid.ofRows
private theorem box30129_14_gram191_left_eq : splitChild? row30129Orientation.signs box30129_14_gram191_run0 0 0 4 5 (159515914551832) false = box30129_14_gram191_left := by decide +kernel

private def box30129_14_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram191_run0 0 0 4 5 (159515914551832) true).map Grid.toRows)
private def box30129_14_gram191_right : Option (Grid 12) := box30129_14_gram191_rightRows.map Grid.ofRows
private theorem box30129_14_gram191_right_eq : splitChild? row30129Orientation.signs box30129_14_gram191_run0 0 0 4 5 (159515914551832) true = box30129_14_gram191_right := by decide +kernel

private def box30129_14_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram191_left.bind (run row30129Orientation.signs 4 0x4251219491544251))).map Grid.toRows)
private def box30129_14_gram192_run0 : Option (Grid 12) := box30129_14_gram192_run0Rows.map Grid.ofRows
private theorem box30129_14_gram192_run0_eq : (box30129_14_gram191_left.bind (run row30129Orientation.signs 4 0x4251219491544251)) = box30129_14_gram192_run0 := by decide +kernel

private theorem box30129_14_gram192_run : box30129_14_gram191_left.bind (run row30129Orientation.signs 4 0x4251219491544251) = box30129_14_gram192_run0 :=
  box30129_14_gram192_run0_eq

private def box30129_14_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram192_run0 0 0 2 8 (-39073231669357) false).map Grid.toRows)
private def box30129_14_gram192_left : Option (Grid 12) := box30129_14_gram192_leftRows.map Grid.ofRows
private theorem box30129_14_gram192_left_eq : splitChild? row30129Orientation.signs box30129_14_gram192_run0 0 0 2 8 (-39073231669357) false = box30129_14_gram192_left := by decide +kernel

private def box30129_14_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram192_run0 0 0 2 8 (-39073231669357) true).map Grid.toRows)
private def box30129_14_gram192_right : Option (Grid 12) := box30129_14_gram192_rightRows.map Grid.ofRows
private theorem box30129_14_gram192_right_eq : splitChild? row30129Orientation.signs box30129_14_gram192_run0 0 0 2 8 (-39073231669357) true = box30129_14_gram192_right := by decide +kernel

private def box30129_14_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram192_left.bind (run row30129Orientation.signs 11 0xb984984292b842b8b498b298b28498424251219442b8))).map Grid.toRows)
private def box30129_14_gram193_run0 : Option (Grid 12) := box30129_14_gram193_run0Rows.map Grid.ofRows
private theorem box30129_14_gram193_run0_eq : (box30129_14_gram192_left.bind (run row30129Orientation.signs 11 0xb984984292b842b8b498b298b28498424251219442b8)) = box30129_14_gram193_run0 := by decide +kernel

private theorem box30129_14_gram193_run : box30129_14_gram192_left.bind (run row30129Orientation.signs 11 0xb984984292b842b8b498b298b28498424251219442b8) = box30129_14_gram193_run0 :=
  box30129_14_gram193_run0_eq

def box30129_14_gram193 : Tree 12 := .close 11 0xb984984292b842b8b498b298b28498424251219442b8
private theorem box30129_14_gram193_checked : box30129_14_gram193.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram192_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram193_run (by decide +kernel)

private def box30129_14_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram192_right.bind (run row30129Orientation.signs 6 0xb9849842425142b821989842))).map Grid.toRows)
private def box30129_14_gram194_run0 : Option (Grid 12) := box30129_14_gram194_run0Rows.map Grid.ofRows
private theorem box30129_14_gram194_run0_eq : (box30129_14_gram192_right.bind (run row30129Orientation.signs 6 0xb9849842425142b821989842)) = box30129_14_gram194_run0 := by decide +kernel

private theorem box30129_14_gram194_run : box30129_14_gram192_right.bind (run row30129Orientation.signs 6 0xb9849842425142b821989842) = box30129_14_gram194_run0 :=
  box30129_14_gram194_run0_eq

def box30129_14_gram194 : Tree 12 := .close 6 0xb9849842425142b821989842
private theorem box30129_14_gram194_checked : box30129_14_gram194.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram192_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram194_run (by decide +kernel)

def box30129_14_gram192 : Tree 12 := .split 4 0x4251219491544251 2 8 (-39073231669357) box30129_14_gram193 box30129_14_gram194
private theorem box30129_14_gram192_checked : box30129_14_gram192.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram191_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram192_run box30129_14_gram192_left_eq box30129_14_gram192_right_eq box30129_14_gram193_checked box30129_14_gram194_checked

private def box30129_14_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram191_right.bind (run row30129Orientation.signs 32 0x2174425172a52174a254425172a52174a254425172a52174a254425172a52174a254425172a52174a254425172a52174a254425172a52174a2544251217472a5a25442512198b485428575a491a481a471a498549154a451))).map Grid.toRows)
private def box30129_14_gram195_run0 : Option (Grid 12) := box30129_14_gram195_run0Rows.map Grid.ofRows
private theorem box30129_14_gram195_run0_eq : (box30129_14_gram191_right.bind (run row30129Orientation.signs 32 0x2174425172a52174a254425172a52174a254425172a52174a254425172a52174a254425172a52174a254425172a52174a254425172a52174a2544251217472a5a25442512198b485428575a491a481a471a498549154a451)) = box30129_14_gram195_run0 := by decide +kernel

private def box30129_14_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram195_run0.bind (run row30129Orientation.signs 12 0x2174425172a52174a254425172a52174a254425172a52174))).map Grid.toRows)
private def box30129_14_gram195_run32 : Option (Grid 12) := box30129_14_gram195_run32Rows.map Grid.ofRows
private theorem box30129_14_gram195_run32_eq : (box30129_14_gram195_run0.bind (run row30129Orientation.signs 12 0x2174425172a52174a254425172a52174a254425172a52174)) = box30129_14_gram195_run32 := by decide +kernel

private theorem box30129_14_gram195_run : box30129_14_gram191_right.bind (run row30129Orientation.signs 44 0x2174425172a52174a254425172a52174a254425172a52174a254425172a52174a254425172a52174a254425172a52174a254425172a52174a2544251217472a5a25442512198b485428575a491a481a471a498549154a451) = box30129_14_gram195_run32 :=
  run_from_eq row30129Orientation.signs 32 12 0x2174425172a52174a254425172a52174a254425172a52174a254425172a52174a254425172a52174a254425172a52174a254425172a52174a2544251217472a5a25442512198b485428575a491a481a471a498549154a451 box30129_14_gram195_run0_eq (box30129_14_gram195_run32_eq)

private def box30129_14_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram195_run32 0 0 2 8 (-39073231669357) false).map Grid.toRows)
private def box30129_14_gram195_left : Option (Grid 12) := box30129_14_gram195_leftRows.map Grid.ofRows
private theorem box30129_14_gram195_left_eq : splitChild? row30129Orientation.signs box30129_14_gram195_run32 0 0 2 8 (-39073231669357) false = box30129_14_gram195_left := by decide +kernel

private def box30129_14_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram195_run32 0 0 2 8 (-39073231669357) true).map Grid.toRows)
private def box30129_14_gram195_right : Option (Grid 12) := box30129_14_gram195_rightRows.map Grid.ofRows
private theorem box30129_14_gram195_right_eq : splitChild? row30129Orientation.signs box30129_14_gram195_run32 0 0 2 8 (-39073231669357) true = box30129_14_gram195_right := by decide +kernel

private theorem box30129_14_gram196_run : box30129_14_gram195_left.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram195_left :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram195_left

private def box30129_14_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram195_left 0 0 5 8 (-57961003630782) false).map Grid.toRows)
private def box30129_14_gram196_left : Option (Grid 12) := box30129_14_gram196_leftRows.map Grid.ofRows
private theorem box30129_14_gram196_left_eq : splitChild? row30129Orientation.signs box30129_14_gram195_left 0 0 5 8 (-57961003630782) false = box30129_14_gram196_left := by decide +kernel

private def box30129_14_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram195_left 0 0 5 8 (-57961003630782) true).map Grid.toRows)
private def box30129_14_gram196_right : Option (Grid 12) := box30129_14_gram196_rightRows.map Grid.ofRows
private theorem box30129_14_gram196_right_eq : splitChild? row30129Orientation.signs box30129_14_gram195_left 0 0 5 8 (-57961003630782) true = box30129_14_gram196_right := by decide +kernel

private def box30129_14_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram196_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_14_gram197_run0 : Option (Grid 12) := box30129_14_gram197_run0Rows.map Grid.ofRows
private theorem box30129_14_gram197_run0_eq : (box30129_14_gram196_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_14_gram197_run0 := by decide +kernel

private theorem box30129_14_gram197_run : box30129_14_gram196_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_14_gram197_run0 :=
  box30129_14_gram197_run0_eq

def box30129_14_gram197 : Tree 12 := .close 1 0x8054
private theorem box30129_14_gram197_checked : box30129_14_gram197.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram196_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram197_run (by decide +kernel)

private def box30129_14_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram196_right.bind (run row30129Orientation.signs 32 0x105250b1b581b0812150b184b06280628152b0528052605250b1b581b251854186b5b285b185218581a4b1846582b0628152b052605250b1b581b251854186b5a485b185218581a4b1846582b0628152b052603250b185413210a485b1852185b18486b2b0628152b0526032854131203210b28481524251502131203210218521844251b285428521848152))).map Grid.toRows)
private def box30129_14_gram198_run0 : Option (Grid 12) := box30129_14_gram198_run0Rows.map Grid.ofRows
private theorem box30129_14_gram198_run0_eq : (box30129_14_gram196_right.bind (run row30129Orientation.signs 32 0x105250b1b581b0812150b184b06280628152b0528052605250b1b581b251854186b5b285b185218581a4b1846582b0628152b052605250b1b581b251854186b5a485b185218581a4b1846582b0628152b052603250b185413210a485b1852185b18486b2b0628152b0526032854131203210b28481524251502131203210218521844251b285428521848152)) = box30129_14_gram198_run0 := by decide +kernel

private def box30129_14_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram198_run0.bind (run row30129Orientation.signs 32 0x105250b1b581b0812150b184b06280628152b0528052605250b1b581b251854186b5b285b185218581a4b1846582b0628152b052605250b1b581b251854186b5a485b185218581a4b1846582))).map Grid.toRows)
private def box30129_14_gram198_run32 : Option (Grid 12) := box30129_14_gram198_run32Rows.map Grid.ofRows
private theorem box30129_14_gram198_run32_eq : (box30129_14_gram198_run0.bind (run row30129Orientation.signs 32 0x105250b1b581b0812150b184b06280628152b0528052605250b1b581b251854186b5b285b185218581a4b1846582b0628152b052605250b1b581b251854186b5a485b185218581a4b1846582)) = box30129_14_gram198_run32 := by decide +kernel

private def box30129_14_gram198_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram198_run32.bind (run row30129Orientation.signs 6 0x105250b1b581b0812150b184))).map Grid.toRows)
private def box30129_14_gram198_run64 : Option (Grid 12) := box30129_14_gram198_run64Rows.map Grid.ofRows
private theorem box30129_14_gram198_run64_eq : (box30129_14_gram198_run32.bind (run row30129Orientation.signs 6 0x105250b1b581b0812150b184)) = box30129_14_gram198_run64 := by decide +kernel

private theorem box30129_14_gram198_run : box30129_14_gram196_right.bind (run row30129Orientation.signs 70 0x105250b1b581b0812150b184b06280628152b0528052605250b1b581b251854186b5b285b185218581a4b1846582b0628152b052605250b1b581b251854186b5a485b185218581a4b1846582b0628152b052603250b185413210a485b1852185b18486b2b0628152b0526032854131203210b28481524251502131203210218521844251b285428521848152) = box30129_14_gram198_run64 :=
  run_from_eq row30129Orientation.signs 32 38 0x105250b1b581b0812150b184b06280628152b0528052605250b1b581b251854186b5b285b185218581a4b1846582b0628152b052605250b1b581b251854186b5a485b185218581a4b1846582b0628152b052603250b185413210a485b1852185b18486b2b0628152b0526032854131203210b28481524251502131203210218521844251b285428521848152 box30129_14_gram198_run0_eq (run_from_eq row30129Orientation.signs 32 6 0x105250b1b581b0812150b184b06280628152b0528052605250b1b581b251854186b5b285b185218581a4b1846582b0628152b052605250b1b581b251854186b5a485b185218581a4b1846582 box30129_14_gram198_run32_eq (box30129_14_gram198_run64_eq))

def box30129_14_gram198 : Tree 12 := .close 70 0x105250b1b581b0812150b184b06280628152b0528052605250b1b581b251854186b5b285b185218581a4b1846582b0628152b052605250b1b581b251854186b5a485b185218581a4b1846582b0628152b052603250b185413210a485b1852185b18486b2b0628152b0526032854131203210b28481524251502131203210218521844251b285428521848152
private theorem box30129_14_gram198_checked : box30129_14_gram198.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram196_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram198_run (by decide +kernel)

def box30129_14_gram196 : Tree 12 := .split 0 0x0 5 8 (-57961003630782) box30129_14_gram197 box30129_14_gram198
private theorem box30129_14_gram196_checked : box30129_14_gram196.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram195_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram196_run box30129_14_gram196_left_eq box30129_14_gram196_right_eq box30129_14_gram197_checked box30129_14_gram198_checked

private def box30129_14_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram195_right.bind (run row30129Orientation.signs 14 0x91829142814282914251924121984285819291828152984285424251))).map Grid.toRows)
private def box30129_14_gram199_run0 : Option (Grid 12) := box30129_14_gram199_run0Rows.map Grid.ofRows
private theorem box30129_14_gram199_run0_eq : (box30129_14_gram195_right.bind (run row30129Orientation.signs 14 0x91829142814282914251924121984285819291828152984285424251)) = box30129_14_gram199_run0 := by decide +kernel

private theorem box30129_14_gram199_run : box30129_14_gram195_right.bind (run row30129Orientation.signs 14 0x91829142814282914251924121984285819291828152984285424251) = box30129_14_gram199_run0 :=
  box30129_14_gram199_run0_eq

def box30129_14_gram199 : Tree 12 := .close 14 0x91829142814282914251924121984285819291828152984285424251
private theorem box30129_14_gram199_checked : box30129_14_gram199.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram195_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram199_run (by decide +kernel)

def box30129_14_gram195 : Tree 12 := .split 44 0x2174425172a52174a254425172a52174a254425172a52174a254425172a52174a254425172a52174a254425172a52174a254425172a52174a2544251217472a5a25442512198b485428575a491a481a471a498549154a451 2 8 (-39073231669357) box30129_14_gram196 box30129_14_gram199
private theorem box30129_14_gram195_checked : box30129_14_gram195.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram191_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram195_run box30129_14_gram195_left_eq box30129_14_gram195_right_eq box30129_14_gram196_checked box30129_14_gram199_checked

def box30129_14_gram191 : Tree 12 := .split 3 0x42b8b285a285 4 5 (159515914551832) box30129_14_gram192 box30129_14_gram195
private theorem box30129_14_gram191_checked : box30129_14_gram191.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram189_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram191_run box30129_14_gram191_left_eq box30129_14_gram191_right_eq box30129_14_gram192_checked box30129_14_gram195_checked

def box30129_14_gram189 : Tree 12 := .split 1 0x9852 5 8 (-87143645002853) box30129_14_gram190 box30129_14_gram191
private theorem box30129_14_gram189_checked : box30129_14_gram189.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram188_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram189_run box30129_14_gram189_left_eq box30129_14_gram189_right_eq box30129_14_gram190_checked box30129_14_gram191_checked

private def box30129_14_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram188_right.bind (run row30129Orientation.signs 31 0x542142b882b521b5b285b194b2849154b48254828542425142b9b49821b5b285b194219485b254829182b1529842425142b8b4982198b285859291829852))).map Grid.toRows)
private def box30129_14_gram200_run0 : Option (Grid 12) := box30129_14_gram200_run0Rows.map Grid.ofRows
private theorem box30129_14_gram200_run0_eq : (box30129_14_gram188_right.bind (run row30129Orientation.signs 31 0x542142b882b521b5b285b194b2849154b48254828542425142b9b49821b5b285b194219485b254829182b1529842425142b8b4982198b285859291829852)) = box30129_14_gram200_run0 := by decide +kernel

private theorem box30129_14_gram200_run : box30129_14_gram188_right.bind (run row30129Orientation.signs 31 0x542142b882b521b5b285b194b2849154b48254828542425142b9b49821b5b285b194219485b254829182b1529842425142b8b4982198b285859291829852) = box30129_14_gram200_run0 :=
  box30129_14_gram200_run0_eq

def box30129_14_gram200 : Tree 12 := .close 31 0x542142b882b521b5b285b194b2849154b48254828542425142b9b49821b5b285b194219485b254829182b1529842425142b8b4982198b285859291829852
private theorem box30129_14_gram200_checked : box30129_14_gram200.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram188_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram200_run (by decide +kernel)

def box30129_14_gram188 : Tree 12 := .split 3 0xb48581a4a451 2 8 (-5021993654727) box30129_14_gram189 box30129_14_gram200
private theorem box30129_14_gram188_checked : box30129_14_gram188.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram178_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram188_run box30129_14_gram188_left_eq box30129_14_gram188_right_eq box30129_14_gram189_checked box30129_14_gram200_checked

def box30129_14_gram178 : Tree 12 := .split 0 0x0 4 5 (117249782644779) box30129_14_gram179 box30129_14_gram188
theorem box30129_14_gram178_checked : box30129_14_gram178.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram178_run box30129_14_gram178_left_eq box30129_14_gram178_right_eq box30129_14_gram179_checked box30129_14_gram188_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
