module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_16_gram23_run : box27686_16_gram22_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram22_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram22_left

private def box27686_16_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram22_left 0 0 3 7 (-31821174685492) false).map Grid.toRows)
private def box27686_16_gram23_left : Option (Grid 12) := box27686_16_gram23_leftRows.map Grid.ofRows
private theorem box27686_16_gram23_left_eq : splitChild? row27686Orientation.signs box27686_16_gram22_left 0 0 3 7 (-31821174685492) false = box27686_16_gram23_left := by decide +kernel

private def box27686_16_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram22_left 0 0 3 7 (-31821174685492) true).map Grid.toRows)
private def box27686_16_gram23_right : Option (Grid 12) := box27686_16_gram23_rightRows.map Grid.ofRows
private theorem box27686_16_gram23_right_eq : splitChild? row27686Orientation.signs box27686_16_gram22_left 0 0 3 7 (-31821174685492) true = box27686_16_gram23_right := by decide +kernel

private theorem box27686_16_gram24_run : box27686_16_gram23_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram23_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram23_left

private def box27686_16_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram23_left 0 0 1 7 (-160753824860105) false).map Grid.toRows)
private def box27686_16_gram24_left : Option (Grid 12) := box27686_16_gram24_leftRows.map Grid.ofRows
private theorem box27686_16_gram24_left_eq : splitChild? row27686Orientation.signs box27686_16_gram23_left 0 0 1 7 (-160753824860105) false = box27686_16_gram24_left := by decide +kernel

private def box27686_16_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram23_left 0 0 1 7 (-160753824860105) true).map Grid.toRows)
private def box27686_16_gram24_right : Option (Grid 12) := box27686_16_gram24_rightRows.map Grid.ofRows
private theorem box27686_16_gram24_right_eq : splitChild? row27686Orientation.signs box27686_16_gram23_left 0 0 1 7 (-160753824860105) true = box27686_16_gram24_right := by decide +kernel

private def box27686_16_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram24_left.bind (run row27686Orientation.signs 8 0x43919541917454712170974075417041))).map Grid.toRows)
private def box27686_16_gram25_run0 : Option (Grid 12) := box27686_16_gram25_run0Rows.map Grid.ofRows
private theorem box27686_16_gram25_run0_eq : (box27686_16_gram24_left.bind (run row27686Orientation.signs 8 0x43919541917454712170974075417041)) = box27686_16_gram25_run0 := by decide +kernel

private theorem box27686_16_gram25_run : box27686_16_gram24_left.bind (run row27686Orientation.signs 8 0x43919541917454712170974075417041) = box27686_16_gram25_run0 :=
  box27686_16_gram25_run0_eq

private def box27686_16_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram25_run0 0 0 1 10 (68405297885429) false).map Grid.toRows)
private def box27686_16_gram25_left : Option (Grid 12) := box27686_16_gram25_leftRows.map Grid.ofRows
private theorem box27686_16_gram25_left_eq : splitChild? row27686Orientation.signs box27686_16_gram25_run0 0 0 1 10 (68405297885429) false = box27686_16_gram25_left := by decide +kernel

private def box27686_16_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram25_run0 0 0 1 10 (68405297885429) true).map Grid.toRows)
private def box27686_16_gram25_right : Option (Grid 12) := box27686_16_gram25_rightRows.map Grid.ofRows
private theorem box27686_16_gram25_right_eq : splitChild? row27686Orientation.signs box27686_16_gram25_run0 0 0 1 10 (68405297885429) true = box27686_16_gram25_right := by decide +kernel

private def box27686_16_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram25_left.bind (run row27686Orientation.signs 32 0x98739852873282a1a2517341923185214370927097409540321082a752a721a771a4957375a154a1a471a2714351a2515321702121a771a4a152a4715471a271a25152a721a7a152a271a251321021a792b671a4a174a471a25121a7a25150415021967052a721a771a4a174765275a1a4715471a271a25121a771a4a174a471a25121a771a4a17452a1a271a451a251))).map Grid.toRows)
private def box27686_16_gram26_run0 : Option (Grid 12) := box27686_16_gram26_run0Rows.map Grid.ofRows
private theorem box27686_16_gram26_run0_eq : (box27686_16_gram25_left.bind (run row27686Orientation.signs 32 0x98739852873282a1a2517341923185214370927097409540321082a752a721a771a4957375a154a1a471a2714351a2515321702121a771a4a152a4715471a271a25152a721a7a152a271a251321021a792b671a4a174a471a25121a7a25150415021967052a721a771a4a174765275a1a4715471a271a25121a771a4a174a471a25121a771a4a17452a1a271a451a251)) = box27686_16_gram26_run0 := by decide +kernel

private def box27686_16_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram26_run0.bind (run row27686Orientation.signs 32 0x98739852873282a1a2517341923185214370927097409540321082a752a721a771a4957375a154a1a471a2714351a2515321702121a771a4a152a4715471a271a25152a721a7a152a271a251321021a7))).map Grid.toRows)
private def box27686_16_gram26_run32 : Option (Grid 12) := box27686_16_gram26_run32Rows.map Grid.ofRows
private theorem box27686_16_gram26_run32_eq : (box27686_16_gram26_run0.bind (run row27686Orientation.signs 32 0x98739852873282a1a2517341923185214370927097409540321082a752a721a771a4957375a154a1a471a2714351a2515321702121a771a4a152a4715471a271a25152a721a7a152a271a251321021a7)) = box27686_16_gram26_run32 := by decide +kernel

private def box27686_16_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram26_run32.bind (run row27686Orientation.signs 8 0x98739852873282a1a251734192318521))).map Grid.toRows)
private def box27686_16_gram26_run64 : Option (Grid 12) := box27686_16_gram26_run64Rows.map Grid.ofRows
private theorem box27686_16_gram26_run64_eq : (box27686_16_gram26_run32.bind (run row27686Orientation.signs 8 0x98739852873282a1a251734192318521)) = box27686_16_gram26_run64 := by decide +kernel

private theorem box27686_16_gram26_run : box27686_16_gram25_left.bind (run row27686Orientation.signs 72 0x98739852873282a1a2517341923185214370927097409540321082a752a721a771a4957375a154a1a471a2714351a2515321702121a771a4a152a4715471a271a25152a721a7a152a271a251321021a792b671a4a174a471a25121a7a25150415021967052a721a771a4a174765275a1a4715471a271a25121a771a4a174a471a25121a771a4a17452a1a271a451a251) = box27686_16_gram26_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x98739852873282a1a2517341923185214370927097409540321082a752a721a771a4957375a154a1a471a2714351a2515321702121a771a4a152a4715471a271a25152a721a7a152a271a251321021a792b671a4a174a471a25121a7a25150415021967052a721a771a4a174765275a1a4715471a271a25121a771a4a174a471a25121a771a4a17452a1a271a451a251 box27686_16_gram26_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x98739852873282a1a2517341923185214370927097409540321082a752a721a771a4957375a154a1a471a2714351a2515321702121a771a4a152a4715471a271a25152a721a7a152a271a251321021a7 box27686_16_gram26_run32_eq (box27686_16_gram26_run64_eq))

def box27686_16_gram26 : Tree 12 := .close 72 0x98739852873282a1a2517341923185214370927097409540321082a752a721a771a4957375a154a1a471a2714351a2515321702121a771a4a152a4715471a271a25152a721a7a152a271a251321021a792b671a4a174a471a25121a7a25150415021967052a721a771a4a174765275a1a4715471a271a25121a771a4a174a471a25121a771a4a17452a1a271a451a251
private theorem box27686_16_gram26_checked : box27686_16_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram25_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram26_run (by decide +kernel)

private def box27686_16_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram25_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_16_gram27_run0 : Option (Grid 12) := box27686_16_gram27_run0Rows.map Grid.ofRows
private theorem box27686_16_gram27_run0_eq : (box27686_16_gram25_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_16_gram27_run0 := by decide +kernel

private theorem box27686_16_gram27_run : box27686_16_gram25_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_16_gram27_run0 :=
  box27686_16_gram27_run0_eq

private def box27686_16_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram27_run0 0 0 3 7 (-55696100988785) false).map Grid.toRows)
private def box27686_16_gram27_left : Option (Grid 12) := box27686_16_gram27_leftRows.map Grid.ofRows
private theorem box27686_16_gram27_left_eq : splitChild? row27686Orientation.signs box27686_16_gram27_run0 0 0 3 7 (-55696100988785) false = box27686_16_gram27_left := by decide +kernel

private def box27686_16_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram27_run0 0 0 3 7 (-55696100988785) true).map Grid.toRows)
private def box27686_16_gram27_right : Option (Grid 12) := box27686_16_gram27_rightRows.map Grid.ofRows
private theorem box27686_16_gram27_right_eq : splitChild? row27686Orientation.signs box27686_16_gram27_run0 0 0 3 7 (-55696100988785) true = box27686_16_gram27_right := by decide +kernel

private def box27686_16_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram27_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983143709173a47170319740713070317130))).map Grid.toRows)
private def box27686_16_gram28_run0 : Option (Grid 12) := box27686_16_gram28_run0Rows.map Grid.ofRows
private theorem box27686_16_gram28_run0_eq : (box27686_16_gram27_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983143709173a47170319740713070317130)) = box27686_16_gram28_run0 := by decide +kernel

private theorem box27686_16_gram28_run : box27686_16_gram27_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983143709173a47170319740713070317130) = box27686_16_gram28_run0 :=
  box27686_16_gram28_run0_eq

def box27686_16_gram28 : Tree 12 := .close 13 0x73a88793a3417341983143709173a47170319740713070317130
private theorem box27686_16_gram28_checked : box27686_16_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram27_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram28_run (by decide +kernel)

private def box27686_16_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram27_right.bind (run row27686Orientation.signs 17 0x8091a471974091409173907370314031974071309073437170317130703143707130))).map Grid.toRows)
private def box27686_16_gram29_run0 : Option (Grid 12) := box27686_16_gram29_run0Rows.map Grid.ofRows
private theorem box27686_16_gram29_run0_eq : (box27686_16_gram27_right.bind (run row27686Orientation.signs 17 0x8091a471974091409173907370314031974071309073437170317130703143707130)) = box27686_16_gram29_run0 := by decide +kernel

private theorem box27686_16_gram29_run : box27686_16_gram27_right.bind (run row27686Orientation.signs 17 0x8091a471974091409173907370314031974071309073437170317130703143707130) = box27686_16_gram29_run0 :=
  box27686_16_gram29_run0_eq

private def box27686_16_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram29_run0 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram29_left : Option (Grid 12) := box27686_16_gram29_leftRows.map Grid.ofRows
private theorem box27686_16_gram29_left_eq : splitChild? row27686Orientation.signs box27686_16_gram29_run0 0 0 1 10 (91492429629098) false = box27686_16_gram29_left := by decide +kernel

private def box27686_16_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram29_run0 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram29_right : Option (Grid 12) := box27686_16_gram29_rightRows.map Grid.ofRows
private theorem box27686_16_gram29_right_eq : splitChild? row27686Orientation.signs box27686_16_gram29_run0 0 0 1 10 (91492429629098) true = box27686_16_gram29_right := by decide +kernel

private def box27686_16_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram29_left.bind (run row27686Orientation.signs 17 0xa094a9839073a4719870713073a887a380a38793a083a341a041987087a3a471a341))).map Grid.toRows)
private def box27686_16_gram30_run0 : Option (Grid 12) := box27686_16_gram30_run0Rows.map Grid.ofRows
private theorem box27686_16_gram30_run0_eq : (box27686_16_gram29_left.bind (run row27686Orientation.signs 17 0xa094a9839073a4719870713073a887a380a38793a083a341a041987087a3a471a341)) = box27686_16_gram30_run0 := by decide +kernel

private theorem box27686_16_gram30_run : box27686_16_gram29_left.bind (run row27686Orientation.signs 17 0xa094a9839073a4719870713073a887a380a38793a083a341a041987087a3a471a341) = box27686_16_gram30_run0 :=
  box27686_16_gram30_run0_eq

def box27686_16_gram30 : Tree 12 := .close 17 0xa094a9839073a4719870713073a887a380a38793a083a341a041987087a3a471a341
private theorem box27686_16_gram30_checked : box27686_16_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram29_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram30_run (by decide +kernel)

private def box27686_16_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram29_right.bind (run row27686Orientation.signs 11 0xa097a094a983a970987087a380a3a083a341a041a471))).map Grid.toRows)
private def box27686_16_gram31_run0 : Option (Grid 12) := box27686_16_gram31_run0Rows.map Grid.ofRows
private theorem box27686_16_gram31_run0_eq : (box27686_16_gram29_right.bind (run row27686Orientation.signs 11 0xa097a094a983a970987087a380a3a083a341a041a471)) = box27686_16_gram31_run0 := by decide +kernel

private theorem box27686_16_gram31_run : box27686_16_gram29_right.bind (run row27686Orientation.signs 11 0xa097a094a983a970987087a380a3a083a341a041a471) = box27686_16_gram31_run0 :=
  box27686_16_gram31_run0_eq

def box27686_16_gram31 : Tree 12 := .close 11 0xa097a094a983a970987087a380a3a083a341a041a471
private theorem box27686_16_gram31_checked : box27686_16_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram29_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram31_run (by decide +kernel)

def box27686_16_gram29 : Tree 12 := .split 17 0x8091a471974091409173907370314031974071309073437170317130703143707130 1 10 (91492429629098) box27686_16_gram30 box27686_16_gram31
private theorem box27686_16_gram29_checked : box27686_16_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram27_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram29_run box27686_16_gram29_left_eq box27686_16_gram29_right_eq box27686_16_gram30_checked box27686_16_gram31_checked

def box27686_16_gram27 : Tree 12 := .split 1 0xa974 3 7 (-55696100988785) box27686_16_gram28 box27686_16_gram29
private theorem box27686_16_gram27_checked : box27686_16_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram25_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram27_run box27686_16_gram27_left_eq box27686_16_gram27_right_eq box27686_16_gram28_checked box27686_16_gram29_checked

def box27686_16_gram25 : Tree 12 := .split 8 0x43919541917454712170974075417041 1 10 (68405297885429) box27686_16_gram26 box27686_16_gram27
private theorem box27686_16_gram25_checked : box27686_16_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram24_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram25_run box27686_16_gram25_left_eq box27686_16_gram25_right_eq box27686_16_gram26_checked box27686_16_gram27_checked

private def box27686_16_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram24_right.bind (run row27686Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27686_16_gram32_run0 : Option (Grid 12) := box27686_16_gram32_run0Rows.map Grid.ofRows
private theorem box27686_16_gram32_run0_eq : (box27686_16_gram24_right.bind (run row27686Orientation.signs 1 0x5471)) = box27686_16_gram32_run0 := by decide +kernel

private theorem box27686_16_gram32_run : box27686_16_gram24_right.bind (run row27686Orientation.signs 1 0x5471) = box27686_16_gram32_run0 :=
  box27686_16_gram32_run0_eq

private def box27686_16_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram32_run0 0 0 1 10 (68405297885429) false).map Grid.toRows)
private def box27686_16_gram32_left : Option (Grid 12) := box27686_16_gram32_leftRows.map Grid.ofRows
private theorem box27686_16_gram32_left_eq : splitChild? row27686Orientation.signs box27686_16_gram32_run0 0 0 1 10 (68405297885429) false = box27686_16_gram32_left := by decide +kernel

private def box27686_16_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram32_run0 0 0 1 10 (68405297885429) true).map Grid.toRows)
private def box27686_16_gram32_right : Option (Grid 12) := box27686_16_gram32_rightRows.map Grid.ofRows
private theorem box27686_16_gram32_right_eq : splitChild? row27686Orientation.signs box27686_16_gram32_run0 0 0 1 10 (68405297885429) true = box27686_16_gram32_right := by decide +kernel

private def box27686_16_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram32_left.bind (run row27686Orientation.signs 2 0x75a154a1))).map Grid.toRows)
private def box27686_16_gram33_run0 : Option (Grid 12) := box27686_16_gram33_run0Rows.map Grid.ofRows
private theorem box27686_16_gram33_run0_eq : (box27686_16_gram32_left.bind (run row27686Orientation.signs 2 0x75a154a1)) = box27686_16_gram33_run0 := by decide +kernel

private theorem box27686_16_gram33_run : box27686_16_gram32_left.bind (run row27686Orientation.signs 2 0x75a154a1) = box27686_16_gram33_run0 :=
  box27686_16_gram33_run0_eq

private def box27686_16_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram33_run0 0 0 3 7 (-55696100988785) false).map Grid.toRows)
private def box27686_16_gram33_left : Option (Grid 12) := box27686_16_gram33_leftRows.map Grid.ofRows
private theorem box27686_16_gram33_left_eq : splitChild? row27686Orientation.signs box27686_16_gram33_run0 0 0 3 7 (-55696100988785) false = box27686_16_gram33_left := by decide +kernel

private def box27686_16_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram33_run0 0 0 3 7 (-55696100988785) true).map Grid.toRows)
private def box27686_16_gram33_right : Option (Grid 12) := box27686_16_gram33_rightRows.map Grid.ofRows
private theorem box27686_16_gram33_right_eq : splitChild? row27686Orientation.signs box27686_16_gram33_run0 0 0 3 7 (-55696100988785) true = box27686_16_gram33_right := by decide +kernel

private def box27686_16_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram33_left.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27686_16_gram34_run0 : Option (Grid 12) := box27686_16_gram34_run0Rows.map Grid.ofRows
private theorem box27686_16_gram34_run0_eq : (box27686_16_gram33_left.bind (run row27686Orientation.signs 1 0x4375)) = box27686_16_gram34_run0 := by decide +kernel

private theorem box27686_16_gram34_run : box27686_16_gram33_left.bind (run row27686Orientation.signs 1 0x4375) = box27686_16_gram34_run0 :=
  box27686_16_gram34_run0_eq

private def box27686_16_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram34_run0 0 0 1 7 (-137666693116436) false).map Grid.toRows)
private def box27686_16_gram34_left : Option (Grid 12) := box27686_16_gram34_leftRows.map Grid.ofRows
private theorem box27686_16_gram34_left_eq : splitChild? row27686Orientation.signs box27686_16_gram34_run0 0 0 1 7 (-137666693116436) false = box27686_16_gram34_left := by decide +kernel

private def box27686_16_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram34_run0 0 0 1 7 (-137666693116436) true).map Grid.toRows)
private def box27686_16_gram34_right : Option (Grid 12) := box27686_16_gram34_rightRows.map Grid.ofRows
private theorem box27686_16_gram34_right_eq : splitChild? row27686Orientation.signs box27686_16_gram34_run0 0 0 1 7 (-137666693116436) true = box27686_16_gram34_right := by decide +kernel

private def box27686_16_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram34_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_16_gram35_run0 : Option (Grid 12) := box27686_16_gram35_run0Rows.map Grid.ofRows
private theorem box27686_16_gram35_run0_eq : (box27686_16_gram34_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_16_gram35_run0 := by decide +kernel

private theorem box27686_16_gram35_run : box27686_16_gram34_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_16_gram35_run0 :=
  box27686_16_gram35_run0_eq

def box27686_16_gram35 : Tree 12 := .close 3 0x714343717341
private theorem box27686_16_gram35_checked : box27686_16_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram34_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram35_run (by decide +kernel)

private def box27686_16_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram34_right.bind (run row27686Orientation.signs 5 0x743143a7a471a3717341))).map Grid.toRows)
private def box27686_16_gram36_run0 : Option (Grid 12) := box27686_16_gram36_run0Rows.map Grid.ofRows
private theorem box27686_16_gram36_run0_eq : (box27686_16_gram34_right.bind (run row27686Orientation.signs 5 0x743143a7a471a3717341)) = box27686_16_gram36_run0 := by decide +kernel

private theorem box27686_16_gram36_run : box27686_16_gram34_right.bind (run row27686Orientation.signs 5 0x743143a7a471a3717341) = box27686_16_gram36_run0 :=
  box27686_16_gram36_run0_eq

def box27686_16_gram36 : Tree 12 := .close 5 0x743143a7a471a3717341
private theorem box27686_16_gram36_checked : box27686_16_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram34_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram36_run (by decide +kernel)

def box27686_16_gram34 : Tree 12 := .split 1 0x4375 1 7 (-137666693116436) box27686_16_gram35 box27686_16_gram36
private theorem box27686_16_gram34_checked : box27686_16_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram33_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram34_run box27686_16_gram34_left_eq box27686_16_gram34_right_eq box27686_16_gram35_checked box27686_16_gram36_checked

private theorem box27686_16_gram37_run : box27686_16_gram33_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram33_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram33_right

private def box27686_16_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram33_right 0 0 1 7 (-137666693116436) false).map Grid.toRows)
private def box27686_16_gram37_left : Option (Grid 12) := box27686_16_gram37_leftRows.map Grid.ofRows
private theorem box27686_16_gram37_left_eq : splitChild? row27686Orientation.signs box27686_16_gram33_right 0 0 1 7 (-137666693116436) false = box27686_16_gram37_left := by decide +kernel

private def box27686_16_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram33_right 0 0 1 7 (-137666693116436) true).map Grid.toRows)
private def box27686_16_gram37_right : Option (Grid 12) := box27686_16_gram37_rightRows.map Grid.ofRows
private theorem box27686_16_gram37_right_eq : splitChild? row27686Orientation.signs box27686_16_gram33_right 0 0 1 7 (-137666693116436) true = box27686_16_gram37_right := by decide +kernel

private def box27686_16_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram37_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_16_gram38_run0 : Option (Grid 12) := box27686_16_gram38_run0Rows.map Grid.ofRows
private theorem box27686_16_gram38_run0_eq : (box27686_16_gram37_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_16_gram38_run0 := by decide +kernel

private theorem box27686_16_gram38_run : box27686_16_gram37_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_16_gram38_run0 :=
  box27686_16_gram38_run0_eq

def box27686_16_gram38 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_16_gram38_checked : box27686_16_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram37_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram38_run (by decide +kernel)

private def box27686_16_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram37_right.bind (run row27686Orientation.signs 6 0x41737341437143a7a471a371))).map Grid.toRows)
private def box27686_16_gram39_run0 : Option (Grid 12) := box27686_16_gram39_run0Rows.map Grid.ofRows
private theorem box27686_16_gram39_run0_eq : (box27686_16_gram37_right.bind (run row27686Orientation.signs 6 0x41737341437143a7a471a371)) = box27686_16_gram39_run0 := by decide +kernel

private theorem box27686_16_gram39_run : box27686_16_gram37_right.bind (run row27686Orientation.signs 6 0x41737341437143a7a471a371) = box27686_16_gram39_run0 :=
  box27686_16_gram39_run0_eq

def box27686_16_gram39 : Tree 12 := .close 6 0x41737341437143a7a471a371
private theorem box27686_16_gram39_checked : box27686_16_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram37_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram39_run (by decide +kernel)

def box27686_16_gram37 : Tree 12 := .split 0 0x0 1 7 (-137666693116436) box27686_16_gram38 box27686_16_gram39
private theorem box27686_16_gram37_checked : box27686_16_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram33_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram37_run box27686_16_gram37_left_eq box27686_16_gram37_right_eq box27686_16_gram38_checked box27686_16_gram39_checked

def box27686_16_gram33 : Tree 12 := .split 2 0x75a154a1 3 7 (-55696100988785) box27686_16_gram34 box27686_16_gram37
private theorem box27686_16_gram33_checked : box27686_16_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram32_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram33_run box27686_16_gram33_left_eq box27686_16_gram33_right_eq box27686_16_gram34_checked box27686_16_gram37_checked

private theorem box27686_16_gram40_run : box27686_16_gram32_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram32_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram32_right

private def box27686_16_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram32_right 0 0 3 7 (-55696100988785) false).map Grid.toRows)
private def box27686_16_gram40_left : Option (Grid 12) := box27686_16_gram40_leftRows.map Grid.ofRows
private theorem box27686_16_gram40_left_eq : splitChild? row27686Orientation.signs box27686_16_gram32_right 0 0 3 7 (-55696100988785) false = box27686_16_gram40_left := by decide +kernel

private def box27686_16_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram32_right 0 0 3 7 (-55696100988785) true).map Grid.toRows)
private def box27686_16_gram40_right : Option (Grid 12) := box27686_16_gram40_rightRows.map Grid.ofRows
private theorem box27686_16_gram40_right_eq : splitChild? row27686Orientation.signs box27686_16_gram32_right 0 0 3 7 (-55696100988785) true = box27686_16_gram40_right := by decide +kernel

private theorem box27686_16_gram41_run : box27686_16_gram40_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram40_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram40_left

private def box27686_16_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram40_left 0 0 1 7 (-137666693116436) false).map Grid.toRows)
private def box27686_16_gram41_left : Option (Grid 12) := box27686_16_gram41_leftRows.map Grid.ofRows
private theorem box27686_16_gram41_left_eq : splitChild? row27686Orientation.signs box27686_16_gram40_left 0 0 1 7 (-137666693116436) false = box27686_16_gram41_left := by decide +kernel

private def box27686_16_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram40_left 0 0 1 7 (-137666693116436) true).map Grid.toRows)
private def box27686_16_gram41_right : Option (Grid 12) := box27686_16_gram41_rightRows.map Grid.ofRows
private theorem box27686_16_gram41_right_eq : splitChild? row27686Orientation.signs box27686_16_gram40_left 0 0 1 7 (-137666693116436) true = box27686_16_gram41_right := by decide +kernel

private def box27686_16_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram41_left.bind (run row27686Orientation.signs 4 0x7143437143a7a471))).map Grid.toRows)
private def box27686_16_gram42_run0 : Option (Grid 12) := box27686_16_gram42_run0Rows.map Grid.ofRows
private theorem box27686_16_gram42_run0_eq : (box27686_16_gram41_left.bind (run row27686Orientation.signs 4 0x7143437143a7a471)) = box27686_16_gram42_run0 := by decide +kernel

private theorem box27686_16_gram42_run : box27686_16_gram41_left.bind (run row27686Orientation.signs 4 0x7143437143a7a471) = box27686_16_gram42_run0 :=
  box27686_16_gram42_run0_eq

def box27686_16_gram42 : Tree 12 := .close 4 0x7143437143a7a471
private theorem box27686_16_gram42_checked : box27686_16_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram41_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram42_run (by decide +kernel)

private def box27686_16_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram41_right.bind (run row27686Orientation.signs 5 0x7431437575a154a1a471))).map Grid.toRows)
private def box27686_16_gram43_run0 : Option (Grid 12) := box27686_16_gram43_run0Rows.map Grid.ofRows
private theorem box27686_16_gram43_run0_eq : (box27686_16_gram41_right.bind (run row27686Orientation.signs 5 0x7431437575a154a1a471)) = box27686_16_gram43_run0 := by decide +kernel

private theorem box27686_16_gram43_run : box27686_16_gram41_right.bind (run row27686Orientation.signs 5 0x7431437575a154a1a471) = box27686_16_gram43_run0 :=
  box27686_16_gram43_run0_eq

def box27686_16_gram43 : Tree 12 := .close 5 0x7431437575a154a1a471
private theorem box27686_16_gram43_checked : box27686_16_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram41_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram43_run (by decide +kernel)

def box27686_16_gram41 : Tree 12 := .split 0 0x0 1 7 (-137666693116436) box27686_16_gram42 box27686_16_gram43
private theorem box27686_16_gram41_checked : box27686_16_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram40_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram41_run box27686_16_gram41_left_eq box27686_16_gram41_right_eq box27686_16_gram42_checked box27686_16_gram43_checked

private theorem box27686_16_gram44_run : box27686_16_gram40_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram40_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram40_right

private def box27686_16_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram40_right 0 0 1 7 (-137666693116436) false).map Grid.toRows)
private def box27686_16_gram44_left : Option (Grid 12) := box27686_16_gram44_leftRows.map Grid.ofRows
private theorem box27686_16_gram44_left_eq : splitChild? row27686Orientation.signs box27686_16_gram40_right 0 0 1 7 (-137666693116436) false = box27686_16_gram44_left := by decide +kernel

private def box27686_16_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram40_right 0 0 1 7 (-137666693116436) true).map Grid.toRows)
private def box27686_16_gram44_right : Option (Grid 12) := box27686_16_gram44_rightRows.map Grid.ofRows
private theorem box27686_16_gram44_right_eq : splitChild? row27686Orientation.signs box27686_16_gram40_right 0 0 1 7 (-137666693116436) true = box27686_16_gram44_right := by decide +kernel

private def box27686_16_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram44_left.bind (run row27686Orientation.signs 12 0x73a88793a3419831917343714351974054a1a47197417031))).map Grid.toRows)
private def box27686_16_gram45_run0 : Option (Grid 12) := box27686_16_gram45_run0Rows.map Grid.ofRows
private theorem box27686_16_gram45_run0_eq : (box27686_16_gram44_left.bind (run row27686Orientation.signs 12 0x73a88793a3419831917343714351974054a1a47197417031)) = box27686_16_gram45_run0 := by decide +kernel

private theorem box27686_16_gram45_run : box27686_16_gram44_left.bind (run row27686Orientation.signs 12 0x73a88793a3419831917343714351974054a1a47197417031) = box27686_16_gram45_run0 :=
  box27686_16_gram45_run0_eq

def box27686_16_gram45 : Tree 12 := .close 12 0x73a88793a3419831917343714351974054a1a47197417031
private theorem box27686_16_gram45_checked : box27686_16_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram44_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram45_run (by decide +kernel)

private def box27686_16_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram44_right.bind (run row27686Orientation.signs 7 0x417373414371437575a154a1a471))).map Grid.toRows)
private def box27686_16_gram46_run0 : Option (Grid 12) := box27686_16_gram46_run0Rows.map Grid.ofRows
private theorem box27686_16_gram46_run0_eq : (box27686_16_gram44_right.bind (run row27686Orientation.signs 7 0x417373414371437575a154a1a471)) = box27686_16_gram46_run0 := by decide +kernel

private theorem box27686_16_gram46_run : box27686_16_gram44_right.bind (run row27686Orientation.signs 7 0x417373414371437575a154a1a471) = box27686_16_gram46_run0 :=
  box27686_16_gram46_run0_eq

def box27686_16_gram46 : Tree 12 := .close 7 0x417373414371437575a154a1a471
private theorem box27686_16_gram46_checked : box27686_16_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram44_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram46_run (by decide +kernel)

def box27686_16_gram44 : Tree 12 := .split 0 0x0 1 7 (-137666693116436) box27686_16_gram45 box27686_16_gram46
private theorem box27686_16_gram44_checked : box27686_16_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram40_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram44_run box27686_16_gram44_left_eq box27686_16_gram44_right_eq box27686_16_gram45_checked box27686_16_gram46_checked

def box27686_16_gram40 : Tree 12 := .split 0 0x0 3 7 (-55696100988785) box27686_16_gram41 box27686_16_gram44
private theorem box27686_16_gram40_checked : box27686_16_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram32_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram40_run box27686_16_gram40_left_eq box27686_16_gram40_right_eq box27686_16_gram41_checked box27686_16_gram44_checked

def box27686_16_gram32 : Tree 12 := .split 1 0x5471 1 10 (68405297885429) box27686_16_gram33 box27686_16_gram40
private theorem box27686_16_gram32_checked : box27686_16_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram24_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram32_run box27686_16_gram32_left_eq box27686_16_gram32_right_eq box27686_16_gram33_checked box27686_16_gram40_checked

def box27686_16_gram24 : Tree 12 := .split 0 0x0 1 7 (-160753824860105) box27686_16_gram25 box27686_16_gram32
private theorem box27686_16_gram24_checked : box27686_16_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram23_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram24_run box27686_16_gram24_left_eq box27686_16_gram24_right_eq box27686_16_gram25_checked box27686_16_gram32_checked

private theorem box27686_16_gram47_run : box27686_16_gram23_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram23_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram23_right

private def box27686_16_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram23_right 0 0 1 7 (-160753824860105) false).map Grid.toRows)
private def box27686_16_gram47_left : Option (Grid 12) := box27686_16_gram47_leftRows.map Grid.ofRows
private theorem box27686_16_gram47_left_eq : splitChild? row27686Orientation.signs box27686_16_gram23_right 0 0 1 7 (-160753824860105) false = box27686_16_gram47_left := by decide +kernel

private def box27686_16_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram23_right 0 0 1 7 (-160753824860105) true).map Grid.toRows)
private def box27686_16_gram47_right : Option (Grid 12) := box27686_16_gram47_rightRows.map Grid.ofRows
private theorem box27686_16_gram47_right_eq : splitChild? row27686Orientation.signs box27686_16_gram23_right 0 0 1 7 (-160753824860105) true = box27686_16_gram47_right := by decide +kernel

private def box27686_16_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram47_left.bind (run row27686Orientation.signs 31 0x907370317321974071302130321070317321713021303210703173217130213032107031732160217130213061203210907397402130321021a732717041))).map Grid.toRows)
private def box27686_16_gram48_run0 : Option (Grid 12) := box27686_16_gram48_run0Rows.map Grid.ofRows
private theorem box27686_16_gram48_run0_eq : (box27686_16_gram47_left.bind (run row27686Orientation.signs 31 0x907370317321974071302130321070317321713021303210703173217130213032107031732160217130213061203210907397402130321021a732717041)) = box27686_16_gram48_run0 := by decide +kernel

private theorem box27686_16_gram48_run : box27686_16_gram47_left.bind (run row27686Orientation.signs 31 0x907370317321974071302130321070317321713021303210703173217130213032107031732160217130213061203210907397402130321021a732717041) = box27686_16_gram48_run0 :=
  box27686_16_gram48_run0_eq

private def box27686_16_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram48_run0 0 0 1 10 (68901390136551) false).map Grid.toRows)
private def box27686_16_gram48_left : Option (Grid 12) := box27686_16_gram48_leftRows.map Grid.ofRows
private theorem box27686_16_gram48_left_eq : splitChild? row27686Orientation.signs box27686_16_gram48_run0 0 0 1 10 (68901390136551) false = box27686_16_gram48_left := by decide +kernel

private def box27686_16_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram48_run0 0 0 1 10 (68901390136551) true).map Grid.toRows)
private def box27686_16_gram48_right : Option (Grid 12) := box27686_16_gram48_rightRows.map Grid.ofRows
private theorem box27686_16_gram48_right_eq : splitChild? row27686Orientation.signs box27686_16_gram48_run0 0 0 1 10 (68901390136551) true = box27686_16_gram48_right := by decide +kernel

private def box27686_16_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram48_left.bind (run row27686Orientation.signs 30 0x21a882a721a7879398638263635286a1a271a251a621732163206120321052a721a761a5967360737653a6526352a15275a152a1a271a25197406320))).map Grid.toRows)
private def box27686_16_gram49_run0 : Option (Grid 12) := box27686_16_gram49_run0Rows.map Grid.ofRows
private theorem box27686_16_gram49_run0_eq : (box27686_16_gram48_left.bind (run row27686Orientation.signs 30 0x21a882a721a7879398638263635286a1a271a251a621732163206120321052a721a761a5967360737653a6526352a15275a152a1a271a25197406320)) = box27686_16_gram49_run0 := by decide +kernel

private theorem box27686_16_gram49_run : box27686_16_gram48_left.bind (run row27686Orientation.signs 30 0x21a882a721a7879398638263635286a1a271a251a621732163206120321052a721a761a5967360737653a6526352a15275a152a1a271a25197406320) = box27686_16_gram49_run0 :=
  box27686_16_gram49_run0_eq

def box27686_16_gram49 : Tree 12 := .close 30 0x21a882a721a7879398638263635286a1a271a251a621732163206120321052a721a761a5967360737653a6526352a15275a152a1a271a25197406320
private theorem box27686_16_gram49_checked : box27686_16_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram48_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram49_run (by decide +kernel)

private def box27686_16_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram48_right.bind (run row27686Orientation.signs 5 0xa041a974a47143709740))).map Grid.toRows)
private def box27686_16_gram50_run0 : Option (Grid 12) := box27686_16_gram50_run0Rows.map Grid.ofRows
private theorem box27686_16_gram50_run0_eq : (box27686_16_gram48_right.bind (run row27686Orientation.signs 5 0xa041a974a47143709740)) = box27686_16_gram50_run0 := by decide +kernel

private theorem box27686_16_gram50_run : box27686_16_gram48_right.bind (run row27686Orientation.signs 5 0xa041a974a47143709740) = box27686_16_gram50_run0 :=
  box27686_16_gram50_run0_eq

private def box27686_16_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram50_run0 0 0 1 10 (91740475754659) false).map Grid.toRows)
private def box27686_16_gram50_left : Option (Grid 12) := box27686_16_gram50_leftRows.map Grid.ofRows
private theorem box27686_16_gram50_left_eq : splitChild? row27686Orientation.signs box27686_16_gram50_run0 0 0 1 10 (91740475754659) false = box27686_16_gram50_left := by decide +kernel

private def box27686_16_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram50_run0 0 0 1 10 (91740475754659) true).map Grid.toRows)
private def box27686_16_gram50_right : Option (Grid 12) := box27686_16_gram50_rightRows.map Grid.ofRows
private theorem box27686_16_gram50_right_eq : splitChild? row27686Orientation.signs box27686_16_gram50_run0 0 0 1 10 (91740475754659) true = box27686_16_gram50_right := by decide +kernel

private def box27686_16_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram50_left.bind (run row27686Orientation.signs 25 0xa094a9839073a471a3417031a490a97098704370713073a8a09487a380a38793a983a341a041987087a380a3a471a071a341))).map Grid.toRows)
private def box27686_16_gram51_run0 : Option (Grid 12) := box27686_16_gram51_run0Rows.map Grid.ofRows
private theorem box27686_16_gram51_run0_eq : (box27686_16_gram50_left.bind (run row27686Orientation.signs 25 0xa094a9839073a471a3417031a490a97098704370713073a8a09487a380a38793a983a341a041987087a380a3a471a071a341)) = box27686_16_gram51_run0 := by decide +kernel

private theorem box27686_16_gram51_run : box27686_16_gram50_left.bind (run row27686Orientation.signs 25 0xa094a9839073a471a3417031a490a97098704370713073a8a09487a380a38793a983a341a041987087a380a3a471a071a341) = box27686_16_gram51_run0 :=
  box27686_16_gram51_run0_eq

def box27686_16_gram51 : Tree 12 := .close 25 0xa094a9839073a471a3417031a490a97098704370713073a8a09487a380a38793a983a341a041987087a380a3a471a071a341
private theorem box27686_16_gram51_checked : box27686_16_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram50_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram51_run (by decide +kernel)

private def box27686_16_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram50_right.bind (run row27686Orientation.signs 4 0xa051504154a1a471))).map Grid.toRows)
private def box27686_16_gram52_run0 : Option (Grid 12) := box27686_16_gram52_run0Rows.map Grid.ofRows
private theorem box27686_16_gram52_run0_eq : (box27686_16_gram50_right.bind (run row27686Orientation.signs 4 0xa051504154a1a471)) = box27686_16_gram52_run0 := by decide +kernel

private theorem box27686_16_gram52_run : box27686_16_gram50_right.bind (run row27686Orientation.signs 4 0xa051504154a1a471) = box27686_16_gram52_run0 :=
  box27686_16_gram52_run0_eq

private def box27686_16_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram52_run0 0 0 3 7 (-11947558226706) false).map Grid.toRows)
private def box27686_16_gram52_left : Option (Grid 12) := box27686_16_gram52_leftRows.map Grid.ofRows
private theorem box27686_16_gram52_left_eq : splitChild? row27686Orientation.signs box27686_16_gram52_run0 0 0 3 7 (-11947558226706) false = box27686_16_gram52_left := by decide +kernel

private def box27686_16_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram52_run0 0 0 3 7 (-11947558226706) true).map Grid.toRows)
private def box27686_16_gram52_right : Option (Grid 12) := box27686_16_gram52_rightRows.map Grid.ofRows
private theorem box27686_16_gram52_right_eq : splitChild? row27686Orientation.signs box27686_16_gram52_run0 0 0 3 7 (-11947558226706) true = box27686_16_gram52_right := by decide +kernel

private def box27686_16_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram52_left.bind (run row27686Orientation.signs 16 0xa097a094a9839073403198704370974087a380a3a471a341a041703143707130))).map Grid.toRows)
private def box27686_16_gram53_run0 : Option (Grid 12) := box27686_16_gram53_run0Rows.map Grid.ofRows
private theorem box27686_16_gram53_run0_eq : (box27686_16_gram52_left.bind (run row27686Orientation.signs 16 0xa097a094a9839073403198704370974087a380a3a471a341a041703143707130)) = box27686_16_gram53_run0 := by decide +kernel

private theorem box27686_16_gram53_run : box27686_16_gram52_left.bind (run row27686Orientation.signs 16 0xa097a094a9839073403198704370974087a380a3a471a341a041703143707130) = box27686_16_gram53_run0 :=
  box27686_16_gram53_run0_eq

def box27686_16_gram53 : Tree 12 := .close 16 0xa097a094a9839073403198704370974087a380a3a471a341a041703143707130
private theorem box27686_16_gram53_checked : box27686_16_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram52_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram53_run (by decide +kernel)

private def box27686_16_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram52_right.bind (run row27686Orientation.signs 17 0xa983a372a271a9709870974071302130321087a380a32173a07390733271a3417031))).map Grid.toRows)
private def box27686_16_gram54_run0 : Option (Grid 12) := box27686_16_gram54_run0Rows.map Grid.ofRows
private theorem box27686_16_gram54_run0_eq : (box27686_16_gram52_right.bind (run row27686Orientation.signs 17 0xa983a372a271a9709870974071302130321087a380a32173a07390733271a3417031)) = box27686_16_gram54_run0 := by decide +kernel

private theorem box27686_16_gram54_run : box27686_16_gram52_right.bind (run row27686Orientation.signs 17 0xa983a372a271a9709870974071302130321087a380a32173a07390733271a3417031) = box27686_16_gram54_run0 :=
  box27686_16_gram54_run0_eq

def box27686_16_gram54 : Tree 12 := .close 17 0xa983a372a271a9709870974071302130321087a380a32173a07390733271a3417031
private theorem box27686_16_gram54_checked : box27686_16_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram52_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram54_run (by decide +kernel)

def box27686_16_gram52 : Tree 12 := .split 4 0xa051504154a1a471 3 7 (-11947558226706) box27686_16_gram53 box27686_16_gram54
private theorem box27686_16_gram52_checked : box27686_16_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram50_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram52_run box27686_16_gram52_left_eq box27686_16_gram52_right_eq box27686_16_gram53_checked box27686_16_gram54_checked

def box27686_16_gram50 : Tree 12 := .split 5 0xa041a974a47143709740 1 10 (91740475754659) box27686_16_gram51 box27686_16_gram52
private theorem box27686_16_gram50_checked : box27686_16_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram48_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram50_run box27686_16_gram50_left_eq box27686_16_gram50_right_eq box27686_16_gram51_checked box27686_16_gram52_checked

def box27686_16_gram48 : Tree 12 := .split 31 0x907370317321974071302130321070317321713021303210703173217130213032107031732160217130213061203210907397402130321021a732717041 1 10 (68901390136551) box27686_16_gram49 box27686_16_gram50
private theorem box27686_16_gram48_checked : box27686_16_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram47_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram48_run box27686_16_gram48_left_eq box27686_16_gram48_right_eq box27686_16_gram49_checked box27686_16_gram50_checked

private theorem box27686_16_gram55_run : box27686_16_gram47_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram47_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram47_right

private def box27686_16_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram47_right 0 0 1 10 (68405297885429) false).map Grid.toRows)
private def box27686_16_gram55_left : Option (Grid 12) := box27686_16_gram55_leftRows.map Grid.ofRows
private theorem box27686_16_gram55_left_eq : splitChild? row27686Orientation.signs box27686_16_gram47_right 0 0 1 10 (68405297885429) false = box27686_16_gram55_left := by decide +kernel

private def box27686_16_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram47_right 0 0 1 10 (68405297885429) true).map Grid.toRows)
private def box27686_16_gram55_right : Option (Grid 12) := box27686_16_gram55_rightRows.map Grid.ofRows
private theorem box27686_16_gram55_right_eq : splitChild? row27686Orientation.signs box27686_16_gram47_right 0 0 1 10 (68405297885429) true = box27686_16_gram55_right := by decide +kernel

private def box27686_16_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram55_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_16_gram56_run0 : Option (Grid 12) := box27686_16_gram56_run0Rows.map Grid.ofRows
private theorem box27686_16_gram56_run0_eq : (box27686_16_gram55_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_16_gram56_run0 := by decide +kernel

private theorem box27686_16_gram56_run : box27686_16_gram55_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_16_gram56_run0 :=
  box27686_16_gram56_run0_eq

private def box27686_16_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram56_run0 0 0 3 7 (-7946248382199) false).map Grid.toRows)
private def box27686_16_gram56_left : Option (Grid 12) := box27686_16_gram56_leftRows.map Grid.ofRows
private theorem box27686_16_gram56_left_eq : splitChild? row27686Orientation.signs box27686_16_gram56_run0 0 0 3 7 (-7946248382199) false = box27686_16_gram56_left := by decide +kernel

private def box27686_16_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram56_run0 0 0 3 7 (-7946248382199) true).map Grid.toRows)
private def box27686_16_gram56_right : Option (Grid 12) := box27686_16_gram56_rightRows.map Grid.ofRows
private theorem box27686_16_gram56_right_eq : splitChild? row27686Orientation.signs box27686_16_gram56_run0 0 0 3 7 (-7946248382199) true = box27686_16_gram56_right := by decide +kernel

private theorem box27686_16_gram57_run : box27686_16_gram56_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram56_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram56_left

private def box27686_16_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram56_left 0 0 1 7 (-137666693116436) false).map Grid.toRows)
private def box27686_16_gram57_left : Option (Grid 12) := box27686_16_gram57_leftRows.map Grid.ofRows
private theorem box27686_16_gram57_left_eq : splitChild? row27686Orientation.signs box27686_16_gram56_left 0 0 1 7 (-137666693116436) false = box27686_16_gram57_left := by decide +kernel

private def box27686_16_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram56_left 0 0 1 7 (-137666693116436) true).map Grid.toRows)
private def box27686_16_gram57_right : Option (Grid 12) := box27686_16_gram57_rightRows.map Grid.ofRows
private theorem box27686_16_gram57_right_eq : splitChild? row27686Orientation.signs box27686_16_gram56_left 0 0 1 7 (-137666693116436) true = box27686_16_gram57_right := by decide +kernel

private def box27686_16_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram57_left.bind (run row27686Orientation.signs 15 0x8793983191739740403143714370a974907343519740a471547197417031))).map Grid.toRows)
private def box27686_16_gram58_run0 : Option (Grid 12) := box27686_16_gram58_run0Rows.map Grid.ofRows
private theorem box27686_16_gram58_run0_eq : (box27686_16_gram57_left.bind (run row27686Orientation.signs 15 0x8793983191739740403143714370a974907343519740a471547197417031)) = box27686_16_gram58_run0 := by decide +kernel

private theorem box27686_16_gram58_run : box27686_16_gram57_left.bind (run row27686Orientation.signs 15 0x8793983191739740403143714370a974907343519740a471547197417031) = box27686_16_gram58_run0 :=
  box27686_16_gram58_run0_eq

private def box27686_16_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram58_run0 0 0 1 10 (45318166141760) false).map Grid.toRows)
private def box27686_16_gram58_left : Option (Grid 12) := box27686_16_gram58_leftRows.map Grid.ofRows
private theorem box27686_16_gram58_left_eq : splitChild? row27686Orientation.signs box27686_16_gram58_run0 0 0 1 10 (45318166141760) false = box27686_16_gram58_left := by decide +kernel

private def box27686_16_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram58_run0 0 0 1 10 (45318166141760) true).map Grid.toRows)
private def box27686_16_gram58_right : Option (Grid 12) := box27686_16_gram58_rightRows.map Grid.ofRows
private theorem box27686_16_gram58_right_eq : splitChild? row27686Orientation.signs box27686_16_gram58_run0 0 0 1 10 (45318166141760) true = box27686_16_gram58_right := by decide +kernel

private def box27686_16_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram58_left.bind (run row27686Orientation.signs 6 0x73a88793a34173a8a471a341))).map Grid.toRows)
private def box27686_16_gram59_run0 : Option (Grid 12) := box27686_16_gram59_run0Rows.map Grid.ofRows
private theorem box27686_16_gram59_run0_eq : (box27686_16_gram58_left.bind (run row27686Orientation.signs 6 0x73a88793a34173a8a471a341)) = box27686_16_gram59_run0 := by decide +kernel

private theorem box27686_16_gram59_run : box27686_16_gram58_left.bind (run row27686Orientation.signs 6 0x73a88793a34173a8a471a341) = box27686_16_gram59_run0 :=
  box27686_16_gram59_run0_eq

def box27686_16_gram59 : Tree 12 := .close 6 0x73a88793a34173a8a471a341
private theorem box27686_16_gram59_checked : box27686_16_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram58_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram59_run (by decide +kernel)

private def box27686_16_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram58_right.bind (run row27686Orientation.signs 8 0x73a88793a341983191a4a983a471a341))).map Grid.toRows)
private def box27686_16_gram60_run0 : Option (Grid 12) := box27686_16_gram60_run0Rows.map Grid.ofRows
private theorem box27686_16_gram60_run0_eq : (box27686_16_gram58_right.bind (run row27686Orientation.signs 8 0x73a88793a341983191a4a983a471a341)) = box27686_16_gram60_run0 := by decide +kernel

private theorem box27686_16_gram60_run : box27686_16_gram58_right.bind (run row27686Orientation.signs 8 0x73a88793a341983191a4a983a471a341) = box27686_16_gram60_run0 :=
  box27686_16_gram60_run0_eq

def box27686_16_gram60 : Tree 12 := .close 8 0x73a88793a341983191a4a983a471a341
private theorem box27686_16_gram60_checked : box27686_16_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram58_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram60_run (by decide +kernel)

def box27686_16_gram58 : Tree 12 := .split 15 0x8793983191739740403143714370a974907343519740a471547197417031 1 10 (45318166141760) box27686_16_gram59 box27686_16_gram60
private theorem box27686_16_gram58_checked : box27686_16_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram57_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram58_run box27686_16_gram58_left_eq box27686_16_gram58_right_eq box27686_16_gram59_checked box27686_16_gram60_checked

private def box27686_16_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram57_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_16_gram61_run0 : Option (Grid 12) := box27686_16_gram61_run0Rows.map Grid.ofRows
private theorem box27686_16_gram61_run0_eq : (box27686_16_gram57_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_16_gram61_run0 := by decide +kernel

private theorem box27686_16_gram61_run : box27686_16_gram57_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_16_gram61_run0 :=
  box27686_16_gram61_run0_eq

private def box27686_16_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram61_run0 0 0 1 10 (45318166141760) false).map Grid.toRows)
private def box27686_16_gram61_left : Option (Grid 12) := box27686_16_gram61_leftRows.map Grid.ofRows
private theorem box27686_16_gram61_left_eq : splitChild? row27686Orientation.signs box27686_16_gram61_run0 0 0 1 10 (45318166141760) false = box27686_16_gram61_left := by decide +kernel

private def box27686_16_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram61_run0 0 0 1 10 (45318166141760) true).map Grid.toRows)
private def box27686_16_gram61_right : Option (Grid 12) := box27686_16_gram61_rightRows.map Grid.ofRows
private theorem box27686_16_gram61_right_eq : splitChild? row27686Orientation.signs box27686_16_gram61_run0 0 0 1 10 (45318166141760) true = box27686_16_gram61_right := by decide +kernel

private def box27686_16_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram61_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471))).map Grid.toRows)
private def box27686_16_gram62_run0 : Option (Grid 12) := box27686_16_gram62_run0Rows.map Grid.ofRows
private theorem box27686_16_gram62_run0_eq : (box27686_16_gram61_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471)) = box27686_16_gram62_run0 := by decide +kernel

private theorem box27686_16_gram62_run : box27686_16_gram61_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471) = box27686_16_gram62_run0 :=
  box27686_16_gram62_run0_eq

def box27686_16_gram62 : Tree 12 := .close 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471
private theorem box27686_16_gram62_checked : box27686_16_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram61_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram62_run (by decide +kernel)

private def box27686_16_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram61_right.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471))).map Grid.toRows)
private def box27686_16_gram63_run0 : Option (Grid 12) := box27686_16_gram63_run0Rows.map Grid.ofRows
private theorem box27686_16_gram63_run0_eq : (box27686_16_gram61_right.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471)) = box27686_16_gram63_run0 := by decide +kernel

private theorem box27686_16_gram63_run : box27686_16_gram61_right.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471) = box27686_16_gram63_run0 :=
  box27686_16_gram63_run0_eq

def box27686_16_gram63 : Tree 12 := .close 14 0x90839873807387a1974087a39741a34140314371437575a154a1a471
private theorem box27686_16_gram63_checked : box27686_16_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram61_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram63_run (by decide +kernel)

def box27686_16_gram61 : Tree 12 := .split 1 0x7031 1 10 (45318166141760) box27686_16_gram62 box27686_16_gram63
private theorem box27686_16_gram61_checked : box27686_16_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram57_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram61_run box27686_16_gram61_left_eq box27686_16_gram61_right_eq box27686_16_gram62_checked box27686_16_gram63_checked

def box27686_16_gram57 : Tree 12 := .split 0 0x0 1 7 (-137666693116436) box27686_16_gram58 box27686_16_gram61
private theorem box27686_16_gram57_checked : box27686_16_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram56_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram57_run box27686_16_gram57_left_eq box27686_16_gram57_right_eq box27686_16_gram58_checked box27686_16_gram61_checked

private def box27686_16_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram56_right.bind (run row27686Orientation.signs 2 0x91737653))).map Grid.toRows)
private def box27686_16_gram64_run0 : Option (Grid 12) := box27686_16_gram64_run0Rows.map Grid.ofRows
private theorem box27686_16_gram64_run0_eq : (box27686_16_gram56_right.bind (run row27686Orientation.signs 2 0x91737653)) = box27686_16_gram64_run0 := by decide +kernel

private theorem box27686_16_gram64_run : box27686_16_gram56_right.bind (run row27686Orientation.signs 2 0x91737653) = box27686_16_gram64_run0 :=
  box27686_16_gram64_run0_eq

private def box27686_16_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram64_run0 0 0 1 7 (-137666693116436) false).map Grid.toRows)
private def box27686_16_gram64_left : Option (Grid 12) := box27686_16_gram64_leftRows.map Grid.ofRows
private theorem box27686_16_gram64_left_eq : splitChild? row27686Orientation.signs box27686_16_gram64_run0 0 0 1 7 (-137666693116436) false = box27686_16_gram64_left := by decide +kernel

private def box27686_16_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram64_run0 0 0 1 7 (-137666693116436) true).map Grid.toRows)
private def box27686_16_gram64_right : Option (Grid 12) := box27686_16_gram64_rightRows.map Grid.ofRows
private theorem box27686_16_gram64_right_eq : splitChild? row27686Orientation.signs box27686_16_gram64_run0 0 0 1 7 (-137666693116436) true = box27686_16_gram64_right := by decide +kernel

private def box27686_16_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram64_left.bind (run row27686Orientation.signs 30 0x91736173756363977653637296706370907376536372607263709740907376534371954143709740632032102173607275a1a4715471327197417031))).map Grid.toRows)
private def box27686_16_gram65_run0 : Option (Grid 12) := box27686_16_gram65_run0Rows.map Grid.ofRows
private theorem box27686_16_gram65_run0_eq : (box27686_16_gram64_left.bind (run row27686Orientation.signs 30 0x91736173756363977653637296706370907376536372607263709740907376534371954143709740632032102173607275a1a4715471327197417031)) = box27686_16_gram65_run0 := by decide +kernel

private theorem box27686_16_gram65_run : box27686_16_gram64_left.bind (run row27686Orientation.signs 30 0x91736173756363977653637296706370907376536372607263709740907376534371954143709740632032102173607275a1a4715471327197417031) = box27686_16_gram65_run0 :=
  box27686_16_gram65_run0_eq

private def box27686_16_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram65_run0 0 0 1 10 (45318166141760) false).map Grid.toRows)
private def box27686_16_gram65_left : Option (Grid 12) := box27686_16_gram65_leftRows.map Grid.ofRows
private theorem box27686_16_gram65_left_eq : splitChild? row27686Orientation.signs box27686_16_gram65_run0 0 0 1 10 (45318166141760) false = box27686_16_gram65_left := by decide +kernel

private def box27686_16_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram65_run0 0 0 1 10 (45318166141760) true).map Grid.toRows)
private def box27686_16_gram65_right : Option (Grid 12) := box27686_16_gram65_rightRows.map Grid.ofRows
private theorem box27686_16_gram65_right_eq : splitChild? row27686Orientation.signs box27686_16_gram65_run0 0 0 1 10 (45318166141760) true = box27686_16_gram65_right := by decide +kernel

private def box27686_16_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram65_left.bind (run row27686Orientation.signs 27 0x987387a2985282a1a25182a752a721a7927682768793986386a1a271a651a251637021a761a5a6756375a275967395735273765375a1))).map Grid.toRows)
private def box27686_16_gram66_run0 : Option (Grid 12) := box27686_16_gram66_run0Rows.map Grid.ofRows
private theorem box27686_16_gram66_run0_eq : (box27686_16_gram65_left.bind (run row27686Orientation.signs 27 0x987387a2985282a1a25182a752a721a7927682768793986386a1a271a651a251637021a761a5a6756375a275967395735273765375a1)) = box27686_16_gram66_run0 := by decide +kernel

private theorem box27686_16_gram66_run : box27686_16_gram65_left.bind (run row27686Orientation.signs 27 0x987387a2985282a1a25182a752a721a7927682768793986386a1a271a651a251637021a761a5a6756375a275967395735273765375a1) = box27686_16_gram66_run0 :=
  box27686_16_gram66_run0_eq

def box27686_16_gram66 : Tree 12 := .close 27 0x987387a2985282a1a25182a752a721a7927682768793986386a1a271a651a251637021a761a5a6756375a275967395735273765375a1
private theorem box27686_16_gram66_checked : box27686_16_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram65_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram66_run (by decide +kernel)

private def box27686_16_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_16_gram67_run0 : Option (Grid 12) := box27686_16_gram67_run0Rows.map Grid.ofRows
private theorem box27686_16_gram67_run0_eq : (box27686_16_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_16_gram67_run0 := by decide +kernel

private theorem box27686_16_gram67_run : box27686_16_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_16_gram67_run0 :=
  box27686_16_gram67_run0_eq

def box27686_16_gram67 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_16_gram67_checked : box27686_16_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram65_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram67_run (by decide +kernel)

def box27686_16_gram65 : Tree 12 := .split 30 0x91736173756363977653637296706370907376536372607263709740907376534371954143709740632032102173607275a1a4715471327197417031 1 10 (45318166141760) box27686_16_gram66 box27686_16_gram67
private theorem box27686_16_gram65_checked : box27686_16_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram64_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram65_run box27686_16_gram65_left_eq box27686_16_gram65_right_eq box27686_16_gram66_checked box27686_16_gram67_checked

private def box27686_16_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031))).map Grid.toRows)
private def box27686_16_gram68_run0 : Option (Grid 12) := box27686_16_gram68_run0Rows.map Grid.ofRows
private theorem box27686_16_gram68_run0_eq : (box27686_16_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031)) = box27686_16_gram68_run0 := by decide +kernel

private theorem box27686_16_gram68_run : box27686_16_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031) = box27686_16_gram68_run0 :=
  box27686_16_gram68_run0_eq

private def box27686_16_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram68_run0 0 0 1 10 (45318166141760) false).map Grid.toRows)
private def box27686_16_gram68_left : Option (Grid 12) := box27686_16_gram68_leftRows.map Grid.ofRows
private theorem box27686_16_gram68_left_eq : splitChild? row27686Orientation.signs box27686_16_gram68_run0 0 0 1 10 (45318166141760) false = box27686_16_gram68_left := by decide +kernel

private def box27686_16_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram68_run0 0 0 1 10 (45318166141760) true).map Grid.toRows)
private def box27686_16_gram68_right : Option (Grid 12) := box27686_16_gram68_rightRows.map Grid.ofRows
private theorem box27686_16_gram68_right_eq : splitChild? row27686Orientation.signs box27686_16_gram68_run0 0 0 1 10 (45318166141760) true = box27686_16_gram68_right := by decide +kernel

private def box27686_16_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_16_gram69_run0 : Option (Grid 12) := box27686_16_gram69_run0Rows.map Grid.ofRows
private theorem box27686_16_gram69_run0_eq : (box27686_16_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_16_gram69_run0 := by decide +kernel

private theorem box27686_16_gram69_run : box27686_16_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_16_gram69_run0 :=
  box27686_16_gram69_run0_eq

private def box27686_16_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram69_run0 0 0 3 7 (3991214769448) false).map Grid.toRows)
private def box27686_16_gram69_left : Option (Grid 12) := box27686_16_gram69_leftRows.map Grid.ofRows
private theorem box27686_16_gram69_left_eq : splitChild? row27686Orientation.signs box27686_16_gram69_run0 0 0 3 7 (3991214769448) false = box27686_16_gram69_left := by decide +kernel

private def box27686_16_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram69_run0 0 0 3 7 (3991214769448) true).map Grid.toRows)
private def box27686_16_gram69_right : Option (Grid 12) := box27686_16_gram69_rightRows.map Grid.ofRows
private theorem box27686_16_gram69_right_eq : splitChild? row27686Orientation.signs box27686_16_gram69_run0 0 0 3 7 (3991214769448) true = box27686_16_gram69_right := by decide +kernel

private def box27686_16_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram69_left.bind (run row27686Orientation.signs 10 0x987387a1987187a39173a341437197404375a371))).map Grid.toRows)
private def box27686_16_gram70_run0 : Option (Grid 12) := box27686_16_gram70_run0Rows.map Grid.ofRows
private theorem box27686_16_gram70_run0_eq : (box27686_16_gram69_left.bind (run row27686Orientation.signs 10 0x987387a1987187a39173a341437197404375a371)) = box27686_16_gram70_run0 := by decide +kernel

private theorem box27686_16_gram70_run : box27686_16_gram69_left.bind (run row27686Orientation.signs 10 0x987387a1987187a39173a341437197404375a371) = box27686_16_gram70_run0 :=
  box27686_16_gram70_run0_eq

def box27686_16_gram70 : Tree 12 := .close 10 0x987387a1987187a39173a341437197404375a371
private theorem box27686_16_gram70_checked : box27686_16_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram69_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram70_run (by decide +kernel)

private def box27686_16_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram69_right.bind (run row27686Orientation.signs 11 0x987387a1987187a39173a341437143709740a3717031))).map Grid.toRows)
private def box27686_16_gram71_run0 : Option (Grid 12) := box27686_16_gram71_run0Rows.map Grid.ofRows
private theorem box27686_16_gram71_run0_eq : (box27686_16_gram69_right.bind (run row27686Orientation.signs 11 0x987387a1987187a39173a341437143709740a3717031)) = box27686_16_gram71_run0 := by decide +kernel

private theorem box27686_16_gram71_run : box27686_16_gram69_right.bind (run row27686Orientation.signs 11 0x987387a1987187a39173a341437143709740a3717031) = box27686_16_gram71_run0 :=
  box27686_16_gram71_run0_eq

def box27686_16_gram71 : Tree 12 := .close 11 0x987387a1987187a39173a341437143709740a3717031
private theorem box27686_16_gram71_checked : box27686_16_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram69_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram71_run (by decide +kernel)

def box27686_16_gram69 : Tree 12 := .split 3 0x437575a154a1 3 7 (3991214769448) box27686_16_gram70 box27686_16_gram71
private theorem box27686_16_gram69_checked : box27686_16_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram68_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram69_run box27686_16_gram69_left_eq box27686_16_gram69_right_eq box27686_16_gram70_checked box27686_16_gram71_checked

private def box27686_16_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram68_right.bind (run row27686Orientation.signs 12 0x90839873807387a1974087a3a34140314371435154a1a471))).map Grid.toRows)
private def box27686_16_gram72_run0 : Option (Grid 12) := box27686_16_gram72_run0Rows.map Grid.ofRows
private theorem box27686_16_gram72_run0_eq : (box27686_16_gram68_right.bind (run row27686Orientation.signs 12 0x90839873807387a1974087a3a34140314371435154a1a471)) = box27686_16_gram72_run0 := by decide +kernel

private theorem box27686_16_gram72_run : box27686_16_gram68_right.bind (run row27686Orientation.signs 12 0x90839873807387a1974087a3a34140314371435154a1a471) = box27686_16_gram72_run0 :=
  box27686_16_gram72_run0_eq

def box27686_16_gram72 : Tree 12 := .close 12 0x90839873807387a1974087a3a34140314371435154a1a471
private theorem box27686_16_gram72_checked : box27686_16_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram68_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram72_run (by decide +kernel)

def box27686_16_gram68 : Tree 12 := .split 3 0x547197417031 1 10 (45318166141760) box27686_16_gram69 box27686_16_gram72
private theorem box27686_16_gram68_checked : box27686_16_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram64_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram68_run box27686_16_gram68_left_eq box27686_16_gram68_right_eq box27686_16_gram69_checked box27686_16_gram72_checked

def box27686_16_gram64 : Tree 12 := .split 2 0x91737653 1 7 (-137666693116436) box27686_16_gram65 box27686_16_gram68
private theorem box27686_16_gram64_checked : box27686_16_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram56_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram64_run box27686_16_gram64_left_eq box27686_16_gram64_right_eq box27686_16_gram65_checked box27686_16_gram68_checked

def box27686_16_gram56 : Tree 12 := .split 1 0x75a1 3 7 (-7946248382199) box27686_16_gram57 box27686_16_gram64
private theorem box27686_16_gram56_checked : box27686_16_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram55_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram56_run box27686_16_gram56_left_eq box27686_16_gram56_right_eq box27686_16_gram57_checked box27686_16_gram64_checked

private theorem box27686_16_gram73_run : box27686_16_gram55_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram55_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram55_right

private def box27686_16_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram55_right 0 0 3 7 (-7946248382199) false).map Grid.toRows)
private def box27686_16_gram73_left : Option (Grid 12) := box27686_16_gram73_leftRows.map Grid.ofRows
private theorem box27686_16_gram73_left_eq : splitChild? row27686Orientation.signs box27686_16_gram55_right 0 0 3 7 (-7946248382199) false = box27686_16_gram73_left := by decide +kernel

private def box27686_16_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram55_right 0 0 3 7 (-7946248382199) true).map Grid.toRows)
private def box27686_16_gram73_right : Option (Grid 12) := box27686_16_gram73_rightRows.map Grid.ofRows
private theorem box27686_16_gram73_right_eq : splitChild? row27686Orientation.signs box27686_16_gram55_right 0 0 3 7 (-7946248382199) true = box27686_16_gram73_right := by decide +kernel

private theorem box27686_16_gram74_run : box27686_16_gram73_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram73_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram73_left

private def box27686_16_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram73_left 0 0 1 7 (-137666693116436) false).map Grid.toRows)
private def box27686_16_gram74_left : Option (Grid 12) := box27686_16_gram74_leftRows.map Grid.ofRows
private theorem box27686_16_gram74_left_eq : splitChild? row27686Orientation.signs box27686_16_gram73_left 0 0 1 7 (-137666693116436) false = box27686_16_gram74_left := by decide +kernel

private def box27686_16_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram73_left 0 0 1 7 (-137666693116436) true).map Grid.toRows)
private def box27686_16_gram74_right : Option (Grid 12) := box27686_16_gram74_rightRows.map Grid.ofRows
private theorem box27686_16_gram74_right_eq : splitChild? row27686Orientation.signs box27686_16_gram73_left 0 0 1 7 (-137666693116436) true = box27686_16_gram74_right := by decide +kernel

private def box27686_16_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram74_left.bind (run row27686Orientation.signs 17 0x8091983197409140917390739740907340319740a9744371435154a1a47197417031))).map Grid.toRows)
private def box27686_16_gram75_run0 : Option (Grid 12) := box27686_16_gram75_run0Rows.map Grid.ofRows
private theorem box27686_16_gram75_run0_eq : (box27686_16_gram74_left.bind (run row27686Orientation.signs 17 0x8091983197409140917390739740907340319740a9744371435154a1a47197417031)) = box27686_16_gram75_run0 := by decide +kernel

private theorem box27686_16_gram75_run : box27686_16_gram74_left.bind (run row27686Orientation.signs 17 0x8091983197409140917390739740907340319740a9744371435154a1a47197417031) = box27686_16_gram75_run0 :=
  box27686_16_gram75_run0_eq

private def box27686_16_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram75_run0 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram75_left : Option (Grid 12) := box27686_16_gram75_leftRows.map Grid.ofRows
private theorem box27686_16_gram75_left_eq : splitChild? row27686Orientation.signs box27686_16_gram75_run0 0 0 1 10 (91492429629098) false = box27686_16_gram75_left := by decide +kernel

private def box27686_16_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram75_run0 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram75_right : Option (Grid 12) := box27686_16_gram75_rightRows.map Grid.ofRows
private theorem box27686_16_gram75_right_eq : splitChild? row27686Orientation.signs box27686_16_gram75_run0 0 0 1 10 (91492429629098) true = box27686_16_gram75_right := by decide +kernel

private def box27686_16_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram75_left.bind (run row27686Orientation.signs 11 0xa19791a4a9839870a94087a380a3a083a471a341a041))).map Grid.toRows)
private def box27686_16_gram76_run0 : Option (Grid 12) := box27686_16_gram76_run0Rows.map Grid.ofRows
private theorem box27686_16_gram76_run0_eq : (box27686_16_gram75_left.bind (run row27686Orientation.signs 11 0xa19791a4a9839870a94087a380a3a083a471a341a041)) = box27686_16_gram76_run0 := by decide +kernel

private theorem box27686_16_gram76_run : box27686_16_gram75_left.bind (run row27686Orientation.signs 11 0xa19791a4a9839870a94087a380a3a083a471a341a041) = box27686_16_gram76_run0 :=
  box27686_16_gram76_run0_eq

def box27686_16_gram76 : Tree 12 := .close 11 0xa19791a4a9839870a94087a380a3a083a471a341a041
private theorem box27686_16_gram76_checked : box27686_16_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram75_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram76_run (by decide +kernel)

private def box27686_16_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram75_right.bind (run row27686Orientation.signs 21 0x807387a187a070a973a880a7a09480a38793a983a341a4909870a94087a380a3a983a083a341a041a471))).map Grid.toRows)
private def box27686_16_gram77_run0 : Option (Grid 12) := box27686_16_gram77_run0Rows.map Grid.ofRows
private theorem box27686_16_gram77_run0_eq : (box27686_16_gram75_right.bind (run row27686Orientation.signs 21 0x807387a187a070a973a880a7a09480a38793a983a341a4909870a94087a380a3a983a083a341a041a471)) = box27686_16_gram77_run0 := by decide +kernel

private theorem box27686_16_gram77_run : box27686_16_gram75_right.bind (run row27686Orientation.signs 21 0x807387a187a070a973a880a7a09480a38793a983a341a4909870a94087a380a3a983a083a341a041a471) = box27686_16_gram77_run0 :=
  box27686_16_gram77_run0_eq

def box27686_16_gram77 : Tree 12 := .close 21 0x807387a187a070a973a880a7a09480a38793a983a341a4909870a94087a380a3a983a083a341a041a471
private theorem box27686_16_gram77_checked : box27686_16_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram75_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram77_run (by decide +kernel)

def box27686_16_gram75 : Tree 12 := .split 17 0x8091983197409140917390739740907340319740a9744371435154a1a47197417031 1 10 (91492429629098) box27686_16_gram76 box27686_16_gram77
private theorem box27686_16_gram75_checked : box27686_16_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram74_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram75_run box27686_16_gram75_left_eq box27686_16_gram75_right_eq box27686_16_gram76_checked box27686_16_gram77_checked

private def box27686_16_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram74_right.bind (run row27686Orientation.signs 13 0x809191739740914040314371a941437575a154a1a47197417031))).map Grid.toRows)
private def box27686_16_gram78_run0 : Option (Grid 12) := box27686_16_gram78_run0Rows.map Grid.ofRows
private theorem box27686_16_gram78_run0_eq : (box27686_16_gram74_right.bind (run row27686Orientation.signs 13 0x809191739740914040314371a941437575a154a1a47197417031)) = box27686_16_gram78_run0 := by decide +kernel

private theorem box27686_16_gram78_run : box27686_16_gram74_right.bind (run row27686Orientation.signs 13 0x809191739740914040314371a941437575a154a1a47197417031) = box27686_16_gram78_run0 :=
  box27686_16_gram78_run0_eq

private def box27686_16_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram78_run0 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram78_left : Option (Grid 12) := box27686_16_gram78_leftRows.map Grid.ofRows
private theorem box27686_16_gram78_left_eq : splitChild? row27686Orientation.signs box27686_16_gram78_run0 0 0 1 10 (91492429629098) false = box27686_16_gram78_left := by decide +kernel

private def box27686_16_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram78_run0 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram78_right : Option (Grid 12) := box27686_16_gram78_rightRows.map Grid.ofRows
private theorem box27686_16_gram78_right_eq : splitChild? row27686Orientation.signs box27686_16_gram78_run0 0 0 1 10 (91492429629098) true = box27686_16_gram78_right := by decide +kernel

private def box27686_16_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram78_left.bind (run row27686Orientation.signs 11 0x879387a18190981091749783807387a1987187a3a341))).map Grid.toRows)
private def box27686_16_gram79_run0 : Option (Grid 12) := box27686_16_gram79_run0Rows.map Grid.ofRows
private theorem box27686_16_gram79_run0_eq : (box27686_16_gram78_left.bind (run row27686Orientation.signs 11 0x879387a18190981091749783807387a1987187a3a341)) = box27686_16_gram79_run0 := by decide +kernel

private theorem box27686_16_gram79_run : box27686_16_gram78_left.bind (run row27686Orientation.signs 11 0x879387a18190981091749783807387a1987187a3a341) = box27686_16_gram79_run0 :=
  box27686_16_gram79_run0_eq

def box27686_16_gram79 : Tree 12 := .close 11 0x879387a18190981091749783807387a1987187a3a341
private theorem box27686_16_gram79_checked : box27686_16_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram78_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram79_run (by decide +kernel)

private def box27686_16_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram78_right.bind (run row27686Orientation.signs 3 0xa341a041a471))).map Grid.toRows)
private def box27686_16_gram80_run0 : Option (Grid 12) := box27686_16_gram80_run0Rows.map Grid.ofRows
private theorem box27686_16_gram80_run0_eq : (box27686_16_gram78_right.bind (run row27686Orientation.signs 3 0xa341a041a471)) = box27686_16_gram80_run0 := by decide +kernel

private theorem box27686_16_gram80_run : box27686_16_gram78_right.bind (run row27686Orientation.signs 3 0xa341a041a471) = box27686_16_gram80_run0 :=
  box27686_16_gram80_run0_eq

private def box27686_16_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram80_run0 0 0 3 7 (-19883711533846) false).map Grid.toRows)
private def box27686_16_gram80_left : Option (Grid 12) := box27686_16_gram80_leftRows.map Grid.ofRows
private theorem box27686_16_gram80_left_eq : splitChild? row27686Orientation.signs box27686_16_gram80_run0 0 0 3 7 (-19883711533846) false = box27686_16_gram80_left := by decide +kernel

private def box27686_16_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram80_run0 0 0 3 7 (-19883711533846) true).map Grid.toRows)
private def box27686_16_gram80_right : Option (Grid 12) := box27686_16_gram80_rightRows.map Grid.ofRows
private theorem box27686_16_gram80_right_eq : splitChild? row27686Orientation.signs box27686_16_gram80_run0 0 0 3 7 (-19883711533846) true = box27686_16_gram80_right := by decide +kernel

private def box27686_16_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram80_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_16_gram81_run0 : Option (Grid 12) := box27686_16_gram81_run0Rows.map Grid.ofRows
private theorem box27686_16_gram81_run0_eq : (box27686_16_gram80_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031)) = box27686_16_gram81_run0 := by decide +kernel

private theorem box27686_16_gram81_run : box27686_16_gram80_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031) = box27686_16_gram81_run0 :=
  box27686_16_gram81_run0_eq

def box27686_16_gram81 : Tree 12 := .close 7 0x73a887939871974087a3a3717031
private theorem box27686_16_gram81_checked : box27686_16_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram80_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram81_run (by decide +kernel)

private def box27686_16_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram80_right.bind (run row27686Orientation.signs 18 0x73a88793987187a3a341a490a9409740a983a0839073809198719173974087a3a3717031))).map Grid.toRows)
private def box27686_16_gram82_run0 : Option (Grid 12) := box27686_16_gram82_run0Rows.map Grid.ofRows
private theorem box27686_16_gram82_run0_eq : (box27686_16_gram80_right.bind (run row27686Orientation.signs 18 0x73a88793987187a3a341a490a9409740a983a0839073809198719173974087a3a3717031)) = box27686_16_gram82_run0 := by decide +kernel

private theorem box27686_16_gram82_run : box27686_16_gram80_right.bind (run row27686Orientation.signs 18 0x73a88793987187a3a341a490a9409740a983a0839073809198719173974087a3a3717031) = box27686_16_gram82_run0 :=
  box27686_16_gram82_run0_eq

def box27686_16_gram82 : Tree 12 := .close 18 0x73a88793987187a3a341a490a9409740a983a0839073809198719173974087a3a3717031
private theorem box27686_16_gram82_checked : box27686_16_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram80_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram82_run (by decide +kernel)

def box27686_16_gram80 : Tree 12 := .split 3 0xa341a041a471 3 7 (-19883711533846) box27686_16_gram81 box27686_16_gram82
private theorem box27686_16_gram80_checked : box27686_16_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram78_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram80_run box27686_16_gram80_left_eq box27686_16_gram80_right_eq box27686_16_gram81_checked box27686_16_gram82_checked

def box27686_16_gram78 : Tree 12 := .split 13 0x809191739740914040314371a941437575a154a1a47197417031 1 10 (91492429629098) box27686_16_gram79 box27686_16_gram80
private theorem box27686_16_gram78_checked : box27686_16_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram74_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram78_run box27686_16_gram78_left_eq box27686_16_gram78_right_eq box27686_16_gram79_checked box27686_16_gram80_checked

def box27686_16_gram74 : Tree 12 := .split 0 0x0 1 7 (-137666693116436) box27686_16_gram75 box27686_16_gram78
private theorem box27686_16_gram74_checked : box27686_16_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram73_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram74_run box27686_16_gram74_left_eq box27686_16_gram74_right_eq box27686_16_gram75_checked box27686_16_gram78_checked

private def box27686_16_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram73_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_16_gram83_run0 : Option (Grid 12) := box27686_16_gram83_run0Rows.map Grid.ofRows
private theorem box27686_16_gram83_run0_eq : (box27686_16_gram73_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_16_gram83_run0 := by decide +kernel

private theorem box27686_16_gram83_run : box27686_16_gram73_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_16_gram83_run0 :=
  box27686_16_gram83_run0_eq

private def box27686_16_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram83_run0 0 0 1 7 (-137666693116436) false).map Grid.toRows)
private def box27686_16_gram83_left : Option (Grid 12) := box27686_16_gram83_leftRows.map Grid.ofRows
private theorem box27686_16_gram83_left_eq : splitChild? row27686Orientation.signs box27686_16_gram83_run0 0 0 1 7 (-137666693116436) false = box27686_16_gram83_left := by decide +kernel

private def box27686_16_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram83_run0 0 0 1 7 (-137666693116436) true).map Grid.toRows)
private def box27686_16_gram83_right : Option (Grid 12) := box27686_16_gram83_rightRows.map Grid.ofRows
private theorem box27686_16_gram83_right_eq : splitChild? row27686Orientation.signs box27686_16_gram83_run0 0 0 1 7 (-137666693116436) true = box27686_16_gram83_right := by decide +kernel

private def box27686_16_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram83_left.bind (run row27686Orientation.signs 13 0x9173974090734031974090734371a94143709740a47197417031))).map Grid.toRows)
private def box27686_16_gram84_run0 : Option (Grid 12) := box27686_16_gram84_run0Rows.map Grid.ofRows
private theorem box27686_16_gram84_run0_eq : (box27686_16_gram83_left.bind (run row27686Orientation.signs 13 0x9173974090734031974090734371a94143709740a47197417031)) = box27686_16_gram84_run0 := by decide +kernel

private theorem box27686_16_gram84_run : box27686_16_gram83_left.bind (run row27686Orientation.signs 13 0x9173974090734031974090734371a94143709740a47197417031) = box27686_16_gram84_run0 :=
  box27686_16_gram84_run0_eq

private def box27686_16_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram84_run0 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram84_left : Option (Grid 12) := box27686_16_gram84_leftRows.map Grid.ofRows
private theorem box27686_16_gram84_left_eq : splitChild? row27686Orientation.signs box27686_16_gram84_run0 0 0 1 10 (91492429629098) false = box27686_16_gram84_left := by decide +kernel

private def box27686_16_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram84_run0 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram84_right : Option (Grid 12) := box27686_16_gram84_rightRows.map Grid.ofRows
private theorem box27686_16_gram84_right_eq : splitChild? row27686Orientation.signs box27686_16_gram84_run0 0 0 1 10 (91492429629098) true = box27686_16_gram84_right := by decide +kernel

private def box27686_16_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram84_left.bind (run row27686Orientation.signs 14 0x70a880a7a097a0948793a98380739871a341a94087a3a073a471a341))).map Grid.toRows)
private def box27686_16_gram85_run0 : Option (Grid 12) := box27686_16_gram85_run0Rows.map Grid.ofRows
private theorem box27686_16_gram85_run0_eq : (box27686_16_gram84_left.bind (run row27686Orientation.signs 14 0x70a880a7a097a0948793a98380739871a341a94087a3a073a471a341)) = box27686_16_gram85_run0 := by decide +kernel

private theorem box27686_16_gram85_run : box27686_16_gram84_left.bind (run row27686Orientation.signs 14 0x70a880a7a097a0948793a98380739871a341a94087a3a073a471a341) = box27686_16_gram85_run0 :=
  box27686_16_gram85_run0_eq

def box27686_16_gram85 : Tree 12 := .close 14 0x70a880a7a097a0948793a98380739871a341a94087a3a073a471a341
private theorem box27686_16_gram85_checked : box27686_16_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram84_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram85_run (by decide +kernel)

private def box27686_16_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram84_right.bind (run row27686Orientation.signs 4 0x87a3a073a471a341))).map Grid.toRows)
private def box27686_16_gram86_run0 : Option (Grid 12) := box27686_16_gram86_run0Rows.map Grid.ofRows
private theorem box27686_16_gram86_run0_eq : (box27686_16_gram84_right.bind (run row27686Orientation.signs 4 0x87a3a073a471a341)) = box27686_16_gram86_run0 := by decide +kernel

private theorem box27686_16_gram86_run : box27686_16_gram84_right.bind (run row27686Orientation.signs 4 0x87a3a073a471a341) = box27686_16_gram86_run0 :=
  box27686_16_gram86_run0_eq

private def box27686_16_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram86_run0 0 0 3 7 (3991214769448) false).map Grid.toRows)
private def box27686_16_gram86_left : Option (Grid 12) := box27686_16_gram86_leftRows.map Grid.ofRows
private theorem box27686_16_gram86_left_eq : splitChild? row27686Orientation.signs box27686_16_gram86_run0 0 0 3 7 (3991214769448) false = box27686_16_gram86_left := by decide +kernel

private def box27686_16_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram86_run0 0 0 3 7 (3991214769448) true).map Grid.toRows)
private def box27686_16_gram86_right : Option (Grid 12) := box27686_16_gram86_rightRows.map Grid.ofRows
private theorem box27686_16_gram86_right_eq : splitChild? row27686Orientation.signs box27686_16_gram86_run0 0 0 3 7 (3991214769448) true = box27686_16_gram86_right := by decide +kernel

private def box27686_16_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram86_left.bind (run row27686Orientation.signs 19 0xa094a983a341a490987087a38793a98390738073a341a0419870974087a39073807343717031))).map Grid.toRows)
private def box27686_16_gram87_run0 : Option (Grid 12) := box27686_16_gram87_run0Rows.map Grid.ofRows
private theorem box27686_16_gram87_run0_eq : (box27686_16_gram86_left.bind (run row27686Orientation.signs 19 0xa094a983a341a490987087a38793a98390738073a341a0419870974087a39073807343717031)) = box27686_16_gram87_run0 := by decide +kernel

private theorem box27686_16_gram87_run : box27686_16_gram86_left.bind (run row27686Orientation.signs 19 0xa094a983a341a490987087a38793a98390738073a341a0419870974087a39073807343717031) = box27686_16_gram87_run0 :=
  box27686_16_gram87_run0_eq

def box27686_16_gram87 : Tree 12 := .close 19 0xa094a983a341a490987087a38793a98390738073a341a0419870974087a39073807343717031
private theorem box27686_16_gram87_checked : box27686_16_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram86_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram87_run (by decide +kernel)

private def box27686_16_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram86_right.bind (run row27686Orientation.signs 12 0xa094a983a0739073a34140319870974087a3807343717031))).map Grid.toRows)
private def box27686_16_gram88_run0 : Option (Grid 12) := box27686_16_gram88_run0Rows.map Grid.ofRows
private theorem box27686_16_gram88_run0_eq : (box27686_16_gram86_right.bind (run row27686Orientation.signs 12 0xa094a983a0739073a34140319870974087a3807343717031)) = box27686_16_gram88_run0 := by decide +kernel

private theorem box27686_16_gram88_run : box27686_16_gram86_right.bind (run row27686Orientation.signs 12 0xa094a983a0739073a34140319870974087a3807343717031) = box27686_16_gram88_run0 :=
  box27686_16_gram88_run0_eq

def box27686_16_gram88 : Tree 12 := .close 12 0xa094a983a0739073a34140319870974087a3807343717031
private theorem box27686_16_gram88_checked : box27686_16_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram86_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram88_run (by decide +kernel)

def box27686_16_gram86 : Tree 12 := .split 4 0x87a3a073a471a341 3 7 (3991214769448) box27686_16_gram87 box27686_16_gram88
private theorem box27686_16_gram86_checked : box27686_16_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram84_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram86_run box27686_16_gram86_left_eq box27686_16_gram86_right_eq box27686_16_gram87_checked box27686_16_gram88_checked

def box27686_16_gram84 : Tree 12 := .split 13 0x9173974090734031974090734371a94143709740a47197417031 1 10 (91492429629098) box27686_16_gram85 box27686_16_gram86
private theorem box27686_16_gram84_checked : box27686_16_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram83_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram84_run box27686_16_gram84_left_eq box27686_16_gram84_right_eq box27686_16_gram85_checked box27686_16_gram86_checked

private def box27686_16_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram83_right.bind (run row27686Orientation.signs 10 0x91739740403143714351a94154a1a47197417031))).map Grid.toRows)
private def box27686_16_gram89_run0 : Option (Grid 12) := box27686_16_gram89_run0Rows.map Grid.ofRows
private theorem box27686_16_gram89_run0_eq : (box27686_16_gram83_right.bind (run row27686Orientation.signs 10 0x91739740403143714351a94154a1a47197417031)) = box27686_16_gram89_run0 := by decide +kernel

private theorem box27686_16_gram89_run : box27686_16_gram83_right.bind (run row27686Orientation.signs 10 0x91739740403143714351a94154a1a47197417031) = box27686_16_gram89_run0 :=
  box27686_16_gram89_run0_eq

private def box27686_16_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram89_run0 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram89_left : Option (Grid 12) := box27686_16_gram89_leftRows.map Grid.ofRows
private theorem box27686_16_gram89_left_eq : splitChild? row27686Orientation.signs box27686_16_gram89_run0 0 0 1 10 (91492429629098) false = box27686_16_gram89_left := by decide +kernel

private def box27686_16_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram89_run0 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram89_right : Option (Grid 12) := box27686_16_gram89_rightRows.map Grid.ofRows
private theorem box27686_16_gram89_right_eq : splitChild? row27686Orientation.signs box27686_16_gram89_run0 0 0 1 10 (91492429629098) true = box27686_16_gram89_right := by decide +kernel

private def box27686_16_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram89_left.bind (run row27686Orientation.signs 10 0x87418490981084a78493807387a187a3a341a471))).map Grid.toRows)
private def box27686_16_gram90_run0 : Option (Grid 12) := box27686_16_gram90_run0Rows.map Grid.ofRows
private theorem box27686_16_gram90_run0_eq : (box27686_16_gram89_left.bind (run row27686Orientation.signs 10 0x87418490981084a78493807387a187a3a341a471)) = box27686_16_gram90_run0 := by decide +kernel

private theorem box27686_16_gram90_run : box27686_16_gram89_left.bind (run row27686Orientation.signs 10 0x87418490981084a78493807387a187a3a341a471) = box27686_16_gram90_run0 :=
  box27686_16_gram90_run0_eq

def box27686_16_gram90 : Tree 12 := .close 10 0x87418490981084a78493807387a187a3a341a471
private theorem box27686_16_gram90_checked : box27686_16_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram89_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram90_run (by decide +kernel)

private def box27686_16_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram89_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_16_gram91_run0 : Option (Grid 12) := box27686_16_gram91_run0Rows.map Grid.ofRows
private theorem box27686_16_gram91_run0_eq : (box27686_16_gram89_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_16_gram91_run0 := by decide +kernel

private theorem box27686_16_gram91_run : box27686_16_gram89_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_16_gram91_run0 :=
  box27686_16_gram91_run0_eq

private def box27686_16_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram91_run0 0 0 3 7 (3991214769448) false).map Grid.toRows)
private def box27686_16_gram91_left : Option (Grid 12) := box27686_16_gram91_leftRows.map Grid.ofRows
private theorem box27686_16_gram91_left_eq : splitChild? row27686Orientation.signs box27686_16_gram91_run0 0 0 3 7 (3991214769448) false = box27686_16_gram91_left := by decide +kernel

private def box27686_16_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram91_run0 0 0 3 7 (3991214769448) true).map Grid.toRows)
private def box27686_16_gram91_right : Option (Grid 12) := box27686_16_gram91_rightRows.map Grid.ofRows
private theorem box27686_16_gram91_right_eq : splitChild? row27686Orientation.signs box27686_16_gram91_run0 0 0 3 7 (3991214769448) true = box27686_16_gram91_right := by decide +kernel

private def box27686_16_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram91_left.bind (run row27686Orientation.signs 10 0x974087a391739073a34140319740a37143717031))).map Grid.toRows)
private def box27686_16_gram92_run0 : Option (Grid 12) := box27686_16_gram92_run0Rows.map Grid.ofRows
private theorem box27686_16_gram92_run0_eq : (box27686_16_gram91_left.bind (run row27686Orientation.signs 10 0x974087a391739073a34140319740a37143717031)) = box27686_16_gram92_run0 := by decide +kernel

private theorem box27686_16_gram92_run : box27686_16_gram91_left.bind (run row27686Orientation.signs 10 0x974087a391739073a34140319740a37143717031) = box27686_16_gram92_run0 :=
  box27686_16_gram92_run0_eq

private def box27686_16_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram92_run0 0 0 1 7 (-126123127244602) false).map Grid.toRows)
private def box27686_16_gram92_left : Option (Grid 12) := box27686_16_gram92_leftRows.map Grid.ofRows
private theorem box27686_16_gram92_left_eq : splitChild? row27686Orientation.signs box27686_16_gram92_run0 0 0 1 7 (-126123127244602) false = box27686_16_gram92_left := by decide +kernel

private def box27686_16_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram92_run0 0 0 1 7 (-126123127244602) true).map Grid.toRows)
private def box27686_16_gram92_right : Option (Grid 12) := box27686_16_gram92_rightRows.map Grid.ofRows
private theorem box27686_16_gram92_right_eq : splitChild? row27686Orientation.signs box27686_16_gram92_run0 0 0 1 7 (-126123127244602) true = box27686_16_gram92_right := by decide +kernel

private def box27686_16_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram92_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031))).map Grid.toRows)
private def box27686_16_gram93_run0 : Option (Grid 12) := box27686_16_gram93_run0Rows.map Grid.ofRows
private theorem box27686_16_gram93_run0_eq : (box27686_16_gram92_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031)) = box27686_16_gram93_run0 := by decide +kernel

private theorem box27686_16_gram93_run : box27686_16_gram92_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031) = box27686_16_gram93_run0 :=
  box27686_16_gram93_run0_eq

def box27686_16_gram93 : Tree 12 := .close 7 0x987387a19870974087a3a3717031
private theorem box27686_16_gram93_checked : box27686_16_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram92_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram93_run (by decide +kernel)

private def box27686_16_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram92_right.bind (run row27686Orientation.signs 13 0x87a0873073a880a7a09480a38793a983a0739871a471a3717031))).map Grid.toRows)
private def box27686_16_gram94_run0 : Option (Grid 12) := box27686_16_gram94_run0Rows.map Grid.ofRows
private theorem box27686_16_gram94_run0_eq : (box27686_16_gram92_right.bind (run row27686Orientation.signs 13 0x87a0873073a880a7a09480a38793a983a0739871a471a3717031)) = box27686_16_gram94_run0 := by decide +kernel

private theorem box27686_16_gram94_run : box27686_16_gram92_right.bind (run row27686Orientation.signs 13 0x87a0873073a880a7a09480a38793a983a0739871a471a3717031) = box27686_16_gram94_run0 :=
  box27686_16_gram94_run0_eq

def box27686_16_gram94 : Tree 12 := .close 13 0x87a0873073a880a7a09480a38793a983a0739871a471a3717031
private theorem box27686_16_gram94_checked : box27686_16_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram92_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram94_run (by decide +kernel)

def box27686_16_gram92 : Tree 12 := .split 10 0x974087a391739073a34140319740a37143717031 1 7 (-126123127244602) box27686_16_gram93 box27686_16_gram94
private theorem box27686_16_gram92_checked : box27686_16_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram91_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram92_run box27686_16_gram92_left_eq box27686_16_gram92_right_eq box27686_16_gram93_checked box27686_16_gram94_checked

private def box27686_16_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram91_right.bind (run row27686Orientation.signs 6 0x87a39173a3419740a3717031))).map Grid.toRows)
private def box27686_16_gram95_run0 : Option (Grid 12) := box27686_16_gram95_run0Rows.map Grid.ofRows
private theorem box27686_16_gram95_run0_eq : (box27686_16_gram91_right.bind (run row27686Orientation.signs 6 0x87a39173a3419740a3717031)) = box27686_16_gram95_run0 := by decide +kernel

private theorem box27686_16_gram95_run : box27686_16_gram91_right.bind (run row27686Orientation.signs 6 0x87a39173a3419740a3717031) = box27686_16_gram95_run0 :=
  box27686_16_gram95_run0_eq

private def box27686_16_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram95_run0 0 0 1 7 (-126123127244602) false).map Grid.toRows)
private def box27686_16_gram95_left : Option (Grid 12) := box27686_16_gram95_leftRows.map Grid.ofRows
private theorem box27686_16_gram95_left_eq : splitChild? row27686Orientation.signs box27686_16_gram95_run0 0 0 1 7 (-126123127244602) false = box27686_16_gram95_left := by decide +kernel

private def box27686_16_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram95_run0 0 0 1 7 (-126123127244602) true).map Grid.toRows)
private def box27686_16_gram95_right : Option (Grid 12) := box27686_16_gram95_rightRows.map Grid.ofRows
private theorem box27686_16_gram95_right_eq : splitChild? row27686Orientation.signs box27686_16_gram95_run0 0 0 1 7 (-126123127244602) true = box27686_16_gram95_right := by decide +kernel

private def box27686_16_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram95_left.bind (run row27686Orientation.signs 7 0x987387a19871974087a3a3717031))).map Grid.toRows)
private def box27686_16_gram96_run0 : Option (Grid 12) := box27686_16_gram96_run0Rows.map Grid.ofRows
private theorem box27686_16_gram96_run0_eq : (box27686_16_gram95_left.bind (run row27686Orientation.signs 7 0x987387a19871974087a3a3717031)) = box27686_16_gram96_run0 := by decide +kernel

private theorem box27686_16_gram96_run : box27686_16_gram95_left.bind (run row27686Orientation.signs 7 0x987387a19871974087a3a3717031) = box27686_16_gram96_run0 :=
  box27686_16_gram96_run0_eq

def box27686_16_gram96 : Tree 12 := .close 7 0x987387a19871974087a3a3717031
private theorem box27686_16_gram96_checked : box27686_16_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram95_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram96_run (by decide +kernel)

private def box27686_16_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram95_right.bind (run row27686Orientation.signs 13 0xa9839870a940a09487a3a983a073907380739871a471a3717031))).map Grid.toRows)
private def box27686_16_gram97_run0 : Option (Grid 12) := box27686_16_gram97_run0Rows.map Grid.ofRows
private theorem box27686_16_gram97_run0_eq : (box27686_16_gram95_right.bind (run row27686Orientation.signs 13 0xa9839870a940a09487a3a983a073907380739871a471a3717031)) = box27686_16_gram97_run0 := by decide +kernel

private theorem box27686_16_gram97_run : box27686_16_gram95_right.bind (run row27686Orientation.signs 13 0xa9839870a940a09487a3a983a073907380739871a471a3717031) = box27686_16_gram97_run0 :=
  box27686_16_gram97_run0_eq

def box27686_16_gram97 : Tree 12 := .close 13 0xa9839870a940a09487a3a983a073907380739871a471a3717031
private theorem box27686_16_gram97_checked : box27686_16_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram95_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram97_run (by decide +kernel)

def box27686_16_gram95 : Tree 12 := .split 6 0x87a39173a3419740a3717031 1 7 (-126123127244602) box27686_16_gram96 box27686_16_gram97
private theorem box27686_16_gram95_checked : box27686_16_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram91_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram95_run box27686_16_gram95_left_eq box27686_16_gram95_right_eq box27686_16_gram96_checked box27686_16_gram97_checked

def box27686_16_gram91 : Tree 12 := .split 1 0xa471 3 7 (3991214769448) box27686_16_gram92 box27686_16_gram95
private theorem box27686_16_gram91_checked : box27686_16_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram89_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram91_run box27686_16_gram91_left_eq box27686_16_gram91_right_eq box27686_16_gram92_checked box27686_16_gram95_checked

def box27686_16_gram89 : Tree 12 := .split 10 0x91739740403143714351a94154a1a47197417031 1 10 (91492429629098) box27686_16_gram90 box27686_16_gram91
private theorem box27686_16_gram89_checked : box27686_16_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram83_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram89_run box27686_16_gram89_left_eq box27686_16_gram89_right_eq box27686_16_gram90_checked box27686_16_gram91_checked

def box27686_16_gram83 : Tree 12 := .split 1 0x9173 1 7 (-137666693116436) box27686_16_gram84 box27686_16_gram89
private theorem box27686_16_gram83_checked : box27686_16_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram73_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram83_run box27686_16_gram83_left_eq box27686_16_gram83_right_eq box27686_16_gram84_checked box27686_16_gram89_checked

def box27686_16_gram73 : Tree 12 := .split 0 0x0 3 7 (-7946248382199) box27686_16_gram74 box27686_16_gram83
private theorem box27686_16_gram73_checked : box27686_16_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram55_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram73_run box27686_16_gram73_left_eq box27686_16_gram73_right_eq box27686_16_gram74_checked box27686_16_gram83_checked

def box27686_16_gram55 : Tree 12 := .split 0 0x0 1 10 (68405297885429) box27686_16_gram56 box27686_16_gram73
private theorem box27686_16_gram55_checked : box27686_16_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram47_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram55_run box27686_16_gram55_left_eq box27686_16_gram55_right_eq box27686_16_gram56_checked box27686_16_gram73_checked

def box27686_16_gram47 : Tree 12 := .split 0 0x0 1 7 (-160753824860105) box27686_16_gram48 box27686_16_gram55
private theorem box27686_16_gram47_checked : box27686_16_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram23_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram47_run box27686_16_gram47_left_eq box27686_16_gram47_right_eq box27686_16_gram48_checked box27686_16_gram55_checked

def box27686_16_gram23 : Tree 12 := .split 0 0x0 3 7 (-31821174685492) box27686_16_gram24 box27686_16_gram47
theorem box27686_16_gram23_checked : box27686_16_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram22_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram23_run box27686_16_gram23_left_eq box27686_16_gram23_right_eq box27686_16_gram24_checked box27686_16_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
