module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram127_left.bind (run row27686Orientation.signs 2 0x95414375))).map Grid.toRows)
private def box27686_14_gram128_run0 : Option (Grid 12) := box27686_14_gram128_run0Rows.map Grid.ofRows
private theorem box27686_14_gram128_run0_eq : (box27686_14_gram127_left.bind (run row27686Orientation.signs 2 0x95414375)) = box27686_14_gram128_run0 := by decide +kernel

private theorem box27686_14_gram128_run : box27686_14_gram127_left.bind (run row27686Orientation.signs 2 0x95414375) = box27686_14_gram128_run0 :=
  box27686_14_gram128_run0_eq

private def box27686_14_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram128_run0 0 0 1 7 (-137029133327611) false).map Grid.toRows)
private def box27686_14_gram128_left : Option (Grid 12) := box27686_14_gram128_leftRows.map Grid.ofRows
private theorem box27686_14_gram128_left_eq : splitChild? row27686Orientation.signs box27686_14_gram128_run0 0 0 1 7 (-137029133327611) false = box27686_14_gram128_left := by decide +kernel

private def box27686_14_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram128_run0 0 0 1 7 (-137029133327611) true).map Grid.toRows)
private def box27686_14_gram128_right : Option (Grid 12) := box27686_14_gram128_rightRows.map Grid.ofRows
private theorem box27686_14_gram128_right_eq : splitChild? row27686Orientation.signs box27686_14_gram128_run0 0 0 1 7 (-137029133327611) true = box27686_14_gram128_right := by decide +kernel

private def box27686_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram128_left.bind (run row27686Orientation.signs 8 0x8091917340319740a974437197417031))).map Grid.toRows)
private def box27686_14_gram129_run0 : Option (Grid 12) := box27686_14_gram129_run0Rows.map Grid.ofRows
private theorem box27686_14_gram129_run0_eq : (box27686_14_gram128_left.bind (run row27686Orientation.signs 8 0x8091917340319740a974437197417031)) = box27686_14_gram129_run0 := by decide +kernel

private theorem box27686_14_gram129_run : box27686_14_gram128_left.bind (run row27686Orientation.signs 8 0x8091917340319740a974437197417031) = box27686_14_gram129_run0 :=
  box27686_14_gram129_run0_eq

private def box27686_14_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram129_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
private def box27686_14_gram129_left : Option (Grid 12) := box27686_14_gram129_leftRows.map Grid.ofRows
private theorem box27686_14_gram129_left_eq : splitChild? row27686Orientation.signs box27686_14_gram129_run0 0 0 1 10 (137029133327610) false = box27686_14_gram129_left := by decide +kernel

private def box27686_14_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram129_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
private def box27686_14_gram129_right : Option (Grid 12) := box27686_14_gram129_rightRows.map Grid.ofRows
private theorem box27686_14_gram129_right_eq : splitChild? row27686Orientation.signs box27686_14_gram129_run0 0 0 1 10 (137029133327610) true = box27686_14_gram129_right := by decide +kernel

private def box27686_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram129_left.bind (run row27686Orientation.signs 7 0x80a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_14_gram130_run0 : Option (Grid 12) := box27686_14_gram130_run0Rows.map Grid.ofRows
private theorem box27686_14_gram130_run0_eq : (box27686_14_gram129_left.bind (run row27686Orientation.signs 7 0x80a3a051a341a041504154a1a471)) = box27686_14_gram130_run0 := by decide +kernel

private theorem box27686_14_gram130_run : box27686_14_gram129_left.bind (run row27686Orientation.signs 7 0x80a3a051a341a041504154a1a471) = box27686_14_gram130_run0 :=
  box27686_14_gram130_run0_eq

private def box27686_14_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram130_run0 0 0 3 7 (-20791561235030) false).map Grid.toRows)
private def box27686_14_gram130_left : Option (Grid 12) := box27686_14_gram130_leftRows.map Grid.ofRows
private theorem box27686_14_gram130_left_eq : splitChild? row27686Orientation.signs box27686_14_gram130_run0 0 0 3 7 (-20791561235030) false = box27686_14_gram130_left := by decide +kernel

private def box27686_14_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram130_run0 0 0 3 7 (-20791561235030) true).map Grid.toRows)
private def box27686_14_gram130_right : Option (Grid 12) := box27686_14_gram130_rightRows.map Grid.ofRows
private theorem box27686_14_gram130_right_eq : splitChild? row27686Orientation.signs box27686_14_gram130_run0 0 0 3 7 (-20791561235030) true = box27686_14_gram130_right := by decide +kernel

private def box27686_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram130_left.bind (run row27686Orientation.signs 25 0x73a88793a341a490987087a380a3a9839073a341a4909870a940974087a3a9838091a341a041983140319173907343717031))).map Grid.toRows)
private def box27686_14_gram131_run0 : Option (Grid 12) := box27686_14_gram131_run0Rows.map Grid.ofRows
private theorem box27686_14_gram131_run0_eq : (box27686_14_gram130_left.bind (run row27686Orientation.signs 25 0x73a88793a341a490987087a380a3a9839073a341a4909870a940974087a3a9838091a341a041983140319173907343717031)) = box27686_14_gram131_run0 := by decide +kernel

private theorem box27686_14_gram131_run : box27686_14_gram130_left.bind (run row27686Orientation.signs 25 0x73a88793a341a490987087a380a3a9839073a341a4909870a940974087a3a9838091a341a041983140319173907343717031) = box27686_14_gram131_run0 :=
  box27686_14_gram131_run0_eq

def box27686_14_gram131 : Tree 12 := .close 25 0x73a88793a341a490987087a380a3a9839073a341a4909870a940974087a3a9838091a341a041983140319173907343717031
private theorem box27686_14_gram131_checked : box27686_14_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram130_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram131_run (by decide +kernel)

private def box27686_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram130_right.bind (run row27686Orientation.signs 32 0x73a88793a341a490987087a380a38793a983a341a490987087a380a3a983a341a490987087a380a3a9838091a341a4909870a9839173907380919870a940974087a3917390737031))).map Grid.toRows)
private def box27686_14_gram132_run0 : Option (Grid 12) := box27686_14_gram132_run0Rows.map Grid.ofRows
private theorem box27686_14_gram132_run0_eq : (box27686_14_gram130_right.bind (run row27686Orientation.signs 32 0x73a88793a341a490987087a380a38793a983a341a490987087a380a3a983a341a490987087a380a3a9838091a341a4909870a9839173907380919870a940974087a3917390737031)) = box27686_14_gram132_run0 := by decide +kernel

private def box27686_14_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram132_run0.bind (run row27686Orientation.signs 4 0x73a88793a341a490))).map Grid.toRows)
private def box27686_14_gram132_run32 : Option (Grid 12) := box27686_14_gram132_run32Rows.map Grid.ofRows
private theorem box27686_14_gram132_run32_eq : (box27686_14_gram132_run0.bind (run row27686Orientation.signs 4 0x73a88793a341a490)) = box27686_14_gram132_run32 := by decide +kernel

private theorem box27686_14_gram132_run : box27686_14_gram130_right.bind (run row27686Orientation.signs 36 0x73a88793a341a490987087a380a38793a983a341a490987087a380a3a983a341a490987087a380a3a9838091a341a4909870a9839173907380919870a940974087a3917390737031) = box27686_14_gram132_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x73a88793a341a490987087a380a38793a983a341a490987087a380a3a983a341a490987087a380a3a9838091a341a4909870a9839173907380919870a940974087a3917390737031 box27686_14_gram132_run0_eq (box27686_14_gram132_run32_eq)

def box27686_14_gram132 : Tree 12 := .close 36 0x73a88793a341a490987087a380a38793a983a341a490987087a380a3a983a341a490987087a380a3a9838091a341a4909870a9839173907380919870a940974087a3917390737031
private theorem box27686_14_gram132_checked : box27686_14_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram130_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram132_run (by decide +kernel)

def box27686_14_gram130 : Tree 12 := .split 7 0x80a3a051a341a041504154a1a471 3 7 (-20791561235030) box27686_14_gram131 box27686_14_gram132
private theorem box27686_14_gram130_checked : box27686_14_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram129_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram130_run box27686_14_gram130_left_eq box27686_14_gram130_right_eq box27686_14_gram131_checked box27686_14_gram132_checked

private def box27686_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram129_right.bind (run row27686Orientation.signs 5 0x80a3a051a341a041a471))).map Grid.toRows)
private def box27686_14_gram133_run0 : Option (Grid 12) := box27686_14_gram133_run0Rows.map Grid.ofRows
private theorem box27686_14_gram133_run0_eq : (box27686_14_gram129_right.bind (run row27686Orientation.signs 5 0x80a3a051a341a041a471)) = box27686_14_gram133_run0 := by decide +kernel

private theorem box27686_14_gram133_run : box27686_14_gram129_right.bind (run row27686Orientation.signs 5 0x80a3a051a341a041a471) = box27686_14_gram133_run0 :=
  box27686_14_gram133_run0_eq

private def box27686_14_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram133_run0 0 0 3 7 (-20791561235030) false).map Grid.toRows)
private def box27686_14_gram133_left : Option (Grid 12) := box27686_14_gram133_leftRows.map Grid.ofRows
private theorem box27686_14_gram133_left_eq : splitChild? row27686Orientation.signs box27686_14_gram133_run0 0 0 3 7 (-20791561235030) false = box27686_14_gram133_left := by decide +kernel

private def box27686_14_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram133_run0 0 0 3 7 (-20791561235030) true).map Grid.toRows)
private def box27686_14_gram133_right : Option (Grid 12) := box27686_14_gram133_rightRows.map Grid.ofRows
private theorem box27686_14_gram133_right_eq : splitChild? row27686Orientation.signs box27686_14_gram133_run0 0 0 3 7 (-20791561235030) true = box27686_14_gram133_right := by decide +kernel

private def box27686_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram133_left.bind (run row27686Orientation.signs 32 0x71a9a9b89873ba81b19887a3b19398738173b398a38787a398739870a38787a3a38787a3a38787a3a387879391739870a940974087a3879390738091a341a04140319870974087a39173907343717031))).map Grid.toRows)
private def box27686_14_gram134_run0 : Option (Grid 12) := box27686_14_gram134_run0Rows.map Grid.ofRows
private theorem box27686_14_gram134_run0_eq : (box27686_14_gram133_left.bind (run row27686Orientation.signs 32 0x71a9a9b89873ba81b19887a3b19398738173b398a38787a398739870a38787a3a38787a3a38787a3a387879391739870a940974087a3879390738091a341a04140319870974087a39173907343717031)) = box27686_14_gram134_run0 := by decide +kernel

private def box27686_14_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram134_run0.bind (run row27686Orientation.signs 8 0x71a9a9b89873ba81b19887a3b1939873))).map Grid.toRows)
private def box27686_14_gram134_run32 : Option (Grid 12) := box27686_14_gram134_run32Rows.map Grid.ofRows
private theorem box27686_14_gram134_run32_eq : (box27686_14_gram134_run0.bind (run row27686Orientation.signs 8 0x71a9a9b89873ba81b19887a3b1939873)) = box27686_14_gram134_run32 := by decide +kernel

private theorem box27686_14_gram134_run : box27686_14_gram133_left.bind (run row27686Orientation.signs 40 0x71a9a9b89873ba81b19887a3b19398738173b398a38787a398739870a38787a3a38787a3a38787a3a387879391739870a940974087a3879390738091a341a04140319870974087a39173907343717031) = box27686_14_gram134_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x71a9a9b89873ba81b19887a3b19398738173b398a38787a398739870a38787a3a38787a3a38787a3a387879391739870a940974087a3879390738091a341a04140319870974087a39173907343717031 box27686_14_gram134_run0_eq (box27686_14_gram134_run32_eq)

def box27686_14_gram134 : Tree 12 := .close 40 0x71a9a9b89873ba81b19887a3b19398738173b398a38787a398739870a38787a3a38787a3a38787a3a387879391739870a940974087a3879390738091a341a04140319870974087a39173907343717031
private theorem box27686_14_gram134_checked : box27686_14_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram133_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram134_run (by decide +kernel)

private theorem box27686_14_gram135_run : box27686_14_gram133_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram133_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram133_right

private def box27686_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram133_right 0 0 1 7 (-148617386513094) false).map Grid.toRows)
private def box27686_14_gram135_left : Option (Grid 12) := box27686_14_gram135_leftRows.map Grid.ofRows
private theorem box27686_14_gram135_left_eq : splitChild? row27686Orientation.signs box27686_14_gram133_right 0 0 1 7 (-148617386513094) false = box27686_14_gram135_left := by decide +kernel

private def box27686_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram133_right 0 0 1 7 (-148617386513094) true).map Grid.toRows)
private def box27686_14_gram135_right : Option (Grid 12) := box27686_14_gram135_rightRows.map Grid.ofRows
private theorem box27686_14_gram135_right_eq : splitChild? row27686Orientation.signs box27686_14_gram133_right 0 0 1 7 (-148617386513094) true = box27686_14_gram135_right := by decide +kernel

private def box27686_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram135_left.bind (run row27686Orientation.signs 23 0x9873985385b995b885a787a375a3b57395738573b7a8b398a387879398739870974087a3907375a1a37175317031))).map Grid.toRows)
private def box27686_14_gram136_run0 : Option (Grid 12) := box27686_14_gram136_run0Rows.map Grid.ofRows
private theorem box27686_14_gram136_run0_eq : (box27686_14_gram135_left.bind (run row27686Orientation.signs 23 0x9873985385b995b885a787a375a3b57395738573b7a8b398a387879398739870974087a3907375a1a37175317031)) = box27686_14_gram136_run0 := by decide +kernel

private theorem box27686_14_gram136_run : box27686_14_gram135_left.bind (run row27686Orientation.signs 23 0x9873985385b995b885a787a375a3b57395738573b7a8b398a387879398739870974087a3907375a1a37175317031) = box27686_14_gram136_run0 :=
  box27686_14_gram136_run0_eq

def box27686_14_gram136 : Tree 12 := .close 23 0x9873985385b995b885a787a375a3b57395738573b7a8b398a387879398739870974087a3907375a1a37175317031
private theorem box27686_14_gram136_checked : box27686_14_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram135_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram136_run (by decide +kernel)

private def box27686_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram135_right.bind (run row27686Orientation.signs 20 0x40a9a9b8a073ba81a940b198b193917381739073b39887939873a0419870974087a3a471a3717031))).map Grid.toRows)
private def box27686_14_gram137_run0 : Option (Grid 12) := box27686_14_gram137_run0Rows.map Grid.ofRows
private theorem box27686_14_gram137_run0_eq : (box27686_14_gram135_right.bind (run row27686Orientation.signs 20 0x40a9a9b8a073ba81a940b198b193917381739073b39887939873a0419870974087a3a471a3717031)) = box27686_14_gram137_run0 := by decide +kernel

private theorem box27686_14_gram137_run : box27686_14_gram135_right.bind (run row27686Orientation.signs 20 0x40a9a9b8a073ba81a940b198b193917381739073b39887939873a0419870974087a3a471a3717031) = box27686_14_gram137_run0 :=
  box27686_14_gram137_run0_eq

def box27686_14_gram137 : Tree 12 := .close 20 0x40a9a9b8a073ba81a940b198b193917381739073b39887939873a0419870974087a3a471a3717031
private theorem box27686_14_gram137_checked : box27686_14_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram135_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram137_run (by decide +kernel)

def box27686_14_gram135 : Tree 12 := .split 0 0x0 1 7 (-148617386513094) box27686_14_gram136 box27686_14_gram137
private theorem box27686_14_gram135_checked : box27686_14_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram133_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram135_run box27686_14_gram135_left_eq box27686_14_gram135_right_eq box27686_14_gram136_checked box27686_14_gram137_checked

def box27686_14_gram133 : Tree 12 := .split 5 0x80a3a051a341a041a471 3 7 (-20791561235030) box27686_14_gram134 box27686_14_gram135
private theorem box27686_14_gram133_checked : box27686_14_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram129_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram133_run box27686_14_gram133_left_eq box27686_14_gram133_right_eq box27686_14_gram134_checked box27686_14_gram135_checked

def box27686_14_gram129 : Tree 12 := .split 8 0x8091917340319740a974437197417031 1 10 (137029133327610) box27686_14_gram130 box27686_14_gram133
private theorem box27686_14_gram129_checked : box27686_14_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram128_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram129_run box27686_14_gram129_left_eq box27686_14_gram129_right_eq box27686_14_gram130_checked box27686_14_gram133_checked

private def box27686_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram128_right.bind (run row27686Orientation.signs 8 0x97409140a94197414031914343717031))).map Grid.toRows)
private def box27686_14_gram138_run0 : Option (Grid 12) := box27686_14_gram138_run0Rows.map Grid.ofRows
private theorem box27686_14_gram138_run0_eq : (box27686_14_gram128_right.bind (run row27686Orientation.signs 8 0x97409140a94197414031914343717031)) = box27686_14_gram138_run0 := by decide +kernel

private theorem box27686_14_gram138_run : box27686_14_gram128_right.bind (run row27686Orientation.signs 8 0x97409140a94197414031914343717031) = box27686_14_gram138_run0 :=
  box27686_14_gram138_run0_eq

private def box27686_14_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram138_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
private def box27686_14_gram138_left : Option (Grid 12) := box27686_14_gram138_leftRows.map Grid.ofRows
private theorem box27686_14_gram138_left_eq : splitChild? row27686Orientation.signs box27686_14_gram138_run0 0 0 1 10 (137029133327610) false = box27686_14_gram138_left := by decide +kernel

private def box27686_14_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram138_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
private def box27686_14_gram138_right : Option (Grid 12) := box27686_14_gram138_rightRows.map Grid.ofRows
private theorem box27686_14_gram138_right_eq : splitChild? row27686Orientation.signs box27686_14_gram138_run0 0 0 1 10 (137029133327610) true = box27686_14_gram138_right := by decide +kernel

private def box27686_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram138_left.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_14_gram139_run0 : Option (Grid 12) := box27686_14_gram139_run0Rows.map Grid.ofRows
private theorem box27686_14_gram139_run0_eq : (box27686_14_gram138_left.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_14_gram139_run0 := by decide +kernel

private theorem box27686_14_gram139_run : box27686_14_gram138_left.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_14_gram139_run0 :=
  box27686_14_gram139_run0_eq

private def box27686_14_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram139_run0 0 0 3 7 (-20791561235030) false).map Grid.toRows)
private def box27686_14_gram139_left : Option (Grid 12) := box27686_14_gram139_leftRows.map Grid.ofRows
private theorem box27686_14_gram139_left_eq : splitChild? row27686Orientation.signs box27686_14_gram139_run0 0 0 3 7 (-20791561235030) false = box27686_14_gram139_left := by decide +kernel

private def box27686_14_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram139_run0 0 0 3 7 (-20791561235030) true).map Grid.toRows)
private def box27686_14_gram139_right : Option (Grid 12) := box27686_14_gram139_rightRows.map Grid.ofRows
private theorem box27686_14_gram139_right_eq : splitChild? row27686Orientation.signs box27686_14_gram139_run0 0 0 3 7 (-20791561235030) true = box27686_14_gram139_right := by decide +kernel

private def box27686_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram139_left.bind (run row27686Orientation.signs 17 0x984080918471974080a38793849391739871a0414031974087a39143a37143717031))).map Grid.toRows)
private def box27686_14_gram140_run0 : Option (Grid 12) := box27686_14_gram140_run0Rows.map Grid.ofRows
private theorem box27686_14_gram140_run0_eq : (box27686_14_gram139_left.bind (run row27686Orientation.signs 17 0x984080918471974080a38793849391739871a0414031974087a39143a37143717031)) = box27686_14_gram140_run0 := by decide +kernel

private theorem box27686_14_gram140_run : box27686_14_gram139_left.bind (run row27686Orientation.signs 17 0x984080918471974080a38793849391739871a0414031974087a39143a37143717031) = box27686_14_gram140_run0 :=
  box27686_14_gram140_run0_eq

private def box27686_14_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram140_run0 0 0 1 7 (-125440880142128) false).map Grid.toRows)
private def box27686_14_gram140_left : Option (Grid 12) := box27686_14_gram140_leftRows.map Grid.ofRows
private theorem box27686_14_gram140_left_eq : splitChild? row27686Orientation.signs box27686_14_gram140_run0 0 0 1 7 (-125440880142128) false = box27686_14_gram140_left := by decide +kernel

private def box27686_14_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram140_run0 0 0 1 7 (-125440880142128) true).map Grid.toRows)
private def box27686_14_gram140_right : Option (Grid 12) := box27686_14_gram140_rightRows.map Grid.ofRows
private theorem box27686_14_gram140_right_eq : splitChild? row27686Orientation.signs box27686_14_gram140_run0 0 0 1 7 (-125440880142128) true = box27686_14_gram140_right := by decide +kernel

private def box27686_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram140_left.bind (run row27686Orientation.signs 13 0xa09790a4a094a08480a38493a983a083a4718471a37143717031))).map Grid.toRows)
private def box27686_14_gram141_run0 : Option (Grid 12) := box27686_14_gram141_run0Rows.map Grid.ofRows
private theorem box27686_14_gram141_run0_eq : (box27686_14_gram140_left.bind (run row27686Orientation.signs 13 0xa09790a4a094a08480a38493a983a083a4718471a37143717031)) = box27686_14_gram141_run0 := by decide +kernel

private theorem box27686_14_gram141_run : box27686_14_gram140_left.bind (run row27686Orientation.signs 13 0xa09790a4a094a08480a38493a983a083a4718471a37143717031) = box27686_14_gram141_run0 :=
  box27686_14_gram141_run0_eq

def box27686_14_gram141 : Tree 12 := .close 13 0xa09790a4a094a08480a38493a983a083a4718471a37143717031
private theorem box27686_14_gram141_checked : box27686_14_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram140_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram141_run (by decide +kernel)

private def box27686_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram140_right.bind (run row27686Orientation.signs 3 0x73a88793a371))).map Grid.toRows)
private def box27686_14_gram142_run0 : Option (Grid 12) := box27686_14_gram142_run0Rows.map Grid.ofRows
private theorem box27686_14_gram142_run0_eq : (box27686_14_gram140_right.bind (run row27686Orientation.signs 3 0x73a88793a371)) = box27686_14_gram142_run0 := by decide +kernel

private theorem box27686_14_gram142_run : box27686_14_gram140_right.bind (run row27686Orientation.signs 3 0x73a88793a371) = box27686_14_gram142_run0 :=
  box27686_14_gram142_run0_eq

def box27686_14_gram142 : Tree 12 := .close 3 0x73a88793a371
private theorem box27686_14_gram142_checked : box27686_14_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram140_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram142_run (by decide +kernel)

def box27686_14_gram140 : Tree 12 := .split 17 0x984080918471974080a38793849391739871a0414031974087a39143a37143717031 1 7 (-125440880142128) box27686_14_gram141 box27686_14_gram142
private theorem box27686_14_gram140_checked : box27686_14_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram139_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram140_run box27686_14_gram140_left_eq box27686_14_gram140_right_eq box27686_14_gram141_checked box27686_14_gram142_checked

private def box27686_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram139_right.bind (run row27686Orientation.signs 7 0x91738091974087a39173a3717031))).map Grid.toRows)
private def box27686_14_gram143_run0 : Option (Grid 12) := box27686_14_gram143_run0Rows.map Grid.ofRows
private theorem box27686_14_gram143_run0_eq : (box27686_14_gram139_right.bind (run row27686Orientation.signs 7 0x91738091974087a39173a3717031)) = box27686_14_gram143_run0 := by decide +kernel

private theorem box27686_14_gram143_run : box27686_14_gram139_right.bind (run row27686Orientation.signs 7 0x91738091974087a39173a3717031) = box27686_14_gram143_run0 :=
  box27686_14_gram143_run0_eq

private def box27686_14_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram143_run0 0 0 1 7 (-125440880142128) false).map Grid.toRows)
private def box27686_14_gram143_left : Option (Grid 12) := box27686_14_gram143_leftRows.map Grid.ofRows
private theorem box27686_14_gram143_left_eq : splitChild? row27686Orientation.signs box27686_14_gram143_run0 0 0 1 7 (-125440880142128) false = box27686_14_gram143_left := by decide +kernel

private def box27686_14_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram143_run0 0 0 1 7 (-125440880142128) true).map Grid.toRows)
private def box27686_14_gram143_right : Option (Grid 12) := box27686_14_gram143_rightRows.map Grid.ofRows
private theorem box27686_14_gram143_right_eq : splitChild? row27686Orientation.signs box27686_14_gram143_run0 0 0 1 7 (-125440880142128) true = box27686_14_gram143_right := by decide +kernel

private def box27686_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram143_left.bind (run row27686Orientation.signs 16 0xa983a34198a0a490a370a940a094a983a083907380739871a471a37143717031))).map Grid.toRows)
private def box27686_14_gram144_run0 : Option (Grid 12) := box27686_14_gram144_run0Rows.map Grid.ofRows
private theorem box27686_14_gram144_run0_eq : (box27686_14_gram143_left.bind (run row27686Orientation.signs 16 0xa983a34198a0a490a370a940a094a983a083907380739871a471a37143717031)) = box27686_14_gram144_run0 := by decide +kernel

private theorem box27686_14_gram144_run : box27686_14_gram143_left.bind (run row27686Orientation.signs 16 0xa983a34198a0a490a370a940a094a983a083907380739871a471a37143717031) = box27686_14_gram144_run0 :=
  box27686_14_gram144_run0_eq

def box27686_14_gram144 : Tree 12 := .close 16 0xa983a34198a0a490a370a940a094a983a083907380739871a471a37143717031
private theorem box27686_14_gram144_checked : box27686_14_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram143_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram144_run (by decide +kernel)

private def box27686_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram143_right.bind (run row27686Orientation.signs 16 0xa094a0848493a98398738073984087a380a38493a0739871a471a37143717031))).map Grid.toRows)
private def box27686_14_gram145_run0 : Option (Grid 12) := box27686_14_gram145_run0Rows.map Grid.ofRows
private theorem box27686_14_gram145_run0_eq : (box27686_14_gram143_right.bind (run row27686Orientation.signs 16 0xa094a0848493a98398738073984087a380a38493a0739871a471a37143717031)) = box27686_14_gram145_run0 := by decide +kernel

private theorem box27686_14_gram145_run : box27686_14_gram143_right.bind (run row27686Orientation.signs 16 0xa094a0848493a98398738073984087a380a38493a0739871a471a37143717031) = box27686_14_gram145_run0 :=
  box27686_14_gram145_run0_eq

def box27686_14_gram145 : Tree 12 := .close 16 0xa094a0848493a98398738073984087a380a38493a0739871a471a37143717031
private theorem box27686_14_gram145_checked : box27686_14_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram143_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram145_run (by decide +kernel)

def box27686_14_gram143 : Tree 12 := .split 7 0x91738091974087a39173a3717031 1 7 (-125440880142128) box27686_14_gram144 box27686_14_gram145
private theorem box27686_14_gram143_checked : box27686_14_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram139_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram143_run box27686_14_gram143_left_eq box27686_14_gram143_right_eq box27686_14_gram144_checked box27686_14_gram145_checked

def box27686_14_gram139 : Tree 12 := .split 2 0xa041a471 3 7 (-20791561235030) box27686_14_gram140 box27686_14_gram143
private theorem box27686_14_gram139_checked : box27686_14_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram138_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram139_run box27686_14_gram139_left_eq box27686_14_gram139_right_eq box27686_14_gram140_checked box27686_14_gram143_checked

private def box27686_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram138_right.bind (run row27686Orientation.signs 5 0x987187a3a051a341a471))).map Grid.toRows)
private def box27686_14_gram146_run0 : Option (Grid 12) := box27686_14_gram146_run0Rows.map Grid.ofRows
private theorem box27686_14_gram146_run0_eq : (box27686_14_gram138_right.bind (run row27686Orientation.signs 5 0x987187a3a051a341a471)) = box27686_14_gram146_run0 := by decide +kernel

private theorem box27686_14_gram146_run : box27686_14_gram138_right.bind (run row27686Orientation.signs 5 0x987187a3a051a341a471) = box27686_14_gram146_run0 :=
  box27686_14_gram146_run0_eq

private def box27686_14_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram146_run0 0 0 3 7 (-20791561235030) false).map Grid.toRows)
private def box27686_14_gram146_left : Option (Grid 12) := box27686_14_gram146_leftRows.map Grid.ofRows
private theorem box27686_14_gram146_left_eq : splitChild? row27686Orientation.signs box27686_14_gram146_run0 0 0 3 7 (-20791561235030) false = box27686_14_gram146_left := by decide +kernel

private def box27686_14_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram146_run0 0 0 3 7 (-20791561235030) true).map Grid.toRows)
private def box27686_14_gram146_right : Option (Grid 12) := box27686_14_gram146_rightRows.map Grid.ofRows
private theorem box27686_14_gram146_right_eq : splitChild? row27686Orientation.signs box27686_14_gram146_run0 0 0 3 7 (-20791561235030) true = box27686_14_gram146_right := by decide +kernel

private def box27686_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram146_left.bind (run row27686Orientation.signs 20 0x9840879380919840914080a384939173907398718471a0414031974084a787a38793a37143717031))).map Grid.toRows)
private def box27686_14_gram147_run0 : Option (Grid 12) := box27686_14_gram147_run0Rows.map Grid.ofRows
private theorem box27686_14_gram147_run0_eq : (box27686_14_gram146_left.bind (run row27686Orientation.signs 20 0x9840879380919840914080a384939173907398718471a0414031974084a787a38793a37143717031)) = box27686_14_gram147_run0 := by decide +kernel

private theorem box27686_14_gram147_run : box27686_14_gram146_left.bind (run row27686Orientation.signs 20 0x9840879380919840914080a384939173907398718471a0414031974084a787a38793a37143717031) = box27686_14_gram147_run0 :=
  box27686_14_gram147_run0_eq

private def box27686_14_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram147_run0 0 0 1 7 (-125440880142128) false).map Grid.toRows)
private def box27686_14_gram147_left : Option (Grid 12) := box27686_14_gram147_leftRows.map Grid.ofRows
private theorem box27686_14_gram147_left_eq : splitChild? row27686Orientation.signs box27686_14_gram147_run0 0 0 1 7 (-125440880142128) false = box27686_14_gram147_left := by decide +kernel

private def box27686_14_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram147_run0 0 0 1 7 (-125440880142128) true).map Grid.toRows)
private def box27686_14_gram147_right : Option (Grid 12) := box27686_14_gram147_rightRows.map Grid.ofRows
private theorem box27686_14_gram147_right_eq : splitChild? row27686Orientation.signs box27686_14_gram147_run0 0 0 1 7 (-125440880142128) true = box27686_14_gram147_right := by decide +kernel

private def box27686_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram147_left.bind (run row27686Orientation.signs 20 0x71a9a9b89873ba819740b19887a3b1939173b398a3878793987381734031974087a3a37143717031))).map Grid.toRows)
private def box27686_14_gram148_run0 : Option (Grid 12) := box27686_14_gram148_run0Rows.map Grid.ofRows
private theorem box27686_14_gram148_run0_eq : (box27686_14_gram147_left.bind (run row27686Orientation.signs 20 0x71a9a9b89873ba819740b19887a3b1939173b398a3878793987381734031974087a3a37143717031)) = box27686_14_gram148_run0 := by decide +kernel

private theorem box27686_14_gram148_run : box27686_14_gram147_left.bind (run row27686Orientation.signs 20 0x71a9a9b89873ba819740b19887a3b1939173b398a3878793987381734031974087a3a37143717031) = box27686_14_gram148_run0 :=
  box27686_14_gram148_run0_eq

def box27686_14_gram148 : Tree 12 := .close 20 0x71a9a9b89873ba819740b19887a3b1939173b398a3878793987381734031974087a3a37143717031
private theorem box27686_14_gram148_checked : box27686_14_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram147_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram148_run (by decide +kernel)

private def box27686_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram147_right.bind (run row27686Orientation.signs 32 0xb265b57475b3b793b493b273b753b3a9a9b8b7a8b375b7949873b5735273ba81b7815471537197413270a94097409140b7a8b398b19875a38793b193987391738173a0739043a04140319740b39887a3987375a1a471a3714371734197317031))).map Grid.toRows)
private def box27686_14_gram149_run0 : Option (Grid 12) := box27686_14_gram149_run0Rows.map Grid.ofRows
private theorem box27686_14_gram149_run0_eq : (box27686_14_gram147_right.bind (run row27686Orientation.signs 32 0xb265b57475b3b793b493b273b753b3a9a9b8b7a8b375b7949873b5735273ba81b7815471537197413270a94097409140b7a8b398b19875a38793b193987391738173a0739043a04140319740b39887a3987375a1a471a3714371734197317031)) = box27686_14_gram149_run0 := by decide +kernel

private def box27686_14_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram149_run0.bind (run row27686Orientation.signs 16 0xb265b57475b3b793b493b273b753b3a9a9b8b7a8b375b7949873b5735273ba81))).map Grid.toRows)
private def box27686_14_gram149_run32 : Option (Grid 12) := box27686_14_gram149_run32Rows.map Grid.ofRows
private theorem box27686_14_gram149_run32_eq : (box27686_14_gram149_run0.bind (run row27686Orientation.signs 16 0xb265b57475b3b793b493b273b753b3a9a9b8b7a8b375b7949873b5735273ba81)) = box27686_14_gram149_run32 := by decide +kernel

private theorem box27686_14_gram149_run : box27686_14_gram147_right.bind (run row27686Orientation.signs 48 0xb265b57475b3b793b493b273b753b3a9a9b8b7a8b375b7949873b5735273ba81b7815471537197413270a94097409140b7a8b398b19875a38793b193987391738173a0739043a04140319740b39887a3987375a1a471a3714371734197317031) = box27686_14_gram149_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb265b57475b3b793b493b273b753b3a9a9b8b7a8b375b7949873b5735273ba81b7815471537197413270a94097409140b7a8b398b19875a38793b193987391738173a0739043a04140319740b39887a3987375a1a471a3714371734197317031 box27686_14_gram149_run0_eq (box27686_14_gram149_run32_eq)

def box27686_14_gram149 : Tree 12 := .close 48 0xb265b57475b3b793b493b273b753b3a9a9b8b7a8b375b7949873b5735273ba81b7815471537197413270a94097409140b7a8b398b19875a38793b193987391738173a0739043a04140319740b39887a3987375a1a471a3714371734197317031
private theorem box27686_14_gram149_checked : box27686_14_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram147_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram149_run (by decide +kernel)

def box27686_14_gram147 : Tree 12 := .split 20 0x9840879380919840914080a384939173907398718471a0414031974084a787a38793a37143717031 1 7 (-125440880142128) box27686_14_gram148 box27686_14_gram149
private theorem box27686_14_gram147_checked : box27686_14_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram146_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram147_run box27686_14_gram147_left_eq box27686_14_gram147_right_eq box27686_14_gram148_checked box27686_14_gram149_checked

private def box27686_14_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram146_right.bind (run row27686Orientation.signs 3 0x84a787a38793))).map Grid.toRows)
private def box27686_14_gram150_run0 : Option (Grid 12) := box27686_14_gram150_run0Rows.map Grid.ofRows
private theorem box27686_14_gram150_run0_eq : (box27686_14_gram146_right.bind (run row27686Orientation.signs 3 0x84a787a38793)) = box27686_14_gram150_run0 := by decide +kernel

private theorem box27686_14_gram150_run : box27686_14_gram146_right.bind (run row27686Orientation.signs 3 0x84a787a38793) = box27686_14_gram150_run0 :=
  box27686_14_gram150_run0_eq

private def box27686_14_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram150_run0 0 0 1 7 (-125440880142128) false).map Grid.toRows)
private def box27686_14_gram150_left : Option (Grid 12) := box27686_14_gram150_leftRows.map Grid.ofRows
private theorem box27686_14_gram150_left_eq : splitChild? row27686Orientation.signs box27686_14_gram150_run0 0 0 1 7 (-125440880142128) false = box27686_14_gram150_left := by decide +kernel

private def box27686_14_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram150_run0 0 0 1 7 (-125440880142128) true).map Grid.toRows)
private def box27686_14_gram150_right : Option (Grid 12) := box27686_14_gram150_rightRows.map Grid.ofRows
private theorem box27686_14_gram150_right_eq : splitChild? row27686Orientation.signs box27686_14_gram150_run0 0 0 1 7 (-125440880142128) true = box27686_14_gram150_right := by decide +kernel

private def box27686_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram150_left.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193b3989873527391733270a9409840974087a38493a0739073807375a1a4718471a3717031))).map Grid.toRows)
private def box27686_14_gram151_run0 : Option (Grid 12) := box27686_14_gram151_run0Rows.map Grid.ofRows
private theorem box27686_14_gram151_run0_eq : (box27686_14_gram150_left.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193b3989873527391733270a9409840974087a38493a0739073807375a1a4718471a3717031)) = box27686_14_gram151_run0 := by decide +kernel

private theorem box27686_14_gram151_run : box27686_14_gram150_left.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193b3989873527391733270a9409840974087a38493a0739073807375a1a4718471a3717031) = box27686_14_gram151_run0 :=
  box27686_14_gram151_run0_eq

def box27686_14_gram151 : Tree 12 := .close 30 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193b3989873527391733270a9409840974087a38493a0739073807375a1a4718471a3717031
private theorem box27686_14_gram151_checked : box27686_14_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram150_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram151_run (by decide +kernel)

private def box27686_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram150_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19352739173817390739740b39887939873a041403132709840974087a384939073807375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_14_gram152_run0 : Option (Grid 12) := box27686_14_gram152_run0Rows.map Grid.ofRows
private theorem box27686_14_gram152_run0_eq : (box27686_14_gram150_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19352739173817390739740b39887939873a041403132709840974087a384939073807375a1a4718471a37143717031)) = box27686_14_gram152_run0 := by decide +kernel

private def box27686_14_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram152_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b273))).map Grid.toRows)
private def box27686_14_gram152_run32 : Option (Grid 12) := box27686_14_gram152_run32Rows.map Grid.ofRows
private theorem box27686_14_gram152_run32_eq : (box27686_14_gram152_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b273)) = box27686_14_gram152_run32 := by decide +kernel

private theorem box27686_14_gram152_run : box27686_14_gram150_right.bind (run row27686Orientation.signs 36 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19352739173817390739740b39887939873a041403132709840974087a384939073807375a1a4718471a37143717031) = box27686_14_gram152_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19352739173817390739740b39887939873a041403132709840974087a384939073807375a1a4718471a37143717031 box27686_14_gram152_run0_eq (box27686_14_gram152_run32_eq)

def box27686_14_gram152 : Tree 12 := .close 36 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19352739173817390739740b39887939873a041403132709840974087a384939073807375a1a4718471a37143717031
private theorem box27686_14_gram152_checked : box27686_14_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram150_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram152_run (by decide +kernel)

def box27686_14_gram150 : Tree 12 := .split 3 0x84a787a38793 1 7 (-125440880142128) box27686_14_gram151 box27686_14_gram152
private theorem box27686_14_gram150_checked : box27686_14_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram146_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram150_run box27686_14_gram150_left_eq box27686_14_gram150_right_eq box27686_14_gram151_checked box27686_14_gram152_checked

def box27686_14_gram146 : Tree 12 := .split 5 0x987187a3a051a341a471 3 7 (-20791561235030) box27686_14_gram147 box27686_14_gram150
private theorem box27686_14_gram146_checked : box27686_14_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram138_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram146_run box27686_14_gram146_left_eq box27686_14_gram146_right_eq box27686_14_gram147_checked box27686_14_gram150_checked

def box27686_14_gram138 : Tree 12 := .split 8 0x97409140a94197414031914343717031 1 10 (137029133327610) box27686_14_gram139 box27686_14_gram146
private theorem box27686_14_gram138_checked : box27686_14_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram128_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram138_run box27686_14_gram138_left_eq box27686_14_gram138_right_eq box27686_14_gram139_checked box27686_14_gram146_checked

def box27686_14_gram128 : Tree 12 := .split 2 0x95414375 1 7 (-137029133327611) box27686_14_gram129 box27686_14_gram138
theorem box27686_14_gram128_checked : box27686_14_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram127_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram128_run box27686_14_gram128_left_eq box27686_14_gram128_right_eq box27686_14_gram129_checked box27686_14_gram138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
