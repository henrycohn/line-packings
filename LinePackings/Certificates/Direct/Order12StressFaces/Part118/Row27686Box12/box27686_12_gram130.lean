module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram129_left.bind (run row27686Orientation.signs 1 0x9541))).map Grid.toRows)
private def box27686_12_gram130_run0 : Option (Grid 12) := box27686_12_gram130_run0Rows.map Grid.ofRows
private theorem box27686_12_gram130_run0_eq : (box27686_12_gram129_left.bind (run row27686Orientation.signs 1 0x9541)) = box27686_12_gram130_run0 := by decide +kernel

private theorem box27686_12_gram130_run : box27686_12_gram129_left.bind (run row27686Orientation.signs 1 0x9541) = box27686_12_gram130_run0 :=
  box27686_12_gram130_run0_eq

private def box27686_12_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram130_run0 0 0 1 7 (-136392300865727) false).map Grid.toRows)
private def box27686_12_gram130_left : Option (Grid 12) := box27686_12_gram130_leftRows.map Grid.ofRows
private theorem box27686_12_gram130_left_eq : splitChild? row27686Orientation.signs box27686_12_gram130_run0 0 0 1 7 (-136392300865727) false = box27686_12_gram130_left := by decide +kernel

private def box27686_12_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram130_run0 0 0 1 7 (-136392300865727) true).map Grid.toRows)
private def box27686_12_gram130_right : Option (Grid 12) := box27686_12_gram130_rightRows.map Grid.ofRows
private theorem box27686_12_gram130_right_eq : splitChild? row27686Orientation.signs box27686_12_gram130_run0 0 0 1 7 (-136392300865727) true = box27686_12_gram130_right := by decide +kernel

private def box27686_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram130_left.bind (run row27686Orientation.signs 12 0x80919831917390739740907397409140a941403143717031))).map Grid.toRows)
private def box27686_12_gram131_run0 : Option (Grid 12) := box27686_12_gram131_run0Rows.map Grid.ofRows
private theorem box27686_12_gram131_run0_eq : (box27686_12_gram130_left.bind (run row27686Orientation.signs 12 0x80919831917390739740907397409140a941403143717031)) = box27686_12_gram131_run0 := by decide +kernel

private theorem box27686_12_gram131_run : box27686_12_gram130_left.bind (run row27686Orientation.signs 12 0x80919831917390739740907397409140a941403143717031) = box27686_12_gram131_run0 :=
  box27686_12_gram131_run0_eq

private def box27686_12_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram131_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram131_left : Option (Grid 12) := box27686_12_gram131_leftRows.map Grid.ofRows
private theorem box27686_12_gram131_left_eq : splitChild? row27686Orientation.signs box27686_12_gram131_run0 0 0 1 10 (136392300865726) false = box27686_12_gram131_left := by decide +kernel

private def box27686_12_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram131_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram131_right : Option (Grid 12) := box27686_12_gram131_rightRows.map Grid.ofRows
private theorem box27686_12_gram131_right_eq : splitChild? row27686Orientation.signs box27686_12_gram131_run0 0 0 1 10 (136392300865726) true = box27686_12_gram131_right := by decide +kernel

private def box27686_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram131_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a983a341a490984084a787a380a387938493a983a341a490984084a787938493a983a341a490987087a380a3a983a341a490987087a380a3a983a341a490a983a341a490a983a341a490a983a341a490a940a983a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_12_gram132_run0 : Option (Grid 12) := box27686_12_gram132_run0Rows.map Grid.ofRows
private theorem box27686_12_gram132_run0_eq : (box27686_12_gram131_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a983a341a490984084a787a380a387938493a983a341a490984084a787938493a983a341a490987087a380a3a983a341a490987087a380a3a983a341a490a983a341a490a983a341a490a983a341a490a940a983a051a341a041504154a1a471)) = box27686_12_gram132_run0 := by decide +kernel

private def box27686_12_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram132_run0.bind (run row27686Orientation.signs 19 0xa09790a4a094a983a341a490984084a787a380a387938493a983a341a490984084a787938493))).map Grid.toRows)
private def box27686_12_gram132_run32 : Option (Grid 12) := box27686_12_gram132_run32Rows.map Grid.ofRows
private theorem box27686_12_gram132_run32_eq : (box27686_12_gram132_run0.bind (run row27686Orientation.signs 19 0xa09790a4a094a983a341a490984084a787a380a387938493a983a341a490984084a787938493)) = box27686_12_gram132_run32 := by decide +kernel

private theorem box27686_12_gram132_run : box27686_12_gram131_left.bind (run row27686Orientation.signs 51 0xa09790a4a094a983a341a490984084a787a380a387938493a983a341a490984084a787938493a983a341a490987087a380a3a983a341a490987087a380a3a983a341a490a983a341a490a983a341a490a983a341a490a940a983a051a341a041504154a1a471) = box27686_12_gram132_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xa09790a4a094a983a341a490984084a787a380a387938493a983a341a490984084a787938493a983a341a490987087a380a3a983a341a490987087a380a3a983a341a490a983a341a490a983a341a490a983a341a490a940a983a051a341a041504154a1a471 box27686_12_gram132_run0_eq (box27686_12_gram132_run32_eq)

def box27686_12_gram132 : Tree 12 := .close 51 0xa09790a4a094a983a341a490984084a787a380a387938493a983a341a490984084a787938493a983a341a490987087a380a3a983a341a490987087a380a3a983a341a490a983a341a490a983a341a490a983a341a490a940a983a051a341a041504154a1a471
private theorem box27686_12_gram132_checked : box27686_12_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram131_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram132_run (by decide +kernel)

private def box27686_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram131_right.bind (run row27686Orientation.signs 6 0x987087a380a3a341a041a471))).map Grid.toRows)
private def box27686_12_gram133_run0 : Option (Grid 12) := box27686_12_gram133_run0Rows.map Grid.ofRows
private theorem box27686_12_gram133_run0_eq : (box27686_12_gram131_right.bind (run row27686Orientation.signs 6 0x987087a380a3a341a041a471)) = box27686_12_gram133_run0 := by decide +kernel

private theorem box27686_12_gram133_run : box27686_12_gram131_right.bind (run row27686Orientation.signs 6 0x987087a380a3a341a041a471) = box27686_12_gram133_run0 :=
  box27686_12_gram133_run0_eq

private def box27686_12_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram133_run0 0 0 3 7 (-21694348053361) false).map Grid.toRows)
private def box27686_12_gram133_left : Option (Grid 12) := box27686_12_gram133_leftRows.map Grid.ofRows
private theorem box27686_12_gram133_left_eq : splitChild? row27686Orientation.signs box27686_12_gram133_run0 0 0 3 7 (-21694348053361) false = box27686_12_gram133_left := by decide +kernel

private def box27686_12_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram133_run0 0 0 3 7 (-21694348053361) true).map Grid.toRows)
private def box27686_12_gram133_right : Option (Grid 12) := box27686_12_gram133_rightRows.map Grid.ofRows
private theorem box27686_12_gram133_right_eq : splitChild? row27686Orientation.signs box27686_12_gram133_run0 0 0 3 7 (-21694348053361) true = box27686_12_gram133_right := by decide +kernel

private def box27686_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram133_left.bind (run row27686Orientation.signs 32 0x40a9a9b8ba73a9739873a073b7a8b398a38787a3ba83a983b78397839873b398a38787a398739870a38787a3a38787a3a38787a3879398709740a38787a387938091a34140319870974087a3879391739073a37143717031))).map Grid.toRows)
private def box27686_12_gram134_run0 : Option (Grid 12) := box27686_12_gram134_run0Rows.map Grid.ofRows
private theorem box27686_12_gram134_run0_eq : (box27686_12_gram133_left.bind (run row27686Orientation.signs 32 0x40a9a9b8ba73a9739873a073b7a8b398a38787a3ba83a983b78397839873b398a38787a398739870a38787a3a38787a3a38787a3879398709740a38787a387938091a34140319870974087a3879391739073a37143717031)) = box27686_12_gram134_run0 := by decide +kernel

private def box27686_12_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram134_run0.bind (run row27686Orientation.signs 12 0x40a9a9b8ba73a9739873a073b7a8b398a38787a3ba83a983))).map Grid.toRows)
private def box27686_12_gram134_run32 : Option (Grid 12) := box27686_12_gram134_run32Rows.map Grid.ofRows
private theorem box27686_12_gram134_run32_eq : (box27686_12_gram134_run0.bind (run row27686Orientation.signs 12 0x40a9a9b8ba73a9739873a073b7a8b398a38787a3ba83a983)) = box27686_12_gram134_run32 := by decide +kernel

private theorem box27686_12_gram134_run : box27686_12_gram133_left.bind (run row27686Orientation.signs 44 0x40a9a9b8ba73a9739873a073b7a8b398a38787a3ba83a983b78397839873b398a38787a398739870a38787a3a38787a3a38787a3879398709740a38787a387938091a34140319870974087a3879391739073a37143717031) = box27686_12_gram134_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x40a9a9b8ba73a9739873a073b7a8b398a38787a3ba83a983b78397839873b398a38787a398739870a38787a3a38787a3a38787a3879398709740a38787a387938091a34140319870974087a3879391739073a37143717031 box27686_12_gram134_run0_eq (box27686_12_gram134_run32_eq)

def box27686_12_gram134 : Tree 12 := .close 44 0x40a9a9b8ba73a9739873a073b7a8b398a38787a3ba83a983b78397839873b398a38787a398739870a38787a3a38787a3a38787a3879398709740a38787a387938091a34140319870974087a3879391739073a37143717031
private theorem box27686_12_gram134_checked : box27686_12_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram133_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram134_run (by decide +kernel)

private theorem box27686_12_gram135_run : box27686_12_gram133_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram133_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram133_right

private def box27686_12_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram133_right 0 0 1 7 (-148025120143702) false).map Grid.toRows)
private def box27686_12_gram135_left : Option (Grid 12) := box27686_12_gram135_leftRows.map Grid.ofRows
private theorem box27686_12_gram135_left_eq : splitChild? row27686Orientation.signs box27686_12_gram133_right 0 0 1 7 (-148025120143702) false = box27686_12_gram135_left := by decide +kernel

private def box27686_12_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram133_right 0 0 1 7 (-148025120143702) true).map Grid.toRows)
private def box27686_12_gram135_right : Option (Grid 12) := box27686_12_gram135_rightRows.map Grid.ofRows
private theorem box27686_12_gram135_right_eq : splitChild? row27686Orientation.signs box27686_12_gram133_right 0 0 1 7 (-148025120143702) true = box27686_12_gram135_right := by decide +kernel

private def box27686_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram135_left.bind (run row27686Orientation.signs 21 0x985385b995b885a787a375a3b57395738573b7a8b398a387879398739870974087a375a1a37175317031))).map Grid.toRows)
private def box27686_12_gram136_run0 : Option (Grid 12) := box27686_12_gram136_run0Rows.map Grid.ofRows
private theorem box27686_12_gram136_run0_eq : (box27686_12_gram135_left.bind (run row27686Orientation.signs 21 0x985385b995b885a787a375a3b57395738573b7a8b398a387879398739870974087a375a1a37175317031)) = box27686_12_gram136_run0 := by decide +kernel

private theorem box27686_12_gram136_run : box27686_12_gram135_left.bind (run row27686Orientation.signs 21 0x985385b995b885a787a375a3b57395738573b7a8b398a387879398739870974087a375a1a37175317031) = box27686_12_gram136_run0 :=
  box27686_12_gram136_run0_eq

def box27686_12_gram136 : Tree 12 := .close 21 0x985385b995b885a787a375a3b57395738573b7a8b398a387879398739870974087a375a1a37175317031
private theorem box27686_12_gram136_checked : box27686_12_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram135_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram136_run (by decide +kernel)

private def box27686_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram135_right.bind (run row27686Orientation.signs 24 0x40a9a9b89873a073ba81b198a38787a38793b1939740b398a38787939873917340319870974087a3a471a37143717031))).map Grid.toRows)
private def box27686_12_gram137_run0 : Option (Grid 12) := box27686_12_gram137_run0Rows.map Grid.ofRows
private theorem box27686_12_gram137_run0_eq : (box27686_12_gram135_right.bind (run row27686Orientation.signs 24 0x40a9a9b89873a073ba81b198a38787a38793b1939740b398a38787939873917340319870974087a3a471a37143717031)) = box27686_12_gram137_run0 := by decide +kernel

private theorem box27686_12_gram137_run : box27686_12_gram135_right.bind (run row27686Orientation.signs 24 0x40a9a9b89873a073ba81b198a38787a38793b1939740b398a38787939873917340319870974087a3a471a37143717031) = box27686_12_gram137_run0 :=
  box27686_12_gram137_run0_eq

def box27686_12_gram137 : Tree 12 := .close 24 0x40a9a9b89873a073ba81b198a38787a38793b1939740b398a38787939873917340319870974087a3a471a37143717031
private theorem box27686_12_gram137_checked : box27686_12_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram135_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram137_run (by decide +kernel)

def box27686_12_gram135 : Tree 12 := .split 0 0x0 1 7 (-148025120143702) box27686_12_gram136 box27686_12_gram137
private theorem box27686_12_gram135_checked : box27686_12_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram133_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram135_run box27686_12_gram135_left_eq box27686_12_gram135_right_eq box27686_12_gram136_checked box27686_12_gram137_checked

def box27686_12_gram133 : Tree 12 := .split 6 0x987087a380a3a341a041a471 3 7 (-21694348053361) box27686_12_gram134 box27686_12_gram135
private theorem box27686_12_gram133_checked : box27686_12_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram131_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram133_run box27686_12_gram133_left_eq box27686_12_gram133_right_eq box27686_12_gram134_checked box27686_12_gram135_checked

def box27686_12_gram131 : Tree 12 := .split 12 0x80919831917390739740907397409140a941403143717031 1 10 (136392300865726) box27686_12_gram132 box27686_12_gram133
private theorem box27686_12_gram131_checked : box27686_12_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram130_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram131_run box27686_12_gram131_left_eq box27686_12_gram131_right_eq box27686_12_gram132_checked box27686_12_gram133_checked

private def box27686_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram130_right.bind (run row27686Orientation.signs 8 0x97409140a94197414031914343717031))).map Grid.toRows)
private def box27686_12_gram138_run0 : Option (Grid 12) := box27686_12_gram138_run0Rows.map Grid.ofRows
private theorem box27686_12_gram138_run0_eq : (box27686_12_gram130_right.bind (run row27686Orientation.signs 8 0x97409140a94197414031914343717031)) = box27686_12_gram138_run0 := by decide +kernel

private theorem box27686_12_gram138_run : box27686_12_gram130_right.bind (run row27686Orientation.signs 8 0x97409140a94197414031914343717031) = box27686_12_gram138_run0 :=
  box27686_12_gram138_run0_eq

private def box27686_12_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram138_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram138_left : Option (Grid 12) := box27686_12_gram138_leftRows.map Grid.ofRows
private theorem box27686_12_gram138_left_eq : splitChild? row27686Orientation.signs box27686_12_gram138_run0 0 0 1 10 (136392300865726) false = box27686_12_gram138_left := by decide +kernel

private def box27686_12_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram138_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram138_right : Option (Grid 12) := box27686_12_gram138_rightRows.map Grid.ofRows
private theorem box27686_12_gram138_right_eq : splitChild? row27686Orientation.signs box27686_12_gram138_run0 0 0 1 10 (136392300865726) true = box27686_12_gram138_right := by decide +kernel

private def box27686_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram138_left.bind (run row27686Orientation.signs 5 0xa051a041504154a1a471))).map Grid.toRows)
private def box27686_12_gram139_run0 : Option (Grid 12) := box27686_12_gram139_run0Rows.map Grid.ofRows
private theorem box27686_12_gram139_run0_eq : (box27686_12_gram138_left.bind (run row27686Orientation.signs 5 0xa051a041504154a1a471)) = box27686_12_gram139_run0 := by decide +kernel

private theorem box27686_12_gram139_run : box27686_12_gram138_left.bind (run row27686Orientation.signs 5 0xa051a041504154a1a471) = box27686_12_gram139_run0 :=
  box27686_12_gram139_run0_eq

private def box27686_12_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram139_run0 0 0 3 7 (-21694348053361) false).map Grid.toRows)
private def box27686_12_gram139_left : Option (Grid 12) := box27686_12_gram139_leftRows.map Grid.ofRows
private theorem box27686_12_gram139_left_eq : splitChild? row27686Orientation.signs box27686_12_gram139_run0 0 0 3 7 (-21694348053361) false = box27686_12_gram139_left := by decide +kernel

private def box27686_12_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram139_run0 0 0 3 7 (-21694348053361) true).map Grid.toRows)
private def box27686_12_gram139_right : Option (Grid 12) := box27686_12_gram139_rightRows.map Grid.ofRows
private theorem box27686_12_gram139_right_eq : splitChild? row27686Orientation.signs box27686_12_gram139_run0 0 0 3 7 (-21694348053361) true = box27686_12_gram139_right := by decide +kernel

private def box27686_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram139_left.bind (run row27686Orientation.signs 26 0x73a88793a341a490a940984080a38493a983a083809198718471a341974084a7879391739871a0414031974087a3a37143717031))).map Grid.toRows)
private def box27686_12_gram140_run0 : Option (Grid 12) := box27686_12_gram140_run0Rows.map Grid.ofRows
private theorem box27686_12_gram140_run0_eq : (box27686_12_gram139_left.bind (run row27686Orientation.signs 26 0x73a88793a341a490a940984080a38493a983a083809198718471a341974084a7879391739871a0414031974087a3a37143717031)) = box27686_12_gram140_run0 := by decide +kernel

private theorem box27686_12_gram140_run : box27686_12_gram139_left.bind (run row27686Orientation.signs 26 0x73a88793a341a490a940984080a38493a983a083809198718471a341974084a7879391739871a0414031974087a3a37143717031) = box27686_12_gram140_run0 :=
  box27686_12_gram140_run0_eq

def box27686_12_gram140 : Tree 12 := .close 26 0x73a88793a341a490a940984080a38493a983a083809198718471a341974084a7879391739871a0414031974087a3a37143717031
private theorem box27686_12_gram140_checked : box27686_12_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram139_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram140_run (by decide +kernel)

private def box27686_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram139_right.bind (run row27686Orientation.signs 32 0x87a3849380738471a341a490984087a38493a98380738471a341a49087a3a983a341a4909840a9838471a341a490984087a38493a983a341a49098408493a983a3419840849380918471917384a7879390739871a940974087a380a391739073a3717031))).map Grid.toRows)
private def box27686_12_gram141_run0 : Option (Grid 12) := box27686_12_gram141_run0Rows.map Grid.ofRows
private theorem box27686_12_gram141_run0_eq : (box27686_12_gram139_right.bind (run row27686Orientation.signs 32 0x87a3849380738471a341a490984087a38493a98380738471a341a49087a3a983a341a4909840a9838471a341a490984087a38493a983a341a49098408493a983a3419840849380918471917384a7879390739871a940974087a380a391739073a3717031)) = box27686_12_gram141_run0 := by decide +kernel

private def box27686_12_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram141_run0.bind (run row27686Orientation.signs 18 0x87a3849380738471a341a490984087a38493a98380738471a341a49087a3a983a341a490))).map Grid.toRows)
private def box27686_12_gram141_run32 : Option (Grid 12) := box27686_12_gram141_run32Rows.map Grid.ofRows
private theorem box27686_12_gram141_run32_eq : (box27686_12_gram141_run0.bind (run row27686Orientation.signs 18 0x87a3849380738471a341a490984087a38493a98380738471a341a49087a3a983a341a490)) = box27686_12_gram141_run32 := by decide +kernel

private theorem box27686_12_gram141_run : box27686_12_gram139_right.bind (run row27686Orientation.signs 50 0x87a3849380738471a341a490984087a38493a98380738471a341a49087a3a983a341a4909840a9838471a341a490984087a38493a983a341a49098408493a983a3419840849380918471917384a7879390739871a940974087a380a391739073a3717031) = box27686_12_gram141_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x87a3849380738471a341a490984087a38493a98380738471a341a49087a3a983a341a4909840a9838471a341a490984087a38493a983a341a49098408493a983a3419840849380918471917384a7879390739871a940974087a380a391739073a3717031 box27686_12_gram141_run0_eq (box27686_12_gram141_run32_eq)

private def box27686_12_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram141_run32 0 0 1 7 (-124759481587752) false).map Grid.toRows)
private def box27686_12_gram141_left : Option (Grid 12) := box27686_12_gram141_leftRows.map Grid.ofRows
private theorem box27686_12_gram141_left_eq : splitChild? row27686Orientation.signs box27686_12_gram141_run32 0 0 1 7 (-124759481587752) false = box27686_12_gram141_left := by decide +kernel

private def box27686_12_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram141_run32 0 0 1 7 (-124759481587752) true).map Grid.toRows)
private def box27686_12_gram141_right : Option (Grid 12) := box27686_12_gram141_rightRows.map Grid.ofRows
private theorem box27686_12_gram141_right_eq : splitChild? row27686Orientation.signs box27686_12_gram141_run32 0 0 1 7 (-124759481587752) true = box27686_12_gram141_right := by decide +kernel

private def box27686_12_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram141_left.bind (run row27686Orientation.signs 13 0xa094a08480a38493a983a0839073a4718471a371437170319840))).map Grid.toRows)
private def box27686_12_gram142_run0 : Option (Grid 12) := box27686_12_gram142_run0Rows.map Grid.ofRows
private theorem box27686_12_gram142_run0_eq : (box27686_12_gram141_left.bind (run row27686Orientation.signs 13 0xa094a08480a38493a983a0839073a4718471a371437170319840)) = box27686_12_gram142_run0 := by decide +kernel

private theorem box27686_12_gram142_run : box27686_12_gram141_left.bind (run row27686Orientation.signs 13 0xa094a08480a38493a983a0839073a4718471a371437170319840) = box27686_12_gram142_run0 :=
  box27686_12_gram142_run0_eq

def box27686_12_gram142 : Tree 12 := .close 13 0xa094a08480a38493a983a0839073a4718471a371437170319840
private theorem box27686_12_gram142_checked : box27686_12_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram141_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram142_run (by decide +kernel)

private def box27686_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram141_right.bind (run row27686Orientation.signs 3 0x73a88793a371))).map Grid.toRows)
private def box27686_12_gram143_run0 : Option (Grid 12) := box27686_12_gram143_run0Rows.map Grid.ofRows
private theorem box27686_12_gram143_run0_eq : (box27686_12_gram141_right.bind (run row27686Orientation.signs 3 0x73a88793a371)) = box27686_12_gram143_run0 := by decide +kernel

private theorem box27686_12_gram143_run : box27686_12_gram141_right.bind (run row27686Orientation.signs 3 0x73a88793a371) = box27686_12_gram143_run0 :=
  box27686_12_gram143_run0_eq

def box27686_12_gram143 : Tree 12 := .close 3 0x73a88793a371
private theorem box27686_12_gram143_checked : box27686_12_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram141_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram143_run (by decide +kernel)

def box27686_12_gram141 : Tree 12 := .split 50 0x87a3849380738471a341a490984087a38493a98380738471a341a49087a3a983a341a4909840a9838471a341a490984087a38493a983a341a49098408493a983a3419840849380918471917384a7879390739871a940974087a380a391739073a3717031 1 7 (-124759481587752) box27686_12_gram142 box27686_12_gram143
private theorem box27686_12_gram141_checked : box27686_12_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram139_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram141_run box27686_12_gram141_left_eq box27686_12_gram141_right_eq box27686_12_gram142_checked box27686_12_gram143_checked

def box27686_12_gram139 : Tree 12 := .split 5 0xa051a041504154a1a471 3 7 (-21694348053361) box27686_12_gram140 box27686_12_gram141
private theorem box27686_12_gram139_checked : box27686_12_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram138_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram139_run box27686_12_gram139_left_eq box27686_12_gram139_right_eq box27686_12_gram140_checked box27686_12_gram141_checked

private def box27686_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram138_right.bind (run row27686Orientation.signs 10 0x84a7879387a380a39871a341a04187a3a471a371))).map Grid.toRows)
private def box27686_12_gram144_run0 : Option (Grid 12) := box27686_12_gram144_run0Rows.map Grid.ofRows
private theorem box27686_12_gram144_run0_eq : (box27686_12_gram138_right.bind (run row27686Orientation.signs 10 0x84a7879387a380a39871a341a04187a3a471a371)) = box27686_12_gram144_run0 := by decide +kernel

private theorem box27686_12_gram144_run : box27686_12_gram138_right.bind (run row27686Orientation.signs 10 0x84a7879387a380a39871a341a04187a3a471a371) = box27686_12_gram144_run0 :=
  box27686_12_gram144_run0_eq

private def box27686_12_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram144_run0 0 0 3 7 (-21694348053361) false).map Grid.toRows)
private def box27686_12_gram144_left : Option (Grid 12) := box27686_12_gram144_leftRows.map Grid.ofRows
private theorem box27686_12_gram144_left_eq : splitChild? row27686Orientation.signs box27686_12_gram144_run0 0 0 3 7 (-21694348053361) false = box27686_12_gram144_left := by decide +kernel

private def box27686_12_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram144_run0 0 0 3 7 (-21694348053361) true).map Grid.toRows)
private def box27686_12_gram144_right : Option (Grid 12) := box27686_12_gram144_rightRows.map Grid.ofRows
private theorem box27686_12_gram144_right_eq : splitChild? row27686Orientation.signs box27686_12_gram144_run0 0 0 3 7 (-21694348053361) true = box27686_12_gram144_right := by decide +kernel

private def box27686_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram144_left.bind (run row27686Orientation.signs 21 0xb3989873984084938091984080a3917380918471a0414031974084a787a3879384939143a37143717031))).map Grid.toRows)
private def box27686_12_gram145_run0 : Option (Grid 12) := box27686_12_gram145_run0Rows.map Grid.ofRows
private theorem box27686_12_gram145_run0_eq : (box27686_12_gram144_left.bind (run row27686Orientation.signs 21 0xb3989873984084938091984080a3917380918471a0414031974084a787a3879384939143a37143717031)) = box27686_12_gram145_run0 := by decide +kernel

private theorem box27686_12_gram145_run : box27686_12_gram144_left.bind (run row27686Orientation.signs 21 0xb3989873984084938091984080a3917380918471a0414031974084a787a3879384939143a37143717031) = box27686_12_gram145_run0 :=
  box27686_12_gram145_run0_eq

private def box27686_12_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram145_run0 0 0 1 7 (-124759481587752) false).map Grid.toRows)
private def box27686_12_gram145_left : Option (Grid 12) := box27686_12_gram145_leftRows.map Grid.ofRows
private theorem box27686_12_gram145_left_eq : splitChild? row27686Orientation.signs box27686_12_gram145_run0 0 0 1 7 (-124759481587752) false = box27686_12_gram145_left := by decide +kernel

private def box27686_12_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram145_run0 0 0 1 7 (-124759481587752) true).map Grid.toRows)
private def box27686_12_gram145_right : Option (Grid 12) := box27686_12_gram145_rightRows.map Grid.ofRows
private theorem box27686_12_gram145_right_eq : splitChild? row27686Orientation.signs box27686_12_gram145_run0 0 0 1 7 (-124759481587752) true = box27686_12_gram145_right := by decide +kernel

private def box27686_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram145_left.bind (run row27686Orientation.signs 11 0x71a9a9b89173ba81b198b1939873974087a3a3717031))).map Grid.toRows)
private def box27686_12_gram146_run0 : Option (Grid 12) := box27686_12_gram146_run0Rows.map Grid.ofRows
private theorem box27686_12_gram146_run0_eq : (box27686_12_gram145_left.bind (run row27686Orientation.signs 11 0x71a9a9b89173ba81b198b1939873974087a3a3717031)) = box27686_12_gram146_run0 := by decide +kernel

private theorem box27686_12_gram146_run : box27686_12_gram145_left.bind (run row27686Orientation.signs 11 0x71a9a9b89173ba81b198b1939873974087a3a3717031) = box27686_12_gram146_run0 :=
  box27686_12_gram146_run0_eq

def box27686_12_gram146 : Tree 12 := .close 11 0x71a9a9b89173ba81b198b1939873974087a3a3717031
private theorem box27686_12_gram146_checked : box27686_12_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram145_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram146_run (by decide +kernel)

private def box27686_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram145_right.bind (run row27686Orientation.signs 30 0xb265b573b2735273b753b7815371b3a9a9b8b7a8b39875a38793a9739873ba813270a9409740b19887a3b19390839873914375a1a371437173417031))).map Grid.toRows)
private def box27686_12_gram147_run0 : Option (Grid 12) := box27686_12_gram147_run0Rows.map Grid.ofRows
private theorem box27686_12_gram147_run0_eq : (box27686_12_gram145_right.bind (run row27686Orientation.signs 30 0xb265b573b2735273b753b7815371b3a9a9b8b7a8b39875a38793a9739873ba813270a9409740b19887a3b19390839873914375a1a371437173417031)) = box27686_12_gram147_run0 := by decide +kernel

private theorem box27686_12_gram147_run : box27686_12_gram145_right.bind (run row27686Orientation.signs 30 0xb265b573b2735273b753b7815371b3a9a9b8b7a8b39875a38793a9739873ba813270a9409740b19887a3b19390839873914375a1a371437173417031) = box27686_12_gram147_run0 :=
  box27686_12_gram147_run0_eq

def box27686_12_gram147 : Tree 12 := .close 30 0xb265b573b2735273b753b7815371b3a9a9b8b7a8b39875a38793a9739873ba813270a9409740b19887a3b19390839873914375a1a371437173417031
private theorem box27686_12_gram147_checked : box27686_12_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram145_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram147_run (by decide +kernel)

def box27686_12_gram145 : Tree 12 := .split 21 0xb3989873984084938091984080a3917380918471a0414031974084a787a3879384939143a37143717031 1 7 (-124759481587752) box27686_12_gram146 box27686_12_gram147
private theorem box27686_12_gram145_checked : box27686_12_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram144_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram145_run box27686_12_gram145_left_eq box27686_12_gram145_right_eq box27686_12_gram146_checked box27686_12_gram147_checked

private def box27686_12_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram144_right.bind (run row27686Orientation.signs 8 0x8793984097408493809187a391737031))).map Grid.toRows)
private def box27686_12_gram148_run0 : Option (Grid 12) := box27686_12_gram148_run0Rows.map Grid.ofRows
private theorem box27686_12_gram148_run0_eq : (box27686_12_gram144_right.bind (run row27686Orientation.signs 8 0x8793984097408493809187a391737031)) = box27686_12_gram148_run0 := by decide +kernel

private theorem box27686_12_gram148_run : box27686_12_gram144_right.bind (run row27686Orientation.signs 8 0x8793984097408493809187a391737031) = box27686_12_gram148_run0 :=
  box27686_12_gram148_run0_eq

private def box27686_12_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram148_run0 0 0 1 7 (-124759481587752) false).map Grid.toRows)
private def box27686_12_gram148_left : Option (Grid 12) := box27686_12_gram148_leftRows.map Grid.ofRows
private theorem box27686_12_gram148_left_eq : splitChild? row27686Orientation.signs box27686_12_gram148_run0 0 0 1 7 (-124759481587752) false = box27686_12_gram148_left := by decide +kernel

private def box27686_12_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram148_run0 0 0 1 7 (-124759481587752) true).map Grid.toRows)
private def box27686_12_gram148_right : Option (Grid 12) := box27686_12_gram148_rightRows.map Grid.ofRows
private theorem box27686_12_gram148_right_eq : splitChild? row27686Orientation.signs box27686_12_gram148_run0 0 0 1 7 (-124759481587752) true = box27686_12_gram148_right := by decide +kernel

private def box27686_12_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram148_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b781b3a9a9b8b7a8ba81a940b198b193527391738173b39875a38793987390735371a041403132709840974087a3a07375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_12_gram149_run0 : Option (Grid 12) := box27686_12_gram149_run0Rows.map Grid.ofRows
private theorem box27686_12_gram149_run0_eq : (box27686_12_gram148_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b781b3a9a9b8b7a8ba81a940b198b193527391738173b39875a38793987390735371a041403132709840974087a3a07375a1a4718471a37143717031)) = box27686_12_gram149_run0 := by decide +kernel

private def box27686_12_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram149_run0.bind (run row27686Orientation.signs 2 0xb265b573))).map Grid.toRows)
private def box27686_12_gram149_run32 : Option (Grid 12) := box27686_12_gram149_run32Rows.map Grid.ofRows
private theorem box27686_12_gram149_run32_eq : (box27686_12_gram149_run0.bind (run row27686Orientation.signs 2 0xb265b573)) = box27686_12_gram149_run32 := by decide +kernel

private theorem box27686_12_gram149_run : box27686_12_gram148_left.bind (run row27686Orientation.signs 34 0xb265b573b273b753b781b3a9a9b8b7a8ba81a940b198b193527391738173b39875a38793987390735371a041403132709840974087a3a07375a1a4718471a37143717031) = box27686_12_gram149_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb265b573b273b753b781b3a9a9b8b7a8ba81a940b198b193527391738173b39875a38793987390735371a041403132709840974087a3a07375a1a4718471a37143717031 box27686_12_gram149_run0_eq (box27686_12_gram149_run32_eq)

def box27686_12_gram149 : Tree 12 := .close 34 0xb265b573b273b753b781b3a9a9b8b7a8ba81a940b198b193527391738173b39875a38793987390735371a041403132709840974087a3a07375a1a4718471a37143717031
private theorem box27686_12_gram149_checked : box27686_12_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram148_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram149_run (by decide +kernel)

private def box27686_12_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram148_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b7a8ba81b398b1988793b19398735273917381739740b39887939873403132709840974087a375a18471a37143717031))).map Grid.toRows)
private def box27686_12_gram150_run0 : Option (Grid 12) := box27686_12_gram150_run0Rows.map Grid.ofRows
private theorem box27686_12_gram150_run0_eq : (box27686_12_gram148_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b7a8ba81b398b1988793b19398735273917381739740b39887939873403132709840974087a375a18471a37143717031)) = box27686_12_gram150_run0 := by decide +kernel

private theorem box27686_12_gram150_run : box27686_12_gram148_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b7a8ba81b398b1988793b19398735273917381739740b39887939873403132709840974087a375a18471a37143717031) = box27686_12_gram150_run0 :=
  box27686_12_gram150_run0_eq

def box27686_12_gram150 : Tree 12 := .close 29 0x52b6b265b573b273b781b7a8ba81b398b1988793b19398735273917381739740b39887939873403132709840974087a375a18471a37143717031
private theorem box27686_12_gram150_checked : box27686_12_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram148_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram150_run (by decide +kernel)

def box27686_12_gram148 : Tree 12 := .split 8 0x8793984097408493809187a391737031 1 7 (-124759481587752) box27686_12_gram149 box27686_12_gram150
private theorem box27686_12_gram148_checked : box27686_12_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram144_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram148_run box27686_12_gram148_left_eq box27686_12_gram148_right_eq box27686_12_gram149_checked box27686_12_gram150_checked

def box27686_12_gram144 : Tree 12 := .split 10 0x84a7879387a380a39871a341a04187a3a471a371 3 7 (-21694348053361) box27686_12_gram145 box27686_12_gram148
private theorem box27686_12_gram144_checked : box27686_12_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram138_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram144_run box27686_12_gram144_left_eq box27686_12_gram144_right_eq box27686_12_gram145_checked box27686_12_gram148_checked

def box27686_12_gram138 : Tree 12 := .split 8 0x97409140a94197414031914343717031 1 10 (136392300865726) box27686_12_gram139 box27686_12_gram144
private theorem box27686_12_gram138_checked : box27686_12_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram130_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram138_run box27686_12_gram138_left_eq box27686_12_gram138_right_eq box27686_12_gram139_checked box27686_12_gram144_checked

def box27686_12_gram130 : Tree 12 := .split 1 0x9541 1 7 (-136392300865727) box27686_12_gram131 box27686_12_gram138
theorem box27686_12_gram130_checked : box27686_12_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram129_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram130_run box27686_12_gram130_left_eq box27686_12_gram130_right_eq box27686_12_gram131_checked box27686_12_gram138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
