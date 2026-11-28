module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram129_left.bind (run row27686Orientation.signs 1 0x9541))).map Grid.toRows)
private def box27686_11_gram130_run0 : Option (Grid 12) := box27686_11_gram130_run0Rows.map Grid.ofRows
private theorem box27686_11_gram130_run0_eq : (box27686_11_gram129_left.bind (run row27686Orientation.signs 1 0x9541)) = box27686_11_gram130_run0 := by decide +kernel

private theorem box27686_11_gram130_run : box27686_11_gram129_left.bind (run row27686Orientation.signs 1 0x9541) = box27686_11_gram130_run0 :=
  box27686_11_gram130_run0_eq

private def box27686_11_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram130_run0 0 0 1 7 (-136074157382388) false).map Grid.toRows)
private def box27686_11_gram130_left : Option (Grid 12) := box27686_11_gram130_leftRows.map Grid.ofRows
private theorem box27686_11_gram130_left_eq : splitChild? row27686Orientation.signs box27686_11_gram130_run0 0 0 1 7 (-136074157382388) false = box27686_11_gram130_left := by decide +kernel

private def box27686_11_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram130_run0 0 0 1 7 (-136074157382388) true).map Grid.toRows)
private def box27686_11_gram130_right : Option (Grid 12) := box27686_11_gram130_rightRows.map Grid.ofRows
private theorem box27686_11_gram130_right_eq : splitChild? row27686Orientation.signs box27686_11_gram130_run0 0 0 1 7 (-136074157382388) true = box27686_11_gram130_right := by decide +kernel

private def box27686_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram130_left.bind (run row27686Orientation.signs 11 0x8091983191739740907397404031a974437197417031))).map Grid.toRows)
private def box27686_11_gram131_run0 : Option (Grid 12) := box27686_11_gram131_run0Rows.map Grid.ofRows
private theorem box27686_11_gram131_run0_eq : (box27686_11_gram130_left.bind (run row27686Orientation.signs 11 0x8091983191739740907397404031a974437197417031)) = box27686_11_gram131_run0 := by decide +kernel

private theorem box27686_11_gram131_run : box27686_11_gram130_left.bind (run row27686Orientation.signs 11 0x8091983191739740907397404031a974437197417031) = box27686_11_gram131_run0 :=
  box27686_11_gram131_run0_eq

private def box27686_11_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram131_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram131_left : Option (Grid 12) := box27686_11_gram131_leftRows.map Grid.ofRows
private theorem box27686_11_gram131_left_eq : splitChild? row27686Orientation.signs box27686_11_gram131_run0 0 0 1 10 (136074157382387) false = box27686_11_gram131_left := by decide +kernel

private def box27686_11_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram131_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram131_right : Option (Grid 12) := box27686_11_gram131_rightRows.map Grid.ofRows
private theorem box27686_11_gram131_right_eq : splitChild? row27686Orientation.signs box27686_11_gram131_run0 0 0 1 10 (136074157382387) true = box27686_11_gram131_right := by decide +kernel

private def box27686_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram131_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a983a341a490984084a787a380a387938493a983a341a490987087a380a3a983a341a490a983a341a490a940a983a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_11_gram132_run0 : Option (Grid 12) := box27686_11_gram132_run0Rows.map Grid.ofRows
private theorem box27686_11_gram132_run0_eq : (box27686_11_gram131_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a983a341a490984084a787a380a387938493a983a341a490987087a380a3a983a341a490a983a341a490a940a983a051a341a041504154a1a471)) = box27686_11_gram132_run0 := by decide +kernel

private theorem box27686_11_gram132_run : box27686_11_gram131_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a983a341a490984084a787a380a387938493a983a341a490987087a380a3a983a341a490a983a341a490a940a983a051a341a041504154a1a471) = box27686_11_gram132_run0 :=
  box27686_11_gram132_run0_eq

def box27686_11_gram132 : Tree 12 := .close 32 0xa09790a4a094a983a341a490984084a787a380a387938493a983a341a490987087a380a3a983a341a490a983a341a490a940a983a051a341a041504154a1a471
private theorem box27686_11_gram132_checked : box27686_11_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram131_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram132_run (by decide +kernel)

private def box27686_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram131_right.bind (run row27686Orientation.signs 9 0x987087a380a3a051a341a041507375a1a471))).map Grid.toRows)
private def box27686_11_gram133_run0 : Option (Grid 12) := box27686_11_gram133_run0Rows.map Grid.ofRows
private theorem box27686_11_gram133_run0_eq : (box27686_11_gram131_right.bind (run row27686Orientation.signs 9 0x987087a380a3a051a341a041507375a1a471)) = box27686_11_gram133_run0 := by decide +kernel

private theorem box27686_11_gram133_run : box27686_11_gram131_right.bind (run row27686Orientation.signs 9 0x987087a380a3a051a341a041507375a1a471) = box27686_11_gram133_run0 :=
  box27686_11_gram133_run0_eq

private def box27686_11_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram133_run0 0 0 3 7 (-22143845714880) false).map Grid.toRows)
private def box27686_11_gram133_left : Option (Grid 12) := box27686_11_gram133_leftRows.map Grid.ofRows
private theorem box27686_11_gram133_left_eq : splitChild? row27686Orientation.signs box27686_11_gram133_run0 0 0 3 7 (-22143845714880) false = box27686_11_gram133_left := by decide +kernel

private def box27686_11_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram133_run0 0 0 3 7 (-22143845714880) true).map Grid.toRows)
private def box27686_11_gram133_right : Option (Grid 12) := box27686_11_gram133_rightRows.map Grid.ofRows
private theorem box27686_11_gram133_right_eq : splitChild? row27686Orientation.signs box27686_11_gram133_run0 0 0 3 7 (-22143845714880) true = box27686_11_gram133_right := by decide +kernel

private def box27686_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram133_left.bind (run row27686Orientation.signs 32 0x40a9a9b8a9739873a073ba81b198a38787a3b1939873b398a38787a3987381739870a38787a380a3a38787a3879398409740a38787a3879384939173907380918471a341a04140319870a940974084a787a3879391739073a37143717031))).map Grid.toRows)
private def box27686_11_gram134_run0 : Option (Grid 12) := box27686_11_gram134_run0Rows.map Grid.ofRows
private theorem box27686_11_gram134_run0_eq : (box27686_11_gram133_left.bind (run row27686Orientation.signs 32 0x40a9a9b8a9739873a073ba81b198a38787a3b1939873b398a38787a3987381739870a38787a380a3a38787a3879398409740a38787a3879384939173907380918471a341a04140319870a940974084a787a3879391739073a37143717031)) = box27686_11_gram134_run0 := by decide +kernel

private def box27686_11_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram134_run0.bind (run row27686Orientation.signs 15 0x40a9a9b8a9739873a073ba81b198a38787a3b1939873b398a38787a39873))).map Grid.toRows)
private def box27686_11_gram134_run32 : Option (Grid 12) := box27686_11_gram134_run32Rows.map Grid.ofRows
private theorem box27686_11_gram134_run32_eq : (box27686_11_gram134_run0.bind (run row27686Orientation.signs 15 0x40a9a9b8a9739873a073ba81b198a38787a3b1939873b398a38787a39873)) = box27686_11_gram134_run32 := by decide +kernel

private theorem box27686_11_gram134_run : box27686_11_gram133_left.bind (run row27686Orientation.signs 47 0x40a9a9b8a9739873a073ba81b198a38787a3b1939873b398a38787a3987381739870a38787a380a3a38787a3879398409740a38787a3879384939173907380918471a341a04140319870a940974084a787a3879391739073a37143717031) = box27686_11_gram134_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x40a9a9b8a9739873a073ba81b198a38787a3b1939873b398a38787a3987381739870a38787a380a3a38787a3879398409740a38787a3879384939173907380918471a341a04140319870a940974084a787a3879391739073a37143717031 box27686_11_gram134_run0_eq (box27686_11_gram134_run32_eq)

def box27686_11_gram134 : Tree 12 := .close 47 0x40a9a9b8a9739873a073ba81b198a38787a3b1939873b398a38787a3987381739870a38787a380a3a38787a3879398409740a38787a3879384939173907380918471a341a04140319870a940974084a787a3879391739073a37143717031
private theorem box27686_11_gram134_checked : box27686_11_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram133_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram134_run (by decide +kernel)

private def box27686_11_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram133_right.bind (run row27686Orientation.signs 6 0x87939870974087a390737031))).map Grid.toRows)
private def box27686_11_gram135_run0 : Option (Grid 12) := box27686_11_gram135_run0Rows.map Grid.ofRows
private theorem box27686_11_gram135_run0_eq : (box27686_11_gram133_right.bind (run row27686Orientation.signs 6 0x87939870974087a390737031)) = box27686_11_gram135_run0 := by decide +kernel

private theorem box27686_11_gram135_run : box27686_11_gram133_right.bind (run row27686Orientation.signs 6 0x87939870974087a390737031) = box27686_11_gram135_run0 :=
  box27686_11_gram135_run0_eq

private def box27686_11_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram135_run0 0 0 1 7 (-147729214248675) false).map Grid.toRows)
private def box27686_11_gram135_left : Option (Grid 12) := box27686_11_gram135_leftRows.map Grid.ofRows
private theorem box27686_11_gram135_left_eq : splitChild? row27686Orientation.signs box27686_11_gram135_run0 0 0 1 7 (-147729214248675) false = box27686_11_gram135_left := by decide +kernel

private def box27686_11_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram135_run0 0 0 1 7 (-147729214248675) true).map Grid.toRows)
private def box27686_11_gram135_right : Option (Grid 12) := box27686_11_gram135_rightRows.map Grid.ofRows
private theorem box27686_11_gram135_right_eq : splitChild? row27686Orientation.signs box27686_11_gram135_run0 0 0 1 7 (-147729214248675) true = box27686_11_gram135_right := by decide +kernel

private def box27686_11_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram135_left.bind (run row27686Orientation.signs 26 0x87a38793985385b995b8a38785a4879384939873957385739840974084a787a3849375a18571a4715471a3715371437175317031))).map Grid.toRows)
private def box27686_11_gram136_run0 : Option (Grid 12) := box27686_11_gram136_run0Rows.map Grid.ofRows
private theorem box27686_11_gram136_run0_eq : (box27686_11_gram135_left.bind (run row27686Orientation.signs 26 0x87a38793985385b995b8a38785a4879384939873957385739840974084a787a3849375a18571a4715471a3715371437175317031)) = box27686_11_gram136_run0 := by decide +kernel

private theorem box27686_11_gram136_run : box27686_11_gram135_left.bind (run row27686Orientation.signs 26 0x87a38793985385b995b8a38785a4879384939873957385739840974084a787a3849375a18571a4715471a3715371437175317031) = box27686_11_gram136_run0 :=
  box27686_11_gram136_run0_eq

def box27686_11_gram136 : Tree 12 := .close 26 0x87a38793985385b995b8a38785a4879384939873957385739840974084a787a3849375a18571a4715471a3715371437175317031
private theorem box27686_11_gram136_checked : box27686_11_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram135_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram136_run (by decide +kernel)

private def box27686_11_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram135_right.bind (run row27686Orientation.signs 27 0x95b89873857385b9b59887a3b573957395b8b7a8b398a38785a487938493987385739870974087a375a18571a4715471a37143717031))).map Grid.toRows)
private def box27686_11_gram137_run0 : Option (Grid 12) := box27686_11_gram137_run0Rows.map Grid.ofRows
private theorem box27686_11_gram137_run0_eq : (box27686_11_gram135_right.bind (run row27686Orientation.signs 27 0x95b89873857385b9b59887a3b573957395b8b7a8b398a38785a487938493987385739870974087a375a18571a4715471a37143717031)) = box27686_11_gram137_run0 := by decide +kernel

private theorem box27686_11_gram137_run : box27686_11_gram135_right.bind (run row27686Orientation.signs 27 0x95b89873857385b9b59887a3b573957395b8b7a8b398a38785a487938493987385739870974087a375a18571a4715471a37143717031) = box27686_11_gram137_run0 :=
  box27686_11_gram137_run0_eq

def box27686_11_gram137 : Tree 12 := .close 27 0x95b89873857385b9b59887a3b573957395b8b7a8b398a38785a487938493987385739870974087a375a18571a4715471a37143717031
private theorem box27686_11_gram137_checked : box27686_11_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram135_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram137_run (by decide +kernel)

def box27686_11_gram135 : Tree 12 := .split 6 0x87939870974087a390737031 1 7 (-147729214248675) box27686_11_gram136 box27686_11_gram137
private theorem box27686_11_gram135_checked : box27686_11_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram133_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram135_run box27686_11_gram135_left_eq box27686_11_gram135_right_eq box27686_11_gram136_checked box27686_11_gram137_checked

def box27686_11_gram133 : Tree 12 := .split 9 0x987087a380a3a051a341a041507375a1a471 3 7 (-22143845714880) box27686_11_gram134 box27686_11_gram135
private theorem box27686_11_gram133_checked : box27686_11_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram131_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram133_run box27686_11_gram133_left_eq box27686_11_gram133_right_eq box27686_11_gram134_checked box27686_11_gram135_checked

def box27686_11_gram131 : Tree 12 := .split 11 0x8091983191739740907397404031a974437197417031 1 10 (136074157382387) box27686_11_gram132 box27686_11_gram133
private theorem box27686_11_gram131_checked : box27686_11_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram130_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram131_run box27686_11_gram131_left_eq box27686_11_gram131_right_eq box27686_11_gram132_checked box27686_11_gram133_checked

private def box27686_11_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram130_right.bind (run row27686Orientation.signs 9 0x8091983191739740a9414031437197417031))).map Grid.toRows)
private def box27686_11_gram138_run0 : Option (Grid 12) := box27686_11_gram138_run0Rows.map Grid.ofRows
private theorem box27686_11_gram138_run0_eq : (box27686_11_gram130_right.bind (run row27686Orientation.signs 9 0x8091983191739740a9414031437197417031)) = box27686_11_gram138_run0 := by decide +kernel

private theorem box27686_11_gram138_run : box27686_11_gram130_right.bind (run row27686Orientation.signs 9 0x8091983191739740a9414031437197417031) = box27686_11_gram138_run0 :=
  box27686_11_gram138_run0_eq

private def box27686_11_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram138_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram138_left : Option (Grid 12) := box27686_11_gram138_leftRows.map Grid.ofRows
private theorem box27686_11_gram138_left_eq : splitChild? row27686Orientation.signs box27686_11_gram138_run0 0 0 1 10 (136074157382387) false = box27686_11_gram138_left := by decide +kernel

private def box27686_11_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram138_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram138_right : Option (Grid 12) := box27686_11_gram138_rightRows.map Grid.ofRows
private theorem box27686_11_gram138_right_eq : splitChild? row27686Orientation.signs box27686_11_gram138_run0 0 0 1 10 (136074157382387) true = box27686_11_gram138_right := by decide +kernel

private def box27686_11_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram138_left.bind (run row27686Orientation.signs 5 0xa051a041504154a1a471))).map Grid.toRows)
private def box27686_11_gram139_run0 : Option (Grid 12) := box27686_11_gram139_run0Rows.map Grid.ofRows
private theorem box27686_11_gram139_run0_eq : (box27686_11_gram138_left.bind (run row27686Orientation.signs 5 0xa051a041504154a1a471)) = box27686_11_gram139_run0 := by decide +kernel

private theorem box27686_11_gram139_run : box27686_11_gram138_left.bind (run row27686Orientation.signs 5 0xa051a041504154a1a471) = box27686_11_gram139_run0 :=
  box27686_11_gram139_run0_eq

private def box27686_11_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram139_run0 0 0 3 7 (-22143845714880) false).map Grid.toRows)
private def box27686_11_gram139_left : Option (Grid 12) := box27686_11_gram139_leftRows.map Grid.ofRows
private theorem box27686_11_gram139_left_eq : splitChild? row27686Orientation.signs box27686_11_gram139_run0 0 0 3 7 (-22143845714880) false = box27686_11_gram139_left := by decide +kernel

private def box27686_11_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram139_run0 0 0 3 7 (-22143845714880) true).map Grid.toRows)
private def box27686_11_gram139_right : Option (Grid 12) := box27686_11_gram139_rightRows.map Grid.ofRows
private theorem box27686_11_gram139_right_eq : splitChild? row27686Orientation.signs box27686_11_gram139_run0 0 0 3 7 (-22143845714880) true = box27686_11_gram139_right := by decide +kernel

private def box27686_11_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram139_left.bind (run row27686Orientation.signs 19 0x73a88793a341a490a94098408493a983809198718471974084a787a380a387939173a3717031))).map Grid.toRows)
private def box27686_11_gram140_run0 : Option (Grid 12) := box27686_11_gram140_run0Rows.map Grid.ofRows
private theorem box27686_11_gram140_run0_eq : (box27686_11_gram139_left.bind (run row27686Orientation.signs 19 0x73a88793a341a490a94098408493a983809198718471974084a787a380a387939173a3717031)) = box27686_11_gram140_run0 := by decide +kernel

private theorem box27686_11_gram140_run : box27686_11_gram139_left.bind (run row27686Orientation.signs 19 0x73a88793a341a490a94098408493a983809198718471974084a787a380a387939173a3717031) = box27686_11_gram140_run0 :=
  box27686_11_gram140_run0_eq

def box27686_11_gram140 : Tree 12 := .close 19 0x73a88793a341a490a94098408493a983809198718471974084a787a380a387939173a3717031
private theorem box27686_11_gram140_checked : box27686_11_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram139_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram140_run (by decide +kernel)

private def box27686_11_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram139_right.bind (run row27686Orientation.signs 32 0x73a88793a341a490984073a887938493a98380738471a341a490984087a380a38493a9838471a341a490984087a38493a9838091a341a490a940984097408493a9839173907398408493847184a787939871974087a380a3a3717031))).map Grid.toRows)
private def box27686_11_gram141_run0 : Option (Grid 12) := box27686_11_gram141_run0Rows.map Grid.ofRows
private theorem box27686_11_gram141_run0_eq : (box27686_11_gram139_right.bind (run row27686Orientation.signs 32 0x73a88793a341a490984073a887938493a98380738471a341a490984087a380a38493a9838471a341a490984087a38493a9838091a341a490a940984097408493a9839173907398408493847184a787939871974087a380a3a3717031)) = box27686_11_gram141_run0 := by decide +kernel

private def box27686_11_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram141_run0.bind (run row27686Orientation.signs 14 0x73a88793a341a490984073a887938493a98380738471a341a4909840))).map Grid.toRows)
private def box27686_11_gram141_run32 : Option (Grid 12) := box27686_11_gram141_run32Rows.map Grid.ofRows
private theorem box27686_11_gram141_run32_eq : (box27686_11_gram141_run0.bind (run row27686Orientation.signs 14 0x73a88793a341a490984073a887938493a98380738471a341a4909840)) = box27686_11_gram141_run32 := by decide +kernel

private theorem box27686_11_gram141_run : box27686_11_gram139_right.bind (run row27686Orientation.signs 46 0x73a88793a341a490984073a887938493a98380738471a341a490984087a380a38493a9838471a341a490984087a38493a9838091a341a490a940984097408493a9839173907398408493847184a787939871974087a380a3a3717031) = box27686_11_gram141_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x73a88793a341a490984073a887938493a98380738471a341a490984087a380a38493a9838471a341a490984087a38493a9838091a341a490a940984097408493a9839173907398408493847184a787939871974087a380a3a3717031 box27686_11_gram141_run0_eq (box27686_11_gram141_run32_eq)

def box27686_11_gram141 : Tree 12 := .close 46 0x73a88793a341a490984073a887938493a98380738471a341a490984087a380a38493a9838471a341a490984087a38493a9838091a341a490a940984097408493a9839173907398408493847184a787939871974087a380a3a3717031
private theorem box27686_11_gram141_checked : box27686_11_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram139_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram141_run (by decide +kernel)

def box27686_11_gram139 : Tree 12 := .split 5 0xa051a041504154a1a471 3 7 (-22143845714880) box27686_11_gram140 box27686_11_gram141
private theorem box27686_11_gram139_checked : box27686_11_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram138_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram139_run box27686_11_gram139_left_eq box27686_11_gram139_right_eq box27686_11_gram140_checked box27686_11_gram141_checked

private def box27686_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram138_right.bind (run row27686Orientation.signs 21 0x984084939840847184a78793984084a787a380a3879384939871a051a341a04187a3507375a1a471a371))).map Grid.toRows)
private def box27686_11_gram142_run0 : Option (Grid 12) := box27686_11_gram142_run0Rows.map Grid.ofRows
private theorem box27686_11_gram142_run0_eq : (box27686_11_gram138_right.bind (run row27686Orientation.signs 21 0x984084939840847184a78793984084a787a380a3879384939871a051a341a04187a3507375a1a471a371)) = box27686_11_gram142_run0 := by decide +kernel

private theorem box27686_11_gram142_run : box27686_11_gram138_right.bind (run row27686Orientation.signs 21 0x984084939840847184a78793984084a787a380a3879384939871a051a341a04187a3507375a1a471a371) = box27686_11_gram142_run0 :=
  box27686_11_gram142_run0_eq

private def box27686_11_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram142_run0 0 0 3 7 (-22143845714880) false).map Grid.toRows)
private def box27686_11_gram142_left : Option (Grid 12) := box27686_11_gram142_leftRows.map Grid.ofRows
private theorem box27686_11_gram142_left_eq : splitChild? row27686Orientation.signs box27686_11_gram142_run0 0 0 3 7 (-22143845714880) false = box27686_11_gram142_left := by decide +kernel

private def box27686_11_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram142_run0 0 0 3 7 (-22143845714880) true).map Grid.toRows)
private def box27686_11_gram142_right : Option (Grid 12) := box27686_11_gram142_rightRows.map Grid.ofRows
private theorem box27686_11_gram142_right_eq : splitChild? row27686Orientation.signs box27686_11_gram142_run0 0 0 3 7 (-22143845714880) true = box27686_11_gram142_right := by decide +kernel

private def box27686_11_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram142_left.bind (run row27686Orientation.signs 32 0x98b1b1a5ba939873b573b7a8b397b37587a3b783b573a341a490b39797a3a940a9b8b7a890838091ba81b781b1988793b193b3989873917398409740914080a3849380918471a0414031984084a787a375a380a3879384939173a37143717031))).map Grid.toRows)
private def box27686_11_gram143_run0 : Option (Grid 12) := box27686_11_gram143_run0Rows.map Grid.ofRows
private theorem box27686_11_gram143_run0_eq : (box27686_11_gram142_left.bind (run row27686Orientation.signs 32 0x98b1b1a5ba939873b573b7a8b397b37587a3b783b573a341a490b39797a3a940a9b8b7a890838091ba81b781b1988793b193b3989873917398409740914080a3849380918471a0414031984084a787a375a380a3879384939173a37143717031)) = box27686_11_gram143_run0 := by decide +kernel

private def box27686_11_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram143_run0.bind (run row27686Orientation.signs 16 0x98b1b1a5ba939873b573b7a8b397b37587a3b783b573a341a490b39797a3a940))).map Grid.toRows)
private def box27686_11_gram143_run32 : Option (Grid 12) := box27686_11_gram143_run32Rows.map Grid.ofRows
private theorem box27686_11_gram143_run32_eq : (box27686_11_gram143_run0.bind (run row27686Orientation.signs 16 0x98b1b1a5ba939873b573b7a8b397b37587a3b783b573a341a490b39797a3a940)) = box27686_11_gram143_run32 := by decide +kernel

private theorem box27686_11_gram143_run : box27686_11_gram142_left.bind (run row27686Orientation.signs 48 0x98b1b1a5ba939873b573b7a8b397b37587a3b783b573a341a490b39797a3a940a9b8b7a890838091ba81b781b1988793b193b3989873917398409740914080a3849380918471a0414031984084a787a375a380a3879384939173a37143717031) = box27686_11_gram143_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b1b1a5ba939873b573b7a8b397b37587a3b783b573a341a490b39797a3a940a9b8b7a890838091ba81b781b1988793b193b3989873917398409740914080a3849380918471a0414031984084a787a375a380a3879384939173a37143717031 box27686_11_gram143_run0_eq (box27686_11_gram143_run32_eq)

def box27686_11_gram143 : Tree 12 := .close 48 0x98b1b1a5ba939873b573b7a8b397b37587a3b783b573a341a490b39797a3a940a9b8b7a890838091ba81b781b1988793b193b3989873917398409740914080a3849380918471a0414031984084a787a375a380a3879384939173a37143717031
private theorem box27686_11_gram143_checked : box27686_11_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram142_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram143_run (by decide +kernel)

private theorem box27686_11_gram144_run : box27686_11_gram142_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram142_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram142_right

private def box27686_11_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram142_right 0 0 1 7 (-124419100516101) false).map Grid.toRows)
private def box27686_11_gram144_left : Option (Grid 12) := box27686_11_gram144_leftRows.map Grid.ofRows
private theorem box27686_11_gram144_left_eq : splitChild? row27686Orientation.signs box27686_11_gram142_right 0 0 1 7 (-124419100516101) false = box27686_11_gram144_left := by decide +kernel

private def box27686_11_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram142_right 0 0 1 7 (-124419100516101) true).map Grid.toRows)
private def box27686_11_gram144_right : Option (Grid 12) := box27686_11_gram144_rightRows.map Grid.ofRows
private theorem box27686_11_gram144_right_eq : splitChild? row27686Orientation.signs box27686_11_gram142_right 0 0 1 7 (-124419100516101) true = box27686_11_gram144_right := by decide +kernel

private def box27686_11_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram144_left.bind (run row27686Orientation.signs 31 0xb265b573b2735273b75375a1b781b3a9a9b8b7a8ba81a940b198a387b193917381739073b39875a38793987332709840974087a3a4718471a37153717031))).map Grid.toRows)
private def box27686_11_gram145_run0 : Option (Grid 12) := box27686_11_gram145_run0Rows.map Grid.ofRows
private theorem box27686_11_gram145_run0_eq : (box27686_11_gram144_left.bind (run row27686Orientation.signs 31 0xb265b573b2735273b75375a1b781b3a9a9b8b7a8ba81a940b198a387b193917381739073b39875a38793987332709840974087a3a4718471a37153717031)) = box27686_11_gram145_run0 := by decide +kernel

private theorem box27686_11_gram145_run : box27686_11_gram144_left.bind (run row27686Orientation.signs 31 0xb265b573b2735273b75375a1b781b3a9a9b8b7a8ba81a940b198a387b193917381739073b39875a38793987332709840974087a3a4718471a37153717031) = box27686_11_gram145_run0 :=
  box27686_11_gram145_run0_eq

def box27686_11_gram145 : Tree 12 := .close 31 0xb265b573b2735273b75375a1b781b3a9a9b8b7a8ba81a940b198a387b193917381739073b39875a38793987332709840974087a3a4718471a37153717031
private theorem box27686_11_gram145_checked : box27686_11_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram144_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram145_run (by decide +kernel)

private def box27686_11_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram144_right.bind (run row27686Orientation.signs 25 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193b3989873527391733270a9409840974087a3a4718471a3717031))).map Grid.toRows)
private def box27686_11_gram146_run0 : Option (Grid 12) := box27686_11_gram146_run0Rows.map Grid.ofRows
private theorem box27686_11_gram146_run0_eq : (box27686_11_gram144_right.bind (run row27686Orientation.signs 25 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193b3989873527391733270a9409840974087a3a4718471a3717031)) = box27686_11_gram146_run0 := by decide +kernel

private theorem box27686_11_gram146_run : box27686_11_gram144_right.bind (run row27686Orientation.signs 25 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193b3989873527391733270a9409840974087a3a4718471a3717031) = box27686_11_gram146_run0 :=
  box27686_11_gram146_run0_eq

def box27686_11_gram146 : Tree 12 := .close 25 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193b3989873527391733270a9409840974087a3a4718471a3717031
private theorem box27686_11_gram146_checked : box27686_11_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram144_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram146_run (by decide +kernel)

def box27686_11_gram144 : Tree 12 := .split 0 0x0 1 7 (-124419100516101) box27686_11_gram145 box27686_11_gram146
private theorem box27686_11_gram144_checked : box27686_11_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram142_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram144_run box27686_11_gram144_left_eq box27686_11_gram144_right_eq box27686_11_gram145_checked box27686_11_gram146_checked

def box27686_11_gram142 : Tree 12 := .split 21 0x984084939840847184a78793984084a787a380a3879384939871a051a341a04187a3507375a1a471a371 3 7 (-22143845714880) box27686_11_gram143 box27686_11_gram144
private theorem box27686_11_gram142_checked : box27686_11_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram138_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram142_run box27686_11_gram142_left_eq box27686_11_gram142_right_eq box27686_11_gram143_checked box27686_11_gram144_checked

def box27686_11_gram138 : Tree 12 := .split 9 0x8091983191739740a9414031437197417031 1 10 (136074157382387) box27686_11_gram139 box27686_11_gram142
private theorem box27686_11_gram138_checked : box27686_11_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram130_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram138_run box27686_11_gram138_left_eq box27686_11_gram138_right_eq box27686_11_gram139_checked box27686_11_gram142_checked

def box27686_11_gram130 : Tree 12 := .split 1 0x9541 1 7 (-136074157382388) box27686_11_gram131 box27686_11_gram138
theorem box27686_11_gram130_checked : box27686_11_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram129_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram130_run box27686_11_gram130_left_eq box27686_11_gram130_right_eq box27686_11_gram131_checked box27686_11_gram138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
