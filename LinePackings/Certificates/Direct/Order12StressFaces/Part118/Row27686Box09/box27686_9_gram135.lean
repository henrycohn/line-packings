module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_9_gram135_run : box27686_9_gram119_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram119_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram119_right

private def box27686_9_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram119_right 0 0 1 7 (-135438415910918) false).map Grid.toRows)
private def box27686_9_gram135_left : Option (Grid 12) := box27686_9_gram135_leftRows.map Grid.ofRows
private theorem box27686_9_gram135_left_eq : splitChild? row27686Orientation.signs box27686_9_gram119_right 0 0 1 7 (-135438415910918) false = box27686_9_gram135_left := by decide +kernel

private def box27686_9_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram119_right 0 0 1 7 (-135438415910918) true).map Grid.toRows)
private def box27686_9_gram135_right : Option (Grid 12) := box27686_9_gram135_rightRows.map Grid.ofRows
private theorem box27686_9_gram135_right_eq : splitChild? row27686Orientation.signs box27686_9_gram119_right 0 0 1 7 (-135438415910918) true = box27686_9_gram135_right := by decide +kernel

private def box27686_9_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram135_left.bind (run row27686Orientation.signs 11 0x9740403143714375a9749574507375a1974175317031))).map Grid.toRows)
private def box27686_9_gram136_run0 : Option (Grid 12) := box27686_9_gram136_run0Rows.map Grid.ofRows
private theorem box27686_9_gram136_run0_eq : (box27686_9_gram135_left.bind (run row27686Orientation.signs 11 0x9740403143714375a9749574507375a1974175317031)) = box27686_9_gram136_run0 := by decide +kernel

private theorem box27686_9_gram136_run : box27686_9_gram135_left.bind (run row27686Orientation.signs 11 0x9740403143714375a9749574507375a1974175317031) = box27686_9_gram136_run0 :=
  box27686_9_gram136_run0_eq

private def box27686_9_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram136_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram136_left : Option (Grid 12) := box27686_9_gram136_leftRows.map Grid.ofRows
private theorem box27686_9_gram136_left_eq : splitChild? row27686Orientation.signs box27686_9_gram136_run0 0 0 1 10 (135438415910916) false = box27686_9_gram136_left := by decide +kernel

private def box27686_9_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram136_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram136_right : Option (Grid 12) := box27686_9_gram136_rightRows.map Grid.ofRows
private theorem box27686_9_gram136_right_eq : splitChild? row27686Orientation.signs box27686_9_gram136_run0 0 0 1 10 (135438415910916) true = box27686_9_gram136_right := by decide +kernel

private def box27686_9_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram136_left.bind (run row27686Orientation.signs 5 0x87a3a341a041a471a051))).map Grid.toRows)
private def box27686_9_gram137_run0 : Option (Grid 12) := box27686_9_gram137_run0Rows.map Grid.ofRows
private theorem box27686_9_gram137_run0_eq : (box27686_9_gram136_left.bind (run row27686Orientation.signs 5 0x87a3a341a041a471a051)) = box27686_9_gram137_run0 := by decide +kernel

private theorem box27686_9_gram137_run : box27686_9_gram136_left.bind (run row27686Orientation.signs 5 0x87a3a341a041a471a051) = box27686_9_gram137_run0 :=
  box27686_9_gram137_run0_eq

private def box27686_9_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram137_run0 0 0 3 7 (1031904567684) false).map Grid.toRows)
private def box27686_9_gram137_left : Option (Grid 12) := box27686_9_gram137_leftRows.map Grid.ofRows
private theorem box27686_9_gram137_left_eq : splitChild? row27686Orientation.signs box27686_9_gram137_run0 0 0 3 7 (1031904567684) false = box27686_9_gram137_left := by decide +kernel

private def box27686_9_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram137_run0 0 0 3 7 (1031904567684) true).map Grid.toRows)
private def box27686_9_gram137_right : Option (Grid 12) := box27686_9_gram137_rightRows.map Grid.ofRows
private theorem box27686_9_gram137_right_eq : splitChild? row27686Orientation.signs box27686_9_gram137_run0 0 0 3 7 (1031904567684) true = box27686_9_gram137_right := by decide +kernel

private def box27686_9_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram137_left.bind (run row27686Orientation.signs 25 0xa094a983a341a4909870a09787a3a983a341a49098708793a98390738073a3419870a940974087a380a39073a37143717031))).map Grid.toRows)
private def box27686_9_gram138_run0 : Option (Grid 12) := box27686_9_gram138_run0Rows.map Grid.ofRows
private theorem box27686_9_gram138_run0_eq : (box27686_9_gram137_left.bind (run row27686Orientation.signs 25 0xa094a983a341a4909870a09787a3a983a341a49098708793a98390738073a3419870a940974087a380a39073a37143717031)) = box27686_9_gram138_run0 := by decide +kernel

private theorem box27686_9_gram138_run : box27686_9_gram137_left.bind (run row27686Orientation.signs 25 0xa094a983a341a4909870a09787a3a983a341a49098708793a98390738073a3419870a940974087a380a39073a37143717031) = box27686_9_gram138_run0 :=
  box27686_9_gram138_run0_eq

def box27686_9_gram138 : Tree 12 := .close 25 0xa094a983a341a4909870a09787a3a983a341a49098708793a98390738073a3419870a940974087a380a39073a37143717031
private theorem box27686_9_gram138_checked : box27686_9_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram137_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram138_run (by decide +kernel)

private def box27686_9_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram137_right.bind (run row27686Orientation.signs 29 0xa097a094a983a341a490987080a787a38793a983a073a341a49098708793a98390738073a3419870a370a940974087a390738073a37143717031))).map Grid.toRows)
private def box27686_9_gram139_run0 : Option (Grid 12) := box27686_9_gram139_run0Rows.map Grid.ofRows
private theorem box27686_9_gram139_run0_eq : (box27686_9_gram137_right.bind (run row27686Orientation.signs 29 0xa097a094a983a341a490987080a787a38793a983a073a341a49098708793a98390738073a3419870a370a940974087a390738073a37143717031)) = box27686_9_gram139_run0 := by decide +kernel

private theorem box27686_9_gram139_run : box27686_9_gram137_right.bind (run row27686Orientation.signs 29 0xa097a094a983a341a490987080a787a38793a983a073a341a49098708793a98390738073a3419870a370a940974087a390738073a37143717031) = box27686_9_gram139_run0 :=
  box27686_9_gram139_run0_eq

def box27686_9_gram139 : Tree 12 := .close 29 0xa097a094a983a341a490987080a787a38793a983a073a341a49098708793a98390738073a3419870a370a940974087a390738073a37143717031
private theorem box27686_9_gram139_checked : box27686_9_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram137_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram139_run (by decide +kernel)

def box27686_9_gram137 : Tree 12 := .split 5 0x87a3a341a041a471a051 3 7 (1031904567684) box27686_9_gram138 box27686_9_gram139
private theorem box27686_9_gram137_checked : box27686_9_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram136_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram137_run box27686_9_gram137_left_eq box27686_9_gram137_right_eq box27686_9_gram138_checked box27686_9_gram139_checked

private def box27686_9_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram136_right.bind (run row27686Orientation.signs 4 0x87a375a1a351a051))).map Grid.toRows)
private def box27686_9_gram140_run0 : Option (Grid 12) := box27686_9_gram140_run0Rows.map Grid.ofRows
private theorem box27686_9_gram140_run0_eq : (box27686_9_gram136_right.bind (run row27686Orientation.signs 4 0x87a375a1a351a051)) = box27686_9_gram140_run0 := by decide +kernel

private theorem box27686_9_gram140_run : box27686_9_gram136_right.bind (run row27686Orientation.signs 4 0x87a375a1a351a051) = box27686_9_gram140_run0 :=
  box27686_9_gram140_run0_eq

private def box27686_9_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram140_run0 0 0 3 7 (1031904567684) false).map Grid.toRows)
private def box27686_9_gram140_left : Option (Grid 12) := box27686_9_gram140_leftRows.map Grid.ofRows
private theorem box27686_9_gram140_left_eq : splitChild? row27686Orientation.signs box27686_9_gram140_run0 0 0 3 7 (1031904567684) false = box27686_9_gram140_left := by decide +kernel

private def box27686_9_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram140_run0 0 0 3 7 (1031904567684) true).map Grid.toRows)
private def box27686_9_gram140_right : Option (Grid 12) := box27686_9_gram140_rightRows.map Grid.ofRows
private theorem box27686_9_gram140_right_eq : splitChild? row27686Orientation.signs box27686_9_gram140_run0 0 0 3 7 (1031904567684) true = box27686_9_gram140_right := by decide +kernel

private def box27686_9_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram140_left.bind (run row27686Orientation.signs 10 0x8493b7838793987097409073807387a343717031))).map Grid.toRows)
private def box27686_9_gram141_run0 : Option (Grid 12) := box27686_9_gram141_run0Rows.map Grid.ofRows
private theorem box27686_9_gram141_run0_eq : (box27686_9_gram140_left.bind (run row27686Orientation.signs 10 0x8493b7838793987097409073807387a343717031)) = box27686_9_gram141_run0 := by decide +kernel

private theorem box27686_9_gram141_run : box27686_9_gram140_left.bind (run row27686Orientation.signs 10 0x8493b7838793987097409073807387a343717031) = box27686_9_gram141_run0 :=
  box27686_9_gram141_run0_eq

private def box27686_9_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram141_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram141_left : Option (Grid 12) := box27686_9_gram141_leftRows.map Grid.ofRows
private theorem box27686_9_gram141_left_eq : splitChild? row27686Orientation.signs box27686_9_gram141_run0 0 0 1 10 (147137857037959) false = box27686_9_gram141_left := by decide +kernel

private def box27686_9_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram141_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram141_right : Option (Grid 12) := box27686_9_gram141_rightRows.map Grid.ofRows
private theorem box27686_9_gram141_right_eq : splitChild? row27686Orientation.signs box27686_9_gram141_run0 0 0 1 10 (147137857037959) true = box27686_9_gram141_right := by decide +kernel

private def box27686_9_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram141_left.bind (run row27686Orientation.signs 10 0xa094a983a341a490a940a983a341a041a471a051))).map Grid.toRows)
private def box27686_9_gram142_run0 : Option (Grid 12) := box27686_9_gram142_run0Rows.map Grid.ofRows
private theorem box27686_9_gram142_run0_eq : (box27686_9_gram141_left.bind (run row27686Orientation.signs 10 0xa094a983a341a490a940a983a341a041a471a051)) = box27686_9_gram142_run0 := by decide +kernel

private theorem box27686_9_gram142_run : box27686_9_gram141_left.bind (run row27686Orientation.signs 10 0xa094a983a341a490a940a983a341a041a471a051) = box27686_9_gram142_run0 :=
  box27686_9_gram142_run0_eq

def box27686_9_gram142 : Tree 12 := .close 10 0xa094a983a341a490a940a983a341a041a471a051
private theorem box27686_9_gram142_checked : box27686_9_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram141_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram142_run (by decide +kernel)

private def box27686_9_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram141_right.bind (run row27686Orientation.signs 32 0x95b6b58696a586a5a695a685a675a983958375839873b57385739853875385b995b885a787a38793b7839873b57395738573a9409740b7a8b398a38787a387939873a3414031984084a787a375a1a471a451a351))).map Grid.toRows)
private def box27686_9_gram143_run0 : Option (Grid 12) := box27686_9_gram143_run0Rows.map Grid.ofRows
private theorem box27686_9_gram143_run0_eq : (box27686_9_gram141_right.bind (run row27686Orientation.signs 32 0x95b6b58696a586a5a695a685a675a983958375839873b57385739853875385b995b885a787a38793b7839873b57395738573a9409740b7a8b398a38787a387939873a3414031984084a787a375a1a471a451a351)) = box27686_9_gram143_run0 := by decide +kernel

private def box27686_9_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram143_run0.bind (run row27686Orientation.signs 10 0x95b6b58696a586a5a695a685a675a98395837583))).map Grid.toRows)
private def box27686_9_gram143_run32 : Option (Grid 12) := box27686_9_gram143_run32Rows.map Grid.ofRows
private theorem box27686_9_gram143_run32_eq : (box27686_9_gram143_run0.bind (run row27686Orientation.signs 10 0x95b6b58696a586a5a695a685a675a98395837583)) = box27686_9_gram143_run32 := by decide +kernel

private theorem box27686_9_gram143_run : box27686_9_gram141_right.bind (run row27686Orientation.signs 42 0x95b6b58696a586a5a695a685a675a983958375839873b57385739853875385b995b885a787a38793b7839873b57395738573a9409740b7a8b398a38787a387939873a3414031984084a787a375a1a471a451a351) = box27686_9_gram143_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x95b6b58696a586a5a695a685a675a983958375839873b57385739853875385b995b885a787a38793b7839873b57395738573a9409740b7a8b398a38787a387939873a3414031984084a787a375a1a471a451a351 box27686_9_gram143_run0_eq (box27686_9_gram143_run32_eq)

def box27686_9_gram143 : Tree 12 := .close 42 0x95b6b58696a586a5a695a685a675a983958375839873b57385739853875385b995b885a787a38793b7839873b57395738573a9409740b7a8b398a38787a387939873a3414031984084a787a375a1a471a451a351
private theorem box27686_9_gram143_checked : box27686_9_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram141_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram143_run (by decide +kernel)

def box27686_9_gram141 : Tree 12 := .split 10 0x8493b7838793987097409073807387a343717031 1 10 (147137857037959) box27686_9_gram142 box27686_9_gram143
private theorem box27686_9_gram141_checked : box27686_9_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram140_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram141_run box27686_9_gram141_left_eq box27686_9_gram141_right_eq box27686_9_gram142_checked box27686_9_gram143_checked

private def box27686_9_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram140_right.bind (run row27686Orientation.signs 32 0x7583753185b995b873a885a7a37587a375a39873b5738573b7a8b398a38787a38793b7839873a341a490987087a38793a9839573a0739073a35198709740a37587a3907380735371437175317031))).map Grid.toRows)
private def box27686_9_gram144_run0 : Option (Grid 12) := box27686_9_gram144_run0Rows.map Grid.ofRows
private theorem box27686_9_gram144_run0_eq : (box27686_9_gram140_right.bind (run row27686Orientation.signs 32 0x7583753185b995b873a885a7a37587a375a39873b5738573b7a8b398a38787a38793b7839873a341a490987087a38793a9839573a0739073a35198709740a37587a3907380735371437175317031)) = box27686_9_gram144_run0 := by decide +kernel

private def box27686_9_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram144_run0.bind (run row27686Orientation.signs 7 0x7583753185b995b873a885a7a375))).map Grid.toRows)
private def box27686_9_gram144_run32 : Option (Grid 12) := box27686_9_gram144_run32Rows.map Grid.ofRows
private theorem box27686_9_gram144_run32_eq : (box27686_9_gram144_run0.bind (run row27686Orientation.signs 7 0x7583753185b995b873a885a7a375)) = box27686_9_gram144_run32 := by decide +kernel

private theorem box27686_9_gram144_run : box27686_9_gram140_right.bind (run row27686Orientation.signs 39 0x7583753185b995b873a885a7a37587a375a39873b5738573b7a8b398a38787a38793b7839873a341a490987087a38793a9839573a0739073a35198709740a37587a3907380735371437175317031) = box27686_9_gram144_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x7583753185b995b873a885a7a37587a375a39873b5738573b7a8b398a38787a38793b7839873a341a490987087a38793a9839573a0739073a35198709740a37587a3907380735371437175317031 box27686_9_gram144_run0_eq (box27686_9_gram144_run32_eq)

def box27686_9_gram144 : Tree 12 := .close 39 0x7583753185b995b873a885a7a37587a375a39873b5738573b7a8b398a38787a38793b7839873a341a490987087a38793a9839573a0739073a35198709740a37587a3907380735371437175317031
private theorem box27686_9_gram144_checked : box27686_9_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram140_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram144_run (by decide +kernel)

def box27686_9_gram140 : Tree 12 := .split 4 0x87a375a1a351a051 3 7 (1031904567684) box27686_9_gram141 box27686_9_gram144
private theorem box27686_9_gram140_checked : box27686_9_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram136_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram140_run box27686_9_gram140_left_eq box27686_9_gram140_right_eq box27686_9_gram141_checked box27686_9_gram144_checked

def box27686_9_gram136 : Tree 12 := .split 11 0x9740403143714375a9749574507375a1974175317031 1 10 (135438415910916) box27686_9_gram137 box27686_9_gram140
private theorem box27686_9_gram136_checked : box27686_9_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram135_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram136_run box27686_9_gram136_left_eq box27686_9_gram136_right_eq box27686_9_gram137_checked box27686_9_gram140_checked

private def box27686_9_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram135_right.bind (run row27686Orientation.signs 7 0x9740a94197419541403143717031))).map Grid.toRows)
private def box27686_9_gram145_run0 : Option (Grid 12) := box27686_9_gram145_run0Rows.map Grid.ofRows
private theorem box27686_9_gram145_run0_eq : (box27686_9_gram135_right.bind (run row27686Orientation.signs 7 0x9740a94197419541403143717031)) = box27686_9_gram145_run0 := by decide +kernel

private theorem box27686_9_gram145_run : box27686_9_gram135_right.bind (run row27686Orientation.signs 7 0x9740a94197419541403143717031) = box27686_9_gram145_run0 :=
  box27686_9_gram145_run0_eq

private def box27686_9_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram145_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram145_left : Option (Grid 12) := box27686_9_gram145_leftRows.map Grid.ofRows
private theorem box27686_9_gram145_left_eq : splitChild? row27686Orientation.signs box27686_9_gram145_run0 0 0 1 10 (135438415910916) false = box27686_9_gram145_left := by decide +kernel

private def box27686_9_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram145_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram145_right : Option (Grid 12) := box27686_9_gram145_rightRows.map Grid.ofRows
private theorem box27686_9_gram145_right_eq : splitChild? row27686Orientation.signs box27686_9_gram145_run0 0 0 1 10 (135438415910916) true = box27686_9_gram145_right := by decide +kernel

private def box27686_9_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram145_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471))).map Grid.toRows)
private def box27686_9_gram146_run0 : Option (Grid 12) := box27686_9_gram146_run0Rows.map Grid.ofRows
private theorem box27686_9_gram146_run0_eq : (box27686_9_gram145_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471)) = box27686_9_gram146_run0 := by decide +kernel

private theorem box27686_9_gram146_run : box27686_9_gram145_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471) = box27686_9_gram146_run0 :=
  box27686_9_gram146_run0_eq

private def box27686_9_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram146_run0 0 0 3 7 (1031904567684) false).map Grid.toRows)
private def box27686_9_gram146_left : Option (Grid 12) := box27686_9_gram146_leftRows.map Grid.ofRows
private theorem box27686_9_gram146_left_eq : splitChild? row27686Orientation.signs box27686_9_gram146_run0 0 0 3 7 (1031904567684) false = box27686_9_gram146_left := by decide +kernel

private def box27686_9_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram146_run0 0 0 3 7 (1031904567684) true).map Grid.toRows)
private def box27686_9_gram146_right : Option (Grid 12) := box27686_9_gram146_rightRows.map Grid.ofRows
private theorem box27686_9_gram146_right_eq : splitChild? row27686Orientation.signs box27686_9_gram146_run0 0 0 3 7 (1031904567684) true = box27686_9_gram146_right := by decide +kernel

private def box27686_9_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram146_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490984084a787a387938493a983a490984097408493a983807380918471a341a490a940984084a787a387938493a983984084a78793849391739073807380919871a34140319740914087a39173a37143717031))).map Grid.toRows)
private def box27686_9_gram147_run0 : Option (Grid 12) := box27686_9_gram147_run0Rows.map Grid.ofRows
private theorem box27686_9_gram147_run0_eq : (box27686_9_gram146_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490984084a787a387938493a983a490984097408493a983807380918471a341a490a940984084a787a387938493a983984084a78793849391739073807380919871a34140319740914087a39173a37143717031)) = box27686_9_gram147_run0 := by decide +kernel

private def box27686_9_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram147_run0.bind (run row27686Orientation.signs 13 0x73a88793a341a490984084a787a387938493a983a49098409740))).map Grid.toRows)
private def box27686_9_gram147_run32 : Option (Grid 12) := box27686_9_gram147_run32Rows.map Grid.ofRows
private theorem box27686_9_gram147_run32_eq : (box27686_9_gram147_run0.bind (run row27686Orientation.signs 13 0x73a88793a341a490984084a787a387938493a983a49098409740)) = box27686_9_gram147_run32 := by decide +kernel

private theorem box27686_9_gram147_run : box27686_9_gram146_left.bind (run row27686Orientation.signs 45 0x73a88793a341a490984084a787a387938493a983a490984097408493a983807380918471a341a490a940984084a787a387938493a983984084a78793849391739073807380919871a34140319740914087a39173a37143717031) = box27686_9_gram147_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x73a88793a341a490984084a787a387938493a983a490984097408493a983807380918471a341a490a940984084a787a387938493a983984084a78793849391739073807380919871a34140319740914087a39173a37143717031 box27686_9_gram147_run0_eq (box27686_9_gram147_run32_eq)

def box27686_9_gram147 : Tree 12 := .close 45 0x73a88793a341a490984084a787a387938493a983a490984097408493a983807380918471a341a490a940984084a787a387938493a983984084a78793849391739073807380919871a34140319740914087a39173a37143717031
private theorem box27686_9_gram147_checked : box27686_9_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram146_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram147_run (by decide +kernel)

private def box27686_9_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram146_right.bind (run row27686Orientation.signs 32 0x73a887939873a341a490984084a787a387938493a983a0738073a341a490984084a787a387938493a98390738073a341a490a9409840974084a787938493a9838091984084a7879384939173907380919840974084a7879384939871917390738073974087a3a3717031))).map Grid.toRows)
private def box27686_9_gram148_run0 : Option (Grid 12) := box27686_9_gram148_run0Rows.map Grid.ofRows
private theorem box27686_9_gram148_run0_eq : (box27686_9_gram146_right.bind (run row27686Orientation.signs 32 0x73a887939873a341a490984084a787a387938493a983a0738073a341a490984084a787a387938493a98390738073a341a490a9409840974084a787938493a9838091984084a7879384939173907380919840974084a7879384939871917390738073974087a3a3717031)) = box27686_9_gram148_run0 := by decide +kernel

private def box27686_9_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram148_run0.bind (run row27686Orientation.signs 21 0x73a887939873a341a490984084a787a387938493a983a0738073a341a490984084a787a387938493a983))).map Grid.toRows)
private def box27686_9_gram148_run32 : Option (Grid 12) := box27686_9_gram148_run32Rows.map Grid.ofRows
private theorem box27686_9_gram148_run32_eq : (box27686_9_gram148_run0.bind (run row27686Orientation.signs 21 0x73a887939873a341a490984084a787a387938493a983a0738073a341a490984084a787a387938493a983)) = box27686_9_gram148_run32 := by decide +kernel

private theorem box27686_9_gram148_run : box27686_9_gram146_right.bind (run row27686Orientation.signs 53 0x73a887939873a341a490984084a787a387938493a983a0738073a341a490984084a787a387938493a98390738073a341a490a9409840974084a787938493a9838091984084a7879384939173907380919840974084a7879384939871917390738073974087a3a3717031) = box27686_9_gram148_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x73a887939873a341a490984084a787a387938493a983a0738073a341a490984084a787a387938493a98390738073a341a490a9409840974084a787938493a9838091984084a7879384939173907380919840974084a7879384939871917390738073974087a3a3717031 box27686_9_gram148_run0_eq (box27686_9_gram148_run32_eq)

def box27686_9_gram148 : Tree 12 := .close 53 0x73a887939873a341a490984084a787a387938493a983a0738073a341a490984084a787a387938493a98390738073a341a490a9409840974084a787938493a9838091984084a7879384939173907380919840974084a7879384939871917390738073974087a3a3717031
private theorem box27686_9_gram148_checked : box27686_9_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram146_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram148_run (by decide +kernel)

def box27686_9_gram146 : Tree 12 := .split 6 0xa051a341a041504154a1a471 3 7 (1031904567684) box27686_9_gram147 box27686_9_gram148
private theorem box27686_9_gram146_checked : box27686_9_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram145_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram146_run box27686_9_gram146_left_eq box27686_9_gram146_right_eq box27686_9_gram147_checked box27686_9_gram148_checked

private def box27686_9_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram145_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_9_gram149_run0 : Option (Grid 12) := box27686_9_gram149_run0Rows.map Grid.ofRows
private theorem box27686_9_gram149_run0_eq : (box27686_9_gram145_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_9_gram149_run0 := by decide +kernel

private theorem box27686_9_gram149_run : box27686_9_gram145_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_9_gram149_run0 :=
  box27686_9_gram149_run0_eq

private def box27686_9_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram149_run0 0 0 3 7 (1031904567684) false).map Grid.toRows)
private def box27686_9_gram149_left : Option (Grid 12) := box27686_9_gram149_leftRows.map Grid.ofRows
private theorem box27686_9_gram149_left_eq : splitChild? row27686Orientation.signs box27686_9_gram149_run0 0 0 3 7 (1031904567684) false = box27686_9_gram149_left := by decide +kernel

private def box27686_9_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram149_run0 0 0 3 7 (1031904567684) true).map Grid.toRows)
private def box27686_9_gram149_right : Option (Grid 12) := box27686_9_gram149_rightRows.map Grid.ofRows
private theorem box27686_9_gram149_right_eq : splitChild? row27686Orientation.signs box27686_9_gram149_run0 0 0 3 7 (1031904567684) true = box27686_9_gram149_right := by decide +kernel

private def box27686_9_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram149_left.bind (run row27686Orientation.signs 10 0x8793987140319740914087a39173907343717031))).map Grid.toRows)
private def box27686_9_gram150_run0 : Option (Grid 12) := box27686_9_gram150_run0Rows.map Grid.ofRows
private theorem box27686_9_gram150_run0_eq : (box27686_9_gram149_left.bind (run row27686Orientation.signs 10 0x8793987140319740914087a39173907343717031)) = box27686_9_gram150_run0 := by decide +kernel

private theorem box27686_9_gram150_run : box27686_9_gram149_left.bind (run row27686Orientation.signs 10 0x8793987140319740914087a39173907343717031) = box27686_9_gram150_run0 :=
  box27686_9_gram150_run0_eq

private def box27686_9_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram150_run0 0 0 1 7 (-123738974783875) false).map Grid.toRows)
private def box27686_9_gram150_left : Option (Grid 12) := box27686_9_gram150_leftRows.map Grid.ofRows
private theorem box27686_9_gram150_left_eq : splitChild? row27686Orientation.signs box27686_9_gram150_run0 0 0 1 7 (-123738974783875) false = box27686_9_gram150_left := by decide +kernel

private def box27686_9_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram150_run0 0 0 1 7 (-123738974783875) true).map Grid.toRows)
private def box27686_9_gram150_right : Option (Grid 12) := box27686_9_gram150_rightRows.map Grid.ofRows
private theorem box27686_9_gram150_right_eq : splitChild? row27686Orientation.signs box27686_9_gram150_run0 0 0 1 7 (-123738974783875) true = box27686_9_gram150_right := by decide +kernel

private def box27686_9_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram150_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8a38752b6b26587a3b2a3b573a273ba81b3a9b7a8b198a38752b687a3b2a38793b193a983b783b573a27391738173a9409740b3a9b7a8b398a3878793a983b7839873527390735371a04140313270a9409840974084a787a38493a0739073807375a1a471a37143717031))).map Grid.toRows)
private def box27686_9_gram151_run0 : Option (Grid 12) := box27686_9_gram151_run0Rows.map Grid.ofRows
private theorem box27686_9_gram151_run0_eq : (box27686_9_gram150_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8a38752b6b26587a3b2a3b573a273ba81b3a9b7a8b198a38752b687a3b2a38793b193a983b783b573a27391738173a9409740b3a9b7a8b398a3878793a983b7839873527390735371a04140313270a9409840974084a787a38493a0739073807375a1a471a37143717031)) = box27686_9_gram151_run0 := by decide +kernel

private def box27686_9_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram151_run0.bind (run row27686Orientation.signs 27 0xb753b562b732b3a9a9b8b7a8a38752b6b26587a3b2a3b573a273ba81b3a9b7a8b198a38752b687a3b2a38793b193a983b783b573a273))).map Grid.toRows)
private def box27686_9_gram151_run32 : Option (Grid 12) := box27686_9_gram151_run32Rows.map Grid.ofRows
private theorem box27686_9_gram151_run32_eq : (box27686_9_gram151_run0.bind (run row27686Orientation.signs 27 0xb753b562b732b3a9a9b8b7a8a38752b6b26587a3b2a3b573a273ba81b3a9b7a8b198a38752b687a3b2a38793b193a983b783b573a273)) = box27686_9_gram151_run32 := by decide +kernel

private theorem box27686_9_gram151_run : box27686_9_gram150_left.bind (run row27686Orientation.signs 59 0xb753b562b732b3a9a9b8b7a8a38752b6b26587a3b2a3b573a273ba81b3a9b7a8b198a38752b687a3b2a38793b193a983b783b573a27391738173a9409740b3a9b7a8b398a3878793a983b7839873527390735371a04140313270a9409840974084a787a38493a0739073807375a1a471a37143717031) = box27686_9_gram151_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xb753b562b732b3a9a9b8b7a8a38752b6b26587a3b2a3b573a273ba81b3a9b7a8b198a38752b687a3b2a38793b193a983b783b573a27391738173a9409740b3a9b7a8b398a3878793a983b7839873527390735371a04140313270a9409840974084a787a38493a0739073807375a1a471a37143717031 box27686_9_gram151_run0_eq (box27686_9_gram151_run32_eq)

def box27686_9_gram151 : Tree 12 := .close 59 0xb753b562b732b3a9a9b8b7a8a38752b6b26587a3b2a3b573a273ba81b3a9b7a8b198a38752b687a3b2a38793b193a983b783b573a27391738173a9409740b3a9b7a8b398a3878793a983b7839873527390735371a04140313270a9409840974084a787a38493a0739073807375a1a471a37143717031
private theorem box27686_9_gram151_checked : box27686_9_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram150_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram151_run (by decide +kernel)

private def box27686_9_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram150_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b19398739740b3989873527340313270a9409840974084a787a384939173a07390738073a471a37143717031))).map Grid.toRows)
private def box27686_9_gram152_run0 : Option (Grid 12) := box27686_9_gram152_run0Rows.map Grid.ofRows
private theorem box27686_9_gram152_run0_eq : (box27686_9_gram150_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b19398739740b3989873527340313270a9409840974084a787a384939173a07390738073a471a37143717031)) = box27686_9_gram152_run0 := by decide +kernel

private def box27686_9_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram152_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_9_gram152_run32 : Option (Grid 12) := box27686_9_gram152_run32Rows.map Grid.ofRows
private theorem box27686_9_gram152_run32_eq : (box27686_9_gram152_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_9_gram152_run32 := by decide +kernel

private theorem box27686_9_gram152_run : box27686_9_gram150_right.bind (run row27686Orientation.signs 33 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b19398739740b3989873527340313270a9409840974084a787a384939173a07390738073a471a37143717031) = box27686_9_gram152_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b19398739740b3989873527340313270a9409840974084a787a384939173a07390738073a471a37143717031 box27686_9_gram152_run0_eq (box27686_9_gram152_run32_eq)

def box27686_9_gram152 : Tree 12 := .close 33 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b19398739740b3989873527340313270a9409840974084a787a384939173a07390738073a471a37143717031
private theorem box27686_9_gram152_checked : box27686_9_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram150_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram152_run (by decide +kernel)

def box27686_9_gram150 : Tree 12 := .split 10 0x8793987140319740914087a39173907343717031 1 7 (-123738974783875) box27686_9_gram151 box27686_9_gram152
private theorem box27686_9_gram150_checked : box27686_9_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram149_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram150_run box27686_9_gram150_left_eq box27686_9_gram150_right_eq box27686_9_gram151_checked box27686_9_gram152_checked

private def box27686_9_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram149_right.bind (run row27686Orientation.signs 12 0x8793984084a78793849380739871974087a3917390737031))).map Grid.toRows)
private def box27686_9_gram153_run0 : Option (Grid 12) := box27686_9_gram153_run0Rows.map Grid.ofRows
private theorem box27686_9_gram153_run0_eq : (box27686_9_gram149_right.bind (run row27686Orientation.signs 12 0x8793984084a78793849380739871974087a3917390737031)) = box27686_9_gram153_run0 := by decide +kernel

private theorem box27686_9_gram153_run : box27686_9_gram149_right.bind (run row27686Orientation.signs 12 0x8793984084a78793849380739871974087a3917390737031) = box27686_9_gram153_run0 :=
  box27686_9_gram153_run0_eq

private def box27686_9_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram153_run0 0 0 1 7 (-123738974783875) false).map Grid.toRows)
private def box27686_9_gram153_left : Option (Grid 12) := box27686_9_gram153_leftRows.map Grid.ofRows
private theorem box27686_9_gram153_left_eq : splitChild? row27686Orientation.signs box27686_9_gram153_run0 0 0 1 7 (-123738974783875) false = box27686_9_gram153_left := by decide +kernel

private def box27686_9_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram153_run0 0 0 1 7 (-123738974783875) true).map Grid.toRows)
private def box27686_9_gram153_right : Option (Grid 12) := box27686_9_gram153_rightRows.map Grid.ofRows
private theorem box27686_9_gram153_right_eq : splitChild? row27686Orientation.signs box27686_9_gram153_run0 0 0 1 7 (-123738974783875) true = box27686_9_gram153_right := by decide +kernel

private def box27686_9_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram153_left.bind (run row27686Orientation.signs 32 0x73a8875385b995b885a49873b573957385739740b3a9b39884a787a387938493a983b783987354715371a3414031a94098409740b7a884a787a3a0739073807375a18571a471a371437175317031))).map Grid.toRows)
private def box27686_9_gram154_run0 : Option (Grid 12) := box27686_9_gram154_run0Rows.map Grid.ofRows
private theorem box27686_9_gram154_run0_eq : (box27686_9_gram153_left.bind (run row27686Orientation.signs 32 0x73a8875385b995b885a49873b573957385739740b3a9b39884a787a387938493a983b783987354715371a3414031a94098409740b7a884a787a3a0739073807375a18571a471a371437175317031)) = box27686_9_gram154_run0 := by decide +kernel

private def box27686_9_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram154_run0.bind (run row27686Orientation.signs 7 0x73a8875385b995b885a49873b573))).map Grid.toRows)
private def box27686_9_gram154_run32 : Option (Grid 12) := box27686_9_gram154_run32Rows.map Grid.ofRows
private theorem box27686_9_gram154_run32_eq : (box27686_9_gram154_run0.bind (run row27686Orientation.signs 7 0x73a8875385b995b885a49873b573)) = box27686_9_gram154_run32 := by decide +kernel

private theorem box27686_9_gram154_run : box27686_9_gram153_left.bind (run row27686Orientation.signs 39 0x73a8875385b995b885a49873b573957385739740b3a9b39884a787a387938493a983b783987354715371a3414031a94098409740b7a884a787a3a0739073807375a18571a471a371437175317031) = box27686_9_gram154_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x73a8875385b995b885a49873b573957385739740b3a9b39884a787a387938493a983b783987354715371a3414031a94098409740b7a884a787a3a0739073807375a18571a471a371437175317031 box27686_9_gram154_run0_eq (box27686_9_gram154_run32_eq)

def box27686_9_gram154 : Tree 12 := .close 39 0x73a8875385b995b885a49873b573957385739740b3a9b39884a787a387938493a983b783987354715371a3414031a94098409740b7a884a787a3a0739073807375a18571a471a371437175317031
private theorem box27686_9_gram154_checked : box27686_9_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram153_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram154_run (by decide +kernel)

private def box27686_9_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram153_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b198b19381739140b398879398739173a051503197405273907340313270984084a787a38493a471a371537143717031))).map Grid.toRows)
private def box27686_9_gram155_run0 : Option (Grid 12) := box27686_9_gram155_run0Rows.map Grid.ofRows
private theorem box27686_9_gram155_run0_eq : (box27686_9_gram153_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b198b19381739140b398879398739173a051503197405273907340313270984084a787a38493a471a371537143717031)) = box27686_9_gram155_run0 := by decide +kernel

private def box27686_9_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram155_run0.bind (run row27686Orientation.signs 2 0x52b6b265))).map Grid.toRows)
private def box27686_9_gram155_run32 : Option (Grid 12) := box27686_9_gram155_run32Rows.map Grid.ofRows
private theorem box27686_9_gram155_run32_eq : (box27686_9_gram155_run0.bind (run row27686Orientation.signs 2 0x52b6b265)) = box27686_9_gram155_run32 := by decide +kernel

private theorem box27686_9_gram155_run : box27686_9_gram153_right.bind (run row27686Orientation.signs 34 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b198b19381739140b398879398739173a051503197405273907340313270984084a787a38493a471a371537143717031) = box27686_9_gram155_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b198b19381739140b398879398739173a051503197405273907340313270984084a787a38493a471a371537143717031 box27686_9_gram155_run0_eq (box27686_9_gram155_run32_eq)

def box27686_9_gram155 : Tree 12 := .close 34 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b198b19381739140b398879398739173a051503197405273907340313270984084a787a38493a471a371537143717031
private theorem box27686_9_gram155_checked : box27686_9_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram153_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram155_run (by decide +kernel)

def box27686_9_gram153 : Tree 12 := .split 12 0x8793984084a78793849380739871974087a3917390737031 1 7 (-123738974783875) box27686_9_gram154 box27686_9_gram155
private theorem box27686_9_gram153_checked : box27686_9_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram149_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram153_run box27686_9_gram153_left_eq box27686_9_gram153_right_eq box27686_9_gram154_checked box27686_9_gram155_checked

def box27686_9_gram149 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (1031904567684) box27686_9_gram150 box27686_9_gram153
private theorem box27686_9_gram149_checked : box27686_9_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram145_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram149_run box27686_9_gram149_left_eq box27686_9_gram149_right_eq box27686_9_gram150_checked box27686_9_gram153_checked

def box27686_9_gram145 : Tree 12 := .split 7 0x9740a94197419541403143717031 1 10 (135438415910916) box27686_9_gram146 box27686_9_gram149
private theorem box27686_9_gram145_checked : box27686_9_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram135_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram145_run box27686_9_gram145_left_eq box27686_9_gram145_right_eq box27686_9_gram146_checked box27686_9_gram149_checked

def box27686_9_gram135 : Tree 12 := .split 0 0x0 1 7 (-135438415910918) box27686_9_gram136 box27686_9_gram145
theorem box27686_9_gram135_checked : box27686_9_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram119_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram135_run box27686_9_gram135_left_eq box27686_9_gram135_right_eq box27686_9_gram136_checked box27686_9_gram145_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
