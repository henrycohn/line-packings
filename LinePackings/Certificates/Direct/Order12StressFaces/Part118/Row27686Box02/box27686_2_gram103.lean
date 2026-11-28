module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram102_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_2_gram103_run0 : Option (Grid 12) := box27686_2_gram103_run0Rows.map Grid.ofRows
private theorem box27686_2_gram103_run0_eq : (box27686_2_gram102_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_2_gram103_run0 := by decide +kernel

private theorem box27686_2_gram103_run : box27686_2_gram102_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_2_gram103_run0 :=
  box27686_2_gram103_run0_eq

private def box27686_2_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram103_run0 0 0 3 7 (-14002409233223) false).map Grid.toRows)
private def box27686_2_gram103_left : Option (Grid 12) := box27686_2_gram103_leftRows.map Grid.ofRows
private theorem box27686_2_gram103_left_eq : splitChild? row27686Orientation.signs box27686_2_gram103_run0 0 0 3 7 (-14002409233223) false = box27686_2_gram103_left := by decide +kernel

private def box27686_2_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram103_run0 0 0 3 7 (-14002409233223) true).map Grid.toRows)
private def box27686_2_gram103_right : Option (Grid 12) := box27686_2_gram103_rightRows.map Grid.ofRows
private theorem box27686_2_gram103_right_eq : splitChild? row27686Orientation.signs box27686_2_gram103_run0 0 0 3 7 (-14002409233223) true = box27686_2_gram103_right := by decide +kernel

private def box27686_2_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram103_left.bind (run row27686Orientation.signs 5 0xa94197419541437575a3))).map Grid.toRows)
private def box27686_2_gram104_run0 : Option (Grid 12) := box27686_2_gram104_run0Rows.map Grid.ofRows
private theorem box27686_2_gram104_run0_eq : (box27686_2_gram103_left.bind (run row27686Orientation.signs 5 0xa94197419541437575a3)) = box27686_2_gram104_run0 := by decide +kernel

private theorem box27686_2_gram104_run : box27686_2_gram103_left.bind (run row27686Orientation.signs 5 0xa94197419541437575a3) = box27686_2_gram104_run0 :=
  box27686_2_gram104_run0_eq

private def box27686_2_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram104_run0 0 0 1 7 (-133219048460435) false).map Grid.toRows)
private def box27686_2_gram104_left : Option (Grid 12) := box27686_2_gram104_leftRows.map Grid.ofRows
private theorem box27686_2_gram104_left_eq : splitChild? row27686Orientation.signs box27686_2_gram104_run0 0 0 1 7 (-133219048460435) false = box27686_2_gram104_left := by decide +kernel

private def box27686_2_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram104_run0 0 0 1 7 (-133219048460435) true).map Grid.toRows)
private def box27686_2_gram104_right : Option (Grid 12) := box27686_2_gram104_rightRows.map Grid.ofRows
private theorem box27686_2_gram104_right_eq : splitChild? row27686Orientation.signs box27686_2_gram104_run0 0 0 1 7 (-133219048460435) true = box27686_2_gram104_right := by decide +kernel

private def box27686_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram104_left.bind (run row27686Orientation.signs 14 0x879384938091983197409173a041504140319740a471547143717031))).map Grid.toRows)
private def box27686_2_gram105_run0 : Option (Grid 12) := box27686_2_gram105_run0Rows.map Grid.ofRows
private theorem box27686_2_gram105_run0_eq : (box27686_2_gram104_left.bind (run row27686Orientation.signs 14 0x879384938091983197409173a041504140319740a471547143717031)) = box27686_2_gram105_run0 := by decide +kernel

private theorem box27686_2_gram105_run : box27686_2_gram104_left.bind (run row27686Orientation.signs 14 0x879384938091983197409173a041504140319740a471547143717031) = box27686_2_gram105_run0 :=
  box27686_2_gram105_run0_eq

private def box27686_2_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram105_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram105_left : Option (Grid 12) := box27686_2_gram105_leftRows.map Grid.ofRows
private theorem box27686_2_gram105_left_eq : splitChild? row27686Orientation.signs box27686_2_gram105_run0 0 0 1 10 (133219048460435) false = box27686_2_gram105_left := by decide +kernel

private def box27686_2_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram105_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram105_right : Option (Grid 12) := box27686_2_gram105_rightRows.map Grid.ofRows
private theorem box27686_2_gram105_right_eq : splitChild? row27686Orientation.signs box27686_2_gram105_run0 0 0 1 10 (133219048460435) true = box27686_2_gram105_right := by decide +kernel

private def box27686_2_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram105_left.bind (run row27686Orientation.signs 13 0xa09790a4a094a983a341a041a490a940a983a471a371a051a341))).map Grid.toRows)
private def box27686_2_gram106_run0 : Option (Grid 12) := box27686_2_gram106_run0Rows.map Grid.ofRows
private theorem box27686_2_gram106_run0_eq : (box27686_2_gram105_left.bind (run row27686Orientation.signs 13 0xa09790a4a094a983a341a041a490a940a983a471a371a051a341)) = box27686_2_gram106_run0 := by decide +kernel

private theorem box27686_2_gram106_run : box27686_2_gram105_left.bind (run row27686Orientation.signs 13 0xa09790a4a094a983a341a041a490a940a983a471a371a051a341) = box27686_2_gram106_run0 :=
  box27686_2_gram106_run0_eq

def box27686_2_gram106 : Tree 12 := .close 13 0xa09790a4a094a983a341a041a490a940a983a471a371a051a341
private theorem box27686_2_gram106_checked : box27686_2_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram105_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram106_run (by decide +kernel)

private def box27686_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram105_right.bind (run row27686Orientation.signs 19 0x9840847184a787a380a387938493a341a041984084a787a380a375a1a471a451a351a051a041))).map Grid.toRows)
private def box27686_2_gram107_run0 : Option (Grid 12) := box27686_2_gram107_run0Rows.map Grid.ofRows
private theorem box27686_2_gram107_run0_eq : (box27686_2_gram105_right.bind (run row27686Orientation.signs 19 0x9840847184a787a380a387938493a341a041984084a787a380a375a1a471a451a351a051a041)) = box27686_2_gram107_run0 := by decide +kernel

private theorem box27686_2_gram107_run : box27686_2_gram105_right.bind (run row27686Orientation.signs 19 0x9840847184a787a380a387938493a341a041984084a787a380a375a1a471a451a351a051a041) = box27686_2_gram107_run0 :=
  box27686_2_gram107_run0_eq

private def box27686_2_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram107_run0 0 0 3 7 (-26132656246120) false).map Grid.toRows)
private def box27686_2_gram107_left : Option (Grid 12) := box27686_2_gram107_leftRows.map Grid.ofRows
private theorem box27686_2_gram107_left_eq : splitChild? row27686Orientation.signs box27686_2_gram107_run0 0 0 3 7 (-26132656246120) false = box27686_2_gram107_left := by decide +kernel

private def box27686_2_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram107_run0 0 0 3 7 (-26132656246120) true).map Grid.toRows)
private def box27686_2_gram107_right : Option (Grid 12) := box27686_2_gram107_rightRows.map Grid.ofRows
private theorem box27686_2_gram107_right_eq : splitChild? row27686Orientation.signs box27686_2_gram107_run0 0 0 3 7 (-26132656246120) true = box27686_2_gram107_right := by decide +kernel

private def box27686_2_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram107_left.bind (run row27686Orientation.signs 32 0x95b885a48493987395738573a473a45354a19840974073a885a7a38787a3879384717031974073a8a38787a38793403198709740a38787a387939073a37143717031))).map Grid.toRows)
private def box27686_2_gram108_run0 : Option (Grid 12) := box27686_2_gram108_run0Rows.map Grid.ofRows
private theorem box27686_2_gram108_run0_eq : (box27686_2_gram107_left.bind (run row27686Orientation.signs 32 0x95b885a48493987395738573a473a45354a19840974073a885a7a38787a3879384717031974073a8a38787a38793403198709740a38787a387939073a37143717031)) = box27686_2_gram108_run0 := by decide +kernel

private def box27686_2_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram108_run0.bind (run row27686Orientation.signs 1 0x95b8))).map Grid.toRows)
private def box27686_2_gram108_run32 : Option (Grid 12) := box27686_2_gram108_run32Rows.map Grid.ofRows
private theorem box27686_2_gram108_run32_eq : (box27686_2_gram108_run0.bind (run row27686Orientation.signs 1 0x95b8)) = box27686_2_gram108_run32 := by decide +kernel

private theorem box27686_2_gram108_run : box27686_2_gram107_left.bind (run row27686Orientation.signs 33 0x95b885a48493987395738573a473a45354a19840974073a885a7a38787a3879384717031974073a8a38787a38793403198709740a38787a387939073a37143717031) = box27686_2_gram108_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x95b885a48493987395738573a473a45354a19840974073a885a7a38787a3879384717031974073a8a38787a38793403198709740a38787a387939073a37143717031 box27686_2_gram108_run0_eq (box27686_2_gram108_run32_eq)

def box27686_2_gram108 : Tree 12 := .close 33 0x95b885a48493987395738573a473a45354a19840974073a885a7a38787a3879384717031974073a8a38787a38793403198709740a38787a387939073a37143717031
private theorem box27686_2_gram108_checked : box27686_2_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram107_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram108_run (by decide +kernel)

private def box27686_2_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram107_right.bind (run row27686Orientation.signs 32 0x95b885a484939873b573957385735471a490b7a8b39887a375a3a9839873987085a7a38787a380a3879380919840a38787a38793849391739073847198709740a38787a3879390737031))).map Grid.toRows)
private def box27686_2_gram109_run0 : Option (Grid 12) := box27686_2_gram109_run0Rows.map Grid.ofRows
private theorem box27686_2_gram109_run0_eq : (box27686_2_gram107_right.bind (run row27686Orientation.signs 32 0x95b885a484939873b573957385735471a490b7a8b39887a375a3a9839873987085a7a38787a380a3879380919840a38787a38793849391739073847198709740a38787a3879390737031)) = box27686_2_gram109_run0 := by decide +kernel

private def box27686_2_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram109_run0.bind (run row27686Orientation.signs 5 0x95b885a484939873b573))).map Grid.toRows)
private def box27686_2_gram109_run32 : Option (Grid 12) := box27686_2_gram109_run32Rows.map Grid.ofRows
private theorem box27686_2_gram109_run32_eq : (box27686_2_gram109_run0.bind (run row27686Orientation.signs 5 0x95b885a484939873b573)) = box27686_2_gram109_run32 := by decide +kernel

private theorem box27686_2_gram109_run : box27686_2_gram107_right.bind (run row27686Orientation.signs 37 0x95b885a484939873b573957385735471a490b7a8b39887a375a3a9839873987085a7a38787a380a3879380919840a38787a38793849391739073847198709740a38787a3879390737031) = box27686_2_gram109_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x95b885a484939873b573957385735471a490b7a8b39887a375a3a9839873987085a7a38787a380a3879380919840a38787a38793849391739073847198709740a38787a3879390737031 box27686_2_gram109_run0_eq (box27686_2_gram109_run32_eq)

def box27686_2_gram109 : Tree 12 := .close 37 0x95b885a484939873b573957385735471a490b7a8b39887a375a3a9839873987085a7a38787a380a3879380919840a38787a38793849391739073847198709740a38787a3879390737031
private theorem box27686_2_gram109_checked : box27686_2_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram107_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram109_run (by decide +kernel)

def box27686_2_gram107 : Tree 12 := .split 19 0x9840847184a787a380a387938493a341a041984084a787a380a375a1a471a451a351a051a041 3 7 (-26132656246120) box27686_2_gram108 box27686_2_gram109
private theorem box27686_2_gram107_checked : box27686_2_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram105_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram107_run box27686_2_gram107_left_eq box27686_2_gram107_right_eq box27686_2_gram108_checked box27686_2_gram109_checked

def box27686_2_gram105 : Tree 12 := .split 14 0x879384938091983197409173a041504140319740a471547143717031 1 10 (133219048460435) box27686_2_gram106 box27686_2_gram107
private theorem box27686_2_gram105_checked : box27686_2_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram104_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram105_run box27686_2_gram105_left_eq box27686_2_gram105_right_eq box27686_2_gram106_checked box27686_2_gram107_checked

private def box27686_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram104_right.bind (run row27686Orientation.signs 12 0x879380919831917397409140a04170314031a47143717341))).map Grid.toRows)
private def box27686_2_gram110_run0 : Option (Grid 12) := box27686_2_gram110_run0Rows.map Grid.ofRows
private theorem box27686_2_gram110_run0_eq : (box27686_2_gram104_right.bind (run row27686Orientation.signs 12 0x879380919831917397409140a04170314031a47143717341)) = box27686_2_gram110_run0 := by decide +kernel

private theorem box27686_2_gram110_run : box27686_2_gram104_right.bind (run row27686Orientation.signs 12 0x879380919831917397409140a04170314031a47143717341) = box27686_2_gram110_run0 :=
  box27686_2_gram110_run0_eq

private def box27686_2_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram110_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram110_left : Option (Grid 12) := box27686_2_gram110_leftRows.map Grid.ofRows
private theorem box27686_2_gram110_left_eq : splitChild? row27686Orientation.signs box27686_2_gram110_run0 0 0 1 10 (133219048460435) false = box27686_2_gram110_left := by decide +kernel

private def box27686_2_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram110_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram110_right : Option (Grid 12) := box27686_2_gram110_rightRows.map Grid.ofRows
private theorem box27686_2_gram110_right_eq : splitChild? row27686Orientation.signs box27686_2_gram110_run0 0 0 1 10 (133219048460435) true = box27686_2_gram110_right := by decide +kernel

private def box27686_2_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram110_left.bind (run row27686Orientation.signs 10 0x73a88793a341a490a94073a8a983a083a471a371))).map Grid.toRows)
private def box27686_2_gram111_run0 : Option (Grid 12) := box27686_2_gram111_run0Rows.map Grid.ofRows
private theorem box27686_2_gram111_run0_eq : (box27686_2_gram110_left.bind (run row27686Orientation.signs 10 0x73a88793a341a490a94073a8a983a083a471a371)) = box27686_2_gram111_run0 := by decide +kernel

private theorem box27686_2_gram111_run : box27686_2_gram110_left.bind (run row27686Orientation.signs 10 0x73a88793a341a490a94073a8a983a083a471a371) = box27686_2_gram111_run0 :=
  box27686_2_gram111_run0_eq

def box27686_2_gram111 : Tree 12 := .close 10 0x73a88793a341a490a94073a8a983a083a471a371
private theorem box27686_2_gram111_checked : box27686_2_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram110_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram111_run (by decide +kernel)

private def box27686_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram110_right.bind (run row27686Orientation.signs 8 0x9840847187a380a38493a341a041a471))).map Grid.toRows)
private def box27686_2_gram112_run0 : Option (Grid 12) := box27686_2_gram112_run0Rows.map Grid.ofRows
private theorem box27686_2_gram112_run0_eq : (box27686_2_gram110_right.bind (run row27686Orientation.signs 8 0x9840847187a380a38493a341a041a471)) = box27686_2_gram112_run0 := by decide +kernel

private theorem box27686_2_gram112_run : box27686_2_gram110_right.bind (run row27686Orientation.signs 8 0x9840847187a380a38493a341a041a471) = box27686_2_gram112_run0 :=
  box27686_2_gram112_run0_eq

private def box27686_2_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram112_run0 0 0 1 7 (-121365217037356) false).map Grid.toRows)
private def box27686_2_gram112_left : Option (Grid 12) := box27686_2_gram112_leftRows.map Grid.ofRows
private theorem box27686_2_gram112_left_eq : splitChild? row27686Orientation.signs box27686_2_gram112_run0 0 0 1 7 (-121365217037356) false = box27686_2_gram112_left := by decide +kernel

private def box27686_2_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram112_run0 0 0 1 7 (-121365217037356) true).map Grid.toRows)
private def box27686_2_gram112_right : Option (Grid 12) := box27686_2_gram112_rightRows.map Grid.ofRows
private theorem box27686_2_gram112_right_eq : splitChild? row27686Orientation.signs box27686_2_gram112_run0 0 0 1 7 (-121365217037356) true = box27686_2_gram112_right := by decide +kernel

private def box27686_2_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram112_left.bind (run row27686Orientation.signs 10 0xa094a983a083a371a04173a88793a471a3717341))).map Grid.toRows)
private def box27686_2_gram113_run0 : Option (Grid 12) := box27686_2_gram113_run0Rows.map Grid.ofRows
private theorem box27686_2_gram113_run0_eq : (box27686_2_gram112_left.bind (run row27686Orientation.signs 10 0xa094a983a083a371a04173a88793a471a3717341)) = box27686_2_gram113_run0 := by decide +kernel

private theorem box27686_2_gram113_run : box27686_2_gram112_left.bind (run row27686Orientation.signs 10 0xa094a983a083a371a04173a88793a471a3717341) = box27686_2_gram113_run0 :=
  box27686_2_gram113_run0_eq

def box27686_2_gram113 : Tree 12 := .close 10 0xa094a983a083a371a04173a88793a471a3717341
private theorem box27686_2_gram113_checked : box27686_2_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram112_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram113_run (by decide +kernel)

private def box27686_2_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram112_right.bind (run row27686Orientation.signs 6 0x73a88793a371974073417031))).map Grid.toRows)
private def box27686_2_gram114_run0 : Option (Grid 12) := box27686_2_gram114_run0Rows.map Grid.ofRows
private theorem box27686_2_gram114_run0_eq : (box27686_2_gram112_right.bind (run row27686Orientation.signs 6 0x73a88793a371974073417031)) = box27686_2_gram114_run0 := by decide +kernel

private theorem box27686_2_gram114_run : box27686_2_gram112_right.bind (run row27686Orientation.signs 6 0x73a88793a371974073417031) = box27686_2_gram114_run0 :=
  box27686_2_gram114_run0_eq

def box27686_2_gram114 : Tree 12 := .close 6 0x73a88793a371974073417031
private theorem box27686_2_gram114_checked : box27686_2_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram112_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram114_run (by decide +kernel)

def box27686_2_gram112 : Tree 12 := .split 8 0x9840847187a380a38493a341a041a471 1 7 (-121365217037356) box27686_2_gram113 box27686_2_gram114
private theorem box27686_2_gram112_checked : box27686_2_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram110_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram112_run box27686_2_gram112_left_eq box27686_2_gram112_right_eq box27686_2_gram113_checked box27686_2_gram114_checked

def box27686_2_gram110 : Tree 12 := .split 12 0x879380919831917397409140a04170314031a47143717341 1 10 (133219048460435) box27686_2_gram111 box27686_2_gram112
private theorem box27686_2_gram110_checked : box27686_2_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram104_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram110_run box27686_2_gram110_left_eq box27686_2_gram110_right_eq box27686_2_gram111_checked box27686_2_gram112_checked

def box27686_2_gram104 : Tree 12 := .split 5 0xa94197419541437575a3 1 7 (-133219048460435) box27686_2_gram105 box27686_2_gram110
private theorem box27686_2_gram104_checked : box27686_2_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram103_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram104_run box27686_2_gram104_left_eq box27686_2_gram104_right_eq box27686_2_gram105_checked box27686_2_gram110_checked

private theorem box27686_2_gram115_run : box27686_2_gram103_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram103_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram103_right

private def box27686_2_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram103_right 0 0 1 7 (-133219048460435) false).map Grid.toRows)
private def box27686_2_gram115_left : Option (Grid 12) := box27686_2_gram115_leftRows.map Grid.ofRows
private theorem box27686_2_gram115_left_eq : splitChild? row27686Orientation.signs box27686_2_gram103_right 0 0 1 7 (-133219048460435) false = box27686_2_gram115_left := by decide +kernel

private def box27686_2_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram103_right 0 0 1 7 (-133219048460435) true).map Grid.toRows)
private def box27686_2_gram115_right : Option (Grid 12) := box27686_2_gram115_rightRows.map Grid.ofRows
private theorem box27686_2_gram115_right_eq : splitChild? row27686Orientation.signs box27686_2_gram103_right 0 0 1 7 (-133219048460435) true = box27686_2_gram115_right := by decide +kernel

private def box27686_2_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram115_left.bind (run row27686Orientation.signs 10 0x907340319740a974957450734371974175317031))).map Grid.toRows)
private def box27686_2_gram116_run0 : Option (Grid 12) := box27686_2_gram116_run0Rows.map Grid.ofRows
private theorem box27686_2_gram116_run0_eq : (box27686_2_gram115_left.bind (run row27686Orientation.signs 10 0x907340319740a974957450734371974175317031)) = box27686_2_gram116_run0 := by decide +kernel

private theorem box27686_2_gram116_run : box27686_2_gram115_left.bind (run row27686Orientation.signs 10 0x907340319740a974957450734371974175317031) = box27686_2_gram116_run0 :=
  box27686_2_gram116_run0_eq

private def box27686_2_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram116_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram116_left : Option (Grid 12) := box27686_2_gram116_leftRows.map Grid.ofRows
private theorem box27686_2_gram116_left_eq : splitChild? row27686Orientation.signs box27686_2_gram116_run0 0 0 1 10 (133219048460435) false = box27686_2_gram116_left := by decide +kernel

private def box27686_2_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram116_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram116_right : Option (Grid 12) := box27686_2_gram116_rightRows.map Grid.ofRows
private theorem box27686_2_gram116_right_eq : splitChild? row27686Orientation.signs box27686_2_gram116_run0 0 0 1 10 (133219048460435) true = box27686_2_gram116_right := by decide +kernel

private def box27686_2_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram116_left.bind (run row27686Orientation.signs 21 0xa097a094a983a341a490987080a987a380a3a983a341a490a940a9839853a341a041957375a1a471a051))).map Grid.toRows)
private def box27686_2_gram117_run0 : Option (Grid 12) := box27686_2_gram117_run0Rows.map Grid.ofRows
private theorem box27686_2_gram117_run0_eq : (box27686_2_gram116_left.bind (run row27686Orientation.signs 21 0xa097a094a983a341a490987080a987a380a3a983a341a490a940a9839853a341a041957375a1a471a051)) = box27686_2_gram117_run0 := by decide +kernel

private theorem box27686_2_gram117_run : box27686_2_gram116_left.bind (run row27686Orientation.signs 21 0xa097a094a983a341a490987080a987a380a3a983a341a490a940a9839853a341a041957375a1a471a051) = box27686_2_gram117_run0 :=
  box27686_2_gram117_run0_eq

def box27686_2_gram117 : Tree 12 := .close 21 0xa097a094a983a341a490987080a987a380a3a983a341a490a940a9839853a341a041957375a1a471a051
private theorem box27686_2_gram117_checked : box27686_2_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram116_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram117_run (by decide +kernel)

private def box27686_2_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram116_right.bind (run row27686Orientation.signs 8 0x87a380a3a341a04175a1a471a451a051))).map Grid.toRows)
private def box27686_2_gram118_run0 : Option (Grid 12) := box27686_2_gram118_run0Rows.map Grid.ofRows
private theorem box27686_2_gram118_run0_eq : (box27686_2_gram116_right.bind (run row27686Orientation.signs 8 0x87a380a3a341a04175a1a471a451a051)) = box27686_2_gram118_run0 := by decide +kernel

private theorem box27686_2_gram118_run : box27686_2_gram116_right.bind (run row27686Orientation.signs 8 0x87a380a3a341a04175a1a471a451a051) = box27686_2_gram118_run0 :=
  box27686_2_gram118_run0_eq

private def box27686_2_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram118_run0 0 0 3 7 (-1872162220327) false).map Grid.toRows)
private def box27686_2_gram118_left : Option (Grid 12) := box27686_2_gram118_leftRows.map Grid.ofRows
private theorem box27686_2_gram118_left_eq : splitChild? row27686Orientation.signs box27686_2_gram118_run0 0 0 3 7 (-1872162220327) false = box27686_2_gram118_left := by decide +kernel

private def box27686_2_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram118_run0 0 0 3 7 (-1872162220327) true).map Grid.toRows)
private def box27686_2_gram118_right : Option (Grid 12) := box27686_2_gram118_rightRows.map Grid.ofRows
private theorem box27686_2_gram118_right_eq : splitChild? row27686Orientation.signs box27686_2_gram118_run0 0 0 3 7 (-1872162220327) true = box27686_2_gram118_right := by decide +kernel

private def box27686_2_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram118_left.bind (run row27686Orientation.signs 32 0x95b885a484939873b573957385735471a490b39887a375a3a98398739870a38787a387939870b7a885a780a7a38787a38073a38787a38793984080a7a3878793849384719870974084a787a38793907380738091a34140319870974087a39173907343717031))).map Grid.toRows)
private def box27686_2_gram119_run0 : Option (Grid 12) := box27686_2_gram119_run0Rows.map Grid.ofRows
private theorem box27686_2_gram119_run0_eq : (box27686_2_gram118_left.bind (run row27686Orientation.signs 32 0x95b885a484939873b573957385735471a490b39887a375a3a98398739870a38787a387939870b7a885a780a7a38787a38073a38787a38793984080a7a3878793849384719870974084a787a38793907380738091a34140319870974087a39173907343717031)) = box27686_2_gram119_run0 := by decide +kernel

private def box27686_2_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram119_run0.bind (run row27686Orientation.signs 19 0x95b885a484939873b573957385735471a490b39887a375a3a98398739870a38787a387939870))).map Grid.toRows)
private def box27686_2_gram119_run32 : Option (Grid 12) := box27686_2_gram119_run32Rows.map Grid.ofRows
private theorem box27686_2_gram119_run32_eq : (box27686_2_gram119_run0.bind (run row27686Orientation.signs 19 0x95b885a484939873b573957385735471a490b39887a375a3a98398739870a38787a387939870)) = box27686_2_gram119_run32 := by decide +kernel

private theorem box27686_2_gram119_run : box27686_2_gram118_left.bind (run row27686Orientation.signs 51 0x95b885a484939873b573957385735471a490b39887a375a3a98398739870a38787a387939870b7a885a780a7a38787a38073a38787a38793984080a7a3878793849384719870974084a787a38793907380738091a34140319870974087a39173907343717031) = box27686_2_gram119_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x95b885a484939873b573957385735471a490b39887a375a3a98398739870a38787a387939870b7a885a780a7a38787a38073a38787a38793984080a7a3878793849384719870974084a787a38793907380738091a34140319870974087a39173907343717031 box27686_2_gram119_run0_eq (box27686_2_gram119_run32_eq)

def box27686_2_gram119 : Tree 12 := .close 51 0x95b885a484939873b573957385735471a490b39887a375a3a98398739870a38787a387939870b7a885a780a7a38787a38073a38787a38793984080a7a3878793849384719870974084a787a38793907380738091a34140319870974087a39173907343717031
private theorem box27686_2_gram119_checked : box27686_2_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram118_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram119_run (by decide +kernel)

private def box27686_2_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram118_right.bind (run row27686Orientation.signs 27 0x73a8a37575a387939873a38787a38793a341a490987080a787a38793a98390738073a3519870a370974087a390738073537175317031))).map Grid.toRows)
private def box27686_2_gram120_run0 : Option (Grid 12) := box27686_2_gram120_run0Rows.map Grid.ofRows
private theorem box27686_2_gram120_run0_eq : (box27686_2_gram118_right.bind (run row27686Orientation.signs 27 0x73a8a37575a387939873a38787a38793a341a490987080a787a38793a98390738073a3519870a370974087a390738073537175317031)) = box27686_2_gram120_run0 := by decide +kernel

private theorem box27686_2_gram120_run : box27686_2_gram118_right.bind (run row27686Orientation.signs 27 0x73a8a37575a387939873a38787a38793a341a490987080a787a38793a98390738073a3519870a370974087a390738073537175317031) = box27686_2_gram120_run0 :=
  box27686_2_gram120_run0_eq

def box27686_2_gram120 : Tree 12 := .close 27 0x73a8a37575a387939873a38787a38793a341a490987080a787a38793a98390738073a3519870a370974087a390738073537175317031
private theorem box27686_2_gram120_checked : box27686_2_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram118_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram120_run (by decide +kernel)

def box27686_2_gram118 : Tree 12 := .split 8 0x87a380a3a341a04175a1a471a451a051 3 7 (-1872162220327) box27686_2_gram119 box27686_2_gram120
private theorem box27686_2_gram118_checked : box27686_2_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram116_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram118_run box27686_2_gram118_left_eq box27686_2_gram118_right_eq box27686_2_gram119_checked box27686_2_gram120_checked

def box27686_2_gram116 : Tree 12 := .split 10 0x907340319740a974957450734371974175317031 1 10 (133219048460435) box27686_2_gram117 box27686_2_gram118
private theorem box27686_2_gram116_checked : box27686_2_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram115_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram116_run box27686_2_gram116_left_eq box27686_2_gram116_right_eq box27686_2_gram117_checked box27686_2_gram118_checked

private def box27686_2_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram115_right.bind (run row27686Orientation.signs 8 0x917397409140a9414031437197417031))).map Grid.toRows)
private def box27686_2_gram121_run0 : Option (Grid 12) := box27686_2_gram121_run0Rows.map Grid.ofRows
private theorem box27686_2_gram121_run0_eq : (box27686_2_gram115_right.bind (run row27686Orientation.signs 8 0x917397409140a9414031437197417031)) = box27686_2_gram121_run0 := by decide +kernel

private theorem box27686_2_gram121_run : box27686_2_gram115_right.bind (run row27686Orientation.signs 8 0x917397409140a9414031437197417031) = box27686_2_gram121_run0 :=
  box27686_2_gram121_run0_eq

private def box27686_2_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram121_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram121_left : Option (Grid 12) := box27686_2_gram121_leftRows.map Grid.ofRows
private theorem box27686_2_gram121_left_eq : splitChild? row27686Orientation.signs box27686_2_gram121_run0 0 0 1 10 (133219048460435) false = box27686_2_gram121_left := by decide +kernel

private def box27686_2_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram121_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram121_right : Option (Grid 12) := box27686_2_gram121_rightRows.map Grid.ofRows
private theorem box27686_2_gram121_right_eq : splitChild? row27686Orientation.signs box27686_2_gram121_run0 0 0 1 10 (133219048460435) true = box27686_2_gram121_right := by decide +kernel

private def box27686_2_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram121_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a9839873a341a490984084a787a380a387938493a983a341a490984084a787a380a3a983a341a490984084a787a380a387938493a9839871a341a49087a3a9839871a341a49087a3a983a341a490a9839871a94087a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_2_gram122_run0 : Option (Grid 12) := box27686_2_gram122_run0Rows.map Grid.ofRows
private theorem box27686_2_gram122_run0_eq : (box27686_2_gram121_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a9839873a341a490984084a787a380a387938493a983a341a490984084a787a380a3a983a341a490984084a787a380a387938493a9839871a341a49087a3a9839871a341a49087a3a983a341a490a9839871a94087a3a051a341a041504154a1a471)) = box27686_2_gram122_run0 := by decide +kernel

private def box27686_2_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram122_run0.bind (run row27686Orientation.signs 20 0xa09790a4a094a9839873a341a490984084a787a380a387938493a983a341a490984084a787a380a3))).map Grid.toRows)
private def box27686_2_gram122_run32 : Option (Grid 12) := box27686_2_gram122_run32Rows.map Grid.ofRows
private theorem box27686_2_gram122_run32_eq : (box27686_2_gram122_run0.bind (run row27686Orientation.signs 20 0xa09790a4a094a9839873a341a490984084a787a380a387938493a983a341a490984084a787a380a3)) = box27686_2_gram122_run32 := by decide +kernel

private theorem box27686_2_gram122_run : box27686_2_gram121_left.bind (run row27686Orientation.signs 52 0xa09790a4a094a9839873a341a490984084a787a380a387938493a983a341a490984084a787a380a3a983a341a490984084a787a380a387938493a9839871a341a49087a3a9839871a341a49087a3a983a341a490a9839871a94087a3a051a341a041504154a1a471) = box27686_2_gram122_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xa09790a4a094a9839873a341a490984084a787a380a387938493a983a341a490984084a787a380a3a983a341a490984084a787a380a387938493a9839871a341a49087a3a9839871a341a49087a3a983a341a490a9839871a94087a3a051a341a041504154a1a471 box27686_2_gram122_run0_eq (box27686_2_gram122_run32_eq)

def box27686_2_gram122 : Tree 12 := .close 52 0xa09790a4a094a9839873a341a490984084a787a380a387938493a983a341a490984084a787a380a3a983a341a490984084a787a380a387938493a9839871a341a49087a3a9839871a341a49087a3a983a341a490a9839871a94087a3a051a341a041504154a1a471
private theorem box27686_2_gram122_checked : box27686_2_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram121_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram122_run (by decide +kernel)

private def box27686_2_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram121_right.bind (run row27686Orientation.signs 7 0x987187a3a051a341507375a1a471))).map Grid.toRows)
private def box27686_2_gram123_run0 : Option (Grid 12) := box27686_2_gram123_run0Rows.map Grid.ofRows
private theorem box27686_2_gram123_run0_eq : (box27686_2_gram121_right.bind (run row27686Orientation.signs 7 0x987187a3a051a341507375a1a471)) = box27686_2_gram123_run0 := by decide +kernel

private theorem box27686_2_gram123_run : box27686_2_gram121_right.bind (run row27686Orientation.signs 7 0x987187a3a051a341507375a1a471) = box27686_2_gram123_run0 :=
  box27686_2_gram123_run0_eq

private def box27686_2_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram123_run0 0 0 3 7 (-1872162220327) false).map Grid.toRows)
private def box27686_2_gram123_left : Option (Grid 12) := box27686_2_gram123_leftRows.map Grid.ofRows
private theorem box27686_2_gram123_left_eq : splitChild? row27686Orientation.signs box27686_2_gram123_run0 0 0 3 7 (-1872162220327) false = box27686_2_gram123_left := by decide +kernel

private def box27686_2_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram123_run0 0 0 3 7 (-1872162220327) true).map Grid.toRows)
private def box27686_2_gram123_right : Option (Grid 12) := box27686_2_gram123_rightRows.map Grid.ofRows
private theorem box27686_2_gram123_right_eq : splitChild? row27686Orientation.signs box27686_2_gram123_run0 0 0 3 7 (-1872162220327) true = box27686_2_gram123_right := by decide +kernel

private def box27686_2_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram123_left.bind (run row27686Orientation.signs 32 0x8793984084a78793849380919840974084a787938493984084a78793849391739073807380919840974084a787a38793849391739073807380919871a3414031914343717031))).map Grid.toRows)
private def box27686_2_gram124_run0 : Option (Grid 12) := box27686_2_gram124_run0Rows.map Grid.ofRows
private theorem box27686_2_gram124_run0_eq : (box27686_2_gram123_left.bind (run row27686Orientation.signs 32 0x8793984084a78793849380919840974084a787938493984084a78793849391739073807380919840974084a787a38793849391739073807380919871a3414031914343717031)) = box27686_2_gram124_run0 := by decide +kernel

private def box27686_2_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram124_run0.bind (run row27686Orientation.signs 3 0x8793984084a7))).map Grid.toRows)
private def box27686_2_gram124_run32 : Option (Grid 12) := box27686_2_gram124_run32Rows.map Grid.ofRows
private theorem box27686_2_gram124_run32_eq : (box27686_2_gram124_run0.bind (run row27686Orientation.signs 3 0x8793984084a7)) = box27686_2_gram124_run32 := by decide +kernel

private theorem box27686_2_gram124_run : box27686_2_gram123_left.bind (run row27686Orientation.signs 35 0x8793984084a78793849380919840974084a787938493984084a78793849391739073807380919840974084a787a38793849391739073807380919871a3414031914343717031) = box27686_2_gram124_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x8793984084a78793849380919840974084a787938493984084a78793849391739073807380919840974084a787a38793849391739073807380919871a3414031914343717031 box27686_2_gram124_run0_eq (box27686_2_gram124_run32_eq)

private def box27686_2_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram124_run32 0 0 1 7 (-121365217037356) false).map Grid.toRows)
private def box27686_2_gram124_left : Option (Grid 12) := box27686_2_gram124_leftRows.map Grid.ofRows
private theorem box27686_2_gram124_left_eq : splitChild? row27686Orientation.signs box27686_2_gram124_run32 0 0 1 7 (-121365217037356) false = box27686_2_gram124_left := by decide +kernel

private def box27686_2_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram124_run32 0 0 1 7 (-121365217037356) true).map Grid.toRows)
private def box27686_2_gram124_right : Option (Grid 12) := box27686_2_gram124_rightRows.map Grid.ofRows
private theorem box27686_2_gram124_right_eq : splitChild? row27686Orientation.signs box27686_2_gram124_run32 0 0 1 7 (-121365217037356) true = box27686_2_gram124_right := by decide +kernel

private def box27686_2_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram124_left.bind (run row27686Orientation.signs 11 0xa793a983a371a940974073a8a0739073a471a3717031))).map Grid.toRows)
private def box27686_2_gram125_run0 : Option (Grid 12) := box27686_2_gram125_run0Rows.map Grid.ofRows
private theorem box27686_2_gram125_run0_eq : (box27686_2_gram124_left.bind (run row27686Orientation.signs 11 0xa793a983a371a940974073a8a0739073a471a3717031)) = box27686_2_gram125_run0 := by decide +kernel

private theorem box27686_2_gram125_run : box27686_2_gram124_left.bind (run row27686Orientation.signs 11 0xa793a983a371a940974073a8a0739073a471a3717031) = box27686_2_gram125_run0 :=
  box27686_2_gram125_run0_eq

def box27686_2_gram125 : Tree 12 := .close 11 0xa793a983a371a940974073a8a0739073a471a3717031
private theorem box27686_2_gram125_checked : box27686_2_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram124_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram125_run (by decide +kernel)

private def box27686_2_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram124_right.bind (run row27686Orientation.signs 4 0x73a8879373a8a371))).map Grid.toRows)
private def box27686_2_gram126_run0 : Option (Grid 12) := box27686_2_gram126_run0Rows.map Grid.ofRows
private theorem box27686_2_gram126_run0_eq : (box27686_2_gram124_right.bind (run row27686Orientation.signs 4 0x73a8879373a8a371)) = box27686_2_gram126_run0 := by decide +kernel

private theorem box27686_2_gram126_run : box27686_2_gram124_right.bind (run row27686Orientation.signs 4 0x73a8879373a8a371) = box27686_2_gram126_run0 :=
  box27686_2_gram126_run0_eq

def box27686_2_gram126 : Tree 12 := .close 4 0x73a8879373a8a371
private theorem box27686_2_gram126_checked : box27686_2_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram124_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram126_run (by decide +kernel)

def box27686_2_gram124 : Tree 12 := .split 35 0x8793984084a78793849380919840974084a787938493984084a78793849391739073807380919840974084a787a38793849391739073807380919871a3414031914343717031 1 7 (-121365217037356) box27686_2_gram125 box27686_2_gram126
private theorem box27686_2_gram124_checked : box27686_2_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram123_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram124_run box27686_2_gram124_left_eq box27686_2_gram124_right_eq box27686_2_gram125_checked box27686_2_gram126_checked

private def box27686_2_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram123_right.bind (run row27686Orientation.signs 19 0x984084a7879384939840974084a787938493984084a787938493b78390738073974087a37031))).map Grid.toRows)
private def box27686_2_gram127_run0 : Option (Grid 12) := box27686_2_gram127_run0Rows.map Grid.ofRows
private theorem box27686_2_gram127_run0_eq : (box27686_2_gram123_right.bind (run row27686Orientation.signs 19 0x984084a7879384939840974084a787938493984084a787938493b78390738073974087a37031)) = box27686_2_gram127_run0 := by decide +kernel

private theorem box27686_2_gram127_run : box27686_2_gram123_right.bind (run row27686Orientation.signs 19 0x984084a7879384939840974084a787938493984084a787938493b78390738073974087a37031) = box27686_2_gram127_run0 :=
  box27686_2_gram127_run0_eq

private def box27686_2_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram127_run0 0 0 1 7 (-121365217037356) false).map Grid.toRows)
private def box27686_2_gram127_left : Option (Grid 12) := box27686_2_gram127_leftRows.map Grid.ofRows
private theorem box27686_2_gram127_left_eq : splitChild? row27686Orientation.signs box27686_2_gram127_run0 0 0 1 7 (-121365217037356) false = box27686_2_gram127_left := by decide +kernel

private def box27686_2_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram127_run0 0 0 1 7 (-121365217037356) true).map Grid.toRows)
private def box27686_2_gram127_right : Option (Grid 12) := box27686_2_gram127_rightRows.map Grid.ofRows
private theorem box27686_2_gram127_right_eq : splitChild? row27686Orientation.signs box27686_2_gram127_run0 0 0 1 7 (-121365217037356) true = box27686_2_gram127_right := by decide +kernel

private def box27686_2_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram127_left.bind (run row27686Orientation.signs 19 0xa094a0848493a98398738073a3414031a490a94084a787a3a983a0739073a471a37143717031))).map Grid.toRows)
private def box27686_2_gram128_run0 : Option (Grid 12) := box27686_2_gram128_run0Rows.map Grid.ofRows
private theorem box27686_2_gram128_run0_eq : (box27686_2_gram127_left.bind (run row27686Orientation.signs 19 0xa094a0848493a98398738073a3414031a490a94084a787a3a983a0739073a471a37143717031)) = box27686_2_gram128_run0 := by decide +kernel

private theorem box27686_2_gram128_run : box27686_2_gram127_left.bind (run row27686Orientation.signs 19 0xa094a0848493a98398738073a3414031a490a94084a787a3a983a0739073a471a37143717031) = box27686_2_gram128_run0 :=
  box27686_2_gram128_run0_eq

def box27686_2_gram128 : Tree 12 := .close 19 0xa094a0848493a98398738073a3414031a490a94084a787a3a983a0739073a471a37143717031
private theorem box27686_2_gram128_checked : box27686_2_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram127_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram128_run (by decide +kernel)

private def box27686_2_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram127_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573a2735273a3713270b3a973a8b3988793a9839873a9409740b79487a3a073907375a1a471a3717031))).map Grid.toRows)
private def box27686_2_gram129_run0 : Option (Grid 12) := box27686_2_gram129_run0Rows.map Grid.ofRows
private theorem box27686_2_gram129_run0_eq : (box27686_2_gram127_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573a2735273a3713270b3a973a8b3988793a9839873a9409740b79487a3a073907375a1a471a3717031)) = box27686_2_gram129_run0 := by decide +kernel

private theorem box27686_2_gram129_run : box27686_2_gram127_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573a2735273a3713270b3a973a8b3988793a9839873a9409740b79487a3a073907375a1a471a3717031) = box27686_2_gram129_run0 :=
  box27686_2_gram129_run0_eq

def box27686_2_gram129 : Tree 12 := .close 23 0x52b6b2a3b573a2735273a3713270b3a973a8b3988793a9839873a9409740b79487a3a073907375a1a471a3717031
private theorem box27686_2_gram129_checked : box27686_2_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram127_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram129_run (by decide +kernel)

def box27686_2_gram127 : Tree 12 := .split 19 0x984084a7879384939840974084a787938493984084a787938493b78390738073974087a37031 1 7 (-121365217037356) box27686_2_gram128 box27686_2_gram129
private theorem box27686_2_gram127_checked : box27686_2_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram123_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram127_run box27686_2_gram127_left_eq box27686_2_gram127_right_eq box27686_2_gram128_checked box27686_2_gram129_checked

def box27686_2_gram123 : Tree 12 := .split 7 0x987187a3a051a341507375a1a471 3 7 (-1872162220327) box27686_2_gram124 box27686_2_gram127
private theorem box27686_2_gram123_checked : box27686_2_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram121_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram123_run box27686_2_gram123_left_eq box27686_2_gram123_right_eq box27686_2_gram124_checked box27686_2_gram127_checked

def box27686_2_gram121 : Tree 12 := .split 8 0x917397409140a9414031437197417031 1 10 (133219048460435) box27686_2_gram122 box27686_2_gram123
private theorem box27686_2_gram121_checked : box27686_2_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram115_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram121_run box27686_2_gram121_left_eq box27686_2_gram121_right_eq box27686_2_gram122_checked box27686_2_gram123_checked

def box27686_2_gram115 : Tree 12 := .split 0 0x0 1 7 (-133219048460435) box27686_2_gram116 box27686_2_gram121
private theorem box27686_2_gram115_checked : box27686_2_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram103_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram115_run box27686_2_gram115_left_eq box27686_2_gram115_right_eq box27686_2_gram116_checked box27686_2_gram121_checked

def box27686_2_gram103 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (-14002409233223) box27686_2_gram104 box27686_2_gram115
theorem box27686_2_gram103_checked : box27686_2_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram102_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram103_run box27686_2_gram103_left_eq box27686_2_gram103_right_eq box27686_2_gram104_checked box27686_2_gram115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
