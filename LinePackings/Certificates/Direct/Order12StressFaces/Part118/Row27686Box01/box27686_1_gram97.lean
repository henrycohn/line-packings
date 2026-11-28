module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram96_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_1_gram97_run0 : Option (Grid 12) := box27686_1_gram97_run0Rows.map Grid.ofRows
private theorem box27686_1_gram97_run0_eq : (box27686_1_gram96_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_1_gram97_run0 := by decide +kernel

private theorem box27686_1_gram97_run : box27686_1_gram96_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_1_gram97_run0 :=
  box27686_1_gram97_run0_eq

private def box27686_1_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram97_run0 0 0 3 7 (-14426060611487) false).map Grid.toRows)
private def box27686_1_gram97_left : Option (Grid 12) := box27686_1_gram97_leftRows.map Grid.ofRows
private theorem box27686_1_gram97_left_eq : splitChild? row27686Orientation.signs box27686_1_gram97_run0 0 0 3 7 (-14426060611487) false = box27686_1_gram97_left := by decide +kernel

private def box27686_1_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram97_run0 0 0 3 7 (-14426060611487) true).map Grid.toRows)
private def box27686_1_gram97_right : Option (Grid 12) := box27686_1_gram97_rightRows.map Grid.ofRows
private theorem box27686_1_gram97_right_eq : splitChild? row27686Orientation.signs box27686_1_gram97_run0 0 0 3 7 (-14426060611487) true = box27686_1_gram97_right := by decide +kernel

private def box27686_1_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram97_left.bind (run row27686Orientation.signs 4 0xa941974143714375))).map Grid.toRows)
private def box27686_1_gram98_run0 : Option (Grid 12) := box27686_1_gram98_run0Rows.map Grid.ofRows
private theorem box27686_1_gram98_run0_eq : (box27686_1_gram97_left.bind (run row27686Orientation.signs 4 0xa941974143714375)) = box27686_1_gram98_run0 := by decide +kernel

private theorem box27686_1_gram98_run : box27686_1_gram97_left.bind (run row27686Orientation.signs 4 0xa941974143714375) = box27686_1_gram98_run0 :=
  box27686_1_gram98_run0_eq

private def box27686_1_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram98_run0 0 0 1 7 (-132902723294452) false).map Grid.toRows)
private def box27686_1_gram98_left : Option (Grid 12) := box27686_1_gram98_leftRows.map Grid.ofRows
private theorem box27686_1_gram98_left_eq : splitChild? row27686Orientation.signs box27686_1_gram98_run0 0 0 1 7 (-132902723294452) false = box27686_1_gram98_left := by decide +kernel

private def box27686_1_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram98_run0 0 0 1 7 (-132902723294452) true).map Grid.toRows)
private def box27686_1_gram98_right : Option (Grid 12) := box27686_1_gram98_rightRows.map Grid.ofRows
private theorem box27686_1_gram98_right_eq : splitChild? row27686Orientation.signs box27686_1_gram98_run0 0 0 1 7 (-132902723294452) true = box27686_1_gram98_right := by decide +kernel

private def box27686_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram98_left.bind (run row27686Orientation.signs 15 0x8793849380919831917397409073a041504140319740a471547143717031))).map Grid.toRows)
private def box27686_1_gram99_run0 : Option (Grid 12) := box27686_1_gram99_run0Rows.map Grid.ofRows
private theorem box27686_1_gram99_run0_eq : (box27686_1_gram98_left.bind (run row27686Orientation.signs 15 0x8793849380919831917397409073a041504140319740a471547143717031)) = box27686_1_gram99_run0 := by decide +kernel

private theorem box27686_1_gram99_run : box27686_1_gram98_left.bind (run row27686Orientation.signs 15 0x8793849380919831917397409073a041504140319740a471547143717031) = box27686_1_gram99_run0 :=
  box27686_1_gram99_run0_eq

private def box27686_1_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram99_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram99_left : Option (Grid 12) := box27686_1_gram99_leftRows.map Grid.ofRows
private theorem box27686_1_gram99_left_eq : splitChild? row27686Orientation.signs box27686_1_gram99_run0 0 0 1 10 (132902723294452) false = box27686_1_gram99_left := by decide +kernel

private def box27686_1_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram99_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram99_right : Option (Grid 12) := box27686_1_gram99_rightRows.map Grid.ofRows
private theorem box27686_1_gram99_right_eq : splitChild? row27686Orientation.signs box27686_1_gram99_run0 0 0 1 10 (132902723294452) true = box27686_1_gram99_right := by decide +kernel

private def box27686_1_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram99_left.bind (run row27686Orientation.signs 11 0xa094a983a341a041a490a940a983a471a371a051a341))).map Grid.toRows)
private def box27686_1_gram100_run0 : Option (Grid 12) := box27686_1_gram100_run0Rows.map Grid.ofRows
private theorem box27686_1_gram100_run0_eq : (box27686_1_gram99_left.bind (run row27686Orientation.signs 11 0xa094a983a341a041a490a940a983a471a371a051a341)) = box27686_1_gram100_run0 := by decide +kernel

private theorem box27686_1_gram100_run : box27686_1_gram99_left.bind (run row27686Orientation.signs 11 0xa094a983a341a041a490a940a983a471a371a051a341) = box27686_1_gram100_run0 :=
  box27686_1_gram100_run0_eq

def box27686_1_gram100 : Tree 12 := .close 11 0xa094a983a341a041a490a940a983a471a371a051a341
private theorem box27686_1_gram100_checked : box27686_1_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram99_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram100_run (by decide +kernel)

private def box27686_1_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram99_right.bind (run row27686Orientation.signs 18 0x9840847184a787a380a387938493a051a341a041984084a787a380a3a471a451a341a041))).map Grid.toRows)
private def box27686_1_gram101_run0 : Option (Grid 12) := box27686_1_gram101_run0Rows.map Grid.ofRows
private theorem box27686_1_gram101_run0_eq : (box27686_1_gram99_right.bind (run row27686Orientation.signs 18 0x9840847184a787a380a387938493a051a341a041984084a787a380a3a471a451a341a041)) = box27686_1_gram101_run0 := by decide +kernel

private theorem box27686_1_gram101_run : box27686_1_gram99_right.bind (run row27686Orientation.signs 18 0x9840847184a787a380a387938493a051a341a041984084a787a380a3a471a451a341a041) = box27686_1_gram101_run0 :=
  box27686_1_gram101_run0_eq

private def box27686_1_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram101_run0 0 0 3 7 (-26569581703539) false).map Grid.toRows)
private def box27686_1_gram101_left : Option (Grid 12) := box27686_1_gram101_leftRows.map Grid.ofRows
private theorem box27686_1_gram101_left_eq : splitChild? row27686Orientation.signs box27686_1_gram101_run0 0 0 3 7 (-26569581703539) false = box27686_1_gram101_left := by decide +kernel

private def box27686_1_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram101_run0 0 0 3 7 (-26569581703539) true).map Grid.toRows)
private def box27686_1_gram101_right : Option (Grid 12) := box27686_1_gram101_rightRows.map Grid.ofRows
private theorem box27686_1_gram101_right_eq : splitChild? row27686Orientation.signs box27686_1_gram101_run0 0 0 3 7 (-26569581703539) true = box27686_1_gram101_right := by decide +kernel

private def box27686_1_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram101_left.bind (run row27686Orientation.signs 29 0xa1877184817487a3879384939873817373a8a38787a387939840974073a8a38787a387938493403198709740a38787a380a38793a37143717031))).map Grid.toRows)
private def box27686_1_gram102_run0 : Option (Grid 12) := box27686_1_gram102_run0Rows.map Grid.ofRows
private theorem box27686_1_gram102_run0_eq : (box27686_1_gram101_left.bind (run row27686Orientation.signs 29 0xa1877184817487a3879384939873817373a8a38787a387939840974073a8a38787a387938493403198709740a38787a380a38793a37143717031)) = box27686_1_gram102_run0 := by decide +kernel

private theorem box27686_1_gram102_run : box27686_1_gram101_left.bind (run row27686Orientation.signs 29 0xa1877184817487a3879384939873817373a8a38787a387939840974073a8a38787a387938493403198709740a38787a380a38793a37143717031) = box27686_1_gram102_run0 :=
  box27686_1_gram102_run0_eq

def box27686_1_gram102 : Tree 12 := .close 29 0xa1877184817487a3879384939873817373a8a38787a387939840974073a8a38787a387938493403198709740a38787a380a38793a37143717031
private theorem box27686_1_gram102_checked : box27686_1_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram101_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram102_run (by decide +kernel)

private def box27686_1_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram101_right.bind (run row27686Orientation.signs 26 0xa094a983a073a341a490a38787a3a983a073a38787a387939840a38787a3879384939073847198409740a38787a3879390737031))).map Grid.toRows)
private def box27686_1_gram103_run0 : Option (Grid 12) := box27686_1_gram103_run0Rows.map Grid.ofRows
private theorem box27686_1_gram103_run0_eq : (box27686_1_gram101_right.bind (run row27686Orientation.signs 26 0xa094a983a073a341a490a38787a3a983a073a38787a387939840a38787a3879384939073847198409740a38787a3879390737031)) = box27686_1_gram103_run0 := by decide +kernel

private theorem box27686_1_gram103_run : box27686_1_gram101_right.bind (run row27686Orientation.signs 26 0xa094a983a073a341a490a38787a3a983a073a38787a387939840a38787a3879384939073847198409740a38787a3879390737031) = box27686_1_gram103_run0 :=
  box27686_1_gram103_run0_eq

def box27686_1_gram103 : Tree 12 := .close 26 0xa094a983a073a341a490a38787a3a983a073a38787a387939840a38787a3879384939073847198409740a38787a3879390737031
private theorem box27686_1_gram103_checked : box27686_1_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram101_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram103_run (by decide +kernel)

def box27686_1_gram101 : Tree 12 := .split 18 0x9840847184a787a380a387938493a051a341a041984084a787a380a3a471a451a341a041 3 7 (-26569581703539) box27686_1_gram102 box27686_1_gram103
private theorem box27686_1_gram101_checked : box27686_1_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram99_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram101_run box27686_1_gram101_left_eq box27686_1_gram101_right_eq box27686_1_gram102_checked box27686_1_gram103_checked

def box27686_1_gram99 : Tree 12 := .split 15 0x8793849380919831917397409073a041504140319740a471547143717031 1 10 (132902723294452) box27686_1_gram100 box27686_1_gram101
private theorem box27686_1_gram99_checked : box27686_1_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram98_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram99_run box27686_1_gram99_left_eq box27686_1_gram99_right_eq box27686_1_gram100_checked box27686_1_gram101_checked

private def box27686_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram98_right.bind (run row27686Orientation.signs 9 0x879398319173974091407031403143717341))).map Grid.toRows)
private def box27686_1_gram104_run0 : Option (Grid 12) := box27686_1_gram104_run0Rows.map Grid.ofRows
private theorem box27686_1_gram104_run0_eq : (box27686_1_gram98_right.bind (run row27686Orientation.signs 9 0x879398319173974091407031403143717341)) = box27686_1_gram104_run0 := by decide +kernel

private theorem box27686_1_gram104_run : box27686_1_gram98_right.bind (run row27686Orientation.signs 9 0x879398319173974091407031403143717341) = box27686_1_gram104_run0 :=
  box27686_1_gram104_run0_eq

private def box27686_1_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram104_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram104_left : Option (Grid 12) := box27686_1_gram104_leftRows.map Grid.ofRows
private theorem box27686_1_gram104_left_eq : splitChild? row27686Orientation.signs box27686_1_gram104_run0 0 0 1 10 (132902723294452) false = box27686_1_gram104_left := by decide +kernel

private def box27686_1_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram104_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram104_right : Option (Grid 12) := box27686_1_gram104_rightRows.map Grid.ofRows
private theorem box27686_1_gram104_right_eq : splitChild? row27686Orientation.signs box27686_1_gram104_run0 0 0 1 10 (132902723294452) true = box27686_1_gram104_right := by decide +kernel

private def box27686_1_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram104_left.bind (run row27686Orientation.signs 16 0x30a7a387a09487a38793a983a08380739871a371a041703173a887a3a471a371))).map Grid.toRows)
private def box27686_1_gram105_run0 : Option (Grid 12) := box27686_1_gram105_run0Rows.map Grid.ofRows
private theorem box27686_1_gram105_run0_eq : (box27686_1_gram104_left.bind (run row27686Orientation.signs 16 0x30a7a387a09487a38793a983a08380739871a371a041703173a887a3a471a371)) = box27686_1_gram105_run0 := by decide +kernel

private theorem box27686_1_gram105_run : box27686_1_gram104_left.bind (run row27686Orientation.signs 16 0x30a7a387a09487a38793a983a08380739871a371a041703173a887a3a471a371) = box27686_1_gram105_run0 :=
  box27686_1_gram105_run0_eq

def box27686_1_gram105 : Tree 12 := .close 16 0x30a7a387a09487a38793a983a08380739871a371a041703173a887a3a471a371
private theorem box27686_1_gram105_checked : box27686_1_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram104_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram105_run (by decide +kernel)

private def box27686_1_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram104_right.bind (run row27686Orientation.signs 9 0x9840849380a38471a04184a787a3a471a371))).map Grid.toRows)
private def box27686_1_gram106_run0 : Option (Grid 12) := box27686_1_gram106_run0Rows.map Grid.ofRows
private theorem box27686_1_gram106_run0_eq : (box27686_1_gram104_right.bind (run row27686Orientation.signs 9 0x9840849380a38471a04184a787a3a471a371)) = box27686_1_gram106_run0 := by decide +kernel

private theorem box27686_1_gram106_run : box27686_1_gram104_right.bind (run row27686Orientation.signs 9 0x9840849380a38471a04184a787a3a471a371) = box27686_1_gram106_run0 :=
  box27686_1_gram106_run0_eq

private def box27686_1_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram106_run0 0 0 1 7 (-121026957335953) false).map Grid.toRows)
private def box27686_1_gram106_left : Option (Grid 12) := box27686_1_gram106_leftRows.map Grid.ofRows
private theorem box27686_1_gram106_left_eq : splitChild? row27686Orientation.signs box27686_1_gram106_run0 0 0 1 7 (-121026957335953) false = box27686_1_gram106_left := by decide +kernel

private def box27686_1_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram106_run0 0 0 1 7 (-121026957335953) true).map Grid.toRows)
private def box27686_1_gram106_right : Option (Grid 12) := box27686_1_gram106_rightRows.map Grid.ofRows
private theorem box27686_1_gram106_right_eq : splitChild? row27686Orientation.signs box27686_1_gram106_run0 0 0 1 7 (-121026957335953) true = box27686_1_gram106_right := by decide +kernel

private def box27686_1_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram106_left.bind (run row27686Orientation.signs 4 0x73a88793a3717341))).map Grid.toRows)
private def box27686_1_gram107_run0 : Option (Grid 12) := box27686_1_gram107_run0Rows.map Grid.ofRows
private theorem box27686_1_gram107_run0_eq : (box27686_1_gram106_left.bind (run row27686Orientation.signs 4 0x73a88793a3717341)) = box27686_1_gram107_run0 := by decide +kernel

private theorem box27686_1_gram107_run : box27686_1_gram106_left.bind (run row27686Orientation.signs 4 0x73a88793a3717341) = box27686_1_gram107_run0 :=
  box27686_1_gram107_run0_eq

def box27686_1_gram107 : Tree 12 := .close 4 0x73a88793a3717341
private theorem box27686_1_gram107_checked : box27686_1_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram106_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram107_run (by decide +kernel)

private def box27686_1_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram106_right.bind (run row27686Orientation.signs 4 0x73a88793a3717341))).map Grid.toRows)
private def box27686_1_gram108_run0 : Option (Grid 12) := box27686_1_gram108_run0Rows.map Grid.ofRows
private theorem box27686_1_gram108_run0_eq : (box27686_1_gram106_right.bind (run row27686Orientation.signs 4 0x73a88793a3717341)) = box27686_1_gram108_run0 := by decide +kernel

private theorem box27686_1_gram108_run : box27686_1_gram106_right.bind (run row27686Orientation.signs 4 0x73a88793a3717341) = box27686_1_gram108_run0 :=
  box27686_1_gram108_run0_eq

def box27686_1_gram108 : Tree 12 := .close 4 0x73a88793a3717341
private theorem box27686_1_gram108_checked : box27686_1_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram106_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram108_run (by decide +kernel)

def box27686_1_gram106 : Tree 12 := .split 9 0x9840849380a38471a04184a787a3a471a371 1 7 (-121026957335953) box27686_1_gram107 box27686_1_gram108
private theorem box27686_1_gram106_checked : box27686_1_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram104_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram106_run box27686_1_gram106_left_eq box27686_1_gram106_right_eq box27686_1_gram107_checked box27686_1_gram108_checked

def box27686_1_gram104 : Tree 12 := .split 9 0x879398319173974091407031403143717341 1 10 (132902723294452) box27686_1_gram105 box27686_1_gram106
private theorem box27686_1_gram104_checked : box27686_1_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram98_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram104_run box27686_1_gram104_left_eq box27686_1_gram104_right_eq box27686_1_gram105_checked box27686_1_gram106_checked

def box27686_1_gram98 : Tree 12 := .split 4 0xa941974143714375 1 7 (-132902723294452) box27686_1_gram99 box27686_1_gram104
private theorem box27686_1_gram98_checked : box27686_1_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram97_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram98_run box27686_1_gram98_left_eq box27686_1_gram98_right_eq box27686_1_gram99_checked box27686_1_gram104_checked

private theorem box27686_1_gram109_run : box27686_1_gram97_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram97_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram97_right

private def box27686_1_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram97_right 0 0 1 7 (-132902723294452) false).map Grid.toRows)
private def box27686_1_gram109_left : Option (Grid 12) := box27686_1_gram109_leftRows.map Grid.ofRows
private theorem box27686_1_gram109_left_eq : splitChild? row27686Orientation.signs box27686_1_gram97_right 0 0 1 7 (-132902723294452) false = box27686_1_gram109_left := by decide +kernel

private def box27686_1_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram97_right 0 0 1 7 (-132902723294452) true).map Grid.toRows)
private def box27686_1_gram109_right : Option (Grid 12) := box27686_1_gram109_rightRows.map Grid.ofRows
private theorem box27686_1_gram109_right_eq : splitChild? row27686Orientation.signs box27686_1_gram97_right 0 0 1 7 (-132902723294452) true = box27686_1_gram109_right := by decide +kernel

private def box27686_1_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram109_left.bind (run row27686Orientation.signs 12 0x80919173907340319740a974957450734371974175317031))).map Grid.toRows)
private def box27686_1_gram110_run0 : Option (Grid 12) := box27686_1_gram110_run0Rows.map Grid.ofRows
private theorem box27686_1_gram110_run0_eq : (box27686_1_gram109_left.bind (run row27686Orientation.signs 12 0x80919173907340319740a974957450734371974175317031)) = box27686_1_gram110_run0 := by decide +kernel

private theorem box27686_1_gram110_run : box27686_1_gram109_left.bind (run row27686Orientation.signs 12 0x80919173907340319740a974957450734371974175317031) = box27686_1_gram110_run0 :=
  box27686_1_gram110_run0_eq

private def box27686_1_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram110_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram110_left : Option (Grid 12) := box27686_1_gram110_leftRows.map Grid.ofRows
private theorem box27686_1_gram110_left_eq : splitChild? row27686Orientation.signs box27686_1_gram110_run0 0 0 1 10 (132902723294452) false = box27686_1_gram110_left := by decide +kernel

private def box27686_1_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram110_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram110_right : Option (Grid 12) := box27686_1_gram110_rightRows.map Grid.ofRows
private theorem box27686_1_gram110_right_eq : splitChild? row27686Orientation.signs box27686_1_gram110_run0 0 0 1 10 (132902723294452) true = box27686_1_gram110_right := by decide +kernel

private def box27686_1_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram110_left.bind (run row27686Orientation.signs 20 0xa094a983a341a490987080a987a380a3a983a341a490a940a9839853a341a041957375a1a471a051))).map Grid.toRows)
private def box27686_1_gram111_run0 : Option (Grid 12) := box27686_1_gram111_run0Rows.map Grid.ofRows
private theorem box27686_1_gram111_run0_eq : (box27686_1_gram110_left.bind (run row27686Orientation.signs 20 0xa094a983a341a490987080a987a380a3a983a341a490a940a9839853a341a041957375a1a471a051)) = box27686_1_gram111_run0 := by decide +kernel

private theorem box27686_1_gram111_run : box27686_1_gram110_left.bind (run row27686Orientation.signs 20 0xa094a983a341a490987080a987a380a3a983a341a490a940a9839853a341a041957375a1a471a051) = box27686_1_gram111_run0 :=
  box27686_1_gram111_run0_eq

def box27686_1_gram111 : Tree 12 := .close 20 0xa094a983a341a490987080a987a380a3a983a341a490a940a9839853a341a041957375a1a471a051
private theorem box27686_1_gram111_checked : box27686_1_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram110_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram111_run (by decide +kernel)

private def box27686_1_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram110_right.bind (run row27686Orientation.signs 32 0x84a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493987087a380a387939853a341a041957375a1a471a451a051))).map Grid.toRows)
private def box27686_1_gram112_run0 : Option (Grid 12) := box27686_1_gram112_run0Rows.map Grid.ofRows
private theorem box27686_1_gram112_run0_eq : (box27686_1_gram110_right.bind (run row27686Orientation.signs 32 0x84a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493987087a380a387939853a341a041957375a1a471a451a051)) = box27686_1_gram112_run0 := by decide +kernel

private def box27686_1_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram112_run0.bind (run row27686Orientation.signs 11 0x84a787938493984084a787938493984084a787938493))).map Grid.toRows)
private def box27686_1_gram112_run32 : Option (Grid 12) := box27686_1_gram112_run32Rows.map Grid.ofRows
private theorem box27686_1_gram112_run32_eq : (box27686_1_gram112_run0.bind (run row27686Orientation.signs 11 0x84a787938493984084a787938493984084a787938493)) = box27686_1_gram112_run32 := by decide +kernel

private theorem box27686_1_gram112_run : box27686_1_gram110_right.bind (run row27686Orientation.signs 43 0x84a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493987087a380a387939853a341a041957375a1a471a451a051) = box27686_1_gram112_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x84a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493987087a380a387939853a341a041957375a1a471a451a051 box27686_1_gram112_run0_eq (box27686_1_gram112_run32_eq)

private def box27686_1_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram112_run32 0 0 3 7 (-2282539519435) false).map Grid.toRows)
private def box27686_1_gram112_left : Option (Grid 12) := box27686_1_gram112_leftRows.map Grid.ofRows
private theorem box27686_1_gram112_left_eq : splitChild? row27686Orientation.signs box27686_1_gram112_run32 0 0 3 7 (-2282539519435) false = box27686_1_gram112_left := by decide +kernel

private def box27686_1_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram112_run32 0 0 3 7 (-2282539519435) true).map Grid.toRows)
private def box27686_1_gram112_right : Option (Grid 12) := box27686_1_gram112_rightRows.map Grid.ofRows
private theorem box27686_1_gram112_right_eq : splitChild? row27686Orientation.signs box27686_1_gram112_run32 0 0 3 7 (-2282539519435) true = box27686_1_gram112_right := by decide +kernel

private def box27686_1_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram112_left.bind (run row27686Orientation.signs 32 0x95b885a484939873b573957385735471a490b7a8b39887a375a38793a9839873a0739870a38787a3a38787a38793984085a780a7a387879384939073807384719840974080a787a38793849380738471a34140319840974084a780a787a387938493437170319840))).map Grid.toRows)
private def box27686_1_gram113_run0 : Option (Grid 12) := box27686_1_gram113_run0Rows.map Grid.ofRows
private theorem box27686_1_gram113_run0_eq : (box27686_1_gram112_left.bind (run row27686Orientation.signs 32 0x95b885a484939873b573957385735471a490b7a8b39887a375a38793a9839873a0739870a38787a3a38787a38793984085a780a7a387879384939073807384719840974080a787a38793849380738471a34140319840974084a780a787a387938493437170319840)) = box27686_1_gram113_run0 := by decide +kernel

private def box27686_1_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram113_run0.bind (run row27686Orientation.signs 20 0x95b885a484939873b573957385735471a490b7a8b39887a375a38793a9839873a0739870a38787a3))).map Grid.toRows)
private def box27686_1_gram113_run32 : Option (Grid 12) := box27686_1_gram113_run32Rows.map Grid.ofRows
private theorem box27686_1_gram113_run32_eq : (box27686_1_gram113_run0.bind (run row27686Orientation.signs 20 0x95b885a484939873b573957385735471a490b7a8b39887a375a38793a9839873a0739870a38787a3)) = box27686_1_gram113_run32 := by decide +kernel

private theorem box27686_1_gram113_run : box27686_1_gram112_left.bind (run row27686Orientation.signs 52 0x95b885a484939873b573957385735471a490b7a8b39887a375a38793a9839873a0739870a38787a3a38787a38793984085a780a7a387879384939073807384719840974080a787a38793849380738471a34140319840974084a780a787a387938493437170319840) = box27686_1_gram113_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x95b885a484939873b573957385735471a490b7a8b39887a375a38793a9839873a0739870a38787a3a38787a38793984085a780a7a387879384939073807384719840974080a787a38793849380738471a34140319840974084a780a787a387938493437170319840 box27686_1_gram113_run0_eq (box27686_1_gram113_run32_eq)

def box27686_1_gram113 : Tree 12 := .close 52 0x95b885a484939873b573957385735471a490b7a8b39887a375a38793a9839873a0739870a38787a3a38787a38793984085a780a7a387879384939073807384719840974080a787a38793849380738471a34140319840974084a780a787a387938493437170319840
private theorem box27686_1_gram113_checked : box27686_1_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram112_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram113_run (by decide +kernel)

private def box27686_1_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram112_right.bind (run row27686Orientation.signs 27 0x73a8a37575a38793987373a8a38787a38793987080a7a38787a3879390738073a3519870a370974080a787a387938073537175317031))).map Grid.toRows)
private def box27686_1_gram114_run0 : Option (Grid 12) := box27686_1_gram114_run0Rows.map Grid.ofRows
private theorem box27686_1_gram114_run0_eq : (box27686_1_gram112_right.bind (run row27686Orientation.signs 27 0x73a8a37575a38793987373a8a38787a38793987080a7a38787a3879390738073a3519870a370974080a787a387938073537175317031)) = box27686_1_gram114_run0 := by decide +kernel

private theorem box27686_1_gram114_run : box27686_1_gram112_right.bind (run row27686Orientation.signs 27 0x73a8a37575a38793987373a8a38787a38793987080a7a38787a3879390738073a3519870a370974080a787a387938073537175317031) = box27686_1_gram114_run0 :=
  box27686_1_gram114_run0_eq

def box27686_1_gram114 : Tree 12 := .close 27 0x73a8a37575a38793987373a8a38787a38793987080a7a38787a3879390738073a3519870a370974080a787a387938073537175317031
private theorem box27686_1_gram114_checked : box27686_1_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram112_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram114_run (by decide +kernel)

def box27686_1_gram112 : Tree 12 := .split 43 0x84a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493987087a380a387939853a341a041957375a1a471a451a051 3 7 (-2282539519435) box27686_1_gram113 box27686_1_gram114
private theorem box27686_1_gram112_checked : box27686_1_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram110_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram112_run box27686_1_gram112_left_eq box27686_1_gram112_right_eq box27686_1_gram113_checked box27686_1_gram114_checked

def box27686_1_gram110 : Tree 12 := .split 12 0x80919173907340319740a974957450734371974175317031 1 10 (132902723294452) box27686_1_gram111 box27686_1_gram112
private theorem box27686_1_gram110_checked : box27686_1_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram109_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram110_run box27686_1_gram110_left_eq box27686_1_gram110_right_eq box27686_1_gram111_checked box27686_1_gram112_checked

private def box27686_1_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram109_right.bind (run row27686Orientation.signs 10 0x80919831917397409140a9414031437197417031))).map Grid.toRows)
private def box27686_1_gram115_run0 : Option (Grid 12) := box27686_1_gram115_run0Rows.map Grid.ofRows
private theorem box27686_1_gram115_run0_eq : (box27686_1_gram109_right.bind (run row27686Orientation.signs 10 0x80919831917397409140a9414031437197417031)) = box27686_1_gram115_run0 := by decide +kernel

private theorem box27686_1_gram115_run : box27686_1_gram109_right.bind (run row27686Orientation.signs 10 0x80919831917397409140a9414031437197417031) = box27686_1_gram115_run0 :=
  box27686_1_gram115_run0_eq

private def box27686_1_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram115_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram115_left : Option (Grid 12) := box27686_1_gram115_leftRows.map Grid.ofRows
private theorem box27686_1_gram115_left_eq : splitChild? row27686Orientation.signs box27686_1_gram115_run0 0 0 1 10 (132902723294452) false = box27686_1_gram115_left := by decide +kernel

private def box27686_1_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram115_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram115_right : Option (Grid 12) := box27686_1_gram115_rightRows.map Grid.ofRows
private theorem box27686_1_gram115_right_eq : splitChild? row27686Orientation.signs box27686_1_gram115_run0 0 0 1 10 (132902723294452) true = box27686_1_gram115_right := by decide +kernel

private def box27686_1_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram115_left.bind (run row27686Orientation.signs 32 0x40a880a4a09480a38493a983a341a490984084a787a380a38793a983a341a490984084a787a380a387938493a9839871a341a49087a3a9839871a341a490a94087a3a983a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_1_gram116_run0 : Option (Grid 12) := box27686_1_gram116_run0Rows.map Grid.ofRows
private theorem box27686_1_gram116_run0_eq : (box27686_1_gram115_left.bind (run row27686Orientation.signs 32 0x40a880a4a09480a38493a983a341a490984084a787a380a38793a983a341a490984084a787a380a387938493a9839871a341a49087a3a9839871a341a490a94087a3a983a051a341a041504154a1a471)) = box27686_1_gram116_run0 := by decide +kernel

private def box27686_1_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram116_run0.bind (run row27686Orientation.signs 8 0x40a880a4a09480a38493a983a341a490))).map Grid.toRows)
private def box27686_1_gram116_run32 : Option (Grid 12) := box27686_1_gram116_run32Rows.map Grid.ofRows
private theorem box27686_1_gram116_run32_eq : (box27686_1_gram116_run0.bind (run row27686Orientation.signs 8 0x40a880a4a09480a38493a983a341a490)) = box27686_1_gram116_run32 := by decide +kernel

private theorem box27686_1_gram116_run : box27686_1_gram115_left.bind (run row27686Orientation.signs 40 0x40a880a4a09480a38493a983a341a490984084a787a380a38793a983a341a490984084a787a380a387938493a9839871a341a49087a3a9839871a341a490a94087a3a983a051a341a041504154a1a471) = box27686_1_gram116_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x40a880a4a09480a38493a983a341a490984084a787a380a38793a983a341a490984084a787a380a387938493a9839871a341a49087a3a9839871a341a490a94087a3a983a051a341a041504154a1a471 box27686_1_gram116_run0_eq (box27686_1_gram116_run32_eq)

def box27686_1_gram116 : Tree 12 := .close 40 0x40a880a4a09480a38493a983a341a490984084a787a380a38793a983a341a490984084a787a380a387938493a9839871a341a49087a3a9839871a341a490a94087a3a983a051a341a041504154a1a471
private theorem box27686_1_gram116_checked : box27686_1_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram115_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram116_run (by decide +kernel)

private def box27686_1_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram115_right.bind (run row27686Orientation.signs 32 0x847184a78793984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493987187a380a3a051a341a041507375a1a471))).map Grid.toRows)
private def box27686_1_gram117_run0 : Option (Grid 12) := box27686_1_gram117_run0Rows.map Grid.ofRows
private theorem box27686_1_gram117_run0_eq : (box27686_1_gram115_right.bind (run row27686Orientation.signs 32 0x847184a78793984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493987187a380a3a051a341a041507375a1a471)) = box27686_1_gram117_run0 := by decide +kernel

private theorem box27686_1_gram117_run : box27686_1_gram115_right.bind (run row27686Orientation.signs 32 0x847184a78793984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493987187a380a3a051a341a041507375a1a471) = box27686_1_gram117_run0 :=
  box27686_1_gram117_run0_eq

private def box27686_1_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram117_run0 0 0 3 7 (-2282539519435) false).map Grid.toRows)
private def box27686_1_gram117_left : Option (Grid 12) := box27686_1_gram117_leftRows.map Grid.ofRows
private theorem box27686_1_gram117_left_eq : splitChild? row27686Orientation.signs box27686_1_gram117_run0 0 0 3 7 (-2282539519435) false = box27686_1_gram117_left := by decide +kernel

private def box27686_1_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram117_run0 0 0 3 7 (-2282539519435) true).map Grid.toRows)
private def box27686_1_gram117_right : Option (Grid 12) := box27686_1_gram117_rightRows.map Grid.ofRows
private theorem box27686_1_gram117_right_eq : splitChild? row27686Orientation.signs box27686_1_gram117_run0 0 0 3 7 (-2282539519435) true = box27686_1_gram117_right := by decide +kernel

private def box27686_1_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram117_left.bind (run row27686Orientation.signs 25 0x8793984084a787939840974087a384939073807380918471a34140319840974084a787a3879384939173a371437170319840))).map Grid.toRows)
private def box27686_1_gram118_run0 : Option (Grid 12) := box27686_1_gram118_run0Rows.map Grid.ofRows
private theorem box27686_1_gram118_run0_eq : (box27686_1_gram117_left.bind (run row27686Orientation.signs 25 0x8793984084a787939840974087a384939073807380918471a34140319840974084a787a3879384939173a371437170319840)) = box27686_1_gram118_run0 := by decide +kernel

private theorem box27686_1_gram118_run : box27686_1_gram117_left.bind (run row27686Orientation.signs 25 0x8793984084a787939840974087a384939073807380918471a34140319840974084a787a3879384939173a371437170319840) = box27686_1_gram118_run0 :=
  box27686_1_gram118_run0_eq

private def box27686_1_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram118_run0 0 0 1 7 (-121026957335953) false).map Grid.toRows)
private def box27686_1_gram118_left : Option (Grid 12) := box27686_1_gram118_leftRows.map Grid.ofRows
private theorem box27686_1_gram118_left_eq : splitChild? row27686Orientation.signs box27686_1_gram118_run0 0 0 1 7 (-121026957335953) false = box27686_1_gram118_left := by decide +kernel

private def box27686_1_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram118_run0 0 0 1 7 (-121026957335953) true).map Grid.toRows)
private def box27686_1_gram118_right : Option (Grid 12) := box27686_1_gram118_rightRows.map Grid.ofRows
private theorem box27686_1_gram118_right_eq : splitChild? row27686Orientation.signs box27686_1_gram118_run0 0 0 1 7 (-121026957335953) true = box27686_1_gram118_right := by decide +kernel

private def box27686_1_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram118_left.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_1_gram119_run0 : Option (Grid 12) := box27686_1_gram119_run0Rows.map Grid.ofRows
private theorem box27686_1_gram119_run0_eq : (box27686_1_gram118_left.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_1_gram119_run0 := by decide +kernel

private theorem box27686_1_gram119_run : box27686_1_gram118_left.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_1_gram119_run0 :=
  box27686_1_gram119_run0_eq

def box27686_1_gram119 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_1_gram119_checked : box27686_1_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram118_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram119_run (by decide +kernel)

private def box27686_1_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram118_right.bind (run row27686Orientation.signs 17 0xa094a0848493a98398738073a37170314031a490a94073a887a3a983a471a3714371))).map Grid.toRows)
private def box27686_1_gram120_run0 : Option (Grid 12) := box27686_1_gram120_run0Rows.map Grid.ofRows
private theorem box27686_1_gram120_run0_eq : (box27686_1_gram118_right.bind (run row27686Orientation.signs 17 0xa094a0848493a98398738073a37170314031a490a94073a887a3a983a471a3714371)) = box27686_1_gram120_run0 := by decide +kernel

private theorem box27686_1_gram120_run : box27686_1_gram118_right.bind (run row27686Orientation.signs 17 0xa094a0848493a98398738073a37170314031a490a94073a887a3a983a471a3714371) = box27686_1_gram120_run0 :=
  box27686_1_gram120_run0_eq

def box27686_1_gram120 : Tree 12 := .close 17 0xa094a0848493a98398738073a37170314031a490a94073a887a3a983a471a3714371
private theorem box27686_1_gram120_checked : box27686_1_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram118_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram120_run (by decide +kernel)

def box27686_1_gram118 : Tree 12 := .split 25 0x8793984084a787939840974087a384939073807380918471a34140319840974084a787a3879384939173a371437170319840 1 7 (-121026957335953) box27686_1_gram119 box27686_1_gram120
private theorem box27686_1_gram118_checked : box27686_1_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram117_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram118_run box27686_1_gram118_left_eq box27686_1_gram118_right_eq box27686_1_gram119_checked box27686_1_gram120_checked

private def box27686_1_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram117_right.bind (run row27686Orientation.signs 17 0x87939840974084a787938493907380739840974084a787a387938493807370319840))).map Grid.toRows)
private def box27686_1_gram121_run0 : Option (Grid 12) := box27686_1_gram121_run0Rows.map Grid.ofRows
private theorem box27686_1_gram121_run0_eq : (box27686_1_gram117_right.bind (run row27686Orientation.signs 17 0x87939840974084a787938493907380739840974084a787a387938493807370319840)) = box27686_1_gram121_run0 := by decide +kernel

private theorem box27686_1_gram121_run : box27686_1_gram117_right.bind (run row27686Orientation.signs 17 0x87939840974084a787938493907380739840974084a787a387938493807370319840) = box27686_1_gram121_run0 :=
  box27686_1_gram121_run0_eq

private def box27686_1_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram121_run0 0 0 1 7 (-121026957335953) false).map Grid.toRows)
private def box27686_1_gram121_left : Option (Grid 12) := box27686_1_gram121_leftRows.map Grid.ofRows
private theorem box27686_1_gram121_left_eq : splitChild? row27686Orientation.signs box27686_1_gram121_run0 0 0 1 7 (-121026957335953) false = box27686_1_gram121_left := by decide +kernel

private def box27686_1_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram121_run0 0 0 1 7 (-121026957335953) true).map Grid.toRows)
private def box27686_1_gram121_right : Option (Grid 12) := box27686_1_gram121_rightRows.map Grid.ofRows
private theorem box27686_1_gram121_right_eq : splitChild? row27686Orientation.signs box27686_1_gram121_run0 0 0 1 7 (-121026957335953) true = box27686_1_gram121_right := by decide +kernel

private def box27686_1_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram121_left.bind (run row27686Orientation.signs 12 0x87a0873073a880a7a094a983a07390738073a471a3717031))).map Grid.toRows)
private def box27686_1_gram122_run0 : Option (Grid 12) := box27686_1_gram122_run0Rows.map Grid.ofRows
private theorem box27686_1_gram122_run0_eq : (box27686_1_gram121_left.bind (run row27686Orientation.signs 12 0x87a0873073a880a7a094a983a07390738073a471a3717031)) = box27686_1_gram122_run0 := by decide +kernel

private theorem box27686_1_gram122_run : box27686_1_gram121_left.bind (run row27686Orientation.signs 12 0x87a0873073a880a7a094a983a07390738073a471a3717031) = box27686_1_gram122_run0 :=
  box27686_1_gram122_run0_eq

def box27686_1_gram122 : Tree 12 := .close 12 0x87a0873073a880a7a094a983a07390738073a471a3717031
private theorem box27686_1_gram122_checked : box27686_1_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram121_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram122_run (by decide +kernel)

private def box27686_1_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram121_right.bind (run row27686Orientation.signs 5 0x73a88793a37197407031))).map Grid.toRows)
private def box27686_1_gram123_run0 : Option (Grid 12) := box27686_1_gram123_run0Rows.map Grid.ofRows
private theorem box27686_1_gram123_run0_eq : (box27686_1_gram121_right.bind (run row27686Orientation.signs 5 0x73a88793a37197407031)) = box27686_1_gram123_run0 := by decide +kernel

private theorem box27686_1_gram123_run : box27686_1_gram121_right.bind (run row27686Orientation.signs 5 0x73a88793a37197407031) = box27686_1_gram123_run0 :=
  box27686_1_gram123_run0_eq

def box27686_1_gram123 : Tree 12 := .close 5 0x73a88793a37197407031
private theorem box27686_1_gram123_checked : box27686_1_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram121_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram123_run (by decide +kernel)

def box27686_1_gram121 : Tree 12 := .split 17 0x87939840974084a787938493907380739840974084a787a387938493807370319840 1 7 (-121026957335953) box27686_1_gram122 box27686_1_gram123
private theorem box27686_1_gram121_checked : box27686_1_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram117_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram121_run box27686_1_gram121_left_eq box27686_1_gram121_right_eq box27686_1_gram122_checked box27686_1_gram123_checked

def box27686_1_gram117 : Tree 12 := .split 32 0x847184a78793984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493987187a380a3a051a341a041507375a1a471 3 7 (-2282539519435) box27686_1_gram118 box27686_1_gram121
private theorem box27686_1_gram117_checked : box27686_1_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram115_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram117_run box27686_1_gram117_left_eq box27686_1_gram117_right_eq box27686_1_gram118_checked box27686_1_gram121_checked

def box27686_1_gram115 : Tree 12 := .split 10 0x80919831917397409140a9414031437197417031 1 10 (132902723294452) box27686_1_gram116 box27686_1_gram117
private theorem box27686_1_gram115_checked : box27686_1_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram109_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram115_run box27686_1_gram115_left_eq box27686_1_gram115_right_eq box27686_1_gram116_checked box27686_1_gram117_checked

def box27686_1_gram109 : Tree 12 := .split 0 0x0 1 7 (-132902723294452) box27686_1_gram110 box27686_1_gram115
private theorem box27686_1_gram109_checked : box27686_1_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram97_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram109_run box27686_1_gram109_left_eq box27686_1_gram109_right_eq box27686_1_gram110_checked box27686_1_gram115_checked

def box27686_1_gram97 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (-14426060611487) box27686_1_gram98 box27686_1_gram109
theorem box27686_1_gram97_checked : box27686_1_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram96_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram97_run box27686_1_gram97_left_eq box27686_1_gram97_right_eq box27686_1_gram98_checked box27686_1_gram109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
