module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram129_left.bind (run row27686Orientation.signs 2 0x95414375))).map Grid.toRows)
private def box27686_15_gram130_run0 : Option (Grid 12) := box27686_15_gram130_run0Rows.map Grid.ofRows
private theorem box27686_15_gram130_run0_eq : (box27686_15_gram129_left.bind (run row27686Orientation.signs 2 0x95414375)) = box27686_15_gram130_run0 := by decide +kernel

private theorem box27686_15_gram130_run : box27686_15_gram129_left.bind (run row27686Orientation.signs 2 0x95414375) = box27686_15_gram130_run0 :=
  box27686_15_gram130_run0_eq

private def box27686_15_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram130_run0 0 0 1 7 (-137347822306155) false).map Grid.toRows)
private def box27686_15_gram130_left : Option (Grid 12) := box27686_15_gram130_leftRows.map Grid.ofRows
private theorem box27686_15_gram130_left_eq : splitChild? row27686Orientation.signs box27686_15_gram130_run0 0 0 1 7 (-137347822306155) false = box27686_15_gram130_left := by decide +kernel

private def box27686_15_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram130_run0 0 0 1 7 (-137347822306155) true).map Grid.toRows)
private def box27686_15_gram130_right : Option (Grid 12) := box27686_15_gram130_rightRows.map Grid.ofRows
private theorem box27686_15_gram130_right_eq : splitChild? row27686Orientation.signs box27686_15_gram130_run0 0 0 1 7 (-137347822306155) true = box27686_15_gram130_right := by decide +kernel

private def box27686_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram130_left.bind (run row27686Orientation.signs 6 0xa94140319740437197417031))).map Grid.toRows)
private def box27686_15_gram131_run0 : Option (Grid 12) := box27686_15_gram131_run0Rows.map Grid.ofRows
private theorem box27686_15_gram131_run0_eq : (box27686_15_gram130_left.bind (run row27686Orientation.signs 6 0xa94140319740437197417031)) = box27686_15_gram131_run0 := by decide +kernel

private theorem box27686_15_gram131_run : box27686_15_gram130_left.bind (run row27686Orientation.signs 6 0xa94140319740437197417031) = box27686_15_gram131_run0 :=
  box27686_15_gram131_run0_eq

private def box27686_15_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram131_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
private def box27686_15_gram131_left : Option (Grid 12) := box27686_15_gram131_leftRows.map Grid.ofRows
private theorem box27686_15_gram131_left_eq : splitChild? row27686Orientation.signs box27686_15_gram131_run0 0 0 1 10 (137347822306155) false = box27686_15_gram131_left := by decide +kernel

private def box27686_15_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram131_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
private def box27686_15_gram131_right : Option (Grid 12) := box27686_15_gram131_rightRows.map Grid.ofRows
private theorem box27686_15_gram131_right_eq : splitChild? row27686Orientation.signs box27686_15_gram131_run0 0 0 1 10 (137347822306155) true = box27686_15_gram131_right := by decide +kernel

private def box27686_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram131_left.bind (run row27686Orientation.signs 7 0x80a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_15_gram132_run0 : Option (Grid 12) := box27686_15_gram132_run0Rows.map Grid.ofRows
private theorem box27686_15_gram132_run0_eq : (box27686_15_gram131_left.bind (run row27686Orientation.signs 7 0x80a3a051a341a041504154a1a471)) = box27686_15_gram132_run0 := by decide +kernel

private theorem box27686_15_gram132_run : box27686_15_gram131_left.bind (run row27686Orientation.signs 7 0x80a3a051a341a041504154a1a471) = box27686_15_gram132_run0 :=
  box27686_15_gram132_run0_eq

private def box27686_15_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram132_run0 0 0 3 7 (-20338269811481) false).map Grid.toRows)
private def box27686_15_gram132_left : Option (Grid 12) := box27686_15_gram132_leftRows.map Grid.ofRows
private theorem box27686_15_gram132_left_eq : splitChild? row27686Orientation.signs box27686_15_gram132_run0 0 0 3 7 (-20338269811481) false = box27686_15_gram132_left := by decide +kernel

private def box27686_15_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram132_run0 0 0 3 7 (-20338269811481) true).map Grid.toRows)
private def box27686_15_gram132_right : Option (Grid 12) := box27686_15_gram132_rightRows.map Grid.ofRows
private theorem box27686_15_gram132_right_eq : splitChild? row27686Orientation.signs box27686_15_gram132_run0 0 0 3 7 (-20338269811481) true = box27686_15_gram132_right := by decide +kernel

private def box27686_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram132_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490987087a380a3a983a341a490987087a380a3a9838091a341a4909870a940a983917390739870974087a380a38091a341a04140319173907343717031))).map Grid.toRows)
private def box27686_15_gram133_run0 : Option (Grid 12) := box27686_15_gram133_run0Rows.map Grid.ofRows
private theorem box27686_15_gram133_run0_eq : (box27686_15_gram132_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490987087a380a3a983a341a490987087a380a3a9838091a341a4909870a940a983917390739870974087a380a38091a341a04140319173907343717031)) = box27686_15_gram133_run0 := by decide +kernel

private def box27686_15_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram133_run0.bind (run row27686Orientation.signs 2 0x73a88793))).map Grid.toRows)
private def box27686_15_gram133_run32 : Option (Grid 12) := box27686_15_gram133_run32Rows.map Grid.ofRows
private theorem box27686_15_gram133_run32_eq : (box27686_15_gram133_run0.bind (run row27686Orientation.signs 2 0x73a88793)) = box27686_15_gram133_run32 := by decide +kernel

private theorem box27686_15_gram133_run : box27686_15_gram132_left.bind (run row27686Orientation.signs 34 0x73a88793a341a490987087a380a3a983a341a490987087a380a3a9838091a341a4909870a940a983917390739870974087a380a38091a341a04140319173907343717031) = box27686_15_gram133_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x73a88793a341a490987087a380a3a983a341a490987087a380a3a9838091a341a4909870a940a983917390739870974087a380a38091a341a04140319173907343717031 box27686_15_gram133_run0_eq (box27686_15_gram133_run32_eq)

def box27686_15_gram133 : Tree 12 := .close 34 0x73a88793a341a490987087a380a3a983a341a490987087a380a3a9838091a341a4909870a940a983917390739870974087a380a38091a341a04140319173907343717031
private theorem box27686_15_gram133_checked : box27686_15_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram132_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram133_run (by decide +kernel)

private def box27686_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram132_right.bind (run row27686Orientation.signs 9 0x879398708091a9409173974087a390737031))).map Grid.toRows)
private def box27686_15_gram134_run0 : Option (Grid 12) := box27686_15_gram134_run0Rows.map Grid.ofRows
private theorem box27686_15_gram134_run0_eq : (box27686_15_gram132_right.bind (run row27686Orientation.signs 9 0x879398708091a9409173974087a390737031)) = box27686_15_gram134_run0 := by decide +kernel

private theorem box27686_15_gram134_run : box27686_15_gram132_right.bind (run row27686Orientation.signs 9 0x879398708091a9409173974087a390737031) = box27686_15_gram134_run0 :=
  box27686_15_gram134_run0_eq

private def box27686_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram134_run0 0 0 1 7 (-148913746987459) false).map Grid.toRows)
private def box27686_15_gram134_left : Option (Grid 12) := box27686_15_gram134_leftRows.map Grid.ofRows
private theorem box27686_15_gram134_left_eq : splitChild? row27686Orientation.signs box27686_15_gram134_run0 0 0 1 7 (-148913746987459) false = box27686_15_gram134_left := by decide +kernel

private def box27686_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram134_run0 0 0 1 7 (-148913746987459) true).map Grid.toRows)
private def box27686_15_gram134_right : Option (Grid 12) := box27686_15_gram134_rightRows.map Grid.ofRows
private theorem box27686_15_gram134_right_eq : splitChild? row27686Orientation.signs box27686_15_gram134_run0 0 0 1 7 (-148913746987459) true = box27686_15_gram134_right := by decide +kernel

private def box27686_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram134_left.bind (run row27686Orientation.signs 9 0xa9709740a097a094a9839073a471a3717031))).map Grid.toRows)
private def box27686_15_gram135_run0 : Option (Grid 12) := box27686_15_gram135_run0Rows.map Grid.ofRows
private theorem box27686_15_gram135_run0_eq : (box27686_15_gram134_left.bind (run row27686Orientation.signs 9 0xa9709740a097a094a9839073a471a3717031)) = box27686_15_gram135_run0 := by decide +kernel

private theorem box27686_15_gram135_run : box27686_15_gram134_left.bind (run row27686Orientation.signs 9 0xa9709740a097a094a9839073a471a3717031) = box27686_15_gram135_run0 :=
  box27686_15_gram135_run0_eq

def box27686_15_gram135 : Tree 12 := .close 9 0xa9709740a097a094a9839073a471a3717031
private theorem box27686_15_gram135_checked : box27686_15_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram134_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram135_run (by decide +kernel)

private def box27686_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram134_right.bind (run row27686Orientation.signs 9 0xa083a37080a7a097a094a983a471a3717031))).map Grid.toRows)
private def box27686_15_gram136_run0 : Option (Grid 12) := box27686_15_gram136_run0Rows.map Grid.ofRows
private theorem box27686_15_gram136_run0_eq : (box27686_15_gram134_right.bind (run row27686Orientation.signs 9 0xa083a37080a7a097a094a983a471a3717031)) = box27686_15_gram136_run0 := by decide +kernel

private theorem box27686_15_gram136_run : box27686_15_gram134_right.bind (run row27686Orientation.signs 9 0xa083a37080a7a097a094a983a471a3717031) = box27686_15_gram136_run0 :=
  box27686_15_gram136_run0_eq

def box27686_15_gram136 : Tree 12 := .close 9 0xa083a37080a7a097a094a983a471a3717031
private theorem box27686_15_gram136_checked : box27686_15_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram134_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram136_run (by decide +kernel)

def box27686_15_gram134 : Tree 12 := .split 9 0x879398708091a9409173974087a390737031 1 7 (-148913746987459) box27686_15_gram135 box27686_15_gram136
private theorem box27686_15_gram134_checked : box27686_15_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram132_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram134_run box27686_15_gram134_left_eq box27686_15_gram134_right_eq box27686_15_gram135_checked box27686_15_gram136_checked

def box27686_15_gram132 : Tree 12 := .split 7 0x80a3a051a341a041504154a1a471 3 7 (-20338269811481) box27686_15_gram133 box27686_15_gram134
private theorem box27686_15_gram132_checked : box27686_15_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram131_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram132_run box27686_15_gram132_left_eq box27686_15_gram132_right_eq box27686_15_gram133_checked box27686_15_gram134_checked

private def box27686_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram131_right.bind (run row27686Orientation.signs 7 0x987087a380a3a051a341a041a471))).map Grid.toRows)
private def box27686_15_gram137_run0 : Option (Grid 12) := box27686_15_gram137_run0Rows.map Grid.ofRows
private theorem box27686_15_gram137_run0_eq : (box27686_15_gram131_right.bind (run row27686Orientation.signs 7 0x987087a380a3a051a341a041a471)) = box27686_15_gram137_run0 := by decide +kernel

private theorem box27686_15_gram137_run : box27686_15_gram131_right.bind (run row27686Orientation.signs 7 0x987087a380a3a051a341a041a471) = box27686_15_gram137_run0 :=
  box27686_15_gram137_run0_eq

private def box27686_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram137_run0 0 0 3 7 (-20338269811481) false).map Grid.toRows)
private def box27686_15_gram137_left : Option (Grid 12) := box27686_15_gram137_leftRows.map Grid.ofRows
private theorem box27686_15_gram137_left_eq : splitChild? row27686Orientation.signs box27686_15_gram137_run0 0 0 3 7 (-20338269811481) false = box27686_15_gram137_left := by decide +kernel

private def box27686_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram137_run0 0 0 3 7 (-20338269811481) true).map Grid.toRows)
private def box27686_15_gram137_right : Option (Grid 12) := box27686_15_gram137_rightRows.map Grid.ofRows
private theorem box27686_15_gram137_right_eq : splitChild? row27686Orientation.signs box27686_15_gram137_run0 0 0 3 7 (-20338269811481) true = box27686_15_gram137_right := by decide +kernel

private def box27686_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram137_left.bind (run row27686Orientation.signs 32 0xa094a073a471703173a971a9a9b8a38787a3a9739873ba81b198a38787a3b19398738173b398a38787a398739870a38787a380a3a38787a3a38787a3a940a387879391739073809198709740914087a380a3879390738091a341a041403198709740914087a387939173907343717031))).map Grid.toRows)
private def box27686_15_gram138_run0 : Option (Grid 12) := box27686_15_gram138_run0Rows.map Grid.ofRows
private theorem box27686_15_gram138_run0_eq : (box27686_15_gram137_left.bind (run row27686Orientation.signs 32 0xa094a073a471703173a971a9a9b8a38787a3a9739873ba81b198a38787a3b19398738173b398a38787a398739870a38787a380a3a38787a3a38787a3a940a387879391739073809198709740914087a380a3879390738091a341a041403198709740914087a387939173907343717031)) = box27686_15_gram138_run0 := by decide +kernel

private def box27686_15_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram138_run0.bind (run row27686Orientation.signs 24 0xa094a073a471703173a971a9a9b8a38787a3a9739873ba81b198a38787a3b19398738173b398a38787a398739870a387))).map Grid.toRows)
private def box27686_15_gram138_run32 : Option (Grid 12) := box27686_15_gram138_run32Rows.map Grid.ofRows
private theorem box27686_15_gram138_run32_eq : (box27686_15_gram138_run0.bind (run row27686Orientation.signs 24 0xa094a073a471703173a971a9a9b8a38787a3a9739873ba81b198a38787a3b19398738173b398a38787a398739870a387)) = box27686_15_gram138_run32 := by decide +kernel

private theorem box27686_15_gram138_run : box27686_15_gram137_left.bind (run row27686Orientation.signs 56 0xa094a073a471703173a971a9a9b8a38787a3a9739873ba81b198a38787a3b19398738173b398a38787a398739870a38787a380a3a38787a3a38787a3a940a387879391739073809198709740914087a380a3879390738091a341a041403198709740914087a387939173907343717031) = box27686_15_gram138_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xa094a073a471703173a971a9a9b8a38787a3a9739873ba81b198a38787a3b19398738173b398a38787a398739870a38787a380a3a38787a3a38787a3a940a387879391739073809198709740914087a380a3879390738091a341a041403198709740914087a387939173907343717031 box27686_15_gram138_run0_eq (box27686_15_gram138_run32_eq)

def box27686_15_gram138 : Tree 12 := .close 56 0xa094a073a471703173a971a9a9b8a38787a3a9739873ba81b198a38787a3b19398738173b398a38787a398739870a38787a380a3a38787a3a38787a3a940a387879391739073809198709740914087a380a3879390738091a341a041403198709740914087a387939173907343717031
private theorem box27686_15_gram138_checked : box27686_15_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram137_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram138_run (by decide +kernel)

private theorem box27686_15_gram139_run : box27686_15_gram137_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram137_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram137_right

private def box27686_15_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram137_right 0 0 1 7 (-148913746987459) false).map Grid.toRows)
private def box27686_15_gram139_left : Option (Grid 12) := box27686_15_gram139_leftRows.map Grid.ofRows
private theorem box27686_15_gram139_left_eq : splitChild? row27686Orientation.signs box27686_15_gram137_right 0 0 1 7 (-148913746987459) false = box27686_15_gram139_left := by decide +kernel

private def box27686_15_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram137_right 0 0 1 7 (-148913746987459) true).map Grid.toRows)
private def box27686_15_gram139_right : Option (Grid 12) := box27686_15_gram139_rightRows.map Grid.ofRows
private theorem box27686_15_gram139_right_eq : splitChild? row27686Orientation.signs box27686_15_gram137_right 0 0 1 7 (-148913746987459) true = box27686_15_gram139_right := by decide +kernel

private def box27686_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram139_left.bind (run row27686Orientation.signs 21 0x758385b995b885a787a3b57395738573b7a8b398a387879398739870974087a3907375a1a37175317031))).map Grid.toRows)
private def box27686_15_gram140_run0 : Option (Grid 12) := box27686_15_gram140_run0Rows.map Grid.ofRows
private theorem box27686_15_gram140_run0_eq : (box27686_15_gram139_left.bind (run row27686Orientation.signs 21 0x758385b995b885a787a3b57395738573b7a8b398a387879398739870974087a3907375a1a37175317031)) = box27686_15_gram140_run0 := by decide +kernel

private theorem box27686_15_gram140_run : box27686_15_gram139_left.bind (run row27686Orientation.signs 21 0x758385b995b885a787a3b57395738573b7a8b398a387879398739870974087a3907375a1a37175317031) = box27686_15_gram140_run0 :=
  box27686_15_gram140_run0_eq

def box27686_15_gram140 : Tree 12 := .close 21 0x758385b995b885a787a3b57395738573b7a8b398a387879398739870974087a3907375a1a37175317031
private theorem box27686_15_gram140_checked : box27686_15_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram139_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram140_run (by decide +kernel)

private def box27686_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram139_right.bind (run row27686Orientation.signs 23 0x40a9a9b89873a073ba81a940b198a38787a3b19391738173b398a387879398739870974087a39073a471a3717031))).map Grid.toRows)
private def box27686_15_gram141_run0 : Option (Grid 12) := box27686_15_gram141_run0Rows.map Grid.ofRows
private theorem box27686_15_gram141_run0_eq : (box27686_15_gram139_right.bind (run row27686Orientation.signs 23 0x40a9a9b89873a073ba81a940b198a38787a3b19391738173b398a387879398739870974087a39073a471a3717031)) = box27686_15_gram141_run0 := by decide +kernel

private theorem box27686_15_gram141_run : box27686_15_gram139_right.bind (run row27686Orientation.signs 23 0x40a9a9b89873a073ba81a940b198a38787a3b19391738173b398a387879398739870974087a39073a471a3717031) = box27686_15_gram141_run0 :=
  box27686_15_gram141_run0_eq

def box27686_15_gram141 : Tree 12 := .close 23 0x40a9a9b89873a073ba81a940b198a38787a3b19391738173b398a387879398739870974087a39073a471a3717031
private theorem box27686_15_gram141_checked : box27686_15_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram139_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram141_run (by decide +kernel)

def box27686_15_gram139 : Tree 12 := .split 0 0x0 1 7 (-148913746987459) box27686_15_gram140 box27686_15_gram141
private theorem box27686_15_gram139_checked : box27686_15_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram137_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram139_run box27686_15_gram139_left_eq box27686_15_gram139_right_eq box27686_15_gram140_checked box27686_15_gram141_checked

def box27686_15_gram137 : Tree 12 := .split 7 0x987087a380a3a051a341a041a471 3 7 (-20338269811481) box27686_15_gram138 box27686_15_gram139
private theorem box27686_15_gram137_checked : box27686_15_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram131_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram137_run box27686_15_gram137_left_eq box27686_15_gram137_right_eq box27686_15_gram138_checked box27686_15_gram139_checked

def box27686_15_gram131 : Tree 12 := .split 6 0xa94140319740437197417031 1 10 (137347822306155) box27686_15_gram132 box27686_15_gram137
private theorem box27686_15_gram131_checked : box27686_15_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram130_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram131_run box27686_15_gram131_left_eq box27686_15_gram131_right_eq box27686_15_gram132_checked box27686_15_gram137_checked

private def box27686_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram130_right.bind (run row27686Orientation.signs 7 0x9173974091404031437197417031))).map Grid.toRows)
private def box27686_15_gram142_run0 : Option (Grid 12) := box27686_15_gram142_run0Rows.map Grid.ofRows
private theorem box27686_15_gram142_run0_eq : (box27686_15_gram130_right.bind (run row27686Orientation.signs 7 0x9173974091404031437197417031)) = box27686_15_gram142_run0 := by decide +kernel

private theorem box27686_15_gram142_run : box27686_15_gram130_right.bind (run row27686Orientation.signs 7 0x9173974091404031437197417031) = box27686_15_gram142_run0 :=
  box27686_15_gram142_run0_eq

private def box27686_15_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram142_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
private def box27686_15_gram142_left : Option (Grid 12) := box27686_15_gram142_leftRows.map Grid.ofRows
private theorem box27686_15_gram142_left_eq : splitChild? row27686Orientation.signs box27686_15_gram142_run0 0 0 1 10 (137347822306155) false = box27686_15_gram142_left := by decide +kernel

private def box27686_15_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram142_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
private def box27686_15_gram142_right : Option (Grid 12) := box27686_15_gram142_rightRows.map Grid.ofRows
private theorem box27686_15_gram142_right_eq : splitChild? row27686Orientation.signs box27686_15_gram142_run0 0 0 1 10 (137347822306155) true = box27686_15_gram142_right := by decide +kernel

private def box27686_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram142_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_15_gram143_run0 : Option (Grid 12) := box27686_15_gram143_run0Rows.map Grid.ofRows
private theorem box27686_15_gram143_run0_eq : (box27686_15_gram142_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_15_gram143_run0 := by decide +kernel

private theorem box27686_15_gram143_run : box27686_15_gram142_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_15_gram143_run0 :=
  box27686_15_gram143_run0_eq

private def box27686_15_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram143_run0 0 0 3 7 (-20338269811481) false).map Grid.toRows)
private def box27686_15_gram143_left : Option (Grid 12) := box27686_15_gram143_leftRows.map Grid.ofRows
private theorem box27686_15_gram143_left_eq : splitChild? row27686Orientation.signs box27686_15_gram143_run0 0 0 3 7 (-20338269811481) false = box27686_15_gram143_left := by decide +kernel

private def box27686_15_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram143_run0 0 0 3 7 (-20338269811481) true).map Grid.toRows)
private def box27686_15_gram143_right : Option (Grid 12) := box27686_15_gram143_rightRows.map Grid.ofRows
private theorem box27686_15_gram143_right_eq : splitChild? row27686Orientation.signs box27686_15_gram143_run0 0 0 3 7 (-20338269811481) true = box27686_15_gram143_right := by decide +kernel

private def box27686_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram143_left.bind (run row27686Orientation.signs 24 0x98408493984084938091984091739073809184719740914084a780a387938493a0419831403187a39173a37143717031))).map Grid.toRows)
private def box27686_15_gram144_run0 : Option (Grid 12) := box27686_15_gram144_run0Rows.map Grid.ofRows
private theorem box27686_15_gram144_run0_eq : (box27686_15_gram143_left.bind (run row27686Orientation.signs 24 0x98408493984084938091984091739073809184719740914084a780a387938493a0419831403187a39173a37143717031)) = box27686_15_gram144_run0 := by decide +kernel

private theorem box27686_15_gram144_run : box27686_15_gram143_left.bind (run row27686Orientation.signs 24 0x98408493984084938091984091739073809184719740914084a780a387938493a0419831403187a39173a37143717031) = box27686_15_gram144_run0 :=
  box27686_15_gram144_run0_eq

private def box27686_15_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram144_run0 0 0 1 7 (-125781897624852) false).map Grid.toRows)
private def box27686_15_gram144_left : Option (Grid 12) := box27686_15_gram144_leftRows.map Grid.ofRows
private theorem box27686_15_gram144_left_eq : splitChild? row27686Orientation.signs box27686_15_gram144_run0 0 0 1 7 (-125781897624852) false = box27686_15_gram144_left := by decide +kernel

private def box27686_15_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram144_run0 0 0 1 7 (-125781897624852) true).map Grid.toRows)
private def box27686_15_gram144_right : Option (Grid 12) := box27686_15_gram144_rightRows.map Grid.ofRows
private theorem box27686_15_gram144_right_eq : splitChild? row27686Orientation.signs box27686_15_gram144_run0 0 0 1 7 (-125781897624852) true = box27686_15_gram144_right := by decide +kernel

private def box27686_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram144_left.bind (run row27686Orientation.signs 11 0x40a8a09480a38493a983a0839073a471a37143717031))).map Grid.toRows)
private def box27686_15_gram145_run0 : Option (Grid 12) := box27686_15_gram145_run0Rows.map Grid.ofRows
private theorem box27686_15_gram145_run0_eq : (box27686_15_gram144_left.bind (run row27686Orientation.signs 11 0x40a8a09480a38493a983a0839073a471a37143717031)) = box27686_15_gram145_run0 := by decide +kernel

private theorem box27686_15_gram145_run : box27686_15_gram144_left.bind (run row27686Orientation.signs 11 0x40a8a09480a38493a983a0839073a471a37143717031) = box27686_15_gram145_run0 :=
  box27686_15_gram145_run0_eq

def box27686_15_gram145 : Tree 12 := .close 11 0x40a8a09480a38493a983a0839073a471a37143717031
private theorem box27686_15_gram145_checked : box27686_15_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram144_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram145_run (by decide +kernel)

private def box27686_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram144_right.bind (run row27686Orientation.signs 3 0x73a88793a371))).map Grid.toRows)
private def box27686_15_gram146_run0 : Option (Grid 12) := box27686_15_gram146_run0Rows.map Grid.ofRows
private theorem box27686_15_gram146_run0_eq : (box27686_15_gram144_right.bind (run row27686Orientation.signs 3 0x73a88793a371)) = box27686_15_gram146_run0 := by decide +kernel

private theorem box27686_15_gram146_run : box27686_15_gram144_right.bind (run row27686Orientation.signs 3 0x73a88793a371) = box27686_15_gram146_run0 :=
  box27686_15_gram146_run0_eq

def box27686_15_gram146 : Tree 12 := .close 3 0x73a88793a371
private theorem box27686_15_gram146_checked : box27686_15_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram144_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram146_run (by decide +kernel)

def box27686_15_gram144 : Tree 12 := .split 24 0x98408493984084938091984091739073809184719740914084a780a387938493a0419831403187a39173a37143717031 1 7 (-125781897624852) box27686_15_gram145 box27686_15_gram146
private theorem box27686_15_gram144_checked : box27686_15_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram143_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram144_run box27686_15_gram144_left_eq box27686_15_gram144_right_eq box27686_15_gram145_checked box27686_15_gram146_checked

private theorem box27686_15_gram147_run : box27686_15_gram143_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram143_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram143_right

private def box27686_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram143_right 0 0 1 7 (-125781897624852) false).map Grid.toRows)
private def box27686_15_gram147_left : Option (Grid 12) := box27686_15_gram147_leftRows.map Grid.ofRows
private theorem box27686_15_gram147_left_eq : splitChild? row27686Orientation.signs box27686_15_gram143_right 0 0 1 7 (-125781897624852) false = box27686_15_gram147_left := by decide +kernel

private def box27686_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram143_right 0 0 1 7 (-125781897624852) true).map Grid.toRows)
private def box27686_15_gram147_right : Option (Grid 12) := box27686_15_gram147_rightRows.map Grid.ofRows
private theorem box27686_15_gram147_right_eq : splitChild? row27686Orientation.signs box27686_15_gram143_right 0 0 1 7 (-125781897624852) true = box27686_15_gram147_right := by decide +kernel

private def box27686_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram147_left.bind (run row27686Orientation.signs 10 0xa094a983a083987380919871a04187a3a471a371))).map Grid.toRows)
private def box27686_15_gram148_run0 : Option (Grid 12) := box27686_15_gram148_run0Rows.map Grid.ofRows
private theorem box27686_15_gram148_run0_eq : (box27686_15_gram147_left.bind (run row27686Orientation.signs 10 0xa094a983a083987380919871a04187a3a471a371)) = box27686_15_gram148_run0 := by decide +kernel

private theorem box27686_15_gram148_run : box27686_15_gram147_left.bind (run row27686Orientation.signs 10 0xa094a983a083987380919871a04187a3a471a371) = box27686_15_gram148_run0 :=
  box27686_15_gram148_run0_eq

def box27686_15_gram148 : Tree 12 := .close 10 0xa094a983a083987380919871a04187a3a471a371
private theorem box27686_15_gram148_checked : box27686_15_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram147_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram148_run (by decide +kernel)

private def box27686_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram147_right.bind (run row27686Orientation.signs 20 0x30a880a7a387a094a08487938493a983a0839873807380919871a041974087a3a471a37143717031))).map Grid.toRows)
private def box27686_15_gram149_run0 : Option (Grid 12) := box27686_15_gram149_run0Rows.map Grid.ofRows
private theorem box27686_15_gram149_run0_eq : (box27686_15_gram147_right.bind (run row27686Orientation.signs 20 0x30a880a7a387a094a08487938493a983a0839873807380919871a041974087a3a471a37143717031)) = box27686_15_gram149_run0 := by decide +kernel

private theorem box27686_15_gram149_run : box27686_15_gram147_right.bind (run row27686Orientation.signs 20 0x30a880a7a387a094a08487938493a983a0839873807380919871a041974087a3a471a37143717031) = box27686_15_gram149_run0 :=
  box27686_15_gram149_run0_eq

def box27686_15_gram149 : Tree 12 := .close 20 0x30a880a7a387a094a08487938493a983a0839873807380919871a041974087a3a471a37143717031
private theorem box27686_15_gram149_checked : box27686_15_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram147_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram149_run (by decide +kernel)

def box27686_15_gram147 : Tree 12 := .split 0 0x0 1 7 (-125781897624852) box27686_15_gram148 box27686_15_gram149
private theorem box27686_15_gram147_checked : box27686_15_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram143_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram147_run box27686_15_gram147_left_eq box27686_15_gram147_right_eq box27686_15_gram148_checked box27686_15_gram149_checked

def box27686_15_gram143 : Tree 12 := .split 1 0xa471 3 7 (-20338269811481) box27686_15_gram144 box27686_15_gram147
private theorem box27686_15_gram143_checked : box27686_15_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram142_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram143_run box27686_15_gram143_left_eq box27686_15_gram143_right_eq box27686_15_gram144_checked box27686_15_gram147_checked

private def box27686_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram142_right.bind (run row27686Orientation.signs 9 0x987187a380a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_15_gram150_run0 : Option (Grid 12) := box27686_15_gram150_run0Rows.map Grid.ofRows
private theorem box27686_15_gram150_run0_eq : (box27686_15_gram142_right.bind (run row27686Orientation.signs 9 0x987187a380a3a051a341a041504154a1a471)) = box27686_15_gram150_run0 := by decide +kernel

private theorem box27686_15_gram150_run : box27686_15_gram142_right.bind (run row27686Orientation.signs 9 0x987187a380a3a051a341a041504154a1a471) = box27686_15_gram150_run0 :=
  box27686_15_gram150_run0_eq

private def box27686_15_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram150_run0 0 0 3 7 (-20338269811481) false).map Grid.toRows)
private def box27686_15_gram150_left : Option (Grid 12) := box27686_15_gram150_leftRows.map Grid.ofRows
private theorem box27686_15_gram150_left_eq : splitChild? row27686Orientation.signs box27686_15_gram150_run0 0 0 3 7 (-20338269811481) false = box27686_15_gram150_left := by decide +kernel

private def box27686_15_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram150_run0 0 0 3 7 (-20338269811481) true).map Grid.toRows)
private def box27686_15_gram150_right : Option (Grid 12) := box27686_15_gram150_rightRows.map Grid.ofRows
private theorem box27686_15_gram150_right_eq : splitChild? row27686Orientation.signs box27686_15_gram150_run0 0 0 3 7 (-20338269811481) true = box27686_15_gram150_right := by decide +kernel

private def box27686_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram150_left.bind (run row27686Orientation.signs 24 0x914098409740879384939073809198409740914080a384939173809198718471a041403184a787a38793a37143717031))).map Grid.toRows)
private def box27686_15_gram151_run0 : Option (Grid 12) := box27686_15_gram151_run0Rows.map Grid.ofRows
private theorem box27686_15_gram151_run0_eq : (box27686_15_gram150_left.bind (run row27686Orientation.signs 24 0x914098409740879384939073809198409740914080a384939173809198718471a041403184a787a38793a37143717031)) = box27686_15_gram151_run0 := by decide +kernel

private theorem box27686_15_gram151_run : box27686_15_gram150_left.bind (run row27686Orientation.signs 24 0x914098409740879384939073809198409740914080a384939173809198718471a041403184a787a38793a37143717031) = box27686_15_gram151_run0 :=
  box27686_15_gram151_run0_eq

private def box27686_15_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram151_run0 0 0 1 7 (-125781897624852) false).map Grid.toRows)
private def box27686_15_gram151_left : Option (Grid 12) := box27686_15_gram151_leftRows.map Grid.ofRows
private theorem box27686_15_gram151_left_eq : splitChild? row27686Orientation.signs box27686_15_gram151_run0 0 0 1 7 (-125781897624852) false = box27686_15_gram151_left := by decide +kernel

private def box27686_15_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram151_run0 0 0 1 7 (-125781897624852) true).map Grid.toRows)
private def box27686_15_gram151_right : Option (Grid 12) := box27686_15_gram151_rightRows.map Grid.ofRows
private theorem box27686_15_gram151_right_eq : splitChild? row27686Orientation.signs box27686_15_gram151_run0 0 0 1 7 (-125781897624852) true = box27686_15_gram151_right := by decide +kernel

private def box27686_15_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram151_left.bind (run row27686Orientation.signs 32 0xb783b75375a15371b3a973a971a9a9b8b7a8ba81a9409740b198b193917381739073b39887939783a9739873a0414031974087a375a39073a471a37143717031))).map Grid.toRows)
private def box27686_15_gram152_run0 : Option (Grid 12) := box27686_15_gram152_run0Rows.map Grid.ofRows
private theorem box27686_15_gram152_run0_eq : (box27686_15_gram151_left.bind (run row27686Orientation.signs 32 0xb783b75375a15371b3a973a971a9a9b8b7a8ba81a9409740b198b193917381739073b39887939783a9739873a0414031974087a375a39073a471a37143717031)) = box27686_15_gram152_run0 := by decide +kernel

private theorem box27686_15_gram152_run : box27686_15_gram151_left.bind (run row27686Orientation.signs 32 0xb783b75375a15371b3a973a971a9a9b8b7a8ba81a9409740b198b193917381739073b39887939783a9739873a0414031974087a375a39073a471a37143717031) = box27686_15_gram152_run0 :=
  box27686_15_gram152_run0_eq

def box27686_15_gram152 : Tree 12 := .close 32 0xb783b75375a15371b3a973a971a9a9b8b7a8ba81a9409740b198b193917381739073b39887939783a9739873a0414031974087a375a39073a471a37143717031
private theorem box27686_15_gram152_checked : box27686_15_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram151_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram152_run (by decide +kernel)

private def box27686_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram151_right.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b781b3a9a9b8b7a8b398ba81a940b1988793b193a9739873527332709740b39887a39873917375a1a471a37197317031))).map Grid.toRows)
private def box27686_15_gram153_run0 : Option (Grid 12) := box27686_15_gram153_run0Rows.map Grid.ofRows
private theorem box27686_15_gram153_run0_eq : (box27686_15_gram151_right.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b781b3a9a9b8b7a8b398ba81a940b1988793b193a9739873527332709740b39887a39873917375a1a471a37197317031)) = box27686_15_gram153_run0 := by decide +kernel

private theorem box27686_15_gram153_run : box27686_15_gram151_right.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b781b3a9a9b8b7a8b398ba81a940b1988793b193a9739873527332709740b39887a39873917375a1a471a37197317031) = box27686_15_gram153_run0 :=
  box27686_15_gram153_run0_eq

def box27686_15_gram153 : Tree 12 := .close 28 0x52b6b265b573b273b781b3a9a9b8b7a8b398ba81a940b1988793b193a9739873527332709740b39887a39873917375a1a471a37197317031
private theorem box27686_15_gram153_checked : box27686_15_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram151_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram153_run (by decide +kernel)

def box27686_15_gram151 : Tree 12 := .split 24 0x914098409740879384939073809198409740914080a384939173809198718471a041403184a787a38793a37143717031 1 7 (-125781897624852) box27686_15_gram152 box27686_15_gram153
private theorem box27686_15_gram151_checked : box27686_15_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram150_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram151_run box27686_15_gram151_left_eq box27686_15_gram151_right_eq box27686_15_gram152_checked box27686_15_gram153_checked

private def box27686_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram150_right.bind (run row27686Orientation.signs 14 0x98408493907380918471984084a7879384939871974087a390737031))).map Grid.toRows)
private def box27686_15_gram154_run0 : Option (Grid 12) := box27686_15_gram154_run0Rows.map Grid.ofRows
private theorem box27686_15_gram154_run0_eq : (box27686_15_gram150_right.bind (run row27686Orientation.signs 14 0x98408493907380918471984084a7879384939871974087a390737031)) = box27686_15_gram154_run0 := by decide +kernel

private theorem box27686_15_gram154_run : box27686_15_gram150_right.bind (run row27686Orientation.signs 14 0x98408493907380918471984084a7879384939871974087a390737031) = box27686_15_gram154_run0 :=
  box27686_15_gram154_run0_eq

private def box27686_15_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram154_run0 0 0 1 7 (-125781897624852) false).map Grid.toRows)
private def box27686_15_gram154_left : Option (Grid 12) := box27686_15_gram154_leftRows.map Grid.ofRows
private theorem box27686_15_gram154_left_eq : splitChild? row27686Orientation.signs box27686_15_gram154_run0 0 0 1 7 (-125781897624852) false = box27686_15_gram154_left := by decide +kernel

private def box27686_15_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram154_run0 0 0 1 7 (-125781897624852) true).map Grid.toRows)
private def box27686_15_gram154_right : Option (Grid 12) := box27686_15_gram154_rightRows.map Grid.ofRows
private theorem box27686_15_gram154_right_eq : splitChild? row27686Orientation.signs box27686_15_gram154_run0 0 0 1 7 (-125781897624852) true = box27686_15_gram154_right := by decide +kernel

private def box27686_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram154_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b1988793b19398735273917390739740b3989873a04140313270984087a3a98375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_15_gram155_run0 : Option (Grid 12) := box27686_15_gram155_run0Rows.map Grid.ofRows
private theorem box27686_15_gram155_run0_eq : (box27686_15_gram154_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b1988793b19398735273917390739740b3989873a04140313270984087a3a98375a1a4718471a37143717031)) = box27686_15_gram155_run0 := by decide +kernel

private theorem box27686_15_gram155_run : box27686_15_gram154_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b1988793b19398735273917390739740b3989873a04140313270984087a3a98375a1a4718471a37143717031) = box27686_15_gram155_run0 :=
  box27686_15_gram155_run0_eq

def box27686_15_gram155 : Tree 12 := .close 32 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b1988793b19398735273917390739740b3989873a04140313270984087a3a98375a1a4718471a37143717031
private theorem box27686_15_gram155_checked : box27686_15_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram154_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram155_run (by decide +kernel)

private def box27686_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram154_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b273b781b3a9a9b8b7a8b1988173ba81a940b1988793b193b3989873a2735273917321739073a041403132709840974087a3a98375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_15_gram156_run0 : Option (Grid 12) := box27686_15_gram156_run0Rows.map Grid.ofRows
private theorem box27686_15_gram156_run0_eq : (box27686_15_gram154_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b273b781b3a9a9b8b7a8b1988173ba81a940b1988793b193b3989873a2735273917321739073a041403132709840974087a3a98375a1a4718471a37143717031)) = box27686_15_gram156_run0 := by decide +kernel

private def box27686_15_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram156_run0.bind (run row27686Orientation.signs 4 0xa15252b6b265b573))).map Grid.toRows)
private def box27686_15_gram156_run32 : Option (Grid 12) := box27686_15_gram156_run32Rows.map Grid.ofRows
private theorem box27686_15_gram156_run32_eq : (box27686_15_gram156_run0.bind (run row27686Orientation.signs 4 0xa15252b6b265b573)) = box27686_15_gram156_run32 := by decide +kernel

private theorem box27686_15_gram156_run : box27686_15_gram154_right.bind (run row27686Orientation.signs 36 0xa15252b6b265b573b273b781b3a9a9b8b7a8b1988173ba81a940b1988793b193b3989873a2735273917321739073a041403132709840974087a3a98375a1a4718471a37143717031) = box27686_15_gram156_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa15252b6b265b573b273b781b3a9a9b8b7a8b1988173ba81a940b1988793b193b3989873a2735273917321739073a041403132709840974087a3a98375a1a4718471a37143717031 box27686_15_gram156_run0_eq (box27686_15_gram156_run32_eq)

def box27686_15_gram156 : Tree 12 := .close 36 0xa15252b6b265b573b273b781b3a9a9b8b7a8b1988173ba81a940b1988793b193b3989873a2735273917321739073a041403132709840974087a3a98375a1a4718471a37143717031
private theorem box27686_15_gram156_checked : box27686_15_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram154_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram156_run (by decide +kernel)

def box27686_15_gram154 : Tree 12 := .split 14 0x98408493907380918471984084a7879384939871974087a390737031 1 7 (-125781897624852) box27686_15_gram155 box27686_15_gram156
private theorem box27686_15_gram154_checked : box27686_15_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram150_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram154_run box27686_15_gram154_left_eq box27686_15_gram154_right_eq box27686_15_gram155_checked box27686_15_gram156_checked

def box27686_15_gram150 : Tree 12 := .split 9 0x987187a380a3a051a341a041504154a1a471 3 7 (-20338269811481) box27686_15_gram151 box27686_15_gram154
private theorem box27686_15_gram150_checked : box27686_15_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram142_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram150_run box27686_15_gram150_left_eq box27686_15_gram150_right_eq box27686_15_gram151_checked box27686_15_gram154_checked

def box27686_15_gram142 : Tree 12 := .split 7 0x9173974091404031437197417031 1 10 (137347822306155) box27686_15_gram143 box27686_15_gram150
private theorem box27686_15_gram142_checked : box27686_15_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram130_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram142_run box27686_15_gram142_left_eq box27686_15_gram142_right_eq box27686_15_gram143_checked box27686_15_gram150_checked

def box27686_15_gram130 : Tree 12 := .split 2 0x95414375 1 7 (-137347822306155) box27686_15_gram131 box27686_15_gram142
theorem box27686_15_gram130_checked : box27686_15_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram129_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram130_run box27686_15_gram130_left_eq box27686_15_gram130_right_eq box27686_15_gram131_checked box27686_15_gram142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
