module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1206_left.bind (run row27686Orientation.signs 7 0x4351954150735471973175317031))).map Grid.toRows)
private def box27686_20_gram1207_run0 : Option (Grid 12) := box27686_20_gram1207_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1207_run0_eq : (box27686_20_gram1206_left.bind (run row27686Orientation.signs 7 0x4351954150735471973175317031)) = box27686_20_gram1207_run0 := by decide +kernel

private theorem box27686_20_gram1207_run : box27686_20_gram1206_left.bind (run row27686Orientation.signs 7 0x4351954150735471973175317031) = box27686_20_gram1207_run0 :=
  box27686_20_gram1207_run0_eq

private def box27686_20_gram1207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1207_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
private def box27686_20_gram1207_left : Option (Grid 12) := box27686_20_gram1207_leftRows.map Grid.ofRows
private theorem box27686_20_gram1207_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1207_run0 0 0 1 10 (138943994674910) false = box27686_20_gram1207_left := by decide +kernel

private def box27686_20_gram1207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1207_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
private def box27686_20_gram1207_right : Option (Grid 12) := box27686_20_gram1207_rightRows.map Grid.ofRows
private theorem box27686_20_gram1207_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1207_run0 0 0 1 10 (138943994674910) true = box27686_20_gram1207_right := by decide +kernel

private def box27686_20_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1207_left.bind (run row27686Orientation.signs 2 0xa471a051))).map Grid.toRows)
private def box27686_20_gram1208_run0 : Option (Grid 12) := box27686_20_gram1208_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1208_run0_eq : (box27686_20_gram1207_left.bind (run row27686Orientation.signs 2 0xa471a051)) = box27686_20_gram1208_run0 := by decide +kernel

private theorem box27686_20_gram1208_run : box27686_20_gram1207_left.bind (run row27686Orientation.signs 2 0xa471a051) = box27686_20_gram1208_run0 :=
  box27686_20_gram1208_run0_eq

private def box27686_20_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1208_run0 0 0 3 7 (53227133008841) false).map Grid.toRows)
private def box27686_20_gram1208_left : Option (Grid 12) := box27686_20_gram1208_leftRows.map Grid.ofRows
private theorem box27686_20_gram1208_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1208_run0 0 0 3 7 (53227133008841) false = box27686_20_gram1208_left := by decide +kernel

private def box27686_20_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1208_run0 0 0 3 7 (53227133008841) true).map Grid.toRows)
private def box27686_20_gram1208_right : Option (Grid 12) := box27686_20_gram1208_rightRows.map Grid.ofRows
private theorem box27686_20_gram1208_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1208_run0 0 0 3 7 (53227133008841) true = box27686_20_gram1208_right := by decide +kernel

private def box27686_20_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1208_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371))).map Grid.toRows)
private def box27686_20_gram1209_run0 : Option (Grid 12) := box27686_20_gram1209_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1209_run0_eq : (box27686_20_gram1208_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371)) = box27686_20_gram1209_run0 := by decide +kernel

private theorem box27686_20_gram1209_run : box27686_20_gram1208_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371) = box27686_20_gram1209_run0 :=
  box27686_20_gram1209_run0_eq

private def box27686_20_gram1209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1209_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram1209_left : Option (Grid 12) := box27686_20_gram1209_leftRows.map Grid.ofRows
private theorem box27686_20_gram1209_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1209_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram1209_left := by decide +kernel

private def box27686_20_gram1209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1209_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram1209_right : Option (Grid 12) := box27686_20_gram1209_rightRows.map Grid.ofRows
private theorem box27686_20_gram1209_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1209_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram1209_right := by decide +kernel

private def box27686_20_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1209_left.bind (run row27686Orientation.signs 22 0xa094a983a341a490a9409840a983a0739841a341403184a0981084a784939173a07380739143a47143717031))).map Grid.toRows)
private def box27686_20_gram1210_run0 : Option (Grid 12) := box27686_20_gram1210_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1210_run0_eq : (box27686_20_gram1209_left.bind (run row27686Orientation.signs 22 0xa094a983a341a490a9409840a983a0739841a341403184a0981084a784939173a07380739143a47143717031)) = box27686_20_gram1210_run0 := by decide +kernel

private theorem box27686_20_gram1210_run : box27686_20_gram1209_left.bind (run row27686Orientation.signs 22 0xa094a983a341a490a9409840a983a0739841a341403184a0981084a784939173a07380739143a47143717031) = box27686_20_gram1210_run0 :=
  box27686_20_gram1210_run0_eq

def box27686_20_gram1210 : Tree 12 := .close 22 0xa094a983a341a490a9409840a983a0739841a341403184a0981084a784939173a07380739143a47143717031
private theorem box27686_20_gram1210_checked : box27686_20_gram1210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1209_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1210_run (by decide +kernel)

private def box27686_20_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1209_right.bind (run row27686Orientation.signs 22 0x93a8a398a9839873a9409740981087a3a983a073907380739871a3414031974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_20_gram1211_run0 : Option (Grid 12) := box27686_20_gram1211_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1211_run0_eq : (box27686_20_gram1209_right.bind (run row27686Orientation.signs 22 0x93a8a398a9839873a9409740981087a3a983a073907380739871a3414031974087a39143a471a37143717031)) = box27686_20_gram1211_run0 := by decide +kernel

private theorem box27686_20_gram1211_run : box27686_20_gram1209_right.bind (run row27686Orientation.signs 22 0x93a8a398a9839873a9409740981087a3a983a073907380739871a3414031974087a39143a471a37143717031) = box27686_20_gram1211_run0 :=
  box27686_20_gram1211_run0_eq

def box27686_20_gram1211 : Tree 12 := .close 22 0x93a8a398a9839873a9409740981087a3a983a073907380739871a3414031974087a39143a471a37143717031
private theorem box27686_20_gram1211_checked : box27686_20_gram1211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1209_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1211_run (by decide +kernel)

def box27686_20_gram1209 : Tree 12 := .split 4 0x87a3a34140314371 1 7 (-104582511931713) box27686_20_gram1210 box27686_20_gram1211
private theorem box27686_20_gram1209_checked : box27686_20_gram1209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1208_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1209_run box27686_20_gram1209_left_eq box27686_20_gram1209_right_eq box27686_20_gram1210_checked box27686_20_gram1211_checked

private def box27686_20_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1208_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_20_gram1212_run0 : Option (Grid 12) := box27686_20_gram1212_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1212_run0_eq : (box27686_20_gram1208_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_20_gram1212_run0 := by decide +kernel

private theorem box27686_20_gram1212_run : box27686_20_gram1208_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_20_gram1212_run0 :=
  box27686_20_gram1212_run0_eq

private def box27686_20_gram1212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1212_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram1212_left : Option (Grid 12) := box27686_20_gram1212_leftRows.map Grid.ofRows
private theorem box27686_20_gram1212_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1212_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram1212_left := by decide +kernel

private def box27686_20_gram1212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1212_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram1212_right : Option (Grid 12) := box27686_20_gram1212_rightRows.map Grid.ofRows
private theorem box27686_20_gram1212_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1212_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram1212_right := by decide +kernel

private def box27686_20_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1212_left.bind (run row27686Orientation.signs 22 0xa983a940984084a7a37587a3a073907380735371a451a341543140319740a375849375a1a471437175317031))).map Grid.toRows)
private def box27686_20_gram1213_run0 : Option (Grid 12) := box27686_20_gram1213_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1213_run0_eq : (box27686_20_gram1212_left.bind (run row27686Orientation.signs 22 0xa983a940984084a7a37587a3a073907380735371a451a341543140319740a375849375a1a471437175317031)) = box27686_20_gram1213_run0 := by decide +kernel

private theorem box27686_20_gram1213_run : box27686_20_gram1212_left.bind (run row27686Orientation.signs 22 0xa983a940984084a7a37587a3a073907380735371a451a341543140319740a375849375a1a471437175317031) = box27686_20_gram1213_run0 :=
  box27686_20_gram1213_run0_eq

def box27686_20_gram1213 : Tree 12 := .close 22 0xa983a940984084a7a37587a3a073907380735371a451a341543140319740a375849375a1a471437175317031
private theorem box27686_20_gram1213_checked : box27686_20_gram1213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1212_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1213_run (by decide +kernel)

private def box27686_20_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1212_right.bind (run row27686Orientation.signs 32 0x93a8a39898a3a983a341a490a940a398a08498a3a983a34184a0a490a9408493a9839873907380739840974084a787a380a38493a0739871a3414031974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_20_gram1214_run0 : Option (Grid 12) := box27686_20_gram1214_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1214_run0_eq : (box27686_20_gram1212_right.bind (run row27686Orientation.signs 32 0x93a8a39898a3a983a341a490a940a398a08498a3a983a34184a0a490a9408493a9839873907380739840974084a787a380a38493a0739871a3414031974087a39143a471a37143717031)) = box27686_20_gram1214_run0 := by decide +kernel

private def box27686_20_gram1214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1214_run0.bind (run row27686Orientation.signs 5 0x93a8a39898a3a983a341))).map Grid.toRows)
private def box27686_20_gram1214_run32 : Option (Grid 12) := box27686_20_gram1214_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1214_run32_eq : (box27686_20_gram1214_run0.bind (run row27686Orientation.signs 5 0x93a8a39898a3a983a341)) = box27686_20_gram1214_run32 := by decide +kernel

private theorem box27686_20_gram1214_run : box27686_20_gram1212_right.bind (run row27686Orientation.signs 37 0x93a8a39898a3a983a341a490a940a398a08498a3a983a34184a0a490a9408493a9839873907380739840974084a787a380a38493a0739871a3414031974087a39143a471a37143717031) = box27686_20_gram1214_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x93a8a39898a3a983a341a490a940a398a08498a3a983a34184a0a490a9408493a9839873907380739840974084a787a380a38493a0739871a3414031974087a39143a471a37143717031 box27686_20_gram1214_run0_eq (box27686_20_gram1214_run32_eq)

def box27686_20_gram1214 : Tree 12 := .close 37 0x93a8a39898a3a983a341a490a940a398a08498a3a983a34184a0a490a9408493a9839873907380739840974084a787a380a38493a0739871a3414031974087a39143a471a37143717031
private theorem box27686_20_gram1214_checked : box27686_20_gram1214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1212_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1214_run (by decide +kernel)

def box27686_20_gram1212 : Tree 12 := .split 2 0x40314371 1 7 (-104582511931713) box27686_20_gram1213 box27686_20_gram1214
private theorem box27686_20_gram1212_checked : box27686_20_gram1212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1208_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1212_run box27686_20_gram1212_left_eq box27686_20_gram1212_right_eq box27686_20_gram1213_checked box27686_20_gram1214_checked

def box27686_20_gram1208 : Tree 12 := .split 2 0xa471a051 3 7 (53227133008841) box27686_20_gram1209 box27686_20_gram1212
private theorem box27686_20_gram1208_checked : box27686_20_gram1208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1207_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1208_run box27686_20_gram1208_left_eq box27686_20_gram1208_right_eq box27686_20_gram1209_checked box27686_20_gram1212_checked

private def box27686_20_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1207_right.bind (run row27686Orientation.signs 3 0x75a1a471a051))).map Grid.toRows)
private def box27686_20_gram1215_run0 : Option (Grid 12) := box27686_20_gram1215_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1215_run0_eq : (box27686_20_gram1207_right.bind (run row27686Orientation.signs 3 0x75a1a471a051)) = box27686_20_gram1215_run0 := by decide +kernel

private theorem box27686_20_gram1215_run : box27686_20_gram1207_right.bind (run row27686Orientation.signs 3 0x75a1a471a051) = box27686_20_gram1215_run0 :=
  box27686_20_gram1215_run0_eq

private def box27686_20_gram1215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1215_run0 0 0 3 7 (53227133008841) false).map Grid.toRows)
private def box27686_20_gram1215_left : Option (Grid 12) := box27686_20_gram1215_leftRows.map Grid.ofRows
private theorem box27686_20_gram1215_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1215_run0 0 0 3 7 (53227133008841) false = box27686_20_gram1215_left := by decide +kernel

private def box27686_20_gram1215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1215_run0 0 0 3 7 (53227133008841) true).map Grid.toRows)
private def box27686_20_gram1215_right : Option (Grid 12) := box27686_20_gram1215_rightRows.map Grid.ofRows
private theorem box27686_20_gram1215_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1215_run0 0 0 3 7 (53227133008841) true = box27686_20_gram1215_right := by decide +kernel

private def box27686_20_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1215_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371))).map Grid.toRows)
private def box27686_20_gram1216_run0 : Option (Grid 12) := box27686_20_gram1216_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1216_run0_eq : (box27686_20_gram1215_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371)) = box27686_20_gram1216_run0 := by decide +kernel

private theorem box27686_20_gram1216_run : box27686_20_gram1215_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371) = box27686_20_gram1216_run0 :=
  box27686_20_gram1216_run0_eq

private def box27686_20_gram1216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1216_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram1216_left : Option (Grid 12) := box27686_20_gram1216_leftRows.map Grid.ofRows
private theorem box27686_20_gram1216_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1216_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram1216_left := by decide +kernel

private def box27686_20_gram1216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1216_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram1216_right : Option (Grid 12) := box27686_20_gram1216_rightRows.map Grid.ofRows
private theorem box27686_20_gram1216_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1216_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram1216_right := by decide +kernel

private def box27686_20_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1216_left.bind (run row27686Orientation.signs 23 0x93a8a37598a375a3a9839873a940984084a7a37587a375a380a3a0739073a3419740a375a4715371437175317031))).map Grid.toRows)
private def box27686_20_gram1217_run0 : Option (Grid 12) := box27686_20_gram1217_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1217_run0_eq : (box27686_20_gram1216_left.bind (run row27686Orientation.signs 23 0x93a8a37598a375a3a9839873a940984084a7a37587a375a380a3a0739073a3419740a375a4715371437175317031)) = box27686_20_gram1217_run0 := by decide +kernel

private theorem box27686_20_gram1217_run : box27686_20_gram1216_left.bind (run row27686Orientation.signs 23 0x93a8a37598a375a3a9839873a940984084a7a37587a375a380a3a0739073a3419740a375a4715371437175317031) = box27686_20_gram1217_run0 :=
  box27686_20_gram1217_run0_eq

def box27686_20_gram1217 : Tree 12 := .close 23 0x93a8a37598a375a3a9839873a940984084a7a37587a375a380a3a0739073a3419740a375a4715371437175317031
private theorem box27686_20_gram1217_checked : box27686_20_gram1217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1216_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1217_run (by decide +kernel)

private def box27686_20_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1216_right.bind (run row27686Orientation.signs 17 0xa940984084a787938493403132709840974084a78493a07380735073a47143717031))).map Grid.toRows)
private def box27686_20_gram1218_run0 : Option (Grid 12) := box27686_20_gram1218_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1218_run0_eq : (box27686_20_gram1216_right.bind (run row27686Orientation.signs 17 0xa940984084a787938493403132709840974084a78493a07380735073a47143717031)) = box27686_20_gram1218_run0 := by decide +kernel

private theorem box27686_20_gram1218_run : box27686_20_gram1216_right.bind (run row27686Orientation.signs 17 0xa940984084a787938493403132709840974084a78493a07380735073a47143717031) = box27686_20_gram1218_run0 :=
  box27686_20_gram1218_run0_eq

private def box27686_20_gram1218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1218_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1218_left : Option (Grid 12) := box27686_20_gram1218_leftRows.map Grid.ofRows
private theorem box27686_20_gram1218_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1218_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1218_left := by decide +kernel

private def box27686_20_gram1218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1218_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1218_right : Option (Grid 12) := box27686_20_gram1218_rightRows.map Grid.ofRows
private theorem box27686_20_gram1218_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1218_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1218_right := by decide +kernel

private def box27686_20_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1218_left.bind (run row27686Orientation.signs 11 0x93a898a39873a341a94087a390a3a983a471a051a341))).map Grid.toRows)
private def box27686_20_gram1219_run0 : Option (Grid 12) := box27686_20_gram1219_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1219_run0_eq : (box27686_20_gram1218_left.bind (run row27686Orientation.signs 11 0x93a898a39873a341a94087a390a3a983a471a051a341)) = box27686_20_gram1219_run0 := by decide +kernel

private theorem box27686_20_gram1219_run : box27686_20_gram1218_left.bind (run row27686Orientation.signs 11 0x93a898a39873a341a94087a390a3a983a471a051a341) = box27686_20_gram1219_run0 :=
  box27686_20_gram1219_run0_eq

def box27686_20_gram1219 : Tree 12 := .close 11 0x93a898a39873a341a94087a390a3a983a471a051a341
private theorem box27686_20_gram1219_checked : box27686_20_gram1219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1218_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1219_run (by decide +kernel)

private def box27686_20_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1218_right.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762132a086b996a561a5819398739573a273827391732173807376a2a62132a097409540914061a5a67575a390a3a2732173705154315031a62132a0a94087a3a9839873a2732173a0735371a34132a061a5a67587a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_20_gram1220_run0 : Option (Grid 12) := box27686_20_gram1220_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1220_run0_eq : (box27686_20_gram1218_right.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762132a086b996a561a5819398739573a273827391732173807376a2a62132a097409540914061a5a67575a390a3a2732173705154315031a62132a0a94087a3a9839873a2732173a0735371a34132a061a5a67587a3a273a07375a1a471a051a341)) = box27686_20_gram1220_run0 := by decide +kernel

private def box27686_20_gram1220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1220_run0.bind (run row27686Orientation.signs 24 0x409884a798b68732967182618621762132a086b996a561a5819398739573a273827391732173807376a2a62132a09740))).map Grid.toRows)
private def box27686_20_gram1220_run32 : Option (Grid 12) := box27686_20_gram1220_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1220_run32_eq : (box27686_20_gram1220_run0.bind (run row27686Orientation.signs 24 0x409884a798b68732967182618621762132a086b996a561a5819398739573a273827391732173807376a2a62132a09740)) = box27686_20_gram1220_run32 := by decide +kernel

private theorem box27686_20_gram1220_run : box27686_20_gram1218_right.bind (run row27686Orientation.signs 56 0x409884a798b68732967182618621762132a086b996a561a5819398739573a273827391732173807376a2a62132a097409540914061a5a67575a390a3a2732173705154315031a62132a0a94087a3a9839873a2732173a0735371a34132a061a5a67587a3a273a07375a1a471a051a341) = box27686_20_gram1220_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x409884a798b68732967182618621762132a086b996a561a5819398739573a273827391732173807376a2a62132a097409540914061a5a67575a390a3a2732173705154315031a62132a0a94087a3a9839873a2732173a0735371a34132a061a5a67587a3a273a07375a1a471a051a341 box27686_20_gram1220_run0_eq (box27686_20_gram1220_run32_eq)

def box27686_20_gram1220 : Tree 12 := .close 56 0x409884a798b68732967182618621762132a086b996a561a5819398739573a273827391732173807376a2a62132a097409540914061a5a67575a390a3a2732173705154315031a62132a0a94087a3a9839873a2732173a0735371a34132a061a5a67587a3a273a07375a1a471a051a341
private theorem box27686_20_gram1220_checked : box27686_20_gram1220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1218_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1220_run (by decide +kernel)

def box27686_20_gram1218 : Tree 12 := .split 17 0xa940984084a787938493403132709840974084a78493a07380735073a47143717031 1 10 (150397822255976) box27686_20_gram1219 box27686_20_gram1220
private theorem box27686_20_gram1218_checked : box27686_20_gram1218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1216_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1218_run box27686_20_gram1218_left_eq box27686_20_gram1218_right_eq box27686_20_gram1219_checked box27686_20_gram1220_checked

def box27686_20_gram1216 : Tree 12 := .split 4 0x87a3a34140314371 1 7 (-104582511931713) box27686_20_gram1217 box27686_20_gram1218
private theorem box27686_20_gram1216_checked : box27686_20_gram1216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1215_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1216_run box27686_20_gram1216_left_eq box27686_20_gram1216_right_eq box27686_20_gram1217_checked box27686_20_gram1218_checked

private def box27686_20_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1215_right.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_20_gram1221_run0 : Option (Grid 12) := box27686_20_gram1221_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1221_run0_eq : (box27686_20_gram1215_right.bind (run row27686Orientation.signs 1 0x7531)) = box27686_20_gram1221_run0 := by decide +kernel

private theorem box27686_20_gram1221_run : box27686_20_gram1215_right.bind (run row27686Orientation.signs 1 0x7531) = box27686_20_gram1221_run0 :=
  box27686_20_gram1221_run0_eq

private def box27686_20_gram1221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1221_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram1221_left : Option (Grid 12) := box27686_20_gram1221_leftRows.map Grid.ofRows
private theorem box27686_20_gram1221_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1221_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram1221_left := by decide +kernel

private def box27686_20_gram1221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1221_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram1221_right : Option (Grid 12) := box27686_20_gram1221_rightRows.map Grid.ofRows
private theorem box27686_20_gram1221_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1221_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram1221_right := by decide +kernel

private def box27686_20_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1221_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_20_gram1222_run0 : Option (Grid 12) := box27686_20_gram1222_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1222_run0_eq : (box27686_20_gram1221_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_20_gram1222_run0 := by decide +kernel

private theorem box27686_20_gram1222_run : box27686_20_gram1221_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_20_gram1222_run0 :=
  box27686_20_gram1222_run0_eq

def box27686_20_gram1222 : Tree 12 := .close 2 0xa7517531
private theorem box27686_20_gram1222_checked : box27686_20_gram1222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1221_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1222_run (by decide +kernel)

private def box27686_20_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1221_right.bind (run row27686Orientation.signs 14 0x80739740a37587a35371a451a3415431403175a1a471537143717031))).map Grid.toRows)
private def box27686_20_gram1223_run0 : Option (Grid 12) := box27686_20_gram1223_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1223_run0_eq : (box27686_20_gram1221_right.bind (run row27686Orientation.signs 14 0x80739740a37587a35371a451a3415431403175a1a471537143717031)) = box27686_20_gram1223_run0 := by decide +kernel

private theorem box27686_20_gram1223_run : box27686_20_gram1221_right.bind (run row27686Orientation.signs 14 0x80739740a37587a35371a451a3415431403175a1a471537143717031) = box27686_20_gram1223_run0 :=
  box27686_20_gram1223_run0_eq

private def box27686_20_gram1223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1223_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1223_left : Option (Grid 12) := box27686_20_gram1223_leftRows.map Grid.ofRows
private theorem box27686_20_gram1223_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1223_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1223_left := by decide +kernel

private def box27686_20_gram1223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1223_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1223_right : Option (Grid 12) := box27686_20_gram1223_rightRows.map Grid.ofRows
private theorem box27686_20_gram1223_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1223_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1223_right := by decide +kernel

private def box27686_20_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1223_left.bind (run row27686Orientation.signs 24 0x93a898a3a9839873a341a490a94087a390a3a98398734351a341a940984084a7a37587a3a07375a154a1a471a051a341))).map Grid.toRows)
private def box27686_20_gram1224_run0 : Option (Grid 12) := box27686_20_gram1224_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1224_run0_eq : (box27686_20_gram1223_left.bind (run row27686Orientation.signs 24 0x93a898a3a9839873a341a490a94087a390a3a98398734351a341a940984084a7a37587a3a07375a154a1a471a051a341)) = box27686_20_gram1224_run0 := by decide +kernel

private theorem box27686_20_gram1224_run : box27686_20_gram1223_left.bind (run row27686Orientation.signs 24 0x93a898a3a9839873a341a490a94087a390a3a98398734351a341a940984084a7a37587a3a07375a154a1a471a051a341) = box27686_20_gram1224_run0 :=
  box27686_20_gram1224_run0_eq

def box27686_20_gram1224 : Tree 12 := .close 24 0x93a898a3a9839873a341a490a94087a390a3a98398734351a341a940984084a7a37587a3a07375a154a1a471a051a341
private theorem box27686_20_gram1224_checked : box27686_20_gram1224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1223_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1224_run (by decide +kernel)

private def box27686_20_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1223_right.bind (run row27686Orientation.signs 26 0xa194a9749174975497a395a3a493a983a4715471537143717351a341a940984084a743a771a5a375a17587a375a3a073a451a341))).map Grid.toRows)
private def box27686_20_gram1225_run0 : Option (Grid 12) := box27686_20_gram1225_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1225_run0_eq : (box27686_20_gram1223_right.bind (run row27686Orientation.signs 26 0xa194a9749174975497a395a3a493a983a4715471537143717351a341a940984084a743a771a5a375a17587a375a3a073a451a341)) = box27686_20_gram1225_run0 := by decide +kernel

private theorem box27686_20_gram1225_run : box27686_20_gram1223_right.bind (run row27686Orientation.signs 26 0xa194a9749174975497a395a3a493a983a4715471537143717351a341a940984084a743a771a5a375a17587a375a3a073a451a341) = box27686_20_gram1225_run0 :=
  box27686_20_gram1225_run0_eq

def box27686_20_gram1225 : Tree 12 := .close 26 0xa194a9749174975497a395a3a493a983a4715471537143717351a341a940984084a743a771a5a375a17587a375a3a073a451a341
private theorem box27686_20_gram1225_checked : box27686_20_gram1225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1223_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1225_run (by decide +kernel)

def box27686_20_gram1223 : Tree 12 := .split 14 0x80739740a37587a35371a451a3415431403175a1a471537143717031 1 10 (150397822255976) box27686_20_gram1224 box27686_20_gram1225
private theorem box27686_20_gram1223_checked : box27686_20_gram1223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1221_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1223_run box27686_20_gram1223_left_eq box27686_20_gram1223_right_eq box27686_20_gram1224_checked box27686_20_gram1225_checked

def box27686_20_gram1221 : Tree 12 := .split 1 0x7531 1 7 (-104582511931713) box27686_20_gram1222 box27686_20_gram1223
private theorem box27686_20_gram1221_checked : box27686_20_gram1221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1215_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1221_run box27686_20_gram1221_left_eq box27686_20_gram1221_right_eq box27686_20_gram1222_checked box27686_20_gram1223_checked

def box27686_20_gram1215 : Tree 12 := .split 3 0x75a1a471a051 3 7 (53227133008841) box27686_20_gram1216 box27686_20_gram1221
private theorem box27686_20_gram1215_checked : box27686_20_gram1215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1207_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1215_run box27686_20_gram1215_left_eq box27686_20_gram1215_right_eq box27686_20_gram1216_checked box27686_20_gram1221_checked

def box27686_20_gram1207 : Tree 12 := .split 7 0x4351954150735471973175317031 1 10 (138943994674910) box27686_20_gram1208 box27686_20_gram1215
theorem box27686_20_gram1207_checked : box27686_20_gram1207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1206_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1207_run box27686_20_gram1207_left_eq box27686_20_gram1207_right_eq box27686_20_gram1208_checked box27686_20_gram1215_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
