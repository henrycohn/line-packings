module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1272_left.bind (run row27686Orientation.signs 11 0x4351a94195415073a471547163713271973175317031))).map Grid.toRows)
private def box27686_21_gram1273_run0 : Option (Grid 12) := box27686_21_gram1273_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1273_run0_eq : (box27686_21_gram1272_left.bind (run row27686Orientation.signs 11 0x4351a94195415073a471547163713271973175317031)) = box27686_21_gram1273_run0 := by decide +kernel

private theorem box27686_21_gram1273_run : box27686_21_gram1272_left.bind (run row27686Orientation.signs 11 0x4351a94195415073a471547163713271973175317031) = box27686_21_gram1273_run0 :=
  box27686_21_gram1273_run0_eq

private def box27686_21_gram1273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1273_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
private def box27686_21_gram1273_left : Option (Grid 12) := box27686_21_gram1273_leftRows.map Grid.ofRows
private theorem box27686_21_gram1273_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1273_run0 0 0 1 10 (139263774643868) false = box27686_21_gram1273_left := by decide +kernel

private def box27686_21_gram1273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1273_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
private def box27686_21_gram1273_right : Option (Grid 12) := box27686_21_gram1273_rightRows.map Grid.ofRows
private theorem box27686_21_gram1273_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1273_run0 0 0 1 10 (139263774643868) true = box27686_21_gram1273_right := by decide +kernel

private def box27686_21_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1273_left.bind (run row27686Orientation.signs 2 0xa471a051))).map Grid.toRows)
private def box27686_21_gram1274_run0 : Option (Grid 12) := box27686_21_gram1274_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1274_run0_eq : (box27686_21_gram1273_left.bind (run row27686Orientation.signs 2 0xa471a051)) = box27686_21_gram1274_run0 := by decide +kernel

private theorem box27686_21_gram1274_run : box27686_21_gram1273_left.bind (run row27686Orientation.signs 2 0xa471a051) = box27686_21_gram1274_run0 :=
  box27686_21_gram1274_run0_eq

private def box27686_21_gram1274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1274_run0 0 0 3 7 (53600824158824) false).map Grid.toRows)
private def box27686_21_gram1274_left : Option (Grid 12) := box27686_21_gram1274_leftRows.map Grid.ofRows
private theorem box27686_21_gram1274_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1274_run0 0 0 3 7 (53600824158824) false = box27686_21_gram1274_left := by decide +kernel

private def box27686_21_gram1274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1274_run0 0 0 3 7 (53600824158824) true).map Grid.toRows)
private def box27686_21_gram1274_right : Option (Grid 12) := box27686_21_gram1274_rightRows.map Grid.ofRows
private theorem box27686_21_gram1274_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1274_run0 0 0 3 7 (53600824158824) true = box27686_21_gram1274_right := by decide +kernel

private def box27686_21_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1274_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371))).map Grid.toRows)
private def box27686_21_gram1275_run0 : Option (Grid 12) := box27686_21_gram1275_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1275_run0_eq : (box27686_21_gram1274_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371)) = box27686_21_gram1275_run0 := by decide +kernel

private theorem box27686_21_gram1275_run : box27686_21_gram1274_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371) = box27686_21_gram1275_run0 :=
  box27686_21_gram1275_run0_eq

private def box27686_21_gram1275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1275_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram1275_left : Option (Grid 12) := box27686_21_gram1275_leftRows.map Grid.ofRows
private theorem box27686_21_gram1275_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1275_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram1275_left := by decide +kernel

private def box27686_21_gram1275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1275_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram1275_right : Option (Grid 12) := box27686_21_gram1275_rightRows.map Grid.ofRows
private theorem box27686_21_gram1275_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1275_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram1275_right := by decide +kernel

private def box27686_21_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1275_left.bind (run row27686Orientation.signs 23 0xa094a983a34198a0a490a98390739841a341403184a0a94098409740843084939173a07380739143a47143717031))).map Grid.toRows)
private def box27686_21_gram1276_run0 : Option (Grid 12) := box27686_21_gram1276_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1276_run0_eq : (box27686_21_gram1275_left.bind (run row27686Orientation.signs 23 0xa094a983a34198a0a490a98390739841a341403184a0a94098409740843084939173a07380739143a47143717031)) = box27686_21_gram1276_run0 := by decide +kernel

private theorem box27686_21_gram1276_run : box27686_21_gram1275_left.bind (run row27686Orientation.signs 23 0xa094a983a34198a0a490a98390739841a341403184a0a94098409740843084939173a07380739143a47143717031) = box27686_21_gram1276_run0 :=
  box27686_21_gram1276_run0_eq

def box27686_21_gram1276 : Tree 12 := .close 23 0xa094a983a34198a0a490a98390739841a341403184a0a94098409740843084939173a07380739143a47143717031
private theorem box27686_21_gram1276_checked : box27686_21_gram1276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1275_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1276_run (by decide +kernel)

private def box27686_21_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1275_right.bind (run row27686Orientation.signs 24 0x93a8a39898a3a940a387a08487938493a9839873907380739840974084a787a380a38493a073a3414031a47143717031))).map Grid.toRows)
private def box27686_21_gram1277_run0 : Option (Grid 12) := box27686_21_gram1277_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1277_run0_eq : (box27686_21_gram1275_right.bind (run row27686Orientation.signs 24 0x93a8a39898a3a940a387a08487938493a9839873907380739840974084a787a380a38493a073a3414031a47143717031)) = box27686_21_gram1277_run0 := by decide +kernel

private theorem box27686_21_gram1277_run : box27686_21_gram1275_right.bind (run row27686Orientation.signs 24 0x93a8a39898a3a940a387a08487938493a9839873907380739840974084a787a380a38493a073a3414031a47143717031) = box27686_21_gram1277_run0 :=
  box27686_21_gram1277_run0_eq

def box27686_21_gram1277 : Tree 12 := .close 24 0x93a8a39898a3a940a387a08487938493a9839873907380739840974084a787a380a38493a073a3414031a47143717031
private theorem box27686_21_gram1277_checked : box27686_21_gram1277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1275_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1277_run (by decide +kernel)

def box27686_21_gram1275 : Tree 12 := .split 4 0x87a3a34140314371 1 7 (-104969822908417) box27686_21_gram1276 box27686_21_gram1277
private theorem box27686_21_gram1275_checked : box27686_21_gram1275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1274_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1275_run box27686_21_gram1275_left_eq box27686_21_gram1275_right_eq box27686_21_gram1276_checked box27686_21_gram1277_checked

private def box27686_21_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1274_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_21_gram1278_run0 : Option (Grid 12) := box27686_21_gram1278_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1278_run0_eq : (box27686_21_gram1274_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_21_gram1278_run0 := by decide +kernel

private theorem box27686_21_gram1278_run : box27686_21_gram1274_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_21_gram1278_run0 :=
  box27686_21_gram1278_run0_eq

private def box27686_21_gram1278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1278_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram1278_left : Option (Grid 12) := box27686_21_gram1278_leftRows.map Grid.ofRows
private theorem box27686_21_gram1278_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1278_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram1278_left := by decide +kernel

private def box27686_21_gram1278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1278_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram1278_right : Option (Grid 12) := box27686_21_gram1278_rightRows.map Grid.ofRows
private theorem box27686_21_gram1278_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1278_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram1278_right := by decide +kernel

private def box27686_21_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1278_left.bind (run row27686Orientation.signs 20 0xa98398a09870a9409740a375a07380735371a341403187a0a073807375a1a471a371437175317031))).map Grid.toRows)
private def box27686_21_gram1279_run0 : Option (Grid 12) := box27686_21_gram1279_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1279_run0_eq : (box27686_21_gram1278_left.bind (run row27686Orientation.signs 20 0xa98398a09870a9409740a375a07380735371a341403187a0a073807375a1a471a371437175317031)) = box27686_21_gram1279_run0 := by decide +kernel

private theorem box27686_21_gram1279_run : box27686_21_gram1278_left.bind (run row27686Orientation.signs 20 0xa98398a09870a9409740a375a07380735371a341403187a0a073807375a1a471a371437175317031) = box27686_21_gram1279_run0 :=
  box27686_21_gram1279_run0_eq

def box27686_21_gram1279 : Tree 12 := .close 20 0xa98398a09870a9409740a375a07380735371a341403187a0a073807375a1a471a371437175317031
private theorem box27686_21_gram1279_checked : box27686_21_gram1279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1278_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1279_run (by decide +kernel)

private def box27686_21_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1278_right.bind (run row27686Orientation.signs 32 0x93a8a39898a3a983a341a490a39898a3a983a384a34184a0a490a94080a4a084a98390738073a34184a0a4909840974080a4a08487a3a983a34184a0a490a0848493a98390738073847198a084a0a9409840974084a787a380a38493a0739871a3414031974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_21_gram1280_run0 : Option (Grid 12) := box27686_21_gram1280_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1280_run0_eq : (box27686_21_gram1278_right.bind (run row27686Orientation.signs 32 0x93a8a39898a3a983a341a490a39898a3a983a384a34184a0a490a94080a4a084a98390738073a34184a0a4909840974080a4a08487a3a983a34184a0a490a0848493a98390738073847198a084a0a9409840974084a787a380a38493a0739871a3414031974087a39143a471a37143717031)) = box27686_21_gram1280_run0 := by decide +kernel

private def box27686_21_gram1280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1280_run0.bind (run row27686Orientation.signs 25 0x93a8a39898a3a983a341a490a39898a3a983a384a34184a0a490a94080a4a084a98390738073a34184a0a4909840974080a4))).map Grid.toRows)
private def box27686_21_gram1280_run32 : Option (Grid 12) := box27686_21_gram1280_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1280_run32_eq : (box27686_21_gram1280_run0.bind (run row27686Orientation.signs 25 0x93a8a39898a3a983a341a490a39898a3a983a384a34184a0a490a94080a4a084a98390738073a34184a0a4909840974080a4)) = box27686_21_gram1280_run32 := by decide +kernel

private theorem box27686_21_gram1280_run : box27686_21_gram1278_right.bind (run row27686Orientation.signs 57 0x93a8a39898a3a983a341a490a39898a3a983a384a34184a0a490a94080a4a084a98390738073a34184a0a4909840974080a4a08487a3a983a34184a0a490a0848493a98390738073847198a084a0a9409840974084a787a380a38493a0739871a3414031974087a39143a471a37143717031) = box27686_21_gram1280_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x93a8a39898a3a983a341a490a39898a3a983a384a34184a0a490a94080a4a084a98390738073a34184a0a4909840974080a4a08487a3a983a34184a0a490a0848493a98390738073847198a084a0a9409840974084a787a380a38493a0739871a3414031974087a39143a471a37143717031 box27686_21_gram1280_run0_eq (box27686_21_gram1280_run32_eq)

def box27686_21_gram1280 : Tree 12 := .close 57 0x93a8a39898a3a983a341a490a39898a3a983a384a34184a0a490a94080a4a084a98390738073a34184a0a4909840974080a4a08487a3a983a34184a0a490a0848493a98390738073847198a084a0a9409840974084a787a380a38493a0739871a3414031974087a39143a471a37143717031
private theorem box27686_21_gram1280_checked : box27686_21_gram1280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1278_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1280_run (by decide +kernel)

def box27686_21_gram1278 : Tree 12 := .split 2 0x40314371 1 7 (-104969822908417) box27686_21_gram1279 box27686_21_gram1280
private theorem box27686_21_gram1278_checked : box27686_21_gram1278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1274_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1278_run box27686_21_gram1278_left_eq box27686_21_gram1278_right_eq box27686_21_gram1279_checked box27686_21_gram1280_checked

def box27686_21_gram1274 : Tree 12 := .split 2 0xa471a051 3 7 (53600824158824) box27686_21_gram1275 box27686_21_gram1278
private theorem box27686_21_gram1274_checked : box27686_21_gram1274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1273_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1274_run box27686_21_gram1274_left_eq box27686_21_gram1274_right_eq box27686_21_gram1275_checked box27686_21_gram1278_checked

private def box27686_21_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1273_right.bind (run row27686Orientation.signs 2 0xa471a051))).map Grid.toRows)
private def box27686_21_gram1281_run0 : Option (Grid 12) := box27686_21_gram1281_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1281_run0_eq : (box27686_21_gram1273_right.bind (run row27686Orientation.signs 2 0xa471a051)) = box27686_21_gram1281_run0 := by decide +kernel

private theorem box27686_21_gram1281_run : box27686_21_gram1273_right.bind (run row27686Orientation.signs 2 0xa471a051) = box27686_21_gram1281_run0 :=
  box27686_21_gram1281_run0_eq

private def box27686_21_gram1281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1281_run0 0 0 3 7 (53600824158824) false).map Grid.toRows)
private def box27686_21_gram1281_left : Option (Grid 12) := box27686_21_gram1281_leftRows.map Grid.ofRows
private theorem box27686_21_gram1281_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1281_run0 0 0 3 7 (53600824158824) false = box27686_21_gram1281_left := by decide +kernel

private def box27686_21_gram1281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1281_run0 0 0 3 7 (53600824158824) true).map Grid.toRows)
private def box27686_21_gram1281_right : Option (Grid 12) := box27686_21_gram1281_rightRows.map Grid.ofRows
private theorem box27686_21_gram1281_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1281_run0 0 0 3 7 (53600824158824) true = box27686_21_gram1281_right := by decide +kernel

private def box27686_21_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1281_left.bind (run row27686Orientation.signs 18 0xa27332a0a27332a0a27332a0a27332a0a27332a0a2739173a073a3414031327043717031))).map Grid.toRows)
private def box27686_21_gram1282_run0 : Option (Grid 12) := box27686_21_gram1282_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1282_run0_eq : (box27686_21_gram1281_left.bind (run row27686Orientation.signs 18 0xa27332a0a27332a0a27332a0a27332a0a27332a0a2739173a073a3414031327043717031)) = box27686_21_gram1282_run0 := by decide +kernel

private theorem box27686_21_gram1282_run : box27686_21_gram1281_left.bind (run row27686Orientation.signs 18 0xa27332a0a27332a0a27332a0a27332a0a27332a0a2739173a073a3414031327043717031) = box27686_21_gram1282_run0 :=
  box27686_21_gram1282_run0_eq

private def box27686_21_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1282_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1282_left : Option (Grid 12) := box27686_21_gram1282_leftRows.map Grid.ofRows
private theorem box27686_21_gram1282_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1282_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1282_left := by decide +kernel

private def box27686_21_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1282_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1282_right : Option (Grid 12) := box27686_21_gram1282_rightRows.map Grid.ofRows
private theorem box27686_21_gram1282_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1282_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1282_right := by decide +kernel

private def box27686_21_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1282_left.bind (run row27686Orientation.signs 2 0x87a3a051))).map Grid.toRows)
private def box27686_21_gram1283_run0 : Option (Grid 12) := box27686_21_gram1283_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1283_run0_eq : (box27686_21_gram1282_left.bind (run row27686Orientation.signs 2 0x87a3a051)) = box27686_21_gram1283_run0 := by decide +kernel

private theorem box27686_21_gram1283_run : box27686_21_gram1282_left.bind (run row27686Orientation.signs 2 0x87a3a051) = box27686_21_gram1283_run0 :=
  box27686_21_gram1283_run0_eq

private def box27686_21_gram1283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1283_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram1283_left : Option (Grid 12) := box27686_21_gram1283_leftRows.map Grid.ofRows
private theorem box27686_21_gram1283_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1283_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram1283_left := by decide +kernel

private def box27686_21_gram1283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1283_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram1283_right : Option (Grid 12) := box27686_21_gram1283_rightRows.map Grid.ofRows
private theorem box27686_21_gram1283_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1283_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram1283_right := by decide +kernel

private def box27686_21_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1283_left.bind (run row27686Orientation.signs 16 0xa09490a3a983a34198a0a940984084a7a3758493a073807375a1a47175317031))).map Grid.toRows)
private def box27686_21_gram1284_run0 : Option (Grid 12) := box27686_21_gram1284_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1284_run0_eq : (box27686_21_gram1283_left.bind (run row27686Orientation.signs 16 0xa09490a3a983a34198a0a940984084a7a3758493a073807375a1a47175317031)) = box27686_21_gram1284_run0 := by decide +kernel

private theorem box27686_21_gram1284_run : box27686_21_gram1283_left.bind (run row27686Orientation.signs 16 0xa09490a3a983a34198a0a940984084a7a3758493a073807375a1a47175317031) = box27686_21_gram1284_run0 :=
  box27686_21_gram1284_run0_eq

def box27686_21_gram1284 : Tree 12 := .close 16 0xa09490a3a983a34198a0a940984084a7a3758493a073807375a1a47175317031
private theorem box27686_21_gram1284_checked : box27686_21_gram1284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1283_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1284_run (by decide +kernel)

private def box27686_21_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1283_right.bind (run row27686Orientation.signs 21 0x93a898a3a9839873a9409840974087a390a3a983a3414031a940984084a7a0738073a471847143717031))).map Grid.toRows)
private def box27686_21_gram1285_run0 : Option (Grid 12) := box27686_21_gram1285_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1285_run0_eq : (box27686_21_gram1283_right.bind (run row27686Orientation.signs 21 0x93a898a3a9839873a9409840974087a390a3a983a3414031a940984084a7a0738073a471847143717031)) = box27686_21_gram1285_run0 := by decide +kernel

private theorem box27686_21_gram1285_run : box27686_21_gram1283_right.bind (run row27686Orientation.signs 21 0x93a898a3a9839873a9409840974087a390a3a983a3414031a940984084a7a0738073a471847143717031) = box27686_21_gram1285_run0 :=
  box27686_21_gram1285_run0_eq

def box27686_21_gram1285 : Tree 12 := .close 21 0x93a898a3a9839873a9409840974087a390a3a983a3414031a940984084a7a0738073a471847143717031
private theorem box27686_21_gram1285_checked : box27686_21_gram1285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1283_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1285_run (by decide +kernel)

def box27686_21_gram1283 : Tree 12 := .split 2 0x87a3a051 1 7 (-104969822908417) box27686_21_gram1284 box27686_21_gram1285
private theorem box27686_21_gram1283_checked : box27686_21_gram1283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1282_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1283_run box27686_21_gram1283_left_eq box27686_21_gram1283_right_eq box27686_21_gram1284_checked box27686_21_gram1285_checked

private def box27686_21_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1282_right.bind (run row27686Orientation.signs 32 0x819696a586a591a561a5a695a965a693a9838573956287328261632132a0a94086b996b898b661a596739573a62186217621632186b996b861a598739673a273827352732173a62186217621632192a032a0974086b961a596a375a392a390a381939873a2738273217396715371a6217621632132a0a940974091a561a5a273217376a2a62132a061a59573a2732173a62132a061a5a273927321734031a62132a043a761a5a67587a375a390a370a38793a983a2732173a07363725371a34132a0a9409840974084a787a375a38493a273a073807353714351a341403132a0984084a743a787a375a380a370a3a273a07354a1a471a051a34132a0))).map Grid.toRows)
private def box27686_21_gram1286_run0 : Option (Grid 12) := box27686_21_gram1286_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1286_run0_eq : (box27686_21_gram1282_right.bind (run row27686Orientation.signs 32 0x819696a586a591a561a5a695a965a693a9838573956287328261632132a0a94086b996b898b661a596739573a62186217621632186b996b861a598739673a273827352732173a62186217621632192a032a0974086b961a596a375a392a390a381939873a2738273217396715371a6217621632132a0a940974091a561a5a273217376a2a62132a061a59573a2732173a62132a061a5a273927321734031a62132a043a761a5a67587a375a390a370a38793a983a2732173a07363725371a34132a0a9409840974084a787a375a38493a273a073807353714351a341403132a0984084a743a787a375a380a370a3a273a07354a1a471a051a34132a0)) = box27686_21_gram1286_run0 := by decide +kernel

private def box27686_21_gram1286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1286_run0.bind (run row27686Orientation.signs 32 0x819696a586a591a561a5a695a965a693a9838573956287328261632132a0a94086b996b898b661a596739573a62186217621632186b996b861a598739673a273827352732173a62186217621632192a032a0974086b961a596a375a392a390a381939873a2738273217396715371a6217621632132a0a940974091a561a5a273217376a2a62132a061a59573a2732173a62132a061a5a273927321734031a62132a043a761a5a67587a375a390a370a38793a983a2732173a0736372))).map Grid.toRows)
private def box27686_21_gram1286_run32 : Option (Grid 12) := box27686_21_gram1286_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1286_run32_eq : (box27686_21_gram1286_run0.bind (run row27686Orientation.signs 32 0x819696a586a591a561a5a695a965a693a9838573956287328261632132a0a94086b996b898b661a596739573a62186217621632186b996b861a598739673a273827352732173a62186217621632192a032a0974086b961a596a375a392a390a381939873a2738273217396715371a6217621632132a0a940974091a561a5a273217376a2a62132a061a59573a2732173a62132a061a5a273927321734031a62132a043a761a5a67587a375a390a370a38793a983a2732173a0736372)) = box27686_21_gram1286_run32 := by decide +kernel

private def box27686_21_gram1286_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1286_run32.bind (run row27686Orientation.signs 32 0x819696a586a591a561a5a695a965a693a9838573956287328261632132a0a94086b996b898b661a596739573a62186217621632186b996b861a598739673a273827352732173a62186217621632192a032a0974086b961a596a375a392a390a381939873a2738273217396715371a6217621632132a0a940974091a5))).map Grid.toRows)
private def box27686_21_gram1286_run64 : Option (Grid 12) := box27686_21_gram1286_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1286_run64_eq : (box27686_21_gram1286_run32.bind (run row27686Orientation.signs 32 0x819696a586a591a561a5a695a965a693a9838573956287328261632132a0a94086b996b898b661a596739573a62186217621632186b996b861a598739673a273827352732173a62186217621632192a032a0974086b961a596a375a392a390a381939873a2738273217396715371a6217621632132a0a940974091a5)) = box27686_21_gram1286_run64 := by decide +kernel

private def box27686_21_gram1286_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1286_run64.bind (run row27686Orientation.signs 30 0x819696a586a591a561a5a695a965a693a9838573956287328261632132a0a94086b996b898b661a596739573a62186217621632186b996b861a59873))).map Grid.toRows)
private def box27686_21_gram1286_run96 : Option (Grid 12) := box27686_21_gram1286_run96Rows.map Grid.ofRows
private theorem box27686_21_gram1286_run96_eq : (box27686_21_gram1286_run64.bind (run row27686Orientation.signs 30 0x819696a586a591a561a5a695a965a693a9838573956287328261632132a0a94086b996b898b661a596739573a62186217621632186b996b861a59873)) = box27686_21_gram1286_run96 := by decide +kernel

private theorem box27686_21_gram1286_run : box27686_21_gram1282_right.bind (run row27686Orientation.signs 126 0x819696a586a591a561a5a695a965a693a9838573956287328261632132a0a94086b996b898b661a596739573a62186217621632186b996b861a598739673a273827352732173a62186217621632192a032a0974086b961a596a375a392a390a381939873a2738273217396715371a6217621632132a0a940974091a561a5a273217376a2a62132a061a59573a2732173a62132a061a5a273927321734031a62132a043a761a5a67587a375a390a370a38793a983a2732173a07363725371a34132a0a9409840974084a787a375a38493a273a073807353714351a341403132a0984084a743a787a375a380a370a3a273a07354a1a471a051a34132a0) = box27686_21_gram1286_run96 :=
  run_from_eq row27686Orientation.signs 32 94 0x819696a586a591a561a5a695a965a693a9838573956287328261632132a0a94086b996b898b661a596739573a62186217621632186b996b861a598739673a273827352732173a62186217621632192a032a0974086b961a596a375a392a390a381939873a2738273217396715371a6217621632132a0a940974091a561a5a273217376a2a62132a061a59573a2732173a62132a061a5a273927321734031a62132a043a761a5a67587a375a390a370a38793a983a2732173a07363725371a34132a0a9409840974084a787a375a38493a273a073807353714351a341403132a0984084a743a787a375a380a370a3a273a07354a1a471a051a34132a0 box27686_21_gram1286_run0_eq (run_from_eq row27686Orientation.signs 32 62 0x819696a586a591a561a5a695a965a693a9838573956287328261632132a0a94086b996b898b661a596739573a62186217621632186b996b861a598739673a273827352732173a62186217621632192a032a0974086b961a596a375a392a390a381939873a2738273217396715371a6217621632132a0a940974091a561a5a273217376a2a62132a061a59573a2732173a62132a061a5a273927321734031a62132a043a761a5a67587a375a390a370a38793a983a2732173a0736372 box27686_21_gram1286_run32_eq (run_from_eq row27686Orientation.signs 32 30 0x819696a586a591a561a5a695a965a693a9838573956287328261632132a0a94086b996b898b661a596739573a62186217621632186b996b861a598739673a273827352732173a62186217621632192a032a0974086b961a596a375a392a390a381939873a2738273217396715371a6217621632132a0a940974091a5 box27686_21_gram1286_run64_eq (box27686_21_gram1286_run96_eq)))

def box27686_21_gram1286 : Tree 12 := .close 126 0x819696a586a591a561a5a695a965a693a9838573956287328261632132a0a94086b996b898b661a596739573a62186217621632186b996b861a598739673a273827352732173a62186217621632192a032a0974086b961a596a375a392a390a381939873a2738273217396715371a6217621632132a0a940974091a561a5a273217376a2a62132a061a59573a2732173a62132a061a5a273927321734031a62132a043a761a5a67587a375a390a370a38793a983a2732173a07363725371a34132a0a9409840974084a787a375a38493a273a073807353714351a341403132a0984084a743a787a375a380a370a3a273a07354a1a471a051a34132a0
private theorem box27686_21_gram1286_checked : box27686_21_gram1286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1282_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1286_run (by decide +kernel)

def box27686_21_gram1282 : Tree 12 := .split 18 0xa27332a0a27332a0a27332a0a27332a0a27332a0a2739173a073a3414031327043717031 1 10 (150695091889019) box27686_21_gram1283 box27686_21_gram1286
private theorem box27686_21_gram1282_checked : box27686_21_gram1282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1281_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1282_run box27686_21_gram1282_left_eq box27686_21_gram1282_right_eq box27686_21_gram1283_checked box27686_21_gram1286_checked

private def box27686_21_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1281_right.bind (run row27686Orientation.signs 15 0xa2738073321087a3a073a341213032109173217363714371327175317031))).map Grid.toRows)
private def box27686_21_gram1287_run0 : Option (Grid 12) := box27686_21_gram1287_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1287_run0_eq : (box27686_21_gram1281_right.bind (run row27686Orientation.signs 15 0xa2738073321087a3a073a341213032109173217363714371327175317031)) = box27686_21_gram1287_run0 := by decide +kernel

private theorem box27686_21_gram1287_run : box27686_21_gram1281_right.bind (run row27686Orientation.signs 15 0xa2738073321087a3a073a341213032109173217363714371327175317031) = box27686_21_gram1287_run0 :=
  box27686_21_gram1287_run0_eq

private def box27686_21_gram1287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1287_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1287_left : Option (Grid 12) := box27686_21_gram1287_leftRows.map Grid.ofRows
private theorem box27686_21_gram1287_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1287_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1287_left := by decide +kernel

private def box27686_21_gram1287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1287_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1287_right : Option (Grid 12) := box27686_21_gram1287_rightRows.map Grid.ofRows
private theorem box27686_21_gram1287_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1287_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1287_right := by decide +kernel

private def box27686_21_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1287_left.bind (run row27686Orientation.signs 32 0xa963a653a3828261a6216321a94086b963a996b898b661a596a390a38193a9839873a6218621632182a0a490a940974086b991a561a5a37587a396a395a375a390a370a381938073a621632132a0a49091a561a5a9839873a2732173a62132a0a940974061a5a37587a395a3a27321735371a62132a0a490a9402130a37575a390a370a3a9839573a2736372615232a0a94097402130a2735273a073537198a032a075a390a3a983a273a451a3415431403132a0a9409840a375a27353714351a341403184a032a084a7a375849375a154a1a471a051))).map Grid.toRows)
private def box27686_21_gram1288_run0 : Option (Grid 12) := box27686_21_gram1288_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1288_run0_eq : (box27686_21_gram1287_left.bind (run row27686Orientation.signs 32 0xa963a653a3828261a6216321a94086b963a996b898b661a596a390a38193a9839873a6218621632182a0a490a940974086b991a561a5a37587a396a395a375a390a370a381938073a621632132a0a49091a561a5a9839873a2732173a62132a0a940974061a5a37587a395a3a27321735371a62132a0a490a9402130a37575a390a370a3a9839573a2736372615232a0a94097402130a2735273a073537198a032a075a390a3a983a273a451a3415431403132a0a9409840a375a27353714351a341403184a032a084a7a375849375a154a1a471a051)) = box27686_21_gram1288_run0 := by decide +kernel

private def box27686_21_gram1288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1288_run0.bind (run row27686Orientation.signs 32 0xa963a653a3828261a6216321a94086b963a996b898b661a596a390a38193a9839873a6218621632182a0a490a940974086b991a561a5a37587a396a395a375a390a370a381938073a621632132a0a49091a561a5a9839873a2732173a62132a0a940974061a5a37587a395a3a27321735371a62132a0a490a9402130a37575a390a370a3a9839573a2736372615232a0a94097402130))).map Grid.toRows)
private def box27686_21_gram1288_run32 : Option (Grid 12) := box27686_21_gram1288_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1288_run32_eq : (box27686_21_gram1288_run0.bind (run row27686Orientation.signs 32 0xa963a653a3828261a6216321a94086b963a996b898b661a596a390a38193a9839873a6218621632182a0a490a940974086b991a561a5a37587a396a395a375a390a370a381938073a621632132a0a49091a561a5a9839873a2732173a62132a0a940974061a5a37587a395a3a27321735371a62132a0a490a9402130a37575a390a370a3a9839573a2736372615232a0a94097402130)) = box27686_21_gram1288_run32 := by decide +kernel

private def box27686_21_gram1288_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1288_run32.bind (run row27686Orientation.signs 32 0xa963a653a3828261a6216321a94086b963a996b898b661a596a390a38193a9839873a6218621632182a0a490a940974086b991a561a5a37587a396a395a375a390a370a381938073a621632132a0a49091a561a5a983))).map Grid.toRows)
private def box27686_21_gram1288_run64 : Option (Grid 12) := box27686_21_gram1288_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1288_run64_eq : (box27686_21_gram1288_run32.bind (run row27686Orientation.signs 32 0xa963a653a3828261a6216321a94086b963a996b898b661a596a390a38193a9839873a6218621632182a0a490a940974086b991a561a5a37587a396a395a375a390a370a381938073a621632132a0a49091a561a5a983)) = box27686_21_gram1288_run64 := by decide +kernel

private def box27686_21_gram1288_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1288_run64.bind (run row27686Orientation.signs 11 0xa963a653a3828261a6216321a94086b963a996b898b6))).map Grid.toRows)
private def box27686_21_gram1288_run96 : Option (Grid 12) := box27686_21_gram1288_run96Rows.map Grid.ofRows
private theorem box27686_21_gram1288_run96_eq : (box27686_21_gram1288_run64.bind (run row27686Orientation.signs 11 0xa963a653a3828261a6216321a94086b963a996b898b6)) = box27686_21_gram1288_run96 := by decide +kernel

private theorem box27686_21_gram1288_run : box27686_21_gram1287_left.bind (run row27686Orientation.signs 107 0xa963a653a3828261a6216321a94086b963a996b898b661a596a390a38193a9839873a6218621632182a0a490a940974086b991a561a5a37587a396a395a375a390a370a381938073a621632132a0a49091a561a5a9839873a2732173a62132a0a940974061a5a37587a395a3a27321735371a62132a0a490a9402130a37575a390a370a3a9839573a2736372615232a0a94097402130a2735273a073537198a032a075a390a3a983a273a451a3415431403132a0a9409840a375a27353714351a341403184a032a084a7a375849375a154a1a471a051) = box27686_21_gram1288_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0xa963a653a3828261a6216321a94086b963a996b898b661a596a390a38193a9839873a6218621632182a0a490a940974086b991a561a5a37587a396a395a375a390a370a381938073a621632132a0a49091a561a5a9839873a2732173a62132a0a940974061a5a37587a395a3a27321735371a62132a0a490a9402130a37575a390a370a3a9839573a2736372615232a0a94097402130a2735273a073537198a032a075a390a3a983a273a451a3415431403132a0a9409840a375a27353714351a341403184a032a084a7a375849375a154a1a471a051 box27686_21_gram1288_run0_eq (run_from_eq row27686Orientation.signs 32 43 0xa963a653a3828261a6216321a94086b963a996b898b661a596a390a38193a9839873a6218621632182a0a490a940974086b991a561a5a37587a396a395a375a390a370a381938073a621632132a0a49091a561a5a9839873a2732173a62132a0a940974061a5a37587a395a3a27321735371a62132a0a490a9402130a37575a390a370a3a9839573a2736372615232a0a94097402130 box27686_21_gram1288_run32_eq (run_from_eq row27686Orientation.signs 32 11 0xa963a653a3828261a6216321a94086b963a996b898b661a596a390a38193a9839873a6218621632182a0a490a940974086b991a561a5a37587a396a395a375a390a370a381938073a621632132a0a49091a561a5a983 box27686_21_gram1288_run64_eq (box27686_21_gram1288_run96_eq)))

def box27686_21_gram1288 : Tree 12 := .close 107 0xa963a653a3828261a6216321a94086b963a996b898b661a596a390a38193a9839873a6218621632182a0a490a940974086b991a561a5a37587a396a395a375a390a370a381938073a621632132a0a49091a561a5a9839873a2732173a62132a0a940974061a5a37587a395a3a27321735371a62132a0a490a9402130a37575a390a370a3a9839573a2736372615232a0a94097402130a2735273a073537198a032a075a390a3a983a273a451a3415431403132a0a9409840a375a27353714351a341403184a032a084a7a375849375a154a1a471a051
private theorem box27686_21_gram1288_checked : box27686_21_gram1288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1287_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1288_run (by decide +kernel)

private def box27686_21_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1287_right.bind (run row27686Orientation.signs 4 0xa17575a1753171a5))).map Grid.toRows)
private def box27686_21_gram1289_run0 : Option (Grid 12) := box27686_21_gram1289_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1289_run0_eq : (box27686_21_gram1287_right.bind (run row27686Orientation.signs 4 0xa17575a1753171a5)) = box27686_21_gram1289_run0 := by decide +kernel

private theorem box27686_21_gram1289_run : box27686_21_gram1287_right.bind (run row27686Orientation.signs 4 0xa17575a1753171a5) = box27686_21_gram1289_run0 :=
  box27686_21_gram1289_run0_eq

def box27686_21_gram1289 : Tree 12 := .close 4 0xa17575a1753171a5
private theorem box27686_21_gram1289_checked : box27686_21_gram1289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1287_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1289_run (by decide +kernel)

def box27686_21_gram1287 : Tree 12 := .split 15 0xa2738073321087a3a073a341213032109173217363714371327175317031 1 10 (150695091889019) box27686_21_gram1288 box27686_21_gram1289
private theorem box27686_21_gram1287_checked : box27686_21_gram1287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1281_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1287_run box27686_21_gram1287_left_eq box27686_21_gram1287_right_eq box27686_21_gram1288_checked box27686_21_gram1289_checked

def box27686_21_gram1281 : Tree 12 := .split 2 0xa471a051 3 7 (53600824158824) box27686_21_gram1282 box27686_21_gram1287
private theorem box27686_21_gram1281_checked : box27686_21_gram1281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1273_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1281_run box27686_21_gram1281_left_eq box27686_21_gram1281_right_eq box27686_21_gram1282_checked box27686_21_gram1287_checked

def box27686_21_gram1273 : Tree 12 := .split 11 0x4351a94195415073a471547163713271973175317031 1 10 (139263774643868) box27686_21_gram1274 box27686_21_gram1281
theorem box27686_21_gram1273_checked : box27686_21_gram1273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1272_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1273_run box27686_21_gram1273_left_eq box27686_21_gram1273_right_eq box27686_21_gram1274_checked box27686_21_gram1281_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
