module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box14.Bounds

/-! # Gram checks for row 11138 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11138_14_gram24_run : box11138_14_gram0_right.bind (run row11138Orientation.signs 0 0x0) = box11138_14_gram0_right :=
  run_from_zero row11138Orientation.signs 0 box11138_14_gram0_right

private def box11138_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram0_right 0 0 3 4 (105567968823889) false).map Grid.toRows)
private def box11138_14_gram24_left : Option (Grid 12) := box11138_14_gram24_leftRows.map Grid.ofRows
private theorem box11138_14_gram24_left_eq : splitChild? row11138Orientation.signs box11138_14_gram0_right 0 0 3 4 (105567968823889) false = box11138_14_gram24_left := by decide +kernel

private def box11138_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram0_right 0 0 3 4 (105567968823889) true).map Grid.toRows)
private def box11138_14_gram24_right : Option (Grid 12) := box11138_14_gram24_rightRows.map Grid.ofRows
private theorem box11138_14_gram24_right_eq : splitChild? row11138Orientation.signs box11138_14_gram0_right 0 0 3 4 (105567968823889) true = box11138_14_gram24_right := by decide +kernel

private def box11138_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram24_left.bind (run row11138Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11138_14_gram25_run0 : Option (Grid 12) := box11138_14_gram25_run0Rows.map Grid.ofRows
private theorem box11138_14_gram25_run0_eq : (box11138_14_gram24_left.bind (run row11138Orientation.signs 1 0x3210)) = box11138_14_gram25_run0 := by decide +kernel

private theorem box11138_14_gram25_run : box11138_14_gram24_left.bind (run row11138Orientation.signs 1 0x3210) = box11138_14_gram25_run0 :=
  box11138_14_gram25_run0_eq

private def box11138_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram25_run0 0 0 4 7 (-92819141015413) false).map Grid.toRows)
private def box11138_14_gram25_left : Option (Grid 12) := box11138_14_gram25_leftRows.map Grid.ofRows
private theorem box11138_14_gram25_left_eq : splitChild? row11138Orientation.signs box11138_14_gram25_run0 0 0 4 7 (-92819141015413) false = box11138_14_gram25_left := by decide +kernel

private def box11138_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram25_run0 0 0 4 7 (-92819141015413) true).map Grid.toRows)
private def box11138_14_gram25_right : Option (Grid 12) := box11138_14_gram25_rightRows.map Grid.ofRows
private theorem box11138_14_gram25_right_eq : splitChild? row11138Orientation.signs box11138_14_gram25_run0 0 0 4 7 (-92819141015413) true = box11138_14_gram25_right := by decide +kernel

private theorem box11138_14_gram26_run : box11138_14_gram25_left.bind (run row11138Orientation.signs 0 0x0) = box11138_14_gram25_left :=
  run_from_zero row11138Orientation.signs 0 box11138_14_gram25_left

private def box11138_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram25_left 0 0 3 4 (67173165541299) false).map Grid.toRows)
private def box11138_14_gram26_left : Option (Grid 12) := box11138_14_gram26_leftRows.map Grid.ofRows
private theorem box11138_14_gram26_left_eq : splitChild? row11138Orientation.signs box11138_14_gram25_left 0 0 3 4 (67173165541299) false = box11138_14_gram26_left := by decide +kernel

private def box11138_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram25_left 0 0 3 4 (67173165541299) true).map Grid.toRows)
private def box11138_14_gram26_right : Option (Grid 12) := box11138_14_gram26_rightRows.map Grid.ofRows
private theorem box11138_14_gram26_right_eq : splitChild? row11138Orientation.signs box11138_14_gram25_left 0 0 3 4 (67173165541299) true = box11138_14_gram26_right := by decide +kernel

private def box11138_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram26_left.bind (run row11138Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11138_14_gram27_run0 : Option (Grid 12) := box11138_14_gram27_run0Rows.map Grid.ofRows
private theorem box11138_14_gram27_run0_eq : (box11138_14_gram26_left.bind (run row11138Orientation.signs 1 0x4031)) = box11138_14_gram27_run0 := by decide +kernel

private theorem box11138_14_gram27_run : box11138_14_gram26_left.bind (run row11138Orientation.signs 1 0x4031) = box11138_14_gram27_run0 :=
  box11138_14_gram27_run0_eq

private def box11138_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram27_run0 0 0 4 7 (-112237521136595) false).map Grid.toRows)
private def box11138_14_gram27_left : Option (Grid 12) := box11138_14_gram27_leftRows.map Grid.ofRows
private theorem box11138_14_gram27_left_eq : splitChild? row11138Orientation.signs box11138_14_gram27_run0 0 0 4 7 (-112237521136595) false = box11138_14_gram27_left := by decide +kernel

private def box11138_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram27_run0 0 0 4 7 (-112237521136595) true).map Grid.toRows)
private def box11138_14_gram27_right : Option (Grid 12) := box11138_14_gram27_rightRows.map Grid.ofRows
private theorem box11138_14_gram27_right_eq : splitChild? row11138Orientation.signs box11138_14_gram27_run0 0 0 4 7 (-112237521136595) true = box11138_14_gram27_right := by decide +kernel

private def box11138_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram27_left.bind (run row11138Orientation.signs 3 0xb4a9a964a674))).map Grid.toRows)
private def box11138_14_gram28_run0 : Option (Grid 12) := box11138_14_gram28_run0Rows.map Grid.ofRows
private theorem box11138_14_gram28_run0_eq : (box11138_14_gram27_left.bind (run row11138Orientation.signs 3 0xb4a9a964a674)) = box11138_14_gram28_run0 := by decide +kernel

private theorem box11138_14_gram28_run : box11138_14_gram27_left.bind (run row11138Orientation.signs 3 0xb4a9a964a674) = box11138_14_gram28_run0 :=
  box11138_14_gram28_run0_eq

private def box11138_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram28_run0 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11138_14_gram28_left : Option (Grid 12) := box11138_14_gram28_leftRows.map Grid.ofRows
private theorem box11138_14_gram28_left_eq : splitChild? row11138Orientation.signs box11138_14_gram28_run0 0 0 3 4 (47975763900004) false = box11138_14_gram28_left := by decide +kernel

private def box11138_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram28_run0 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11138_14_gram28_right : Option (Grid 12) := box11138_14_gram28_rightRows.map Grid.ofRows
private theorem box11138_14_gram28_right_eq : splitChild? row11138Orientation.signs box11138_14_gram28_run0 0 0 3 4 (47975763900004) true = box11138_14_gram28_right := by decide +kernel

private def box11138_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram28_left.bind (run row11138Orientation.signs 5 0x93646374324063a44031))).map Grid.toRows)
private def box11138_14_gram29_run0 : Option (Grid 12) := box11138_14_gram29_run0Rows.map Grid.ofRows
private theorem box11138_14_gram29_run0_eq : (box11138_14_gram28_left.bind (run row11138Orientation.signs 5 0x93646374324063a44031)) = box11138_14_gram29_run0 := by decide +kernel

private theorem box11138_14_gram29_run : box11138_14_gram28_left.bind (run row11138Orientation.signs 5 0x93646374324063a44031) = box11138_14_gram29_run0 :=
  box11138_14_gram29_run0_eq

private def box11138_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram29_run0 0 0 4 7 (-121946711197186) false).map Grid.toRows)
private def box11138_14_gram29_left : Option (Grid 12) := box11138_14_gram29_leftRows.map Grid.ofRows
private theorem box11138_14_gram29_left_eq : splitChild? row11138Orientation.signs box11138_14_gram29_run0 0 0 4 7 (-121946711197186) false = box11138_14_gram29_left := by decide +kernel

private def box11138_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram29_run0 0 0 4 7 (-121946711197186) true).map Grid.toRows)
private def box11138_14_gram29_right : Option (Grid 12) := box11138_14_gram29_rightRows.map Grid.ofRows
private theorem box11138_14_gram29_right_eq : splitChild? row11138Orientation.signs box11138_14_gram29_run0 0 0 4 7 (-121946711197186) true = box11138_14_gram29_right := by decide +kernel

private def box11138_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram29_left.bind (run row11138Orientation.signs 32 0x32a553b4b38454a3b493a24393725342321053b9b384726495a354a392a372a3b493a24353622130321032a9a39753a6a296b384a96484738463213032a9a397a29665a463a46394a67493749764))).map Grid.toRows)
private def box11138_14_gram30_run0 : Option (Grid 12) := box11138_14_gram30_run0Rows.map Grid.ofRows
private theorem box11138_14_gram30_run0_eq : (box11138_14_gram29_left.bind (run row11138Orientation.signs 32 0x32a553b4b38454a3b493a24393725342321053b9b384726495a354a392a372a3b493a24353622130321032a9a39753a6a296b384a96484738463213032a9a397a29665a463a46394a67493749764)) = box11138_14_gram30_run0 := by decide +kernel

private def box11138_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram30_run0.bind (run row11138Orientation.signs 7 0x32a553b4b38454a3b493a2439372))).map Grid.toRows)
private def box11138_14_gram30_run32 : Option (Grid 12) := box11138_14_gram30_run32Rows.map Grid.ofRows
private theorem box11138_14_gram30_run32_eq : (box11138_14_gram30_run0.bind (run row11138Orientation.signs 7 0x32a553b4b38454a3b493a2439372)) = box11138_14_gram30_run32 := by decide +kernel

private theorem box11138_14_gram30_run : box11138_14_gram29_left.bind (run row11138Orientation.signs 39 0x32a553b4b38454a3b493a24393725342321053b9b384726495a354a392a372a3b493a24353622130321032a9a39753a6a296b384a96484738463213032a9a397a29665a463a46394a67493749764) = box11138_14_gram30_run32 :=
  run_from_eq row11138Orientation.signs 32 7 0x32a553b4b38454a3b493a24393725342321053b9b384726495a354a392a372a3b493a24353622130321032a9a39753a6a296b384a96484738463213032a9a397a29665a463a46394a67493749764 box11138_14_gram30_run0_eq (box11138_14_gram30_run32_eq)

def box11138_14_gram30 : Tree 12 := .close 39 0x32a553b4b38454a3b493a24393725342321053b9b384726495a354a392a372a3b493a24353622130321032a9a39753a6a296b384a96484738463213032a9a397a29665a463a46394a67493749764
private theorem box11138_14_gram30_checked : box11138_14_gram30.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box11138_14_gram30_run (by decide +kernel)

private def box11138_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram29_right.bind (run row11138Orientation.signs 8 0x31203274724372612130327663747264))).map Grid.toRows)
private def box11138_14_gram31_run0 : Option (Grid 12) := box11138_14_gram31_run0Rows.map Grid.ofRows
private theorem box11138_14_gram31_run0_eq : (box11138_14_gram29_right.bind (run row11138Orientation.signs 8 0x31203274724372612130327663747264)) = box11138_14_gram31_run0 := by decide +kernel

private theorem box11138_14_gram31_run : box11138_14_gram29_right.bind (run row11138Orientation.signs 8 0x31203274724372612130327663747264) = box11138_14_gram31_run0 :=
  box11138_14_gram31_run0_eq

def box11138_14_gram31 : Tree 12 := .close 8 0x31203274724372612130327663747264
private theorem box11138_14_gram31_checked : box11138_14_gram31.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box11138_14_gram31_run (by decide +kernel)

def box11138_14_gram29 : Tree 12 := .split 5 0x93646374324063a44031 4 7 (-121946711197186) box11138_14_gram30 box11138_14_gram31
private theorem box11138_14_gram29_checked : box11138_14_gram29.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box11138_14_gram29_run box11138_14_gram29_left_eq box11138_14_gram29_right_eq box11138_14_gram30_checked box11138_14_gram31_checked

private def box11138_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram28_right.bind (run row11138Orientation.signs 8 0x726463423240427672a33240a0434031))).map Grid.toRows)
private def box11138_14_gram32_run0 : Option (Grid 12) := box11138_14_gram32_run0Rows.map Grid.ofRows
private theorem box11138_14_gram32_run0_eq : (box11138_14_gram28_right.bind (run row11138Orientation.signs 8 0x726463423240427672a33240a0434031)) = box11138_14_gram32_run0 := by decide +kernel

private theorem box11138_14_gram32_run : box11138_14_gram28_right.bind (run row11138Orientation.signs 8 0x726463423240427672a33240a0434031) = box11138_14_gram32_run0 :=
  box11138_14_gram32_run0_eq

private def box11138_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram32_run0 0 0 4 7 (-121946711197186) false).map Grid.toRows)
private def box11138_14_gram32_left : Option (Grid 12) := box11138_14_gram32_leftRows.map Grid.ofRows
private theorem box11138_14_gram32_left_eq : splitChild? row11138Orientation.signs box11138_14_gram32_run0 0 0 4 7 (-121946711197186) false = box11138_14_gram32_left := by decide +kernel

private def box11138_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram32_run0 0 0 4 7 (-121946711197186) true).map Grid.toRows)
private def box11138_14_gram32_right : Option (Grid 12) := box11138_14_gram32_rightRows.map Grid.ofRows
private theorem box11138_14_gram32_right_eq : splitChild? row11138Orientation.signs box11138_14_gram32_run0 0 0 4 7 (-121946711197186) true = box11138_14_gram32_right := by decide +kernel

private def box11138_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram32_left.bind (run row11138Orientation.signs 32 0x42b8b497b493b783b342324093b8b39898a74286b493b243a872b34293408240b39898a786a74286a8647264b493b243a87284629062b342934082403240b39898a786a74286a86492647264b4938273a863b24384629062b3426342934082403240b39898a786a742869074a864926472647083a863b2438243804384629062b3426342934082403240b3989286428660a48473b243824390438043a042934084b9b4a9b39898a786a784a793a7a296a9648273a863906263a460a4a6749374927497647264))).map Grid.toRows)
private def box11138_14_gram33_run0 : Option (Grid 12) := box11138_14_gram33_run0Rows.map Grid.ofRows
private theorem box11138_14_gram33_run0_eq : (box11138_14_gram32_left.bind (run row11138Orientation.signs 32 0x42b8b497b493b783b342324093b8b39898a74286b493b243a872b34293408240b39898a786a74286a8647264b493b243a87284629062b342934082403240b39898a786a74286a86492647264b4938273a863b24384629062b3426342934082403240b39898a786a742869074a864926472647083a863b2438243804384629062b3426342934082403240b3989286428660a48473b243824390438043a042934084b9b4a9b39898a786a784a793a7a296a9648273a863906263a460a4a6749374927497647264)) = box11138_14_gram33_run0 := by decide +kernel

private def box11138_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram33_run0.bind (run row11138Orientation.signs 32 0x42b8b497b493b783b342324093b8b39898a74286b493b243a872b34293408240b39898a786a74286a8647264b493b243a87284629062b342934082403240b39898a786a74286a86492647264b4938273a863b24384629062b3426342934082403240b39898a786a742869074a864926472647083a863b2438243804384629062b34263429340))).map Grid.toRows)
private def box11138_14_gram33_run32 : Option (Grid 12) := box11138_14_gram33_run32Rows.map Grid.ofRows
private theorem box11138_14_gram33_run32_eq : (box11138_14_gram33_run0.bind (run row11138Orientation.signs 32 0x42b8b497b493b783b342324093b8b39898a74286b493b243a872b34293408240b39898a786a74286a8647264b493b243a87284629062b342934082403240b39898a786a74286a86492647264b4938273a863b24384629062b3426342934082403240b39898a786a742869074a864926472647083a863b2438243804384629062b34263429340)) = box11138_14_gram33_run32 := by decide +kernel

private def box11138_14_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram33_run32.bind (run row11138Orientation.signs 32 0x42b8b497b493b783b342324093b8b39898a74286b493b243a872b34293408240b39898a786a74286a8647264b493b243a87284629062b342934082403240b39898a786a74286))).map Grid.toRows)
private def box11138_14_gram33_run64 : Option (Grid 12) := box11138_14_gram33_run64Rows.map Grid.ofRows
private theorem box11138_14_gram33_run64_eq : (box11138_14_gram33_run32.bind (run row11138Orientation.signs 32 0x42b8b497b493b783b342324093b8b39898a74286b493b243a872b34293408240b39898a786a74286a8647264b493b243a87284629062b342934082403240b39898a786a74286)) = box11138_14_gram33_run64 := by decide +kernel

private def box11138_14_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram33_run64.bind (run row11138Orientation.signs 3 0x42b8b497b493))).map Grid.toRows)
private def box11138_14_gram33_run96 : Option (Grid 12) := box11138_14_gram33_run96Rows.map Grid.ofRows
private theorem box11138_14_gram33_run96_eq : (box11138_14_gram33_run64.bind (run row11138Orientation.signs 3 0x42b8b497b493)) = box11138_14_gram33_run96 := by decide +kernel

private theorem box11138_14_gram33_run : box11138_14_gram32_left.bind (run row11138Orientation.signs 99 0x42b8b497b493b783b342324093b8b39898a74286b493b243a872b34293408240b39898a786a74286a8647264b493b243a87284629062b342934082403240b39898a786a74286a86492647264b4938273a863b24384629062b3426342934082403240b39898a786a742869074a864926472647083a863b2438243804384629062b3426342934082403240b3989286428660a48473b243824390438043a042934084b9b4a9b39898a786a784a793a7a296a9648273a863906263a460a4a6749374927497647264) = box11138_14_gram33_run96 :=
  run_from_eq row11138Orientation.signs 32 67 0x42b8b497b493b783b342324093b8b39898a74286b493b243a872b34293408240b39898a786a74286a8647264b493b243a87284629062b342934082403240b39898a786a74286a86492647264b4938273a863b24384629062b3426342934082403240b39898a786a742869074a864926472647083a863b2438243804384629062b3426342934082403240b3989286428660a48473b243824390438043a042934084b9b4a9b39898a786a784a793a7a296a9648273a863906263a460a4a6749374927497647264 box11138_14_gram33_run0_eq (run_from_eq row11138Orientation.signs 32 35 0x42b8b497b493b783b342324093b8b39898a74286b493b243a872b34293408240b39898a786a74286a8647264b493b243a87284629062b342934082403240b39898a786a74286a86492647264b4938273a863b24384629062b3426342934082403240b39898a786a742869074a864926472647083a863b2438243804384629062b34263429340 box11138_14_gram33_run32_eq (run_from_eq row11138Orientation.signs 32 3 0x42b8b497b493b783b342324093b8b39898a74286b493b243a872b34293408240b39898a786a74286a8647264b493b243a87284629062b342934082403240b39898a786a74286 box11138_14_gram33_run64_eq (box11138_14_gram33_run96_eq)))

def box11138_14_gram33 : Tree 12 := .close 99 0x42b8b497b493b783b342324093b8b39898a74286b493b243a872b34293408240b39898a786a74286a8647264b493b243a87284629062b342934082403240b39898a786a74286a86492647264b4938273a863b24384629062b3426342934082403240b39898a786a742869074a864926472647083a863b2438243804384629062b3426342934082403240b3989286428660a48473b243824390438043a042934084b9b4a9b39898a786a784a793a7a296a9648273a863906263a460a4a6749374927497647264
private theorem box11138_14_gram33_checked : box11138_14_gram33.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box11138_14_gram33_run (by decide +kernel)

private def box11138_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram32_right.bind (run row11138Orientation.signs 4 0x327663a4a6747243))).map Grid.toRows)
private def box11138_14_gram34_run0 : Option (Grid 12) := box11138_14_gram34_run0Rows.map Grid.ofRows
private theorem box11138_14_gram34_run0_eq : (box11138_14_gram32_right.bind (run row11138Orientation.signs 4 0x327663a4a6747243)) = box11138_14_gram34_run0 := by decide +kernel

private theorem box11138_14_gram34_run : box11138_14_gram32_right.bind (run row11138Orientation.signs 4 0x327663a4a6747243) = box11138_14_gram34_run0 :=
  box11138_14_gram34_run0_eq

def box11138_14_gram34 : Tree 12 := .close 4 0x327663a4a6747243
private theorem box11138_14_gram34_checked : box11138_14_gram34.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box11138_14_gram34_run (by decide +kernel)

def box11138_14_gram32 : Tree 12 := .split 8 0x726463423240427672a33240a0434031 4 7 (-121946711197186) box11138_14_gram33 box11138_14_gram34
private theorem box11138_14_gram32_checked : box11138_14_gram32.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box11138_14_gram32_run box11138_14_gram32_left_eq box11138_14_gram32_right_eq box11138_14_gram33_checked box11138_14_gram34_checked

def box11138_14_gram28 : Tree 12 := .split 3 0xb4a9a964a674 3 4 (47975763900004) box11138_14_gram29 box11138_14_gram32
private theorem box11138_14_gram28_checked : box11138_14_gram28.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box11138_14_gram28_run box11138_14_gram28_left_eq box11138_14_gram28_right_eq box11138_14_gram29_checked box11138_14_gram32_checked

private def box11138_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram27_right.bind (run row11138Orientation.signs 10 0x72642140427672a4427672a4427672a4427672a4))).map Grid.toRows)
private def box11138_14_gram35_run0 : Option (Grid 12) := box11138_14_gram35_run0Rows.map Grid.ofRows
private theorem box11138_14_gram35_run0_eq : (box11138_14_gram27_right.bind (run row11138Orientation.signs 10 0x72642140427672a4427672a4427672a4427672a4)) = box11138_14_gram35_run0 := by decide +kernel

private theorem box11138_14_gram35_run : box11138_14_gram27_right.bind (run row11138Orientation.signs 10 0x72642140427672a4427672a4427672a4427672a4) = box11138_14_gram35_run0 :=
  box11138_14_gram35_run0_eq

private def box11138_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram35_run0 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11138_14_gram35_left : Option (Grid 12) := box11138_14_gram35_leftRows.map Grid.ofRows
private theorem box11138_14_gram35_left_eq : splitChild? row11138Orientation.signs box11138_14_gram35_run0 0 0 3 4 (47975763900004) false = box11138_14_gram35_left := by decide +kernel

private def box11138_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram35_run0 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11138_14_gram35_right : Option (Grid 12) := box11138_14_gram35_rightRows.map Grid.ofRows
private theorem box11138_14_gram35_right_eq : splitChild? row11138Orientation.signs box11138_14_gram35_run0 0 0 3 4 (47975763900004) true = box11138_14_gram35_right := by decide +kernel

private def box11138_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram35_left.bind (run row11138Orientation.signs 3 0x427372433210))).map Grid.toRows)
private def box11138_14_gram36_run0 : Option (Grid 12) := box11138_14_gram36_run0Rows.map Grid.ofRows
private theorem box11138_14_gram36_run0_eq : (box11138_14_gram35_left.bind (run row11138Orientation.signs 3 0x427372433210)) = box11138_14_gram36_run0 := by decide +kernel

private theorem box11138_14_gram36_run : box11138_14_gram35_left.bind (run row11138Orientation.signs 3 0x427372433210) = box11138_14_gram36_run0 :=
  box11138_14_gram36_run0_eq

def box11138_14_gram36 : Tree 12 := .close 3 0x427372433210
private theorem box11138_14_gram36_checked : box11138_14_gram36.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box11138_14_gram36_run (by decide +kernel)

private def box11138_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram35_right.bind (run row11138Orientation.signs 6 0x40a3a0734073704370424031))).map Grid.toRows)
private def box11138_14_gram37_run0 : Option (Grid 12) := box11138_14_gram37_run0Rows.map Grid.ofRows
private theorem box11138_14_gram37_run0_eq : (box11138_14_gram35_right.bind (run row11138Orientation.signs 6 0x40a3a0734073704370424031)) = box11138_14_gram37_run0 := by decide +kernel

private theorem box11138_14_gram37_run : box11138_14_gram35_right.bind (run row11138Orientation.signs 6 0x40a3a0734073704370424031) = box11138_14_gram37_run0 :=
  box11138_14_gram37_run0_eq

def box11138_14_gram37 : Tree 12 := .close 6 0x40a3a0734073704370424031
private theorem box11138_14_gram37_checked : box11138_14_gram37.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box11138_14_gram37_run (by decide +kernel)

def box11138_14_gram35 : Tree 12 := .split 10 0x72642140427672a4427672a4427672a4427672a4 3 4 (47975763900004) box11138_14_gram36 box11138_14_gram37
private theorem box11138_14_gram35_checked : box11138_14_gram35.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box11138_14_gram35_run box11138_14_gram35_left_eq box11138_14_gram35_right_eq box11138_14_gram36_checked box11138_14_gram37_checked

def box11138_14_gram27 : Tree 12 := .split 1 0x4031 4 7 (-112237521136595) box11138_14_gram28 box11138_14_gram35
private theorem box11138_14_gram27_checked : box11138_14_gram27.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box11138_14_gram27_run box11138_14_gram27_left_eq box11138_14_gram27_right_eq box11138_14_gram28_checked box11138_14_gram35_checked

private def box11138_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram26_right.bind (run row11138Orientation.signs 3 0x634232404031))).map Grid.toRows)
private def box11138_14_gram38_run0 : Option (Grid 12) := box11138_14_gram38_run0Rows.map Grid.ofRows
private theorem box11138_14_gram38_run0_eq : (box11138_14_gram26_right.bind (run row11138Orientation.signs 3 0x634232404031)) = box11138_14_gram38_run0 := by decide +kernel

private theorem box11138_14_gram38_run : box11138_14_gram26_right.bind (run row11138Orientation.signs 3 0x634232404031) = box11138_14_gram38_run0 :=
  box11138_14_gram38_run0_eq

private def box11138_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram38_run0 0 0 4 7 (-112237521136595) false).map Grid.toRows)
private def box11138_14_gram38_left : Option (Grid 12) := box11138_14_gram38_leftRows.map Grid.ofRows
private theorem box11138_14_gram38_left_eq : splitChild? row11138Orientation.signs box11138_14_gram38_run0 0 0 4 7 (-112237521136595) false = box11138_14_gram38_left := by decide +kernel

private def box11138_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram38_run0 0 0 4 7 (-112237521136595) true).map Grid.toRows)
private def box11138_14_gram38_right : Option (Grid 12) := box11138_14_gram38_rightRows.map Grid.ofRows
private theorem box11138_14_gram38_right_eq : splitChild? row11138Orientation.signs box11138_14_gram38_run0 0 0 4 7 (-112237521136595) true = box11138_14_gram38_right := by decide +kernel

private def box11138_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram38_left.bind (run row11138Orientation.signs 8 0xb4a986a793a7a964a863a67493749764))).map Grid.toRows)
private def box11138_14_gram39_run0 : Option (Grid 12) := box11138_14_gram39_run0Rows.map Grid.ofRows
private theorem box11138_14_gram39_run0_eq : (box11138_14_gram38_left.bind (run row11138Orientation.signs 8 0xb4a986a793a7a964a863a67493749764)) = box11138_14_gram39_run0 := by decide +kernel

private theorem box11138_14_gram39_run : box11138_14_gram38_left.bind (run row11138Orientation.signs 8 0xb4a986a793a7a964a863a67493749764) = box11138_14_gram39_run0 :=
  box11138_14_gram39_run0_eq

private def box11138_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram39_run0 0 0 3 4 (86370567182594) false).map Grid.toRows)
private def box11138_14_gram39_left : Option (Grid 12) := box11138_14_gram39_leftRows.map Grid.ofRows
private theorem box11138_14_gram39_left_eq : splitChild? row11138Orientation.signs box11138_14_gram39_run0 0 0 3 4 (86370567182594) false = box11138_14_gram39_left := by decide +kernel

private def box11138_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram39_run0 0 0 3 4 (86370567182594) true).map Grid.toRows)
private def box11138_14_gram39_right : Option (Grid 12) := box11138_14_gram39_rightRows.map Grid.ofRows
private theorem box11138_14_gram39_right_eq : splitChild? row11138Orientation.signs box11138_14_gram39_run0 0 0 3 4 (86370567182594) true = box11138_14_gram39_right := by decide +kernel

private def box11138_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram39_left.bind (run row11138Orientation.signs 32 0xb394b38484b3b4838462b34293b8b497b7838273b342b490b493b043b062b052b342b697b493b24350429340b398427672a3b4939062934084b9b39898a7a863924390439062506263423240427660a472a39243a04340313240))).map Grid.toRows)
private def box11138_14_gram40_run0 : Option (Grid 12) := box11138_14_gram40_run0Rows.map Grid.ofRows
private theorem box11138_14_gram40_run0_eq : (box11138_14_gram39_left.bind (run row11138Orientation.signs 32 0xb394b38484b3b4838462b34293b8b497b7838273b342b490b493b043b062b052b342b697b493b24350429340b398427672a3b4939062934084b9b39898a7a863924390439062506263423240427660a472a39243a04340313240)) = box11138_14_gram40_run0 := by decide +kernel

private def box11138_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram40_run0.bind (run row11138Orientation.signs 13 0xb394b38484b3b4838462b34293b8b497b7838273b342b490b493))).map Grid.toRows)
private def box11138_14_gram40_run32 : Option (Grid 12) := box11138_14_gram40_run32Rows.map Grid.ofRows
private theorem box11138_14_gram40_run32_eq : (box11138_14_gram40_run0.bind (run row11138Orientation.signs 13 0xb394b38484b3b4838462b34293b8b497b7838273b342b490b493)) = box11138_14_gram40_run32 := by decide +kernel

private theorem box11138_14_gram40_run : box11138_14_gram39_left.bind (run row11138Orientation.signs 45 0xb394b38484b3b4838462b34293b8b497b7838273b342b490b493b043b062b052b342b697b493b24350429340b398427672a3b4939062934084b9b39898a7a863924390439062506263423240427660a472a39243a04340313240) = box11138_14_gram40_run32 :=
  run_from_eq row11138Orientation.signs 32 13 0xb394b38484b3b4838462b34293b8b497b7838273b342b490b493b043b062b052b342b697b493b24350429340b398427672a3b4939062934084b9b39898a7a863924390439062506263423240427660a472a39243a04340313240 box11138_14_gram40_run0_eq (box11138_14_gram40_run32_eq)

def box11138_14_gram40 : Tree 12 := .close 45 0xb394b38484b3b4838462b34293b8b497b7838273b342b490b493b043b062b052b342b697b493b24350429340b398427672a3b4939062934084b9b39898a7a863924390439062506263423240427660a472a39243a04340313240
private theorem box11138_14_gram40_checked : box11138_14_gram40.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box11138_14_gram40_run (by decide +kernel)

private def box11138_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram39_right.bind (run row11138Orientation.signs 32 0x40b8b497b783b342b042b497b493b783b243b052b342504293403240427672a3b493b243904390625062324084b9b39898a760a49374a86484739243a0434031))).map Grid.toRows)
private def box11138_14_gram41_run0 : Option (Grid 12) := box11138_14_gram41_run0Rows.map Grid.ofRows
private theorem box11138_14_gram41_run0_eq : (box11138_14_gram39_right.bind (run row11138Orientation.signs 32 0x40b8b497b783b342b042b497b493b783b243b052b342504293403240427672a3b493b243904390625062324084b9b39898a760a49374a86484739243a0434031)) = box11138_14_gram41_run0 := by decide +kernel

private theorem box11138_14_gram41_run : box11138_14_gram39_right.bind (run row11138Orientation.signs 32 0x40b8b497b783b342b042b497b493b783b243b052b342504293403240427672a3b493b243904390625062324084b9b39898a760a49374a86484739243a0434031) = box11138_14_gram41_run0 :=
  box11138_14_gram41_run0_eq

def box11138_14_gram41 : Tree 12 := .close 32 0x40b8b497b783b342b042b497b493b783b243b052b342504293403240427672a3b493b243904390625062324084b9b39898a760a49374a86484739243a0434031
private theorem box11138_14_gram41_checked : box11138_14_gram41.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box11138_14_gram41_run (by decide +kernel)

def box11138_14_gram39 : Tree 12 := .split 8 0xb4a986a793a7a964a863a67493749764 3 4 (86370567182594) box11138_14_gram40 box11138_14_gram41
private theorem box11138_14_gram39_checked : box11138_14_gram39.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box11138_14_gram39_run box11138_14_gram39_left_eq box11138_14_gram39_right_eq box11138_14_gram40_checked box11138_14_gram41_checked

private def box11138_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram38_right.bind (run row11138Orientation.signs 16 0x427672a4a26493a2427672a4a264427672a4427672a49362a6749274a1749764))).map Grid.toRows)
private def box11138_14_gram42_run0 : Option (Grid 12) := box11138_14_gram42_run0Rows.map Grid.ofRows
private theorem box11138_14_gram42_run0_eq : (box11138_14_gram38_right.bind (run row11138Orientation.signs 16 0x427672a4a26493a2427672a4a264427672a4427672a49362a6749274a1749764)) = box11138_14_gram42_run0 := by decide +kernel

private theorem box11138_14_gram42_run : box11138_14_gram38_right.bind (run row11138Orientation.signs 16 0x427672a4a26493a2427672a4a264427672a4427672a49362a6749274a1749764) = box11138_14_gram42_run0 :=
  box11138_14_gram42_run0_eq

private def box11138_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram42_run0 0 0 3 4 (86370567182594) false).map Grid.toRows)
private def box11138_14_gram42_left : Option (Grid 12) := box11138_14_gram42_leftRows.map Grid.ofRows
private theorem box11138_14_gram42_left_eq : splitChild? row11138Orientation.signs box11138_14_gram42_run0 0 0 3 4 (86370567182594) false = box11138_14_gram42_left := by decide +kernel

private def box11138_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram42_run0 0 0 3 4 (86370567182594) true).map Grid.toRows)
private def box11138_14_gram42_right : Option (Grid 12) := box11138_14_gram42_rightRows.map Grid.ofRows
private theorem box11138_14_gram42_right_eq : splitChild? row11138Orientation.signs box11138_14_gram42_run0 0 0 3 4 (86370567182594) true = box11138_14_gram42_right := by decide +kernel

private def box11138_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram42_left.bind (run row11138Orientation.signs 32 0x427672a4843284a7427672a460a48273a8729062a04293418240324084a7427672a460a492749174a2649164a872427672a461a472648273a043a132403132402140))).map Grid.toRows)
private def box11138_14_gram43_run0 : Option (Grid 12) := box11138_14_gram43_run0Rows.map Grid.ofRows
private theorem box11138_14_gram43_run0_eq : (box11138_14_gram42_left.bind (run row11138Orientation.signs 32 0x427672a4843284a7427672a460a48273a8729062a04293418240324084a7427672a460a492749174a2649164a872427672a461a472648273a043a132403132402140)) = box11138_14_gram43_run0 := by decide +kernel

private def box11138_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram43_run0.bind (run row11138Orientation.signs 1 0x4276))).map Grid.toRows)
private def box11138_14_gram43_run32 : Option (Grid 12) := box11138_14_gram43_run32Rows.map Grid.ofRows
private theorem box11138_14_gram43_run32_eq : (box11138_14_gram43_run0.bind (run row11138Orientation.signs 1 0x4276)) = box11138_14_gram43_run32 := by decide +kernel

private theorem box11138_14_gram43_run : box11138_14_gram42_left.bind (run row11138Orientation.signs 33 0x427672a4843284a7427672a460a48273a8729062a04293418240324084a7427672a460a492749174a2649164a872427672a461a472648273a043a132403132402140) = box11138_14_gram43_run32 :=
  run_from_eq row11138Orientation.signs 32 1 0x427672a4843284a7427672a460a48273a8729062a04293418240324084a7427672a460a492749174a2649164a872427672a461a472648273a043a132403132402140 box11138_14_gram43_run0_eq (box11138_14_gram43_run32_eq)

private def box11138_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram43_run32 0 0 4 7 (-102528331076004) false).map Grid.toRows)
private def box11138_14_gram43_left : Option (Grid 12) := box11138_14_gram43_leftRows.map Grid.ofRows
private theorem box11138_14_gram43_left_eq : splitChild? row11138Orientation.signs box11138_14_gram43_run32 0 0 4 7 (-102528331076004) false = box11138_14_gram43_left := by decide +kernel

private def box11138_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram43_run32 0 0 4 7 (-102528331076004) true).map Grid.toRows)
private def box11138_14_gram43_right : Option (Grid 12) := box11138_14_gram43_rightRows.map Grid.ofRows
private theorem box11138_14_gram43_right_eq : splitChild? row11138Orientation.signs box11138_14_gram43_run32 0 0 4 7 (-102528331076004) true = box11138_14_gram43_right := by decide +kernel

private def box11138_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram43_left.bind (run row11138Orientation.signs 32 0xb432b480b340324042b8b39898a7b49782b593a4b493b783b083b2438043a872a372b052b342843285409340824084b9b39898a793a75086a964a264b4938273b2437243804365a254a2a8729062506293419340824084b9b4a9b39898a786a760a4a974a67491749074976472649062a8409340))).map Grid.toRows)
private def box11138_14_gram44_run0 : Option (Grid 12) := box11138_14_gram44_run0Rows.map Grid.ofRows
private theorem box11138_14_gram44_run0_eq : (box11138_14_gram43_left.bind (run row11138Orientation.signs 32 0xb432b480b340324042b8b39898a7b49782b593a4b493b783b083b2438043a872a372b052b342843285409340824084b9b39898a793a75086a964a264b4938273b2437243804365a254a2a8729062506293419340824084b9b4a9b39898a786a760a4a974a67491749074976472649062a8409340)) = box11138_14_gram44_run0 := by decide +kernel

private def box11138_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram44_run0.bind (run row11138Orientation.signs 26 0xb432b480b340324042b8b39898a7b49782b593a4b493b783b083b2438043a872a372b052b342843285409340824084b9b39898a7))).map Grid.toRows)
private def box11138_14_gram44_run32 : Option (Grid 12) := box11138_14_gram44_run32Rows.map Grid.ofRows
private theorem box11138_14_gram44_run32_eq : (box11138_14_gram44_run0.bind (run row11138Orientation.signs 26 0xb432b480b340324042b8b39898a7b49782b593a4b493b783b083b2438043a872a372b052b342843285409340824084b9b39898a7)) = box11138_14_gram44_run32 := by decide +kernel

private theorem box11138_14_gram44_run : box11138_14_gram43_left.bind (run row11138Orientation.signs 58 0xb432b480b340324042b8b39898a7b49782b593a4b493b783b083b2438043a872a372b052b342843285409340824084b9b39898a793a75086a964a264b4938273b2437243804365a254a2a8729062506293419340824084b9b4a9b39898a786a760a4a974a67491749074976472649062a8409340) = box11138_14_gram44_run32 :=
  run_from_eq row11138Orientation.signs 32 26 0xb432b480b340324042b8b39898a7b49782b593a4b493b783b083b2438043a872a372b052b342843285409340824084b9b39898a793a75086a964a264b4938273b2437243804365a254a2a8729062506293419340824084b9b4a9b39898a786a760a4a974a67491749074976472649062a8409340 box11138_14_gram44_run0_eq (box11138_14_gram44_run32_eq)

def box11138_14_gram44 : Tree 12 := .close 58 0xb432b480b340324042b8b39898a7b49782b593a4b493b783b083b2438043a872a372b052b342843285409340824084b9b39898a793a75086a964a264b4938273b2437243804365a254a2a8729062506293419340824084b9b4a9b39898a786a760a4a974a67491749074976472649062a8409340
private theorem box11138_14_gram44_checked : box11138_14_gram44.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box11138_14_gram44_run (by decide +kernel)

private def box11138_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram43_right.bind (run row11138Orientation.signs 5 0x40838473807370437042))).map Grid.toRows)
private def box11138_14_gram45_run0 : Option (Grid 12) := box11138_14_gram45_run0Rows.map Grid.ofRows
private theorem box11138_14_gram45_run0_eq : (box11138_14_gram43_right.bind (run row11138Orientation.signs 5 0x40838473807370437042)) = box11138_14_gram45_run0 := by decide +kernel

private theorem box11138_14_gram45_run : box11138_14_gram43_right.bind (run row11138Orientation.signs 5 0x40838473807370437042) = box11138_14_gram45_run0 :=
  box11138_14_gram45_run0_eq

def box11138_14_gram45 : Tree 12 := .close 5 0x40838473807370437042
private theorem box11138_14_gram45_checked : box11138_14_gram45.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box11138_14_gram45_run (by decide +kernel)

def box11138_14_gram43 : Tree 12 := .split 33 0x427672a4843284a7427672a460a48273a8729062a04293418240324084a7427672a460a492749174a2649164a872427672a461a472648273a043a132403132402140 4 7 (-102528331076004) box11138_14_gram44 box11138_14_gram45
private theorem box11138_14_gram43_checked : box11138_14_gram43.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box11138_14_gram43_run box11138_14_gram43_left_eq box11138_14_gram43_right_eq box11138_14_gram44_checked box11138_14_gram45_checked

private def box11138_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram42_right.bind (run row11138Orientation.signs 28 0xa964a264427672a460a49274827353629062a042a632324086a7427672a460a49274a2647264a86365a26342a0423240427672a484734031))).map Grid.toRows)
private def box11138_14_gram46_run0 : Option (Grid 12) := box11138_14_gram46_run0Rows.map Grid.ofRows
private theorem box11138_14_gram46_run0_eq : (box11138_14_gram42_right.bind (run row11138Orientation.signs 28 0xa964a264427672a460a49274827353629062a042a632324086a7427672a460a49274a2647264a86365a26342a0423240427672a484734031)) = box11138_14_gram46_run0 := by decide +kernel

private theorem box11138_14_gram46_run : box11138_14_gram42_right.bind (run row11138Orientation.signs 28 0xa964a264427672a460a49274827353629062a042a632324086a7427672a460a49274a2647264a86365a26342a0423240427672a484734031) = box11138_14_gram46_run0 :=
  box11138_14_gram46_run0_eq

private def box11138_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram46_run0 0 0 4 7 (-102528331076004) false).map Grid.toRows)
private def box11138_14_gram46_left : Option (Grid 12) := box11138_14_gram46_leftRows.map Grid.ofRows
private theorem box11138_14_gram46_left_eq : splitChild? row11138Orientation.signs box11138_14_gram46_run0 0 0 4 7 (-102528331076004) false = box11138_14_gram46_left := by decide +kernel

private def box11138_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram46_run0 0 0 4 7 (-102528331076004) true).map Grid.toRows)
private def box11138_14_gram46_right : Option (Grid 12) := box11138_14_gram46_rightRows.map Grid.ofRows
private theorem box11138_14_gram46_right_eq : splitChild? row11138Orientation.signs box11138_14_gram46_run0 0 0 4 7 (-102528331076004) true = box11138_14_gram46_right := by decide +kernel

private def box11138_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram46_left.bind (run row11138Orientation.signs 32 0xb094b084b493b4829062b352b0528432934082403240b39898a793a753865086427682b560a472a38073a863b24365a2a372846290628540824085b984b953b995b8b39898a793a7a09795a692a6508660a4a0947094a964a264b49382738073a86365a254a250a2a37284629062a042704285409340824084b9b39898a786a793a75086a27672a460a4a974a67492749074976472648073a86365a254a250a290626342a042704284329340))).map Grid.toRows)
private def box11138_14_gram47_run0 : Option (Grid 12) := box11138_14_gram47_run0Rows.map Grid.ofRows
private theorem box11138_14_gram47_run0_eq : (box11138_14_gram46_left.bind (run row11138Orientation.signs 32 0xb094b084b493b4829062b352b0528432934082403240b39898a793a753865086427682b560a472a38073a863b24365a2a372846290628540824085b984b953b995b8b39898a793a7a09795a692a6508660a4a0947094a964a264b49382738073a86365a254a250a2a37284629062a042704285409340824084b9b39898a786a793a75086a27672a460a4a974a67492749074976472648073a86365a254a250a290626342a042704284329340)) = box11138_14_gram47_run0 := by decide +kernel

private def box11138_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram47_run0.bind (run row11138Orientation.signs 32 0xb094b084b493b4829062b352b0528432934082403240b39898a793a753865086427682b560a472a38073a863b24365a2a372846290628540824085b984b953b995b8b39898a793a7a09795a692a6508660a4a0947094a964a264b49382738073a86365a254a250a2a3728462))).map Grid.toRows)
private def box11138_14_gram47_run32 : Option (Grid 12) := box11138_14_gram47_run32Rows.map Grid.ofRows
private theorem box11138_14_gram47_run32_eq : (box11138_14_gram47_run0.bind (run row11138Orientation.signs 32 0xb094b084b493b4829062b352b0528432934082403240b39898a793a753865086427682b560a472a38073a863b24365a2a372846290628540824085b984b953b995b8b39898a793a7a09795a692a6508660a4a0947094a964a264b49382738073a86365a254a250a2a3728462)) = box11138_14_gram47_run32 := by decide +kernel

private def box11138_14_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram47_run32.bind (run row11138Orientation.signs 22 0xb094b084b493b4829062b352b0528432934082403240b39898a793a753865086427682b560a472a38073a863))).map Grid.toRows)
private def box11138_14_gram47_run64 : Option (Grid 12) := box11138_14_gram47_run64Rows.map Grid.ofRows
private theorem box11138_14_gram47_run64_eq : (box11138_14_gram47_run32.bind (run row11138Orientation.signs 22 0xb094b084b493b4829062b352b0528432934082403240b39898a793a753865086427682b560a472a38073a863)) = box11138_14_gram47_run64 := by decide +kernel

private theorem box11138_14_gram47_run : box11138_14_gram46_left.bind (run row11138Orientation.signs 86 0xb094b084b493b4829062b352b0528432934082403240b39898a793a753865086427682b560a472a38073a863b24365a2a372846290628540824085b984b953b995b8b39898a793a7a09795a692a6508660a4a0947094a964a264b49382738073a86365a254a250a2a37284629062a042704285409340824084b9b39898a786a793a75086a27672a460a4a974a67492749074976472648073a86365a254a250a290626342a042704284329340) = box11138_14_gram47_run64 :=
  run_from_eq row11138Orientation.signs 32 54 0xb094b084b493b4829062b352b0528432934082403240b39898a793a753865086427682b560a472a38073a863b24365a2a372846290628540824085b984b953b995b8b39898a793a7a09795a692a6508660a4a0947094a964a264b49382738073a86365a254a250a2a37284629062a042704285409340824084b9b39898a786a793a75086a27672a460a4a974a67492749074976472648073a86365a254a250a290626342a042704284329340 box11138_14_gram47_run0_eq (run_from_eq row11138Orientation.signs 32 22 0xb094b084b493b4829062b352b0528432934082403240b39898a793a753865086427682b560a472a38073a863b24365a2a372846290628540824085b984b953b995b8b39898a793a7a09795a692a6508660a4a0947094a964a264b49382738073a86365a254a250a2a3728462 box11138_14_gram47_run32_eq (box11138_14_gram47_run64_eq))

def box11138_14_gram47 : Tree 12 := .close 86 0xb094b084b493b4829062b352b0528432934082403240b39898a793a753865086427682b560a472a38073a863b24365a2a372846290628540824085b984b953b995b8b39898a793a7a09795a692a6508660a4a0947094a964a264b49382738073a86365a254a250a2a37284629062a042704285409340824084b9b39898a786a793a75086a27672a460a4a974a67492749074976472648073a86365a254a250a290626342a042704284329340
private theorem box11138_14_gram47_checked : box11138_14_gram47.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box11138_14_gram47_run (by decide +kernel)

private def box11138_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram46_right.bind (run row11138Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11138_14_gram48_run0 : Option (Grid 12) := box11138_14_gram48_run0Rows.map Grid.ofRows
private theorem box11138_14_gram48_run0_eq : (box11138_14_gram46_right.bind (run row11138Orientation.signs 2 0xa065a674)) = box11138_14_gram48_run0 := by decide +kernel

private theorem box11138_14_gram48_run : box11138_14_gram46_right.bind (run row11138Orientation.signs 2 0xa065a674) = box11138_14_gram48_run0 :=
  box11138_14_gram48_run0_eq

def box11138_14_gram48 : Tree 12 := .close 2 0xa065a674
private theorem box11138_14_gram48_checked : box11138_14_gram48.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box11138_14_gram48_run (by decide +kernel)

def box11138_14_gram46 : Tree 12 := .split 28 0xa964a264427672a460a49274827353629062a042a632324086a7427672a460a49274a2647264a86365a26342a0423240427672a484734031 4 7 (-102528331076004) box11138_14_gram47 box11138_14_gram48
private theorem box11138_14_gram46_checked : box11138_14_gram46.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box11138_14_gram46_run box11138_14_gram46_left_eq box11138_14_gram46_right_eq box11138_14_gram47_checked box11138_14_gram48_checked

def box11138_14_gram42 : Tree 12 := .split 16 0x427672a4a26493a2427672a4a264427672a4427672a49362a6749274a1749764 3 4 (86370567182594) box11138_14_gram43 box11138_14_gram46
private theorem box11138_14_gram42_checked : box11138_14_gram42.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box11138_14_gram42_run box11138_14_gram42_left_eq box11138_14_gram42_right_eq box11138_14_gram43_checked box11138_14_gram46_checked

def box11138_14_gram38 : Tree 12 := .split 3 0x634232404031 4 7 (-112237521136595) box11138_14_gram39 box11138_14_gram42
private theorem box11138_14_gram38_checked : box11138_14_gram38.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box11138_14_gram38_run box11138_14_gram38_left_eq box11138_14_gram38_right_eq box11138_14_gram39_checked box11138_14_gram42_checked

def box11138_14_gram26 : Tree 12 := .split 0 0x0 3 4 (67173165541299) box11138_14_gram27 box11138_14_gram38
private theorem box11138_14_gram26_checked : box11138_14_gram26.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box11138_14_gram26_run box11138_14_gram26_left_eq box11138_14_gram26_right_eq box11138_14_gram27_checked box11138_14_gram38_checked

private def box11138_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram25_right.bind (run row11138Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11138_14_gram49_run0 : Option (Grid 12) := box11138_14_gram49_run0Rows.map Grid.ofRows
private theorem box11138_14_gram49_run0_eq : (box11138_14_gram25_right.bind (run row11138Orientation.signs 2 0xa065a674)) = box11138_14_gram49_run0 := by decide +kernel

private theorem box11138_14_gram49_run : box11138_14_gram25_right.bind (run row11138Orientation.signs 2 0xa065a674) = box11138_14_gram49_run0 :=
  box11138_14_gram49_run0_eq

def box11138_14_gram49 : Tree 12 := .close 2 0xa065a674
private theorem box11138_14_gram49_checked : box11138_14_gram49.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box11138_14_gram49_run (by decide +kernel)

def box11138_14_gram25 : Tree 12 := .split 1 0x3210 4 7 (-92819141015413) box11138_14_gram26 box11138_14_gram49
private theorem box11138_14_gram25_checked : box11138_14_gram25.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box11138_14_gram25_run box11138_14_gram25_left_eq box11138_14_gram25_right_eq box11138_14_gram26_checked box11138_14_gram49_checked

private def box11138_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram24_right.bind (run row11138Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11138_14_gram50_run0 : Option (Grid 12) := box11138_14_gram50_run0Rows.map Grid.ofRows
private theorem box11138_14_gram50_run0_eq : (box11138_14_gram24_right.bind (run row11138Orientation.signs 1 0x3041)) = box11138_14_gram50_run0 := by decide +kernel

private theorem box11138_14_gram50_run : box11138_14_gram24_right.bind (run row11138Orientation.signs 1 0x3041) = box11138_14_gram50_run0 :=
  box11138_14_gram50_run0_eq

def box11138_14_gram50 : Tree 12 := .close 1 0x3041
private theorem box11138_14_gram50_checked : box11138_14_gram50.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box11138_14_gram50_run (by decide +kernel)

def box11138_14_gram24 : Tree 12 := .split 0 0x0 3 4 (105567968823889) box11138_14_gram25 box11138_14_gram50
theorem box11138_14_gram24_checked : box11138_14_gram24.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11138_14_gram24_run box11138_14_gram24_left_eq box11138_14_gram24_right_eq box11138_14_gram25_checked box11138_14_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
