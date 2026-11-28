module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram983_left.bind (run row27686Orientation.signs 6 0x437143519741917354717031))).map Grid.toRows)
private def box27686_17_gram984_run0 : Option (Grid 12) := box27686_17_gram984_run0Rows.map Grid.ofRows
private theorem box27686_17_gram984_run0_eq : (box27686_17_gram983_left.bind (run row27686Orientation.signs 6 0x437143519741917354717031)) = box27686_17_gram984_run0 := by decide +kernel

private theorem box27686_17_gram984_run : box27686_17_gram983_left.bind (run row27686Orientation.signs 6 0x437143519741917354717031) = box27686_17_gram984_run0 :=
  box27686_17_gram984_run0_eq

private def box27686_17_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram984_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
private def box27686_17_gram984_left : Option (Grid 12) := box27686_17_gram984_leftRows.map Grid.ofRows
private theorem box27686_17_gram984_left_eq : splitChild? row27686Orientation.signs box27686_17_gram984_run0 0 0 1 10 (137985745758451) false = box27686_17_gram984_left := by decide +kernel

private def box27686_17_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram984_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
private def box27686_17_gram984_right : Option (Grid 12) := box27686_17_gram984_rightRows.map Grid.ofRows
private theorem box27686_17_gram984_right_eq : splitChild? row27686Orientation.signs box27686_17_gram984_run0 0 0 1 10 (137985745758451) true = box27686_17_gram984_right := by decide +kernel

private def box27686_17_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram984_left.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_17_gram985_run0 : Option (Grid 12) := box27686_17_gram985_run0Rows.map Grid.ofRows
private theorem box27686_17_gram985_run0_eq : (box27686_17_gram984_left.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_17_gram985_run0 := by decide +kernel

private theorem box27686_17_gram985_run : box27686_17_gram984_left.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_17_gram985_run0 :=
  box27686_17_gram985_run0_eq

private def box27686_17_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram985_run0 0 0 3 7 (28264891903790) false).map Grid.toRows)
private def box27686_17_gram985_left : Option (Grid 12) := box27686_17_gram985_leftRows.map Grid.ofRows
private theorem box27686_17_gram985_left_eq : splitChild? row27686Orientation.signs box27686_17_gram985_run0 0 0 3 7 (28264891903790) false = box27686_17_gram985_left := by decide +kernel

private def box27686_17_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram985_run0 0 0 3 7 (28264891903790) true).map Grid.toRows)
private def box27686_17_gram985_right : Option (Grid 12) := box27686_17_gram985_rightRows.map Grid.ofRows
private theorem box27686_17_gram985_right_eq : splitChild? row27686Orientation.signs box27686_17_gram985_run0 0 0 3 7 (28264891903790) true = box27686_17_gram985_right := by decide +kernel

private def box27686_17_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram985_left.bind (run row27686Orientation.signs 1 0x4031))).map Grid.toRows)
private def box27686_17_gram986_run0 : Option (Grid 12) := box27686_17_gram986_run0Rows.map Grid.ofRows
private theorem box27686_17_gram986_run0_eq : (box27686_17_gram985_left.bind (run row27686Orientation.signs 1 0x4031)) = box27686_17_gram986_run0 := by decide +kernel

private theorem box27686_17_gram986_run : box27686_17_gram985_left.bind (run row27686Orientation.signs 1 0x4031) = box27686_17_gram986_run0 :=
  box27686_17_gram986_run0_eq

private def box27686_17_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram986_run0 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram986_left : Option (Grid 12) := box27686_17_gram986_leftRows.map Grid.ofRows
private theorem box27686_17_gram986_left_eq : splitChild? row27686Orientation.signs box27686_17_gram986_run0 0 0 1 7 (-103422215487223) false = box27686_17_gram986_left := by decide +kernel

private def box27686_17_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram986_run0 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram986_right : Option (Grid 12) := box27686_17_gram986_rightRows.map Grid.ofRows
private theorem box27686_17_gram986_right_eq : splitChild? row27686Orientation.signs box27686_17_gram986_run0 0 0 1 7 (-103422215487223) true = box27686_17_gram986_right := by decide +kernel

private def box27686_17_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram986_left.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873a073907380739871a3414031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_17_gram987_run0 : Option (Grid 12) := box27686_17_gram987_run0Rows.map Grid.ofRows
private theorem box27686_17_gram987_run0_eq : (box27686_17_gram986_left.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873a073907380739871a3414031974087a39143a471a371437197417031)) = box27686_17_gram987_run0 := by decide +kernel

private theorem box27686_17_gram987_run : box27686_17_gram986_left.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873a073907380739871a3414031974087a39143a471a371437197417031) = box27686_17_gram987_run0 :=
  box27686_17_gram987_run0_eq

def box27686_17_gram987 : Tree 12 := .close 19 0xa094a0848493a9839873a073907380739871a3414031974087a39143a471a371437197417031
private theorem box27686_17_gram987_checked : box27686_17_gram987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram986_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram987_run (by decide +kernel)

private def box27686_17_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram986_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b398b2659873b573b273b79292a0a9409740b7a8b398b265a08487a392a38793a98397839873b573a27390738073ba81b7818471a341a041a4909740b198b794a084917487a38793b193a9838173907380738471a341a490a9409740b398879384938193a98397839873907397409140981087a392735273a07380735371a3414031327087a3914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_17_gram988_run0 : Option (Grid 12) := box27686_17_gram988_run0Rows.map Grid.ofRows
private theorem box27686_17_gram988_run0_eq : (box27686_17_gram986_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b398b2659873b573b273b79292a0a9409740b7a8b398b265a08487a392a38793a98397839873b573a27390738073ba81b7818471a341a041a4909740b198b794a084917487a38793b193a9838173907380738471a341a490a9409740b398879384938193a98397839873907397409140981087a392735273a07380735371a3414031327087a3914375a1a471a371437197417031)) = box27686_17_gram988_run0 := by decide +kernel

private def box27686_17_gram988_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram988_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b398b2659873b573b273b79292a0a9409740b7a8b398b265a08487a392a38793a98397839873b573a27390738073ba81b7818471a341a041a4909740b198b794a084917487a38793b193a9838173907380738471))).map Grid.toRows)
private def box27686_17_gram988_run32 : Option (Grid 12) := box27686_17_gram988_run32Rows.map Grid.ofRows
private theorem box27686_17_gram988_run32_eq : (box27686_17_gram988_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b398b2659873b573b273b79292a0a9409740b7a8b398b265a08487a392a38793a98397839873b573a27390738073ba81b7818471a341a041a4909740b198b794a084917487a38793b193a9838173907380738471)) = box27686_17_gram988_run32 := by decide +kernel

private def box27686_17_gram988_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram988_run32.bind (run row27686Orientation.signs 14 0x52b6b573b273b732b398b2659873b573b273b79292a0a9409740b7a8))).map Grid.toRows)
private def box27686_17_gram988_run64 : Option (Grid 12) := box27686_17_gram988_run64Rows.map Grid.ofRows
private theorem box27686_17_gram988_run64_eq : (box27686_17_gram988_run32.bind (run row27686Orientation.signs 14 0x52b6b573b273b732b398b2659873b573b273b79292a0a9409740b7a8)) = box27686_17_gram988_run64 := by decide +kernel

private theorem box27686_17_gram988_run : box27686_17_gram986_right.bind (run row27686Orientation.signs 78 0x52b6b573b273b732b398b2659873b573b273b79292a0a9409740b7a8b398b265a08487a392a38793a98397839873b573a27390738073ba81b7818471a341a041a4909740b198b794a084917487a38793b193a9838173907380738471a341a490a9409740b398879384938193a98397839873907397409140981087a392735273a07380735371a3414031327087a3914375a1a471a371437197417031) = box27686_17_gram988_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x52b6b573b273b732b398b2659873b573b273b79292a0a9409740b7a8b398b265a08487a392a38793a98397839873b573a27390738073ba81b7818471a341a041a4909740b198b794a084917487a38793b193a9838173907380738471a341a490a9409740b398879384938193a98397839873907397409140981087a392735273a07380735371a3414031327087a3914375a1a471a371437197417031 box27686_17_gram988_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x52b6b573b273b732b398b2659873b573b273b79292a0a9409740b7a8b398b265a08487a392a38793a98397839873b573a27390738073ba81b7818471a341a041a4909740b198b794a084917487a38793b193a9838173907380738471 box27686_17_gram988_run32_eq (box27686_17_gram988_run64_eq))

def box27686_17_gram988 : Tree 12 := .close 78 0x52b6b573b273b732b398b2659873b573b273b79292a0a9409740b7a8b398b265a08487a392a38793a98397839873b573a27390738073ba81b7818471a341a041a4909740b198b794a084917487a38793b193a9838173907380738471a341a490a9409740b398879384938193a98397839873907397409140981087a392735273a07380735371a3414031327087a3914375a1a471a371437197417031
private theorem box27686_17_gram988_checked : box27686_17_gram988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram986_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram988_run (by decide +kernel)

def box27686_17_gram986 : Tree 12 := .split 1 0x4031 1 7 (-103422215487223) box27686_17_gram987 box27686_17_gram988
private theorem box27686_17_gram986_checked : box27686_17_gram986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram985_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram986_run box27686_17_gram986_left_eq box27686_17_gram986_right_eq box27686_17_gram987_checked box27686_17_gram988_checked

private def box27686_17_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram985_right.bind (run row27686Orientation.signs 5 0x97314031917391434371))).map Grid.toRows)
private def box27686_17_gram989_run0 : Option (Grid 12) := box27686_17_gram989_run0Rows.map Grid.ofRows
private theorem box27686_17_gram989_run0_eq : (box27686_17_gram985_right.bind (run row27686Orientation.signs 5 0x97314031917391434371)) = box27686_17_gram989_run0 := by decide +kernel

private theorem box27686_17_gram989_run : box27686_17_gram985_right.bind (run row27686Orientation.signs 5 0x97314031917391434371) = box27686_17_gram989_run0 :=
  box27686_17_gram989_run0_eq

private def box27686_17_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram989_run0 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram989_left : Option (Grid 12) := box27686_17_gram989_leftRows.map Grid.ofRows
private theorem box27686_17_gram989_left_eq : splitChild? row27686Orientation.signs box27686_17_gram989_run0 0 0 1 7 (-103422215487223) false = box27686_17_gram989_left := by decide +kernel

private def box27686_17_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram989_run0 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram989_right : Option (Grid 12) := box27686_17_gram989_rightRows.map Grid.ofRows
private theorem box27686_17_gram989_right_eq : splitChild? row27686Orientation.signs box27686_17_gram989_run0 0 0 1 7 (-103422215487223) true = box27686_17_gram989_right := by decide +kernel

private def box27686_17_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram989_left.bind (run row27686Orientation.signs 15 0xa094a983a0739073a34140319870974087a380a3a073a471a37143717031))).map Grid.toRows)
private def box27686_17_gram990_run0 : Option (Grid 12) := box27686_17_gram990_run0Rows.map Grid.ofRows
private theorem box27686_17_gram990_run0_eq : (box27686_17_gram989_left.bind (run row27686Orientation.signs 15 0xa094a983a0739073a34140319870974087a380a3a073a471a37143717031)) = box27686_17_gram990_run0 := by decide +kernel

private theorem box27686_17_gram990_run : box27686_17_gram989_left.bind (run row27686Orientation.signs 15 0xa094a983a0739073a34140319870974087a380a3a073a471a37143717031) = box27686_17_gram990_run0 :=
  box27686_17_gram990_run0_eq

def box27686_17_gram990 : Tree 12 := .close 15 0xa094a983a0739073a34140319870974087a380a3a073a471a37143717031
private theorem box27686_17_gram990_checked : box27686_17_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram989_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram990_run (by decide +kernel)

private def box27686_17_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram989_right.bind (run row27686Orientation.signs 28 0xa91090a4a094a0849174a9839783907380738471a341a49087a38493a98397839873a0739871a3414031974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_17_gram991_run0 : Option (Grid 12) := box27686_17_gram991_run0Rows.map Grid.ofRows
private theorem box27686_17_gram991_run0_eq : (box27686_17_gram989_right.bind (run row27686Orientation.signs 28 0xa91090a4a094a0849174a9839783907380738471a341a49087a38493a98397839873a0739871a3414031974087a39143a471a37143717031)) = box27686_17_gram991_run0 := by decide +kernel

private theorem box27686_17_gram991_run : box27686_17_gram989_right.bind (run row27686Orientation.signs 28 0xa91090a4a094a0849174a9839783907380738471a341a49087a38493a98397839873a0739871a3414031974087a39143a471a37143717031) = box27686_17_gram991_run0 :=
  box27686_17_gram991_run0_eq

def box27686_17_gram991 : Tree 12 := .close 28 0xa91090a4a094a0849174a9839783907380738471a341a49087a38493a98397839873a0739871a3414031974087a39143a471a37143717031
private theorem box27686_17_gram991_checked : box27686_17_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram989_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram991_run (by decide +kernel)

def box27686_17_gram989 : Tree 12 := .split 5 0x97314031917391434371 1 7 (-103422215487223) box27686_17_gram990 box27686_17_gram991
private theorem box27686_17_gram989_checked : box27686_17_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram985_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram989_run box27686_17_gram989_left_eq box27686_17_gram989_right_eq box27686_17_gram990_checked box27686_17_gram991_checked

def box27686_17_gram985 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (28264891903790) box27686_17_gram986 box27686_17_gram989
private theorem box27686_17_gram985_checked : box27686_17_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram984_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram985_run box27686_17_gram985_left_eq box27686_17_gram985_right_eq box27686_17_gram986_checked box27686_17_gram989_checked

private def box27686_17_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram984_right.bind (run row27686Orientation.signs 3 0x9541a341a471))).map Grid.toRows)
private def box27686_17_gram992_run0 : Option (Grid 12) := box27686_17_gram992_run0Rows.map Grid.ofRows
private theorem box27686_17_gram992_run0_eq : (box27686_17_gram984_right.bind (run row27686Orientation.signs 3 0x9541a341a471)) = box27686_17_gram992_run0 := by decide +kernel

private theorem box27686_17_gram992_run : box27686_17_gram984_right.bind (run row27686Orientation.signs 3 0x9541a341a471) = box27686_17_gram992_run0 :=
  box27686_17_gram992_run0_eq

private def box27686_17_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram992_run0 0 0 3 7 (28264891903790) false).map Grid.toRows)
private def box27686_17_gram992_left : Option (Grid 12) := box27686_17_gram992_leftRows.map Grid.ofRows
private theorem box27686_17_gram992_left_eq : splitChild? row27686Orientation.signs box27686_17_gram992_run0 0 0 3 7 (28264891903790) false = box27686_17_gram992_left := by decide +kernel

private def box27686_17_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram992_run0 0 0 3 7 (28264891903790) true).map Grid.toRows)
private def box27686_17_gram992_right : Option (Grid 12) := box27686_17_gram992_rightRows.map Grid.ofRows
private theorem box27686_17_gram992_right_eq : splitChild? row27686Orientation.signs box27686_17_gram992_run0 0 0 3 7 (28264891903790) true = box27686_17_gram992_right := by decide +kernel

private def box27686_17_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram992_left.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_17_gram993_run0 : Option (Grid 12) := box27686_17_gram993_run0Rows.map Grid.ofRows
private theorem box27686_17_gram993_run0_eq : (box27686_17_gram992_left.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_17_gram993_run0 := by decide +kernel

private theorem box27686_17_gram993_run : box27686_17_gram992_left.bind (run row27686Orientation.signs 1 0x87a3) = box27686_17_gram993_run0 :=
  box27686_17_gram993_run0_eq

private def box27686_17_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram993_run0 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram993_left : Option (Grid 12) := box27686_17_gram993_leftRows.map Grid.ofRows
private theorem box27686_17_gram993_left_eq : splitChild? row27686Orientation.signs box27686_17_gram993_run0 0 0 1 7 (-103422215487223) false = box27686_17_gram993_left := by decide +kernel

private def box27686_17_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram993_run0 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram993_right : Option (Grid 12) := box27686_17_gram993_rightRows.map Grid.ofRows
private theorem box27686_17_gram993_right_eq : splitChild? row27686Orientation.signs box27686_17_gram993_run0 0 0 1 7 (-103422215487223) true = box27686_17_gram993_right := by decide +kernel

private def box27686_17_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram993_left.bind (run row27686Orientation.signs 15 0x984084a78793849340313270974098108073507391436371437197417031))).map Grid.toRows)
private def box27686_17_gram994_run0 : Option (Grid 12) := box27686_17_gram994_run0Rows.map Grid.ofRows
private theorem box27686_17_gram994_run0_eq : (box27686_17_gram993_left.bind (run row27686Orientation.signs 15 0x984084a78793849340313270974098108073507391436371437197417031)) = box27686_17_gram994_run0 := by decide +kernel

private theorem box27686_17_gram994_run : box27686_17_gram993_left.bind (run row27686Orientation.signs 15 0x984084a78793849340313270974098108073507391436371437197417031) = box27686_17_gram994_run0 :=
  box27686_17_gram994_run0_eq

private def box27686_17_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram994_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram994_left : Option (Grid 12) := box27686_17_gram994_leftRows.map Grid.ofRows
private theorem box27686_17_gram994_left_eq : splitChild? row27686Orientation.signs box27686_17_gram994_run0 0 0 1 10 (149506922515527) false = box27686_17_gram994_left := by decide +kernel

private def box27686_17_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram994_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram994_right : Option (Grid 12) := box27686_17_gram994_rightRows.map Grid.ofRows
private theorem box27686_17_gram994_right_eq : splitChild? row27686Orientation.signs box27686_17_gram994_run0 0 0 1 10 (149506922515527) true = box27686_17_gram994_right := by decide +kernel

private def box27686_17_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram994_left.bind (run row27686Orientation.signs 10 0xa094a9839073a3419840974084a7a073a471a051))).map Grid.toRows)
private def box27686_17_gram995_run0 : Option (Grid 12) := box27686_17_gram995_run0Rows.map Grid.ofRows
private theorem box27686_17_gram995_run0_eq : (box27686_17_gram994_left.bind (run row27686Orientation.signs 10 0xa094a9839073a3419840974084a7a073a471a051)) = box27686_17_gram995_run0 := by decide +kernel

private theorem box27686_17_gram995_run : box27686_17_gram994_left.bind (run row27686Orientation.signs 10 0xa094a9839073a3419840974084a7a073a471a051) = box27686_17_gram995_run0 :=
  box27686_17_gram995_run0_eq

def box27686_17_gram995 : Tree 12 := .close 10 0xa094a9839073a3419840974084a7a073a471a051
private theorem box27686_17_gram995_checked : box27686_17_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram994_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram995_run (by decide +kernel)

private def box27686_17_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram994_right.bind (run row27686Orientation.signs 32 0x529692a396838621632186b996b896a561a59671a621862161a58273527376a26351a62161a5a62161a5a62161a5a621a273217332a0819398739573a27392a032a0a9409740914090a38793a27332a0a27332a0a940974087a3a983a2739273a0735371a34161a5a67575a1a471a051))).map Grid.toRows)
private def box27686_17_gram996_run0 : Option (Grid 12) := box27686_17_gram996_run0Rows.map Grid.ofRows
private theorem box27686_17_gram996_run0_eq : (box27686_17_gram994_right.bind (run row27686Orientation.signs 32 0x529692a396838621632186b996b896a561a59671a621862161a58273527376a26351a62161a5a62161a5a62161a5a621a273217332a0819398739573a27392a032a0a9409740914090a38793a27332a0a27332a0a940974087a3a983a2739273a0735371a34161a5a67575a1a471a051)) = box27686_17_gram996_run0 := by decide +kernel

private def box27686_17_gram996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram996_run0.bind (run row27686Orientation.signs 24 0x529692a396838621632186b996b896a561a59671a621862161a58273527376a26351a62161a5a62161a5a62161a5a621))).map Grid.toRows)
private def box27686_17_gram996_run32 : Option (Grid 12) := box27686_17_gram996_run32Rows.map Grid.ofRows
private theorem box27686_17_gram996_run32_eq : (box27686_17_gram996_run0.bind (run row27686Orientation.signs 24 0x529692a396838621632186b996b896a561a59671a621862161a58273527376a26351a62161a5a62161a5a62161a5a621)) = box27686_17_gram996_run32 := by decide +kernel

private theorem box27686_17_gram996_run : box27686_17_gram994_right.bind (run row27686Orientation.signs 56 0x529692a396838621632186b996b896a561a59671a621862161a58273527376a26351a62161a5a62161a5a62161a5a621a273217332a0819398739573a27392a032a0a9409740914090a38793a27332a0a27332a0a940974087a3a983a2739273a0735371a34161a5a67575a1a471a051) = box27686_17_gram996_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x529692a396838621632186b996b896a561a59671a621862161a58273527376a26351a62161a5a62161a5a62161a5a621a273217332a0819398739573a27392a032a0a9409740914090a38793a27332a0a27332a0a940974087a3a983a2739273a0735371a34161a5a67575a1a471a051 box27686_17_gram996_run0_eq (box27686_17_gram996_run32_eq)

def box27686_17_gram996 : Tree 12 := .close 56 0x529692a396838621632186b996b896a561a59671a621862161a58273527376a26351a62161a5a62161a5a62161a5a621a273217332a0819398739573a27392a032a0a9409740914090a38793a27332a0a27332a0a940974087a3a983a2739273a0735371a34161a5a67575a1a471a051
private theorem box27686_17_gram996_checked : box27686_17_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram994_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram996_run (by decide +kernel)

def box27686_17_gram994 : Tree 12 := .split 15 0x984084a78793849340313270974098108073507391436371437197417031 1 10 (149506922515527) box27686_17_gram995 box27686_17_gram996
private theorem box27686_17_gram994_checked : box27686_17_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram993_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram994_run box27686_17_gram994_left_eq box27686_17_gram994_right_eq box27686_17_gram995_checked box27686_17_gram996_checked

private def box27686_17_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram993_right.bind (run row27686Orientation.signs 23 0x92739073984084a787939840974084a787a3849321735073a3414031327098108073914375a1a471437197417031))).map Grid.toRows)
private def box27686_17_gram997_run0 : Option (Grid 12) := box27686_17_gram997_run0Rows.map Grid.ofRows
private theorem box27686_17_gram997_run0_eq : (box27686_17_gram993_right.bind (run row27686Orientation.signs 23 0x92739073984084a787939840974084a787a3849321735073a3414031327098108073914375a1a471437197417031)) = box27686_17_gram997_run0 := by decide +kernel

private theorem box27686_17_gram997_run : box27686_17_gram993_right.bind (run row27686Orientation.signs 23 0x92739073984084a787939840974084a787a3849321735073a3414031327098108073914375a1a471437197417031) = box27686_17_gram997_run0 :=
  box27686_17_gram997_run0_eq

private def box27686_17_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram997_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram997_left : Option (Grid 12) := box27686_17_gram997_leftRows.map Grid.ofRows
private theorem box27686_17_gram997_left_eq : splitChild? row27686Orientation.signs box27686_17_gram997_run0 0 0 1 10 (149506922515527) false = box27686_17_gram997_left := by decide +kernel

private def box27686_17_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram997_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram997_right : Option (Grid 12) := box27686_17_gram997_rightRows.map Grid.ofRows
private theorem box27686_17_gram997_right_eq : splitChild? row27686Orientation.signs box27686_17_gram997_run0 0 0 1 10 (149506922515527) true = box27686_17_gram997_right := by decide +kernel

private def box27686_17_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram997_left.bind (run row27686Orientation.signs 31 0xa15252b6b2a3ba83b573b3a9b398b7839873a940b398b79497a387a390a38793a9839873a2735273a073a341a940974087a3a07375a1a471a371a051a341))).map Grid.toRows)
private def box27686_17_gram998_run0 : Option (Grid 12) := box27686_17_gram998_run0Rows.map Grid.ofRows
private theorem box27686_17_gram998_run0_eq : (box27686_17_gram997_left.bind (run row27686Orientation.signs 31 0xa15252b6b2a3ba83b573b3a9b398b7839873a940b398b79497a387a390a38793a9839873a2735273a073a341a940974087a3a07375a1a471a371a051a341)) = box27686_17_gram998_run0 := by decide +kernel

private theorem box27686_17_gram998_run : box27686_17_gram997_left.bind (run row27686Orientation.signs 31 0xa15252b6b2a3ba83b573b3a9b398b7839873a940b398b79497a387a390a38793a9839873a2735273a073a341a940974087a3a07375a1a471a371a051a341) = box27686_17_gram998_run0 :=
  box27686_17_gram998_run0_eq

def box27686_17_gram998 : Tree 12 := .close 31 0xa15252b6b2a3ba83b573b3a9b398b7839873a940b398b79497a387a390a38793a9839873a2735273a073a341a940974087a3a07375a1a471a371a051a341
private theorem box27686_17_gram998_checked : box27686_17_gram998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram997_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram998_run (by decide +kernel)

private def box27686_17_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram997_right.bind (run row27686Orientation.signs 15 0x90a3a94090a3a05150315371a341a94061a5a67587a375a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram999_run0 : Option (Grid 12) := box27686_17_gram999_run0Rows.map Grid.ofRows
private theorem box27686_17_gram999_run0_eq : (box27686_17_gram997_right.bind (run row27686Orientation.signs 15 0x90a3a94090a3a05150315371a341a94061a5a67587a375a1a471a051a341)) = box27686_17_gram999_run0 := by decide +kernel

private theorem box27686_17_gram999_run : box27686_17_gram997_right.bind (run row27686Orientation.signs 15 0x90a3a94090a3a05150315371a341a94061a5a67587a375a1a471a051a341) = box27686_17_gram999_run0 :=
  box27686_17_gram999_run0_eq

private def box27686_17_gram999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram999_run0 0 0 3 7 (22303294757219) false).map Grid.toRows)
private def box27686_17_gram999_left : Option (Grid 12) := box27686_17_gram999_leftRows.map Grid.ofRows
private theorem box27686_17_gram999_left_eq : splitChild? row27686Orientation.signs box27686_17_gram999_run0 0 0 3 7 (22303294757219) false = box27686_17_gram999_left := by decide +kernel

private def box27686_17_gram999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram999_run0 0 0 3 7 (22303294757219) true).map Grid.toRows)
private def box27686_17_gram999_right : Option (Grid 12) := box27686_17_gram999_rightRows.map Grid.ofRows
private theorem box27686_17_gram999_right_eq : splitChild? row27686Orientation.signs box27686_17_gram999_run0 0 0 3 7 (22303294757219) true = box27686_17_gram999_right := by decide +kernel

private def box27686_17_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram999_left.bind (run row27686Orientation.signs 32 0x95a898b695b685b6b573b79296718621762192a0914096b8b7a861a5ba65b26592a3b573957376a2b792a6218621a9409740b7a8b39861a5b26592a390a38793ba839873b573827391738173a653635292a0a9409740b398b79487a390a38793b7839873a27352732173a0736372a34140313270a9409740b39887a38793987343717031))).map Grid.toRows)
private def box27686_17_gram1000_run0 : Option (Grid 12) := box27686_17_gram1000_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1000_run0_eq : (box27686_17_gram999_left.bind (run row27686Orientation.signs 32 0x95a898b695b685b6b573b79296718621762192a0914096b8b7a861a5ba65b26592a3b573957376a2b792a6218621a9409740b7a8b39861a5b26592a390a38793ba839873b573827391738173a653635292a0a9409740b398b79487a390a38793b7839873a27352732173a0736372a34140313270a9409740b39887a38793987343717031)) = box27686_17_gram1000_run0 := by decide +kernel

private def box27686_17_gram1000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1000_run0.bind (run row27686Orientation.signs 32 0x95a898b695b685b6b573b79296718621762192a0914096b8b7a861a5ba65b26592a3b573957376a2b792a6218621a9409740b7a8b39861a5b26592a390a38793ba839873))).map Grid.toRows)
private def box27686_17_gram1000_run32 : Option (Grid 12) := box27686_17_gram1000_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1000_run32_eq : (box27686_17_gram1000_run0.bind (run row27686Orientation.signs 32 0x95a898b695b685b6b573b79296718621762192a0914096b8b7a861a5ba65b26592a3b573957376a2b792a6218621a9409740b7a8b39861a5b26592a390a38793ba839873)) = box27686_17_gram1000_run32 := by decide +kernel

private def box27686_17_gram1000_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1000_run32.bind (run row27686Orientation.signs 2 0x95a898b6))).map Grid.toRows)
private def box27686_17_gram1000_run64 : Option (Grid 12) := box27686_17_gram1000_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1000_run64_eq : (box27686_17_gram1000_run32.bind (run row27686Orientation.signs 2 0x95a898b6)) = box27686_17_gram1000_run64 := by decide +kernel

private theorem box27686_17_gram1000_run : box27686_17_gram999_left.bind (run row27686Orientation.signs 66 0x95a898b695b685b6b573b79296718621762192a0914096b8b7a861a5ba65b26592a3b573957376a2b792a6218621a9409740b7a8b39861a5b26592a390a38793ba839873b573827391738173a653635292a0a9409740b398b79487a390a38793b7839873a27352732173a0736372a34140313270a9409740b39887a38793987343717031) = box27686_17_gram1000_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x95a898b695b685b6b573b79296718621762192a0914096b8b7a861a5ba65b26592a3b573957376a2b792a6218621a9409740b7a8b39861a5b26592a390a38793ba839873b573827391738173a653635292a0a9409740b398b79487a390a38793b7839873a27352732173a0736372a34140313270a9409740b39887a38793987343717031 box27686_17_gram1000_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x95a898b695b685b6b573b79296718621762192a0914096b8b7a861a5ba65b26592a3b573957376a2b792a6218621a9409740b7a8b39861a5b26592a390a38793ba839873 box27686_17_gram1000_run32_eq (box27686_17_gram1000_run64_eq))

def box27686_17_gram1000 : Tree 12 := .close 66 0x95a898b695b685b6b573b79296718621762192a0914096b8b7a861a5ba65b26592a3b573957376a2b792a6218621a9409740b7a8b39861a5b26592a390a38793ba839873b573827391738173a653635292a0a9409740b398b79487a390a38793b7839873a27352732173a0736372a34140313270a9409740b39887a38793987343717031
private theorem box27686_17_gram1000_checked : box27686_17_gram1000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram999_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1000_run (by decide +kernel)

private def box27686_17_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram999_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321974061a58193987382739173907376a2a6219740914061a587a38793a27321734031a6213270a27321736372437170313270))).map Grid.toRows)
private def box27686_17_gram1001_run0 : Option (Grid 12) := box27686_17_gram1001_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1001_run0_eq : (box27686_17_gram999_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321974061a58193987382739173907376a2a6219740914061a587a38793a27321734031a6213270a27321736372437170313270)) = box27686_17_gram1001_run0 := by decide +kernel

private def box27686_17_gram1001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1001_run0.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_17_gram1001_run32 : Option (Grid 12) := box27686_17_gram1001_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1001_run32_eq : (box27686_17_gram1001_run0.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_17_gram1001_run32 := by decide +kernel

private theorem box27686_17_gram1001_run : box27686_17_gram999_right.bind (run row27686Orientation.signs 33 0x63b996b8b39898b69671862176216321974061a58193987382739173907376a2a6219740914061a587a38793a27321734031a6213270a27321736372437170313270) = box27686_17_gram1001_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x63b996b8b39898b69671862176216321974061a58193987382739173907376a2a6219740914061a587a38793a27321734031a6213270a27321736372437170313270 box27686_17_gram1001_run0_eq (box27686_17_gram1001_run32_eq)

def box27686_17_gram1001 : Tree 12 := .close 33 0x63b996b8b39898b69671862176216321974061a58193987382739173907376a2a6219740914061a587a38793a27321734031a6213270a27321736372437170313270
private theorem box27686_17_gram1001_checked : box27686_17_gram1001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram999_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1001_run (by decide +kernel)

def box27686_17_gram999 : Tree 12 := .split 15 0x90a3a94090a3a05150315371a341a94061a5a67587a375a1a471a051a341 3 7 (22303294757219) box27686_17_gram1000 box27686_17_gram1001
private theorem box27686_17_gram999_checked : box27686_17_gram999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram997_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram999_run box27686_17_gram999_left_eq box27686_17_gram999_right_eq box27686_17_gram1000_checked box27686_17_gram1001_checked

def box27686_17_gram997 : Tree 12 := .split 23 0x92739073984084a787939840974084a787a3849321735073a3414031327098108073914375a1a471437197417031 1 10 (149506922515527) box27686_17_gram998 box27686_17_gram999
private theorem box27686_17_gram997_checked : box27686_17_gram997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram993_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram997_run box27686_17_gram997_left_eq box27686_17_gram997_right_eq box27686_17_gram998_checked box27686_17_gram999_checked

def box27686_17_gram993 : Tree 12 := .split 1 0x87a3 1 7 (-103422215487223) box27686_17_gram994 box27686_17_gram997
private theorem box27686_17_gram993_checked : box27686_17_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram992_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram993_run box27686_17_gram993_left_eq box27686_17_gram993_right_eq box27686_17_gram994_checked box27686_17_gram997_checked

private def box27686_17_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram992_right.bind (run row27686Orientation.signs 3 0x87a340314371))).map Grid.toRows)
private def box27686_17_gram1002_run0 : Option (Grid 12) := box27686_17_gram1002_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1002_run0_eq : (box27686_17_gram992_right.bind (run row27686Orientation.signs 3 0x87a340314371)) = box27686_17_gram1002_run0 := by decide +kernel

private theorem box27686_17_gram1002_run : box27686_17_gram992_right.bind (run row27686Orientation.signs 3 0x87a340314371) = box27686_17_gram1002_run0 :=
  box27686_17_gram1002_run0_eq

private def box27686_17_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1002_run0 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram1002_left : Option (Grid 12) := box27686_17_gram1002_leftRows.map Grid.ofRows
private theorem box27686_17_gram1002_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1002_run0 0 0 1 7 (-103422215487223) false = box27686_17_gram1002_left := by decide +kernel

private def box27686_17_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1002_run0 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram1002_right : Option (Grid 12) := box27686_17_gram1002_rightRows.map Grid.ofRows
private theorem box27686_17_gram1002_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1002_run0 0 0 1 7 (-103422215487223) true = box27686_17_gram1002_right := by decide +kernel

private def box27686_17_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1002_left.bind (run row27686Orientation.signs 16 0x9073b7819840974084a78793403197409810b193807350739143a47143717031))).map Grid.toRows)
private def box27686_17_gram1003_run0 : Option (Grid 12) := box27686_17_gram1003_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1003_run0_eq : (box27686_17_gram1002_left.bind (run row27686Orientation.signs 16 0x9073b7819840974084a78793403197409810b193807350739143a47143717031)) = box27686_17_gram1003_run0 := by decide +kernel

private theorem box27686_17_gram1003_run : box27686_17_gram1002_left.bind (run row27686Orientation.signs 16 0x9073b7819840974084a78793403197409810b193807350739143a47143717031) = box27686_17_gram1003_run0 :=
  box27686_17_gram1003_run0_eq

private def box27686_17_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1003_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1003_left : Option (Grid 12) := box27686_17_gram1003_leftRows.map Grid.ofRows
private theorem box27686_17_gram1003_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1003_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1003_left := by decide +kernel

private def box27686_17_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1003_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1003_right : Option (Grid 12) := box27686_17_gram1003_rightRows.map Grid.ofRows
private theorem box27686_17_gram1003_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1003_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1003_right := by decide +kernel

private def box27686_17_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1003_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a051a341))).map Grid.toRows)
private def box27686_17_gram1004_run0 : Option (Grid 12) := box27686_17_gram1004_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1004_run0_eq : (box27686_17_gram1003_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a051a341)) = box27686_17_gram1004_run0 := by decide +kernel

private theorem box27686_17_gram1004_run : box27686_17_gram1003_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a051a341) = box27686_17_gram1004_run0 :=
  box27686_17_gram1004_run0_eq

def box27686_17_gram1004 : Tree 12 := .close 6 0xa094a983a073a471a051a341
private theorem box27686_17_gram1004_checked : box27686_17_gram1004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1003_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1004_run (by decide +kernel)

private def box27686_17_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1003_right.bind (run row27686Orientation.signs 25 0x52b6b2a3ba83b573a273527332a0b3a9b398b79475a3a9839873a2735371a34132a0a94087a375a3a273a073a471a051a341))).map Grid.toRows)
private def box27686_17_gram1005_run0 : Option (Grid 12) := box27686_17_gram1005_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1005_run0_eq : (box27686_17_gram1003_right.bind (run row27686Orientation.signs 25 0x52b6b2a3ba83b573a273527332a0b3a9b398b79475a3a9839873a2735371a34132a0a94087a375a3a273a073a471a051a341)) = box27686_17_gram1005_run0 := by decide +kernel

private theorem box27686_17_gram1005_run : box27686_17_gram1003_right.bind (run row27686Orientation.signs 25 0x52b6b2a3ba83b573a273527332a0b3a9b398b79475a3a9839873a2735371a34132a0a94087a375a3a273a073a471a051a341) = box27686_17_gram1005_run0 :=
  box27686_17_gram1005_run0_eq

def box27686_17_gram1005 : Tree 12 := .close 25 0x52b6b2a3ba83b573a273527332a0b3a9b398b79475a3a9839873a2735371a34132a0a94087a375a3a273a073a471a051a341
private theorem box27686_17_gram1005_checked : box27686_17_gram1005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1003_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1005_run (by decide +kernel)

def box27686_17_gram1003 : Tree 12 := .split 16 0x9073b7819840974084a78793403197409810b193807350739143a47143717031 1 10 (149506922515527) box27686_17_gram1004 box27686_17_gram1005
private theorem box27686_17_gram1003_checked : box27686_17_gram1003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1002_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1003_run box27686_17_gram1003_left_eq box27686_17_gram1003_right_eq box27686_17_gram1004_checked box27686_17_gram1005_checked

private def box27686_17_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1002_right.bind (run row27686Orientation.signs 18 0x927390739840974084a787a38493a34140313270984084a7849380735073a47143717031))).map Grid.toRows)
private def box27686_17_gram1006_run0 : Option (Grid 12) := box27686_17_gram1006_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1006_run0_eq : (box27686_17_gram1002_right.bind (run row27686Orientation.signs 18 0x927390739840974084a787a38493a34140313270984084a7849380735073a47143717031)) = box27686_17_gram1006_run0 := by decide +kernel

private theorem box27686_17_gram1006_run : box27686_17_gram1002_right.bind (run row27686Orientation.signs 18 0x927390739840974084a787a38493a34140313270984084a7849380735073a47143717031) = box27686_17_gram1006_run0 :=
  box27686_17_gram1006_run0_eq

private def box27686_17_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1006_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1006_left : Option (Grid 12) := box27686_17_gram1006_leftRows.map Grid.ofRows
private theorem box27686_17_gram1006_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1006_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1006_left := by decide +kernel

private def box27686_17_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1006_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1006_right : Option (Grid 12) := box27686_17_gram1006_rightRows.map Grid.ofRows
private theorem box27686_17_gram1006_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1006_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1006_right := by decide +kernel

private def box27686_17_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1006_left.bind (run row27686Orientation.signs 11 0x93a898a3a9839873a341a94087a3a073a471a051a341))).map Grid.toRows)
private def box27686_17_gram1007_run0 : Option (Grid 12) := box27686_17_gram1007_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1007_run0_eq : (box27686_17_gram1006_left.bind (run row27686Orientation.signs 11 0x93a898a3a9839873a341a94087a3a073a471a051a341)) = box27686_17_gram1007_run0 := by decide +kernel

private theorem box27686_17_gram1007_run : box27686_17_gram1006_left.bind (run row27686Orientation.signs 11 0x93a898a3a9839873a341a94087a3a073a471a051a341) = box27686_17_gram1007_run0 :=
  box27686_17_gram1007_run0_eq

def box27686_17_gram1007 : Tree 12 := .close 11 0x93a898a3a9839873a341a94087a3a073a471a051a341
private theorem box27686_17_gram1007_checked : box27686_17_gram1007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1006_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1007_run (by decide +kernel)

private def box27686_17_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1006_right.bind (run row27686Orientation.signs 32 0x7693769296729762769197619261632196b898b661a592a39671a651a6218621762132a0974061a590a381939873a27382739173217376a2a62132a0a9409740914061a590a38793a27321736372a62132a0a940974087a3a983a2732173a34132a061a5a675a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_17_gram1008_run0 : Option (Grid 12) := box27686_17_gram1008_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1008_run0_eq : (box27686_17_gram1006_right.bind (run row27686Orientation.signs 32 0x7693769296729762769197619261632196b898b661a592a39671a651a6218621762132a0974061a590a381939873a27382739173217376a2a62132a0a9409740914061a590a38793a27321736372a62132a0a940974087a3a983a2732173a34132a061a5a675a273a07375a1a471a051a341)) = box27686_17_gram1008_run0 := by decide +kernel

private def box27686_17_gram1008_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1008_run0.bind (run row27686Orientation.signs 25 0x7693769296729762769197619261632196b898b661a592a39671a651a6218621762132a0974061a590a381939873a2738273))).map Grid.toRows)
private def box27686_17_gram1008_run32 : Option (Grid 12) := box27686_17_gram1008_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1008_run32_eq : (box27686_17_gram1008_run0.bind (run row27686Orientation.signs 25 0x7693769296729762769197619261632196b898b661a592a39671a651a6218621762132a0974061a590a381939873a2738273)) = box27686_17_gram1008_run32 := by decide +kernel

private theorem box27686_17_gram1008_run : box27686_17_gram1006_right.bind (run row27686Orientation.signs 57 0x7693769296729762769197619261632196b898b661a592a39671a651a6218621762132a0974061a590a381939873a27382739173217376a2a62132a0a9409740914061a590a38793a27321736372a62132a0a940974087a3a983a2732173a34132a061a5a675a273a07375a1a471a051a341) = box27686_17_gram1008_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x7693769296729762769197619261632196b898b661a592a39671a651a6218621762132a0974061a590a381939873a27382739173217376a2a62132a0a9409740914061a590a38793a27321736372a62132a0a940974087a3a983a2732173a34132a061a5a675a273a07375a1a471a051a341 box27686_17_gram1008_run0_eq (box27686_17_gram1008_run32_eq)

def box27686_17_gram1008 : Tree 12 := .close 57 0x7693769296729762769197619261632196b898b661a592a39671a651a6218621762132a0974061a590a381939873a27382739173217376a2a62132a0a9409740914061a590a38793a27321736372a62132a0a940974087a3a983a2732173a34132a061a5a675a273a07375a1a471a051a341
private theorem box27686_17_gram1008_checked : box27686_17_gram1008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1006_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1008_run (by decide +kernel)

def box27686_17_gram1006 : Tree 12 := .split 18 0x927390739840974084a787a38493a34140313270984084a7849380735073a47143717031 1 10 (149506922515527) box27686_17_gram1007 box27686_17_gram1008
private theorem box27686_17_gram1006_checked : box27686_17_gram1006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1002_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1006_run box27686_17_gram1006_left_eq box27686_17_gram1006_right_eq box27686_17_gram1007_checked box27686_17_gram1008_checked

def box27686_17_gram1002 : Tree 12 := .split 3 0x87a340314371 1 7 (-103422215487223) box27686_17_gram1003 box27686_17_gram1006
private theorem box27686_17_gram1002_checked : box27686_17_gram1002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram992_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1002_run box27686_17_gram1002_left_eq box27686_17_gram1002_right_eq box27686_17_gram1003_checked box27686_17_gram1006_checked

def box27686_17_gram992 : Tree 12 := .split 3 0x9541a341a471 3 7 (28264891903790) box27686_17_gram993 box27686_17_gram1002
private theorem box27686_17_gram992_checked : box27686_17_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram984_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram992_run box27686_17_gram992_left_eq box27686_17_gram992_right_eq box27686_17_gram993_checked box27686_17_gram1002_checked

def box27686_17_gram984 : Tree 12 := .split 6 0x437143519741917354717031 1 10 (137985745758451) box27686_17_gram985 box27686_17_gram992
theorem box27686_17_gram984_checked : box27686_17_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram983_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram984_run box27686_17_gram984_left_eq box27686_17_gram984_right_eq box27686_17_gram985_checked box27686_17_gram992_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
