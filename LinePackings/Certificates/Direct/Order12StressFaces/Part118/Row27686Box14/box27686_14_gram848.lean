module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram847_left.bind (run row27686Orientation.signs 3 0x435154717031))).map Grid.toRows)
private def box27686_14_gram848_run0 : Option (Grid 12) := box27686_14_gram848_run0Rows.map Grid.ofRows
private theorem box27686_14_gram848_run0_eq : (box27686_14_gram847_left.bind (run row27686Orientation.signs 3 0x435154717031)) = box27686_14_gram848_run0 := by decide +kernel

private theorem box27686_14_gram848_run : box27686_14_gram847_left.bind (run row27686Orientation.signs 3 0x435154717031) = box27686_14_gram848_run0 :=
  box27686_14_gram848_run0_eq

private def box27686_14_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram848_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
private def box27686_14_gram848_left : Option (Grid 12) := box27686_14_gram848_leftRows.map Grid.ofRows
private theorem box27686_14_gram848_left_eq : splitChild? row27686Orientation.signs box27686_14_gram848_run0 0 0 1 10 (137029133327610) false = box27686_14_gram848_left := by decide +kernel

private def box27686_14_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram848_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
private def box27686_14_gram848_right : Option (Grid 12) := box27686_14_gram848_rightRows.map Grid.ofRows
private theorem box27686_14_gram848_right_eq : splitChild? row27686Orientation.signs box27686_14_gram848_run0 0 0 1 10 (137029133327610) true = box27686_14_gram848_right := by decide +kernel

private def box27686_14_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram848_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_14_gram849_run0 : Option (Grid 12) := box27686_14_gram849_run0Rows.map Grid.ofRows
private theorem box27686_14_gram849_run0_eq : (box27686_14_gram848_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_14_gram849_run0 := by decide +kernel

private theorem box27686_14_gram849_run : box27686_14_gram848_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_14_gram849_run0 :=
  box27686_14_gram849_run0_eq

private def box27686_14_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram849_run0 0 0 3 7 (27071641644031) false).map Grid.toRows)
private def box27686_14_gram849_left : Option (Grid 12) := box27686_14_gram849_leftRows.map Grid.ofRows
private theorem box27686_14_gram849_left_eq : splitChild? row27686Orientation.signs box27686_14_gram849_run0 0 0 3 7 (27071641644031) false = box27686_14_gram849_left := by decide +kernel

private def box27686_14_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram849_run0 0 0 3 7 (27071641644031) true).map Grid.toRows)
private def box27686_14_gram849_right : Option (Grid 12) := box27686_14_gram849_rightRows.map Grid.ofRows
private theorem box27686_14_gram849_right_eq : splitChild? row27686Orientation.signs box27686_14_gram849_run0 0 0 3 7 (27071641644031) true = box27686_14_gram849_right := by decide +kernel

private def box27686_14_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram849_left.bind (run row27686Orientation.signs 4 0x9140403191434371))).map Grid.toRows)
private def box27686_14_gram850_run0 : Option (Grid 12) := box27686_14_gram850_run0Rows.map Grid.ofRows
private theorem box27686_14_gram850_run0_eq : (box27686_14_gram849_left.bind (run row27686Orientation.signs 4 0x9140403191434371)) = box27686_14_gram850_run0 := by decide +kernel

private theorem box27686_14_gram850_run : box27686_14_gram849_left.bind (run row27686Orientation.signs 4 0x9140403191434371) = box27686_14_gram850_run0 :=
  box27686_14_gram850_run0_eq

private def box27686_14_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram850_run0 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram850_left : Option (Grid 12) := box27686_14_gram850_leftRows.map Grid.ofRows
private theorem box27686_14_gram850_left_eq : splitChild? row27686Orientation.signs box27686_14_gram850_run0 0 0 1 7 (-102264373771162) false = box27686_14_gram850_left := by decide +kernel

private def box27686_14_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram850_run0 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram850_right : Option (Grid 12) := box27686_14_gram850_rightRows.map Grid.ofRows
private theorem box27686_14_gram850_right_eq : splitChild? row27686Orientation.signs box27686_14_gram850_run0 0 0 1 7 (-102264373771162) true = box27686_14_gram850_right := by decide +kernel

private def box27686_14_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram850_left.bind (run row27686Orientation.signs 17 0xa094a0848493a9839873a073907380739871a341974087a3a471a371437197417031))).map Grid.toRows)
private def box27686_14_gram851_run0 : Option (Grid 12) := box27686_14_gram851_run0Rows.map Grid.ofRows
private theorem box27686_14_gram851_run0_eq : (box27686_14_gram850_left.bind (run row27686Orientation.signs 17 0xa094a0848493a9839873a073907380739871a341974087a3a471a371437197417031)) = box27686_14_gram851_run0 := by decide +kernel

private theorem box27686_14_gram851_run : box27686_14_gram850_left.bind (run row27686Orientation.signs 17 0xa094a0848493a9839873a073907380739871a341974087a3a471a371437197417031) = box27686_14_gram851_run0 :=
  box27686_14_gram851_run0_eq

def box27686_14_gram851 : Tree 12 := .close 17 0xa094a0848493a9839873a073907380739871a341974087a3a471a371437197417031
private theorem box27686_14_gram851_checked : box27686_14_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram850_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram851_run (by decide +kernel)

private def box27686_14_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram850_right.bind (run row27686Orientation.signs 32 0x93a8a39898a3a983a341a490a940a084a983a07390738073a3418041a490a940974084a787a387938493a98397839873a0739871a3414031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_14_gram852_run0 : Option (Grid 12) := box27686_14_gram852_run0Rows.map Grid.ofRows
private theorem box27686_14_gram852_run0_eq : (box27686_14_gram850_right.bind (run row27686Orientation.signs 32 0x93a8a39898a3a983a341a490a940a084a983a07390738073a3418041a490a940974084a787a387938493a98397839873a0739871a3414031974087a39143a471a371437197417031)) = box27686_14_gram852_run0 := by decide +kernel

private def box27686_14_gram852_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram852_run0.bind (run row27686Orientation.signs 4 0x93a8a39898a3a983))).map Grid.toRows)
private def box27686_14_gram852_run32 : Option (Grid 12) := box27686_14_gram852_run32Rows.map Grid.ofRows
private theorem box27686_14_gram852_run32_eq : (box27686_14_gram852_run0.bind (run row27686Orientation.signs 4 0x93a8a39898a3a983)) = box27686_14_gram852_run32 := by decide +kernel

private theorem box27686_14_gram852_run : box27686_14_gram850_right.bind (run row27686Orientation.signs 36 0x93a8a39898a3a983a341a490a940a084a983a07390738073a3418041a490a940974084a787a387938493a98397839873a0739871a3414031974087a39143a471a371437197417031) = box27686_14_gram852_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x93a8a39898a3a983a341a490a940a084a983a07390738073a3418041a490a940974084a787a387938493a98397839873a0739871a3414031974087a39143a471a371437197417031 box27686_14_gram852_run0_eq (box27686_14_gram852_run32_eq)

def box27686_14_gram852 : Tree 12 := .close 36 0x93a8a39898a3a983a341a490a940a084a983a07390738073a3418041a490a940974084a787a387938493a98397839873a0739871a3414031974087a39143a471a371437197417031
private theorem box27686_14_gram852_checked : box27686_14_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram850_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram852_run (by decide +kernel)

def box27686_14_gram850 : Tree 12 := .split 4 0x9140403191434371 1 7 (-102264373771162) box27686_14_gram851 box27686_14_gram852
private theorem box27686_14_gram850_checked : box27686_14_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram849_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram850_run box27686_14_gram850_left_eq box27686_14_gram850_right_eq box27686_14_gram851_checked box27686_14_gram852_checked

private def box27686_14_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram849_right.bind (run row27686Orientation.signs 5 0xa3419731403191434371))).map Grid.toRows)
private def box27686_14_gram853_run0 : Option (Grid 12) := box27686_14_gram853_run0Rows.map Grid.ofRows
private theorem box27686_14_gram853_run0_eq : (box27686_14_gram849_right.bind (run row27686Orientation.signs 5 0xa3419731403191434371)) = box27686_14_gram853_run0 := by decide +kernel

private theorem box27686_14_gram853_run : box27686_14_gram849_right.bind (run row27686Orientation.signs 5 0xa3419731403191434371) = box27686_14_gram853_run0 :=
  box27686_14_gram853_run0_eq

private def box27686_14_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram853_run0 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram853_left : Option (Grid 12) := box27686_14_gram853_leftRows.map Grid.ofRows
private theorem box27686_14_gram853_left_eq : splitChild? row27686Orientation.signs box27686_14_gram853_run0 0 0 1 7 (-102264373771162) false = box27686_14_gram853_left := by decide +kernel

private def box27686_14_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram853_run0 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram853_right : Option (Grid 12) := box27686_14_gram853_rightRows.map Grid.ofRows
private theorem box27686_14_gram853_right_eq : splitChild? row27686Orientation.signs box27686_14_gram853_run0 0 0 1 7 (-102264373771162) true = box27686_14_gram853_right := by decide +kernel

private def box27686_14_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram853_left.bind (run row27686Orientation.signs 11 0xa094a983a0739871a341974087a3a471a37143717031))).map Grid.toRows)
private def box27686_14_gram854_run0 : Option (Grid 12) := box27686_14_gram854_run0Rows.map Grid.ofRows
private theorem box27686_14_gram854_run0_eq : (box27686_14_gram853_left.bind (run row27686Orientation.signs 11 0xa094a983a0739871a341974087a3a471a37143717031)) = box27686_14_gram854_run0 := by decide +kernel

private theorem box27686_14_gram854_run : box27686_14_gram853_left.bind (run row27686Orientation.signs 11 0xa094a983a0739871a341974087a3a471a37143717031) = box27686_14_gram854_run0 :=
  box27686_14_gram854_run0_eq

def box27686_14_gram854 : Tree 12 := .close 11 0xa094a983a0739871a341974087a3a471a37143717031
private theorem box27686_14_gram854_checked : box27686_14_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram853_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram854_run (by decide +kernel)

private def box27686_14_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram853_right.bind (run row27686Orientation.signs 21 0xa91090a4a094a08491748493a98397839873a07380739871a3414031974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_14_gram855_run0 : Option (Grid 12) := box27686_14_gram855_run0Rows.map Grid.ofRows
private theorem box27686_14_gram855_run0_eq : (box27686_14_gram853_right.bind (run row27686Orientation.signs 21 0xa91090a4a094a08491748493a98397839873a07380739871a3414031974087a39143a471a37143717031)) = box27686_14_gram855_run0 := by decide +kernel

private theorem box27686_14_gram855_run : box27686_14_gram853_right.bind (run row27686Orientation.signs 21 0xa91090a4a094a08491748493a98397839873a07380739871a3414031974087a39143a471a37143717031) = box27686_14_gram855_run0 :=
  box27686_14_gram855_run0_eq

def box27686_14_gram855 : Tree 12 := .close 21 0xa91090a4a094a08491748493a98397839873a07380739871a3414031974087a39143a471a37143717031
private theorem box27686_14_gram855_checked : box27686_14_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram853_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram855_run (by decide +kernel)

def box27686_14_gram853 : Tree 12 := .split 5 0xa3419731403191434371 1 7 (-102264373771162) box27686_14_gram854 box27686_14_gram855
private theorem box27686_14_gram853_checked : box27686_14_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram849_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram853_run box27686_14_gram853_left_eq box27686_14_gram853_right_eq box27686_14_gram854_checked box27686_14_gram855_checked

def box27686_14_gram849 : Tree 12 := .split 1 0xa471 3 7 (27071641644031) box27686_14_gram850 box27686_14_gram853
private theorem box27686_14_gram849_checked : box27686_14_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram848_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram849_run box27686_14_gram849_left_eq box27686_14_gram849_right_eq box27686_14_gram850_checked box27686_14_gram853_checked

private def box27686_14_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram848_right.bind (run row27686Orientation.signs 5 0xa0519541a3415073a471))).map Grid.toRows)
private def box27686_14_gram856_run0 : Option (Grid 12) := box27686_14_gram856_run0Rows.map Grid.ofRows
private theorem box27686_14_gram856_run0_eq : (box27686_14_gram848_right.bind (run row27686Orientation.signs 5 0xa0519541a3415073a471)) = box27686_14_gram856_run0 := by decide +kernel

private theorem box27686_14_gram856_run : box27686_14_gram848_right.bind (run row27686Orientation.signs 5 0xa0519541a3415073a471) = box27686_14_gram856_run0 :=
  box27686_14_gram856_run0_eq

private def box27686_14_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram856_run0 0 0 3 7 (27071641644031) false).map Grid.toRows)
private def box27686_14_gram856_left : Option (Grid 12) := box27686_14_gram856_leftRows.map Grid.ofRows
private theorem box27686_14_gram856_left_eq : splitChild? row27686Orientation.signs box27686_14_gram856_run0 0 0 3 7 (27071641644031) false = box27686_14_gram856_left := by decide +kernel

private def box27686_14_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram856_run0 0 0 3 7 (27071641644031) true).map Grid.toRows)
private def box27686_14_gram856_right : Option (Grid 12) := box27686_14_gram856_rightRows.map Grid.ofRows
private theorem box27686_14_gram856_right_eq : splitChild? row27686Orientation.signs box27686_14_gram856_run0 0 0 3 7 (27071641644031) true = box27686_14_gram856_right := by decide +kernel

private def box27686_14_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram856_left.bind (run row27686Orientation.signs 4 0x403187a391434371))).map Grid.toRows)
private def box27686_14_gram857_run0 : Option (Grid 12) := box27686_14_gram857_run0Rows.map Grid.ofRows
private theorem box27686_14_gram857_run0_eq : (box27686_14_gram856_left.bind (run row27686Orientation.signs 4 0x403187a391434371)) = box27686_14_gram857_run0 := by decide +kernel

private theorem box27686_14_gram857_run : box27686_14_gram856_left.bind (run row27686Orientation.signs 4 0x403187a391434371) = box27686_14_gram857_run0 :=
  box27686_14_gram857_run0_eq

private def box27686_14_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram857_run0 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram857_left : Option (Grid 12) := box27686_14_gram857_leftRows.map Grid.ofRows
private theorem box27686_14_gram857_left_eq : splitChild? row27686Orientation.signs box27686_14_gram857_run0 0 0 1 7 (-102264373771162) false = box27686_14_gram857_left := by decide +kernel

private def box27686_14_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram857_run0 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram857_right : Option (Grid 12) := box27686_14_gram857_rightRows.map Grid.ofRows
private theorem box27686_14_gram857_right_eq : splitChild? row27686Orientation.signs box27686_14_gram857_run0 0 0 1 7 (-102264373771162) true = box27686_14_gram857_right := by decide +kernel

private def box27686_14_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram857_left.bind (run row27686Orientation.signs 14 0x984084a787938493403132709740981080739143a471437197417031))).map Grid.toRows)
private def box27686_14_gram858_run0 : Option (Grid 12) := box27686_14_gram858_run0Rows.map Grid.ofRows
private theorem box27686_14_gram858_run0_eq : (box27686_14_gram857_left.bind (run row27686Orientation.signs 14 0x984084a787938493403132709740981080739143a471437197417031)) = box27686_14_gram858_run0 := by decide +kernel

private theorem box27686_14_gram858_run : box27686_14_gram857_left.bind (run row27686Orientation.signs 14 0x984084a787938493403132709740981080739143a471437197417031) = box27686_14_gram858_run0 :=
  box27686_14_gram858_run0_eq

private def box27686_14_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram858_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram858_left : Option (Grid 12) := box27686_14_gram858_leftRows.map Grid.ofRows
private theorem box27686_14_gram858_left_eq : splitChild? row27686Orientation.signs box27686_14_gram858_run0 0 0 1 10 (148617386513093) false = box27686_14_gram858_left := by decide +kernel

private def box27686_14_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram858_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram858_right : Option (Grid 12) := box27686_14_gram858_rightRows.map Grid.ofRows
private theorem box27686_14_gram858_right_eq : splitChild? row27686Orientation.signs box27686_14_gram858_run0 0 0 1 10 (148617386513093) true = box27686_14_gram858_right := by decide +kernel

private def box27686_14_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram858_left.bind (run row27686Orientation.signs 7 0xa094a983a0739073a341a471a051))).map Grid.toRows)
private def box27686_14_gram859_run0 : Option (Grid 12) := box27686_14_gram859_run0Rows.map Grid.ofRows
private theorem box27686_14_gram859_run0_eq : (box27686_14_gram858_left.bind (run row27686Orientation.signs 7 0xa094a983a0739073a341a471a051)) = box27686_14_gram859_run0 := by decide +kernel

private theorem box27686_14_gram859_run : box27686_14_gram858_left.bind (run row27686Orientation.signs 7 0xa094a983a0739073a341a471a051) = box27686_14_gram859_run0 :=
  box27686_14_gram859_run0_eq

def box27686_14_gram859 : Tree 12 := .close 7 0xa094a983a0739073a341a471a051
private theorem box27686_14_gram859_checked : box27686_14_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram858_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram859_run (by decide +kernel)

private def box27686_14_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram858_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a2735273b3a9b398b7839873a9409740b79487a390a3a983a073a341a94075a1a471a051a041))).map Grid.toRows)
private def box27686_14_gram860_run0 : Option (Grid 12) := box27686_14_gram860_run0Rows.map Grid.ofRows
private theorem box27686_14_gram860_run0_eq : (box27686_14_gram858_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a2735273b3a9b398b7839873a9409740b79487a390a3a983a073a341a94075a1a471a051a041)) = box27686_14_gram860_run0 := by decide +kernel

private theorem box27686_14_gram860_run : box27686_14_gram858_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a2735273b3a9b398b7839873a9409740b79487a390a3a983a073a341a94075a1a471a051a041) = box27686_14_gram860_run0 :=
  box27686_14_gram860_run0_eq

def box27686_14_gram860 : Tree 12 := .close 22 0x52b6b2a3b573a2735273b3a9b398b7839873a9409740b79487a390a3a983a073a341a94075a1a471a051a041
private theorem box27686_14_gram860_checked : box27686_14_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram858_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram860_run (by decide +kernel)

def box27686_14_gram858 : Tree 12 := .split 14 0x984084a787938493403132709740981080739143a471437197417031 1 10 (148617386513093) box27686_14_gram859 box27686_14_gram860
private theorem box27686_14_gram858_checked : box27686_14_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram857_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram858_run box27686_14_gram858_left_eq box27686_14_gram858_right_eq box27686_14_gram859_checked box27686_14_gram860_checked

private def box27686_14_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram857_right.bind (run row27686Orientation.signs 19 0x984084a78793849392739073807398719740914087a35073a34140313270a471437197417031))).map Grid.toRows)
private def box27686_14_gram861_run0 : Option (Grid 12) := box27686_14_gram861_run0Rows.map Grid.ofRows
private theorem box27686_14_gram861_run0_eq : (box27686_14_gram857_right.bind (run row27686Orientation.signs 19 0x984084a78793849392739073807398719740914087a35073a34140313270a471437197417031)) = box27686_14_gram861_run0 := by decide +kernel

private theorem box27686_14_gram861_run : box27686_14_gram857_right.bind (run row27686Orientation.signs 19 0x984084a78793849392739073807398719740914087a35073a34140313270a471437197417031) = box27686_14_gram861_run0 :=
  box27686_14_gram861_run0_eq

private def box27686_14_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram861_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram861_left : Option (Grid 12) := box27686_14_gram861_leftRows.map Grid.ofRows
private theorem box27686_14_gram861_left_eq : splitChild? row27686Orientation.signs box27686_14_gram861_run0 0 0 1 10 (148617386513093) false = box27686_14_gram861_left := by decide +kernel

private def box27686_14_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram861_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram861_right : Option (Grid 12) := box27686_14_gram861_rightRows.map Grid.ofRows
private theorem box27686_14_gram861_right_eq : splitChild? row27686Orientation.signs box27686_14_gram861_run0 0 0 1 10 (148617386513093) true = box27686_14_gram861_right := by decide +kernel

private def box27686_14_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram861_left.bind (run row27686Orientation.signs 31 0x52b6b2a3ba83b573a273b792a34192a0a490a9409740b3a9b398b79497a392a390a3a9839873a27352735371a341a94087a3a07375a1a471a371a051a341))).map Grid.toRows)
private def box27686_14_gram862_run0 : Option (Grid 12) := box27686_14_gram862_run0Rows.map Grid.ofRows
private theorem box27686_14_gram862_run0_eq : (box27686_14_gram861_left.bind (run row27686Orientation.signs 31 0x52b6b2a3ba83b573a273b792a34192a0a490a9409740b3a9b398b79497a392a390a3a9839873a27352735371a341a94087a3a07375a1a471a371a051a341)) = box27686_14_gram862_run0 := by decide +kernel

private theorem box27686_14_gram862_run : box27686_14_gram861_left.bind (run row27686Orientation.signs 31 0x52b6b2a3ba83b573a273b792a34192a0a490a9409740b3a9b398b79497a392a390a3a9839873a27352735371a341a94087a3a07375a1a471a371a051a341) = box27686_14_gram862_run0 :=
  box27686_14_gram862_run0_eq

def box27686_14_gram862 : Tree 12 := .close 31 0x52b6b2a3ba83b573a273b792a34192a0a490a9409740b3a9b398b79497a392a390a3a9839873a27352735371a341a94087a3a07375a1a471a371a051a341
private theorem box27686_14_gram862_checked : box27686_14_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram861_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram862_run (by decide +kernel)

private def box27686_14_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram861_right.bind (run row27686Orientation.signs 5 0xa34161a5a67575a1a471))).map Grid.toRows)
private def box27686_14_gram863_run0 : Option (Grid 12) := box27686_14_gram863_run0Rows.map Grid.ofRows
private theorem box27686_14_gram863_run0_eq : (box27686_14_gram861_right.bind (run row27686Orientation.signs 5 0xa34161a5a67575a1a471)) = box27686_14_gram863_run0 := by decide +kernel

private theorem box27686_14_gram863_run : box27686_14_gram861_right.bind (run row27686Orientation.signs 5 0xa34161a5a67575a1a471) = box27686_14_gram863_run0 :=
  box27686_14_gram863_run0_eq

private def box27686_14_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram863_run0 0 0 3 7 (21088741284148) false).map Grid.toRows)
private def box27686_14_gram863_left : Option (Grid 12) := box27686_14_gram863_leftRows.map Grid.ofRows
private theorem box27686_14_gram863_left_eq : splitChild? row27686Orientation.signs box27686_14_gram863_run0 0 0 3 7 (21088741284148) false = box27686_14_gram863_left := by decide +kernel

private def box27686_14_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram863_run0 0 0 3 7 (21088741284148) true).map Grid.toRows)
private def box27686_14_gram863_right : Option (Grid 12) := box27686_14_gram863_rightRows.map Grid.ofRows
private theorem box27686_14_gram863_right_eq : splitChild? row27686Orientation.signs box27686_14_gram863_run0 0 0 3 7 (21088741284148) true = box27686_14_gram863_right := by decide +kernel

private def box27686_14_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram863_left.bind (run row27686Orientation.signs 32 0xa09696a5a695a965a693957363726072956276919671a6217621a9409740914096b861a592a398739173907376a2a621862192a0a940974061a587a3a2738273527381732173a0739073a3414031a621327087a387939873a2732173437170313270))).map Grid.toRows)
private def box27686_14_gram864_run0 : Option (Grid 12) := box27686_14_gram864_run0Rows.map Grid.ofRows
private theorem box27686_14_gram864_run0_eq : (box27686_14_gram863_left.bind (run row27686Orientation.signs 32 0xa09696a5a695a965a693957363726072956276919671a6217621a9409740914096b861a592a398739173907376a2a621862192a0a940974061a587a3a2738273527381732173a0739073a3414031a621327087a387939873a2732173437170313270)) = box27686_14_gram864_run0 := by decide +kernel

private def box27686_14_gram864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram864_run0.bind (run row27686Orientation.signs 17 0xa09696a5a695a965a693957363726072956276919671a6217621a9409740914096b8))).map Grid.toRows)
private def box27686_14_gram864_run32 : Option (Grid 12) := box27686_14_gram864_run32Rows.map Grid.ofRows
private theorem box27686_14_gram864_run32_eq : (box27686_14_gram864_run0.bind (run row27686Orientation.signs 17 0xa09696a5a695a965a693957363726072956276919671a6217621a9409740914096b8)) = box27686_14_gram864_run32 := by decide +kernel

private theorem box27686_14_gram864_run : box27686_14_gram863_left.bind (run row27686Orientation.signs 49 0xa09696a5a695a965a693957363726072956276919671a6217621a9409740914096b861a592a398739173907376a2a621862192a0a940974061a587a3a2738273527381732173a0739073a3414031a621327087a387939873a2732173437170313270) = box27686_14_gram864_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa09696a5a695a965a693957363726072956276919671a6217621a9409740914096b861a592a398739173907376a2a621862192a0a940974061a587a3a2738273527381732173a0739073a3414031a621327087a387939873a2732173437170313270 box27686_14_gram864_run0_eq (box27686_14_gram864_run32_eq)

def box27686_14_gram864 : Tree 12 := .close 49 0xa09696a5a695a965a693957363726072956276919671a6217621a9409740914096b861a592a398739173907376a2a621862192a0a940974061a587a3a2738273527381732173a0739073a3414031a621327087a387939873a2732173437170313270
private theorem box27686_14_gram864_checked : box27686_14_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram863_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram864_run (by decide +kernel)

private def box27686_14_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram863_right.bind (run row27686Orientation.signs 32 0x9762769196719761762192a09740914096b861a590a39873917376a2a6218621a940974061a587a392a390a3a983a273827381732173a073a6536352a34140313270a94087a3879398735273a0736372a3715371437170313270))).map Grid.toRows)
private def box27686_14_gram865_run0 : Option (Grid 12) := box27686_14_gram865_run0Rows.map Grid.ofRows
private theorem box27686_14_gram865_run0_eq : (box27686_14_gram863_right.bind (run row27686Orientation.signs 32 0x9762769196719761762192a09740914096b861a590a39873917376a2a6218621a940974061a587a392a390a3a983a273827381732173a073a6536352a34140313270a94087a3879398735273a0736372a3715371437170313270)) = box27686_14_gram865_run0 := by decide +kernel

private def box27686_14_gram865_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram865_run0.bind (run row27686Orientation.signs 13 0x9762769196719761762192a09740914096b861a590a398739173))).map Grid.toRows)
private def box27686_14_gram865_run32 : Option (Grid 12) := box27686_14_gram865_run32Rows.map Grid.ofRows
private theorem box27686_14_gram865_run32_eq : (box27686_14_gram865_run0.bind (run row27686Orientation.signs 13 0x9762769196719761762192a09740914096b861a590a398739173)) = box27686_14_gram865_run32 := by decide +kernel

private theorem box27686_14_gram865_run : box27686_14_gram863_right.bind (run row27686Orientation.signs 45 0x9762769196719761762192a09740914096b861a590a39873917376a2a6218621a940974061a587a392a390a3a983a273827381732173a073a6536352a34140313270a94087a3879398735273a0736372a3715371437170313270) = box27686_14_gram865_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x9762769196719761762192a09740914096b861a590a39873917376a2a6218621a940974061a587a392a390a3a983a273827381732173a073a6536352a34140313270a94087a3879398735273a0736372a3715371437170313270 box27686_14_gram865_run0_eq (box27686_14_gram865_run32_eq)

def box27686_14_gram865 : Tree 12 := .close 45 0x9762769196719761762192a09740914096b861a590a39873917376a2a6218621a940974061a587a392a390a3a983a273827381732173a073a6536352a34140313270a94087a3879398735273a0736372a3715371437170313270
private theorem box27686_14_gram865_checked : box27686_14_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram863_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram865_run (by decide +kernel)

def box27686_14_gram863 : Tree 12 := .split 5 0xa34161a5a67575a1a471 3 7 (21088741284148) box27686_14_gram864 box27686_14_gram865
private theorem box27686_14_gram863_checked : box27686_14_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram861_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram863_run box27686_14_gram863_left_eq box27686_14_gram863_right_eq box27686_14_gram864_checked box27686_14_gram865_checked

def box27686_14_gram861 : Tree 12 := .split 19 0x984084a78793849392739073807398719740914087a35073a34140313270a471437197417031 1 10 (148617386513093) box27686_14_gram862 box27686_14_gram863
private theorem box27686_14_gram861_checked : box27686_14_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram857_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram861_run box27686_14_gram861_left_eq box27686_14_gram861_right_eq box27686_14_gram862_checked box27686_14_gram863_checked

def box27686_14_gram857 : Tree 12 := .split 4 0x403187a391434371 1 7 (-102264373771162) box27686_14_gram858 box27686_14_gram861
private theorem box27686_14_gram857_checked : box27686_14_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram856_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram857_run box27686_14_gram857_left_eq box27686_14_gram857_right_eq box27686_14_gram858_checked box27686_14_gram861_checked

private def box27686_14_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram856_right.bind (run row27686Orientation.signs 5 0x87a39741a34191734371))).map Grid.toRows)
private def box27686_14_gram866_run0 : Option (Grid 12) := box27686_14_gram866_run0Rows.map Grid.ofRows
private theorem box27686_14_gram866_run0_eq : (box27686_14_gram856_right.bind (run row27686Orientation.signs 5 0x87a39741a34191734371)) = box27686_14_gram866_run0 := by decide +kernel

private theorem box27686_14_gram866_run : box27686_14_gram856_right.bind (run row27686Orientation.signs 5 0x87a39741a34191734371) = box27686_14_gram866_run0 :=
  box27686_14_gram866_run0_eq

private def box27686_14_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram866_run0 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram866_left : Option (Grid 12) := box27686_14_gram866_leftRows.map Grid.ofRows
private theorem box27686_14_gram866_left_eq : splitChild? row27686Orientation.signs box27686_14_gram866_run0 0 0 1 7 (-102264373771162) false = box27686_14_gram866_left := by decide +kernel

private def box27686_14_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram866_run0 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram866_right : Option (Grid 12) := box27686_14_gram866_rightRows.map Grid.ofRows
private theorem box27686_14_gram866_right_eq : splitChild? row27686Orientation.signs box27686_14_gram866_run0 0 0 1 7 (-102264373771162) true = box27686_14_gram866_right := by decide +kernel

private def box27686_14_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram866_left.bind (run row27686Orientation.signs 23 0xa940b398b783987390739840974084a787a387938493a073a3414031327097409810807350739143a47143717031))).map Grid.toRows)
private def box27686_14_gram867_run0 : Option (Grid 12) := box27686_14_gram867_run0Rows.map Grid.ofRows
private theorem box27686_14_gram867_run0_eq : (box27686_14_gram866_left.bind (run row27686Orientation.signs 23 0xa940b398b783987390739840974084a787a387938493a073a3414031327097409810807350739143a47143717031)) = box27686_14_gram867_run0 := by decide +kernel

private theorem box27686_14_gram867_run : box27686_14_gram866_left.bind (run row27686Orientation.signs 23 0xa940b398b783987390739840974084a787a387938493a073a3414031327097409810807350739143a47143717031) = box27686_14_gram867_run0 :=
  box27686_14_gram867_run0_eq

private def box27686_14_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram867_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram867_left : Option (Grid 12) := box27686_14_gram867_leftRows.map Grid.ofRows
private theorem box27686_14_gram867_left_eq : splitChild? row27686Orientation.signs box27686_14_gram867_run0 0 0 1 10 (148617386513093) false = box27686_14_gram867_left := by decide +kernel

private def box27686_14_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram867_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram867_right : Option (Grid 12) := box27686_14_gram867_rightRows.map Grid.ofRows
private theorem box27686_14_gram867_right_eq : splitChild? row27686Orientation.signs box27686_14_gram867_run0 0 0 1 10 (148617386513093) true = box27686_14_gram867_right := by decide +kernel

private def box27686_14_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram867_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341))).map Grid.toRows)
private def box27686_14_gram868_run0 : Option (Grid 12) := box27686_14_gram868_run0Rows.map Grid.ofRows
private theorem box27686_14_gram868_run0_eq : (box27686_14_gram867_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341)) = box27686_14_gram868_run0 := by decide +kernel

private theorem box27686_14_gram868_run : box27686_14_gram867_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341) = box27686_14_gram868_run0 :=
  box27686_14_gram868_run0_eq

def box27686_14_gram868 : Tree 12 := .close 4 0xa094a983a471a341
private theorem box27686_14_gram868_checked : box27686_14_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram867_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram868_run (by decide +kernel)

private def box27686_14_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram867_right.bind (run row27686Orientation.signs 16 0x52b6b2a3ba83b573a2735273a34132a0a490b3a9b794a983a27375a1a051a341))).map Grid.toRows)
private def box27686_14_gram869_run0 : Option (Grid 12) := box27686_14_gram869_run0Rows.map Grid.ofRows
private theorem box27686_14_gram869_run0_eq : (box27686_14_gram867_right.bind (run row27686Orientation.signs 16 0x52b6b2a3ba83b573a2735273a34132a0a490b3a9b794a983a27375a1a051a341)) = box27686_14_gram869_run0 := by decide +kernel

private theorem box27686_14_gram869_run : box27686_14_gram867_right.bind (run row27686Orientation.signs 16 0x52b6b2a3ba83b573a2735273a34132a0a490b3a9b794a983a27375a1a051a341) = box27686_14_gram869_run0 :=
  box27686_14_gram869_run0_eq

def box27686_14_gram869 : Tree 12 := .close 16 0x52b6b2a3ba83b573a2735273a34132a0a490b3a9b794a983a27375a1a051a341
private theorem box27686_14_gram869_checked : box27686_14_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram867_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram869_run (by decide +kernel)

def box27686_14_gram867 : Tree 12 := .split 23 0xa940b398b783987390739840974084a787a387938493a073a3414031327097409810807350739143a47143717031 1 10 (148617386513093) box27686_14_gram868 box27686_14_gram869
private theorem box27686_14_gram867_checked : box27686_14_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram866_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram867_run box27686_14_gram867_left_eq box27686_14_gram867_right_eq box27686_14_gram868_checked box27686_14_gram869_checked

private def box27686_14_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram866_right.bind (run row27686Orientation.signs 20 0xa94090739840974084a787a3849392732173a0735073a34140313270981080739143a47143717031))).map Grid.toRows)
private def box27686_14_gram870_run0 : Option (Grid 12) := box27686_14_gram870_run0Rows.map Grid.ofRows
private theorem box27686_14_gram870_run0_eq : (box27686_14_gram866_right.bind (run row27686Orientation.signs 20 0xa94090739840974084a787a3849392732173a0735073a34140313270981080739143a47143717031)) = box27686_14_gram870_run0 := by decide +kernel

private theorem box27686_14_gram870_run : box27686_14_gram866_right.bind (run row27686Orientation.signs 20 0xa94090739840974084a787a3849392732173a0735073a34140313270981080739143a47143717031) = box27686_14_gram870_run0 :=
  box27686_14_gram870_run0_eq

private def box27686_14_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram870_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram870_left : Option (Grid 12) := box27686_14_gram870_leftRows.map Grid.ofRows
private theorem box27686_14_gram870_left_eq : splitChild? row27686Orientation.signs box27686_14_gram870_run0 0 0 1 10 (148617386513093) false = box27686_14_gram870_left := by decide +kernel

private def box27686_14_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram870_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram870_right : Option (Grid 12) := box27686_14_gram870_rightRows.map Grid.ofRows
private theorem box27686_14_gram870_right_eq : splitChild? row27686Orientation.signs box27686_14_gram870_run0 0 0 1 10 (148617386513093) true = box27686_14_gram870_right := by decide +kernel

private def box27686_14_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram870_left.bind (run row27686Orientation.signs 14 0xa09490a3a9839873a073a341a49087a390a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_14_gram871_run0 : Option (Grid 12) := box27686_14_gram871_run0Rows.map Grid.ofRows
private theorem box27686_14_gram871_run0_eq : (box27686_14_gram870_left.bind (run row27686Orientation.signs 14 0xa09490a3a9839873a073a341a49087a390a3a983a073a471a051a341)) = box27686_14_gram871_run0 := by decide +kernel

private theorem box27686_14_gram871_run : box27686_14_gram870_left.bind (run row27686Orientation.signs 14 0xa09490a3a9839873a073a341a49087a390a3a983a073a471a051a341) = box27686_14_gram871_run0 :=
  box27686_14_gram871_run0_eq

def box27686_14_gram871 : Tree 12 := .close 14 0xa09490a3a9839873a073a341a49087a390a3a983a073a471a051a341
private theorem box27686_14_gram871_checked : box27686_14_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram870_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram871_run (by decide +kernel)

private def box27686_14_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram870_right.bind (run row27686Orientation.signs 32 0x97627691967197619261762196b896a561a5769296719571a651a621862192a061a5819398739573a273827391732173a62132a0a9409740914061a597a387a390a38793a983a273217376a2a341a62132a061a5a675a27375a1a471a051a341))).map Grid.toRows)
private def box27686_14_gram872_run0 : Option (Grid 12) := box27686_14_gram872_run0Rows.map Grid.ofRows
private theorem box27686_14_gram872_run0_eq : (box27686_14_gram870_right.bind (run row27686Orientation.signs 32 0x97627691967197619261762196b896a561a5769296719571a651a621862192a061a5819398739573a273827391732173a62132a0a9409740914061a597a387a390a38793a983a273217376a2a341a62132a061a5a675a27375a1a471a051a341)) = box27686_14_gram872_run0 := by decide +kernel

private def box27686_14_gram872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram872_run0.bind (run row27686Orientation.signs 16 0x97627691967197619261762196b896a561a5769296719571a651a621862192a0))).map Grid.toRows)
private def box27686_14_gram872_run32 : Option (Grid 12) := box27686_14_gram872_run32Rows.map Grid.ofRows
private theorem box27686_14_gram872_run32_eq : (box27686_14_gram872_run0.bind (run row27686Orientation.signs 16 0x97627691967197619261762196b896a561a5769296719571a651a621862192a0)) = box27686_14_gram872_run32 := by decide +kernel

private theorem box27686_14_gram872_run : box27686_14_gram870_right.bind (run row27686Orientation.signs 48 0x97627691967197619261762196b896a561a5769296719571a651a621862192a061a5819398739573a273827391732173a62132a0a9409740914061a597a387a390a38793a983a273217376a2a341a62132a061a5a675a27375a1a471a051a341) = box27686_14_gram872_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x97627691967197619261762196b896a561a5769296719571a651a621862192a061a5819398739573a273827391732173a62132a0a9409740914061a597a387a390a38793a983a273217376a2a341a62132a061a5a675a27375a1a471a051a341 box27686_14_gram872_run0_eq (box27686_14_gram872_run32_eq)

def box27686_14_gram872 : Tree 12 := .close 48 0x97627691967197619261762196b896a561a5769296719571a651a621862192a061a5819398739573a273827391732173a62132a0a9409740914061a597a387a390a38793a983a273217376a2a341a62132a061a5a675a27375a1a471a051a341
private theorem box27686_14_gram872_checked : box27686_14_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram870_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram872_run (by decide +kernel)

def box27686_14_gram870 : Tree 12 := .split 20 0xa94090739840974084a787a3849392732173a0735073a34140313270981080739143a47143717031 1 10 (148617386513093) box27686_14_gram871 box27686_14_gram872
private theorem box27686_14_gram870_checked : box27686_14_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram866_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram870_run box27686_14_gram870_left_eq box27686_14_gram870_right_eq box27686_14_gram871_checked box27686_14_gram872_checked

def box27686_14_gram866 : Tree 12 := .split 5 0x87a39741a34191734371 1 7 (-102264373771162) box27686_14_gram867 box27686_14_gram870
private theorem box27686_14_gram866_checked : box27686_14_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram856_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram866_run box27686_14_gram866_left_eq box27686_14_gram866_right_eq box27686_14_gram867_checked box27686_14_gram870_checked

def box27686_14_gram856 : Tree 12 := .split 5 0xa0519541a3415073a471 3 7 (27071641644031) box27686_14_gram857 box27686_14_gram866
private theorem box27686_14_gram856_checked : box27686_14_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram848_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram856_run box27686_14_gram856_left_eq box27686_14_gram856_right_eq box27686_14_gram857_checked box27686_14_gram866_checked

def box27686_14_gram848 : Tree 12 := .split 3 0x435154717031 1 10 (137029133327610) box27686_14_gram849 box27686_14_gram856
theorem box27686_14_gram848_checked : box27686_14_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram847_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram848_run box27686_14_gram848_left_eq box27686_14_gram848_right_eq box27686_14_gram849_checked box27686_14_gram856_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
