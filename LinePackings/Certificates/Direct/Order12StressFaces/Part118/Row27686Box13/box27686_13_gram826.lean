module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram825_left.bind (run row27686Orientation.signs 7 0x504192304351a9419541a4715471))).map Grid.toRows)
private def box27686_13_gram826_run0 : Option (Grid 12) := box27686_13_gram826_run0Rows.map Grid.ofRows
private theorem box27686_13_gram826_run0_eq : (box27686_13_gram825_left.bind (run row27686Orientation.signs 7 0x504192304351a9419541a4715471)) = box27686_13_gram826_run0 := by decide +kernel

private theorem box27686_13_gram826_run : box27686_13_gram825_left.bind (run row27686Orientation.signs 7 0x504192304351a9419541a4715471) = box27686_13_gram826_run0 :=
  box27686_13_gram826_run0_eq

private def box27686_13_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram826_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram826_left : Option (Grid 12) := box27686_13_gram826_leftRows.map Grid.ofRows
private theorem box27686_13_gram826_left_eq : splitChild? row27686Orientation.signs box27686_13_gram826_run0 0 0 1 10 (136710626180799) false = box27686_13_gram826_left := by decide +kernel

private def box27686_13_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram826_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram826_right : Option (Grid 12) := box27686_13_gram826_rightRows.map Grid.ofRows
private theorem box27686_13_gram826_right_eq : splitChild? row27686Orientation.signs box27686_13_gram826_run0 0 0 1 10 (136710626180799) true = box27686_13_gram826_right := by decide +kernel

private theorem box27686_13_gram827_run : box27686_13_gram826_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram826_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram826_left

private def box27686_13_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram826_left 0 0 3 7 (26675891256843) false).map Grid.toRows)
private def box27686_13_gram827_left : Option (Grid 12) := box27686_13_gram827_leftRows.map Grid.ofRows
private theorem box27686_13_gram827_left_eq : splitChild? row27686Orientation.signs box27686_13_gram826_left 0 0 3 7 (26675891256843) false = box27686_13_gram827_left := by decide +kernel

private def box27686_13_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram826_left 0 0 3 7 (26675891256843) true).map Grid.toRows)
private def box27686_13_gram827_right : Option (Grid 12) := box27686_13_gram827_rightRows.map Grid.ofRows
private theorem box27686_13_gram827_right_eq : splitChild? row27686Orientation.signs box27686_13_gram826_left 0 0 3 7 (26675891256843) true = box27686_13_gram827_right := by decide +kernel

private def box27686_13_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram827_left.bind (run row27686Orientation.signs 4 0x9140403191434371))).map Grid.toRows)
private def box27686_13_gram828_run0 : Option (Grid 12) := box27686_13_gram828_run0Rows.map Grid.ofRows
private theorem box27686_13_gram828_run0_eq : (box27686_13_gram827_left.bind (run row27686Orientation.signs 4 0x9140403191434371)) = box27686_13_gram828_run0 := by decide +kernel

private theorem box27686_13_gram828_run : box27686_13_gram827_left.bind (run row27686Orientation.signs 4 0x9140403191434371) = box27686_13_gram828_run0 :=
  box27686_13_gram828_run0_eq

private def box27686_13_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram828_run0 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram828_left : Option (Grid 12) := box27686_13_gram828_leftRows.map Grid.ofRows
private theorem box27686_13_gram828_left_eq : splitChild? row27686Orientation.signs box27686_13_gram828_run0 0 0 1 7 (-101878972027680) false = box27686_13_gram828_left := by decide +kernel

private def box27686_13_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram828_run0 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram828_right : Option (Grid 12) := box27686_13_gram828_rightRows.map Grid.ofRows
private theorem box27686_13_gram828_right_eq : splitChild? row27686Orientation.signs box27686_13_gram828_run0 0 0 1 7 (-101878972027680) true = box27686_13_gram828_right := by decide +kernel

private def box27686_13_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram828_left.bind (run row27686Orientation.signs 16 0xa094a0848493a9839873a07380739871a341974087a3a471a371437197417031))).map Grid.toRows)
private def box27686_13_gram829_run0 : Option (Grid 12) := box27686_13_gram829_run0Rows.map Grid.ofRows
private theorem box27686_13_gram829_run0_eq : (box27686_13_gram828_left.bind (run row27686Orientation.signs 16 0xa094a0848493a9839873a07380739871a341974087a3a471a371437197417031)) = box27686_13_gram829_run0 := by decide +kernel

private theorem box27686_13_gram829_run : box27686_13_gram828_left.bind (run row27686Orientation.signs 16 0xa094a0848493a9839873a07380739871a341974087a3a471a371437197417031) = box27686_13_gram829_run0 :=
  box27686_13_gram829_run0_eq

def box27686_13_gram829 : Tree 12 := .close 16 0xa094a0848493a9839873a07380739871a341974087a3a471a371437197417031
private theorem box27686_13_gram829_checked : box27686_13_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram828_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram829_run (by decide +kernel)

private def box27686_13_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram828_right.bind (run row27686Orientation.signs 32 0xa983a380a94080a4a094a084a98390738073a09180918471a341a490a9409740917487a38493a98397839873a0739871a3414031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_13_gram830_run0 : Option (Grid 12) := box27686_13_gram830_run0Rows.map Grid.ofRows
private theorem box27686_13_gram830_run0_eq : (box27686_13_gram828_right.bind (run row27686Orientation.signs 32 0xa983a380a94080a4a094a084a98390738073a09180918471a341a490a9409740917487a38493a98397839873a0739871a3414031974087a39143a471a371437197417031)) = box27686_13_gram830_run0 := by decide +kernel

private def box27686_13_gram830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram830_run0.bind (run row27686Orientation.signs 2 0xa983a380))).map Grid.toRows)
private def box27686_13_gram830_run32 : Option (Grid 12) := box27686_13_gram830_run32Rows.map Grid.ofRows
private theorem box27686_13_gram830_run32_eq : (box27686_13_gram830_run0.bind (run row27686Orientation.signs 2 0xa983a380)) = box27686_13_gram830_run32 := by decide +kernel

private theorem box27686_13_gram830_run : box27686_13_gram828_right.bind (run row27686Orientation.signs 34 0xa983a380a94080a4a094a084a98390738073a09180918471a341a490a9409740917487a38493a98397839873a0739871a3414031974087a39143a471a371437197417031) = box27686_13_gram830_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa983a380a94080a4a094a084a98390738073a09180918471a341a490a9409740917487a38493a98397839873a0739871a3414031974087a39143a471a371437197417031 box27686_13_gram830_run0_eq (box27686_13_gram830_run32_eq)

def box27686_13_gram830 : Tree 12 := .close 34 0xa983a380a94080a4a094a084a98390738073a09180918471a341a490a9409740917487a38493a98397839873a0739871a3414031974087a39143a471a371437197417031
private theorem box27686_13_gram830_checked : box27686_13_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram828_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram830_run (by decide +kernel)

def box27686_13_gram828 : Tree 12 := .split 4 0x9140403191434371 1 7 (-101878972027680) box27686_13_gram829 box27686_13_gram830
private theorem box27686_13_gram828_checked : box27686_13_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram827_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram828_run box27686_13_gram828_left_eq box27686_13_gram828_right_eq box27686_13_gram829_checked box27686_13_gram830_checked

private def box27686_13_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram827_right.bind (run row27686Orientation.signs 4 0x9731403191434371))).map Grid.toRows)
private def box27686_13_gram831_run0 : Option (Grid 12) := box27686_13_gram831_run0Rows.map Grid.ofRows
private theorem box27686_13_gram831_run0_eq : (box27686_13_gram827_right.bind (run row27686Orientation.signs 4 0x9731403191434371)) = box27686_13_gram831_run0 := by decide +kernel

private theorem box27686_13_gram831_run : box27686_13_gram827_right.bind (run row27686Orientation.signs 4 0x9731403191434371) = box27686_13_gram831_run0 :=
  box27686_13_gram831_run0_eq

private def box27686_13_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram831_run0 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram831_left : Option (Grid 12) := box27686_13_gram831_leftRows.map Grid.ofRows
private theorem box27686_13_gram831_left_eq : splitChild? row27686Orientation.signs box27686_13_gram831_run0 0 0 1 7 (-101878972027680) false = box27686_13_gram831_left := by decide +kernel

private def box27686_13_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram831_run0 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram831_right : Option (Grid 12) := box27686_13_gram831_rightRows.map Grid.ofRows
private theorem box27686_13_gram831_right_eq : splitChild? row27686Orientation.signs box27686_13_gram831_run0 0 0 1 7 (-101878972027680) true = box27686_13_gram831_right := by decide +kernel

private def box27686_13_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram831_left.bind (run row27686Orientation.signs 11 0xa094a983a0739871a341974087a3a471a37143717031))).map Grid.toRows)
private def box27686_13_gram832_run0 : Option (Grid 12) := box27686_13_gram832_run0Rows.map Grid.ofRows
private theorem box27686_13_gram832_run0_eq : (box27686_13_gram831_left.bind (run row27686Orientation.signs 11 0xa094a983a0739871a341974087a3a471a37143717031)) = box27686_13_gram832_run0 := by decide +kernel

private theorem box27686_13_gram832_run : box27686_13_gram831_left.bind (run row27686Orientation.signs 11 0xa094a983a0739871a341974087a3a471a37143717031) = box27686_13_gram832_run0 :=
  box27686_13_gram832_run0_eq

def box27686_13_gram832 : Tree 12 := .close 11 0xa094a983a0739871a341974087a3a471a37143717031
private theorem box27686_13_gram832_checked : box27686_13_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram831_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram832_run (by decide +kernel)

private def box27686_13_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram831_right.bind (run row27686Orientation.signs 21 0xa91090a4a094a08491748493a98397839873a07380739871a3414031974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_13_gram833_run0 : Option (Grid 12) := box27686_13_gram833_run0Rows.map Grid.ofRows
private theorem box27686_13_gram833_run0_eq : (box27686_13_gram831_right.bind (run row27686Orientation.signs 21 0xa91090a4a094a08491748493a98397839873a07380739871a3414031974087a39143a471a37143717031)) = box27686_13_gram833_run0 := by decide +kernel

private theorem box27686_13_gram833_run : box27686_13_gram831_right.bind (run row27686Orientation.signs 21 0xa91090a4a094a08491748493a98397839873a07380739871a3414031974087a39143a471a37143717031) = box27686_13_gram833_run0 :=
  box27686_13_gram833_run0_eq

def box27686_13_gram833 : Tree 12 := .close 21 0xa91090a4a094a08491748493a98397839873a07380739871a3414031974087a39143a471a37143717031
private theorem box27686_13_gram833_checked : box27686_13_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram831_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram833_run (by decide +kernel)

def box27686_13_gram831 : Tree 12 := .split 4 0x9731403191434371 1 7 (-101878972027680) box27686_13_gram832 box27686_13_gram833
private theorem box27686_13_gram831_checked : box27686_13_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram827_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram831_run box27686_13_gram831_left_eq box27686_13_gram831_right_eq box27686_13_gram832_checked box27686_13_gram833_checked

def box27686_13_gram827 : Tree 12 := .split 0 0x0 3 7 (26675891256843) box27686_13_gram828 box27686_13_gram831
private theorem box27686_13_gram827_checked : box27686_13_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram826_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram827_run box27686_13_gram827_left_eq box27686_13_gram827_right_eq box27686_13_gram828_checked box27686_13_gram831_checked

private def box27686_13_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram826_right.bind (run row27686Orientation.signs 2 0xa471a051))).map Grid.toRows)
private def box27686_13_gram834_run0 : Option (Grid 12) := box27686_13_gram834_run0Rows.map Grid.ofRows
private theorem box27686_13_gram834_run0_eq : (box27686_13_gram826_right.bind (run row27686Orientation.signs 2 0xa471a051)) = box27686_13_gram834_run0 := by decide +kernel

private theorem box27686_13_gram834_run : box27686_13_gram826_right.bind (run row27686Orientation.signs 2 0xa471a051) = box27686_13_gram834_run0 :=
  box27686_13_gram834_run0_eq

private def box27686_13_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram834_run0 0 0 3 7 (26675891256843) false).map Grid.toRows)
private def box27686_13_gram834_left : Option (Grid 12) := box27686_13_gram834_leftRows.map Grid.ofRows
private theorem box27686_13_gram834_left_eq : splitChild? row27686Orientation.signs box27686_13_gram834_run0 0 0 3 7 (26675891256843) false = box27686_13_gram834_left := by decide +kernel

private def box27686_13_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram834_run0 0 0 3 7 (26675891256843) true).map Grid.toRows)
private def box27686_13_gram834_right : Option (Grid 12) := box27686_13_gram834_rightRows.map Grid.ofRows
private theorem box27686_13_gram834_right_eq : splitChild? row27686Orientation.signs box27686_13_gram834_run0 0 0 3 7 (26675891256843) true = box27686_13_gram834_right := by decide +kernel

private def box27686_13_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram834_left.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_13_gram835_run0 : Option (Grid 12) := box27686_13_gram835_run0Rows.map Grid.ofRows
private theorem box27686_13_gram835_run0_eq : (box27686_13_gram834_left.bind (run row27686Orientation.signs 1 0x4371)) = box27686_13_gram835_run0 := by decide +kernel

private theorem box27686_13_gram835_run : box27686_13_gram834_left.bind (run row27686Orientation.signs 1 0x4371) = box27686_13_gram835_run0 :=
  box27686_13_gram835_run0_eq

private def box27686_13_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram835_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram835_left : Option (Grid 12) := box27686_13_gram835_leftRows.map Grid.ofRows
private theorem box27686_13_gram835_left_eq : splitChild? row27686Orientation.signs box27686_13_gram835_run0 0 0 1 10 (148321177565173) false = box27686_13_gram835_left := by decide +kernel

private def box27686_13_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram835_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram835_right : Option (Grid 12) := box27686_13_gram835_rightRows.map Grid.ofRows
private theorem box27686_13_gram835_right_eq : splitChild? row27686Orientation.signs box27686_13_gram835_run0 0 0 1 10 (148321177565173) true = box27686_13_gram835_right := by decide +kernel

private def box27686_13_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram835_left.bind (run row27686Orientation.signs 1 0xa341))).map Grid.toRows)
private def box27686_13_gram836_run0 : Option (Grid 12) := box27686_13_gram836_run0Rows.map Grid.ofRows
private theorem box27686_13_gram836_run0_eq : (box27686_13_gram835_left.bind (run row27686Orientation.signs 1 0xa341)) = box27686_13_gram836_run0 := by decide +kernel

private theorem box27686_13_gram836_run : box27686_13_gram835_left.bind (run row27686Orientation.signs 1 0xa341) = box27686_13_gram836_run0 :=
  box27686_13_gram836_run0_eq

private def box27686_13_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram836_run0 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram836_left : Option (Grid 12) := box27686_13_gram836_leftRows.map Grid.ofRows
private theorem box27686_13_gram836_left_eq : splitChild? row27686Orientation.signs box27686_13_gram836_run0 0 0 1 7 (-101878972027680) false = box27686_13_gram836_left := by decide +kernel

private def box27686_13_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram836_run0 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram836_right : Option (Grid 12) := box27686_13_gram836_rightRows.map Grid.ofRows
private theorem box27686_13_gram836_right_eq : splitChild? row27686Orientation.signs box27686_13_gram836_run0 0 0 1 7 (-101878972027680) true = box27686_13_gram836_right := by decide +kernel

private def box27686_13_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram836_left.bind (run row27686Orientation.signs 14 0xa094a983a051a3414031981080a3a07350739143a471a37143717031))).map Grid.toRows)
private def box27686_13_gram837_run0 : Option (Grid 12) := box27686_13_gram837_run0Rows.map Grid.ofRows
private theorem box27686_13_gram837_run0_eq : (box27686_13_gram836_left.bind (run row27686Orientation.signs 14 0xa094a983a051a3414031981080a3a07350739143a471a37143717031)) = box27686_13_gram837_run0 := by decide +kernel

private theorem box27686_13_gram837_run : box27686_13_gram836_left.bind (run row27686Orientation.signs 14 0xa094a983a051a3414031981080a3a07350739143a471a37143717031) = box27686_13_gram837_run0 :=
  box27686_13_gram837_run0_eq

def box27686_13_gram837 : Tree 12 := .close 14 0xa094a983a051a3414031981080a3a07350739143a471a37143717031
private theorem box27686_13_gram837_checked : box27686_13_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram836_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram837_run (by decide +kernel)

private def box27686_13_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram836_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573b79292a0b398b79498a392a3a98397839873a9409840974084a797a387a380a38493a2735273a341a04140313270a94075a1a47143717031))).map Grid.toRows)
private def box27686_13_gram838_run0 : Option (Grid 12) := box27686_13_gram838_run0Rows.map Grid.ofRows
private theorem box27686_13_gram838_run0_eq : (box27686_13_gram836_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573b79292a0b398b79498a392a3a98397839873a9409840974084a797a387a380a38493a2735273a341a04140313270a94075a1a47143717031)) = box27686_13_gram838_run0 := by decide +kernel

private theorem box27686_13_gram838_run : box27686_13_gram836_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573b79292a0b398b79498a392a3a98397839873a9409840974084a797a387a380a38493a2735273a341a04140313270a94075a1a47143717031) = box27686_13_gram838_run0 :=
  box27686_13_gram838_run0_eq

def box27686_13_gram838 : Tree 12 := .close 31 0x52b6b2a3b573b79292a0b398b79498a392a3a98397839873a9409840974084a797a387a380a38493a2735273a341a04140313270a94075a1a47143717031
private theorem box27686_13_gram838_checked : box27686_13_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram836_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram838_run (by decide +kernel)

def box27686_13_gram836 : Tree 12 := .split 1 0xa341 1 7 (-101878972027680) box27686_13_gram837 box27686_13_gram838
private theorem box27686_13_gram836_checked : box27686_13_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram835_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram836_run box27686_13_gram836_left_eq box27686_13_gram836_right_eq box27686_13_gram837_checked box27686_13_gram838_checked

private def box27686_13_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram835_right.bind (run row27686Orientation.signs 7 0x84a798a397a387a3a341a940a471))).map Grid.toRows)
private def box27686_13_gram839_run0 : Option (Grid 12) := box27686_13_gram839_run0Rows.map Grid.ofRows
private theorem box27686_13_gram839_run0_eq : (box27686_13_gram835_right.bind (run row27686Orientation.signs 7 0x84a798a397a387a3a341a940a471)) = box27686_13_gram839_run0 := by decide +kernel

private theorem box27686_13_gram839_run : box27686_13_gram835_right.bind (run row27686Orientation.signs 7 0x84a798a397a387a3a341a940a471) = box27686_13_gram839_run0 :=
  box27686_13_gram839_run0_eq

private def box27686_13_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram839_run0 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram839_left : Option (Grid 12) := box27686_13_gram839_leftRows.map Grid.ofRows
private theorem box27686_13_gram839_left_eq : splitChild? row27686Orientation.signs box27686_13_gram839_run0 0 0 1 7 (-101878972027680) false = box27686_13_gram839_left := by decide +kernel

private def box27686_13_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram839_run0 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram839_right : Option (Grid 12) := box27686_13_gram839_rightRows.map Grid.ofRows
private theorem box27686_13_gram839_right_eq : splitChild? row27686Orientation.signs box27686_13_gram839_run0 0 0 1 7 (-101878972027680) true = box27686_13_gram839_right := by decide +kernel

private def box27686_13_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram839_left.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a273527332a0b3a9b398b7839873a273a940974090a38793a983a051a34140313270a940984097408493a0738073507375a1a471847143717031))).map Grid.toRows)
private def box27686_13_gram840_run0 : Option (Grid 12) := box27686_13_gram840_run0Rows.map Grid.ofRows
private theorem box27686_13_gram840_run0_eq : (box27686_13_gram839_left.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a273527332a0b3a9b398b7839873a273a940974090a38793a983a051a34140313270a940984097408493a0738073507375a1a471847143717031)) = box27686_13_gram840_run0 := by decide +kernel

private def box27686_13_gram840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram840_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_13_gram840_run32 : Option (Grid 12) := box27686_13_gram840_run32Rows.map Grid.ofRows
private theorem box27686_13_gram840_run32_eq : (box27686_13_gram840_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_13_gram840_run32 := by decide +kernel

private theorem box27686_13_gram840_run : box27686_13_gram839_left.bind (run row27686Orientation.signs 33 0x52b6b2a3ba83b573a273527332a0b3a9b398b7839873a273a940974090a38793a983a051a34140313270a940984097408493a0738073507375a1a471847143717031) = box27686_13_gram840_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b2a3ba83b573a273527332a0b3a9b398b7839873a273a940974090a38793a983a051a34140313270a940984097408493a0738073507375a1a471847143717031 box27686_13_gram840_run0_eq (box27686_13_gram840_run32_eq)

def box27686_13_gram840 : Tree 12 := .close 33 0x52b6b2a3ba83b573a273527332a0b3a9b398b7839873a273a940974090a38793a983a051a34140313270a940984097408493a0738073507375a1a471847143717031
private theorem box27686_13_gram840_checked : box27686_13_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram839_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram840_run (by decide +kernel)

private def box27686_13_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram839_right.bind (run row27686Orientation.signs 15 0xa051503197405371a34140319840a6758493807375a1a471847143717031))).map Grid.toRows)
private def box27686_13_gram841_run0 : Option (Grid 12) := box27686_13_gram841_run0Rows.map Grid.ofRows
private theorem box27686_13_gram841_run0_eq : (box27686_13_gram839_right.bind (run row27686Orientation.signs 15 0xa051503197405371a34140319840a6758493807375a1a471847143717031)) = box27686_13_gram841_run0 := by decide +kernel

private theorem box27686_13_gram841_run : box27686_13_gram839_right.bind (run row27686Orientation.signs 15 0xa051503197405371a34140319840a6758493807375a1a471847143717031) = box27686_13_gram841_run0 :=
  box27686_13_gram841_run0_eq

private def box27686_13_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram841_run0 0 0 3 7 (20685956482503) false).map Grid.toRows)
private def box27686_13_gram841_left : Option (Grid 12) := box27686_13_gram841_leftRows.map Grid.ofRows
private theorem box27686_13_gram841_left_eq : splitChild? row27686Orientation.signs box27686_13_gram841_run0 0 0 3 7 (20685956482503) false = box27686_13_gram841_left := by decide +kernel

private def box27686_13_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram841_run0 0 0 3 7 (20685956482503) true).map Grid.toRows)
private def box27686_13_gram841_right : Option (Grid 12) := box27686_13_gram841_rightRows.map Grid.ofRows
private theorem box27686_13_gram841_right_eq : splitChild? row27686Orientation.signs box27686_13_gram841_run0 0 0 3 7 (20685956482503) true = box27686_13_gram841_right := by decide +kernel

private def box27686_13_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram841_left.bind (run row27686Orientation.signs 32 0x7062769160919761762160219740914096b861a598739173907376a2a6218621974061a58273817321739073a653635240313270974087a38793a27352736372a371437170313270))).map Grid.toRows)
private def box27686_13_gram842_run0 : Option (Grid 12) := box27686_13_gram842_run0Rows.map Grid.ofRows
private theorem box27686_13_gram842_run0_eq : (box27686_13_gram841_left.bind (run row27686Orientation.signs 32 0x7062769160919761762160219740914096b861a598739173907376a2a6218621974061a58273817321739073a653635240313270974087a38793a27352736372a371437170313270)) = box27686_13_gram842_run0 := by decide +kernel

private def box27686_13_gram842_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram842_run0.bind (run row27686Orientation.signs 4 0x7062769160919761))).map Grid.toRows)
private def box27686_13_gram842_run32 : Option (Grid 12) := box27686_13_gram842_run32Rows.map Grid.ofRows
private theorem box27686_13_gram842_run32_eq : (box27686_13_gram842_run0.bind (run row27686Orientation.signs 4 0x7062769160919761)) = box27686_13_gram842_run32 := by decide +kernel

private theorem box27686_13_gram842_run : box27686_13_gram841_left.bind (run row27686Orientation.signs 36 0x7062769160919761762160219740914096b861a598739173907376a2a6218621974061a58273817321739073a653635240313270974087a38793a27352736372a371437170313270) = box27686_13_gram842_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x7062769160919761762160219740914096b861a598739173907376a2a6218621974061a58273817321739073a653635240313270974087a38793a27352736372a371437170313270 box27686_13_gram842_run0_eq (box27686_13_gram842_run32_eq)

def box27686_13_gram842 : Tree 12 := .close 36 0x7062769160919761762160219740914096b861a598739173907376a2a6218621974061a58273817321739073a653635240313270974087a38793a27352736372a371437170313270
private theorem box27686_13_gram842_checked : box27686_13_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram841_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram842_run (by decide +kernel)

private def box27686_13_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram841_right.bind (run row27686Orientation.signs 32 0x70627691609197617621602196b861a59873917376a2a62186219740914061a587a390a3a983a273827381732173a073a6536352a34140313270a94087a3879352736372a3715371437170313270))).map Grid.toRows)
private def box27686_13_gram843_run0 : Option (Grid 12) := box27686_13_gram843_run0Rows.map Grid.ofRows
private theorem box27686_13_gram843_run0_eq : (box27686_13_gram841_right.bind (run row27686Orientation.signs 32 0x70627691609197617621602196b861a59873917376a2a62186219740914061a587a390a3a983a273827381732173a073a6536352a34140313270a94087a3879352736372a3715371437170313270)) = box27686_13_gram843_run0 := by decide +kernel

private def box27686_13_gram843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram843_run0.bind (run row27686Orientation.signs 7 0x70627691609197617621602196b8))).map Grid.toRows)
private def box27686_13_gram843_run32 : Option (Grid 12) := box27686_13_gram843_run32Rows.map Grid.ofRows
private theorem box27686_13_gram843_run32_eq : (box27686_13_gram843_run0.bind (run row27686Orientation.signs 7 0x70627691609197617621602196b8)) = box27686_13_gram843_run32 := by decide +kernel

private theorem box27686_13_gram843_run : box27686_13_gram841_right.bind (run row27686Orientation.signs 39 0x70627691609197617621602196b861a59873917376a2a62186219740914061a587a390a3a983a273827381732173a073a6536352a34140313270a94087a3879352736372a3715371437170313270) = box27686_13_gram843_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x70627691609197617621602196b861a59873917376a2a62186219740914061a587a390a3a983a273827381732173a073a6536352a34140313270a94087a3879352736372a3715371437170313270 box27686_13_gram843_run0_eq (box27686_13_gram843_run32_eq)

def box27686_13_gram843 : Tree 12 := .close 39 0x70627691609197617621602196b861a59873917376a2a62186219740914061a587a390a3a983a273827381732173a073a6536352a34140313270a94087a3879352736372a3715371437170313270
private theorem box27686_13_gram843_checked : box27686_13_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram841_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram843_run (by decide +kernel)

def box27686_13_gram841 : Tree 12 := .split 15 0xa051503197405371a34140319840a6758493807375a1a471847143717031 3 7 (20685956482503) box27686_13_gram842 box27686_13_gram843
private theorem box27686_13_gram841_checked : box27686_13_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram839_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram841_run box27686_13_gram841_left_eq box27686_13_gram841_right_eq box27686_13_gram842_checked box27686_13_gram843_checked

def box27686_13_gram839 : Tree 12 := .split 7 0x84a798a397a387a3a341a940a471 1 7 (-101878972027680) box27686_13_gram840 box27686_13_gram841
private theorem box27686_13_gram839_checked : box27686_13_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram835_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram839_run box27686_13_gram839_left_eq box27686_13_gram839_right_eq box27686_13_gram840_checked box27686_13_gram841_checked

def box27686_13_gram835 : Tree 12 := .split 1 0x4371 1 10 (148321177565173) box27686_13_gram836 box27686_13_gram839
private theorem box27686_13_gram835_checked : box27686_13_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram834_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram835_run box27686_13_gram835_left_eq box27686_13_gram835_right_eq box27686_13_gram836_checked box27686_13_gram839_checked

private def box27686_13_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram834_right.bind (run row27686Orientation.signs 16 0x849398a391738073a940974087a3a0739741a341403191735073914343717031))).map Grid.toRows)
private def box27686_13_gram844_run0 : Option (Grid 12) := box27686_13_gram844_run0Rows.map Grid.ofRows
private theorem box27686_13_gram844_run0_eq : (box27686_13_gram834_right.bind (run row27686Orientation.signs 16 0x849398a391738073a940974087a3a0739741a341403191735073914343717031)) = box27686_13_gram844_run0 := by decide +kernel

private theorem box27686_13_gram844_run : box27686_13_gram834_right.bind (run row27686Orientation.signs 16 0x849398a391738073a940974087a3a0739741a341403191735073914343717031) = box27686_13_gram844_run0 :=
  box27686_13_gram844_run0_eq

private def box27686_13_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram844_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram844_left : Option (Grid 12) := box27686_13_gram844_leftRows.map Grid.ofRows
private theorem box27686_13_gram844_left_eq : splitChild? row27686Orientation.signs box27686_13_gram844_run0 0 0 1 10 (148321177565173) false = box27686_13_gram844_left := by decide +kernel

private def box27686_13_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram844_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram844_right : Option (Grid 12) := box27686_13_gram844_rightRows.map Grid.ofRows
private theorem box27686_13_gram844_right_eq : splitChild? row27686Orientation.signs box27686_13_gram844_run0 0 0 1 10 (148321177565173) true = box27686_13_gram844_right := by decide +kernel

private def box27686_13_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram844_left.bind (run row27686Orientation.signs 30 0x90a3a983a073a341a490a940a983a341a490984084a790a387938493a9838073a940984084a787a38493a0738073a341984084a787a3a471a051a341))).map Grid.toRows)
private def box27686_13_gram845_run0 : Option (Grid 12) := box27686_13_gram845_run0Rows.map Grid.ofRows
private theorem box27686_13_gram845_run0_eq : (box27686_13_gram844_left.bind (run row27686Orientation.signs 30 0x90a3a983a073a341a490a940a983a341a490984084a790a387938493a9838073a940984084a787a38493a0738073a341984084a787a3a471a051a341)) = box27686_13_gram845_run0 := by decide +kernel

private theorem box27686_13_gram845_run : box27686_13_gram844_left.bind (run row27686Orientation.signs 30 0x90a3a983a073a341a490a940a983a341a490984084a790a387938493a9838073a940984084a787a38493a0738073a341984084a787a3a471a051a341) = box27686_13_gram845_run0 :=
  box27686_13_gram845_run0_eq

private def box27686_13_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram845_run0 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram845_left : Option (Grid 12) := box27686_13_gram845_leftRows.map Grid.ofRows
private theorem box27686_13_gram845_left_eq : splitChild? row27686Orientation.signs box27686_13_gram845_run0 0 0 1 7 (-101878972027680) false = box27686_13_gram845_left := by decide +kernel

private def box27686_13_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram845_run0 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram845_right : Option (Grid 12) := box27686_13_gram845_rightRows.map Grid.ofRows
private theorem box27686_13_gram845_right_eq : splitChild? row27686Orientation.signs box27686_13_gram845_run0 0 0 1 7 (-101878972027680) true = box27686_13_gram845_right := by decide +kernel

private def box27686_13_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram845_left.bind (run row27686Orientation.signs 14 0x431043a940a9a09490a3a983a073a471a3714371a3417031a490a940))).map Grid.toRows)
private def box27686_13_gram846_run0 : Option (Grid 12) := box27686_13_gram846_run0Rows.map Grid.ofRows
private theorem box27686_13_gram846_run0_eq : (box27686_13_gram845_left.bind (run row27686Orientation.signs 14 0x431043a940a9a09490a3a983a073a471a3714371a3417031a490a940)) = box27686_13_gram846_run0 := by decide +kernel

private theorem box27686_13_gram846_run : box27686_13_gram845_left.bind (run row27686Orientation.signs 14 0x431043a940a9a09490a3a983a073a471a3714371a3417031a490a940) = box27686_13_gram846_run0 :=
  box27686_13_gram846_run0_eq

def box27686_13_gram846 : Tree 12 := .close 14 0x431043a940a9a09490a3a983a073a471a3714371a3417031a490a940
private theorem box27686_13_gram846_checked : box27686_13_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram845_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram846_run (by decide +kernel)

private def box27686_13_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram845_right.bind (run row27686Orientation.signs 10 0xa09490a3a983a073a3414031a940a47143717031))).map Grid.toRows)
private def box27686_13_gram847_run0 : Option (Grid 12) := box27686_13_gram847_run0Rows.map Grid.ofRows
private theorem box27686_13_gram847_run0_eq : (box27686_13_gram845_right.bind (run row27686Orientation.signs 10 0xa09490a3a983a073a3414031a940a47143717031)) = box27686_13_gram847_run0 := by decide +kernel

private theorem box27686_13_gram847_run : box27686_13_gram845_right.bind (run row27686Orientation.signs 10 0xa09490a3a983a073a3414031a940a47143717031) = box27686_13_gram847_run0 :=
  box27686_13_gram847_run0_eq

def box27686_13_gram847 : Tree 12 := .close 10 0xa09490a3a983a073a3414031a940a47143717031
private theorem box27686_13_gram847_checked : box27686_13_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram845_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram847_run (by decide +kernel)

def box27686_13_gram845 : Tree 12 := .split 30 0x90a3a983a073a341a490a940a983a341a490984084a790a387938493a9838073a940984084a787a38493a0738073a341984084a787a3a471a051a341 1 7 (-101878972027680) box27686_13_gram846 box27686_13_gram847
private theorem box27686_13_gram845_checked : box27686_13_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram844_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram845_run box27686_13_gram845_left_eq box27686_13_gram845_right_eq box27686_13_gram846_checked box27686_13_gram847_checked

private def box27686_13_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram844_right.bind (run row27686Orientation.signs 32 0x61a5217376a2a651a62161a5a62161a5a273a62161a5a62132a061a5a621a2738273217332a0984084a761a587938493a27332a0984084a787938493a273807332a098408493a27332a0984084a787a3a273a34132a0a273a471a051a341))).map Grid.toRows)
private def box27686_13_gram848_run0 : Option (Grid 12) := box27686_13_gram848_run0Rows.map Grid.ofRows
private theorem box27686_13_gram848_run0_eq : (box27686_13_gram844_right.bind (run row27686Orientation.signs 32 0x61a5217376a2a651a62161a5a62161a5a273a62161a5a62132a061a5a621a2738273217332a0984084a761a587938493a27332a0984084a787938493a273807332a098408493a27332a0984084a787a3a273a34132a0a273a471a051a341)) = box27686_13_gram848_run0 := by decide +kernel

private def box27686_13_gram848_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram848_run0.bind (run row27686Orientation.signs 15 0x61a5217376a2a651a62161a5a62161a5a273a62161a5a62132a061a5a621))).map Grid.toRows)
private def box27686_13_gram848_run32 : Option (Grid 12) := box27686_13_gram848_run32Rows.map Grid.ofRows
private theorem box27686_13_gram848_run32_eq : (box27686_13_gram848_run0.bind (run row27686Orientation.signs 15 0x61a5217376a2a651a62161a5a62161a5a273a62161a5a62132a061a5a621)) = box27686_13_gram848_run32 := by decide +kernel

private theorem box27686_13_gram848_run : box27686_13_gram844_right.bind (run row27686Orientation.signs 47 0x61a5217376a2a651a62161a5a62161a5a273a62161a5a62132a061a5a621a2738273217332a0984084a761a587938493a27332a0984084a787938493a273807332a098408493a27332a0984084a787a3a273a34132a0a273a471a051a341) = box27686_13_gram848_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x61a5217376a2a651a62161a5a62161a5a273a62161a5a62132a061a5a621a2738273217332a0984084a761a587938493a27332a0984084a787938493a273807332a098408493a27332a0984084a787a3a273a34132a0a273a471a051a341 box27686_13_gram848_run0_eq (box27686_13_gram848_run32_eq)

private def box27686_13_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram848_run32 0 0 1 7 (-101878972027680) false).map Grid.toRows)
private def box27686_13_gram848_left : Option (Grid 12) := box27686_13_gram848_leftRows.map Grid.ofRows
private theorem box27686_13_gram848_left_eq : splitChild? row27686Orientation.signs box27686_13_gram848_run32 0 0 1 7 (-101878972027680) false = box27686_13_gram848_left := by decide +kernel

private def box27686_13_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram848_run32 0 0 1 7 (-101878972027680) true).map Grid.toRows)
private def box27686_13_gram848_right : Option (Grid 12) := box27686_13_gram848_rightRows.map Grid.ofRows
private theorem box27686_13_gram848_right_eq : splitChild? row27686Orientation.signs box27686_13_gram848_run32 0 0 1 7 (-101878972027680) true = box27686_13_gram848_right := by decide +kernel

private def box27686_13_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram848_left.bind (run row27686Orientation.signs 24 0x61a996b898b696a561a5917497a395a3a983987395735371a651a341a6218621a94097402173a07375a1a47143717031))).map Grid.toRows)
private def box27686_13_gram849_run0 : Option (Grid 12) := box27686_13_gram849_run0Rows.map Grid.ofRows
private theorem box27686_13_gram849_run0_eq : (box27686_13_gram848_left.bind (run row27686Orientation.signs 24 0x61a996b898b696a561a5917497a395a3a983987395735371a651a341a6218621a94097402173a07375a1a47143717031)) = box27686_13_gram849_run0 := by decide +kernel

private theorem box27686_13_gram849_run : box27686_13_gram848_left.bind (run row27686Orientation.signs 24 0x61a996b898b696a561a5917497a395a3a983987395735371a651a341a6218621a94097402173a07375a1a47143717031) = box27686_13_gram849_run0 :=
  box27686_13_gram849_run0_eq

def box27686_13_gram849 : Tree 12 := .close 24 0x61a996b898b696a561a5917497a395a3a983987395735371a651a341a6218621a94097402173a07375a1a47143717031
private theorem box27686_13_gram849_checked : box27686_13_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram848_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram849_run (by decide +kernel)

private def box27686_13_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram848_right.bind (run row27686Orientation.signs 32 0x76327691976132a0914063a996b898b661a597a390a3a9839873a2739671a651a3414031a6218621a9409840974086b984a761a582732173a07391439671a4716371437182617031a621762132a0))).map Grid.toRows)
private def box27686_13_gram850_run0 : Option (Grid 12) := box27686_13_gram850_run0Rows.map Grid.ofRows
private theorem box27686_13_gram850_run0_eq : (box27686_13_gram848_right.bind (run row27686Orientation.signs 32 0x76327691976132a0914063a996b898b661a597a390a3a9839873a2739671a651a3414031a6218621a9409840974086b984a761a582732173a07391439671a4716371437182617031a621762132a0)) = box27686_13_gram850_run0 := by decide +kernel

private def box27686_13_gram850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram850_run0.bind (run row27686Orientation.signs 7 0x76327691976132a0914063a996b8))).map Grid.toRows)
private def box27686_13_gram850_run32 : Option (Grid 12) := box27686_13_gram850_run32Rows.map Grid.ofRows
private theorem box27686_13_gram850_run32_eq : (box27686_13_gram850_run0.bind (run row27686Orientation.signs 7 0x76327691976132a0914063a996b8)) = box27686_13_gram850_run32 := by decide +kernel

private theorem box27686_13_gram850_run : box27686_13_gram848_right.bind (run row27686Orientation.signs 39 0x76327691976132a0914063a996b898b661a597a390a3a9839873a2739671a651a3414031a6218621a9409840974086b984a761a582732173a07391439671a4716371437182617031a621762132a0) = box27686_13_gram850_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x76327691976132a0914063a996b898b661a597a390a3a9839873a2739671a651a3414031a6218621a9409840974086b984a761a582732173a07391439671a4716371437182617031a621762132a0 box27686_13_gram850_run0_eq (box27686_13_gram850_run32_eq)

def box27686_13_gram850 : Tree 12 := .close 39 0x76327691976132a0914063a996b898b661a597a390a3a9839873a2739671a651a3414031a6218621a9409840974086b984a761a582732173a07391439671a4716371437182617031a621762132a0
private theorem box27686_13_gram850_checked : box27686_13_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram848_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram850_run (by decide +kernel)

def box27686_13_gram848 : Tree 12 := .split 47 0x61a5217376a2a651a62161a5a62161a5a273a62161a5a62132a061a5a621a2738273217332a0984084a761a587938493a27332a0984084a787938493a273807332a098408493a27332a0984084a787a3a273a34132a0a273a471a051a341 1 7 (-101878972027680) box27686_13_gram849 box27686_13_gram850
private theorem box27686_13_gram848_checked : box27686_13_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram844_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram848_run box27686_13_gram848_left_eq box27686_13_gram848_right_eq box27686_13_gram849_checked box27686_13_gram850_checked

def box27686_13_gram844 : Tree 12 := .split 16 0x849398a391738073a940974087a3a0739741a341403191735073914343717031 1 10 (148321177565173) box27686_13_gram845 box27686_13_gram848
private theorem box27686_13_gram844_checked : box27686_13_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram834_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram844_run box27686_13_gram844_left_eq box27686_13_gram844_right_eq box27686_13_gram845_checked box27686_13_gram848_checked

def box27686_13_gram834 : Tree 12 := .split 2 0xa471a051 3 7 (26675891256843) box27686_13_gram835 box27686_13_gram844
private theorem box27686_13_gram834_checked : box27686_13_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram826_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram834_run box27686_13_gram834_left_eq box27686_13_gram834_right_eq box27686_13_gram835_checked box27686_13_gram844_checked

def box27686_13_gram826 : Tree 12 := .split 7 0x504192304351a9419541a4715471 1 10 (136710626180799) box27686_13_gram827 box27686_13_gram834
theorem box27686_13_gram826_checked : box27686_13_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram825_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram826_run box27686_13_gram826_left_eq box27686_13_gram826_right_eq box27686_13_gram827_checked box27686_13_gram834_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
