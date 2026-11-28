module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram807_left.bind (run row27686Orientation.signs 7 0x95414375a974a471547197417031))).map Grid.toRows)
private def box27686_12_gram808_run0 : Option (Grid 12) := box27686_12_gram808_run0Rows.map Grid.ofRows
private theorem box27686_12_gram808_run0_eq : (box27686_12_gram807_left.bind (run row27686Orientation.signs 7 0x95414375a974a471547197417031)) = box27686_12_gram808_run0 := by decide +kernel

private theorem box27686_12_gram808_run : box27686_12_gram807_left.bind (run row27686Orientation.signs 7 0x95414375a974a471547197417031) = box27686_12_gram808_run0 :=
  box27686_12_gram808_run0_eq

private def box27686_12_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram808_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram808_left : Option (Grid 12) := box27686_12_gram808_leftRows.map Grid.ofRows
private theorem box27686_12_gram808_left_eq : splitChild? row27686Orientation.signs box27686_12_gram808_run0 0 0 1 10 (136392300865726) false = box27686_12_gram808_left := by decide +kernel

private def box27686_12_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram808_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram808_right : Option (Grid 12) := box27686_12_gram808_rightRows.map Grid.ofRows
private theorem box27686_12_gram808_right_eq : splitChild? row27686Orientation.signs box27686_12_gram808_run0 0 0 1 10 (136392300865726) true = box27686_12_gram808_right := by decide +kernel

private def box27686_12_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram808_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_12_gram809_run0 : Option (Grid 12) := box27686_12_gram809_run0Rows.map Grid.ofRows
private theorem box27686_12_gram809_run0_eq : (box27686_12_gram808_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_12_gram809_run0 := by decide +kernel

private theorem box27686_12_gram809_run : box27686_12_gram808_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_12_gram809_run0 :=
  box27686_12_gram809_run0_eq

private def box27686_12_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram809_run0 0 0 3 7 (26281139228100) false).map Grid.toRows)
private def box27686_12_gram809_left : Option (Grid 12) := box27686_12_gram809_leftRows.map Grid.ofRows
private theorem box27686_12_gram809_left_eq : splitChild? row27686Orientation.signs box27686_12_gram809_run0 0 0 3 7 (26281139228100) false = box27686_12_gram809_left := by decide +kernel

private def box27686_12_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram809_run0 0 0 3 7 (26281139228100) true).map Grid.toRows)
private def box27686_12_gram809_right : Option (Grid 12) := box27686_12_gram809_rightRows.map Grid.ofRows
private theorem box27686_12_gram809_right_eq : splitChild? row27686Orientation.signs box27686_12_gram809_run0 0 0 3 7 (26281139228100) true = box27686_12_gram809_right := by decide +kernel

private def box27686_12_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram809_left.bind (run row27686Orientation.signs 3 0x914040314371))).map Grid.toRows)
private def box27686_12_gram810_run0 : Option (Grid 12) := box27686_12_gram810_run0Rows.map Grid.ofRows
private theorem box27686_12_gram810_run0_eq : (box27686_12_gram809_left.bind (run row27686Orientation.signs 3 0x914040314371)) = box27686_12_gram810_run0 := by decide +kernel

private theorem box27686_12_gram810_run : box27686_12_gram809_left.bind (run row27686Orientation.signs 3 0x914040314371) = box27686_12_gram810_run0 :=
  box27686_12_gram810_run0_eq

private def box27686_12_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram810_run0 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram810_left : Option (Grid 12) := box27686_12_gram810_leftRows.map Grid.ofRows
private theorem box27686_12_gram810_left_eq : splitChild? row27686Orientation.signs box27686_12_gram810_run0 0 0 1 7 (-101493843031803) false = box27686_12_gram810_left := by decide +kernel

private def box27686_12_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram810_run0 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram810_right : Option (Grid 12) := box27686_12_gram810_rightRows.map Grid.ofRows
private theorem box27686_12_gram810_right_eq : splitChild? row27686Orientation.signs box27686_12_gram810_run0 0 0 1 7 (-101493843031803) true = box27686_12_gram810_right := by decide +kernel

private def box27686_12_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram810_left.bind (run row27686Orientation.signs 17 0xa094a0848493a9839873a073907380739871974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_12_gram811_run0 : Option (Grid 12) := box27686_12_gram811_run0Rows.map Grid.ofRows
private theorem box27686_12_gram811_run0_eq : (box27686_12_gram810_left.bind (run row27686Orientation.signs 17 0xa094a0848493a9839873a073907380739871974087a39143a471a371437197417031)) = box27686_12_gram811_run0 := by decide +kernel

private theorem box27686_12_gram811_run : box27686_12_gram810_left.bind (run row27686Orientation.signs 17 0xa094a0848493a9839873a073907380739871974087a39143a471a371437197417031) = box27686_12_gram811_run0 :=
  box27686_12_gram811_run0_eq

def box27686_12_gram811 : Tree 12 := .close 17 0xa094a0848493a9839873a073907380739871974087a39143a471a371437197417031
private theorem box27686_12_gram811_checked : box27686_12_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram810_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram811_run (by decide +kernel)

private def box27686_12_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram810_right.bind (run row27686Orientation.signs 32 0x40a940a8a094a0848493a9839873a0739073807380918471a341a4909740917497a387a3a9838473a0739871a34197314031a94087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_12_gram812_run0 : Option (Grid 12) := box27686_12_gram812_run0Rows.map Grid.ofRows
private theorem box27686_12_gram812_run0_eq : (box27686_12_gram810_right.bind (run row27686Orientation.signs 32 0x40a940a8a094a0848493a9839873a0739073807380918471a341a4909740917497a387a3a9838473a0739871a34197314031a94087a3a0739143a471a37143717031)) = box27686_12_gram812_run0 := by decide +kernel

private def box27686_12_gram812_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram812_run0.bind (run row27686Orientation.signs 1 0x40a9))).map Grid.toRows)
private def box27686_12_gram812_run32 : Option (Grid 12) := box27686_12_gram812_run32Rows.map Grid.ofRows
private theorem box27686_12_gram812_run32_eq : (box27686_12_gram812_run0.bind (run row27686Orientation.signs 1 0x40a9)) = box27686_12_gram812_run32 := by decide +kernel

private theorem box27686_12_gram812_run : box27686_12_gram810_right.bind (run row27686Orientation.signs 33 0x40a940a8a094a0848493a9839873a0739073807380918471a341a4909740917497a387a3a9838473a0739871a34197314031a94087a3a0739143a471a37143717031) = box27686_12_gram812_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x40a940a8a094a0848493a9839873a0739073807380918471a341a4909740917497a387a3a9838473a0739871a34197314031a94087a3a0739143a471a37143717031 box27686_12_gram812_run0_eq (box27686_12_gram812_run32_eq)

def box27686_12_gram812 : Tree 12 := .close 33 0x40a940a8a094a0848493a9839873a0739073807380918471a341a4909740917497a387a3a9838473a0739871a34197314031a94087a3a0739143a471a37143717031
private theorem box27686_12_gram812_checked : box27686_12_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram810_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram812_run (by decide +kernel)

def box27686_12_gram810 : Tree 12 := .split 3 0x914040314371 1 7 (-101493843031803) box27686_12_gram811 box27686_12_gram812
private theorem box27686_12_gram810_checked : box27686_12_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram809_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram810_run box27686_12_gram810_left_eq box27686_12_gram810_right_eq box27686_12_gram811_checked box27686_12_gram812_checked

private def box27686_12_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram809_right.bind (run row27686Orientation.signs 5 0xa3419731403191434371))).map Grid.toRows)
private def box27686_12_gram813_run0 : Option (Grid 12) := box27686_12_gram813_run0Rows.map Grid.ofRows
private theorem box27686_12_gram813_run0_eq : (box27686_12_gram809_right.bind (run row27686Orientation.signs 5 0xa3419731403191434371)) = box27686_12_gram813_run0 := by decide +kernel

private theorem box27686_12_gram813_run : box27686_12_gram809_right.bind (run row27686Orientation.signs 5 0xa3419731403191434371) = box27686_12_gram813_run0 :=
  box27686_12_gram813_run0_eq

private def box27686_12_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram813_run0 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram813_left : Option (Grid 12) := box27686_12_gram813_leftRows.map Grid.ofRows
private theorem box27686_12_gram813_left_eq : splitChild? row27686Orientation.signs box27686_12_gram813_run0 0 0 1 7 (-101493843031803) false = box27686_12_gram813_left := by decide +kernel

private def box27686_12_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram813_run0 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram813_right : Option (Grid 12) := box27686_12_gram813_rightRows.map Grid.ofRows
private theorem box27686_12_gram813_right_eq : splitChild? row27686Orientation.signs box27686_12_gram813_run0 0 0 1 7 (-101493843031803) true = box27686_12_gram813_right := by decide +kernel

private def box27686_12_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram813_left.bind (run row27686Orientation.signs 13 0xa094a98398739740981087a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_12_gram814_run0 : Option (Grid 12) := box27686_12_gram814_run0Rows.map Grid.ofRows
private theorem box27686_12_gram814_run0_eq : (box27686_12_gram813_left.bind (run row27686Orientation.signs 13 0xa094a98398739740981087a380a3a0739143a471a37143717031)) = box27686_12_gram814_run0 := by decide +kernel

private theorem box27686_12_gram814_run : box27686_12_gram813_left.bind (run row27686Orientation.signs 13 0xa094a98398739740981087a380a3a0739143a471a37143717031) = box27686_12_gram814_run0 :=
  box27686_12_gram814_run0_eq

def box27686_12_gram814 : Tree 12 := .close 13 0xa094a98398739740981087a380a3a0739143a471a37143717031
private theorem box27686_12_gram814_checked : box27686_12_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram813_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram814_run (by decide +kernel)

private def box27686_12_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram813_right.bind (run row27686Orientation.signs 24 0x10a991a490a4a094a084917497a3a4938493a983a07380739871a3414031a940974087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_12_gram815_run0 : Option (Grid 12) := box27686_12_gram815_run0Rows.map Grid.ofRows
private theorem box27686_12_gram815_run0_eq : (box27686_12_gram813_right.bind (run row27686Orientation.signs 24 0x10a991a490a4a094a084917497a3a4938493a983a07380739871a3414031a940974087a3a0739143a471a37143717031)) = box27686_12_gram815_run0 := by decide +kernel

private theorem box27686_12_gram815_run : box27686_12_gram813_right.bind (run row27686Orientation.signs 24 0x10a991a490a4a094a084917497a3a4938493a983a07380739871a3414031a940974087a3a0739143a471a37143717031) = box27686_12_gram815_run0 :=
  box27686_12_gram815_run0_eq

def box27686_12_gram815 : Tree 12 := .close 24 0x10a991a490a4a094a084917497a3a4938493a983a07380739871a3414031a940974087a3a0739143a471a37143717031
private theorem box27686_12_gram815_checked : box27686_12_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram813_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram815_run (by decide +kernel)

def box27686_12_gram813 : Tree 12 := .split 5 0xa3419731403191434371 1 7 (-101493843031803) box27686_12_gram814 box27686_12_gram815
private theorem box27686_12_gram813_checked : box27686_12_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram809_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram813_run box27686_12_gram813_left_eq box27686_12_gram813_right_eq box27686_12_gram814_checked box27686_12_gram815_checked

def box27686_12_gram809 : Tree 12 := .split 3 0xa051507375a1 3 7 (26281139228100) box27686_12_gram810 box27686_12_gram813
private theorem box27686_12_gram809_checked : box27686_12_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram808_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram809_run box27686_12_gram809_left_eq box27686_12_gram809_right_eq box27686_12_gram810_checked box27686_12_gram813_checked

private def box27686_12_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram808_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_12_gram816_run0 : Option (Grid 12) := box27686_12_gram816_run0Rows.map Grid.ofRows
private theorem box27686_12_gram816_run0_eq : (box27686_12_gram808_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_12_gram816_run0 := by decide +kernel

private theorem box27686_12_gram816_run : box27686_12_gram808_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_12_gram816_run0 :=
  box27686_12_gram816_run0_eq

private def box27686_12_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram816_run0 0 0 3 7 (26281139228100) false).map Grid.toRows)
private def box27686_12_gram816_left : Option (Grid 12) := box27686_12_gram816_leftRows.map Grid.ofRows
private theorem box27686_12_gram816_left_eq : splitChild? row27686Orientation.signs box27686_12_gram816_run0 0 0 3 7 (26281139228100) false = box27686_12_gram816_left := by decide +kernel

private def box27686_12_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram816_run0 0 0 3 7 (26281139228100) true).map Grid.toRows)
private def box27686_12_gram816_right : Option (Grid 12) := box27686_12_gram816_rightRows.map Grid.ofRows
private theorem box27686_12_gram816_right_eq : splitChild? row27686Orientation.signs box27686_12_gram816_run0 0 0 3 7 (26281139228100) true = box27686_12_gram816_right := by decide +kernel

private def box27686_12_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram816_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_12_gram817_run0 : Option (Grid 12) := box27686_12_gram817_run0Rows.map Grid.ofRows
private theorem box27686_12_gram817_run0_eq : (box27686_12_gram816_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_12_gram817_run0 := by decide +kernel

private theorem box27686_12_gram817_run : box27686_12_gram816_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_12_gram817_run0 :=
  box27686_12_gram817_run0_eq

private def box27686_12_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram817_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram817_left : Option (Grid 12) := box27686_12_gram817_leftRows.map Grid.ofRows
private theorem box27686_12_gram817_left_eq : splitChild? row27686Orientation.signs box27686_12_gram817_run0 0 0 1 10 (148025120143701) false = box27686_12_gram817_left := by decide +kernel

private def box27686_12_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram817_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram817_right : Option (Grid 12) := box27686_12_gram817_rightRows.map Grid.ofRows
private theorem box27686_12_gram817_right_eq : splitChild? row27686Orientation.signs box27686_12_gram817_run0 0 0 1 10 (148025120143701) true = box27686_12_gram817_right := by decide +kernel

private def box27686_12_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram817_left.bind (run row27686Orientation.signs 6 0x98a3a940a073a471a051a341))).map Grid.toRows)
private def box27686_12_gram818_run0 : Option (Grid 12) := box27686_12_gram818_run0Rows.map Grid.ofRows
private theorem box27686_12_gram818_run0_eq : (box27686_12_gram817_left.bind (run row27686Orientation.signs 6 0x98a3a940a073a471a051a341)) = box27686_12_gram818_run0 := by decide +kernel

private theorem box27686_12_gram818_run : box27686_12_gram817_left.bind (run row27686Orientation.signs 6 0x98a3a940a073a471a051a341) = box27686_12_gram818_run0 :=
  box27686_12_gram818_run0_eq

private def box27686_12_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram818_run0 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram818_left : Option (Grid 12) := box27686_12_gram818_leftRows.map Grid.ofRows
private theorem box27686_12_gram818_left_eq : splitChild? row27686Orientation.signs box27686_12_gram818_run0 0 0 1 7 (-101493843031803) false = box27686_12_gram818_left := by decide +kernel

private def box27686_12_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram818_run0 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram818_right : Option (Grid 12) := box27686_12_gram818_rightRows.map Grid.ofRows
private theorem box27686_12_gram818_right_eq : splitChild? row27686Orientation.signs box27686_12_gram818_run0 0 0 1 7 (-101493843031803) true = box27686_12_gram818_right := by decide +kernel

private def box27686_12_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram818_left.bind (run row27686Orientation.signs 13 0xa094a983a341a0414031984084a787a380a38493a471a3714371))).map Grid.toRows)
private def box27686_12_gram819_run0 : Option (Grid 12) := box27686_12_gram819_run0Rows.map Grid.ofRows
private theorem box27686_12_gram819_run0_eq : (box27686_12_gram818_left.bind (run row27686Orientation.signs 13 0xa094a983a341a0414031984084a787a380a38493a471a3714371)) = box27686_12_gram819_run0 := by decide +kernel

private theorem box27686_12_gram819_run : box27686_12_gram818_left.bind (run row27686Orientation.signs 13 0xa094a983a341a0414031984084a787a380a38493a471a3714371) = box27686_12_gram819_run0 :=
  box27686_12_gram819_run0_eq

def box27686_12_gram819 : Tree 12 := .close 13 0xa094a983a341a0414031984084a787a380a38493a471a3714371
private theorem box27686_12_gram819_checked : box27686_12_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram818_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram819_run (by decide +kernel)

private def box27686_12_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram818_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a273a341a490b398b79498a390a3a9839873a051a3415031a490a940974097a387a390a3a9835273a0735371a34140313270a940984084a787a380a38493b783a073807387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_12_gram820_run0 : Option (Grid 12) := box27686_12_gram820_run0Rows.map Grid.ofRows
private theorem box27686_12_gram820_run0_eq : (box27686_12_gram818_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a273a341a490b398b79498a390a3a9839873a051a3415031a490a940974097a387a390a3a9835273a0735371a34140313270a940984084a787a380a38493b783a073807387a175a1a471a37143717031)) = box27686_12_gram820_run0 := by decide +kernel

private def box27686_12_gram820_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram820_run0.bind (run row27686Orientation.signs 12 0x52b6b2a3ba83b573a273a341a490b398b79498a390a3a983))).map Grid.toRows)
private def box27686_12_gram820_run32 : Option (Grid 12) := box27686_12_gram820_run32Rows.map Grid.ofRows
private theorem box27686_12_gram820_run32_eq : (box27686_12_gram820_run0.bind (run row27686Orientation.signs 12 0x52b6b2a3ba83b573a273a341a490b398b79498a390a3a983)) = box27686_12_gram820_run32 := by decide +kernel

private theorem box27686_12_gram820_run : box27686_12_gram818_right.bind (run row27686Orientation.signs 44 0x52b6b2a3ba83b573a273a341a490b398b79498a390a3a9839873a051a3415031a490a940974097a387a390a3a9835273a0735371a34140313270a940984084a787a380a38493b783a073807387a175a1a471a37143717031) = box27686_12_gram820_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x52b6b2a3ba83b573a273a341a490b398b79498a390a3a9839873a051a3415031a490a940974097a387a390a3a9835273a0735371a34140313270a940984084a787a380a38493b783a073807387a175a1a471a37143717031 box27686_12_gram820_run0_eq (box27686_12_gram820_run32_eq)

def box27686_12_gram820 : Tree 12 := .close 44 0x52b6b2a3ba83b573a273a341a490b398b79498a390a3a9839873a051a3415031a490a940974097a387a390a3a9835273a0735371a34140313270a940984084a787a380a38493b783a073807387a175a1a471a37143717031
private theorem box27686_12_gram820_checked : box27686_12_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram818_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram820_run (by decide +kernel)

def box27686_12_gram818 : Tree 12 := .split 6 0x98a3a940a073a471a051a341 1 7 (-101493843031803) box27686_12_gram819 box27686_12_gram820
private theorem box27686_12_gram818_checked : box27686_12_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram817_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram818_run box27686_12_gram818_left_eq box27686_12_gram818_right_eq box27686_12_gram819_checked box27686_12_gram820_checked

private def box27686_12_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram817_right.bind (run row27686Orientation.signs 8 0x84a798a397a387a3a341a940a471a051))).map Grid.toRows)
private def box27686_12_gram821_run0 : Option (Grid 12) := box27686_12_gram821_run0Rows.map Grid.ofRows
private theorem box27686_12_gram821_run0_eq : (box27686_12_gram817_right.bind (run row27686Orientation.signs 8 0x84a798a397a387a3a341a940a471a051)) = box27686_12_gram821_run0 := by decide +kernel

private theorem box27686_12_gram821_run : box27686_12_gram817_right.bind (run row27686Orientation.signs 8 0x84a798a397a387a3a341a940a471a051) = box27686_12_gram821_run0 :=
  box27686_12_gram821_run0_eq

private def box27686_12_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram821_run0 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram821_left : Option (Grid 12) := box27686_12_gram821_leftRows.map Grid.ofRows
private theorem box27686_12_gram821_left_eq : splitChild? row27686Orientation.signs box27686_12_gram821_run0 0 0 1 7 (-101493843031803) false = box27686_12_gram821_left := by decide +kernel

private def box27686_12_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram821_run0 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram821_right : Option (Grid 12) := box27686_12_gram821_rightRows.map Grid.ofRows
private theorem box27686_12_gram821_right_eq : splitChild? row27686Orientation.signs box27686_12_gram821_run0 0 0 1 7 (-101493843031803) true = box27686_12_gram821_right := by decide +kernel

private def box27686_12_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram821_left.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273b3a9b398b7839873a9409740b79497a387a38793a983a051a341403132709740981080735073914375a1a47143717031))).map Grid.toRows)
private def box27686_12_gram822_run0 : Option (Grid 12) := box27686_12_gram822_run0Rows.map Grid.ofRows
private theorem box27686_12_gram822_run0_eq : (box27686_12_gram821_left.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273b3a9b398b7839873a9409740b79497a387a38793a983a051a341403132709740981080735073914375a1a47143717031)) = box27686_12_gram822_run0 := by decide +kernel

private theorem box27686_12_gram822_run : box27686_12_gram821_left.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273b3a9b398b7839873a9409740b79497a387a38793a983a051a341403132709740981080735073914375a1a47143717031) = box27686_12_gram822_run0 :=
  box27686_12_gram822_run0_eq

def box27686_12_gram822 : Tree 12 := .close 29 0x52b6b2a3b573a2735273b3a9b398b7839873a9409740b79497a387a38793a983a051a341403132709740981080735073914375a1a47143717031
private theorem box27686_12_gram822_checked : box27686_12_gram822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram821_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram822_run (by decide +kernel)

private def box27686_12_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram821_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632186b996b861a576a29671a6516351a62186219740914061a590a39873827376a2a62161a5a621a94061a58793a621974087a3a2732173a073a34140313270984061a5a67584938073914375a1a471847143717031))).map Grid.toRows)
private def box27686_12_gram823_run0 : Option (Grid 12) := box27686_12_gram823_run0Rows.map Grid.ofRows
private theorem box27686_12_gram823_run0_eq : (box27686_12_gram821_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632186b996b861a576a29671a6516351a62186219740914061a590a39873827376a2a62161a5a621a94061a58793a621974087a3a2732173a073a34140313270984061a5a67584938073914375a1a471847143717031)) = box27686_12_gram823_run0 := by decide +kernel

private def box27686_12_gram823_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram823_run0.bind (run row27686Orientation.signs 18 0x63b8b39898b69873967186217621632186b996b861a576a29671a6516351a62186219740))).map Grid.toRows)
private def box27686_12_gram823_run32 : Option (Grid 12) := box27686_12_gram823_run32Rows.map Grid.ofRows
private theorem box27686_12_gram823_run32_eq : (box27686_12_gram823_run0.bind (run row27686Orientation.signs 18 0x63b8b39898b69873967186217621632186b996b861a576a29671a6516351a62186219740)) = box27686_12_gram823_run32 := by decide +kernel

private theorem box27686_12_gram823_run : box27686_12_gram821_right.bind (run row27686Orientation.signs 50 0x63b8b39898b69873967186217621632186b996b861a576a29671a6516351a62186219740914061a590a39873827376a2a62161a5a621a94061a58793a621974087a3a2732173a073a34140313270984061a5a67584938073914375a1a471847143717031) = box27686_12_gram823_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b8b39898b69873967186217621632186b996b861a576a29671a6516351a62186219740914061a590a39873827376a2a62161a5a621a94061a58793a621974087a3a2732173a073a34140313270984061a5a67584938073914375a1a471847143717031 box27686_12_gram823_run0_eq (box27686_12_gram823_run32_eq)

def box27686_12_gram823 : Tree 12 := .close 50 0x63b8b39898b69873967186217621632186b996b861a576a29671a6516351a62186219740914061a590a39873827376a2a62161a5a621a94061a58793a621974087a3a2732173a073a34140313270984061a5a67584938073914375a1a471847143717031
private theorem box27686_12_gram823_checked : box27686_12_gram823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram821_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram823_run (by decide +kernel)

def box27686_12_gram821 : Tree 12 := .split 8 0x84a798a397a387a3a341a940a471a051 1 7 (-101493843031803) box27686_12_gram822 box27686_12_gram823
private theorem box27686_12_gram821_checked : box27686_12_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram817_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram821_run box27686_12_gram821_left_eq box27686_12_gram821_right_eq box27686_12_gram822_checked box27686_12_gram823_checked

def box27686_12_gram817 : Tree 12 := .split 2 0x40314371 1 10 (148025120143701) box27686_12_gram818 box27686_12_gram821
private theorem box27686_12_gram817_checked : box27686_12_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram816_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram817_run box27686_12_gram817_left_eq box27686_12_gram817_right_eq box27686_12_gram818_checked box27686_12_gram821_checked

private def box27686_12_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram816_right.bind (run row27686Orientation.signs 15 0x849398a39173a9409740914087a3a0739741a34140319173914343717031))).map Grid.toRows)
private def box27686_12_gram824_run0 : Option (Grid 12) := box27686_12_gram824_run0Rows.map Grid.ofRows
private theorem box27686_12_gram824_run0_eq : (box27686_12_gram816_right.bind (run row27686Orientation.signs 15 0x849398a39173a9409740914087a3a0739741a34140319173914343717031)) = box27686_12_gram824_run0 := by decide +kernel

private theorem box27686_12_gram824_run : box27686_12_gram816_right.bind (run row27686Orientation.signs 15 0x849398a39173a9409740914087a3a0739741a34140319173914343717031) = box27686_12_gram824_run0 :=
  box27686_12_gram824_run0_eq

private def box27686_12_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram824_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram824_left : Option (Grid 12) := box27686_12_gram824_leftRows.map Grid.ofRows
private theorem box27686_12_gram824_left_eq : splitChild? row27686Orientation.signs box27686_12_gram824_run0 0 0 1 10 (148025120143701) false = box27686_12_gram824_left := by decide +kernel

private def box27686_12_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram824_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram824_right : Option (Grid 12) := box27686_12_gram824_rightRows.map Grid.ofRows
private theorem box27686_12_gram824_right_eq : splitChild? row27686Orientation.signs box27686_12_gram824_run0 0 0 1 10 (148025120143701) true = box27686_12_gram824_right := by decide +kernel

private def box27686_12_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram824_left.bind (run row27686Orientation.signs 26 0x90a38793a341a49097a387a3a983a341a4909840974090a38493a9838073a940984084a787a3a0738073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_12_gram825_run0 : Option (Grid 12) := box27686_12_gram825_run0Rows.map Grid.ofRows
private theorem box27686_12_gram825_run0_eq : (box27686_12_gram824_left.bind (run row27686Orientation.signs 26 0x90a38793a341a49097a387a3a983a341a4909840974090a38493a9838073a940984084a787a3a0738073a34187a3a471a051a341)) = box27686_12_gram825_run0 := by decide +kernel

private theorem box27686_12_gram825_run : box27686_12_gram824_left.bind (run row27686Orientation.signs 26 0x90a38793a341a49097a387a3a983a341a4909840974090a38493a9838073a940984084a787a3a0738073a34187a3a471a051a341) = box27686_12_gram825_run0 :=
  box27686_12_gram825_run0_eq

private def box27686_12_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram825_run0 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram825_left : Option (Grid 12) := box27686_12_gram825_leftRows.map Grid.ofRows
private theorem box27686_12_gram825_left_eq : splitChild? row27686Orientation.signs box27686_12_gram825_run0 0 0 1 7 (-101493843031803) false = box27686_12_gram825_left := by decide +kernel

private def box27686_12_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram825_run0 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram825_right : Option (Grid 12) := box27686_12_gram825_rightRows.map Grid.ofRows
private theorem box27686_12_gram825_right_eq : splitChild? row27686Orientation.signs box27686_12_gram825_run0 0 0 1 7 (-101493843031803) true = box27686_12_gram825_right := by decide +kernel

private def box27686_12_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram825_left.bind (run row27686Orientation.signs 12 0xa09490a3a9839873a073a471a371a3417031a490a9409740))).map Grid.toRows)
private def box27686_12_gram826_run0 : Option (Grid 12) := box27686_12_gram826_run0Rows.map Grid.ofRows
private theorem box27686_12_gram826_run0_eq : (box27686_12_gram825_left.bind (run row27686Orientation.signs 12 0xa09490a3a9839873a073a471a371a3417031a490a9409740)) = box27686_12_gram826_run0 := by decide +kernel

private theorem box27686_12_gram826_run : box27686_12_gram825_left.bind (run row27686Orientation.signs 12 0xa09490a3a9839873a073a471a371a3417031a490a9409740) = box27686_12_gram826_run0 :=
  box27686_12_gram826_run0_eq

def box27686_12_gram826 : Tree 12 := .close 12 0xa09490a3a9839873a073a471a371a3417031a490a9409740
private theorem box27686_12_gram826_checked : box27686_12_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram825_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram826_run (by decide +kernel)

private def box27686_12_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram825_right.bind (run row27686Orientation.signs 11 0xa094a9839873a0738741a34140318493a47184714371))).map Grid.toRows)
private def box27686_12_gram827_run0 : Option (Grid 12) := box27686_12_gram827_run0Rows.map Grid.ofRows
private theorem box27686_12_gram827_run0_eq : (box27686_12_gram825_right.bind (run row27686Orientation.signs 11 0xa094a9839873a0738741a34140318493a47184714371)) = box27686_12_gram827_run0 := by decide +kernel

private theorem box27686_12_gram827_run : box27686_12_gram825_right.bind (run row27686Orientation.signs 11 0xa094a9839873a0738741a34140318493a47184714371) = box27686_12_gram827_run0 :=
  box27686_12_gram827_run0_eq

def box27686_12_gram827 : Tree 12 := .close 11 0xa094a9839873a0738741a34140318493a47184714371
private theorem box27686_12_gram827_checked : box27686_12_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram825_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram827_run (by decide +kernel)

def box27686_12_gram825 : Tree 12 := .split 26 0x90a38793a341a49097a387a3a983a341a4909840974090a38493a9838073a940984084a787a3a0738073a34187a3a471a051a341 1 7 (-101493843031803) box27686_12_gram826 box27686_12_gram827
private theorem box27686_12_gram825_checked : box27686_12_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram824_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram825_run box27686_12_gram825_left_eq box27686_12_gram825_right_eq box27686_12_gram826_checked box27686_12_gram827_checked

private def box27686_12_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram824_right.bind (run row27686Orientation.signs 32 0x61a5a273a651a62132a061a5a2738273217376a2a651a62132a061a5a2732173a62132a061a5a2732173a62132a061a5a2732173a62132a0984061a5a2732173807332a084a787938493a27332a0984084a787938493a273807332a0984084a78793984084a787938493a273807332a0984084a787a38493a273a34132a0984084a7a67587a3a273807375a1a471a051a341))).map Grid.toRows)
private def box27686_12_gram828_run0 : Option (Grid 12) := box27686_12_gram828_run0Rows.map Grid.ofRows
private theorem box27686_12_gram828_run0_eq : (box27686_12_gram824_right.bind (run row27686Orientation.signs 32 0x61a5a273a651a62132a061a5a2738273217376a2a651a62132a061a5a2732173a62132a061a5a2732173a62132a061a5a2732173a62132a0984061a5a2732173807332a084a787938493a27332a0984084a787938493a273807332a0984084a78793984084a787938493a273807332a0984084a787a38493a273a34132a0984084a7a67587a3a273807375a1a471a051a341)) = box27686_12_gram828_run0 := by decide +kernel

private def box27686_12_gram828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram828_run0.bind (run row27686Orientation.signs 32 0x61a5a273a651a62132a061a5a2738273217376a2a651a62132a061a5a2732173a62132a061a5a2732173a62132a061a5a2732173a62132a0984061a5a2732173807332a084a787938493a27332a0984084a7))).map Grid.toRows)
private def box27686_12_gram828_run32 : Option (Grid 12) := box27686_12_gram828_run32Rows.map Grid.ofRows
private theorem box27686_12_gram828_run32_eq : (box27686_12_gram828_run0.bind (run row27686Orientation.signs 32 0x61a5a273a651a62132a061a5a2738273217376a2a651a62132a061a5a2732173a62132a061a5a2732173a62132a061a5a2732173a62132a0984061a5a2732173807332a084a787938493a27332a0984084a7)) = box27686_12_gram828_run32 := by decide +kernel

private def box27686_12_gram828_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram828_run32.bind (run row27686Orientation.signs 9 0x61a5a273a651a62132a061a5a27382732173))).map Grid.toRows)
private def box27686_12_gram828_run64 : Option (Grid 12) := box27686_12_gram828_run64Rows.map Grid.ofRows
private theorem box27686_12_gram828_run64_eq : (box27686_12_gram828_run32.bind (run row27686Orientation.signs 9 0x61a5a273a651a62132a061a5a27382732173)) = box27686_12_gram828_run64 := by decide +kernel

private theorem box27686_12_gram828_run : box27686_12_gram824_right.bind (run row27686Orientation.signs 73 0x61a5a273a651a62132a061a5a2738273217376a2a651a62132a061a5a2732173a62132a061a5a2732173a62132a061a5a2732173a62132a0984061a5a2732173807332a084a787938493a27332a0984084a787938493a273807332a0984084a78793984084a787938493a273807332a0984084a787a38493a273a34132a0984084a7a67587a3a273807375a1a471a051a341) = box27686_12_gram828_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x61a5a273a651a62132a061a5a2738273217376a2a651a62132a061a5a2732173a62132a061a5a2732173a62132a061a5a2732173a62132a0984061a5a2732173807332a084a787938493a27332a0984084a787938493a273807332a0984084a78793984084a787938493a273807332a0984084a787a38493a273a34132a0984084a7a67587a3a273807375a1a471a051a341 box27686_12_gram828_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x61a5a273a651a62132a061a5a2738273217376a2a651a62132a061a5a2732173a62132a061a5a2732173a62132a061a5a2732173a62132a0984061a5a2732173807332a084a787938493a27332a0984084a7 box27686_12_gram828_run32_eq (box27686_12_gram828_run64_eq))

private def box27686_12_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram828_run64 0 0 1 7 (-101493843031803) false).map Grid.toRows)
private def box27686_12_gram828_left : Option (Grid 12) := box27686_12_gram828_leftRows.map Grid.ofRows
private theorem box27686_12_gram828_left_eq : splitChild? row27686Orientation.signs box27686_12_gram828_run64 0 0 1 7 (-101493843031803) false = box27686_12_gram828_left := by decide +kernel

private def box27686_12_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram828_run64 0 0 1 7 (-101493843031803) true).map Grid.toRows)
private def box27686_12_gram828_right : Option (Grid 12) := box27686_12_gram828_rightRows.map Grid.ofRows
private theorem box27686_12_gram828_right_eq : splitChild? row27686Orientation.signs box27686_12_gram828_run64 0 0 1 7 (-101493843031803) true = box27686_12_gram828_right := by decide +kernel

private def box27686_12_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram828_left.bind (run row27686Orientation.signs 25 0x409884a798b696a587a395a380a38793a493a98398739573a3414031a6218621a94097402173a073a4715371437182617031))).map Grid.toRows)
private def box27686_12_gram829_run0 : Option (Grid 12) := box27686_12_gram829_run0Rows.map Grid.ofRows
private theorem box27686_12_gram829_run0_eq : (box27686_12_gram828_left.bind (run row27686Orientation.signs 25 0x409884a798b696a587a395a380a38793a493a98398739573a3414031a6218621a94097402173a073a4715371437182617031)) = box27686_12_gram829_run0 := by decide +kernel

private theorem box27686_12_gram829_run : box27686_12_gram828_left.bind (run row27686Orientation.signs 25 0x409884a798b696a587a395a380a38793a493a98398739573a3414031a6218621a94097402173a073a4715371437182617031) = box27686_12_gram829_run0 :=
  box27686_12_gram829_run0_eq

def box27686_12_gram829 : Tree 12 := .close 25 0x409884a798b696a587a395a380a38793a493a98398739573a3414031a6218621a94097402173a073a4715371437182617031
private theorem box27686_12_gram829_checked : box27686_12_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram828_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram829_run (by decide +kernel)

private def box27686_12_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram828_right.bind (run row27686Orientation.signs 32 0x9761762060a996b898b661a597a390a3a9839873a0739671a651a341a621862176216021a940974086b961a587a3a27382732173a07391439671a471a371437182617031a621762132a0))).map Grid.toRows)
private def box27686_12_gram830_run0 : Option (Grid 12) := box27686_12_gram830_run0Rows.map Grid.ofRows
private theorem box27686_12_gram830_run0_eq : (box27686_12_gram828_right.bind (run row27686Orientation.signs 32 0x9761762060a996b898b661a597a390a3a9839873a0739671a651a341a621862176216021a940974086b961a587a3a27382732173a07391439671a471a371437182617031a621762132a0)) = box27686_12_gram830_run0 := by decide +kernel

private def box27686_12_gram830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram830_run0.bind (run row27686Orientation.signs 5 0x9761762060a996b898b6))).map Grid.toRows)
private def box27686_12_gram830_run32 : Option (Grid 12) := box27686_12_gram830_run32Rows.map Grid.ofRows
private theorem box27686_12_gram830_run32_eq : (box27686_12_gram830_run0.bind (run row27686Orientation.signs 5 0x9761762060a996b898b6)) = box27686_12_gram830_run32 := by decide +kernel

private theorem box27686_12_gram830_run : box27686_12_gram828_right.bind (run row27686Orientation.signs 37 0x9761762060a996b898b661a597a390a3a9839873a0739671a651a341a621862176216021a940974086b961a587a3a27382732173a07391439671a471a371437182617031a621762132a0) = box27686_12_gram830_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x9761762060a996b898b661a597a390a3a9839873a0739671a651a341a621862176216021a940974086b961a587a3a27382732173a07391439671a471a371437182617031a621762132a0 box27686_12_gram830_run0_eq (box27686_12_gram830_run32_eq)

def box27686_12_gram830 : Tree 12 := .close 37 0x9761762060a996b898b661a597a390a3a9839873a0739671a651a341a621862176216021a940974086b961a587a3a27382732173a07391439671a471a371437182617031a621762132a0
private theorem box27686_12_gram830_checked : box27686_12_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram828_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram830_run (by decide +kernel)

def box27686_12_gram828 : Tree 12 := .split 73 0x61a5a273a651a62132a061a5a2738273217376a2a651a62132a061a5a2732173a62132a061a5a2732173a62132a061a5a2732173a62132a0984061a5a2732173807332a084a787938493a27332a0984084a787938493a273807332a0984084a78793984084a787938493a273807332a0984084a787a38493a273a34132a0984084a7a67587a3a273807375a1a471a051a341 1 7 (-101493843031803) box27686_12_gram829 box27686_12_gram830
private theorem box27686_12_gram828_checked : box27686_12_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram824_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram828_run box27686_12_gram828_left_eq box27686_12_gram828_right_eq box27686_12_gram829_checked box27686_12_gram830_checked

def box27686_12_gram824 : Tree 12 := .split 15 0x849398a39173a9409740914087a3a0739741a34140319173914343717031 1 10 (148025120143701) box27686_12_gram825 box27686_12_gram828
private theorem box27686_12_gram824_checked : box27686_12_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram816_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram824_run box27686_12_gram824_left_eq box27686_12_gram824_right_eq box27686_12_gram825_checked box27686_12_gram828_checked

def box27686_12_gram816 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (26281139228100) box27686_12_gram817 box27686_12_gram824
private theorem box27686_12_gram816_checked : box27686_12_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram808_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram816_run box27686_12_gram816_left_eq box27686_12_gram816_right_eq box27686_12_gram817_checked box27686_12_gram824_checked

def box27686_12_gram808 : Tree 12 := .split 7 0x95414375a974a471547197417031 1 10 (136392300865726) box27686_12_gram809 box27686_12_gram816
theorem box27686_12_gram808_checked : box27686_12_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram807_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram808_run box27686_12_gram808_left_eq box27686_12_gram808_right_eq box27686_12_gram809_checked box27686_12_gram816_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
