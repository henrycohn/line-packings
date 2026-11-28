module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram271_left.bind (run row27686Orientation.signs 7 0x91409230a9419541403191434371))).map Grid.toRows)
private def box27686_7_gram272_run0 : Option (Grid 12) := box27686_7_gram272_run0Rows.map Grid.ofRows
private theorem box27686_7_gram272_run0_eq : (box27686_7_gram271_left.bind (run row27686Orientation.signs 7 0x91409230a9419541403191434371)) = box27686_7_gram272_run0 := by decide +kernel

private theorem box27686_7_gram272_run : box27686_7_gram271_left.bind (run row27686Orientation.signs 7 0x91409230a9419541403191434371) = box27686_7_gram272_run0 :=
  box27686_7_gram272_run0_eq

private def box27686_7_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram272_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram272_left : Option (Grid 12) := box27686_7_gram272_leftRows.map Grid.ofRows
private theorem box27686_7_gram272_left_eq : splitChild? row27686Orientation.signs box27686_7_gram272_run0 0 0 1 10 (134803401766387) false = box27686_7_gram272_left := by decide +kernel

private def box27686_7_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram272_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram272_right : Option (Grid 12) := box27686_7_gram272_rightRows.map Grid.ofRows
private theorem box27686_7_gram272_right_eq : splitChild? row27686Orientation.signs box27686_7_gram272_run0 0 0 1 10 (134803401766387) true = box27686_7_gram272_right := by decide +kernel

private theorem box27686_7_gram273_run : box27686_7_gram272_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram272_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram272_left

private def box27686_7_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram272_left 0 0 3 7 (196549327751) false).map Grid.toRows)
private def box27686_7_gram273_left : Option (Grid 12) := box27686_7_gram273_leftRows.map Grid.ofRows
private theorem box27686_7_gram273_left_eq : splitChild? row27686Orientation.signs box27686_7_gram272_left 0 0 3 7 (196549327751) false = box27686_7_gram273_left := by decide +kernel

private def box27686_7_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram272_left 0 0 3 7 (196549327751) true).map Grid.toRows)
private def box27686_7_gram273_right : Option (Grid 12) := box27686_7_gram273_rightRows.map Grid.ofRows
private theorem box27686_7_gram273_right_eq : splitChild? row27686Orientation.signs box27686_7_gram272_left 0 0 3 7 (196549327751) true = box27686_7_gram273_right := by decide +kernel

private theorem box27686_7_gram274_run : box27686_7_gram273_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram273_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram273_left

private def box27686_7_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram273_left 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram274_left : Option (Grid 12) := box27686_7_gram274_leftRows.map Grid.ofRows
private theorem box27686_7_gram274_left_eq : splitChild? row27686Orientation.signs box27686_7_gram273_left 0 0 1 7 (-99572289266461) false = box27686_7_gram274_left := by decide +kernel

private def box27686_7_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram273_left 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram274_right : Option (Grid 12) := box27686_7_gram274_rightRows.map Grid.ofRows
private theorem box27686_7_gram274_right_eq : splitChild? row27686Orientation.signs box27686_7_gram273_left 0 0 1 7 (-99572289266461) true = box27686_7_gram274_right := by decide +kernel

private def box27686_7_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram274_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983a083807380919871a041974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_7_gram275_run0 : Option (Grid 12) := box27686_7_gram275_run0Rows.map Grid.ofRows
private theorem box27686_7_gram275_run0_eq : (box27686_7_gram274_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983a083807380919871a041974087a39143a471a371437197417031)) = box27686_7_gram275_run0 := by decide +kernel

private theorem box27686_7_gram275_run : box27686_7_gram274_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983a083807380919871a041974087a39143a471a371437197417031) = box27686_7_gram275_run0 :=
  box27686_7_gram275_run0_eq

def box27686_7_gram275 : Tree 12 := .close 17 0xa094a0848493a983a083807380919871a041974087a39143a471a371437197417031
private theorem box27686_7_gram275_checked : box27686_7_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram274_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram275_run (by decide +kernel)

private def box27686_7_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram274_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a2735273ba32b78153718741b398a387b794b19491748793849397839873a2738173879198713270974087a3914375a1a371437197417031))).map Grid.toRows)
private def box27686_7_gram276_run0 : Option (Grid 12) := box27686_7_gram276_run0Rows.map Grid.ofRows
private theorem box27686_7_gram276_run0_eq : (box27686_7_gram274_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a2735273ba32b78153718741b398a387b794b19491748793849397839873a2738173879198713270974087a3914375a1a371437197417031)) = box27686_7_gram276_run0 := by decide +kernel

private theorem box27686_7_gram276_run : box27686_7_gram274_right.bind (run row27686Orientation.signs 31 0x52b6b2a3b573a2735273ba32b78153718741b398a387b794b19491748793849397839873a2738173879198713270974087a3914375a1a371437197417031) = box27686_7_gram276_run0 :=
  box27686_7_gram276_run0_eq

def box27686_7_gram276 : Tree 12 := .close 31 0x52b6b2a3b573a2735273ba32b78153718741b398a387b794b19491748793849397839873a2738173879198713270974087a3914375a1a371437197417031
private theorem box27686_7_gram276_checked : box27686_7_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram274_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram276_run (by decide +kernel)

def box27686_7_gram274 : Tree 12 := .split 0 0x0 1 7 (-99572289266461) box27686_7_gram275 box27686_7_gram276
private theorem box27686_7_gram274_checked : box27686_7_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram273_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram274_run box27686_7_gram274_left_eq box27686_7_gram274_right_eq box27686_7_gram275_checked box27686_7_gram276_checked

private theorem box27686_7_gram277_run : box27686_7_gram273_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram273_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram273_right

private def box27686_7_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram273_right 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram277_left : Option (Grid 12) := box27686_7_gram277_leftRows.map Grid.ofRows
private theorem box27686_7_gram277_left_eq : splitChild? row27686Orientation.signs box27686_7_gram273_right 0 0 1 7 (-99572289266461) false = box27686_7_gram277_left := by decide +kernel

private def box27686_7_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram273_right 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram277_right : Option (Grid 12) := box27686_7_gram277_rightRows.map Grid.ofRows
private theorem box27686_7_gram277_right_eq : splitChild? row27686Orientation.signs box27686_7_gram273_right 0 0 1 7 (-99572289266461) true = box27686_7_gram277_right := by decide +kernel

private def box27686_7_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram277_left.bind (run row27686Orientation.signs 19 0xa094a0848493a98380738091987184714031974084a787a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_7_gram278_run0 : Option (Grid 12) := box27686_7_gram278_run0Rows.map Grid.ofRows
private theorem box27686_7_gram278_run0_eq : (box27686_7_gram277_left.bind (run row27686Orientation.signs 19 0xa094a0848493a98380738091987184714031974084a787a3a0739143a471a371437197417031)) = box27686_7_gram278_run0 := by decide +kernel

private theorem box27686_7_gram278_run : box27686_7_gram277_left.bind (run row27686Orientation.signs 19 0xa094a0848493a98380738091987184714031974084a787a3a0739143a471a371437197417031) = box27686_7_gram278_run0 :=
  box27686_7_gram278_run0_eq

def box27686_7_gram278 : Tree 12 := .close 19 0xa094a0848493a98380738091987184714031974084a787a3a0739143a471a371437197417031
private theorem box27686_7_gram278_checked : box27686_7_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram277_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram278_run (by decide +kernel)

private def box27686_7_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram277_right.bind (run row27686Orientation.signs 20 0x40a8a083a07380918471a3879174879384939783807398714031974087a3a471a371437197417031))).map Grid.toRows)
private def box27686_7_gram279_run0 : Option (Grid 12) := box27686_7_gram279_run0Rows.map Grid.ofRows
private theorem box27686_7_gram279_run0_eq : (box27686_7_gram277_right.bind (run row27686Orientation.signs 20 0x40a8a083a07380918471a3879174879384939783807398714031974087a3a471a371437197417031)) = box27686_7_gram279_run0 := by decide +kernel

private theorem box27686_7_gram279_run : box27686_7_gram277_right.bind (run row27686Orientation.signs 20 0x40a8a083a07380918471a3879174879384939783807398714031974087a3a471a371437197417031) = box27686_7_gram279_run0 :=
  box27686_7_gram279_run0_eq

def box27686_7_gram279 : Tree 12 := .close 20 0x40a8a083a07380918471a3879174879384939783807398714031974087a3a471a371437197417031
private theorem box27686_7_gram279_checked : box27686_7_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram277_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram279_run (by decide +kernel)

def box27686_7_gram277 : Tree 12 := .split 0 0x0 1 7 (-99572289266461) box27686_7_gram278 box27686_7_gram279
private theorem box27686_7_gram277_checked : box27686_7_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram273_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram277_run box27686_7_gram277_left_eq box27686_7_gram277_right_eq box27686_7_gram278_checked box27686_7_gram279_checked

def box27686_7_gram273 : Tree 12 := .split 0 0x0 3 7 (196549327751) box27686_7_gram274 box27686_7_gram277
private theorem box27686_7_gram273_checked : box27686_7_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram272_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram273_run box27686_7_gram273_left_eq box27686_7_gram273_right_eq box27686_7_gram274_checked box27686_7_gram277_checked

private def box27686_7_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram272_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_7_gram280_run0 : Option (Grid 12) := box27686_7_gram280_run0Rows.map Grid.ofRows
private theorem box27686_7_gram280_run0_eq : (box27686_7_gram272_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_7_gram280_run0 := by decide +kernel

private theorem box27686_7_gram280_run : box27686_7_gram272_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_7_gram280_run0 :=
  box27686_7_gram280_run0_eq

private def box27686_7_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram280_run0 0 0 3 7 (196549327751) false).map Grid.toRows)
private def box27686_7_gram280_left : Option (Grid 12) := box27686_7_gram280_leftRows.map Grid.ofRows
private theorem box27686_7_gram280_left_eq : splitChild? row27686Orientation.signs box27686_7_gram280_run0 0 0 3 7 (196549327751) false = box27686_7_gram280_left := by decide +kernel

private def box27686_7_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram280_run0 0 0 3 7 (196549327751) true).map Grid.toRows)
private def box27686_7_gram280_right : Option (Grid 12) := box27686_7_gram280_rightRows.map Grid.ofRows
private theorem box27686_7_gram280_right_eq : splitChild? row27686Orientation.signs box27686_7_gram280_run0 0 0 3 7 (196549327751) true = box27686_7_gram280_right := by decide +kernel

private def box27686_7_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram280_left.bind (run row27686Orientation.signs 5 0x98313270914343717031))).map Grid.toRows)
private def box27686_7_gram281_run0 : Option (Grid 12) := box27686_7_gram281_run0Rows.map Grid.ofRows
private theorem box27686_7_gram281_run0_eq : (box27686_7_gram280_left.bind (run row27686Orientation.signs 5 0x98313270914343717031)) = box27686_7_gram281_run0 := by decide +kernel

private theorem box27686_7_gram281_run : box27686_7_gram280_left.bind (run row27686Orientation.signs 5 0x98313270914343717031) = box27686_7_gram281_run0 :=
  box27686_7_gram281_run0_eq

private def box27686_7_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram281_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram281_left : Option (Grid 12) := box27686_7_gram281_leftRows.map Grid.ofRows
private theorem box27686_7_gram281_left_eq : splitChild? row27686Orientation.signs box27686_7_gram281_run0 0 0 1 10 (146547105933030) false = box27686_7_gram281_left := by decide +kernel

private def box27686_7_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram281_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram281_right : Option (Grid 12) := box27686_7_gram281_rightRows.map Grid.ofRows
private theorem box27686_7_gram281_right_eq : splitChild? row27686Orientation.signs box27686_7_gram281_run0 0 0 1 10 (146547105933030) true = box27686_7_gram281_right := by decide +kernel

private theorem box27686_7_gram282_run : box27686_7_gram281_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram281_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram281_left

private def box27686_7_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram281_left 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram282_left : Option (Grid 12) := box27686_7_gram282_leftRows.map Grid.ofRows
private theorem box27686_7_gram282_left_eq : splitChild? row27686Orientation.signs box27686_7_gram281_left 0 0 1 7 (-99572289266461) false = box27686_7_gram282_left := by decide +kernel

private def box27686_7_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram281_left 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram282_right : Option (Grid 12) := box27686_7_gram282_rightRows.map Grid.ofRows
private theorem box27686_7_gram282_right_eq : splitChild? row27686Orientation.signs box27686_7_gram281_left 0 0 1 7 (-99572289266461) true = box27686_7_gram282_right := by decide +kernel

private def box27686_7_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram282_left.bind (run row27686Orientation.signs 22 0x40a940a8a094a08490a38493a9839873807380919871a341a041a940974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_7_gram283_run0 : Option (Grid 12) := box27686_7_gram283_run0Rows.map Grid.ofRows
private theorem box27686_7_gram283_run0_eq : (box27686_7_gram282_left.bind (run row27686Orientation.signs 22 0x40a940a8a094a08490a38493a9839873807380919871a341a041a940974087a3a073a471a371437197417031)) = box27686_7_gram283_run0 := by decide +kernel

private theorem box27686_7_gram283_run : box27686_7_gram282_left.bind (run row27686Orientation.signs 22 0x40a940a8a094a08490a38493a9839873807380919871a341a041a940974087a3a073a471a371437197417031) = box27686_7_gram283_run0 :=
  box27686_7_gram283_run0_eq

def box27686_7_gram283 : Tree 12 := .close 22 0x40a940a8a094a08490a38493a9839873807380919871a341a041a940974087a3a073a471a371437197417031
private theorem box27686_7_gram283_checked : box27686_7_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram282_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram283_run (by decide +kernel)

private def box27686_7_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram282_right.bind (run row27686Orientation.signs 29 0x52b6b2a3b5735273b792b398b79492a3a98397839873a2733270a9409840974084a787a380a38493a073807387a175a1a471a371437197417031))).map Grid.toRows)
private def box27686_7_gram284_run0 : Option (Grid 12) := box27686_7_gram284_run0Rows.map Grid.ofRows
private theorem box27686_7_gram284_run0_eq : (box27686_7_gram282_right.bind (run row27686Orientation.signs 29 0x52b6b2a3b5735273b792b398b79492a3a98397839873a2733270a9409840974084a787a380a38493a073807387a175a1a471a371437197417031)) = box27686_7_gram284_run0 := by decide +kernel

private theorem box27686_7_gram284_run : box27686_7_gram282_right.bind (run row27686Orientation.signs 29 0x52b6b2a3b5735273b792b398b79492a3a98397839873a2733270a9409840974084a787a380a38493a073807387a175a1a471a371437197417031) = box27686_7_gram284_run0 :=
  box27686_7_gram284_run0_eq

def box27686_7_gram284 : Tree 12 := .close 29 0x52b6b2a3b5735273b792b398b79492a3a98397839873a2733270a9409840974084a787a380a38493a073807387a175a1a471a371437197417031
private theorem box27686_7_gram284_checked : box27686_7_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram282_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram284_run (by decide +kernel)

def box27686_7_gram282 : Tree 12 := .split 0 0x0 1 7 (-99572289266461) box27686_7_gram283 box27686_7_gram284
private theorem box27686_7_gram282_checked : box27686_7_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram281_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram282_run box27686_7_gram282_left_eq box27686_7_gram282_right_eq box27686_7_gram283_checked box27686_7_gram284_checked

private def box27686_7_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram281_right.bind (run row27686Orientation.signs 6 0x84a787a375a387a175a1a341))).map Grid.toRows)
private def box27686_7_gram285_run0 : Option (Grid 12) := box27686_7_gram285_run0Rows.map Grid.ofRows
private theorem box27686_7_gram285_run0_eq : (box27686_7_gram281_right.bind (run row27686Orientation.signs 6 0x84a787a375a387a175a1a341)) = box27686_7_gram285_run0 := by decide +kernel

private theorem box27686_7_gram285_run : box27686_7_gram281_right.bind (run row27686Orientation.signs 6 0x84a787a375a387a175a1a341) = box27686_7_gram285_run0 :=
  box27686_7_gram285_run0_eq

private def box27686_7_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram285_run0 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram285_left : Option (Grid 12) := box27686_7_gram285_leftRows.map Grid.ofRows
private theorem box27686_7_gram285_left_eq : splitChild? row27686Orientation.signs box27686_7_gram285_run0 0 0 1 7 (-99572289266461) false = box27686_7_gram285_left := by decide +kernel

private def box27686_7_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram285_run0 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram285_right : Option (Grid 12) := box27686_7_gram285_rightRows.map Grid.ofRows
private theorem box27686_7_gram285_right_eq : splitChild? row27686Orientation.signs box27686_7_gram285_run0 0 0 1 7 (-99572289266461) true = box27686_7_gram285_right := by decide +kernel

private def box27686_7_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram285_left.bind (run row27686Orientation.signs 32 0xb1626152b132b3a9a9b8b2a852b6b265b2a3ba93b5738273ba32b398b375b265b193b7839873b57352739173b7815371a9409740b398b79487a375a38793b193a98397839873a2732173a341a041403132709840974087a38493a073807375a1a4718471a3715371437197417031))).map Grid.toRows)
private def box27686_7_gram286_run0 : Option (Grid 12) := box27686_7_gram286_run0Rows.map Grid.ofRows
private theorem box27686_7_gram286_run0_eq : (box27686_7_gram285_left.bind (run row27686Orientation.signs 32 0xb1626152b132b3a9a9b8b2a852b6b265b2a3ba93b5738273ba32b398b375b265b193b7839873b57352739173b7815371a9409740b398b79487a375a38793b193a98397839873a2732173a341a041403132709840974087a38493a073807375a1a4718471a3715371437197417031)) = box27686_7_gram286_run0 := by decide +kernel

private def box27686_7_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram286_run0.bind (run row27686Orientation.signs 23 0xb1626152b132b3a9a9b8b2a852b6b265b2a3ba93b5738273ba32b398b375b265b193b7839873b57352739173b781))).map Grid.toRows)
private def box27686_7_gram286_run32 : Option (Grid 12) := box27686_7_gram286_run32Rows.map Grid.ofRows
private theorem box27686_7_gram286_run32_eq : (box27686_7_gram286_run0.bind (run row27686Orientation.signs 23 0xb1626152b132b3a9a9b8b2a852b6b265b2a3ba93b5738273ba32b398b375b265b193b7839873b57352739173b781)) = box27686_7_gram286_run32 := by decide +kernel

private theorem box27686_7_gram286_run : box27686_7_gram285_left.bind (run row27686Orientation.signs 55 0xb1626152b132b3a9a9b8b2a852b6b265b2a3ba93b5738273ba32b398b375b265b193b7839873b57352739173b7815371a9409740b398b79487a375a38793b193a98397839873a2732173a341a041403132709840974087a38493a073807375a1a4718471a3715371437197417031) = box27686_7_gram286_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xb1626152b132b3a9a9b8b2a852b6b265b2a3ba93b5738273ba32b398b375b265b193b7839873b57352739173b7815371a9409740b398b79487a375a38793b193a98397839873a2732173a341a041403132709840974087a38493a073807375a1a4718471a3715371437197417031 box27686_7_gram286_run0_eq (box27686_7_gram286_run32_eq)

def box27686_7_gram286 : Tree 12 := .close 55 0xb1626152b132b3a9a9b8b2a852b6b265b2a3ba93b5738273ba32b398b375b265b193b7839873b57352739173b7815371a9409740b398b79487a375a38793b193a98397839873a2732173a341a041403132709840974087a38493a073807375a1a4718471a3715371437197417031
private theorem box27686_7_gram286_checked : box27686_7_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram285_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram286_run (by decide +kernel)

private def box27686_7_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram285_right.bind (run row27686Orientation.signs 32 0xa965a693637276919681a651a621862132a0a94086b996b895b661a5b573a0515031a621862191409610b39861a5a675b7949783908398739573a2738273917321738073a653635260525371804132a09740632087a375a387938493a983b783a273527360525371a051a341a0415031403132709840974075a3849352738073507387a175a1a471847163715371437197417031))).map Grid.toRows)
private def box27686_7_gram287_run0 : Option (Grid 12) := box27686_7_gram287_run0Rows.map Grid.ofRows
private theorem box27686_7_gram287_run0_eq : (box27686_7_gram285_right.bind (run row27686Orientation.signs 32 0xa965a693637276919681a651a621862132a0a94086b996b895b661a5b573a0515031a621862191409610b39861a5a675b7949783908398739573a2738273917321738073a653635260525371804132a09740632087a375a387938493a983b783a273527360525371a051a341a0415031403132709840974075a3849352738073507387a175a1a471847163715371437197417031)) = box27686_7_gram287_run0 := by decide +kernel

private def box27686_7_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram287_run0.bind (run row27686Orientation.signs 32 0xa965a693637276919681a651a621862132a0a94086b996b895b661a5b573a0515031a621862191409610b39861a5a675b7949783908398739573a2738273917321738073a653635260525371804132a097406320))).map Grid.toRows)
private def box27686_7_gram287_run32 : Option (Grid 12) := box27686_7_gram287_run32Rows.map Grid.ofRows
private theorem box27686_7_gram287_run32_eq : (box27686_7_gram287_run0.bind (run row27686Orientation.signs 32 0xa965a693637276919681a651a621862132a0a94086b996b895b661a5b573a0515031a621862191409610b39861a5a675b7949783908398739573a2738273917321738073a653635260525371804132a097406320)) = box27686_7_gram287_run32 := by decide +kernel

private def box27686_7_gram287_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram287_run32.bind (run row27686Orientation.signs 10 0xa965a693637276919681a651a621862132a0a940))).map Grid.toRows)
private def box27686_7_gram287_run64 : Option (Grid 12) := box27686_7_gram287_run64Rows.map Grid.ofRows
private theorem box27686_7_gram287_run64_eq : (box27686_7_gram287_run32.bind (run row27686Orientation.signs 10 0xa965a693637276919681a651a621862132a0a940)) = box27686_7_gram287_run64 := by decide +kernel

private theorem box27686_7_gram287_run : box27686_7_gram285_right.bind (run row27686Orientation.signs 74 0xa965a693637276919681a651a621862132a0a94086b996b895b661a5b573a0515031a621862191409610b39861a5a675b7949783908398739573a2738273917321738073a653635260525371804132a09740632087a375a387938493a983b783a273527360525371a051a341a0415031403132709840974075a3849352738073507387a175a1a471847163715371437197417031) = box27686_7_gram287_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0xa965a693637276919681a651a621862132a0a94086b996b895b661a5b573a0515031a621862191409610b39861a5a675b7949783908398739573a2738273917321738073a653635260525371804132a09740632087a375a387938493a983b783a273527360525371a051a341a0415031403132709840974075a3849352738073507387a175a1a471847163715371437197417031 box27686_7_gram287_run0_eq (run_from_eq row27686Orientation.signs 32 10 0xa965a693637276919681a651a621862132a0a94086b996b895b661a5b573a0515031a621862191409610b39861a5a675b7949783908398739573a2738273917321738073a653635260525371804132a097406320 box27686_7_gram287_run32_eq (box27686_7_gram287_run64_eq))

def box27686_7_gram287 : Tree 12 := .close 74 0xa965a693637276919681a651a621862132a0a94086b996b895b661a5b573a0515031a621862191409610b39861a5a675b7949783908398739573a2738273917321738073a653635260525371804132a09740632087a375a387938493a983b783a273527360525371a051a341a0415031403132709840974075a3849352738073507387a175a1a471847163715371437197417031
private theorem box27686_7_gram287_checked : box27686_7_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram285_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram287_run (by decide +kernel)

def box27686_7_gram285 : Tree 12 := .split 6 0x84a787a375a387a175a1a341 1 7 (-99572289266461) box27686_7_gram286 box27686_7_gram287
private theorem box27686_7_gram285_checked : box27686_7_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram281_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram285_run box27686_7_gram285_left_eq box27686_7_gram285_right_eq box27686_7_gram286_checked box27686_7_gram287_checked

def box27686_7_gram281 : Tree 12 := .split 5 0x98313270914343717031 1 10 (146547105933030) box27686_7_gram282 box27686_7_gram285
private theorem box27686_7_gram281_checked : box27686_7_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram280_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram281_run box27686_7_gram281_left_eq box27686_7_gram281_right_eq box27686_7_gram282_checked box27686_7_gram285_checked

private def box27686_7_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram280_right.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_7_gram288_run0 : Option (Grid 12) := box27686_7_gram288_run0Rows.map Grid.ofRows
private theorem box27686_7_gram288_run0_eq : (box27686_7_gram280_right.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_7_gram288_run0 := by decide +kernel

private theorem box27686_7_gram288_run : box27686_7_gram280_right.bind (run row27686Orientation.signs 2 0x50737031) = box27686_7_gram288_run0 :=
  box27686_7_gram288_run0_eq

private def box27686_7_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram288_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram288_left : Option (Grid 12) := box27686_7_gram288_leftRows.map Grid.ofRows
private theorem box27686_7_gram288_left_eq : splitChild? row27686Orientation.signs box27686_7_gram288_run0 0 0 1 10 (146547105933030) false = box27686_7_gram288_left := by decide +kernel

private def box27686_7_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram288_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram288_right : Option (Grid 12) := box27686_7_gram288_rightRows.map Grid.ofRows
private theorem box27686_7_gram288_right_eq : splitChild? row27686Orientation.signs box27686_7_gram288_run0 0 0 1 10 (146547105933030) true = box27686_7_gram288_right := by decide +kernel

private theorem box27686_7_gram289_run : box27686_7_gram288_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram288_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram288_left

private def box27686_7_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram288_left 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram289_left : Option (Grid 12) := box27686_7_gram289_leftRows.map Grid.ofRows
private theorem box27686_7_gram289_left_eq : splitChild? row27686Orientation.signs box27686_7_gram288_left 0 0 1 7 (-99572289266461) false = box27686_7_gram289_left := by decide +kernel

private def box27686_7_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram288_left 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram289_right : Option (Grid 12) := box27686_7_gram289_rightRows.map Grid.ofRows
private theorem box27686_7_gram289_right_eq : splitChild? row27686Orientation.signs box27686_7_gram288_left 0 0 1 7 (-99572289266461) true = box27686_7_gram289_right := by decide +kernel

private def box27686_7_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram289_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983987380739871a051a341a041974087a3a471a371437197417031))).map Grid.toRows)
private def box27686_7_gram290_run0 : Option (Grid 12) := box27686_7_gram290_run0Rows.map Grid.ofRows
private theorem box27686_7_gram290_run0_eq : (box27686_7_gram289_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983987380739871a051a341a041974087a3a471a371437197417031)) = box27686_7_gram290_run0 := by decide +kernel

private theorem box27686_7_gram290_run : box27686_7_gram289_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983987380739871a051a341a041974087a3a471a371437197417031) = box27686_7_gram290_run0 :=
  box27686_7_gram290_run0_eq

def box27686_7_gram290 : Tree 12 := .close 17 0xa094a0848493a983987380739871a051a341a041974087a3a471a371437197417031
private theorem box27686_7_gram290_checked : box27686_7_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram289_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram290_run (by decide +kernel)

private def box27686_7_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram289_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b792a34192a0a490a9409740b3a9b398b79492a390a3a98397839873a273527398715371a0513270a940974087a3a073507375a1a471a37197417031))).map Grid.toRows)
private def box27686_7_gram291_run0 : Option (Grid 12) := box27686_7_gram291_run0Rows.map Grid.ofRows
private theorem box27686_7_gram291_run0_eq : (box27686_7_gram289_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b792a34192a0a490a9409740b3a9b398b79492a390a3a98397839873a273527398715371a0513270a940974087a3a073507375a1a471a37197417031)) = box27686_7_gram291_run0 := by decide +kernel

private def box27686_7_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram291_run0.bind (run row27686Orientation.signs 2 0x52b6b2a3))).map Grid.toRows)
private def box27686_7_gram291_run32 : Option (Grid 12) := box27686_7_gram291_run32Rows.map Grid.ofRows
private theorem box27686_7_gram291_run32_eq : (box27686_7_gram291_run0.bind (run row27686Orientation.signs 2 0x52b6b2a3)) = box27686_7_gram291_run32 := by decide +kernel

private theorem box27686_7_gram291_run : box27686_7_gram289_right.bind (run row27686Orientation.signs 34 0x52b6b2a3b573a273b792a34192a0a490a9409740b3a9b398b79492a390a3a98397839873a273527398715371a0513270a940974087a3a073507375a1a471a37197417031) = box27686_7_gram291_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b2a3b573a273b792a34192a0a490a9409740b3a9b398b79492a390a3a98397839873a273527398715371a0513270a940974087a3a073507375a1a471a37197417031 box27686_7_gram291_run0_eq (box27686_7_gram291_run32_eq)

def box27686_7_gram291 : Tree 12 := .close 34 0x52b6b2a3b573a273b792a34192a0a490a9409740b3a9b398b79492a390a3a98397839873a273527398715371a0513270a940974087a3a073507375a1a471a37197417031
private theorem box27686_7_gram291_checked : box27686_7_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram289_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram291_run (by decide +kernel)

def box27686_7_gram289 : Tree 12 := .split 0 0x0 1 7 (-99572289266461) box27686_7_gram290 box27686_7_gram291
private theorem box27686_7_gram289_checked : box27686_7_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram288_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram289_run box27686_7_gram289_left_eq box27686_7_gram289_right_eq box27686_7_gram290_checked box27686_7_gram291_checked

private def box27686_7_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram288_right.bind (run row27686Orientation.signs 10 0x84a798a387a3a341a94087a175a1a471a051a041))).map Grid.toRows)
private def box27686_7_gram292_run0 : Option (Grid 12) := box27686_7_gram292_run0Rows.map Grid.ofRows
private theorem box27686_7_gram292_run0_eq : (box27686_7_gram288_right.bind (run row27686Orientation.signs 10 0x84a798a387a3a341a94087a175a1a471a051a041)) = box27686_7_gram292_run0 := by decide +kernel

private theorem box27686_7_gram292_run : box27686_7_gram288_right.bind (run row27686Orientation.signs 10 0x84a798a387a3a341a94087a175a1a471a051a041) = box27686_7_gram292_run0 :=
  box27686_7_gram292_run0_eq

private def box27686_7_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram292_run0 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram292_left : Option (Grid 12) := box27686_7_gram292_leftRows.map Grid.ofRows
private theorem box27686_7_gram292_left_eq : splitChild? row27686Orientation.signs box27686_7_gram292_run0 0 0 1 7 (-99572289266461) false = box27686_7_gram292_left := by decide +kernel

private def box27686_7_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram292_run0 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram292_right : Option (Grid 12) := box27686_7_gram292_rightRows.map Grid.ofRows
private theorem box27686_7_gram292_right_eq : splitChild? row27686Orientation.signs box27686_7_gram292_run0 0 0 1 7 (-99572289266461) true = box27686_7_gram292_right := by decide +kernel

private def box27686_7_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram292_left.bind (run row27686Orientation.signs 32 0x85b985a998b695b685b696a5b573b7929671a621862195b861a5b265b57385738273817376a28571a62192a0a940b39861a590a38793b783987395739173a0515031a6219740b398b79497a387a392a390a38793a9839873a273527321735371a051a341503140313270a9409840974061a5a67597a387a38493807375a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_7_gram293_run0 : Option (Grid 12) := box27686_7_gram293_run0Rows.map Grid.ofRows
private theorem box27686_7_gram293_run0_eq : (box27686_7_gram292_left.bind (run row27686Orientation.signs 32 0x85b985a998b695b685b696a5b573b7929671a621862195b861a5b265b57385738273817376a28571a62192a0a940b39861a590a38793b783987395739173a0515031a6219740b398b79497a387a392a390a38793a9839873a273527321735371a051a341503140313270a9409840974061a5a67597a387a38493807375a1a4718471a371537143717031)) = box27686_7_gram293_run0 := by decide +kernel

private def box27686_7_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram293_run0.bind (run row27686Orientation.signs 32 0x85b985a998b695b685b696a5b573b7929671a621862195b861a5b265b57385738273817376a28571a62192a0a940b39861a590a38793b783987395739173a0515031a6219740b398b794))).map Grid.toRows)
private def box27686_7_gram293_run32 : Option (Grid 12) := box27686_7_gram293_run32Rows.map Grid.ofRows
private theorem box27686_7_gram293_run32_eq : (box27686_7_gram293_run0.bind (run row27686Orientation.signs 32 0x85b985a998b695b685b696a5b573b7929671a621862195b861a5b265b57385738273817376a28571a62192a0a940b39861a590a38793b783987395739173a0515031a6219740b398b794)) = box27686_7_gram293_run32 := by decide +kernel

private def box27686_7_gram293_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram293_run32.bind (run row27686Orientation.signs 5 0x85b985a998b695b685b6))).map Grid.toRows)
private def box27686_7_gram293_run64 : Option (Grid 12) := box27686_7_gram293_run64Rows.map Grid.ofRows
private theorem box27686_7_gram293_run64_eq : (box27686_7_gram293_run32.bind (run row27686Orientation.signs 5 0x85b985a998b695b685b6)) = box27686_7_gram293_run64 := by decide +kernel

private theorem box27686_7_gram293_run : box27686_7_gram292_left.bind (run row27686Orientation.signs 69 0x85b985a998b695b685b696a5b573b7929671a621862195b861a5b265b57385738273817376a28571a62192a0a940b39861a590a38793b783987395739173a0515031a6219740b398b79497a387a392a390a38793a9839873a273527321735371a051a341503140313270a9409840974061a5a67597a387a38493807375a1a4718471a371537143717031) = box27686_7_gram293_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x85b985a998b695b685b696a5b573b7929671a621862195b861a5b265b57385738273817376a28571a62192a0a940b39861a590a38793b783987395739173a0515031a6219740b398b79497a387a392a390a38793a9839873a273527321735371a051a341503140313270a9409840974061a5a67597a387a38493807375a1a4718471a371537143717031 box27686_7_gram293_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x85b985a998b695b685b696a5b573b7929671a621862195b861a5b265b57385738273817376a28571a62192a0a940b39861a590a38793b783987395739173a0515031a6219740b398b794 box27686_7_gram293_run32_eq (box27686_7_gram293_run64_eq))

def box27686_7_gram293 : Tree 12 := .close 69 0x85b985a998b695b685b696a5b573b7929671a621862195b861a5b265b57385738273817376a28571a62192a0a940b39861a590a38793b783987395739173a0515031a6219740b398b79497a387a392a390a38793a9839873a273527321735371a051a341503140313270a9409840974061a5a67597a387a38493807375a1a4718471a371537143717031
private theorem box27686_7_gram293_checked : box27686_7_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram292_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram293_run (by decide +kernel)

private def box27686_7_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram292_right.bind (run row27686Orientation.signs 32 0x96737692637297627691968163719861926186b996b861a59671a651a621862161a59873827376a2a62192a0a9409740914061a58741a62187a38493a9839783a2732173a051a34140313270984061a5a67597a387a3849380735073914375a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_7_gram294_run0 : Option (Grid 12) := box27686_7_gram294_run0Rows.map Grid.ofRows
private theorem box27686_7_gram294_run0_eq : (box27686_7_gram292_right.bind (run row27686Orientation.signs 32 0x96737692637297627691968163719861926186b996b861a59671a651a621862161a59873827376a2a62192a0a9409740914061a58741a62187a38493a9839783a2732173a051a34140313270984061a5a67597a387a3849380735073914375a1a4718471a371537143717031)) = box27686_7_gram294_run0 := by decide +kernel

private def box27686_7_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram294_run0.bind (run row27686Orientation.signs 22 0x96737692637297627691968163719861926186b996b861a59671a651a621862161a59873827376a2a62192a0))).map Grid.toRows)
private def box27686_7_gram294_run32 : Option (Grid 12) := box27686_7_gram294_run32Rows.map Grid.ofRows
private theorem box27686_7_gram294_run32_eq : (box27686_7_gram294_run0.bind (run row27686Orientation.signs 22 0x96737692637297627691968163719861926186b996b861a59671a651a621862161a59873827376a2a62192a0)) = box27686_7_gram294_run32 := by decide +kernel

private theorem box27686_7_gram294_run : box27686_7_gram292_right.bind (run row27686Orientation.signs 54 0x96737692637297627691968163719861926186b996b861a59671a651a621862161a59873827376a2a62192a0a9409740914061a58741a62187a38493a9839783a2732173a051a34140313270984061a5a67597a387a3849380735073914375a1a4718471a371537143717031) = box27686_7_gram294_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x96737692637297627691968163719861926186b996b861a59671a651a621862161a59873827376a2a62192a0a9409740914061a58741a62187a38493a9839783a2732173a051a34140313270984061a5a67597a387a3849380735073914375a1a4718471a371537143717031 box27686_7_gram294_run0_eq (box27686_7_gram294_run32_eq)

def box27686_7_gram294 : Tree 12 := .close 54 0x96737692637297627691968163719861926186b996b861a59671a651a621862161a59873827376a2a62192a0a9409740914061a58741a62187a38493a9839783a2732173a051a34140313270984061a5a67597a387a3849380735073914375a1a4718471a371537143717031
private theorem box27686_7_gram294_checked : box27686_7_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram292_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram294_run (by decide +kernel)

def box27686_7_gram292 : Tree 12 := .split 10 0x84a798a387a3a341a94087a175a1a471a051a041 1 7 (-99572289266461) box27686_7_gram293 box27686_7_gram294
private theorem box27686_7_gram292_checked : box27686_7_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram288_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram292_run box27686_7_gram292_left_eq box27686_7_gram292_right_eq box27686_7_gram293_checked box27686_7_gram294_checked

def box27686_7_gram288 : Tree 12 := .split 2 0x50737031 1 10 (146547105933030) box27686_7_gram289 box27686_7_gram292
private theorem box27686_7_gram288_checked : box27686_7_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram280_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram288_run box27686_7_gram288_left_eq box27686_7_gram288_right_eq box27686_7_gram289_checked box27686_7_gram292_checked

def box27686_7_gram280 : Tree 12 := .split 1 0xa471 3 7 (196549327751) box27686_7_gram281 box27686_7_gram288
private theorem box27686_7_gram280_checked : box27686_7_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram272_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram280_run box27686_7_gram280_left_eq box27686_7_gram280_right_eq box27686_7_gram281_checked box27686_7_gram288_checked

def box27686_7_gram272 : Tree 12 := .split 7 0x91409230a9419541403191434371 1 10 (134803401766387) box27686_7_gram273 box27686_7_gram280
theorem box27686_7_gram272_checked : box27686_7_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram271_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram272_run box27686_7_gram272_left_eq box27686_7_gram272_right_eq box27686_7_gram273_checked box27686_7_gram280_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
