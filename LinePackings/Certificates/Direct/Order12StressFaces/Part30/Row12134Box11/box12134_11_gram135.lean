module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box11.Bounds

/-! # Gram checks for row 12134 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_11_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram134_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_11_gram135_run0 : Option (Grid 12) := box12134_11_gram135_run0Rows.map Grid.ofRows
private theorem box12134_11_gram135_run0_eq : (box12134_11_gram134_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_11_gram135_run0 := by decide +kernel

private theorem box12134_11_gram135_run : box12134_11_gram134_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_11_gram135_run0 :=
  box12134_11_gram135_run0_eq

private def box12134_11_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram135_run0 0 0 3 9 (162539828117554) false).map Grid.toRows)
private def box12134_11_gram135_left : Option (Grid 12) := box12134_11_gram135_leftRows.map Grid.ofRows
private theorem box12134_11_gram135_left_eq : splitChild? row12134Orientation.signs box12134_11_gram135_run0 0 0 3 9 (162539828117554) false = box12134_11_gram135_left := by decide +kernel

private def box12134_11_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram135_run0 0 0 3 9 (162539828117554) true).map Grid.toRows)
private def box12134_11_gram135_right : Option (Grid 12) := box12134_11_gram135_rightRows.map Grid.ofRows
private theorem box12134_11_gram135_right_eq : splitChild? row12134Orientation.signs box12134_11_gram135_run0 0 0 3 9 (162539828117554) true = box12134_11_gram135_right := by decide +kernel

private theorem box12134_11_gram136_run : box12134_11_gram135_left.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram135_left :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram135_left

private def box12134_11_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram135_left 0 0 3 10 (-71177256309251) false).map Grid.toRows)
private def box12134_11_gram136_left : Option (Grid 12) := box12134_11_gram136_leftRows.map Grid.ofRows
private theorem box12134_11_gram136_left_eq : splitChild? row12134Orientation.signs box12134_11_gram135_left 0 0 3 10 (-71177256309251) false = box12134_11_gram136_left := by decide +kernel

private def box12134_11_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram135_left 0 0 3 10 (-71177256309251) true).map Grid.toRows)
private def box12134_11_gram136_right : Option (Grid 12) := box12134_11_gram136_rightRows.map Grid.ofRows
private theorem box12134_11_gram136_right_eq : splitChild? row12134Orientation.signs box12134_11_gram135_left 0 0 3 10 (-71177256309251) true = box12134_11_gram136_right := by decide +kernel

private theorem box12134_11_gram137_run : box12134_11_gram136_left.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram136_left :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram136_left

private def box12134_11_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram136_left 0 0 9 10 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram137_left : Option (Grid 12) := box12134_11_gram137_leftRows.map Grid.ofRows
private theorem box12134_11_gram137_left_eq : splitChild? row12134Orientation.signs box12134_11_gram136_left 0 0 9 10 (71177256309250) false = box12134_11_gram137_left := by decide +kernel

private def box12134_11_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram136_left 0 0 9 10 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram137_right : Option (Grid 12) := box12134_11_gram137_rightRows.map Grid.ofRows
private theorem box12134_11_gram137_right_eq : splitChild? row12134Orientation.signs box12134_11_gram136_left 0 0 9 10 (71177256309250) true = box12134_11_gram137_right := by decide +kernel

private def box12134_11_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram137_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_11_gram138_run0 : Option (Grid 12) := box12134_11_gram138_run0Rows.map Grid.ofRows
private theorem box12134_11_gram138_run0_eq : (box12134_11_gram137_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_11_gram138_run0 := by decide +kernel

private theorem box12134_11_gram138_run : box12134_11_gram137_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_11_gram138_run0 :=
  box12134_11_gram138_run0_eq

def box12134_11_gram138 : Tree 12 := .close 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_11_gram138_checked : box12134_11_gram138.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram137_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram138_run (by decide +kernel)

private def box12134_11_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram137_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_11_gram139_run0 : Option (Grid 12) := box12134_11_gram139_run0Rows.map Grid.ofRows
private theorem box12134_11_gram139_run0_eq : (box12134_11_gram137_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_11_gram139_run0 := by decide +kernel

private theorem box12134_11_gram139_run : box12134_11_gram137_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_11_gram139_run0 :=
  box12134_11_gram139_run0_eq

private def box12134_11_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram139_run0 0 0 3 9 (139699185165478) false).map Grid.toRows)
private def box12134_11_gram139_left : Option (Grid 12) := box12134_11_gram139_leftRows.map Grid.ofRows
private theorem box12134_11_gram139_left_eq : splitChild? row12134Orientation.signs box12134_11_gram139_run0 0 0 3 9 (139699185165478) false = box12134_11_gram139_left := by decide +kernel

private def box12134_11_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram139_run0 0 0 3 9 (139699185165478) true).map Grid.toRows)
private def box12134_11_gram139_right : Option (Grid 12) := box12134_11_gram139_rightRows.map Grid.ofRows
private theorem box12134_11_gram139_right_eq : splitChild? row12134Orientation.signs box12134_11_gram139_run0 0 0 3 9 (139699185165478) true = box12134_11_gram139_right := by decide +kernel

private def box12134_11_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram139_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_11_gram140_run0 : Option (Grid 12) := box12134_11_gram140_run0Rows.map Grid.ofRows
private theorem box12134_11_gram140_run0_eq : (box12134_11_gram139_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_11_gram140_run0 := by decide +kernel

private theorem box12134_11_gram140_run : box12134_11_gram139_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_11_gram140_run0 :=
  box12134_11_gram140_run0_eq

private def box12134_11_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram140_run0 0 0 3 10 (-94017899261327) false).map Grid.toRows)
private def box12134_11_gram140_left : Option (Grid 12) := box12134_11_gram140_leftRows.map Grid.ofRows
private theorem box12134_11_gram140_left_eq : splitChild? row12134Orientation.signs box12134_11_gram140_run0 0 0 3 10 (-94017899261327) false = box12134_11_gram140_left := by decide +kernel

private def box12134_11_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram140_run0 0 0 3 10 (-94017899261327) true).map Grid.toRows)
private def box12134_11_gram140_right : Option (Grid 12) := box12134_11_gram140_rightRows.map Grid.ofRows
private theorem box12134_11_gram140_right_eq : splitChild? row12134Orientation.signs box12134_11_gram140_run0 0 0 3 10 (-94017899261327) true = box12134_11_gram140_right := by decide +kernel

private theorem box12134_11_gram141_run : box12134_11_gram140_left.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram140_left :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram140_left

private def box12134_11_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram140_left 0 0 9 10 (94017899261326) false).map Grid.toRows)
private def box12134_11_gram141_left : Option (Grid 12) := box12134_11_gram141_leftRows.map Grid.ofRows
private theorem box12134_11_gram141_left_eq : splitChild? row12134Orientation.signs box12134_11_gram140_left 0 0 9 10 (94017899261326) false = box12134_11_gram141_left := by decide +kernel

private def box12134_11_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram140_left 0 0 9 10 (94017899261326) true).map Grid.toRows)
private def box12134_11_gram141_right : Option (Grid 12) := box12134_11_gram141_rightRows.map Grid.ofRows
private theorem box12134_11_gram141_right_eq : splitChild? row12134Orientation.signs box12134_11_gram140_left 0 0 9 10 (94017899261326) true = box12134_11_gram141_right := by decide +kernel

private def box12134_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram141_left.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893))).map Grid.toRows)
private def box12134_11_gram142_run0 : Option (Grid 12) := box12134_11_gram142_run0Rows.map Grid.ofRows
private theorem box12134_11_gram142_run0_eq : (box12134_11_gram141_left.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893)) = box12134_11_gram142_run0 := by decide +kernel

private theorem box12134_11_gram142_run : box12134_11_gram141_left.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893) = box12134_11_gram142_run0 :=
  box12134_11_gram142_run0_eq

def box12134_11_gram142 : Tree 12 := .close 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893
private theorem box12134_11_gram142_checked : box12134_11_gram142.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram141_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram142_run (by decide +kernel)

private def box12134_11_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram141_right.bind (run row12134Orientation.signs 20 0x97a397839741874174ba91a7b7949783874197bab794a1948493978391838173b4a943a987a3a893))).map Grid.toRows)
private def box12134_11_gram143_run0 : Option (Grid 12) := box12134_11_gram143_run0Rows.map Grid.ofRows
private theorem box12134_11_gram143_run0_eq : (box12134_11_gram141_right.bind (run row12134Orientation.signs 20 0x97a397839741874174ba91a7b7949783874197bab794a1948493978391838173b4a943a987a3a893)) = box12134_11_gram143_run0 := by decide +kernel

private theorem box12134_11_gram143_run : box12134_11_gram141_right.bind (run row12134Orientation.signs 20 0x97a397839741874174ba91a7b7949783874197bab794a1948493978391838173b4a943a987a3a893) = box12134_11_gram143_run0 :=
  box12134_11_gram143_run0_eq

def box12134_11_gram143 : Tree 12 := .close 20 0x97a397839741874174ba91a7b7949783874197bab794a1948493978391838173b4a943a987a3a893
private theorem box12134_11_gram143_checked : box12134_11_gram143.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram141_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram143_run (by decide +kernel)

def box12134_11_gram141 : Tree 12 := .split 0 0x0 9 10 (94017899261326) box12134_11_gram142 box12134_11_gram143
private theorem box12134_11_gram141_checked : box12134_11_gram141.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram140_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram141_run box12134_11_gram141_left_eq box12134_11_gram141_right_eq box12134_11_gram142_checked box12134_11_gram143_checked

private def box12134_11_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram140_right.bind (run row12134Orientation.signs 5 0x97bab794978387a3a893))).map Grid.toRows)
private def box12134_11_gram144_run0 : Option (Grid 12) := box12134_11_gram144_run0Rows.map Grid.ofRows
private theorem box12134_11_gram144_run0_eq : (box12134_11_gram140_right.bind (run row12134Orientation.signs 5 0x97bab794978387a3a893)) = box12134_11_gram144_run0 := by decide +kernel

private theorem box12134_11_gram144_run : box12134_11_gram140_right.bind (run row12134Orientation.signs 5 0x97bab794978387a3a893) = box12134_11_gram144_run0 :=
  box12134_11_gram144_run0_eq

private def box12134_11_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram144_run0 0 0 9 10 (94017899261326) false).map Grid.toRows)
private def box12134_11_gram144_left : Option (Grid 12) := box12134_11_gram144_leftRows.map Grid.ofRows
private theorem box12134_11_gram144_left_eq : splitChild? row12134Orientation.signs box12134_11_gram144_run0 0 0 9 10 (94017899261326) false = box12134_11_gram144_left := by decide +kernel

private def box12134_11_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram144_run0 0 0 9 10 (94017899261326) true).map Grid.toRows)
private def box12134_11_gram144_right : Option (Grid 12) := box12134_11_gram144_rightRows.map Grid.ofRows
private theorem box12134_11_gram144_right_eq : splitChild? row12134Orientation.signs box12134_11_gram144_run0 0 0 9 10 (94017899261326) true = box12134_11_gram144_right := by decide +kernel

private def box12134_11_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram144_left.bind (run row12134Orientation.signs 32 0xb23121303210b3a7219772b6b276b1a4917497a3a193719392719341b231324043104210a3b9b3a9a19772b6b276b1a4b394a194917442a3a19391739143403197ba74ba43b9b7a9b4a943a9b3a772b697a4b79497a3))).map Grid.toRows)
private def box12134_11_gram145_run0 : Option (Grid 12) := box12134_11_gram145_run0Rows.map Grid.ofRows
private theorem box12134_11_gram145_run0_eq : (box12134_11_gram144_left.bind (run row12134Orientation.signs 32 0xb23121303210b3a7219772b6b276b1a4917497a3a193719392719341b231324043104210a3b9b3a9a19772b6b276b1a4b394a194917442a3a19391739143403197ba74ba43b9b7a9b4a943a9b3a772b697a4b79497a3)) = box12134_11_gram145_run0 := by decide +kernel

private def box12134_11_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram145_run0.bind (run row12134Orientation.signs 11 0xb23121303210b3a7219772b6b276b1a4917497a3a193))).map Grid.toRows)
private def box12134_11_gram145_run32 : Option (Grid 12) := box12134_11_gram145_run32Rows.map Grid.ofRows
private theorem box12134_11_gram145_run32_eq : (box12134_11_gram145_run0.bind (run row12134Orientation.signs 11 0xb23121303210b3a7219772b6b276b1a4917497a3a193)) = box12134_11_gram145_run32 := by decide +kernel

private theorem box12134_11_gram145_run : box12134_11_gram144_left.bind (run row12134Orientation.signs 43 0xb23121303210b3a7219772b6b276b1a4917497a3a193719392719341b231324043104210a3b9b3a9a19772b6b276b1a4b394a194917442a3a19391739143403197ba74ba43b9b7a9b4a943a9b3a772b697a4b79497a3) = box12134_11_gram145_run32 :=
  run_from_eq row12134Orientation.signs 32 11 0xb23121303210b3a7219772b6b276b1a4917497a3a193719392719341b231324043104210a3b9b3a9a19772b6b276b1a4b394a194917442a3a19391739143403197ba74ba43b9b7a9b4a943a9b3a772b697a4b79497a3 box12134_11_gram145_run0_eq (box12134_11_gram145_run32_eq)

def box12134_11_gram145 : Tree 12 := .close 43 0xb23121303210b3a7219772b6b276b1a4917497a3a193719392719341b231324043104210a3b9b3a9a19772b6b276b1a4b394a194917442a3a19391739143403197ba74ba43b9b7a9b4a943a9b3a772b697a4b79497a3
private theorem box12134_11_gram145_checked : box12134_11_gram145.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram144_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram145_run (by decide +kernel)

private def box12134_11_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram144_right.bind (run row12134Orientation.signs 12 0x304143baa3b9b3a9b3a7b794b3949783b4a943a987a3a893))).map Grid.toRows)
private def box12134_11_gram146_run0 : Option (Grid 12) := box12134_11_gram146_run0Rows.map Grid.ofRows
private theorem box12134_11_gram146_run0_eq : (box12134_11_gram144_right.bind (run row12134Orientation.signs 12 0x304143baa3b9b3a9b3a7b794b3949783b4a943a987a3a893)) = box12134_11_gram146_run0 := by decide +kernel

private theorem box12134_11_gram146_run : box12134_11_gram144_right.bind (run row12134Orientation.signs 12 0x304143baa3b9b3a9b3a7b794b3949783b4a943a987a3a893) = box12134_11_gram146_run0 :=
  box12134_11_gram146_run0_eq

def box12134_11_gram146 : Tree 12 := .close 12 0x304143baa3b9b3a9b3a7b794b3949783b4a943a987a3a893
private theorem box12134_11_gram146_checked : box12134_11_gram146.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram144_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram146_run (by decide +kernel)

def box12134_11_gram144 : Tree 12 := .split 5 0x97bab794978387a3a893 9 10 (94017899261326) box12134_11_gram145 box12134_11_gram146
private theorem box12134_11_gram144_checked : box12134_11_gram144.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram140_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram144_run box12134_11_gram144_left_eq box12134_11_gram144_right_eq box12134_11_gram145_checked box12134_11_gram146_checked

def box12134_11_gram140 : Tree 12 := .split 1 0x8193 3 10 (-94017899261327) box12134_11_gram141 box12134_11_gram144
private theorem box12134_11_gram140_checked : box12134_11_gram140.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram139_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram140_run box12134_11_gram140_left_eq box12134_11_gram140_right_eq box12134_11_gram141_checked box12134_11_gram144_checked

private def box12134_11_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram139_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_11_gram147_run0 : Option (Grid 12) := box12134_11_gram147_run0Rows.map Grid.ofRows
private theorem box12134_11_gram147_run0_eq : (box12134_11_gram139_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_11_gram147_run0 := by decide +kernel

private theorem box12134_11_gram147_run : box12134_11_gram139_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_11_gram147_run0 :=
  box12134_11_gram147_run0_eq

private def box12134_11_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram147_run0 0 0 3 10 (-94017899261327) false).map Grid.toRows)
private def box12134_11_gram147_left : Option (Grid 12) := box12134_11_gram147_leftRows.map Grid.ofRows
private theorem box12134_11_gram147_left_eq : splitChild? row12134Orientation.signs box12134_11_gram147_run0 0 0 3 10 (-94017899261327) false = box12134_11_gram147_left := by decide +kernel

private def box12134_11_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram147_run0 0 0 3 10 (-94017899261327) true).map Grid.toRows)
private def box12134_11_gram147_right : Option (Grid 12) := box12134_11_gram147_rightRows.map Grid.ofRows
private theorem box12134_11_gram147_right_eq : splitChild? row12134Orientation.signs box12134_11_gram147_run0 0 0 3 10 (-94017899261327) true = box12134_11_gram147_right := by decide +kernel

private def box12134_11_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram147_left.bind (run row12134Orientation.signs 5 0x90319183817387a3a893))).map Grid.toRows)
private def box12134_11_gram148_run0 : Option (Grid 12) := box12134_11_gram148_run0Rows.map Grid.ofRows
private theorem box12134_11_gram148_run0_eq : (box12134_11_gram147_left.bind (run row12134Orientation.signs 5 0x90319183817387a3a893)) = box12134_11_gram148_run0 := by decide +kernel

private theorem box12134_11_gram148_run : box12134_11_gram147_left.bind (run row12134Orientation.signs 5 0x90319183817387a3a893) = box12134_11_gram148_run0 :=
  box12134_11_gram148_run0_eq

private def box12134_11_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram148_run0 0 0 9 10 (94017899261326) false).map Grid.toRows)
private def box12134_11_gram148_left : Option (Grid 12) := box12134_11_gram148_leftRows.map Grid.ofRows
private theorem box12134_11_gram148_left_eq : splitChild? row12134Orientation.signs box12134_11_gram148_run0 0 0 9 10 (94017899261326) false = box12134_11_gram148_left := by decide +kernel

private def box12134_11_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram148_run0 0 0 9 10 (94017899261326) true).map Grid.toRows)
private def box12134_11_gram148_right : Option (Grid 12) := box12134_11_gram148_rightRows.map Grid.ofRows
private theorem box12134_11_gram148_right_eq : splitChild? row12134Orientation.signs box12134_11_gram148_run0 0 0 9 10 (94017899261326) true = box12134_11_gram148_right := by decide +kernel

private def box12134_11_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram148_left.bind (run row12134Orientation.signs 11 0x91a7a197917497a397838741a1948493974143a997a4))).map Grid.toRows)
private def box12134_11_gram149_run0 : Option (Grid 12) := box12134_11_gram149_run0Rows.map Grid.ofRows
private theorem box12134_11_gram149_run0_eq : (box12134_11_gram148_left.bind (run row12134Orientation.signs 11 0x91a7a197917497a397838741a1948493974143a997a4)) = box12134_11_gram149_run0 := by decide +kernel

private theorem box12134_11_gram149_run : box12134_11_gram148_left.bind (run row12134Orientation.signs 11 0x91a7a197917497a397838741a1948493974143a997a4) = box12134_11_gram149_run0 :=
  box12134_11_gram149_run0_eq

def box12134_11_gram149 : Tree 12 := .close 11 0x91a7a197917497a397838741a1948493974143a997a4
private theorem box12134_11_gram149_checked : box12134_11_gram149.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram148_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram149_run (by decide +kernel)

private def box12134_11_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram148_right.bind (run row12134Orientation.signs 14 0x4031431040a9439890a490a3a07370818471403143a987a3a893a093))).map Grid.toRows)
private def box12134_11_gram150_run0 : Option (Grid 12) := box12134_11_gram150_run0Rows.map Grid.ofRows
private theorem box12134_11_gram150_run0_eq : (box12134_11_gram148_right.bind (run row12134Orientation.signs 14 0x4031431040a9439890a490a3a07370818471403143a987a3a893a093)) = box12134_11_gram150_run0 := by decide +kernel

private theorem box12134_11_gram150_run : box12134_11_gram148_right.bind (run row12134Orientation.signs 14 0x4031431040a9439890a490a3a07370818471403143a987a3a893a093) = box12134_11_gram150_run0 :=
  box12134_11_gram150_run0_eq

def box12134_11_gram150 : Tree 12 := .close 14 0x4031431040a9439890a490a3a07370818471403143a987a3a893a093
private theorem box12134_11_gram150_checked : box12134_11_gram150.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram148_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram150_run (by decide +kernel)

def box12134_11_gram148 : Tree 12 := .split 5 0x90319183817387a3a893 9 10 (94017899261326) box12134_11_gram149 box12134_11_gram150
private theorem box12134_11_gram148_checked : box12134_11_gram148.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram147_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram148_run box12134_11_gram148_left_eq box12134_11_gram148_right_eq box12134_11_gram149_checked box12134_11_gram150_checked

private def box12134_11_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram147_right.bind (run row12134Orientation.signs 4 0xa073708187a3a893))).map Grid.toRows)
private def box12134_11_gram151_run0 : Option (Grid 12) := box12134_11_gram151_run0Rows.map Grid.ofRows
private theorem box12134_11_gram151_run0_eq : (box12134_11_gram147_right.bind (run row12134Orientation.signs 4 0xa073708187a3a893)) = box12134_11_gram151_run0 := by decide +kernel

private theorem box12134_11_gram151_run : box12134_11_gram147_right.bind (run row12134Orientation.signs 4 0xa073708187a3a893) = box12134_11_gram151_run0 :=
  box12134_11_gram151_run0_eq

private def box12134_11_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram151_run0 0 0 9 10 (94017899261326) false).map Grid.toRows)
private def box12134_11_gram151_left : Option (Grid 12) := box12134_11_gram151_leftRows.map Grid.ofRows
private theorem box12134_11_gram151_left_eq : splitChild? row12134Orientation.signs box12134_11_gram151_run0 0 0 9 10 (94017899261326) false = box12134_11_gram151_left := by decide +kernel

private def box12134_11_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram151_run0 0 0 9 10 (94017899261326) true).map Grid.toRows)
private def box12134_11_gram151_right : Option (Grid 12) := box12134_11_gram151_rightRows.map Grid.ofRows
private theorem box12134_11_gram151_right_eq : splitChild? row12134Orientation.signs box12134_11_gram151_run0 0 0 9 10 (94017899261326) true = box12134_11_gram151_right := by decide +kernel

private def box12134_11_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram151_left.bind (run row12134Orientation.signs 32 0xb0766095b0a490a4a09470a365b250a2b231403121a032404310a210421095b8a197b276b194a094b8a3b7a342a390a39173a0734391709190314031431097ba43bab3a9b3a772b6b794b394917497a397834031b4a943a997a487a390a3a893))).map Grid.toRows)
private def box12134_11_gram152_run0 : Option (Grid 12) := box12134_11_gram152_run0Rows.map Grid.ofRows
private theorem box12134_11_gram152_run0_eq : (box12134_11_gram151_left.bind (run row12134Orientation.signs 32 0xb0766095b0a490a4a09470a365b250a2b231403121a032404310a210421095b8a197b276b194a094b8a3b7a342a390a39173a0734391709190314031431097ba43bab3a9b3a772b6b794b394917497a397834031b4a943a997a487a390a3a893)) = box12134_11_gram152_run0 := by decide +kernel

private def box12134_11_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram152_run0.bind (run row12134Orientation.signs 16 0xb0766095b0a490a4a09470a365b250a2b231403121a032404310a210421095b8))).map Grid.toRows)
private def box12134_11_gram152_run32 : Option (Grid 12) := box12134_11_gram152_run32Rows.map Grid.ofRows
private theorem box12134_11_gram152_run32_eq : (box12134_11_gram152_run0.bind (run row12134Orientation.signs 16 0xb0766095b0a490a4a09470a365b250a2b231403121a032404310a210421095b8)) = box12134_11_gram152_run32 := by decide +kernel

private theorem box12134_11_gram152_run : box12134_11_gram151_left.bind (run row12134Orientation.signs 48 0xb0766095b0a490a4a09470a365b250a2b231403121a032404310a210421095b8a197b276b194a094b8a3b7a342a390a39173a0734391709190314031431097ba43bab3a9b3a772b6b794b394917497a397834031b4a943a997a487a390a3a893) = box12134_11_gram152_run32 :=
  run_from_eq row12134Orientation.signs 32 16 0xb0766095b0a490a4a09470a365b250a2b231403121a032404310a210421095b8a197b276b194a094b8a3b7a342a390a39173a0734391709190314031431097ba43bab3a9b3a772b6b794b394917497a397834031b4a943a997a487a390a3a893 box12134_11_gram152_run0_eq (box12134_11_gram152_run32_eq)

def box12134_11_gram152 : Tree 12 := .close 48 0xb0766095b0a490a4a09470a365b250a2b231403121a032404310a210421095b8a197b276b194a094b8a3b7a342a390a39173a0734391709190314031431097ba43bab3a9b3a772b6b794b394917497a397834031b4a943a997a487a390a3a893
private theorem box12134_11_gram152_checked : box12134_11_gram152.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram151_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram152_run (by decide +kernel)

private def box12134_11_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram151_right.bind (run row12134Orientation.signs 13 0xa09490a3a0734031431070848493a0934031431090a4403143a9))).map Grid.toRows)
private def box12134_11_gram153_run0 : Option (Grid 12) := box12134_11_gram153_run0Rows.map Grid.ofRows
private theorem box12134_11_gram153_run0_eq : (box12134_11_gram151_right.bind (run row12134Orientation.signs 13 0xa09490a3a0734031431070848493a0934031431090a4403143a9)) = box12134_11_gram153_run0 := by decide +kernel

private theorem box12134_11_gram153_run : box12134_11_gram151_right.bind (run row12134Orientation.signs 13 0xa09490a3a0734031431070848493a0934031431090a4403143a9) = box12134_11_gram153_run0 :=
  box12134_11_gram153_run0_eq

def box12134_11_gram153 : Tree 12 := .close 13 0xa09490a3a0734031431070848493a0934031431090a4403143a9
private theorem box12134_11_gram153_checked : box12134_11_gram153.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram151_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram153_run (by decide +kernel)

def box12134_11_gram151 : Tree 12 := .split 4 0xa073708187a3a893 9 10 (94017899261326) box12134_11_gram152 box12134_11_gram153
private theorem box12134_11_gram151_checked : box12134_11_gram151.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram147_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram151_run box12134_11_gram151_left_eq box12134_11_gram151_right_eq box12134_11_gram152_checked box12134_11_gram153_checked

def box12134_11_gram147 : Tree 12 := .split 1 0x8193 3 10 (-94017899261327) box12134_11_gram148 box12134_11_gram151
private theorem box12134_11_gram147_checked : box12134_11_gram147.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram139_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram147_run box12134_11_gram147_left_eq box12134_11_gram147_right_eq box12134_11_gram148_checked box12134_11_gram151_checked

def box12134_11_gram139 : Tree 12 := .split 1 0xb4a9 3 9 (139699185165478) box12134_11_gram140 box12134_11_gram147
private theorem box12134_11_gram139_checked : box12134_11_gram139.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram137_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram139_run box12134_11_gram139_left_eq box12134_11_gram139_right_eq box12134_11_gram140_checked box12134_11_gram147_checked

def box12134_11_gram137 : Tree 12 := .split 0 0x0 9 10 (71177256309250) box12134_11_gram138 box12134_11_gram139
private theorem box12134_11_gram137_checked : box12134_11_gram137.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram136_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram137_run box12134_11_gram137_left_eq box12134_11_gram137_right_eq box12134_11_gram138_checked box12134_11_gram139_checked

private theorem box12134_11_gram154_run : box12134_11_gram136_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram136_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram136_right

private def box12134_11_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram136_right 0 0 9 10 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram154_left : Option (Grid 12) := box12134_11_gram154_leftRows.map Grid.ofRows
private theorem box12134_11_gram154_left_eq : splitChild? row12134Orientation.signs box12134_11_gram136_right 0 0 9 10 (71177256309250) false = box12134_11_gram154_left := by decide +kernel

private def box12134_11_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram136_right 0 0 9 10 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram154_right : Option (Grid 12) := box12134_11_gram154_rightRows.map Grid.ofRows
private theorem box12134_11_gram154_right_eq : splitChild? row12134Orientation.signs box12134_11_gram136_right 0 0 9 10 (71177256309250) true = box12134_11_gram154_right := by decide +kernel

private def box12134_11_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram154_left.bind (run row12134Orientation.signs 19 0x304143a9a9b493a44310b4a94031431043a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_11_gram155_run0 : Option (Grid 12) := box12134_11_gram155_run0Rows.map Grid.ofRows
private theorem box12134_11_gram155_run0_eq : (box12134_11_gram154_left.bind (run row12134Orientation.signs 19 0x304143a9a9b493a44310b4a94031431043a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_11_gram155_run0 := by decide +kernel

private theorem box12134_11_gram155_run : box12134_11_gram154_left.bind (run row12134Orientation.signs 19 0x304143a9a9b493a44310b4a94031431043a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_11_gram155_run0 :=
  box12134_11_gram155_run0_eq

def box12134_11_gram155 : Tree 12 := .close 19 0x304143a9a9b493a44310b4a94031431043a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_11_gram155_checked : box12134_11_gram155.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram154_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram155_run (by decide +kernel)

private def box12134_11_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram154_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_11_gram156_run0 : Option (Grid 12) := box12134_11_gram156_run0Rows.map Grid.ofRows
private theorem box12134_11_gram156_run0_eq : (box12134_11_gram154_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_11_gram156_run0 := by decide +kernel

private theorem box12134_11_gram156_run : box12134_11_gram154_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_11_gram156_run0 :=
  box12134_11_gram156_run0_eq

private def box12134_11_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram156_run0 0 0 3 10 (-48336613357175) false).map Grid.toRows)
private def box12134_11_gram156_left : Option (Grid 12) := box12134_11_gram156_leftRows.map Grid.ofRows
private theorem box12134_11_gram156_left_eq : splitChild? row12134Orientation.signs box12134_11_gram156_run0 0 0 3 10 (-48336613357175) false = box12134_11_gram156_left := by decide +kernel

private def box12134_11_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram156_run0 0 0 3 10 (-48336613357175) true).map Grid.toRows)
private def box12134_11_gram156_right : Option (Grid 12) := box12134_11_gram156_rightRows.map Grid.ofRows
private theorem box12134_11_gram156_right_eq : splitChild? row12134Orientation.signs box12134_11_gram156_run0 0 0 3 10 (-48336613357175) true = box12134_11_gram156_right := by decide +kernel

private theorem box12134_11_gram157_run : box12134_11_gram156_left.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram156_left :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram156_left

private def box12134_11_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram156_left 0 0 3 9 (139699185165478) false).map Grid.toRows)
private def box12134_11_gram157_left : Option (Grid 12) := box12134_11_gram157_leftRows.map Grid.ofRows
private theorem box12134_11_gram157_left_eq : splitChild? row12134Orientation.signs box12134_11_gram156_left 0 0 3 9 (139699185165478) false = box12134_11_gram157_left := by decide +kernel

private def box12134_11_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram156_left 0 0 3 9 (139699185165478) true).map Grid.toRows)
private def box12134_11_gram157_right : Option (Grid 12) := box12134_11_gram157_rightRows.map Grid.ofRows
private theorem box12134_11_gram157_right_eq : splitChild? row12134Orientation.signs box12134_11_gram156_left 0 0 3 9 (139699185165478) true = box12134_11_gram157_right := by decide +kernel

private def box12134_11_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram157_left.bind (run row12134Orientation.signs 32 0xa07370434031431043bab3a7b794b394a094708484939783a0439043804340318740431043bab3a7b794b39497839031403187404310708484934031431043bab3a9b3944031431040314310b3a7403143a9))).map Grid.toRows)
private def box12134_11_gram158_run0 : Option (Grid 12) := box12134_11_gram158_run0Rows.map Grid.ofRows
private theorem box12134_11_gram158_run0_eq : (box12134_11_gram157_left.bind (run row12134Orientation.signs 32 0xa07370434031431043bab3a7b794b394a094708484939783a0439043804340318740431043bab3a7b794b39497839031403187404310708484934031431043bab3a9b3944031431040314310b3a7403143a9)) = box12134_11_gram158_run0 := by decide +kernel

private def box12134_11_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram158_run0.bind (run row12134Orientation.signs 9 0xa07370434031431043bab3a7b794b394a094))).map Grid.toRows)
private def box12134_11_gram158_run32 : Option (Grid 12) := box12134_11_gram158_run32Rows.map Grid.ofRows
private theorem box12134_11_gram158_run32_eq : (box12134_11_gram158_run0.bind (run row12134Orientation.signs 9 0xa07370434031431043bab3a7b794b394a094)) = box12134_11_gram158_run32 := by decide +kernel

private theorem box12134_11_gram158_run : box12134_11_gram157_left.bind (run row12134Orientation.signs 41 0xa07370434031431043bab3a7b794b394a094708484939783a0439043804340318740431043bab3a7b794b39497839031403187404310708484934031431043bab3a9b3944031431040314310b3a7403143a9) = box12134_11_gram158_run32 :=
  run_from_eq row12134Orientation.signs 32 9 0xa07370434031431043bab3a7b794b394a094708484939783a0439043804340318740431043bab3a7b794b39497839031403187404310708484934031431043bab3a9b3944031431040314310b3a7403143a9 box12134_11_gram158_run0_eq (box12134_11_gram158_run32_eq)

def box12134_11_gram158 : Tree 12 := .close 41 0xa07370434031431043bab3a7b794b394a094708484939783a0439043804340318740431043bab3a7b794b39497839031403187404310708484934031431043bab3a9b3944031431040314310b3a7403143a9
private theorem box12134_11_gram158_checked : box12134_11_gram158.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram157_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram158_run (by decide +kernel)

private theorem box12134_11_gram159_run : box12134_11_gram157_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram157_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram157_right

private def box12134_11_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram157_right 0 0 9 10 (94017899261326) false).map Grid.toRows)
private def box12134_11_gram159_left : Option (Grid 12) := box12134_11_gram159_leftRows.map Grid.ofRows
private theorem box12134_11_gram159_left_eq : splitChild? row12134Orientation.signs box12134_11_gram157_right 0 0 9 10 (94017899261326) false = box12134_11_gram159_left := by decide +kernel

private def box12134_11_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram157_right 0 0 9 10 (94017899261326) true).map Grid.toRows)
private def box12134_11_gram159_right : Option (Grid 12) := box12134_11_gram159_rightRows.map Grid.ofRows
private theorem box12134_11_gram159_right_eq : splitChild? row12134Orientation.signs box12134_11_gram157_right 0 0 9 10 (94017899261326) true = box12134_11_gram159_right := by decide +kernel

private def box12134_11_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram159_left.bind (run row12134Orientation.signs 6 0x93a4431040314310403143a9))).map Grid.toRows)
private def box12134_11_gram160_run0 : Option (Grid 12) := box12134_11_gram160_run0Rows.map Grid.ofRows
private theorem box12134_11_gram160_run0_eq : (box12134_11_gram159_left.bind (run row12134Orientation.signs 6 0x93a4431040314310403143a9)) = box12134_11_gram160_run0 := by decide +kernel

private theorem box12134_11_gram160_run : box12134_11_gram159_left.bind (run row12134Orientation.signs 6 0x93a4431040314310403143a9) = box12134_11_gram160_run0 :=
  box12134_11_gram160_run0_eq

def box12134_11_gram160 : Tree 12 := .close 6 0x93a4431040314310403143a9
private theorem box12134_11_gram160_checked : box12134_11_gram160.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram159_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram160_run (by decide +kernel)

private def box12134_11_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram159_right.bind (run row12134Orientation.signs 11 0xa94343104031431043bab3a9b3a7b3944031b4a943a9))).map Grid.toRows)
private def box12134_11_gram161_run0 : Option (Grid 12) := box12134_11_gram161_run0Rows.map Grid.ofRows
private theorem box12134_11_gram161_run0_eq : (box12134_11_gram159_right.bind (run row12134Orientation.signs 11 0xa94343104031431043bab3a9b3a7b3944031b4a943a9)) = box12134_11_gram161_run0 := by decide +kernel

private theorem box12134_11_gram161_run : box12134_11_gram159_right.bind (run row12134Orientation.signs 11 0xa94343104031431043bab3a9b3a7b3944031b4a943a9) = box12134_11_gram161_run0 :=
  box12134_11_gram161_run0_eq

def box12134_11_gram161 : Tree 12 := .close 11 0xa94343104031431043bab3a9b3a7b3944031b4a943a9
private theorem box12134_11_gram161_checked : box12134_11_gram161.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram159_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram161_run (by decide +kernel)

def box12134_11_gram159 : Tree 12 := .split 0 0x0 9 10 (94017899261326) box12134_11_gram160 box12134_11_gram161
private theorem box12134_11_gram159_checked : box12134_11_gram159.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram157_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram159_run box12134_11_gram159_left_eq box12134_11_gram159_right_eq box12134_11_gram160_checked box12134_11_gram161_checked

def box12134_11_gram157 : Tree 12 := .split 0 0x0 3 9 (139699185165478) box12134_11_gram158 box12134_11_gram159
private theorem box12134_11_gram157_checked : box12134_11_gram157.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram156_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram157_run box12134_11_gram157_left_eq box12134_11_gram157_right_eq box12134_11_gram158_checked box12134_11_gram159_checked

private theorem box12134_11_gram162_run : box12134_11_gram156_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram156_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram156_right

private def box12134_11_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram156_right 0 0 3 9 (139699185165478) false).map Grid.toRows)
private def box12134_11_gram162_left : Option (Grid 12) := box12134_11_gram162_leftRows.map Grid.ofRows
private theorem box12134_11_gram162_left_eq : splitChild? row12134Orientation.signs box12134_11_gram156_right 0 0 3 9 (139699185165478) false = box12134_11_gram162_left := by decide +kernel

private def box12134_11_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram156_right 0 0 3 9 (139699185165478) true).map Grid.toRows)
private def box12134_11_gram162_right : Option (Grid 12) := box12134_11_gram162_rightRows.map Grid.ofRows
private theorem box12134_11_gram162_right_eq : splitChild? row12134Orientation.signs box12134_11_gram156_right 0 0 3 9 (139699185165478) true = box12134_11_gram162_right := by decide +kernel

private def box12134_11_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram162_left.bind (run row12134Orientation.signs 6 0x93a4431040314310403143a9))).map Grid.toRows)
private def box12134_11_gram163_run0 : Option (Grid 12) := box12134_11_gram163_run0Rows.map Grid.ofRows
private theorem box12134_11_gram163_run0_eq : (box12134_11_gram162_left.bind (run row12134Orientation.signs 6 0x93a4431040314310403143a9)) = box12134_11_gram163_run0 := by decide +kernel

private theorem box12134_11_gram163_run : box12134_11_gram162_left.bind (run row12134Orientation.signs 6 0x93a4431040314310403143a9) = box12134_11_gram163_run0 :=
  box12134_11_gram163_run0_eq

def box12134_11_gram163 : Tree 12 := .close 6 0x93a4431040314310403143a9
private theorem box12134_11_gram163_checked : box12134_11_gram163.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram162_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram163_run (by decide +kernel)

private theorem box12134_11_gram164_run : box12134_11_gram162_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram162_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram162_right

private def box12134_11_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram162_right 0 0 9 10 (94017899261326) false).map Grid.toRows)
private def box12134_11_gram164_left : Option (Grid 12) := box12134_11_gram164_leftRows.map Grid.ofRows
private theorem box12134_11_gram164_left_eq : splitChild? row12134Orientation.signs box12134_11_gram162_right 0 0 9 10 (94017899261326) false = box12134_11_gram164_left := by decide +kernel

private def box12134_11_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram162_right 0 0 9 10 (94017899261326) true).map Grid.toRows)
private def box12134_11_gram164_right : Option (Grid 12) := box12134_11_gram164_rightRows.map Grid.ofRows
private theorem box12134_11_gram164_right_eq : splitChild? row12134Orientation.signs box12134_11_gram162_right 0 0 9 10 (94017899261326) true = box12134_11_gram164_right := by decide +kernel

private def box12134_11_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram164_left.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_11_gram165_run0 : Option (Grid 12) := box12134_11_gram165_run0Rows.map Grid.ofRows
private theorem box12134_11_gram165_run0_eq : (box12134_11_gram164_left.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_11_gram165_run0 := by decide +kernel

private theorem box12134_11_gram165_run : box12134_11_gram164_left.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_11_gram165_run0 :=
  box12134_11_gram165_run0_eq

def box12134_11_gram165 : Tree 12 := .close 2 0x304143a9
private theorem box12134_11_gram165_checked : box12134_11_gram165.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram164_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram165_run (by decide +kernel)

private def box12134_11_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram164_right.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_11_gram166_run0 : Option (Grid 12) := box12134_11_gram166_run0Rows.map Grid.ofRows
private theorem box12134_11_gram166_run0_eq : (box12134_11_gram164_right.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_11_gram166_run0 := by decide +kernel

private theorem box12134_11_gram166_run : box12134_11_gram164_right.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_11_gram166_run0 :=
  box12134_11_gram166_run0_eq

def box12134_11_gram166 : Tree 12 := .close 2 0x304143a9
private theorem box12134_11_gram166_checked : box12134_11_gram166.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram164_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram166_run (by decide +kernel)

def box12134_11_gram164 : Tree 12 := .split 0 0x0 9 10 (94017899261326) box12134_11_gram165 box12134_11_gram166
private theorem box12134_11_gram164_checked : box12134_11_gram164.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram162_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram164_run box12134_11_gram164_left_eq box12134_11_gram164_right_eq box12134_11_gram165_checked box12134_11_gram166_checked

def box12134_11_gram162 : Tree 12 := .split 0 0x0 3 9 (139699185165478) box12134_11_gram163 box12134_11_gram164
private theorem box12134_11_gram162_checked : box12134_11_gram162.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram156_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram162_run box12134_11_gram162_left_eq box12134_11_gram162_right_eq box12134_11_gram163_checked box12134_11_gram164_checked

def box12134_11_gram156 : Tree 12 := .split 1 0xb4a9 3 10 (-48336613357175) box12134_11_gram157 box12134_11_gram162
private theorem box12134_11_gram156_checked : box12134_11_gram156.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram154_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram156_run box12134_11_gram156_left_eq box12134_11_gram156_right_eq box12134_11_gram157_checked box12134_11_gram162_checked

def box12134_11_gram154 : Tree 12 := .split 0 0x0 9 10 (71177256309250) box12134_11_gram155 box12134_11_gram156
private theorem box12134_11_gram154_checked : box12134_11_gram154.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram136_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram154_run box12134_11_gram154_left_eq box12134_11_gram154_right_eq box12134_11_gram155_checked box12134_11_gram156_checked

def box12134_11_gram136 : Tree 12 := .split 0 0x0 3 10 (-71177256309251) box12134_11_gram137 box12134_11_gram154
private theorem box12134_11_gram136_checked : box12134_11_gram136.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram135_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram136_run box12134_11_gram136_left_eq box12134_11_gram136_right_eq box12134_11_gram137_checked box12134_11_gram154_checked

private theorem box12134_11_gram167_run : box12134_11_gram135_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram135_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram135_right

private def box12134_11_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram135_right 0 0 3 10 (-71177256309251) false).map Grid.toRows)
private def box12134_11_gram167_left : Option (Grid 12) := box12134_11_gram167_leftRows.map Grid.ofRows
private theorem box12134_11_gram167_left_eq : splitChild? row12134Orientation.signs box12134_11_gram135_right 0 0 3 10 (-71177256309251) false = box12134_11_gram167_left := by decide +kernel

private def box12134_11_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram135_right 0 0 3 10 (-71177256309251) true).map Grid.toRows)
private def box12134_11_gram167_right : Option (Grid 12) := box12134_11_gram167_rightRows.map Grid.ofRows
private theorem box12134_11_gram167_right_eq : splitChild? row12134Orientation.signs box12134_11_gram135_right 0 0 3 10 (-71177256309251) true = box12134_11_gram167_right := by decide +kernel

private theorem box12134_11_gram168_run : box12134_11_gram167_left.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram167_left :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram167_left

private def box12134_11_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram167_left 0 0 9 10 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram168_left : Option (Grid 12) := box12134_11_gram168_leftRows.map Grid.ofRows
private theorem box12134_11_gram168_left_eq : splitChild? row12134Orientation.signs box12134_11_gram167_left 0 0 9 10 (71177256309250) false = box12134_11_gram168_left := by decide +kernel

private def box12134_11_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram167_left 0 0 9 10 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram168_right : Option (Grid 12) := box12134_11_gram168_rightRows.map Grid.ofRows
private theorem box12134_11_gram168_right_eq : splitChild? row12134Orientation.signs box12134_11_gram167_left 0 0 9 10 (71177256309250) true = box12134_11_gram168_right := by decide +kernel

private def box12134_11_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram168_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_11_gram169_run0 : Option (Grid 12) := box12134_11_gram169_run0Rows.map Grid.ofRows
private theorem box12134_11_gram169_run0_eq : (box12134_11_gram168_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_11_gram169_run0 := by decide +kernel

private theorem box12134_11_gram169_run : box12134_11_gram168_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_11_gram169_run0 :=
  box12134_11_gram169_run0_eq

def box12134_11_gram169 : Tree 12 := .close 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_11_gram169_checked : box12134_11_gram169.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram168_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram169_run (by decide +kernel)

private def box12134_11_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram168_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_11_gram170_run0 : Option (Grid 12) := box12134_11_gram170_run0Rows.map Grid.ofRows
private theorem box12134_11_gram170_run0_eq : (box12134_11_gram168_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_11_gram170_run0 := by decide +kernel

private theorem box12134_11_gram170_run : box12134_11_gram168_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_11_gram170_run0 :=
  box12134_11_gram170_run0_eq

private def box12134_11_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram170_run0 0 0 3 9 (185380471069630) false).map Grid.toRows)
private def box12134_11_gram170_left : Option (Grid 12) := box12134_11_gram170_leftRows.map Grid.ofRows
private theorem box12134_11_gram170_left_eq : splitChild? row12134Orientation.signs box12134_11_gram170_run0 0 0 3 9 (185380471069630) false = box12134_11_gram170_left := by decide +kernel

private def box12134_11_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram170_run0 0 0 3 9 (185380471069630) true).map Grid.toRows)
private def box12134_11_gram170_right : Option (Grid 12) := box12134_11_gram170_rightRows.map Grid.ofRows
private theorem box12134_11_gram170_right_eq : splitChild? row12134Orientation.signs box12134_11_gram170_run0 0 0 3 9 (185380471069630) true = box12134_11_gram170_right := by decide +kernel

private def box12134_11_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram170_left.bind (run row12134Orientation.signs 3 0x873181939183))).map Grid.toRows)
private def box12134_11_gram171_run0 : Option (Grid 12) := box12134_11_gram171_run0Rows.map Grid.ofRows
private theorem box12134_11_gram171_run0_eq : (box12134_11_gram170_left.bind (run row12134Orientation.signs 3 0x873181939183)) = box12134_11_gram171_run0 := by decide +kernel

private theorem box12134_11_gram171_run : box12134_11_gram170_left.bind (run row12134Orientation.signs 3 0x873181939183) = box12134_11_gram171_run0 :=
  box12134_11_gram171_run0_eq

private def box12134_11_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram171_run0 0 0 3 10 (-94017899261327) false).map Grid.toRows)
private def box12134_11_gram171_left : Option (Grid 12) := box12134_11_gram171_leftRows.map Grid.ofRows
private theorem box12134_11_gram171_left_eq : splitChild? row12134Orientation.signs box12134_11_gram171_run0 0 0 3 10 (-94017899261327) false = box12134_11_gram171_left := by decide +kernel

private def box12134_11_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram171_run0 0 0 3 10 (-94017899261327) true).map Grid.toRows)
private def box12134_11_gram171_right : Option (Grid 12) := box12134_11_gram171_rightRows.map Grid.ofRows
private theorem box12134_11_gram171_right_eq : splitChild? row12134Orientation.signs box12134_11_gram171_run0 0 0 3 10 (-94017899261327) true = box12134_11_gram171_right := by decide +kernel

private def box12134_11_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram171_left.bind (run row12134Orientation.signs 17 0x431040a9439890a490a38493a073a04370818471403143988173847143a787a3a893))).map Grid.toRows)
private def box12134_11_gram172_run0 : Option (Grid 12) := box12134_11_gram172_run0Rows.map Grid.ofRows
private theorem box12134_11_gram172_run0_eq : (box12134_11_gram171_left.bind (run row12134Orientation.signs 17 0x431040a9439890a490a38493a073a04370818471403143988173847143a787a3a893)) = box12134_11_gram172_run0 := by decide +kernel

private theorem box12134_11_gram172_run : box12134_11_gram171_left.bind (run row12134Orientation.signs 17 0x431040a9439890a490a38493a073a04370818471403143988173847143a787a3a893) = box12134_11_gram172_run0 :=
  box12134_11_gram172_run0_eq

def box12134_11_gram172 : Tree 12 := .close 17 0x431040a9439890a490a38493a073a04370818471403143988173847143a787a3a893
private theorem box12134_11_gram172_checked : box12134_11_gram172.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram171_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram172_run (by decide +kernel)

private theorem box12134_11_gram173_run : box12134_11_gram171_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram171_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram171_right

private def box12134_11_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram171_right 0 0 9 10 (94017899261326) false).map Grid.toRows)
private def box12134_11_gram173_left : Option (Grid 12) := box12134_11_gram173_leftRows.map Grid.ofRows
private theorem box12134_11_gram173_left_eq : splitChild? row12134Orientation.signs box12134_11_gram171_right 0 0 9 10 (94017899261326) false = box12134_11_gram173_left := by decide +kernel

private def box12134_11_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram171_right 0 0 9 10 (94017899261326) true).map Grid.toRows)
private def box12134_11_gram173_right : Option (Grid 12) := box12134_11_gram173_rightRows.map Grid.ofRows
private theorem box12134_11_gram173_right_eq : splitChild? row12134Orientation.signs box12134_11_gram171_right 0 0 9 10 (94017899261326) true = box12134_11_gram173_right := by decide +kernel

private theorem box12134_11_gram174_run : box12134_11_gram173_left.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram173_left :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram173_left

private def box12134_11_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram173_left 0 0 3 9 (173960149593592) false).map Grid.toRows)
private def box12134_11_gram174_left : Option (Grid 12) := box12134_11_gram174_leftRows.map Grid.ofRows
private theorem box12134_11_gram174_left_eq : splitChild? row12134Orientation.signs box12134_11_gram173_left 0 0 3 9 (173960149593592) false = box12134_11_gram174_left := by decide +kernel

private def box12134_11_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram173_left 0 0 3 9 (173960149593592) true).map Grid.toRows)
private def box12134_11_gram174_right : Option (Grid 12) := box12134_11_gram174_rightRows.map Grid.ofRows
private theorem box12134_11_gram174_right_eq : splitChild? row12134Orientation.signs box12134_11_gram173_left 0 0 3 9 (173960149593592) true = box12134_11_gram174_right := by decide +kernel

private def box12134_11_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram174_left.bind (run row12134Orientation.signs 17 0x7430431070a940a990a4a09490a39783a073a04370819031403143a987a3a8938193))).map Grid.toRows)
private def box12134_11_gram175_run0 : Option (Grid 12) := box12134_11_gram175_run0Rows.map Grid.ofRows
private theorem box12134_11_gram175_run0_eq : (box12134_11_gram174_left.bind (run row12134Orientation.signs 17 0x7430431070a940a990a4a09490a39783a073a04370819031403143a987a3a8938193)) = box12134_11_gram175_run0 := by decide +kernel

private theorem box12134_11_gram175_run : box12134_11_gram174_left.bind (run row12134Orientation.signs 17 0x7430431070a940a990a4a09490a39783a073a04370819031403143a987a3a8938193) = box12134_11_gram175_run0 :=
  box12134_11_gram175_run0_eq

def box12134_11_gram175 : Tree 12 := .close 17 0x7430431070a940a990a4a09490a39783a073a04370819031403143a987a3a8938193
private theorem box12134_11_gram175_checked : box12134_11_gram175.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram174_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram175_run (by decide +kernel)

private def box12134_11_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram174_right.bind (run row12134Orientation.signs 17 0xa09490a3a07370919031403143a94398917497a390a39783a073847187a3a8938193))).map Grid.toRows)
private def box12134_11_gram176_run0 : Option (Grid 12) := box12134_11_gram176_run0Rows.map Grid.ofRows
private theorem box12134_11_gram176_run0_eq : (box12134_11_gram174_right.bind (run row12134Orientation.signs 17 0xa09490a3a07370919031403143a94398917497a390a39783a073847187a3a8938193)) = box12134_11_gram176_run0 := by decide +kernel

private theorem box12134_11_gram176_run : box12134_11_gram174_right.bind (run row12134Orientation.signs 17 0xa09490a3a07370919031403143a94398917497a390a39783a073847187a3a8938193) = box12134_11_gram176_run0 :=
  box12134_11_gram176_run0_eq

def box12134_11_gram176 : Tree 12 := .close 17 0xa09490a3a07370919031403143a94398917497a390a39783a073847187a3a8938193
private theorem box12134_11_gram176_checked : box12134_11_gram176.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram174_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram176_run (by decide +kernel)

def box12134_11_gram174 : Tree 12 := .split 0 0x0 3 9 (173960149593592) box12134_11_gram175 box12134_11_gram176
private theorem box12134_11_gram174_checked : box12134_11_gram174.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram173_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram174_run box12134_11_gram174_left_eq box12134_11_gram174_right_eq box12134_11_gram175_checked box12134_11_gram176_checked

private def box12134_11_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram173_right.bind (run row12134Orientation.signs 20 0xa0944031431040a9439890a490a3a093a0737081847190314031439891838173847143a987a3a893))).map Grid.toRows)
private def box12134_11_gram177_run0 : Option (Grid 12) := box12134_11_gram177_run0Rows.map Grid.ofRows
private theorem box12134_11_gram177_run0_eq : (box12134_11_gram173_right.bind (run row12134Orientation.signs 20 0xa0944031431040a9439890a490a3a093a0737081847190314031439891838173847143a987a3a893)) = box12134_11_gram177_run0 := by decide +kernel

private theorem box12134_11_gram177_run : box12134_11_gram173_right.bind (run row12134Orientation.signs 20 0xa0944031431040a9439890a490a3a093a0737081847190314031439891838173847143a987a3a893) = box12134_11_gram177_run0 :=
  box12134_11_gram177_run0_eq

def box12134_11_gram177 : Tree 12 := .close 20 0xa0944031431040a9439890a490a3a093a0737081847190314031439891838173847143a987a3a893
private theorem box12134_11_gram177_checked : box12134_11_gram177.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram173_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram177_run (by decide +kernel)

def box12134_11_gram173 : Tree 12 := .split 0 0x0 9 10 (94017899261326) box12134_11_gram174 box12134_11_gram177
private theorem box12134_11_gram173_checked : box12134_11_gram173.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram171_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram173_run box12134_11_gram173_left_eq box12134_11_gram173_right_eq box12134_11_gram174_checked box12134_11_gram177_checked

def box12134_11_gram171 : Tree 12 := .split 3 0x873181939183 3 10 (-94017899261327) box12134_11_gram172 box12134_11_gram173
private theorem box12134_11_gram171_checked : box12134_11_gram171.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram170_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram171_run box12134_11_gram171_left_eq box12134_11_gram171_right_eq box12134_11_gram172_checked box12134_11_gram173_checked

private def box12134_11_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram170_right.bind (run row12134Orientation.signs 8 0x403143107081403143a9439881939183))).map Grid.toRows)
private def box12134_11_gram178_run0 : Option (Grid 12) := box12134_11_gram178_run0Rows.map Grid.ofRows
private theorem box12134_11_gram178_run0_eq : (box12134_11_gram170_right.bind (run row12134Orientation.signs 8 0x403143107081403143a9439881939183)) = box12134_11_gram178_run0 := by decide +kernel

private theorem box12134_11_gram178_run : box12134_11_gram170_right.bind (run row12134Orientation.signs 8 0x403143107081403143a9439881939183) = box12134_11_gram178_run0 :=
  box12134_11_gram178_run0_eq

private def box12134_11_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram178_run0 0 0 3 10 (-94017899261327) false).map Grid.toRows)
private def box12134_11_gram178_left : Option (Grid 12) := box12134_11_gram178_leftRows.map Grid.ofRows
private theorem box12134_11_gram178_left_eq : splitChild? row12134Orientation.signs box12134_11_gram178_run0 0 0 3 10 (-94017899261327) false = box12134_11_gram178_left := by decide +kernel

private def box12134_11_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram178_run0 0 0 3 10 (-94017899261327) true).map Grid.toRows)
private def box12134_11_gram178_right : Option (Grid 12) := box12134_11_gram178_rightRows.map Grid.ofRows
private theorem box12134_11_gram178_right_eq : splitChild? row12134Orientation.signs box12134_11_gram178_run0 0 0 3 10 (-94017899261327) true = box12134_11_gram178_right := by decide +kernel

private def box12134_11_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram178_left.bind (run row12134Orientation.signs 14 0xa09490a3a093a07370814081849090a487a390a3a893a07340314310))).map Grid.toRows)
private def box12134_11_gram179_run0 : Option (Grid 12) := box12134_11_gram179_run0Rows.map Grid.ofRows
private theorem box12134_11_gram179_run0_eq : (box12134_11_gram178_left.bind (run row12134Orientation.signs 14 0xa09490a3a093a07370814081849090a487a390a3a893a07340314310)) = box12134_11_gram179_run0 := by decide +kernel

private theorem box12134_11_gram179_run : box12134_11_gram178_left.bind (run row12134Orientation.signs 14 0xa09490a3a093a07370814081849090a487a390a3a893a07340314310) = box12134_11_gram179_run0 :=
  box12134_11_gram179_run0_eq

def box12134_11_gram179 : Tree 12 := .close 14 0xa09490a3a093a07370814081849090a487a390a3a893a07340314310
private theorem box12134_11_gram179_checked : box12134_11_gram179.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram178_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram179_run (by decide +kernel)

private def box12134_11_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram178_right.bind (run row12134Orientation.signs 21 0x3041439040a990a490a3a093a073708140818741849090a44081849090a487a390a3a893a07340314310))).map Grid.toRows)
private def box12134_11_gram180_run0 : Option (Grid 12) := box12134_11_gram180_run0Rows.map Grid.ofRows
private theorem box12134_11_gram180_run0_eq : (box12134_11_gram178_right.bind (run row12134Orientation.signs 21 0x3041439040a990a490a3a093a073708140818741849090a44081849090a487a390a3a893a07340314310)) = box12134_11_gram180_run0 := by decide +kernel

private theorem box12134_11_gram180_run : box12134_11_gram178_right.bind (run row12134Orientation.signs 21 0x3041439040a990a490a3a093a073708140818741849090a44081849090a487a390a3a893a07340314310) = box12134_11_gram180_run0 :=
  box12134_11_gram180_run0_eq

def box12134_11_gram180 : Tree 12 := .close 21 0x3041439040a990a490a3a093a073708140818741849090a44081849090a487a390a3a893a07340314310
private theorem box12134_11_gram180_checked : box12134_11_gram180.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram178_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram180_run (by decide +kernel)

def box12134_11_gram178 : Tree 12 := .split 8 0x403143107081403143a9439881939183 3 10 (-94017899261327) box12134_11_gram179 box12134_11_gram180
private theorem box12134_11_gram178_checked : box12134_11_gram178.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram170_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram178_run box12134_11_gram178_left_eq box12134_11_gram178_right_eq box12134_11_gram179_checked box12134_11_gram180_checked

def box12134_11_gram170 : Tree 12 := .split 2 0x84b9b4a9 3 9 (185380471069630) box12134_11_gram171 box12134_11_gram178
private theorem box12134_11_gram170_checked : box12134_11_gram170.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram168_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram170_run box12134_11_gram170_left_eq box12134_11_gram170_right_eq box12134_11_gram171_checked box12134_11_gram178_checked

def box12134_11_gram168 : Tree 12 := .split 0 0x0 9 10 (71177256309250) box12134_11_gram169 box12134_11_gram170
private theorem box12134_11_gram168_checked : box12134_11_gram168.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram167_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram168_run box12134_11_gram168_left_eq box12134_11_gram168_right_eq box12134_11_gram169_checked box12134_11_gram170_checked

private theorem box12134_11_gram181_run : box12134_11_gram167_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram167_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram167_right

private def box12134_11_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram167_right 0 0 9 10 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram181_left : Option (Grid 12) := box12134_11_gram181_leftRows.map Grid.ofRows
private theorem box12134_11_gram181_left_eq : splitChild? row12134Orientation.signs box12134_11_gram167_right 0 0 9 10 (71177256309250) false = box12134_11_gram181_left := by decide +kernel

private def box12134_11_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram167_right 0 0 9 10 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram181_right : Option (Grid 12) := box12134_11_gram181_rightRows.map Grid.ofRows
private theorem box12134_11_gram181_right_eq : splitChild? row12134Orientation.signs box12134_11_gram167_right 0 0 9 10 (71177256309250) true = box12134_11_gram181_right := by decide +kernel

private def box12134_11_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram181_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_11_gram182_run0 : Option (Grid 12) := box12134_11_gram182_run0Rows.map Grid.ofRows
private theorem box12134_11_gram182_run0_eq : (box12134_11_gram181_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_11_gram182_run0 := by decide +kernel

private theorem box12134_11_gram182_run : box12134_11_gram181_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_11_gram182_run0 :=
  box12134_11_gram182_run0_eq

def box12134_11_gram182 : Tree 12 := .close 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_11_gram182_checked : box12134_11_gram182.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram181_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram182_run (by decide +kernel)

private def box12134_11_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram181_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_11_gram183_run0 : Option (Grid 12) := box12134_11_gram183_run0Rows.map Grid.ofRows
private theorem box12134_11_gram183_run0_eq : (box12134_11_gram181_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_11_gram183_run0 := by decide +kernel

private theorem box12134_11_gram183_run : box12134_11_gram181_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_11_gram183_run0 :=
  box12134_11_gram183_run0_eq

private def box12134_11_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram183_run0 0 0 3 9 (185380471069630) false).map Grid.toRows)
private def box12134_11_gram183_left : Option (Grid 12) := box12134_11_gram183_leftRows.map Grid.ofRows
private theorem box12134_11_gram183_left_eq : splitChild? row12134Orientation.signs box12134_11_gram183_run0 0 0 3 9 (185380471069630) false = box12134_11_gram183_left := by decide +kernel

private def box12134_11_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram183_run0 0 0 3 9 (185380471069630) true).map Grid.toRows)
private def box12134_11_gram183_right : Option (Grid 12) := box12134_11_gram183_rightRows.map Grid.ofRows
private theorem box12134_11_gram183_right_eq : splitChild? row12134Orientation.signs box12134_11_gram183_run0 0 0 3 9 (185380471069630) true = box12134_11_gram183_right := by decide +kernel

private def box12134_11_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram183_left.bind (run row12134Orientation.signs 3 0x708181939183))).map Grid.toRows)
private def box12134_11_gram184_run0 : Option (Grid 12) := box12134_11_gram184_run0Rows.map Grid.ofRows
private theorem box12134_11_gram184_run0_eq : (box12134_11_gram183_left.bind (run row12134Orientation.signs 3 0x708181939183)) = box12134_11_gram184_run0 := by decide +kernel

private theorem box12134_11_gram184_run : box12134_11_gram183_left.bind (run row12134Orientation.signs 3 0x708181939183) = box12134_11_gram184_run0 :=
  box12134_11_gram184_run0_eq

private def box12134_11_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram184_run0 0 0 3 10 (-48336613357175) false).map Grid.toRows)
private def box12134_11_gram184_left : Option (Grid 12) := box12134_11_gram184_leftRows.map Grid.ofRows
private theorem box12134_11_gram184_left_eq : splitChild? row12134Orientation.signs box12134_11_gram184_run0 0 0 3 10 (-48336613357175) false = box12134_11_gram184_left := by decide +kernel

private def box12134_11_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram184_run0 0 0 3 10 (-48336613357175) true).map Grid.toRows)
private def box12134_11_gram184_right : Option (Grid 12) := box12134_11_gram184_rightRows.map Grid.ofRows
private theorem box12134_11_gram184_right_eq : splitChild? row12134Orientation.signs box12134_11_gram184_run0 0 0 3 10 (-48336613357175) true = box12134_11_gram184_right := by decide +kernel

private def box12134_11_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram184_left.bind (run row12134Orientation.signs 1 0xa073))).map Grid.toRows)
private def box12134_11_gram185_run0 : Option (Grid 12) := box12134_11_gram185_run0Rows.map Grid.ofRows
private theorem box12134_11_gram185_run0_eq : (box12134_11_gram184_left.bind (run row12134Orientation.signs 1 0xa073)) = box12134_11_gram185_run0 := by decide +kernel

private theorem box12134_11_gram185_run : box12134_11_gram184_left.bind (run row12134Orientation.signs 1 0xa073) = box12134_11_gram185_run0 :=
  box12134_11_gram185_run0_eq

private def box12134_11_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram185_run0 0 0 9 10 (94017899261326) false).map Grid.toRows)
private def box12134_11_gram185_left : Option (Grid 12) := box12134_11_gram185_leftRows.map Grid.ofRows
private theorem box12134_11_gram185_left_eq : splitChild? row12134Orientation.signs box12134_11_gram185_run0 0 0 9 10 (94017899261326) false = box12134_11_gram185_left := by decide +kernel

private def box12134_11_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram185_run0 0 0 9 10 (94017899261326) true).map Grid.toRows)
private def box12134_11_gram185_right : Option (Grid 12) := box12134_11_gram185_rightRows.map Grid.ofRows
private theorem box12134_11_gram185_right_eq : splitChild? row12134Orientation.signs box12134_11_gram185_run0 0 0 9 10 (94017899261326) true = box12134_11_gram185_right := by decide +kernel

private def box12134_11_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram185_left.bind (run row12134Orientation.signs 3 0x403187a3a893))).map Grid.toRows)
private def box12134_11_gram186_run0 : Option (Grid 12) := box12134_11_gram186_run0Rows.map Grid.ofRows
private theorem box12134_11_gram186_run0_eq : (box12134_11_gram185_left.bind (run row12134Orientation.signs 3 0x403187a3a893)) = box12134_11_gram186_run0 := by decide +kernel

private theorem box12134_11_gram186_run : box12134_11_gram185_left.bind (run row12134Orientation.signs 3 0x403187a3a893) = box12134_11_gram186_run0 :=
  box12134_11_gram186_run0_eq

private def box12134_11_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram186_run0 0 0 3 9 (173960149593592) false).map Grid.toRows)
private def box12134_11_gram186_left : Option (Grid 12) := box12134_11_gram186_leftRows.map Grid.ofRows
private theorem box12134_11_gram186_left_eq : splitChild? row12134Orientation.signs box12134_11_gram186_run0 0 0 3 9 (173960149593592) false = box12134_11_gram186_left := by decide +kernel

private def box12134_11_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram186_run0 0 0 3 9 (173960149593592) true).map Grid.toRows)
private def box12134_11_gram186_right : Option (Grid 12) := box12134_11_gram186_rightRows.map Grid.ofRows
private theorem box12134_11_gram186_right_eq : splitChild? row12134Orientation.signs box12134_11_gram186_run0 0 0 3 9 (173960149593592) true = box12134_11_gram186_right := by decide +kernel

private def box12134_11_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram186_left.bind (run row12134Orientation.signs 23 0x93a4a394a9404310a09490a3a07390314031431043a99173439170914081903184a9917497a390a3a89381939783))).map Grid.toRows)
private def box12134_11_gram187_run0 : Option (Grid 12) := box12134_11_gram187_run0Rows.map Grid.ofRows
private theorem box12134_11_gram187_run0_eq : (box12134_11_gram186_left.bind (run row12134Orientation.signs 23 0x93a4a394a9404310a09490a3a07390314031431043a99173439170914081903184a9917497a390a3a89381939783)) = box12134_11_gram187_run0 := by decide +kernel

private theorem box12134_11_gram187_run : box12134_11_gram186_left.bind (run row12134Orientation.signs 23 0x93a4a394a9404310a09490a3a07390314031431043a99173439170914081903184a9917497a390a3a89381939783) = box12134_11_gram187_run0 :=
  box12134_11_gram187_run0_eq

def box12134_11_gram187 : Tree 12 := .close 23 0x93a4a394a9404310a09490a3a07390314031431043a99173439170914081903184a9917497a390a3a89381939783
private theorem box12134_11_gram187_checked : box12134_11_gram187.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram186_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram187_run (by decide +kernel)

private def box12134_11_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram186_right.bind (run row12134Orientation.signs 26 0x30a7a09470a3a09170314031431043a9a19490a37193a0939173a0734391709140819731903184a9917497a390a3a89381939783))).map Grid.toRows)
private def box12134_11_gram188_run0 : Option (Grid 12) := box12134_11_gram188_run0Rows.map Grid.ofRows
private theorem box12134_11_gram188_run0_eq : (box12134_11_gram186_right.bind (run row12134Orientation.signs 26 0x30a7a09470a3a09170314031431043a9a19490a37193a0939173a0734391709140819731903184a9917497a390a3a89381939783)) = box12134_11_gram188_run0 := by decide +kernel

private theorem box12134_11_gram188_run : box12134_11_gram186_right.bind (run row12134Orientation.signs 26 0x30a7a09470a3a09170314031431043a9a19490a37193a0939173a0734391709140819731903184a9917497a390a3a89381939783) = box12134_11_gram188_run0 :=
  box12134_11_gram188_run0_eq

def box12134_11_gram188 : Tree 12 := .close 26 0x30a7a09470a3a09170314031431043a9a19490a37193a0939173a0734391709140819731903184a9917497a390a3a89381939783
private theorem box12134_11_gram188_checked : box12134_11_gram188.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram186_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram188_run (by decide +kernel)

def box12134_11_gram186 : Tree 12 := .split 3 0x403187a3a893 3 9 (173960149593592) box12134_11_gram187 box12134_11_gram188
private theorem box12134_11_gram186_checked : box12134_11_gram186.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram185_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram186_run box12134_11_gram186_left_eq box12134_11_gram186_right_eq box12134_11_gram187_checked box12134_11_gram188_checked

private theorem box12134_11_gram189_run : box12134_11_gram185_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram185_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram185_right

private def box12134_11_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram185_right 0 0 3 9 (173960149593592) false).map Grid.toRows)
private def box12134_11_gram189_left : Option (Grid 12) := box12134_11_gram189_leftRows.map Grid.ofRows
private theorem box12134_11_gram189_left_eq : splitChild? row12134Orientation.signs box12134_11_gram185_right 0 0 3 9 (173960149593592) false = box12134_11_gram189_left := by decide +kernel

private def box12134_11_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram185_right 0 0 3 9 (173960149593592) true).map Grid.toRows)
private def box12134_11_gram189_right : Option (Grid 12) := box12134_11_gram189_rightRows.map Grid.ofRows
private theorem box12134_11_gram189_right_eq : splitChild? row12134Orientation.signs box12134_11_gram185_right 0 0 3 9 (173960149593592) true = box12134_11_gram189_right := by decide +kernel

private def box12134_11_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram189_left.bind (run row12134Orientation.signs 14 0x431040a990a4a09490a3a0737081a0419031403143a9a19487a3a893))).map Grid.toRows)
private def box12134_11_gram190_run0 : Option (Grid 12) := box12134_11_gram190_run0Rows.map Grid.ofRows
private theorem box12134_11_gram190_run0_eq : (box12134_11_gram189_left.bind (run row12134Orientation.signs 14 0x431040a990a4a09490a3a0737081a0419031403143a9a19487a3a893)) = box12134_11_gram190_run0 := by decide +kernel

private theorem box12134_11_gram190_run : box12134_11_gram189_left.bind (run row12134Orientation.signs 14 0x431040a990a4a09490a3a0737081a0419031403143a9a19487a3a893) = box12134_11_gram190_run0 :=
  box12134_11_gram190_run0_eq

def box12134_11_gram190 : Tree 12 := .close 14 0x431040a990a4a09490a3a0737081a0419031403143a9a19487a3a893
private theorem box12134_11_gram190_checked : box12134_11_gram190.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram189_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram190_run (by decide +kernel)

private def box12134_11_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram189_right.bind (run row12134Orientation.signs 23 0x4031431043a940a990a3a093a0734391708140819031917481a3849397839741403143a9a19497a387a3a8939183))).map Grid.toRows)
private def box12134_11_gram191_run0 : Option (Grid 12) := box12134_11_gram191_run0Rows.map Grid.ofRows
private theorem box12134_11_gram191_run0_eq : (box12134_11_gram189_right.bind (run row12134Orientation.signs 23 0x4031431043a940a990a3a093a0734391708140819031917481a3849397839741403143a9a19497a387a3a8939183)) = box12134_11_gram191_run0 := by decide +kernel

private theorem box12134_11_gram191_run : box12134_11_gram189_right.bind (run row12134Orientation.signs 23 0x4031431043a940a990a3a093a0734391708140819031917481a3849397839741403143a9a19497a387a3a8939183) = box12134_11_gram191_run0 :=
  box12134_11_gram191_run0_eq

def box12134_11_gram191 : Tree 12 := .close 23 0x4031431043a940a990a3a093a0734391708140819031917481a3849397839741403143a9a19497a387a3a8939183
private theorem box12134_11_gram191_checked : box12134_11_gram191.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram189_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram191_run (by decide +kernel)

def box12134_11_gram189 : Tree 12 := .split 0 0x0 3 9 (173960149593592) box12134_11_gram190 box12134_11_gram191
private theorem box12134_11_gram189_checked : box12134_11_gram189.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram185_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram189_run box12134_11_gram189_left_eq box12134_11_gram189_right_eq box12134_11_gram190_checked box12134_11_gram191_checked

def box12134_11_gram185 : Tree 12 := .split 1 0xa073 9 10 (94017899261326) box12134_11_gram186 box12134_11_gram189
private theorem box12134_11_gram185_checked : box12134_11_gram185.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram184_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram185_run box12134_11_gram185_left_eq box12134_11_gram185_right_eq box12134_11_gram186_checked box12134_11_gram189_checked

private def box12134_11_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram184_right.bind (run row12134Orientation.signs 6 0x43919174978397a387a3a893))).map Grid.toRows)
private def box12134_11_gram192_run0 : Option (Grid 12) := box12134_11_gram192_run0Rows.map Grid.ofRows
private theorem box12134_11_gram192_run0_eq : (box12134_11_gram184_right.bind (run row12134Orientation.signs 6 0x43919174978397a387a3a893)) = box12134_11_gram192_run0 := by decide +kernel

private theorem box12134_11_gram192_run : box12134_11_gram184_right.bind (run row12134Orientation.signs 6 0x43919174978397a387a3a893) = box12134_11_gram192_run0 :=
  box12134_11_gram192_run0_eq

private def box12134_11_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram192_run0 0 0 9 10 (94017899261326) false).map Grid.toRows)
private def box12134_11_gram192_left : Option (Grid 12) := box12134_11_gram192_leftRows.map Grid.ofRows
private theorem box12134_11_gram192_left_eq : splitChild? row12134Orientation.signs box12134_11_gram192_run0 0 0 9 10 (94017899261326) false = box12134_11_gram192_left := by decide +kernel

private def box12134_11_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram192_run0 0 0 9 10 (94017899261326) true).map Grid.toRows)
private def box12134_11_gram192_right : Option (Grid 12) := box12134_11_gram192_rightRows.map Grid.ofRows
private theorem box12134_11_gram192_right_eq : splitChild? row12134Orientation.signs box12134_11_gram192_run0 0 0 9 10 (94017899261326) true = box12134_11_gram192_right := by decide +kernel

private def box12134_11_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram192_left.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_11_gram193_run0 : Option (Grid 12) := box12134_11_gram193_run0Rows.map Grid.ofRows
private theorem box12134_11_gram193_run0_eq : (box12134_11_gram192_left.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_11_gram193_run0 := by decide +kernel

private theorem box12134_11_gram193_run : box12134_11_gram192_left.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_11_gram193_run0 :=
  box12134_11_gram193_run0_eq

def box12134_11_gram193 : Tree 12 := .close 2 0x304143a9
private theorem box12134_11_gram193_checked : box12134_11_gram193.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram192_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram193_run (by decide +kernel)

private def box12134_11_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram192_right.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_11_gram194_run0 : Option (Grid 12) := box12134_11_gram194_run0Rows.map Grid.ofRows
private theorem box12134_11_gram194_run0_eq : (box12134_11_gram192_right.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_11_gram194_run0 := by decide +kernel

private theorem box12134_11_gram194_run : box12134_11_gram192_right.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_11_gram194_run0 :=
  box12134_11_gram194_run0_eq

def box12134_11_gram194 : Tree 12 := .close 2 0x304143a9
private theorem box12134_11_gram194_checked : box12134_11_gram194.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram192_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram194_run (by decide +kernel)

def box12134_11_gram192 : Tree 12 := .split 6 0x43919174978397a387a3a893 9 10 (94017899261326) box12134_11_gram193 box12134_11_gram194
private theorem box12134_11_gram192_checked : box12134_11_gram192.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram184_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram192_run box12134_11_gram192_left_eq box12134_11_gram192_right_eq box12134_11_gram193_checked box12134_11_gram194_checked

def box12134_11_gram184 : Tree 12 := .split 3 0x708181939183 3 10 (-48336613357175) box12134_11_gram185 box12134_11_gram192
private theorem box12134_11_gram184_checked : box12134_11_gram184.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram183_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram184_run box12134_11_gram184_left_eq box12134_11_gram184_right_eq box12134_11_gram185_checked box12134_11_gram192_checked

private def box12134_11_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram183_right.bind (run row12134Orientation.signs 5 0x90314398819391839083))).map Grid.toRows)
private def box12134_11_gram195_run0 : Option (Grid 12) := box12134_11_gram195_run0Rows.map Grid.ofRows
private theorem box12134_11_gram195_run0_eq : (box12134_11_gram183_right.bind (run row12134Orientation.signs 5 0x90314398819391839083)) = box12134_11_gram195_run0 := by decide +kernel

private theorem box12134_11_gram195_run : box12134_11_gram183_right.bind (run row12134Orientation.signs 5 0x90314398819391839083) = box12134_11_gram195_run0 :=
  box12134_11_gram195_run0_eq

private def box12134_11_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram195_run0 0 0 3 10 (-48336613357175) false).map Grid.toRows)
private def box12134_11_gram195_left : Option (Grid 12) := box12134_11_gram195_leftRows.map Grid.ofRows
private theorem box12134_11_gram195_left_eq : splitChild? row12134Orientation.signs box12134_11_gram195_run0 0 0 3 10 (-48336613357175) false = box12134_11_gram195_left := by decide +kernel

private def box12134_11_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram195_run0 0 0 3 10 (-48336613357175) true).map Grid.toRows)
private def box12134_11_gram195_right : Option (Grid 12) := box12134_11_gram195_rightRows.map Grid.ofRows
private theorem box12134_11_gram195_right_eq : splitChild? row12134Orientation.signs box12134_11_gram195_run0 0 0 3 10 (-48336613357175) true = box12134_11_gram195_right := by decide +kernel

private def box12134_11_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram195_left.bind (run row12134Orientation.signs 7 0x4031431040314310a07370814031))).map Grid.toRows)
private def box12134_11_gram196_run0 : Option (Grid 12) := box12134_11_gram196_run0Rows.map Grid.ofRows
private theorem box12134_11_gram196_run0_eq : (box12134_11_gram195_left.bind (run row12134Orientation.signs 7 0x4031431040314310a07370814031)) = box12134_11_gram196_run0 := by decide +kernel

private theorem box12134_11_gram196_run : box12134_11_gram195_left.bind (run row12134Orientation.signs 7 0x4031431040314310a07370814031) = box12134_11_gram196_run0 :=
  box12134_11_gram196_run0_eq

private def box12134_11_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram196_run0 0 0 9 10 (94017899261326) false).map Grid.toRows)
private def box12134_11_gram196_left : Option (Grid 12) := box12134_11_gram196_leftRows.map Grid.ofRows
private theorem box12134_11_gram196_left_eq : splitChild? row12134Orientation.signs box12134_11_gram196_run0 0 0 9 10 (94017899261326) false = box12134_11_gram196_left := by decide +kernel

private def box12134_11_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram196_run0 0 0 9 10 (94017899261326) true).map Grid.toRows)
private def box12134_11_gram196_right : Option (Grid 12) := box12134_11_gram196_rightRows.map Grid.ofRows
private theorem box12134_11_gram196_right_eq : splitChild? row12134Orientation.signs box12134_11_gram196_run0 0 0 9 10 (94017899261326) true = box12134_11_gram196_right := by decide +kernel

private def box12134_11_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram196_left.bind (run row12134Orientation.signs 32 0xa91091a490a3a073a13070a990a4a194a094a093978340818741849090a44081849090a4403143104398a07490a3a07370814081849084b9b8a9b4a987a390a3a893))).map Grid.toRows)
private def box12134_11_gram197_run0 : Option (Grid 12) := box12134_11_gram197_run0Rows.map Grid.ofRows
private theorem box12134_11_gram197_run0_eq : (box12134_11_gram196_left.bind (run row12134Orientation.signs 32 0xa91091a490a3a073a13070a990a4a194a094a093978340818741849090a44081849090a4403143104398a07490a3a07370814081849084b9b8a9b4a987a390a3a893)) = box12134_11_gram197_run0 := by decide +kernel

private def box12134_11_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram197_run0.bind (run row12134Orientation.signs 1 0xa910))).map Grid.toRows)
private def box12134_11_gram197_run32 : Option (Grid 12) := box12134_11_gram197_run32Rows.map Grid.ofRows
private theorem box12134_11_gram197_run32_eq : (box12134_11_gram197_run0.bind (run row12134Orientation.signs 1 0xa910)) = box12134_11_gram197_run32 := by decide +kernel

private theorem box12134_11_gram197_run : box12134_11_gram196_left.bind (run row12134Orientation.signs 33 0xa91091a490a3a073a13070a990a4a194a094a093978340818741849090a44081849090a4403143104398a07490a3a07370814081849084b9b8a9b4a987a390a3a893) = box12134_11_gram197_run32 :=
  run_from_eq row12134Orientation.signs 32 1 0xa91091a490a3a073a13070a990a4a194a094a093978340818741849090a44081849090a4403143104398a07490a3a07370814081849084b9b8a9b4a987a390a3a893 box12134_11_gram197_run0_eq (box12134_11_gram197_run32_eq)

def box12134_11_gram197 : Tree 12 := .close 33 0xa91091a490a3a073a13070a990a4a194a094a093978340818741849090a44081849090a4403143104398a07490a3a07370814081849084b9b8a9b4a987a390a3a893
private theorem box12134_11_gram197_checked : box12134_11_gram197.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram196_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram197_run (by decide +kernel)

private def box12134_11_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram196_right.bind (run row12134Orientation.signs 9 0xa310a094a0934081849090a4a19490a3a093))).map Grid.toRows)
private def box12134_11_gram198_run0 : Option (Grid 12) := box12134_11_gram198_run0Rows.map Grid.ofRows
private theorem box12134_11_gram198_run0_eq : (box12134_11_gram196_right.bind (run row12134Orientation.signs 9 0xa310a094a0934081849090a4a19490a3a093)) = box12134_11_gram198_run0 := by decide +kernel

private theorem box12134_11_gram198_run : box12134_11_gram196_right.bind (run row12134Orientation.signs 9 0xa310a094a0934081849090a4a19490a3a093) = box12134_11_gram198_run0 :=
  box12134_11_gram198_run0_eq

def box12134_11_gram198 : Tree 12 := .close 9 0xa310a094a0934081849090a4a19490a3a093
private theorem box12134_11_gram198_checked : box12134_11_gram198.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram196_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram198_run (by decide +kernel)

def box12134_11_gram196 : Tree 12 := .split 7 0x4031431040314310a07370814031 9 10 (94017899261326) box12134_11_gram197 box12134_11_gram198
private theorem box12134_11_gram196_checked : box12134_11_gram196.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram195_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram196_run box12134_11_gram196_left_eq box12134_11_gram196_right_eq box12134_11_gram197_checked box12134_11_gram198_checked

private def box12134_11_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram195_right.bind (run row12134Orientation.signs 30 0xa320321021a0a130a031a0944081a04190418490408190414031849043109041403143108193439140314310a194917497834031431087a3a0734031))).map Grid.toRows)
private def box12134_11_gram199_run0 : Option (Grid 12) := box12134_11_gram199_run0Rows.map Grid.ofRows
private theorem box12134_11_gram199_run0_eq : (box12134_11_gram195_right.bind (run row12134Orientation.signs 30 0xa320321021a0a130a031a0944081a04190418490408190414031849043109041403143108193439140314310a194917497834031431087a3a0734031)) = box12134_11_gram199_run0 := by decide +kernel

private theorem box12134_11_gram199_run : box12134_11_gram195_right.bind (run row12134Orientation.signs 30 0xa320321021a0a130a031a0944081a04190418490408190414031849043109041403143108193439140314310a194917497834031431087a3a0734031) = box12134_11_gram199_run0 :=
  box12134_11_gram199_run0_eq

def box12134_11_gram199 : Tree 12 := .close 30 0xa320321021a0a130a031a0944081a04190418490408190414031849043109041403143108193439140314310a194917497834031431087a3a0734031
private theorem box12134_11_gram199_checked : box12134_11_gram199.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram195_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram199_run (by decide +kernel)

def box12134_11_gram195 : Tree 12 := .split 5 0x90314398819391839083 3 10 (-48336613357175) box12134_11_gram196 box12134_11_gram199
private theorem box12134_11_gram195_checked : box12134_11_gram195.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram183_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram195_run box12134_11_gram195_left_eq box12134_11_gram195_right_eq box12134_11_gram196_checked box12134_11_gram199_checked

def box12134_11_gram183 : Tree 12 := .split 2 0x84b9b4a9 3 9 (185380471069630) box12134_11_gram184 box12134_11_gram195
private theorem box12134_11_gram183_checked : box12134_11_gram183.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram181_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram183_run box12134_11_gram183_left_eq box12134_11_gram183_right_eq box12134_11_gram184_checked box12134_11_gram195_checked

def box12134_11_gram181 : Tree 12 := .split 0 0x0 9 10 (71177256309250) box12134_11_gram182 box12134_11_gram183
private theorem box12134_11_gram181_checked : box12134_11_gram181.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram167_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram181_run box12134_11_gram181_left_eq box12134_11_gram181_right_eq box12134_11_gram182_checked box12134_11_gram183_checked

def box12134_11_gram167 : Tree 12 := .split 0 0x0 3 10 (-71177256309251) box12134_11_gram168 box12134_11_gram181
private theorem box12134_11_gram167_checked : box12134_11_gram167.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram135_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram167_run box12134_11_gram167_left_eq box12134_11_gram167_right_eq box12134_11_gram168_checked box12134_11_gram181_checked

def box12134_11_gram135 : Tree 12 := .split 1 0x97a4 3 9 (162539828117554) box12134_11_gram136 box12134_11_gram167
theorem box12134_11_gram135_checked : box12134_11_gram135.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram134_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram135_run box12134_11_gram135_left_eq box12134_11_gram135_right_eq box12134_11_gram136_checked box12134_11_gram167_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
