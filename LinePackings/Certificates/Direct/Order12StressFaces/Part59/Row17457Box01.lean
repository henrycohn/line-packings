module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17457 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17457_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17457Pattern row17457Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box17457_1_start : Option (Grid 12) := box17457_1_startRows.map Grid.ofRows
private theorem box17457_1_start_eq : (some (angleStart row17457Pattern row17457Cuts (204157319045446, 204526754952379))) = box17457_1_start := by decide +kernel

private def box17457_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_start.bind (run row17457Orientation.signs 4 0x403143916194a094))).map Grid.toRows)
private def box17457_1_gram0_run0 : Option (Grid 12) := box17457_1_gram0_run0Rows.map Grid.ofRows
private theorem box17457_1_gram0_run0_eq : (box17457_1_start.bind (run row17457Orientation.signs 4 0x403143916194a094)) = box17457_1_gram0_run0 := by decide +kernel

private theorem box17457_1_gram0_run : box17457_1_start.bind (run row17457Orientation.signs 4 0x403143916194a094) = box17457_1_gram0_run0 :=
  box17457_1_gram0_run0_eq

private def box17457_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram0_run0 0 0 3 5 (-109603744591010) false).map Grid.toRows)
private def box17457_1_gram0_left : Option (Grid 12) := box17457_1_gram0_leftRows.map Grid.ofRows
private theorem box17457_1_gram0_left_eq : splitChild? row17457Orientation.signs box17457_1_gram0_run0 0 0 3 5 (-109603744591010) false = box17457_1_gram0_left := by decide +kernel

private def box17457_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram0_run0 0 0 3 5 (-109603744591010) true).map Grid.toRows)
private def box17457_1_gram0_right : Option (Grid 12) := box17457_1_gram0_rightRows.map Grid.ofRows
private theorem box17457_1_gram0_right_eq : splitChild? row17457Orientation.signs box17457_1_gram0_run0 0 0 3 5 (-109603744591010) true = box17457_1_gram0_right := by decide +kernel

private def box17457_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram0_left.bind (run row17457Orientation.signs 13 0x40314320639440314320403143204031432032a5a35450934253))).map Grid.toRows)
private def box17457_1_gram1_run0 : Option (Grid 12) := box17457_1_gram1_run0Rows.map Grid.ofRows
private theorem box17457_1_gram1_run0_eq : (box17457_1_gram0_left.bind (run row17457Orientation.signs 13 0x40314320639440314320403143204031432032a5a35450934253)) = box17457_1_gram1_run0 := by decide +kernel

private theorem box17457_1_gram1_run : box17457_1_gram0_left.bind (run row17457Orientation.signs 13 0x40314320639440314320403143204031432032a5a35450934253) = box17457_1_gram1_run0 :=
  box17457_1_gram1_run0_eq

private def box17457_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram1_run0 0 0 0 5 (84515233052346) false).map Grid.toRows)
private def box17457_1_gram1_left : Option (Grid 12) := box17457_1_gram1_leftRows.map Grid.ofRows
private theorem box17457_1_gram1_left_eq : splitChild? row17457Orientation.signs box17457_1_gram1_run0 0 0 0 5 (84515233052346) false = box17457_1_gram1_left := by decide +kernel

private def box17457_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram1_run0 0 0 0 5 (84515233052346) true).map Grid.toRows)
private def box17457_1_gram1_right : Option (Grid 12) := box17457_1_gram1_rightRows.map Grid.ofRows
private theorem box17457_1_gram1_right_eq : splitChild? row17457Orientation.signs box17457_1_gram1_run0 0 0 0 5 (84515233052346) true = box17457_1_gram1_right := by decide +kernel

private def box17457_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram1_left.bind (run row17457Orientation.signs 12 0x867287b17650715051308695706598535362506265906520))).map Grid.toRows)
private def box17457_1_gram2_run0 : Option (Grid 12) := box17457_1_gram2_run0Rows.map Grid.ofRows
private theorem box17457_1_gram2_run0_eq : (box17457_1_gram1_left.bind (run row17457Orientation.signs 12 0x867287b17650715051308695706598535362506265906520)) = box17457_1_gram2_run0 := by decide +kernel

private theorem box17457_1_gram2_run : box17457_1_gram1_left.bind (run row17457Orientation.signs 12 0x867287b17650715051308695706598535362506265906520) = box17457_1_gram2_run0 :=
  box17457_1_gram2_run0_eq

def box17457_1_gram2 : Tree 12 := .close 12 0x867287b17650715051308695706598535362506265906520
private theorem box17457_1_gram2_checked : box17457_1_gram2.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box17457_1_gram2_run (by decide +kernel)

private def box17457_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram1_right.bind (run row17457Orientation.signs 3 0x405340314350))).map Grid.toRows)
private def box17457_1_gram3_run0 : Option (Grid 12) := box17457_1_gram3_run0Rows.map Grid.ofRows
private theorem box17457_1_gram3_run0_eq : (box17457_1_gram1_right.bind (run row17457Orientation.signs 3 0x405340314350)) = box17457_1_gram3_run0 := by decide +kernel

private theorem box17457_1_gram3_run : box17457_1_gram1_right.bind (run row17457Orientation.signs 3 0x405340314350) = box17457_1_gram3_run0 :=
  box17457_1_gram3_run0_eq

def box17457_1_gram3 : Tree 12 := .close 3 0x405340314350
private theorem box17457_1_gram3_checked : box17457_1_gram3.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box17457_1_gram3_run (by decide +kernel)

def box17457_1_gram1 : Tree 12 := .split 13 0x40314320639440314320403143204031432032a5a35450934253 0 5 (84515233052346) box17457_1_gram2 box17457_1_gram3
private theorem box17457_1_gram1_checked : box17457_1_gram1.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box17457_1_gram1_run box17457_1_gram1_left_eq box17457_1_gram1_right_eq box17457_1_gram2_checked box17457_1_gram3_checked

private theorem box17457_1_gram4_run : box17457_1_gram0_right.bind (run row17457Orientation.signs 0 0x0) = box17457_1_gram0_right :=
  run_from_zero row17457Orientation.signs 0 box17457_1_gram0_right

private def box17457_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram0_right 0 0 0 5 (112005162850217) false).map Grid.toRows)
private def box17457_1_gram4_left : Option (Grid 12) := box17457_1_gram4_leftRows.map Grid.ofRows
private theorem box17457_1_gram4_left_eq : splitChild? row17457Orientation.signs box17457_1_gram0_right 0 0 0 5 (112005162850217) false = box17457_1_gram4_left := by decide +kernel

private def box17457_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram0_right 0 0 0 5 (112005162850217) true).map Grid.toRows)
private def box17457_1_gram4_right : Option (Grid 12) := box17457_1_gram4_rightRows.map Grid.ofRows
private theorem box17457_1_gram4_right_eq : splitChild? row17457Orientation.signs box17457_1_gram0_right 0 0 0 5 (112005162850217) true = box17457_1_gram4_right := by decide +kernel

private def box17457_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram4_left.bind (run row17457Orientation.signs 2 0x50626590))).map Grid.toRows)
private def box17457_1_gram5_run0 : Option (Grid 12) := box17457_1_gram5_run0Rows.map Grid.ofRows
private theorem box17457_1_gram5_run0_eq : (box17457_1_gram4_left.bind (run row17457Orientation.signs 2 0x50626590)) = box17457_1_gram5_run0 := by decide +kernel

private theorem box17457_1_gram5_run : box17457_1_gram4_left.bind (run row17457Orientation.signs 2 0x50626590) = box17457_1_gram5_run0 :=
  box17457_1_gram5_run0_eq

private def box17457_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram5_run0 0 0 3 5 (-62142239410325) false).map Grid.toRows)
private def box17457_1_gram5_left : Option (Grid 12) := box17457_1_gram5_leftRows.map Grid.ofRows
private theorem box17457_1_gram5_left_eq : splitChild? row17457Orientation.signs box17457_1_gram5_run0 0 0 3 5 (-62142239410325) false = box17457_1_gram5_left := by decide +kernel

private def box17457_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram5_run0 0 0 3 5 (-62142239410325) true).map Grid.toRows)
private def box17457_1_gram5_right : Option (Grid 12) := box17457_1_gram5_rightRows.map Grid.ofRows
private theorem box17457_1_gram5_right_eq : splitChild? row17457Orientation.signs box17457_1_gram5_run0 0 0 3 5 (-62142239410325) true = box17457_1_gram5_right := by decide +kernel

private def box17457_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram5_left.bind (run row17457Orientation.signs 1 0x4253))).map Grid.toRows)
private def box17457_1_gram6_run0 : Option (Grid 12) := box17457_1_gram6_run0Rows.map Grid.ofRows
private theorem box17457_1_gram6_run0_eq : (box17457_1_gram5_left.bind (run row17457Orientation.signs 1 0x4253)) = box17457_1_gram6_run0 := by decide +kernel

private theorem box17457_1_gram6_run : box17457_1_gram5_left.bind (run row17457Orientation.signs 1 0x4253) = box17457_1_gram6_run0 :=
  box17457_1_gram6_run0_eq

private def box17457_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram6_run0 0 0 0 5 (76086979949846) false).map Grid.toRows)
private def box17457_1_gram6_left : Option (Grid 12) := box17457_1_gram6_leftRows.map Grid.ofRows
private theorem box17457_1_gram6_left_eq : splitChild? row17457Orientation.signs box17457_1_gram6_run0 0 0 0 5 (76086979949846) false = box17457_1_gram6_left := by decide +kernel

private def box17457_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram6_run0 0 0 0 5 (76086979949846) true).map Grid.toRows)
private def box17457_1_gram6_right : Option (Grid 12) := box17457_1_gram6_rightRows.map Grid.ofRows
private theorem box17457_1_gram6_right_eq : splitChild? row17457Orientation.signs box17457_1_gram6_run0 0 0 0 5 (76086979949846) true = box17457_1_gram6_right := by decide +kernel

private def box17457_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram6_left.bind (run row17457Orientation.signs 7 0x60a5a07570627052605265907650))).map Grid.toRows)
private def box17457_1_gram7_run0 : Option (Grid 12) := box17457_1_gram7_run0Rows.map Grid.ofRows
private theorem box17457_1_gram7_run0_eq : (box17457_1_gram6_left.bind (run row17457Orientation.signs 7 0x60a5a07570627052605265907650)) = box17457_1_gram7_run0 := by decide +kernel

private theorem box17457_1_gram7_run : box17457_1_gram6_left.bind (run row17457Orientation.signs 7 0x60a5a07570627052605265907650) = box17457_1_gram7_run0 :=
  box17457_1_gram7_run0_eq

def box17457_1_gram7 : Tree 12 := .close 7 0x60a5a07570627052605265907650
private theorem box17457_1_gram7_checked : box17457_1_gram7.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box17457_1_gram7_run (by decide +kernel)

private def box17457_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram6_right.bind (run row17457Orientation.signs 3 0x328076506520))).map Grid.toRows)
private def box17457_1_gram8_run0 : Option (Grid 12) := box17457_1_gram8_run0Rows.map Grid.ofRows
private theorem box17457_1_gram8_run0_eq : (box17457_1_gram6_right.bind (run row17457Orientation.signs 3 0x328076506520)) = box17457_1_gram8_run0 := by decide +kernel

private theorem box17457_1_gram8_run : box17457_1_gram6_right.bind (run row17457Orientation.signs 3 0x328076506520) = box17457_1_gram8_run0 :=
  box17457_1_gram8_run0_eq

private def box17457_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram8_run0 0 0 3 5 (-85872992000668) false).map Grid.toRows)
private def box17457_1_gram8_left : Option (Grid 12) := box17457_1_gram8_leftRows.map Grid.ofRows
private theorem box17457_1_gram8_left_eq : splitChild? row17457Orientation.signs box17457_1_gram8_run0 0 0 3 5 (-85872992000668) false = box17457_1_gram8_left := by decide +kernel

private def box17457_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram8_run0 0 0 3 5 (-85872992000668) true).map Grid.toRows)
private def box17457_1_gram8_right : Option (Grid 12) := box17457_1_gram8_rightRows.map Grid.ofRows
private theorem box17457_1_gram8_right_eq : splitChild? row17457Orientation.signs box17457_1_gram8_run0 0 0 3 5 (-85872992000668) true = box17457_1_gram8_right := by decide +kernel

private def box17457_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram8_left.bind (run row17457Orientation.signs 32 0x82b7b287879587b286729762b281928182b7b28797a58795a98587b2b2812130a8b7b28797a587958295a98587b29762ba42b28192813240a8b7b28797a587958295a98587b29762ba42b2819281403142502130a8b7b28797a58795a98587b232404310a8b7b28797a587958295a985a8b4914387b29762ba42b281928140318490425021304310b28797a587958295a985a875a8b4914387b29762ba42b281928140318490324021304310b28797a587958295a985a875a8b4914387b29762ba42b2819281403184904250324021304310b28797a587958295a985a875a8b4914387b29762ba42b2819281403184904250324021304310b2878795914397629281403142503240431097a54031425043108695b9859853425380534053b54391434031435021505130))).map Grid.toRows)
private def box17457_1_gram9_run0 : Option (Grid 12) := box17457_1_gram9_run0Rows.map Grid.ofRows
private theorem box17457_1_gram9_run0_eq : (box17457_1_gram8_left.bind (run row17457Orientation.signs 32 0x82b7b287879587b286729762b281928182b7b28797a58795a98587b2b2812130a8b7b28797a587958295a98587b29762ba42b28192813240a8b7b28797a587958295a98587b29762ba42b2819281403142502130a8b7b28797a58795a98587b232404310a8b7b28797a587958295a985a8b4914387b29762ba42b281928140318490425021304310b28797a587958295a985a875a8b4914387b29762ba42b281928140318490324021304310b28797a587958295a985a875a8b4914387b29762ba42b2819281403184904250324021304310b28797a587958295a985a875a8b4914387b29762ba42b2819281403184904250324021304310b2878795914397629281403142503240431097a54031425043108695b9859853425380534053b54391434031435021505130)) = box17457_1_gram9_run0 := by decide +kernel

private def box17457_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram9_run0.bind (run row17457Orientation.signs 32 0x82b7b287879587b286729762b281928182b7b28797a58795a98587b2b2812130a8b7b28797a587958295a98587b29762ba42b28192813240a8b7b28797a587958295a98587b29762ba42b2819281403142502130a8b7b28797a58795a98587b232404310a8b7b28797a587958295a985a8b4914387b29762ba42b281928140318490425021304310b28797a587958295a985a875a8b4914387b29762ba42b281928140318490324021304310b28797a587958295a985a875a8b4914387b29762ba42b2819281403184904250324021304310b28797a587958295a985a875a8b4914387b29762ba42b281))).map Grid.toRows)
private def box17457_1_gram9_run32 : Option (Grid 12) := box17457_1_gram9_run32Rows.map Grid.ofRows
private theorem box17457_1_gram9_run32_eq : (box17457_1_gram9_run0.bind (run row17457Orientation.signs 32 0x82b7b287879587b286729762b281928182b7b28797a58795a98587b2b2812130a8b7b28797a587958295a98587b29762ba42b28192813240a8b7b28797a587958295a98587b29762ba42b2819281403142502130a8b7b28797a58795a98587b232404310a8b7b28797a587958295a985a8b4914387b29762ba42b281928140318490425021304310b28797a587958295a985a875a8b4914387b29762ba42b281928140318490324021304310b28797a587958295a985a875a8b4914387b29762ba42b2819281403184904250324021304310b28797a587958295a985a875a8b4914387b29762ba42b281)) = box17457_1_gram9_run32 := by decide +kernel

private def box17457_1_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram9_run32.bind (run row17457Orientation.signs 32 0x82b7b287879587b286729762b281928182b7b28797a58795a98587b2b2812130a8b7b28797a587958295a98587b29762ba42b28192813240a8b7b28797a587958295a98587b29762ba42b2819281403142502130a8b7b28797a58795a98587b232404310a8b7b28797a587958295a985a8b4914387b29762ba42b281928140318490425021304310b28797a587958295a985a875a8b4914387b29762ba42b28192814031849032402130))).map Grid.toRows)
private def box17457_1_gram9_run64 : Option (Grid 12) := box17457_1_gram9_run64Rows.map Grid.ofRows
private theorem box17457_1_gram9_run64_eq : (box17457_1_gram9_run32.bind (run row17457Orientation.signs 32 0x82b7b287879587b286729762b281928182b7b28797a58795a98587b2b2812130a8b7b28797a587958295a98587b29762ba42b28192813240a8b7b28797a587958295a98587b29762ba42b2819281403142502130a8b7b28797a58795a98587b232404310a8b7b28797a587958295a985a8b4914387b29762ba42b281928140318490425021304310b28797a587958295a985a875a8b4914387b29762ba42b28192814031849032402130)) = box17457_1_gram9_run64 := by decide +kernel

private def box17457_1_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram9_run64.bind (run row17457Orientation.signs 32 0x82b7b287879587b286729762b281928182b7b28797a58795a98587b2b2812130a8b7b28797a587958295a98587b29762ba42b28192813240a8b7b28797a587958295a98587b29762ba42b2819281403142502130a8b7b28797a58795a98587b232404310a8b7b28797a5))).map Grid.toRows)
private def box17457_1_gram9_run96 : Option (Grid 12) := box17457_1_gram9_run96Rows.map Grid.ofRows
private theorem box17457_1_gram9_run96_eq : (box17457_1_gram9_run64.bind (run row17457Orientation.signs 32 0x82b7b287879587b286729762b281928182b7b28797a58795a98587b2b2812130a8b7b28797a587958295a98587b29762ba42b28192813240a8b7b28797a587958295a98587b29762ba42b2819281403142502130a8b7b28797a58795a98587b232404310a8b7b28797a5)) = box17457_1_gram9_run96 := by decide +kernel

private def box17457_1_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram9_run96.bind (run row17457Orientation.signs 21 0x82b7b287879587b286729762b281928182b7b28797a58795a98587b2b2812130a8b7b28797a587958295))).map Grid.toRows)
private def box17457_1_gram9_run128 : Option (Grid 12) := box17457_1_gram9_run128Rows.map Grid.ofRows
private theorem box17457_1_gram9_run128_eq : (box17457_1_gram9_run96.bind (run row17457Orientation.signs 21 0x82b7b287879587b286729762b281928182b7b28797a58795a98587b2b2812130a8b7b28797a587958295)) = box17457_1_gram9_run128 := by decide +kernel

private theorem box17457_1_gram9_run : box17457_1_gram8_left.bind (run row17457Orientation.signs 149 0x82b7b287879587b286729762b281928182b7b28797a58795a98587b2b2812130a8b7b28797a587958295a98587b29762ba42b28192813240a8b7b28797a587958295a98587b29762ba42b2819281403142502130a8b7b28797a58795a98587b232404310a8b7b28797a587958295a985a8b4914387b29762ba42b281928140318490425021304310b28797a587958295a985a875a8b4914387b29762ba42b281928140318490324021304310b28797a587958295a985a875a8b4914387b29762ba42b2819281403184904250324021304310b28797a587958295a985a875a8b4914387b29762ba42b2819281403184904250324021304310b2878795914397629281403142503240431097a54031425043108695b9859853425380534053b54391434031435021505130) = box17457_1_gram9_run128 :=
  run_from_eq row17457Orientation.signs 32 117 0x82b7b287879587b286729762b281928182b7b28797a58795a98587b2b2812130a8b7b28797a587958295a98587b29762ba42b28192813240a8b7b28797a587958295a98587b29762ba42b2819281403142502130a8b7b28797a58795a98587b232404310a8b7b28797a587958295a985a8b4914387b29762ba42b281928140318490425021304310b28797a587958295a985a875a8b4914387b29762ba42b281928140318490324021304310b28797a587958295a985a875a8b4914387b29762ba42b2819281403184904250324021304310b28797a587958295a985a875a8b4914387b29762ba42b2819281403184904250324021304310b2878795914397629281403142503240431097a54031425043108695b9859853425380534053b54391434031435021505130 box17457_1_gram9_run0_eq (run_from_eq row17457Orientation.signs 32 85 0x82b7b287879587b286729762b281928182b7b28797a58795a98587b2b2812130a8b7b28797a587958295a98587b29762ba42b28192813240a8b7b28797a587958295a98587b29762ba42b2819281403142502130a8b7b28797a58795a98587b232404310a8b7b28797a587958295a985a8b4914387b29762ba42b281928140318490425021304310b28797a587958295a985a875a8b4914387b29762ba42b281928140318490324021304310b28797a587958295a985a875a8b4914387b29762ba42b2819281403184904250324021304310b28797a587958295a985a875a8b4914387b29762ba42b281 box17457_1_gram9_run32_eq (run_from_eq row17457Orientation.signs 32 53 0x82b7b287879587b286729762b281928182b7b28797a58795a98587b2b2812130a8b7b28797a587958295a98587b29762ba42b28192813240a8b7b28797a587958295a98587b29762ba42b2819281403142502130a8b7b28797a58795a98587b232404310a8b7b28797a587958295a985a8b4914387b29762ba42b281928140318490425021304310b28797a587958295a985a875a8b4914387b29762ba42b28192814031849032402130 box17457_1_gram9_run64_eq (run_from_eq row17457Orientation.signs 32 21 0x82b7b287879587b286729762b281928182b7b28797a58795a98587b2b2812130a8b7b28797a587958295a98587b29762ba42b28192813240a8b7b28797a587958295a98587b29762ba42b2819281403142502130a8b7b28797a58795a98587b232404310a8b7b28797a5 box17457_1_gram9_run96_eq (box17457_1_gram9_run128_eq))))

private def box17457_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram9_run128 0 0 0 5 (94046071400031) false).map Grid.toRows)
private def box17457_1_gram9_left : Option (Grid 12) := box17457_1_gram9_leftRows.map Grid.ofRows
private theorem box17457_1_gram9_left_eq : splitChild? row17457Orientation.signs box17457_1_gram9_run128 0 0 0 5 (94046071400031) false = box17457_1_gram9_left := by decide +kernel

private def box17457_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram9_run128 0 0 0 5 (94046071400031) true).map Grid.toRows)
private def box17457_1_gram9_right : Option (Grid 12) := box17457_1_gram9_rightRows.map Grid.ofRows
private theorem box17457_1_gram9_right_eq : splitChild? row17457Orientation.signs box17457_1_gram9_run128 0 0 0 5 (94046071400031) true = box17457_1_gram9_right := by decide +kernel

private def box17457_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram9_left.bind (run row17457Orientation.signs 17 0xb287b296b9a487b2b6728762b642b981b28164907650925042509150215051306520))).map Grid.toRows)
private def box17457_1_gram10_run0 : Option (Grid 12) := box17457_1_gram10_run0Rows.map Grid.ofRows
private theorem box17457_1_gram10_run0_eq : (box17457_1_gram9_left.bind (run row17457Orientation.signs 17 0xb287b296b9a487b2b6728762b642b981b28164907650925042509150215051306520)) = box17457_1_gram10_run0 := by decide +kernel

private theorem box17457_1_gram10_run : box17457_1_gram9_left.bind (run row17457Orientation.signs 17 0xb287b296b9a487b2b6728762b642b981b28164907650925042509150215051306520) = box17457_1_gram10_run0 :=
  box17457_1_gram10_run0_eq

def box17457_1_gram10 : Tree 12 := .close 17 0xb287b296b9a487b2b6728762b642b981b28164907650925042509150215051306520
private theorem box17457_1_gram10_checked : box17457_1_gram10.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box17457_1_gram10_run (by decide +kernel)

private def box17457_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram9_right.bind (run row17457Orientation.signs 15 0x86b4845386b264b2b672b6428432b2813241869064904350425021505130))).map Grid.toRows)
private def box17457_1_gram11_run0 : Option (Grid 12) := box17457_1_gram11_run0Rows.map Grid.ofRows
private theorem box17457_1_gram11_run0_eq : (box17457_1_gram9_right.bind (run row17457Orientation.signs 15 0x86b4845386b264b2b672b6428432b2813241869064904350425021505130)) = box17457_1_gram11_run0 := by decide +kernel

private theorem box17457_1_gram11_run : box17457_1_gram9_right.bind (run row17457Orientation.signs 15 0x86b4845386b264b2b672b6428432b2813241869064904350425021505130) = box17457_1_gram11_run0 :=
  box17457_1_gram11_run0_eq

def box17457_1_gram11 : Tree 12 := .close 15 0x86b4845386b264b2b672b6428432b2813241869064904350425021505130
private theorem box17457_1_gram11_checked : box17457_1_gram11.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box17457_1_gram11_run (by decide +kernel)

def box17457_1_gram9 : Tree 12 := .split 149 0x82b7b287879587b286729762b281928182b7b28797a58795a98587b2b2812130a8b7b28797a587958295a98587b29762ba42b28192813240a8b7b28797a587958295a98587b29762ba42b2819281403142502130a8b7b28797a58795a98587b232404310a8b7b28797a587958295a985a8b4914387b29762ba42b281928140318490425021304310b28797a587958295a985a875a8b4914387b29762ba42b281928140318490324021304310b28797a587958295a985a875a8b4914387b29762ba42b2819281403184904250324021304310b28797a587958295a985a875a8b4914387b29762ba42b2819281403184904250324021304310b2878795914397629281403142503240431097a54031425043108695b9859853425380534053b54391434031435021505130 0 5 (94046071400031) box17457_1_gram10 box17457_1_gram11
private theorem box17457_1_gram9_checked : box17457_1_gram9.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box17457_1_gram9_run box17457_1_gram9_left_eq box17457_1_gram9_right_eq box17457_1_gram10_checked box17457_1_gram11_checked

private def box17457_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram8_right.bind (run row17457Orientation.signs 1 0x9853))).map Grid.toRows)
private def box17457_1_gram12_run0 : Option (Grid 12) := box17457_1_gram12_run0Rows.map Grid.ofRows
private theorem box17457_1_gram12_run0_eq : (box17457_1_gram8_right.bind (run row17457Orientation.signs 1 0x9853)) = box17457_1_gram12_run0 := by decide +kernel

private theorem box17457_1_gram12_run : box17457_1_gram8_right.bind (run row17457Orientation.signs 1 0x9853) = box17457_1_gram12_run0 :=
  box17457_1_gram12_run0_eq

private def box17457_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram12_run0 0 0 0 5 (94046071400031) false).map Grid.toRows)
private def box17457_1_gram12_left : Option (Grid 12) := box17457_1_gram12_leftRows.map Grid.ofRows
private theorem box17457_1_gram12_left_eq : splitChild? row17457Orientation.signs box17457_1_gram12_run0 0 0 0 5 (94046071400031) false = box17457_1_gram12_left := by decide +kernel

private def box17457_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram12_run0 0 0 0 5 (94046071400031) true).map Grid.toRows)
private def box17457_1_gram12_right : Option (Grid 12) := box17457_1_gram12_rightRows.map Grid.ofRows
private theorem box17457_1_gram12_right_eq : splitChild? row17457Orientation.signs box17457_1_gram12_run0 0 0 0 5 (94046071400031) true = box17457_1_gram12_right := by decide +kernel

private def box17457_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram12_left.bind (run row17457Orientation.signs 12 0x60a5a0757562706260526590765065209053705260526590))).map Grid.toRows)
private def box17457_1_gram13_run0 : Option (Grid 12) := box17457_1_gram13_run0Rows.map Grid.ofRows
private theorem box17457_1_gram13_run0_eq : (box17457_1_gram12_left.bind (run row17457Orientation.signs 12 0x60a5a0757562706260526590765065209053705260526590)) = box17457_1_gram13_run0 := by decide +kernel

private theorem box17457_1_gram13_run : box17457_1_gram12_left.bind (run row17457Orientation.signs 12 0x60a5a0757562706260526590765065209053705260526590) = box17457_1_gram13_run0 :=
  box17457_1_gram13_run0_eq

def box17457_1_gram13 : Tree 12 := .close 12 0x60a5a0757562706260526590765065209053705260526590
private theorem box17457_1_gram13_checked : box17457_1_gram13.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box17457_1_gram13_run (by decide +kernel)

private def box17457_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram12_right.bind (run row17457Orientation.signs 17 0x876240314321765042503210b28786957065a1544053ba42b2814031435021505130))).map Grid.toRows)
private def box17457_1_gram14_run0 : Option (Grid 12) := box17457_1_gram14_run0Rows.map Grid.ofRows
private theorem box17457_1_gram14_run0_eq : (box17457_1_gram12_right.bind (run row17457Orientation.signs 17 0x876240314321765042503210b28786957065a1544053ba42b2814031435021505130)) = box17457_1_gram14_run0 := by decide +kernel

private theorem box17457_1_gram14_run : box17457_1_gram12_right.bind (run row17457Orientation.signs 17 0x876240314321765042503210b28786957065a1544053ba42b2814031435021505130) = box17457_1_gram14_run0 :=
  box17457_1_gram14_run0_eq

private def box17457_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram14_run0 0 0 3 5 (-74007615705497) false).map Grid.toRows)
private def box17457_1_gram14_left : Option (Grid 12) := box17457_1_gram14_leftRows.map Grid.ofRows
private theorem box17457_1_gram14_left_eq : splitChild? row17457Orientation.signs box17457_1_gram14_run0 0 0 3 5 (-74007615705497) false = box17457_1_gram14_left := by decide +kernel

private def box17457_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram14_run0 0 0 3 5 (-74007615705497) true).map Grid.toRows)
private def box17457_1_gram14_right : Option (Grid 12) := box17457_1_gram14_rightRows.map Grid.ofRows
private theorem box17457_1_gram14_right_eq : splitChild? row17457Orientation.signs box17457_1_gram14_run0 0 0 3 5 (-74007615705497) true = box17457_1_gram14_right := by decide +kernel

private def box17457_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram14_left.bind (run row17457Orientation.signs 32 0x80b780b6b08687957065b0948053b67297626052b642b091b98140314321869065906490918092504250325092403240b2878095b985b05498534253905380534053b543914387b2b28140314350425021505130))).map Grid.toRows)
private def box17457_1_gram15_run0 : Option (Grid 12) := box17457_1_gram15_run0Rows.map Grid.ofRows
private theorem box17457_1_gram15_run0_eq : (box17457_1_gram14_left.bind (run row17457Orientation.signs 32 0x80b780b6b08687957065b0948053b67297626052b642b091b98140314321869065906490918092504250325092403240b2878095b985b05498534253905380534053b543914387b2b28140314350425021505130)) = box17457_1_gram15_run0 := by decide +kernel

private def box17457_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram15_run0.bind (run row17457Orientation.signs 10 0x80b780b6b08687957065b0948053b67297626052))).map Grid.toRows)
private def box17457_1_gram15_run32 : Option (Grid 12) := box17457_1_gram15_run32Rows.map Grid.ofRows
private theorem box17457_1_gram15_run32_eq : (box17457_1_gram15_run0.bind (run row17457Orientation.signs 10 0x80b780b6b08687957065b0948053b67297626052)) = box17457_1_gram15_run32 := by decide +kernel

private theorem box17457_1_gram15_run : box17457_1_gram14_left.bind (run row17457Orientation.signs 42 0x80b780b6b08687957065b0948053b67297626052b642b091b98140314321869065906490918092504250325092403240b2878095b985b05498534253905380534053b543914387b2b28140314350425021505130) = box17457_1_gram15_run32 :=
  run_from_eq row17457Orientation.signs 32 10 0x80b780b6b08687957065b0948053b67297626052b642b091b98140314321869065906490918092504250325092403240b2878095b985b05498534253905380534053b543914387b2b28140314350425021505130 box17457_1_gram15_run0_eq (box17457_1_gram15_run32_eq)

def box17457_1_gram15 : Tree 12 := .close 42 0x80b780b6b08687957065b0948053b67297626052b642b091b98140314321869065906490918092504250325092403240b2878095b985b05498534253905380534053b543914387b2b28140314350425021505130
private theorem box17457_1_gram15_checked : box17457_1_gram15.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box17457_1_gram15_run (by decide +kernel)

private def box17457_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram14_right.bind (run row17457Orientation.signs 32 0x50a6a096a985a875a0757065a8b484538762a0626052ba42b281432165902130a29686958295a985a875a8b4985384539253425390539243876286328432a051a04143216350325021505130))).map Grid.toRows)
private def box17457_1_gram16_run0 : Option (Grid 12) := box17457_1_gram16_run0Rows.map Grid.ofRows
private theorem box17457_1_gram16_run0_eq : (box17457_1_gram14_right.bind (run row17457Orientation.signs 32 0x50a6a096a985a875a0757065a8b484538762a0626052ba42b281432165902130a29686958295a985a875a8b4985384539253425390539243876286328432a051a04143216350325021505130)) = box17457_1_gram16_run0 := by decide +kernel

private def box17457_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram16_run0.bind (run row17457Orientation.signs 6 0x50a6a096a985a875a0757065))).map Grid.toRows)
private def box17457_1_gram16_run32 : Option (Grid 12) := box17457_1_gram16_run32Rows.map Grid.ofRows
private theorem box17457_1_gram16_run32_eq : (box17457_1_gram16_run0.bind (run row17457Orientation.signs 6 0x50a6a096a985a875a0757065)) = box17457_1_gram16_run32 := by decide +kernel

private theorem box17457_1_gram16_run : box17457_1_gram14_right.bind (run row17457Orientation.signs 38 0x50a6a096a985a875a0757065a8b484538762a0626052ba42b281432165902130a29686958295a985a875a8b4985384539253425390539243876286328432a051a04143216350325021505130) = box17457_1_gram16_run32 :=
  run_from_eq row17457Orientation.signs 32 6 0x50a6a096a985a875a0757065a8b484538762a0626052ba42b281432165902130a29686958295a985a875a8b4985384539253425390539243876286328432a051a04143216350325021505130 box17457_1_gram16_run0_eq (box17457_1_gram16_run32_eq)

def box17457_1_gram16 : Tree 12 := .close 38 0x50a6a096a985a875a0757065a8b484538762a0626052ba42b281432165902130a29686958295a985a875a8b4985384539253425390539243876286328432a051a04143216350325021505130
private theorem box17457_1_gram16_checked : box17457_1_gram16.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box17457_1_gram16_run (by decide +kernel)

def box17457_1_gram14 : Tree 12 := .split 17 0x876240314321765042503210b28786957065a1544053ba42b2814031435021505130 3 5 (-74007615705497) box17457_1_gram15 box17457_1_gram16
private theorem box17457_1_gram14_checked : box17457_1_gram14.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box17457_1_gram14_run box17457_1_gram14_left_eq box17457_1_gram14_right_eq box17457_1_gram15_checked box17457_1_gram16_checked

def box17457_1_gram12 : Tree 12 := .split 1 0x9853 0 5 (94046071400031) box17457_1_gram13 box17457_1_gram14
private theorem box17457_1_gram12_checked : box17457_1_gram12.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box17457_1_gram12_run box17457_1_gram12_left_eq box17457_1_gram12_right_eq box17457_1_gram13_checked box17457_1_gram14_checked

def box17457_1_gram8 : Tree 12 := .split 3 0x328076506520 3 5 (-85872992000668) box17457_1_gram9 box17457_1_gram12
private theorem box17457_1_gram8_checked : box17457_1_gram8.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box17457_1_gram8_run box17457_1_gram8_left_eq box17457_1_gram8_right_eq box17457_1_gram9_checked box17457_1_gram12_checked

def box17457_1_gram6 : Tree 12 := .split 1 0x4253 0 5 (76086979949846) box17457_1_gram7 box17457_1_gram8
private theorem box17457_1_gram6_checked : box17457_1_gram6.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box17457_1_gram6_run box17457_1_gram6_left_eq box17457_1_gram6_right_eq box17457_1_gram7_checked box17457_1_gram8_checked

private def box17457_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram5_right.bind (run row17457Orientation.signs 7 0x5398985332805398985353989853))).map Grid.toRows)
private def box17457_1_gram17_run0 : Option (Grid 12) := box17457_1_gram17_run0Rows.map Grid.ofRows
private theorem box17457_1_gram17_run0_eq : (box17457_1_gram5_right.bind (run row17457Orientation.signs 7 0x5398985332805398985353989853)) = box17457_1_gram17_run0 := by decide +kernel

private theorem box17457_1_gram17_run : box17457_1_gram5_right.bind (run row17457Orientation.signs 7 0x5398985332805398985353989853) = box17457_1_gram17_run0 :=
  box17457_1_gram17_run0_eq

private def box17457_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram17_run0 0 0 0 5 (76086979949846) false).map Grid.toRows)
private def box17457_1_gram17_left : Option (Grid 12) := box17457_1_gram17_leftRows.map Grid.ofRows
private theorem box17457_1_gram17_left_eq : splitChild? row17457Orientation.signs box17457_1_gram17_run0 0 0 0 5 (76086979949846) false = box17457_1_gram17_left := by decide +kernel

private def box17457_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram17_run0 0 0 0 5 (76086979949846) true).map Grid.toRows)
private def box17457_1_gram17_right : Option (Grid 12) := box17457_1_gram17_rightRows.map Grid.ofRows
private theorem box17457_1_gram17_right_eq : splitChild? row17457Orientation.signs box17457_1_gram17_run0 0 0 0 5 (76086979949846) true = box17457_1_gram17_right := by decide +kernel

private def box17457_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram17_left.bind (run row17457Orientation.signs 10 0x9065908380535062802165902150513021306520))).map Grid.toRows)
private def box17457_1_gram18_run0 : Option (Grid 12) := box17457_1_gram18_run0Rows.map Grid.ofRows
private theorem box17457_1_gram18_run0_eq : (box17457_1_gram17_left.bind (run row17457Orientation.signs 10 0x9065908380535062802165902150513021306520)) = box17457_1_gram18_run0 := by decide +kernel

private theorem box17457_1_gram18_run : box17457_1_gram17_left.bind (run row17457Orientation.signs 10 0x9065908380535062802165902150513021306520) = box17457_1_gram18_run0 :=
  box17457_1_gram18_run0_eq

def box17457_1_gram18 : Tree 12 := .close 10 0x9065908380535062802165902150513021306520
private theorem box17457_1_gram18_checked : box17457_1_gram18.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box17457_1_gram18_run (by decide +kernel)

private def box17457_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram17_right.bind (run row17457Orientation.signs 22 0x82b7829592538762b28192818690765032502130652032105398869570659853915390538053215051302130))).map Grid.toRows)
private def box17457_1_gram19_run0 : Option (Grid 12) := box17457_1_gram19_run0Rows.map Grid.ofRows
private theorem box17457_1_gram19_run0_eq : (box17457_1_gram17_right.bind (run row17457Orientation.signs 22 0x82b7829592538762b28192818690765032502130652032105398869570659853915390538053215051302130)) = box17457_1_gram19_run0 := by decide +kernel

private theorem box17457_1_gram19_run : box17457_1_gram17_right.bind (run row17457Orientation.signs 22 0x82b7829592538762b28192818690765032502130652032105398869570659853915390538053215051302130) = box17457_1_gram19_run0 :=
  box17457_1_gram19_run0_eq

def box17457_1_gram19 : Tree 12 := .close 22 0x82b7829592538762b28192818690765032502130652032105398869570659853915390538053215051302130
private theorem box17457_1_gram19_checked : box17457_1_gram19.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box17457_1_gram19_run (by decide +kernel)

def box17457_1_gram17 : Tree 12 := .split 7 0x5398985332805398985353989853 0 5 (76086979949846) box17457_1_gram18 box17457_1_gram19
private theorem box17457_1_gram17_checked : box17457_1_gram17.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box17457_1_gram17_run box17457_1_gram17_left_eq box17457_1_gram17_right_eq box17457_1_gram18_checked box17457_1_gram19_checked

def box17457_1_gram5 : Tree 12 := .split 2 0x50626590 3 5 (-62142239410325) box17457_1_gram6 box17457_1_gram17
private theorem box17457_1_gram5_checked : box17457_1_gram5.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box17457_1_gram5_run box17457_1_gram5_left_eq box17457_1_gram5_right_eq box17457_1_gram6_checked box17457_1_gram17_checked

private def box17457_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram4_right.bind (run row17457Orientation.signs 3 0x76a540956590))).map Grid.toRows)
private def box17457_1_gram20_run0 : Option (Grid 12) := box17457_1_gram20_run0Rows.map Grid.ofRows
private theorem box17457_1_gram20_run0_eq : (box17457_1_gram4_right.bind (run row17457Orientation.signs 3 0x76a540956590)) = box17457_1_gram20_run0 := by decide +kernel

private theorem box17457_1_gram20_run : box17457_1_gram4_right.bind (run row17457Orientation.signs 3 0x76a540956590) = box17457_1_gram20_run0 :=
  box17457_1_gram20_run0_eq

private def box17457_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram20_run0 0 0 3 5 (-62142239410325) false).map Grid.toRows)
private def box17457_1_gram20_left : Option (Grid 12) := box17457_1_gram20_leftRows.map Grid.ofRows
private theorem box17457_1_gram20_left_eq : splitChild? row17457Orientation.signs box17457_1_gram20_run0 0 0 3 5 (-62142239410325) false = box17457_1_gram20_left := by decide +kernel

private def box17457_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram20_run0 0 0 3 5 (-62142239410325) true).map Grid.toRows)
private def box17457_1_gram20_right : Option (Grid 12) := box17457_1_gram20_rightRows.map Grid.ofRows
private theorem box17457_1_gram20_right_eq : splitChild? row17457Orientation.signs box17457_1_gram20_run0 0 0 3 5 (-62142239410325) true = box17457_1_gram20_right := by decide +kernel

private def box17457_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram20_left.bind (run row17457Orientation.signs 12 0x40314310b054504340314310403143104253405340314310))).map Grid.toRows)
private def box17457_1_gram21_run0 : Option (Grid 12) := box17457_1_gram21_run0Rows.map Grid.ofRows
private theorem box17457_1_gram21_run0_eq : (box17457_1_gram20_left.bind (run row17457Orientation.signs 12 0x40314310b054504340314310403143104253405340314310)) = box17457_1_gram21_run0 := by decide +kernel

private theorem box17457_1_gram21_run : box17457_1_gram20_left.bind (run row17457Orientation.signs 12 0x40314310b054504340314310403143104253405340314310) = box17457_1_gram21_run0 :=
  box17457_1_gram21_run0_eq

private def box17457_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram21_run0 0 0 0 5 (139494307845133) false).map Grid.toRows)
private def box17457_1_gram21_left : Option (Grid 12) := box17457_1_gram21_leftRows.map Grid.ofRows
private theorem box17457_1_gram21_left_eq : splitChild? row17457Orientation.signs box17457_1_gram21_run0 0 0 0 5 (139494307845133) false = box17457_1_gram21_left := by decide +kernel

private def box17457_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram21_run0 0 0 0 5 (139494307845133) true).map Grid.toRows)
private def box17457_1_gram21_right : Option (Grid 12) := box17457_1_gram21_rightRows.map Grid.ofRows
private theorem box17457_1_gram21_right_eq : splitChild? row17457Orientation.signs box17457_1_gram21_run0 0 0 0 5 (139494307845133) true = box17457_1_gram21_right := by decide +kernel

private def box17457_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram21_left.bind (run row17457Orientation.signs 23 0xb9859853b54390434031b32132404310b287914387b24031425071204310b287a154b28140312150514051304310))).map Grid.toRows)
private def box17457_1_gram22_run0 : Option (Grid 12) := box17457_1_gram22_run0Rows.map Grid.ofRows
private theorem box17457_1_gram22_run0_eq : (box17457_1_gram21_left.bind (run row17457Orientation.signs 23 0xb9859853b54390434031b32132404310b287914387b24031425071204310b287a154b28140312150514051304310)) = box17457_1_gram22_run0 := by decide +kernel

private theorem box17457_1_gram22_run : box17457_1_gram21_left.bind (run row17457Orientation.signs 23 0xb9859853b54390434031b32132404310b287914387b24031425071204310b287a154b28140312150514051304310) = box17457_1_gram22_run0 :=
  box17457_1_gram22_run0_eq

private def box17457_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram22_run0 0 0 3 5 (-83183008612650) false).map Grid.toRows)
private def box17457_1_gram22_left : Option (Grid 12) := box17457_1_gram22_leftRows.map Grid.ofRows
private theorem box17457_1_gram22_left_eq : splitChild? row17457Orientation.signs box17457_1_gram22_run0 0 0 3 5 (-83183008612650) false = box17457_1_gram22_left := by decide +kernel

private def box17457_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram22_run0 0 0 3 5 (-83183008612650) true).map Grid.toRows)
private def box17457_1_gram22_right : Option (Grid 12) := box17457_1_gram22_rightRows.map Grid.ofRows
private theorem box17457_1_gram22_right_eq : splitChild? row17457Orientation.signs box17457_1_gram22_run0 0 0 3 5 (-83183008612650) true = box17457_1_gram22_right := by decide +kernel

private def box17457_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram22_left.bind (run row17457Orientation.signs 3 0x405340314350))).map Grid.toRows)
private def box17457_1_gram23_run0 : Option (Grid 12) := box17457_1_gram23_run0Rows.map Grid.ofRows
private theorem box17457_1_gram23_run0_eq : (box17457_1_gram22_left.bind (run row17457Orientation.signs 3 0x405340314350)) = box17457_1_gram23_run0 := by decide +kernel

private theorem box17457_1_gram23_run : box17457_1_gram22_left.bind (run row17457Orientation.signs 3 0x405340314350) = box17457_1_gram23_run0 :=
  box17457_1_gram23_run0_eq

def box17457_1_gram23 : Tree 12 := .close 3 0x405340314350
private theorem box17457_1_gram23_checked : box17457_1_gram23.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box17457_1_gram23_run (by decide +kernel)

private def box17457_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram22_right.bind (run row17457Orientation.signs 17 0xb091b981b287819387b2b2819180b287819387b28091918080919180869598538053))).map Grid.toRows)
private def box17457_1_gram24_run0 : Option (Grid 12) := box17457_1_gram24_run0Rows.map Grid.ofRows
private theorem box17457_1_gram24_run0_eq : (box17457_1_gram22_right.bind (run row17457Orientation.signs 17 0xb091b981b287819387b2b2819180b287819387b28091918080919180869598538053)) = box17457_1_gram24_run0 := by decide +kernel

private theorem box17457_1_gram24_run : box17457_1_gram22_right.bind (run row17457Orientation.signs 17 0xb091b981b287819387b2b2819180b287819387b28091918080919180869598538053) = box17457_1_gram24_run0 :=
  box17457_1_gram24_run0_eq

private def box17457_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram24_run0 0 0 0 5 (125749735347675) false).map Grid.toRows)
private def box17457_1_gram24_left : Option (Grid 12) := box17457_1_gram24_leftRows.map Grid.ofRows
private theorem box17457_1_gram24_left_eq : splitChild? row17457Orientation.signs box17457_1_gram24_run0 0 0 0 5 (125749735347675) false = box17457_1_gram24_left := by decide +kernel

private def box17457_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_1_gram24_run0 0 0 0 5 (125749735347675) true).map Grid.toRows)
private def box17457_1_gram24_right : Option (Grid 12) := box17457_1_gram24_rightRows.map Grid.ofRows
private theorem box17457_1_gram24_right_eq : splitChild? row17457Orientation.signs box17457_1_gram24_run0 0 0 0 5 (125749735347675) true = box17457_1_gram24_right := by decide +kernel

private def box17457_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram24_left.bind (run row17457Orientation.signs 32 0x876287b186b176b0b69086908190b980618071505140981070b880b6b086b094b6728762b6428690649076504250b2879143904387b27052b2814031432165904250215051405130))).map Grid.toRows)
private def box17457_1_gram25_run0 : Option (Grid 12) := box17457_1_gram25_run0Rows.map Grid.ofRows
private theorem box17457_1_gram25_run0_eq : (box17457_1_gram24_left.bind (run row17457Orientation.signs 32 0x876287b186b176b0b69086908190b980618071505140981070b880b6b086b094b6728762b6428690649076504250b2879143904387b27052b2814031432165904250215051405130)) = box17457_1_gram25_run0 := by decide +kernel

private def box17457_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram25_run0.bind (run row17457Orientation.signs 4 0x876287b186b176b0))).map Grid.toRows)
private def box17457_1_gram25_run32 : Option (Grid 12) := box17457_1_gram25_run32Rows.map Grid.ofRows
private theorem box17457_1_gram25_run32_eq : (box17457_1_gram25_run0.bind (run row17457Orientation.signs 4 0x876287b186b176b0)) = box17457_1_gram25_run32 := by decide +kernel

private theorem box17457_1_gram25_run : box17457_1_gram24_left.bind (run row17457Orientation.signs 36 0x876287b186b176b0b69086908190b980618071505140981070b880b6b086b094b6728762b6428690649076504250b2879143904387b27052b2814031432165904250215051405130) = box17457_1_gram25_run32 :=
  run_from_eq row17457Orientation.signs 32 4 0x876287b186b176b0b69086908190b980618071505140981070b880b6b086b094b6728762b6428690649076504250b2879143904387b27052b2814031432165904250215051405130 box17457_1_gram25_run0_eq (box17457_1_gram25_run32_eq)

def box17457_1_gram25 : Tree 12 := .close 36 0x876287b186b176b0b69086908190b980618071505140981070b880b6b086b094b6728762b6428690649076504250b2879143904387b27052b2814031432165904250215051405130
private theorem box17457_1_gram25_checked : box17457_1_gram25.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box17457_1_gram25_run (by decide +kernel)

private def box17457_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram24_right.bind (run row17457Orientation.signs 22 0x40a2a052a241a041403142504310a2b7a1b5b1544053b543b581b281ba514031b321b5904350215051405130))).map Grid.toRows)
private def box17457_1_gram26_run0 : Option (Grid 12) := box17457_1_gram26_run0Rows.map Grid.ofRows
private theorem box17457_1_gram26_run0_eq : (box17457_1_gram24_right.bind (run row17457Orientation.signs 22 0x40a2a052a241a041403142504310a2b7a1b5b1544053b543b581b281ba514031b321b5904350215051405130)) = box17457_1_gram26_run0 := by decide +kernel

private theorem box17457_1_gram26_run : box17457_1_gram24_right.bind (run row17457Orientation.signs 22 0x40a2a052a241a041403142504310a2b7a1b5b1544053b543b581b281ba514031b321b5904350215051405130) = box17457_1_gram26_run0 :=
  box17457_1_gram26_run0_eq

def box17457_1_gram26 : Tree 12 := .close 22 0x40a2a052a241a041403142504310a2b7a1b5b1544053b543b581b281ba514031b321b5904350215051405130
private theorem box17457_1_gram26_checked : box17457_1_gram26.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box17457_1_gram26_run (by decide +kernel)

def box17457_1_gram24 : Tree 12 := .split 17 0xb091b981b287819387b2b2819180b287819387b28091918080919180869598538053 0 5 (125749735347675) box17457_1_gram25 box17457_1_gram26
private theorem box17457_1_gram24_checked : box17457_1_gram24.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box17457_1_gram24_run box17457_1_gram24_left_eq box17457_1_gram24_right_eq box17457_1_gram25_checked box17457_1_gram26_checked

def box17457_1_gram22 : Tree 12 := .split 23 0xb9859853b54390434031b32132404310b287914387b24031425071204310b287a154b28140312150514051304310 3 5 (-83183008612650) box17457_1_gram23 box17457_1_gram24
private theorem box17457_1_gram22_checked : box17457_1_gram22.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram21_left = true :=
  Tree.checkToFrom_split_eq box17457_1_gram22_run box17457_1_gram22_left_eq box17457_1_gram22_right_eq box17457_1_gram23_checked box17457_1_gram24_checked

private def box17457_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram21_right.bind (run row17457Orientation.signs 1 0x4350))).map Grid.toRows)
private def box17457_1_gram27_run0 : Option (Grid 12) := box17457_1_gram27_run0Rows.map Grid.ofRows
private theorem box17457_1_gram27_run0_eq : (box17457_1_gram21_right.bind (run row17457Orientation.signs 1 0x4350)) = box17457_1_gram27_run0 := by decide +kernel

private theorem box17457_1_gram27_run : box17457_1_gram21_right.bind (run row17457Orientation.signs 1 0x4350) = box17457_1_gram27_run0 :=
  box17457_1_gram27_run0_eq

def box17457_1_gram27 : Tree 12 := .close 1 0x4350
private theorem box17457_1_gram27_checked : box17457_1_gram27.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box17457_1_gram27_run (by decide +kernel)

def box17457_1_gram21 : Tree 12 := .split 12 0x40314310b054504340314310403143104253405340314310 0 5 (139494307845133) box17457_1_gram22 box17457_1_gram27
private theorem box17457_1_gram21_checked : box17457_1_gram21.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box17457_1_gram21_run box17457_1_gram21_left_eq box17457_1_gram21_right_eq box17457_1_gram22_checked box17457_1_gram27_checked

private def box17457_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram20_right.bind (run row17457Orientation.signs 32 0xb186819391436182b67286b1b281b690869076809180618021804310b2878295b0948193985392538053914387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b28091b281403191802180324043105398b2878193985380534053914387b242b1b2814031849032809180218043105398b287b98581939853425380534053b5439143b0824031918021304310539898538053405353988695985340314310))).map Grid.toRows)
private def box17457_1_gram28_run0 : Option (Grid 12) := box17457_1_gram28_run0Rows.map Grid.ofRows
private theorem box17457_1_gram28_run0_eq : (box17457_1_gram20_right.bind (run row17457Orientation.signs 32 0xb186819391436182b67286b1b281b690869076809180618021804310b2878295b0948193985392538053914387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b28091b281403191802180324043105398b2878193985380534053914387b242b1b2814031849032809180218043105398b287b98581939853425380534053b5439143b0824031918021304310539898538053405353988695985340314310)) = box17457_1_gram28_run0 := by decide +kernel

private def box17457_1_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram28_run0.bind (run row17457Orientation.signs 32 0xb186819391436182b67286b1b281b690869076809180618021804310b2878295b0948193985392538053914387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b28091b281403191802180324043105398b2878193985380534053914387b2))).map Grid.toRows)
private def box17457_1_gram28_run32 : Option (Grid 12) := box17457_1_gram28_run32Rows.map Grid.ofRows
private theorem box17457_1_gram28_run32_eq : (box17457_1_gram28_run0.bind (run row17457Orientation.signs 32 0xb186819391436182b67286b1b281b690869076809180618021804310b2878295b0948193985392538053914387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b28091b281403191802180324043105398b2878193985380534053914387b2)) = box17457_1_gram28_run32 := by decide +kernel

private def box17457_1_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram28_run32.bind (run row17457Orientation.signs 32 0xb186819391436182b67286b1b281b690869076809180618021804310b2878295b0948193985392538053914387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b2))).map Grid.toRows)
private def box17457_1_gram28_run64 : Option (Grid 12) := box17457_1_gram28_run64Rows.map Grid.ofRows
private theorem box17457_1_gram28_run64_eq : (box17457_1_gram28_run32.bind (run row17457Orientation.signs 32 0xb186819391436182b67286b1b281b690869076809180618021804310b2878295b0948193985392538053914387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b2)) = box17457_1_gram28_run64 := by decide +kernel

private def box17457_1_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_1_gram28_run64.bind (run row17457Orientation.signs 17 0xb186819391436182b67286b1b281b690869076809180618021804310b2878295b094))).map Grid.toRows)
private def box17457_1_gram28_run96 : Option (Grid 12) := box17457_1_gram28_run96Rows.map Grid.ofRows
private theorem box17457_1_gram28_run96_eq : (box17457_1_gram28_run64.bind (run row17457Orientation.signs 17 0xb186819391436182b67286b1b281b690869076809180618021804310b2878295b094)) = box17457_1_gram28_run96 := by decide +kernel

private theorem box17457_1_gram28_run : box17457_1_gram20_right.bind (run row17457Orientation.signs 113 0xb186819391436182b67286b1b281b690869076809180618021804310b2878295b0948193985392538053914387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b28091b281403191802180324043105398b2878193985380534053914387b242b1b2814031849032809180218043105398b287b98581939853425380534053b5439143b0824031918021304310539898538053405353988695985340314310) = box17457_1_gram28_run96 :=
  run_from_eq row17457Orientation.signs 32 81 0xb186819391436182b67286b1b281b690869076809180618021804310b2878295b0948193985392538053914387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b28091b281403191802180324043105398b2878193985380534053914387b242b1b2814031849032809180218043105398b287b98581939853425380534053b5439143b0824031918021304310539898538053405353988695985340314310 box17457_1_gram28_run0_eq (run_from_eq row17457Orientation.signs 32 49 0xb186819391436182b67286b1b281b690869076809180618021804310b2878295b0948193985392538053914387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b28091b281403191802180324043105398b2878193985380534053914387b2 box17457_1_gram28_run32_eq (run_from_eq row17457Orientation.signs 32 17 0xb186819391436182b67286b1b281b690869076809180618021804310b2878295b0948193985392538053914387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b2 box17457_1_gram28_run64_eq (box17457_1_gram28_run96_eq)))

def box17457_1_gram28 : Tree 12 := .close 113 0xb186819391436182b67286b1b281b690869076809180618021804310b2878295b0948193985392538053914387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b28091b281403191802180324043105398b2878193985380534053914387b242b1b2814031849032809180218043105398b287b98581939853425380534053b5439143b0824031918021304310539898538053405353988695985340314310
private theorem box17457_1_gram28_checked : box17457_1_gram28.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box17457_1_gram28_run (by decide +kernel)

def box17457_1_gram20 : Tree 12 := .split 3 0x76a540956590 3 5 (-62142239410325) box17457_1_gram21 box17457_1_gram28
private theorem box17457_1_gram20_checked : box17457_1_gram20.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box17457_1_gram20_run box17457_1_gram20_left_eq box17457_1_gram20_right_eq box17457_1_gram21_checked box17457_1_gram28_checked

def box17457_1_gram4 : Tree 12 := .split 0 0x0 0 5 (112005162850217) box17457_1_gram5 box17457_1_gram20
private theorem box17457_1_gram4_checked : box17457_1_gram4.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box17457_1_gram4_run box17457_1_gram4_left_eq box17457_1_gram4_right_eq box17457_1_gram5_checked box17457_1_gram20_checked

def box17457_1_gram0 : Tree 12 := .split 4 0x403143916194a094 3 5 (-109603744591010) box17457_1_gram1 box17457_1_gram4
private theorem box17457_1_gram0_checked : box17457_1_gram0.checkToFrom row17457Orientation.signs (fun _ => false) box17457_1_start = true :=
  Tree.checkToFrom_split_eq box17457_1_gram0_run box17457_1_gram0_left_eq box17457_1_gram0_right_eq box17457_1_gram1_checked box17457_1_gram4_checked

def box17457_1 : CoherenceTree 12 := .box box17457_1_gram0

theorem box17457_1_checked : box17457_1.withAngles row17457Pattern row17457Orientation.signs row17457Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17457Pattern) (s := row17457Orientation.signs) (cuts := row17457Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box17457_1_gram0)
    box17457_1_start_eq box17457_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
