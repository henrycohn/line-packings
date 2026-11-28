module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram552_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_0_gram553_run0 : Option (Grid 11) := box17503_0_gram553_run0Rows.map Grid.ofRows
private theorem box17503_0_gram553_run0_eq : (box17503_0_gram552_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_0_gram553_run0 := by decide +kernel

private theorem box17503_0_gram553_run : box17503_0_gram552_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_0_gram553_run0 :=
  box17503_0_gram553_run0_eq

private def box17503_0_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram553_run0 0 0 1 10 (142622073275567) false).map Grid.toRows)
private def box17503_0_gram553_left : Option (Grid 11) := box17503_0_gram553_leftRows.map Grid.ofRows
private theorem box17503_0_gram553_left_eq : splitChild? row17503Orientation.signs box17503_0_gram553_run0 0 0 1 10 (142622073275567) false = box17503_0_gram553_left := by decide +kernel

private def box17503_0_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram553_run0 0 0 1 10 (142622073275567) true).map Grid.toRows)
private def box17503_0_gram553_right : Option (Grid 11) := box17503_0_gram553_rightRows.map Grid.ofRows
private theorem box17503_0_gram553_right_eq : splitChild? row17503Orientation.signs box17503_0_gram553_run0 0 0 1 10 (142622073275567) true = box17503_0_gram553_right := by decide +kernel

private theorem box17503_0_gram554_run : box17503_0_gram553_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram553_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram553_left

private def box17503_0_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram553_left 0 0 8 10 (-38571021834008) false).map Grid.toRows)
private def box17503_0_gram554_left : Option (Grid 11) := box17503_0_gram554_leftRows.map Grid.ofRows
private theorem box17503_0_gram554_left_eq : splitChild? row17503Orientation.signs box17503_0_gram553_left 0 0 8 10 (-38571021834008) false = box17503_0_gram554_left := by decide +kernel

private def box17503_0_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram553_left 0 0 8 10 (-38571021834008) true).map Grid.toRows)
private def box17503_0_gram554_right : Option (Grid 11) := box17503_0_gram554_rightRows.map Grid.ofRows
private theorem box17503_0_gram554_right_eq : splitChild? row17503Orientation.signs box17503_0_gram553_left 0 0 8 10 (-38571021834008) true = box17503_0_gram554_right := by decide +kernel

private theorem box17503_0_gram555_run : box17503_0_gram554_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram554_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram554_left

private def box17503_0_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram554_left 0 0 1 8 (43811726480438) false).map Grid.toRows)
private def box17503_0_gram555_left : Option (Grid 11) := box17503_0_gram555_leftRows.map Grid.ofRows
private theorem box17503_0_gram555_left_eq : splitChild? row17503Orientation.signs box17503_0_gram554_left 0 0 1 8 (43811726480438) false = box17503_0_gram555_left := by decide +kernel

private def box17503_0_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram554_left 0 0 1 8 (43811726480438) true).map Grid.toRows)
private def box17503_0_gram555_right : Option (Grid 11) := box17503_0_gram555_rightRows.map Grid.ofRows
private theorem box17503_0_gram555_right_eq : splitChild? row17503Orientation.signs box17503_0_gram554_left 0 0 1 8 (43811726480438) true = box17503_0_gram555_right := by decide +kernel

private def box17503_0_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram555_left.bind (run row17503Orientation.signs 5 0xa041a180a081a8718731))).map Grid.toRows)
private def box17503_0_gram556_run0 : Option (Grid 11) := box17503_0_gram556_run0Rows.map Grid.ofRows
private theorem box17503_0_gram556_run0_eq : (box17503_0_gram555_left.bind (run row17503Orientation.signs 5 0xa041a180a081a8718731)) = box17503_0_gram556_run0 := by decide +kernel

private theorem box17503_0_gram556_run : box17503_0_gram555_left.bind (run row17503Orientation.signs 5 0xa041a180a081a8718731) = box17503_0_gram556_run0 :=
  box17503_0_gram556_run0_eq

def box17503_0_gram556 : Tree 11 := .close 5 0xa041a180a081a8718731
private theorem box17503_0_gram556_checked : box17503_0_gram556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram555_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram556_run (by decide +kernel)

private def box17503_0_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram555_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_0_gram557_run0 : Option (Grid 11) := box17503_0_gram557_run0Rows.map Grid.ofRows
private theorem box17503_0_gram557_run0_eq : (box17503_0_gram555_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_0_gram557_run0 := by decide +kernel

private theorem box17503_0_gram557_run : box17503_0_gram555_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_0_gram557_run0 :=
  box17503_0_gram557_run0_eq

private def box17503_0_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram557_run0 0 0 1 10 (116609310415177) false).map Grid.toRows)
private def box17503_0_gram557_left : Option (Grid 11) := box17503_0_gram557_leftRows.map Grid.ofRows
private theorem box17503_0_gram557_left_eq : splitChild? row17503Orientation.signs box17503_0_gram557_run0 0 0 1 10 (116609310415177) false = box17503_0_gram557_left := by decide +kernel

private def box17503_0_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram557_run0 0 0 1 10 (116609310415177) true).map Grid.toRows)
private def box17503_0_gram557_right : Option (Grid 11) := box17503_0_gram557_rightRows.map Grid.ofRows
private theorem box17503_0_gram557_right_eq : splitChild? row17503Orientation.signs box17503_0_gram557_run0 0 0 1 10 (116609310415177) true = box17503_0_gram557_right := by decide +kernel

private def box17503_0_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram557_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_0_gram558_run0 : Option (Grid 11) := box17503_0_gram558_run0Rows.map Grid.ofRows
private theorem box17503_0_gram558_run0_eq : (box17503_0_gram557_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_0_gram558_run0 := by decide +kernel

private theorem box17503_0_gram558_run : box17503_0_gram557_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_0_gram558_run0 :=
  box17503_0_gram558_run0_eq

def box17503_0_gram558 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_0_gram558_checked : box17503_0_gram558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram557_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram558_run (by decide +kernel)

private def box17503_0_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram557_right.bind (run row17503Orientation.signs 8 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a871804187319231403184a0723071a870a49384918487a374a14381a871a34180418431403184a07430431070a887a34381a3418041403184a0431040314310438184a04031438184a04310a21040a1a081a041))).map Grid.toRows)
private def box17503_0_gram559_run0 : Option (Grid 11) := box17503_0_gram559_run0Rows.map Grid.ofRows
private theorem box17503_0_gram559_run0_eq : (box17503_0_gram557_right.bind (run row17503Orientation.signs 8 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a871804187319231403184a0723071a870a49384918487a374a14381a871a34180418431403184a07430431070a887a34381a3418041403184a0431040314310438184a04031438184a04310a21040a1a081a041)) = box17503_0_gram559_run0 := by decide +kernel

private def box17503_0_gram559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram559_run0.bind (run row17503Orientation.signs 8 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a871804187319231403184a0723071a870a49384918487a374a14381a871a34180418431403184a07430431070a887a34381a3418041403184a0431040314310438184a0))).map Grid.toRows)
private def box17503_0_gram559_run8 : Option (Grid 11) := box17503_0_gram559_run8Rows.map Grid.ofRows
private theorem box17503_0_gram559_run8_eq : (box17503_0_gram559_run0.bind (run row17503Orientation.signs 8 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a871804187319231403184a0723071a870a49384918487a374a14381a871a34180418431403184a07430431070a887a34381a3418041403184a0431040314310438184a0)) = box17503_0_gram559_run8 := by decide +kernel

private def box17503_0_gram559_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram559_run8.bind (run row17503Orientation.signs 8 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a871804187319231403184a0723071a870a49384918487a374a14381a871a34180418431403184a07430431070a887a34381a341))).map Grid.toRows)
private def box17503_0_gram559_run16 : Option (Grid 11) := box17503_0_gram559_run16Rows.map Grid.ofRows
private theorem box17503_0_gram559_run16_eq : (box17503_0_gram559_run8.bind (run row17503Orientation.signs 8 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a871804187319231403184a0723071a870a49384918487a374a14381a871a34180418431403184a07430431070a887a34381a341)) = box17503_0_gram559_run16 := by decide +kernel

private def box17503_0_gram559_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram559_run16.bind (run row17503Orientation.signs 8 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a871804187319231403184a0723071a870a49384918487a374a14381a871a34180418431))).map Grid.toRows)
private def box17503_0_gram559_run24 : Option (Grid 11) := box17503_0_gram559_run24Rows.map Grid.ofRows
private theorem box17503_0_gram559_run24_eq : (box17503_0_gram559_run16.bind (run row17503Orientation.signs 8 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a871804187319231403184a0723071a870a49384918487a374a14381a871a34180418431)) = box17503_0_gram559_run24 := by decide +kernel

private def box17503_0_gram559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram559_run24.bind (run row17503Orientation.signs 8 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a871804187319231403184a0723071a870a49384))).map Grid.toRows)
private def box17503_0_gram559_run32 : Option (Grid 11) := box17503_0_gram559_run32Rows.map Grid.ofRows
private theorem box17503_0_gram559_run32_eq : (box17503_0_gram559_run24.bind (run row17503Orientation.signs 8 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a871804187319231403184a0723071a870a49384)) = box17503_0_gram559_run32 := by decide +kernel

private def box17503_0_gram559_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram559_run32.bind (run row17503Orientation.signs 8 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a8718041))).map Grid.toRows)
private def box17503_0_gram559_run40 : Option (Grid 11) := box17503_0_gram559_run40Rows.map Grid.ofRows
private theorem box17503_0_gram559_run40_eq : (box17503_0_gram559_run32.bind (run row17503Orientation.signs 8 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a8718041)) = box17503_0_gram559_run40 := by decide +kernel

private def box17503_0_gram559_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram559_run40.bind (run row17503Orientation.signs 8 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a493849184))).map Grid.toRows)
private def box17503_0_gram559_run48 : Option (Grid 11) := box17503_0_gram559_run48Rows.map Grid.ofRows
private theorem box17503_0_gram559_run48_eq : (box17503_0_gram559_run40.bind (run row17503Orientation.signs 8 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a493849184)) = box17503_0_gram559_run48 := by decide +kernel

private def box17503_0_gram559_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram559_run48.bind (run row17503Orientation.signs 8 0x7291978172518731923132a021a0a25075a850a8a387))).map Grid.toRows)
private def box17503_0_gram559_run56 : Option (Grid 11) := box17503_0_gram559_run56Rows.map Grid.ofRows
private theorem box17503_0_gram559_run56_eq : (box17503_0_gram559_run48.bind (run row17503Orientation.signs 8 0x7291978172518731923132a021a0a25075a850a8a387)) = box17503_0_gram559_run56 := by decide +kernel

private def box17503_0_gram559_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram559_run56.bind (run row17503Orientation.signs 3 0x729197817251))).map Grid.toRows)
private def box17503_0_gram559_run64 : Option (Grid 11) := box17503_0_gram559_run64Rows.map Grid.ofRows
private theorem box17503_0_gram559_run64_eq : (box17503_0_gram559_run56.bind (run row17503Orientation.signs 3 0x729197817251)) = box17503_0_gram559_run64 := by decide +kernel

private theorem box17503_0_gram559_run : box17503_0_gram557_right.bind (run row17503Orientation.signs 67 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a871804187319231403184a0723071a870a49384918487a374a14381a871a34180418431403184a07430431070a887a34381a3418041403184a0431040314310438184a04031438184a04310a21040a1a081a041) = box17503_0_gram559_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a871804187319231403184a0723071a870a49384918487a374a14381a871a34180418431403184a07430431070a887a34381a3418041403184a0431040314310438184a04031438184a04310a21040a1a081a041 box17503_0_gram559_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a871804187319231403184a0723071a870a49384918487a374a14381a871a34180418431403184a07430431070a887a34381a3418041403184a0431040314310438184a0 box17503_0_gram559_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a871804187319231403184a0723071a870a49384918487a374a14381a871a34180418431403184a07430431070a887a34381a341 box17503_0_gram559_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a871804187319231403184a0723071a870a49384918487a374a14381a871a34180418431 box17503_0_gram559_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a871804187319231403184a0723071a870a49384 box17503_0_gram559_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a8718041 box17503_0_gram559_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a493849184 box17503_0_gram559_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x7291978172518731923132a021a0a25075a850a8a387 box17503_0_gram559_run56_eq (box17503_0_gram559_run64_eq))))))))

def box17503_0_gram559 : Tree 11 := .close 67 0x7291978172518731923132a021a0a25075a850a8a387a1875187a0877296927697a4938491847183817350a287a174a1a981a871804187319231403184a0723071a870a49384918487a374a14381a871a34180418431403184a07430431070a887a34381a3418041403184a0431040314310438184a04031438184a04310a21040a1a081a041
private theorem box17503_0_gram559_checked : box17503_0_gram559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram557_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram559_run (by decide +kernel)

def box17503_0_gram557 : Tree 11 := .split 1 0x8031 1 10 (116609310415177) box17503_0_gram558 box17503_0_gram559
private theorem box17503_0_gram557_checked : box17503_0_gram557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram555_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram557_run box17503_0_gram557_left_eq box17503_0_gram557_right_eq box17503_0_gram558_checked box17503_0_gram559_checked

def box17503_0_gram555 : Tree 11 := .split 0 0x0 1 8 (43811726480438) box17503_0_gram556 box17503_0_gram557
private theorem box17503_0_gram555_checked : box17503_0_gram555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram554_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram555_run box17503_0_gram555_left_eq box17503_0_gram555_right_eq box17503_0_gram556_checked box17503_0_gram557_checked

private def box17503_0_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram554_right.bind (run row17503Orientation.signs 5 0x87a3a38787a3a38787a1))).map Grid.toRows)
private def box17503_0_gram560_run0 : Option (Grid 11) := box17503_0_gram560_run0Rows.map Grid.ofRows
private theorem box17503_0_gram560_run0_eq : (box17503_0_gram554_right.bind (run row17503Orientation.signs 5 0x87a3a38787a3a38787a1)) = box17503_0_gram560_run0 := by decide +kernel

private theorem box17503_0_gram560_run : box17503_0_gram554_right.bind (run row17503Orientation.signs 5 0x87a3a38787a3a38787a1) = box17503_0_gram560_run0 :=
  box17503_0_gram560_run0_eq

private def box17503_0_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram560_run0 0 0 1 8 (43811726480438) false).map Grid.toRows)
private def box17503_0_gram560_left : Option (Grid 11) := box17503_0_gram560_leftRows.map Grid.ofRows
private theorem box17503_0_gram560_left_eq : splitChild? row17503Orientation.signs box17503_0_gram560_run0 0 0 1 8 (43811726480438) false = box17503_0_gram560_left := by decide +kernel

private def box17503_0_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram560_run0 0 0 1 8 (43811726480438) true).map Grid.toRows)
private def box17503_0_gram560_right : Option (Grid 11) := box17503_0_gram560_rightRows.map Grid.ofRows
private theorem box17503_0_gram560_right_eq : splitChild? row17503Orientation.signs box17503_0_gram560_run0 0 0 1 8 (43811726480438) true = box17503_0_gram560_right := by decide +kernel

private def box17503_0_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram560_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081))).map Grid.toRows)
private def box17503_0_gram561_run0 : Option (Grid 11) := box17503_0_gram561_run0Rows.map Grid.ofRows
private theorem box17503_0_gram561_run0_eq : (box17503_0_gram560_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081)) = box17503_0_gram561_run0 := by decide +kernel

private theorem box17503_0_gram561_run : box17503_0_gram560_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081) = box17503_0_gram561_run0 :=
  box17503_0_gram561_run0_eq

def box17503_0_gram561 : Tree 11 := .close 4 0xa180a14040a1a081
private theorem box17503_0_gram561_checked : box17503_0_gram561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram560_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram561_run (by decide +kernel)

private def box17503_0_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram560_right.bind (run row17503Orientation.signs 8 0x81a787a3a87387a1a180a320a38787a1a0818031))).map Grid.toRows)
private def box17503_0_gram562_run0 : Option (Grid 11) := box17503_0_gram562_run0Rows.map Grid.ofRows
private theorem box17503_0_gram562_run0_eq : (box17503_0_gram560_right.bind (run row17503Orientation.signs 8 0x81a787a3a87387a1a180a320a38787a1a0818031)) = box17503_0_gram562_run0 := by decide +kernel

private def box17503_0_gram562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram562_run0.bind (run row17503Orientation.signs 2 0x81a787a3))).map Grid.toRows)
private def box17503_0_gram562_run8 : Option (Grid 11) := box17503_0_gram562_run8Rows.map Grid.ofRows
private theorem box17503_0_gram562_run8_eq : (box17503_0_gram562_run0.bind (run row17503Orientation.signs 2 0x81a787a3)) = box17503_0_gram562_run8 := by decide +kernel

private theorem box17503_0_gram562_run : box17503_0_gram560_right.bind (run row17503Orientation.signs 10 0x81a787a3a87387a1a180a320a38787a1a0818031) = box17503_0_gram562_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x81a787a3a87387a1a180a320a38787a1a0818031 box17503_0_gram562_run0_eq (box17503_0_gram562_run8_eq)

def box17503_0_gram562 : Tree 11 := .close 10 0x81a787a3a87387a1a180a320a38787a1a0818031
private theorem box17503_0_gram562_checked : box17503_0_gram562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram560_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram562_run (by decide +kernel)

def box17503_0_gram560 : Tree 11 := .split 5 0x87a3a38787a3a38787a1 1 8 (43811726480438) box17503_0_gram561 box17503_0_gram562
private theorem box17503_0_gram560_checked : box17503_0_gram560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram554_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram560_run box17503_0_gram560_left_eq box17503_0_gram560_right_eq box17503_0_gram561_checked box17503_0_gram562_checked

def box17503_0_gram554 : Tree 11 := .split 0 0x0 8 10 (-38571021834008) box17503_0_gram555 box17503_0_gram560
private theorem box17503_0_gram554_checked : box17503_0_gram554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram553_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram554_run box17503_0_gram554_left_eq box17503_0_gram554_right_eq box17503_0_gram555_checked box17503_0_gram560_checked

private def box17503_0_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram553_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_0_gram563_run0 : Option (Grid 11) := box17503_0_gram563_run0Rows.map Grid.ofRows
private theorem box17503_0_gram563_run0_eq : (box17503_0_gram553_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_0_gram563_run0 := by decide +kernel

private theorem box17503_0_gram563_run : box17503_0_gram553_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_0_gram563_run0 :=
  box17503_0_gram563_run0_eq

private def box17503_0_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram563_run0 0 0 8 10 (-38571021834008) false).map Grid.toRows)
private def box17503_0_gram563_left : Option (Grid 11) := box17503_0_gram563_leftRows.map Grid.ofRows
private theorem box17503_0_gram563_left_eq : splitChild? row17503Orientation.signs box17503_0_gram563_run0 0 0 8 10 (-38571021834008) false = box17503_0_gram563_left := by decide +kernel

private def box17503_0_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram563_run0 0 0 8 10 (-38571021834008) true).map Grid.toRows)
private def box17503_0_gram563_right : Option (Grid 11) := box17503_0_gram563_rightRows.map Grid.ofRows
private theorem box17503_0_gram563_right_eq : splitChild? row17503Orientation.signs box17503_0_gram563_run0 0 0 8 10 (-38571021834008) true = box17503_0_gram563_right := by decide +kernel

private theorem box17503_0_gram564_run : box17503_0_gram563_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram563_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram563_left

private def box17503_0_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram563_left 0 0 1 8 (43811726480438) false).map Grid.toRows)
private def box17503_0_gram564_left : Option (Grid 11) := box17503_0_gram564_leftRows.map Grid.ofRows
private theorem box17503_0_gram564_left_eq : splitChild? row17503Orientation.signs box17503_0_gram563_left 0 0 1 8 (43811726480438) false = box17503_0_gram564_left := by decide +kernel

private def box17503_0_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram563_left 0 0 1 8 (43811726480438) true).map Grid.toRows)
private def box17503_0_gram564_right : Option (Grid 11) := box17503_0_gram564_rightRows.map Grid.ofRows
private theorem box17503_0_gram564_right_eq : splitChild? row17503Orientation.signs box17503_0_gram563_left 0 0 1 8 (43811726480438) true = box17503_0_gram564_right := by decide +kernel

private def box17503_0_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram564_left.bind (run row17503Orientation.signs 8 0xa81080a4a084a081a041843140314310403143104381403184a14381))).map Grid.toRows)
private def box17503_0_gram565_run0 : Option (Grid 11) := box17503_0_gram565_run0Rows.map Grid.ofRows
private theorem box17503_0_gram565_run0_eq : (box17503_0_gram564_left.bind (run row17503Orientation.signs 8 0xa81080a4a084a081a041843140314310403143104381403184a14381)) = box17503_0_gram565_run0 := by decide +kernel

private def box17503_0_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram565_run0.bind (run row17503Orientation.signs 6 0xa81080a4a084a081a0418431))).map Grid.toRows)
private def box17503_0_gram565_run8 : Option (Grid 11) := box17503_0_gram565_run8Rows.map Grid.ofRows
private theorem box17503_0_gram565_run8_eq : (box17503_0_gram565_run0.bind (run row17503Orientation.signs 6 0xa81080a4a084a081a0418431)) = box17503_0_gram565_run8 := by decide +kernel

private theorem box17503_0_gram565_run : box17503_0_gram564_left.bind (run row17503Orientation.signs 14 0xa81080a4a084a081a041843140314310403143104381403184a14381) = box17503_0_gram565_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa81080a4a084a081a041843140314310403143104381403184a14381 box17503_0_gram565_run0_eq (box17503_0_gram565_run8_eq)

def box17503_0_gram565 : Tree 11 := .close 14 0xa81080a4a084a081a041843140314310403143104381403184a14381
private theorem box17503_0_gram565_checked : box17503_0_gram565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram564_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram565_run (by decide +kernel)

private def box17503_0_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram564_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_0_gram566_run0 : Option (Grid 11) := box17503_0_gram566_run0Rows.map Grid.ofRows
private theorem box17503_0_gram566_run0_eq : (box17503_0_gram564_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_0_gram566_run0 := by decide +kernel

private theorem box17503_0_gram566_run : box17503_0_gram564_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_0_gram566_run0 :=
  box17503_0_gram566_run0_eq

private def box17503_0_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram566_run0 0 0 1 10 (168634836135957) false).map Grid.toRows)
private def box17503_0_gram566_left : Option (Grid 11) := box17503_0_gram566_leftRows.map Grid.ofRows
private theorem box17503_0_gram566_left_eq : splitChild? row17503Orientation.signs box17503_0_gram566_run0 0 0 1 10 (168634836135957) false = box17503_0_gram566_left := by decide +kernel

private def box17503_0_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram566_run0 0 0 1 10 (168634836135957) true).map Grid.toRows)
private def box17503_0_gram566_right : Option (Grid 11) := box17503_0_gram566_rightRows.map Grid.ofRows
private theorem box17503_0_gram566_right_eq : splitChild? row17503Orientation.signs box17503_0_gram566_run0 0 0 1 10 (168634836135957) true = box17503_0_gram566_right := by decide +kernel

private def box17503_0_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram566_left.bind (run row17503Orientation.signs 8 0x908443818431403184a04310918440314381904184a0431091a440a1a081))).map Grid.toRows)
private def box17503_0_gram567_run0 : Option (Grid 11) := box17503_0_gram567_run0Rows.map Grid.ofRows
private theorem box17503_0_gram567_run0_eq : (box17503_0_gram566_left.bind (run row17503Orientation.signs 8 0x908443818431403184a04310918440314381904184a0431091a440a1a081)) = box17503_0_gram567_run0 := by decide +kernel

private def box17503_0_gram567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram567_run0.bind (run row17503Orientation.signs 7 0x908443818431403184a043109184))).map Grid.toRows)
private def box17503_0_gram567_run8 : Option (Grid 11) := box17503_0_gram567_run8Rows.map Grid.ofRows
private theorem box17503_0_gram567_run8_eq : (box17503_0_gram567_run0.bind (run row17503Orientation.signs 7 0x908443818431403184a043109184)) = box17503_0_gram567_run8 := by decide +kernel

private theorem box17503_0_gram567_run : box17503_0_gram566_left.bind (run row17503Orientation.signs 15 0x908443818431403184a04310918440314381904184a0431091a440a1a081) = box17503_0_gram567_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x908443818431403184a04310918440314381904184a0431091a440a1a081 box17503_0_gram567_run0_eq (box17503_0_gram567_run8_eq)

private def box17503_0_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram567_run8 0 0 8 10 (-64583784694398) false).map Grid.toRows)
private def box17503_0_gram567_left : Option (Grid 11) := box17503_0_gram567_leftRows.map Grid.ofRows
private theorem box17503_0_gram567_left_eq : splitChild? row17503Orientation.signs box17503_0_gram567_run8 0 0 8 10 (-64583784694398) false = box17503_0_gram567_left := by decide +kernel

private def box17503_0_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram567_run8 0 0 8 10 (-64583784694398) true).map Grid.toRows)
private def box17503_0_gram567_right : Option (Grid 11) := box17503_0_gram567_rightRows.map Grid.ofRows
private theorem box17503_0_gram567_right_eq : splitChild? row17503Orientation.signs box17503_0_gram567_run8 0 0 8 10 (-64583784694398) true = box17503_0_gram567_right := by decide +kernel

private def box17503_0_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram567_left.bind (run row17503Orientation.signs 2 0x918484a0))).map Grid.toRows)
private def box17503_0_gram568_run0 : Option (Grid 11) := box17503_0_gram568_run0Rows.map Grid.ofRows
private theorem box17503_0_gram568_run0_eq : (box17503_0_gram567_left.bind (run row17503Orientation.signs 2 0x918484a0)) = box17503_0_gram568_run0 := by decide +kernel

private theorem box17503_0_gram568_run : box17503_0_gram567_left.bind (run row17503Orientation.signs 2 0x918484a0) = box17503_0_gram568_run0 :=
  box17503_0_gram568_run0_eq

private def box17503_0_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram568_run0 0 0 1 8 (68951038566423) false).map Grid.toRows)
private def box17503_0_gram568_left : Option (Grid 11) := box17503_0_gram568_leftRows.map Grid.ofRows
private theorem box17503_0_gram568_left_eq : splitChild? row17503Orientation.signs box17503_0_gram568_run0 0 0 1 8 (68951038566423) false = box17503_0_gram568_left := by decide +kernel

private def box17503_0_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram568_run0 0 0 1 8 (68951038566423) true).map Grid.toRows)
private def box17503_0_gram568_right : Option (Grid 11) := box17503_0_gram568_rightRows.map Grid.ofRows
private theorem box17503_0_gram568_right_eq : splitChild? row17503Orientation.signs box17503_0_gram568_run0 0 0 1 8 (68951038566423) true = box17503_0_gram568_right := by decide +kernel

private def box17503_0_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram568_left.bind (run row17503Orientation.signs 5 0x8041403184a04381a081))).map Grid.toRows)
private def box17503_0_gram569_run0 : Option (Grid 11) := box17503_0_gram569_run0Rows.map Grid.ofRows
private theorem box17503_0_gram569_run0_eq : (box17503_0_gram568_left.bind (run row17503Orientation.signs 5 0x8041403184a04381a081)) = box17503_0_gram569_run0 := by decide +kernel

private theorem box17503_0_gram569_run : box17503_0_gram568_left.bind (run row17503Orientation.signs 5 0x8041403184a04381a081) = box17503_0_gram569_run0 :=
  box17503_0_gram569_run0_eq

def box17503_0_gram569 : Tree 11 := .close 5 0x8041403184a04381a081
private theorem box17503_0_gram569_checked : box17503_0_gram569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram568_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram569_run (by decide +kernel)

private def box17503_0_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram568_right.bind (run row17503Orientation.signs 8 0x9052908192a0a285928591849062605284a082a0a9809580a25050a8a08190818031))).map Grid.toRows)
private def box17503_0_gram570_run0 : Option (Grid 11) := box17503_0_gram570_run0Rows.map Grid.ofRows
private theorem box17503_0_gram570_run0_eq : (box17503_0_gram568_right.bind (run row17503Orientation.signs 8 0x9052908192a0a285928591849062605284a082a0a9809580a25050a8a08190818031)) = box17503_0_gram570_run0 := by decide +kernel

private def box17503_0_gram570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram570_run0.bind (run row17503Orientation.signs 8 0x9052908192a0a285928591849062605284a0))).map Grid.toRows)
private def box17503_0_gram570_run8 : Option (Grid 11) := box17503_0_gram570_run8Rows.map Grid.ofRows
private theorem box17503_0_gram570_run8_eq : (box17503_0_gram570_run0.bind (run row17503Orientation.signs 8 0x9052908192a0a285928591849062605284a0)) = box17503_0_gram570_run8 := by decide +kernel

private def box17503_0_gram570_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram570_run8.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_0_gram570_run16 : Option (Grid 11) := box17503_0_gram570_run16Rows.map Grid.ofRows
private theorem box17503_0_gram570_run16_eq : (box17503_0_gram570_run8.bind (run row17503Orientation.signs 1 0x9052)) = box17503_0_gram570_run16 := by decide +kernel

private theorem box17503_0_gram570_run : box17503_0_gram568_right.bind (run row17503Orientation.signs 17 0x9052908192a0a285928591849062605284a082a0a9809580a25050a8a08190818031) = box17503_0_gram570_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9052908192a0a285928591849062605284a082a0a9809580a25050a8a08190818031 box17503_0_gram570_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9052908192a0a285928591849062605284a0 box17503_0_gram570_run8_eq (box17503_0_gram570_run16_eq))

def box17503_0_gram570 : Tree 11 := .close 17 0x9052908192a0a285928591849062605284a082a0a9809580a25050a8a08190818031
private theorem box17503_0_gram570_checked : box17503_0_gram570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram568_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram570_run (by decide +kernel)

def box17503_0_gram568 : Tree 11 := .split 2 0x918484a0 1 8 (68951038566423) box17503_0_gram569 box17503_0_gram570
private theorem box17503_0_gram568_checked : box17503_0_gram568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram567_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram568_run box17503_0_gram568_left_eq box17503_0_gram568_right_eq box17503_0_gram569_checked box17503_0_gram570_checked

private def box17503_0_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram567_right.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a09580a250a310431050a891a490a49384a9814381a08180418431403184a081a0a9804310))).map Grid.toRows)
private def box17503_0_gram571_run0 : Option (Grid 11) := box17503_0_gram571_run0Rows.map Grid.ofRows
private theorem box17503_0_gram571_run0_eq : (box17503_0_gram567_right.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a09580a250a310431050a891a490a49384a9814381a08180418431403184a081a0a9804310)) = box17503_0_gram571_run0 := by decide +kernel

private def box17503_0_gram571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram571_run0.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a09580a250a310431050a891a490a49384a9814381))).map Grid.toRows)
private def box17503_0_gram571_run8 : Option (Grid 11) := box17503_0_gram571_run8Rows.map Grid.ofRows
private theorem box17503_0_gram571_run8_eq : (box17503_0_gram571_run0.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a09580a250a310431050a891a490a49384a9814381)) = box17503_0_gram571_run8 := by decide +kernel

private def box17503_0_gram571_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram571_run8.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a09580a250))).map Grid.toRows)
private def box17503_0_gram571_run16 : Option (Grid 11) := box17503_0_gram571_run16Rows.map Grid.ofRows
private theorem box17503_0_gram571_run16_eq : (box17503_0_gram571_run8.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a09580a250)) = box17503_0_gram571_run16 := by decide +kernel

private def box17503_0_gram571_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram571_run16.bind (run row17503Orientation.signs 2 0x90849052))).map Grid.toRows)
private def box17503_0_gram571_run24 : Option (Grid 11) := box17503_0_gram571_run24Rows.map Grid.ofRows
private theorem box17503_0_gram571_run24_eq : (box17503_0_gram571_run16.bind (run row17503Orientation.signs 2 0x90849052)) = box17503_0_gram571_run24 := by decide +kernel

private theorem box17503_0_gram571_run : box17503_0_gram567_right.bind (run row17503Orientation.signs 26 0x90849052804184319231403184a032a09580a250a310431050a891a490a49384a9814381a08180418431403184a081a0a9804310) = box17503_0_gram571_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x90849052804184319231403184a032a09580a250a310431050a891a490a49384a9814381a08180418431403184a081a0a9804310 box17503_0_gram571_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x90849052804184319231403184a032a09580a250a310431050a891a490a49384a9814381 box17503_0_gram571_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x90849052804184319231403184a032a09580a250 box17503_0_gram571_run16_eq (box17503_0_gram571_run24_eq)))

def box17503_0_gram571 : Tree 11 := .close 26 0x90849052804184319231403184a032a09580a250a310431050a891a490a49384a9814381a08180418431403184a081a0a9804310
private theorem box17503_0_gram571_checked : box17503_0_gram571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram567_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram571_run (by decide +kernel)

def box17503_0_gram567 : Tree 11 := .split 15 0x908443818431403184a04310918440314381904184a0431091a440a1a081 8 10 (-64583784694398) box17503_0_gram568 box17503_0_gram571
private theorem box17503_0_gram567_checked : box17503_0_gram567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram566_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram567_run box17503_0_gram567_left_eq box17503_0_gram567_right_eq box17503_0_gram568_checked box17503_0_gram571_checked

private def box17503_0_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram566_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_0_gram572_run0 : Option (Grid 11) := box17503_0_gram572_run0Rows.map Grid.ofRows
private theorem box17503_0_gram572_run0_eq : (box17503_0_gram566_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_0_gram572_run0 := by decide +kernel

private theorem box17503_0_gram572_run : box17503_0_gram566_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_0_gram572_run0 :=
  box17503_0_gram572_run0_eq

private def box17503_0_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram572_run0 0 0 8 10 (-64583784694398) false).map Grid.toRows)
private def box17503_0_gram572_left : Option (Grid 11) := box17503_0_gram572_leftRows.map Grid.ofRows
private theorem box17503_0_gram572_left_eq : splitChild? row17503Orientation.signs box17503_0_gram572_run0 0 0 8 10 (-64583784694398) false = box17503_0_gram572_left := by decide +kernel

private def box17503_0_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram572_run0 0 0 8 10 (-64583784694398) true).map Grid.toRows)
private def box17503_0_gram572_right : Option (Grid 11) := box17503_0_gram572_rightRows.map Grid.ofRows
private theorem box17503_0_gram572_right_eq : splitChild? row17503Orientation.signs box17503_0_gram572_run0 0 0 8 10 (-64583784694398) true = box17503_0_gram572_right := by decide +kernel

private theorem box17503_0_gram573_run : box17503_0_gram572_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram572_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram572_left

private def box17503_0_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram572_left 0 0 1 8 (68951038566423) false).map Grid.toRows)
private def box17503_0_gram573_left : Option (Grid 11) := box17503_0_gram573_leftRows.map Grid.ofRows
private theorem box17503_0_gram573_left_eq : splitChild? row17503Orientation.signs box17503_0_gram572_left 0 0 1 8 (68951038566423) false = box17503_0_gram573_left := by decide +kernel

private def box17503_0_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram572_left 0 0 1 8 (68951038566423) true).map Grid.toRows)
private def box17503_0_gram573_right : Option (Grid 11) := box17503_0_gram573_rightRows.map Grid.ofRows
private theorem box17503_0_gram573_right_eq : splitChild? row17503Orientation.signs box17503_0_gram572_left 0 0 1 8 (68951038566423) true = box17503_0_gram573_right := by decide +kernel

private def box17503_0_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram573_left.bind (run row17503Orientation.signs 8 0xa2102198a2859285918495439381438184a054a082a0a250431053a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_0_gram574_run0 : Option (Grid 11) := box17503_0_gram574_run0Rows.map Grid.ofRows
private theorem box17503_0_gram574_run0_eq : (box17503_0_gram573_left.bind (run row17503Orientation.signs 8 0xa2102198a2859285918495439381438184a054a082a0a250431053a850a8918484a140a1a381a0818031)) = box17503_0_gram574_run0 := by decide +kernel

private def box17503_0_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram574_run0.bind (run row17503Orientation.signs 8 0xa2102198a2859285918495439381438184a054a082a0a2504310))).map Grid.toRows)
private def box17503_0_gram574_run8 : Option (Grid 11) := box17503_0_gram574_run8Rows.map Grid.ofRows
private theorem box17503_0_gram574_run8_eq : (box17503_0_gram574_run0.bind (run row17503Orientation.signs 8 0xa2102198a2859285918495439381438184a054a082a0a2504310)) = box17503_0_gram574_run8 := by decide +kernel

private def box17503_0_gram574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram574_run8.bind (run row17503Orientation.signs 5 0xa2102198a28592859184))).map Grid.toRows)
private def box17503_0_gram574_run16 : Option (Grid 11) := box17503_0_gram574_run16Rows.map Grid.ofRows
private theorem box17503_0_gram574_run16_eq : (box17503_0_gram574_run8.bind (run row17503Orientation.signs 5 0xa2102198a28592859184)) = box17503_0_gram574_run16 := by decide +kernel

private theorem box17503_0_gram574_run : box17503_0_gram573_left.bind (run row17503Orientation.signs 21 0xa2102198a2859285918495439381438184a054a082a0a250431053a850a8918484a140a1a381a0818031) = box17503_0_gram574_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa2102198a2859285918495439381438184a054a082a0a250431053a850a8918484a140a1a381a0818031 box17503_0_gram574_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa2102198a2859285918495439381438184a054a082a0a2504310 box17503_0_gram574_run8_eq (box17503_0_gram574_run16_eq))

def box17503_0_gram574 : Tree 11 := .close 21 0xa2102198a2859285918495439381438184a054a082a0a250431053a850a8918484a140a1a381a0818031
private theorem box17503_0_gram574_checked : box17503_0_gram574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram573_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram574_run (by decide +kernel)

private def box17503_0_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram573_right.bind (run row17503Orientation.signs 8 0x932191803210219892a491a490529381a94142a09180a92042969285906292a1403121a0a980958064204310a28591849081904184a082a042a0a2859184906260524381408184a082a0a25050a840a1a0818031))).map Grid.toRows)
private def box17503_0_gram575_run0 : Option (Grid 11) := box17503_0_gram575_run0Rows.map Grid.ofRows
private theorem box17503_0_gram575_run0_eq : (box17503_0_gram573_right.bind (run row17503Orientation.signs 8 0x932191803210219892a491a490529381a94142a09180a92042969285906292a1403121a0a980958064204310a28591849081904184a082a042a0a2859184906260524381408184a082a0a25050a840a1a0818031)) = box17503_0_gram575_run0 := by decide +kernel

private def box17503_0_gram575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram575_run0.bind (run row17503Orientation.signs 8 0x932191803210219892a491a490529381a94142a09180a92042969285906292a1403121a0a980958064204310a28591849081904184a082a042a0a2859184906260524381))).map Grid.toRows)
private def box17503_0_gram575_run8 : Option (Grid 11) := box17503_0_gram575_run8Rows.map Grid.ofRows
private theorem box17503_0_gram575_run8_eq : (box17503_0_gram575_run0.bind (run row17503Orientation.signs 8 0x932191803210219892a491a490529381a94142a09180a92042969285906292a1403121a0a980958064204310a28591849081904184a082a042a0a2859184906260524381)) = box17503_0_gram575_run8 := by decide +kernel

private def box17503_0_gram575_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram575_run8.bind (run row17503Orientation.signs 8 0x932191803210219892a491a490529381a94142a09180a92042969285906292a1403121a0a980958064204310a285918490819041))).map Grid.toRows)
private def box17503_0_gram575_run16 : Option (Grid 11) := box17503_0_gram575_run16Rows.map Grid.ofRows
private theorem box17503_0_gram575_run16_eq : (box17503_0_gram575_run8.bind (run row17503Orientation.signs 8 0x932191803210219892a491a490529381a94142a09180a92042969285906292a1403121a0a980958064204310a285918490819041)) = box17503_0_gram575_run16 := by decide +kernel

private def box17503_0_gram575_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram575_run16.bind (run row17503Orientation.signs 8 0x932191803210219892a491a490529381a94142a09180a92042969285906292a1403121a0))).map Grid.toRows)
private def box17503_0_gram575_run24 : Option (Grid 11) := box17503_0_gram575_run24Rows.map Grid.ofRows
private theorem box17503_0_gram575_run24_eq : (box17503_0_gram575_run16.bind (run row17503Orientation.signs 8 0x932191803210219892a491a490529381a94142a09180a92042969285906292a1403121a0)) = box17503_0_gram575_run24 := by decide +kernel

private def box17503_0_gram575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram575_run24.bind (run row17503Orientation.signs 8 0x932191803210219892a491a490529381a94142a0))).map Grid.toRows)
private def box17503_0_gram575_run32 : Option (Grid 11) := box17503_0_gram575_run32Rows.map Grid.ofRows
private theorem box17503_0_gram575_run32_eq : (box17503_0_gram575_run24.bind (run row17503Orientation.signs 8 0x932191803210219892a491a490529381a94142a0)) = box17503_0_gram575_run32 := by decide +kernel

private def box17503_0_gram575_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram575_run32.bind (run row17503Orientation.signs 2 0x93219180))).map Grid.toRows)
private def box17503_0_gram575_run40 : Option (Grid 11) := box17503_0_gram575_run40Rows.map Grid.ofRows
private theorem box17503_0_gram575_run40_eq : (box17503_0_gram575_run32.bind (run row17503Orientation.signs 2 0x93219180)) = box17503_0_gram575_run40 := by decide +kernel

private theorem box17503_0_gram575_run : box17503_0_gram573_right.bind (run row17503Orientation.signs 42 0x932191803210219892a491a490529381a94142a09180a92042969285906292a1403121a0a980958064204310a28591849081904184a082a042a0a2859184906260524381408184a082a0a25050a840a1a0818031) = box17503_0_gram575_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x932191803210219892a491a490529381a94142a09180a92042969285906292a1403121a0a980958064204310a28591849081904184a082a042a0a2859184906260524381408184a082a0a25050a840a1a0818031 box17503_0_gram575_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x932191803210219892a491a490529381a94142a09180a92042969285906292a1403121a0a980958064204310a28591849081904184a082a042a0a2859184906260524381 box17503_0_gram575_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x932191803210219892a491a490529381a94142a09180a92042969285906292a1403121a0a980958064204310a285918490819041 box17503_0_gram575_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x932191803210219892a491a490529381a94142a09180a92042969285906292a1403121a0 box17503_0_gram575_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x932191803210219892a491a490529381a94142a0 box17503_0_gram575_run32_eq (box17503_0_gram575_run40_eq)))))

def box17503_0_gram575 : Tree 11 := .close 42 0x932191803210219892a491a490529381a94142a09180a92042969285906292a1403121a0a980958064204310a28591849081904184a082a042a0a2859184906260524381408184a082a0a25050a840a1a0818031
private theorem box17503_0_gram575_checked : box17503_0_gram575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram573_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram575_run (by decide +kernel)

def box17503_0_gram573 : Tree 11 := .split 0 0x0 1 8 (68951038566423) box17503_0_gram574 box17503_0_gram575
private theorem box17503_0_gram573_checked : box17503_0_gram573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram572_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram573_run box17503_0_gram573_left_eq box17503_0_gram573_right_eq box17503_0_gram574_checked box17503_0_gram575_checked

private def box17503_0_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram572_right.bind (run row17503Orientation.signs 8 0xa042403142a04298a28592859543938182a053a8a28591844381843184a054a082a0a310431050a840a1a081))).map Grid.toRows)
private def box17503_0_gram576_run0 : Option (Grid 11) := box17503_0_gram576_run0Rows.map Grid.ofRows
private theorem box17503_0_gram576_run0_eq : (box17503_0_gram572_right.bind (run row17503Orientation.signs 8 0xa042403142a04298a28592859543938182a053a8a28591844381843184a054a082a0a310431050a840a1a081)) = box17503_0_gram576_run0 := by decide +kernel

private def box17503_0_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram576_run0.bind (run row17503Orientation.signs 8 0xa042403142a04298a28592859543938182a053a8a285918443818431))).map Grid.toRows)
private def box17503_0_gram576_run8 : Option (Grid 11) := box17503_0_gram576_run8Rows.map Grid.ofRows
private theorem box17503_0_gram576_run8_eq : (box17503_0_gram576_run0.bind (run row17503Orientation.signs 8 0xa042403142a04298a28592859543938182a053a8a285918443818431)) = box17503_0_gram576_run8 := by decide +kernel

private def box17503_0_gram576_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram576_run8.bind (run row17503Orientation.signs 6 0xa042403142a04298a2859285))).map Grid.toRows)
private def box17503_0_gram576_run16 : Option (Grid 11) := box17503_0_gram576_run16Rows.map Grid.ofRows
private theorem box17503_0_gram576_run16_eq : (box17503_0_gram576_run8.bind (run row17503Orientation.signs 6 0xa042403142a04298a2859285)) = box17503_0_gram576_run16 := by decide +kernel

private theorem box17503_0_gram576_run : box17503_0_gram572_right.bind (run row17503Orientation.signs 22 0xa042403142a04298a28592859543938182a053a8a28591844381843184a054a082a0a310431050a840a1a081) = box17503_0_gram576_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa042403142a04298a28592859543938182a053a8a28591844381843184a054a082a0a310431050a840a1a081 box17503_0_gram576_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa042403142a04298a28592859543938182a053a8a285918443818431 box17503_0_gram576_run8_eq (box17503_0_gram576_run16_eq))

def box17503_0_gram576 : Tree 11 := .close 22 0xa042403142a04298a28592859543938182a053a8a28591844381843184a054a082a0a310431050a840a1a081
private theorem box17503_0_gram576_checked : box17503_0_gram576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram572_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram576_run (by decide +kernel)

def box17503_0_gram572 : Tree 11 := .split 1 0xa041 8 10 (-64583784694398) box17503_0_gram573 box17503_0_gram576
private theorem box17503_0_gram572_checked : box17503_0_gram572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram566_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram572_run box17503_0_gram572_left_eq box17503_0_gram572_right_eq box17503_0_gram573_checked box17503_0_gram576_checked

def box17503_0_gram566 : Tree 11 := .split 1 0x8031 1 10 (168634836135957) box17503_0_gram567 box17503_0_gram572
private theorem box17503_0_gram566_checked : box17503_0_gram566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram564_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram566_run box17503_0_gram566_left_eq box17503_0_gram566_right_eq box17503_0_gram567_checked box17503_0_gram572_checked

def box17503_0_gram564 : Tree 11 := .split 0 0x0 1 8 (43811726480438) box17503_0_gram565 box17503_0_gram566
private theorem box17503_0_gram564_checked : box17503_0_gram564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram563_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram564_run box17503_0_gram564_left_eq box17503_0_gram564_right_eq box17503_0_gram565_checked box17503_0_gram566_checked

private theorem box17503_0_gram577_run : box17503_0_gram563_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram563_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram563_right

private def box17503_0_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram563_right 0 0 1 8 (43811726480438) false).map Grid.toRows)
private def box17503_0_gram577_left : Option (Grid 11) := box17503_0_gram577_leftRows.map Grid.ofRows
private theorem box17503_0_gram577_left_eq : splitChild? row17503Orientation.signs box17503_0_gram563_right 0 0 1 8 (43811726480438) false = box17503_0_gram577_left := by decide +kernel

private def box17503_0_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram563_right 0 0 1 8 (43811726480438) true).map Grid.toRows)
private def box17503_0_gram577_right : Option (Grid 11) := box17503_0_gram577_rightRows.map Grid.ofRows
private theorem box17503_0_gram577_right_eq : splitChild? row17503Orientation.signs box17503_0_gram563_right 0 0 1 8 (43811726480438) true = box17503_0_gram577_right := by decide +kernel

private def box17503_0_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram577_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081))).map Grid.toRows)
private def box17503_0_gram578_run0 : Option (Grid 11) := box17503_0_gram578_run0Rows.map Grid.ofRows
private theorem box17503_0_gram578_run0_eq : (box17503_0_gram577_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081)) = box17503_0_gram578_run0 := by decide +kernel

private theorem box17503_0_gram578_run : box17503_0_gram577_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081) = box17503_0_gram578_run0 :=
  box17503_0_gram578_run0_eq

def box17503_0_gram578 : Tree 11 := .close 4 0xa180a14040a1a081
private theorem box17503_0_gram578_checked : box17503_0_gram578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram577_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram578_run (by decide +kernel)

private def box17503_0_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram577_right.bind (run row17503Orientation.signs 8 0x8041403184a043104381a0418041403184a0a180431043814081a04184a0a18040a1a0818031))).map Grid.toRows)
private def box17503_0_gram579_run0 : Option (Grid 11) := box17503_0_gram579_run0Rows.map Grid.ofRows
private theorem box17503_0_gram579_run0_eq : (box17503_0_gram577_right.bind (run row17503Orientation.signs 8 0x8041403184a043104381a0418041403184a0a180431043814081a04184a0a18040a1a0818031)) = box17503_0_gram579_run0 := by decide +kernel

private def box17503_0_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram579_run0.bind (run row17503Orientation.signs 8 0x8041403184a043104381a0418041403184a0a1804310))).map Grid.toRows)
private def box17503_0_gram579_run8 : Option (Grid 11) := box17503_0_gram579_run8Rows.map Grid.ofRows
private theorem box17503_0_gram579_run8_eq : (box17503_0_gram579_run0.bind (run row17503Orientation.signs 8 0x8041403184a043104381a0418041403184a0a1804310)) = box17503_0_gram579_run8 := by decide +kernel

private def box17503_0_gram579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram579_run8.bind (run row17503Orientation.signs 3 0x8041403184a0))).map Grid.toRows)
private def box17503_0_gram579_run16 : Option (Grid 11) := box17503_0_gram579_run16Rows.map Grid.ofRows
private theorem box17503_0_gram579_run16_eq : (box17503_0_gram579_run8.bind (run row17503Orientation.signs 3 0x8041403184a0)) = box17503_0_gram579_run16 := by decide +kernel

private theorem box17503_0_gram579_run : box17503_0_gram577_right.bind (run row17503Orientation.signs 19 0x8041403184a043104381a0418041403184a0a180431043814081a04184a0a18040a1a0818031) = box17503_0_gram579_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8041403184a043104381a0418041403184a0a180431043814081a04184a0a18040a1a0818031 box17503_0_gram579_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8041403184a043104381a0418041403184a0a1804310 box17503_0_gram579_run8_eq (box17503_0_gram579_run16_eq))

def box17503_0_gram579 : Tree 11 := .close 19 0x8041403184a043104381a0418041403184a0a180431043814081a04184a0a18040a1a0818031
private theorem box17503_0_gram579_checked : box17503_0_gram579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram577_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram579_run (by decide +kernel)

def box17503_0_gram577 : Tree 11 := .split 0 0x0 1 8 (43811726480438) box17503_0_gram578 box17503_0_gram579
private theorem box17503_0_gram577_checked : box17503_0_gram577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram563_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram577_run box17503_0_gram577_left_eq box17503_0_gram577_right_eq box17503_0_gram578_checked box17503_0_gram579_checked

def box17503_0_gram563 : Tree 11 := .split 1 0xa041 8 10 (-38571021834008) box17503_0_gram564 box17503_0_gram577
private theorem box17503_0_gram563_checked : box17503_0_gram563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram553_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram563_run box17503_0_gram563_left_eq box17503_0_gram563_right_eq box17503_0_gram564_checked box17503_0_gram577_checked

def box17503_0_gram553 : Tree 11 := .split 1 0x8731 1 10 (142622073275567) box17503_0_gram554 box17503_0_gram563
theorem box17503_0_gram553_checked : box17503_0_gram553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram552_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram553_run box17503_0_gram553_left_eq box17503_0_gram553_right_eq box17503_0_gram554_checked box17503_0_gram563_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
