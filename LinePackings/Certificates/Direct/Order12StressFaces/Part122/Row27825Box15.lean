module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27825 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27825_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27825Pattern row27825Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27825_15_start : Option (Grid 12) := box27825_15_startRows.map Grid.ofRows
private theorem box27825_15_start_eq : (some (angleStart row27825Pattern row27825Cuts (209329421742506, 209698857649439))) = box27825_15_start := by decide +kernel

private def box27825_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_start.bind (run row27825Orientation.signs 6 0x215032105021215070528271))).map Grid.toRows)
private def box27825_15_gram0_run0 : Option (Grid 12) := box27825_15_gram0_run0Rows.map Grid.ofRows
private theorem box27825_15_gram0_run0_eq : (box27825_15_start.bind (run row27825Orientation.signs 6 0x215032105021215070528271)) = box27825_15_gram0_run0 := by decide +kernel

private theorem box27825_15_gram0_run : box27825_15_start.bind (run row27825Orientation.signs 6 0x215032105021215070528271) = box27825_15_gram0_run0 :=
  box27825_15_gram0_run0_eq

private def box27825_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram0_run0 0 0 0 8 (121726370613165) false).map Grid.toRows)
private def box27825_15_gram0_left : Option (Grid 12) := box27825_15_gram0_leftRows.map Grid.ofRows
private theorem box27825_15_gram0_left_eq : splitChild? row27825Orientation.signs box27825_15_gram0_run0 0 0 0 8 (121726370613165) false = box27825_15_gram0_left := by decide +kernel

private def box27825_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram0_run0 0 0 0 8 (121726370613165) true).map Grid.toRows)
private def box27825_15_gram0_right : Option (Grid 12) := box27825_15_gram0_rightRows.map Grid.ofRows
private theorem box27825_15_gram0_right_eq : splitChild? row27825Orientation.signs box27825_15_gram0_run0 0 0 0 8 (121726370613165) true = box27825_15_gram0_right := by decide +kernel

private theorem box27825_15_gram1_run : box27825_15_gram0_left.bind (run row27825Orientation.signs 0 0x0) = box27825_15_gram0_left :=
  run_from_zero row27825Orientation.signs 0 box27825_15_gram0_left

private def box27825_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram0_left 0 0 0 7 (113967486704656) false).map Grid.toRows)
private def box27825_15_gram1_left : Option (Grid 12) := box27825_15_gram1_leftRows.map Grid.ofRows
private theorem box27825_15_gram1_left_eq : splitChild? row27825Orientation.signs box27825_15_gram0_left 0 0 0 7 (113967486704656) false = box27825_15_gram1_left := by decide +kernel

private def box27825_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram0_left 0 0 0 7 (113967486704656) true).map Grid.toRows)
private def box27825_15_gram1_right : Option (Grid 12) := box27825_15_gram1_rightRows.map Grid.ofRows
private theorem box27825_15_gram1_right_eq : splitChild? row27825Orientation.signs box27825_15_gram0_left 0 0 0 7 (113967486704656) true = box27825_15_gram1_right := by decide +kernel

private theorem box27825_15_gram2_run : box27825_15_gram1_left.bind (run row27825Orientation.signs 0 0x0) = box27825_15_gram1_left :=
  run_from_zero row27825Orientation.signs 0 box27825_15_gram1_left

private def box27825_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram1_left 0 0 0 8 (77740127095028) false).map Grid.toRows)
private def box27825_15_gram2_left : Option (Grid 12) := box27825_15_gram2_leftRows.map Grid.ofRows
private theorem box27825_15_gram2_left_eq : splitChild? row27825Orientation.signs box27825_15_gram1_left 0 0 0 8 (77740127095028) false = box27825_15_gram2_left := by decide +kernel

private def box27825_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram1_left 0 0 0 8 (77740127095028) true).map Grid.toRows)
private def box27825_15_gram2_right : Option (Grid 12) := box27825_15_gram2_rightRows.map Grid.ofRows
private theorem box27825_15_gram2_right_eq : splitChild? row27825Orientation.signs box27825_15_gram1_left 0 0 0 8 (77740127095028) true = box27825_15_gram2_right := by decide +kernel

private def box27825_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram2_left.bind (run row27825Orientation.signs 8 0xa82121303210a1848490328021808230))).map Grid.toRows)
private def box27825_15_gram3_run0 : Option (Grid 12) := box27825_15_gram3_run0Rows.map Grid.ofRows
private theorem box27825_15_gram3_run0_eq : (box27825_15_gram2_left.bind (run row27825Orientation.signs 8 0xa82121303210a1848490328021808230)) = box27825_15_gram3_run0 := by decide +kernel

private theorem box27825_15_gram3_run : box27825_15_gram2_left.bind (run row27825Orientation.signs 8 0xa82121303210a1848490328021808230) = box27825_15_gram3_run0 :=
  box27825_15_gram3_run0_eq

def box27825_15_gram3 : Tree 12 := .close 8 0xa82121303210a1848490328021808230
private theorem box27825_15_gram3_checked : box27825_15_gram3.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27825_15_gram3_run (by decide +kernel)

private def box27825_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram2_right.bind (run row27825Orientation.signs 5 0x2180a081a041a1848130))).map Grid.toRows)
private def box27825_15_gram4_run0 : Option (Grid 12) := box27825_15_gram4_run0Rows.map Grid.ofRows
private theorem box27825_15_gram4_run0_eq : (box27825_15_gram2_right.bind (run row27825Orientation.signs 5 0x2180a081a041a1848130)) = box27825_15_gram4_run0 := by decide +kernel

private theorem box27825_15_gram4_run : box27825_15_gram2_right.bind (run row27825Orientation.signs 5 0x2180a081a041a1848130) = box27825_15_gram4_run0 :=
  box27825_15_gram4_run0_eq

private def box27825_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram4_run0 0 0 0 7 (71921929329129) false).map Grid.toRows)
private def box27825_15_gram4_left : Option (Grid 12) := box27825_15_gram4_leftRows.map Grid.ofRows
private theorem box27825_15_gram4_left_eq : splitChild? row27825Orientation.signs box27825_15_gram4_run0 0 0 0 7 (71921929329129) false = box27825_15_gram4_left := by decide +kernel

private def box27825_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram4_run0 0 0 0 7 (71921929329129) true).map Grid.toRows)
private def box27825_15_gram4_right : Option (Grid 12) := box27825_15_gram4_rightRows.map Grid.ofRows
private theorem box27825_15_gram4_right_eq : splitChild? row27825Orientation.signs box27825_15_gram4_run0 0 0 0 7 (71921929329129) true = box27825_15_gram4_right := by decide +kernel

private def box27825_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram4_left.bind (run row27825Orientation.signs 20 0x321021a8a18481a282a1a281a821a18082302130321082a121303210a072a2812180327082303210))).map Grid.toRows)
private def box27825_15_gram5_run0 : Option (Grid 12) := box27825_15_gram5_run0Rows.map Grid.ofRows
private theorem box27825_15_gram5_run0_eq : (box27825_15_gram4_left.bind (run row27825Orientation.signs 20 0x321021a8a18481a282a1a281a821a18082302130321082a121303210a072a2812180327082303210)) = box27825_15_gram5_run0 := by decide +kernel

private theorem box27825_15_gram5_run : box27825_15_gram4_left.bind (run row27825Orientation.signs 20 0x321021a8a18481a282a1a281a821a18082302130321082a121303210a072a2812180327082303210) = box27825_15_gram5_run0 :=
  box27825_15_gram5_run0_eq

def box27825_15_gram5 : Tree 12 := .close 20 0x321021a8a18481a282a1a281a821a18082302130321082a121303210a072a2812180327082303210
private theorem box27825_15_gram5_checked : box27825_15_gram5.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box27825_15_gram5_run (by decide +kernel)

private def box27825_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram4_right.bind (run row27825Orientation.signs 2 0xa072a281))).map Grid.toRows)
private def box27825_15_gram6_run0 : Option (Grid 12) := box27825_15_gram6_run0Rows.map Grid.ofRows
private theorem box27825_15_gram6_run0_eq : (box27825_15_gram4_right.bind (run row27825Orientation.signs 2 0xa072a281)) = box27825_15_gram6_run0 := by decide +kernel

private theorem box27825_15_gram6_run : box27825_15_gram4_right.bind (run row27825Orientation.signs 2 0xa072a281) = box27825_15_gram6_run0 :=
  box27825_15_gram6_run0_eq

def box27825_15_gram6 : Tree 12 := .close 2 0xa072a281
private theorem box27825_15_gram6_checked : box27825_15_gram6.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box27825_15_gram6_run (by decide +kernel)

def box27825_15_gram4 : Tree 12 := .split 5 0x2180a081a041a1848130 0 7 (71921929329129) box27825_15_gram5 box27825_15_gram6
private theorem box27825_15_gram4_checked : box27825_15_gram4.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27825_15_gram4_run box27825_15_gram4_left_eq box27825_15_gram4_right_eq box27825_15_gram5_checked box27825_15_gram6_checked

def box27825_15_gram2 : Tree 12 := .split 0 0x0 0 8 (77740127095028) box27825_15_gram3 box27825_15_gram4
private theorem box27825_15_gram2_checked : box27825_15_gram2.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27825_15_gram2_run box27825_15_gram2_left_eq box27825_15_gram2_right_eq box27825_15_gram3_checked box27825_15_gram4_checked

private def box27825_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram1_right.bind (run row27825Orientation.signs 3 0x9180a0878071))).map Grid.toRows)
private def box27825_15_gram7_run0 : Option (Grid 12) := box27825_15_gram7_run0Rows.map Grid.ofRows
private theorem box27825_15_gram7_run0_eq : (box27825_15_gram1_right.bind (run row27825Orientation.signs 3 0x9180a0878071)) = box27825_15_gram7_run0 := by decide +kernel

private theorem box27825_15_gram7_run : box27825_15_gram1_right.bind (run row27825Orientation.signs 3 0x9180a0878071) = box27825_15_gram7_run0 :=
  box27825_15_gram7_run0_eq

private def box27825_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram7_run0 0 0 0 7 (156013044080183) false).map Grid.toRows)
private def box27825_15_gram7_left : Option (Grid 12) := box27825_15_gram7_leftRows.map Grid.ofRows
private theorem box27825_15_gram7_left_eq : splitChild? row27825Orientation.signs box27825_15_gram7_run0 0 0 0 7 (156013044080183) false = box27825_15_gram7_left := by decide +kernel

private def box27825_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram7_run0 0 0 0 7 (156013044080183) true).map Grid.toRows)
private def box27825_15_gram7_right : Option (Grid 12) := box27825_15_gram7_rightRows.map Grid.ofRows
private theorem box27825_15_gram7_right_eq : splitChild? row27825Orientation.signs box27825_15_gram7_run0 0 0 0 7 (156013044080183) true = box27825_15_gram7_right := by decide +kernel

private def box27825_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram7_left.bind (run row27825Orientation.signs 3 0xa072a2878270))).map Grid.toRows)
private def box27825_15_gram8_run0 : Option (Grid 12) := box27825_15_gram8_run0Rows.map Grid.ofRows
private theorem box27825_15_gram8_run0_eq : (box27825_15_gram7_left.bind (run row27825Orientation.signs 3 0xa072a2878270)) = box27825_15_gram8_run0 := by decide +kernel

private theorem box27825_15_gram8_run : box27825_15_gram7_left.bind (run row27825Orientation.signs 3 0xa072a2878270) = box27825_15_gram8_run0 :=
  box27825_15_gram8_run0_eq

private def box27825_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram8_run0 0 0 0 8 (82537484284582) false).map Grid.toRows)
private def box27825_15_gram8_left : Option (Grid 12) := box27825_15_gram8_leftRows.map Grid.ofRows
private theorem box27825_15_gram8_left_eq : splitChild? row27825Orientation.signs box27825_15_gram8_run0 0 0 0 8 (82537484284582) false = box27825_15_gram8_left := by decide +kernel

private def box27825_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram8_run0 0 0 0 8 (82537484284582) true).map Grid.toRows)
private def box27825_15_gram8_right : Option (Grid 12) := box27825_15_gram8_rightRows.map Grid.ofRows
private theorem box27825_15_gram8_right_eq : splitChild? row27825Orientation.signs box27825_15_gram8_run0 0 0 0 8 (82537484284582) true = box27825_15_gram8_right := by decide +kernel

private def box27825_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram8_left.bind (run row27825Orientation.signs 5 0xa084a082408184908270))).map Grid.toRows)
private def box27825_15_gram9_run0 : Option (Grid 12) := box27825_15_gram9_run0Rows.map Grid.ofRows
private theorem box27825_15_gram9_run0_eq : (box27825_15_gram8_left.bind (run row27825Orientation.signs 5 0xa084a082408184908270)) = box27825_15_gram9_run0 := by decide +kernel

private theorem box27825_15_gram9_run : box27825_15_gram8_left.bind (run row27825Orientation.signs 5 0xa084a082408184908270) = box27825_15_gram9_run0 :=
  box27825_15_gram9_run0_eq

def box27825_15_gram9 : Tree 12 := .close 5 0xa084a082408184908270
private theorem box27825_15_gram9_checked : box27825_15_gram9.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box27825_15_gram9_run (by decide +kernel)

private def box27825_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram8_right.bind (run row27825Orientation.signs 4 0xa810a184a1808130))).map Grid.toRows)
private def box27825_15_gram10_run0 : Option (Grid 12) := box27825_15_gram10_run0Rows.map Grid.ofRows
private theorem box27825_15_gram10_run0_eq : (box27825_15_gram8_right.bind (run row27825Orientation.signs 4 0xa810a184a1808130)) = box27825_15_gram10_run0 := by decide +kernel

private theorem box27825_15_gram10_run : box27825_15_gram8_right.bind (run row27825Orientation.signs 4 0xa810a184a1808130) = box27825_15_gram10_run0 :=
  box27825_15_gram10_run0_eq

def box27825_15_gram10 : Tree 12 := .close 4 0xa810a184a1808130
private theorem box27825_15_gram10_checked : box27825_15_gram10.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box27825_15_gram10_run (by decide +kernel)

def box27825_15_gram8 : Tree 12 := .split 3 0xa072a2878270 0 8 (82537484284582) box27825_15_gram9 box27825_15_gram10
private theorem box27825_15_gram8_checked : box27825_15_gram8.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box27825_15_gram8_run box27825_15_gram8_left_eq box27825_15_gram8_right_eq box27825_15_gram9_checked box27825_15_gram10_checked

private def box27825_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram7_right.bind (run row27825Orientation.signs 6 0x951050879083708180718170))).map Grid.toRows)
private def box27825_15_gram11_run0 : Option (Grid 12) := box27825_15_gram11_run0Rows.map Grid.ofRows
private theorem box27825_15_gram11_run0_eq : (box27825_15_gram7_right.bind (run row27825Orientation.signs 6 0x951050879083708180718170)) = box27825_15_gram11_run0 := by decide +kernel

private theorem box27825_15_gram11_run : box27825_15_gram7_right.bind (run row27825Orientation.signs 6 0x951050879083708180718170) = box27825_15_gram11_run0 :=
  box27825_15_gram11_run0_eq

def box27825_15_gram11 : Tree 12 := .close 6 0x951050879083708180718170
private theorem box27825_15_gram11_checked : box27825_15_gram11.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box27825_15_gram11_run (by decide +kernel)

def box27825_15_gram7 : Tree 12 := .split 3 0x9180a0878071 0 7 (156013044080183) box27825_15_gram8 box27825_15_gram11
private theorem box27825_15_gram7_checked : box27825_15_gram7.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27825_15_gram7_run box27825_15_gram7_left_eq box27825_15_gram7_right_eq box27825_15_gram8_checked box27825_15_gram11_checked

def box27825_15_gram1 : Tree 12 := .split 0 0x0 0 7 (113967486704656) box27825_15_gram2 box27825_15_gram7
private theorem box27825_15_gram1_checked : box27825_15_gram1.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27825_15_gram1_run box27825_15_gram1_left_eq box27825_15_gram1_right_eq box27825_15_gram2_checked box27825_15_gram7_checked

private theorem box27825_15_gram12_run : box27825_15_gram0_right.bind (run row27825Orientation.signs 0 0x0) = box27825_15_gram0_right :=
  run_from_zero row27825Orientation.signs 0 box27825_15_gram0_right

private def box27825_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram0_right 0 0 0 7 (113967486704656) false).map Grid.toRows)
private def box27825_15_gram12_left : Option (Grid 12) := box27825_15_gram12_leftRows.map Grid.ofRows
private theorem box27825_15_gram12_left_eq : splitChild? row27825Orientation.signs box27825_15_gram0_right 0 0 0 7 (113967486704656) false = box27825_15_gram12_left := by decide +kernel

private def box27825_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram0_right 0 0 0 7 (113967486704656) true).map Grid.toRows)
private def box27825_15_gram12_right : Option (Grid 12) := box27825_15_gram12_rightRows.map Grid.ofRows
private theorem box27825_15_gram12_right_eq : splitChild? row27825Orientation.signs box27825_15_gram0_right 0 0 0 7 (113967486704656) true = box27825_15_gram12_right := by decide +kernel

private def box27825_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram12_left.bind (run row27825Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27825_15_gram13_run0 : Option (Grid 12) := box27825_15_gram13_run0Rows.map Grid.ofRows
private theorem box27825_15_gram13_run0_eq : (box27825_15_gram12_left.bind (run row27825Orientation.signs 1 0xa072)) = box27825_15_gram13_run0 := by decide +kernel

private theorem box27825_15_gram13_run : box27825_15_gram12_left.bind (run row27825Orientation.signs 1 0xa072) = box27825_15_gram13_run0 :=
  box27825_15_gram13_run0_eq

private def box27825_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram13_run0 0 0 0 8 (165712614131302) false).map Grid.toRows)
private def box27825_15_gram13_left : Option (Grid 12) := box27825_15_gram13_leftRows.map Grid.ofRows
private theorem box27825_15_gram13_left_eq : splitChild? row27825Orientation.signs box27825_15_gram13_run0 0 0 0 8 (165712614131302) false = box27825_15_gram13_left := by decide +kernel

private def box27825_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram13_run0 0 0 0 8 (165712614131302) true).map Grid.toRows)
private def box27825_15_gram13_right : Option (Grid 12) := box27825_15_gram13_rightRows.map Grid.ofRows
private theorem box27825_15_gram13_right_eq : splitChild? row27825Orientation.signs box27825_15_gram13_run0 0 0 0 8 (165712614131302) true = box27825_15_gram13_right := by decide +kernel

private def box27825_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram13_left.bind (run row27825Orientation.signs 7 0xa084a281a081a041a18490838130))).map Grid.toRows)
private def box27825_15_gram14_run0 : Option (Grid 12) := box27825_15_gram14_run0Rows.map Grid.ofRows
private theorem box27825_15_gram14_run0_eq : (box27825_15_gram13_left.bind (run row27825Orientation.signs 7 0xa084a281a081a041a18490838130)) = box27825_15_gram14_run0 := by decide +kernel

private theorem box27825_15_gram14_run : box27825_15_gram13_left.bind (run row27825Orientation.signs 7 0xa084a281a081a041a18490838130) = box27825_15_gram14_run0 :=
  box27825_15_gram14_run0_eq

private def box27825_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram14_run0 0 0 0 7 (71921929329129) false).map Grid.toRows)
private def box27825_15_gram14_left : Option (Grid 12) := box27825_15_gram14_leftRows.map Grid.ofRows
private theorem box27825_15_gram14_left_eq : splitChild? row27825Orientation.signs box27825_15_gram14_run0 0 0 0 7 (71921929329129) false = box27825_15_gram14_left := by decide +kernel

private def box27825_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram14_run0 0 0 0 7 (71921929329129) true).map Grid.toRows)
private def box27825_15_gram14_right : Option (Grid 12) := box27825_15_gram14_rightRows.map Grid.ofRows
private theorem box27825_15_gram14_right_eq : splitChild? row27825Orientation.signs box27825_15_gram14_run0 0 0 0 7 (71921929329129) true = box27825_15_gram14_right := by decide +kernel

private def box27825_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram14_left.bind (run row27825Orientation.signs 11 0x321021303210213032102130321021303210a0723270))).map Grid.toRows)
private def box27825_15_gram15_run0 : Option (Grid 12) := box27825_15_gram15_run0Rows.map Grid.ofRows
private theorem box27825_15_gram15_run0_eq : (box27825_15_gram14_left.bind (run row27825Orientation.signs 11 0x321021303210213032102130321021303210a0723270)) = box27825_15_gram15_run0 := by decide +kernel

private theorem box27825_15_gram15_run : box27825_15_gram14_left.bind (run row27825Orientation.signs 11 0x321021303210213032102130321021303210a0723270) = box27825_15_gram15_run0 :=
  box27825_15_gram15_run0_eq

private def box27825_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram15_run0 0 0 0 8 (143719492372233) false).map Grid.toRows)
private def box27825_15_gram15_left : Option (Grid 12) := box27825_15_gram15_leftRows.map Grid.ofRows
private theorem box27825_15_gram15_left_eq : splitChild? row27825Orientation.signs box27825_15_gram15_run0 0 0 0 8 (143719492372233) false = box27825_15_gram15_left := by decide +kernel

private def box27825_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram15_run0 0 0 0 8 (143719492372233) true).map Grid.toRows)
private def box27825_15_gram15_right : Option (Grid 12) := box27825_15_gram15_rightRows.map Grid.ofRows
private theorem box27825_15_gram15_right_eq : splitChild? row27825Orientation.signs box27825_15_gram15_run0 0 0 0 8 (143719492372233) true = box27825_15_gram15_right := by decide +kernel

private def box27825_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram15_left.bind (run row27825Orientation.signs 32 0x80a4a09292a0a940a094a062a2814081a82182a08490a970a920a094a1846072a920a09476a292a1a2814081a921a821a180a970a094a184918482a1a921a8218490a980a1809180927091409230a184908382a1a281a0814081a821a180827082308130))).map Grid.toRows)
private def box27825_15_gram16_run0 : Option (Grid 12) := box27825_15_gram16_run0Rows.map Grid.ofRows
private theorem box27825_15_gram16_run0_eq : (box27825_15_gram15_left.bind (run row27825Orientation.signs 32 0x80a4a09292a0a940a094a062a2814081a82182a08490a970a920a094a1846072a920a09476a292a1a2814081a921a821a180a970a094a184918482a1a921a8218490a980a1809180927091409230a184908382a1a281a0814081a821a180827082308130)) = box27825_15_gram16_run0 := by decide +kernel

private def box27825_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram16_run0.bind (run row27825Orientation.signs 18 0x80a4a09292a0a940a094a062a2814081a82182a08490a970a920a094a1846072a920a094))).map Grid.toRows)
private def box27825_15_gram16_run32 : Option (Grid 12) := box27825_15_gram16_run32Rows.map Grid.ofRows
private theorem box27825_15_gram16_run32_eq : (box27825_15_gram16_run0.bind (run row27825Orientation.signs 18 0x80a4a09292a0a940a094a062a2814081a82182a08490a970a920a094a1846072a920a094)) = box27825_15_gram16_run32 := by decide +kernel

private theorem box27825_15_gram16_run : box27825_15_gram15_left.bind (run row27825Orientation.signs 50 0x80a4a09292a0a940a094a062a2814081a82182a08490a970a920a094a1846072a920a09476a292a1a2814081a921a821a180a970a094a184918482a1a921a8218490a980a1809180927091409230a184908382a1a281a0814081a821a180827082308130) = box27825_15_gram16_run32 :=
  run_from_eq row27825Orientation.signs 32 18 0x80a4a09292a0a940a094a062a2814081a82182a08490a970a920a094a1846072a920a09476a292a1a2814081a921a821a180a970a094a184918482a1a921a8218490a980a1809180927091409230a184908382a1a281a0814081a821a180827082308130 box27825_15_gram16_run0_eq (box27825_15_gram16_run32_eq)

def box27825_15_gram16 : Tree 12 := .close 50 0x80a4a09292a0a940a094a062a2814081a82182a08490a970a920a094a1846072a920a09476a292a1a2814081a921a821a180a970a094a184918482a1a921a8218490a980a1809180927091409230a184908382a1a281a0814081a821a180827082308130
private theorem box27825_15_gram16_checked : box27825_15_gram16.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box27825_15_gram16_run (by decide +kernel)

private def box27825_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram15_right.bind (run row27825Orientation.signs 23 0xa094a072a92070a8a094a984849392a14391a981a2819231a9709270914092309130a18490834081849091808130))).map Grid.toRows)
private def box27825_15_gram17_run0 : Option (Grid 12) := box27825_15_gram17_run0Rows.map Grid.ofRows
private theorem box27825_15_gram17_run0_eq : (box27825_15_gram15_right.bind (run row27825Orientation.signs 23 0xa094a072a92070a8a094a984849392a14391a981a2819231a9709270914092309130a18490834081849091808130)) = box27825_15_gram17_run0 := by decide +kernel

private theorem box27825_15_gram17_run : box27825_15_gram15_right.bind (run row27825Orientation.signs 23 0xa094a072a92070a8a094a984849392a14391a981a2819231a9709270914092309130a18490834081849091808130) = box27825_15_gram17_run0 :=
  box27825_15_gram17_run0_eq

def box27825_15_gram17 : Tree 12 := .close 23 0xa094a072a92070a8a094a984849392a14391a981a2819231a9709270914092309130a18490834081849091808130
private theorem box27825_15_gram17_checked : box27825_15_gram17.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box27825_15_gram17_run (by decide +kernel)

def box27825_15_gram15 : Tree 12 := .split 11 0x321021303210213032102130321021303210a0723270 0 8 (143719492372233) box27825_15_gram16 box27825_15_gram17
private theorem box27825_15_gram15_checked : box27825_15_gram15.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box27825_15_gram15_run box27825_15_gram15_left_eq box27825_15_gram15_right_eq box27825_15_gram16_checked box27825_15_gram17_checked

private def box27825_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram14_right.bind (run row27825Orientation.signs 3 0x80a4a072a280))).map Grid.toRows)
private def box27825_15_gram18_run0 : Option (Grid 12) := box27825_15_gram18_run0Rows.map Grid.ofRows
private theorem box27825_15_gram18_run0_eq : (box27825_15_gram14_right.bind (run row27825Orientation.signs 3 0x80a4a072a280)) = box27825_15_gram18_run0 := by decide +kernel

private theorem box27825_15_gram18_run : box27825_15_gram14_right.bind (run row27825Orientation.signs 3 0x80a4a072a280) = box27825_15_gram18_run0 :=
  box27825_15_gram18_run0_eq

def box27825_15_gram18 : Tree 12 := .close 3 0x80a4a072a280
private theorem box27825_15_gram18_checked : box27825_15_gram18.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box27825_15_gram18_run (by decide +kernel)

def box27825_15_gram14 : Tree 12 := .split 7 0xa084a281a081a041a18490838130 0 7 (71921929329129) box27825_15_gram15 box27825_15_gram18
private theorem box27825_15_gram14_checked : box27825_15_gram14.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box27825_15_gram14_run box27825_15_gram14_left_eq box27825_15_gram14_right_eq box27825_15_gram15_checked box27825_15_gram18_checked

private def box27825_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram13_right.bind (run row27825Orientation.signs 2 0x91409083))).map Grid.toRows)
private def box27825_15_gram19_run0 : Option (Grid 12) := box27825_15_gram19_run0Rows.map Grid.ofRows
private theorem box27825_15_gram19_run0_eq : (box27825_15_gram13_right.bind (run row27825Orientation.signs 2 0x91409083)) = box27825_15_gram19_run0 := by decide +kernel

private theorem box27825_15_gram19_run : box27825_15_gram13_right.bind (run row27825Orientation.signs 2 0x91409083) = box27825_15_gram19_run0 :=
  box27825_15_gram19_run0_eq

private def box27825_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram19_run0 0 0 0 7 (71921929329129) false).map Grid.toRows)
private def box27825_15_gram19_left : Option (Grid 12) := box27825_15_gram19_leftRows.map Grid.ofRows
private theorem box27825_15_gram19_left_eq : splitChild? row27825Orientation.signs box27825_15_gram19_run0 0 0 0 7 (71921929329129) false = box27825_15_gram19_left := by decide +kernel

private def box27825_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram19_run0 0 0 0 7 (71921929329129) true).map Grid.toRows)
private def box27825_15_gram19_right : Option (Grid 12) := box27825_15_gram19_rightRows.map Grid.ofRows
private theorem box27825_15_gram19_right_eq : splitChild? row27825Orientation.signs box27825_15_gram19_run0 0 0 0 7 (71921929329129) true = box27825_15_gram19_right := by decide +kernel

private def box27825_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram19_left.bind (run row27825Orientation.signs 6 0x904191309180908380737320))).map Grid.toRows)
private def box27825_15_gram20_run0 : Option (Grid 12) := box27825_15_gram20_run0Rows.map Grid.ofRows
private theorem box27825_15_gram20_run0_eq : (box27825_15_gram19_left.bind (run row27825Orientation.signs 6 0x904191309180908380737320)) = box27825_15_gram20_run0 := by decide +kernel

private theorem box27825_15_gram20_run : box27825_15_gram19_left.bind (run row27825Orientation.signs 6 0x904191309180908380737320) = box27825_15_gram20_run0 :=
  box27825_15_gram20_run0_eq

def box27825_15_gram20 : Tree 12 := .close 6 0x904191309180908380737320
private theorem box27825_15_gram20_checked : box27825_15_gram20.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box27825_15_gram20_run (by decide +kernel)

private theorem box27825_15_gram21_run : box27825_15_gram19_right.bind (run row27825Orientation.signs 0 0x0) = box27825_15_gram19_right :=
  run_from_zero row27825Orientation.signs 0 box27825_15_gram19_right

private def box27825_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram19_right 0 0 0 8 (187705735890370) false).map Grid.toRows)
private def box27825_15_gram21_left : Option (Grid 12) := box27825_15_gram21_leftRows.map Grid.ofRows
private theorem box27825_15_gram21_left_eq : splitChild? row27825Orientation.signs box27825_15_gram19_right 0 0 0 8 (187705735890370) false = box27825_15_gram21_left := by decide +kernel

private def box27825_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram19_right 0 0 0 8 (187705735890370) true).map Grid.toRows)
private def box27825_15_gram21_right : Option (Grid 12) := box27825_15_gram21_rightRows.map Grid.ofRows
private theorem box27825_15_gram21_right_eq : splitChild? row27825Orientation.signs box27825_15_gram19_right 0 0 0 8 (187705735890370) true = box27825_15_gram21_right := by decide +kernel

private def box27825_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram21_left.bind (run row27825Orientation.signs 4 0x1093918391808130))).map Grid.toRows)
private def box27825_15_gram22_run0 : Option (Grid 12) := box27825_15_gram22_run0Rows.map Grid.ofRows
private theorem box27825_15_gram22_run0_eq : (box27825_15_gram21_left.bind (run row27825Orientation.signs 4 0x1093918391808130)) = box27825_15_gram22_run0 := by decide +kernel

private theorem box27825_15_gram22_run : box27825_15_gram21_left.bind (run row27825Orientation.signs 4 0x1093918391808130) = box27825_15_gram22_run0 :=
  box27825_15_gram22_run0_eq

def box27825_15_gram22 : Tree 12 := .close 4 0x1093918391808130
private theorem box27825_15_gram22_checked : box27825_15_gram22.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box27825_15_gram22_run (by decide +kernel)

private def box27825_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram21_right.bind (run row27825Orientation.signs 3 0x983191808130))).map Grid.toRows)
private def box27825_15_gram23_run0 : Option (Grid 12) := box27825_15_gram23_run0Rows.map Grid.ofRows
private theorem box27825_15_gram23_run0_eq : (box27825_15_gram21_right.bind (run row27825Orientation.signs 3 0x983191808130)) = box27825_15_gram23_run0 := by decide +kernel

private theorem box27825_15_gram23_run : box27825_15_gram21_right.bind (run row27825Orientation.signs 3 0x983191808130) = box27825_15_gram23_run0 :=
  box27825_15_gram23_run0_eq

def box27825_15_gram23 : Tree 12 := .close 3 0x983191808130
private theorem box27825_15_gram23_checked : box27825_15_gram23.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box27825_15_gram23_run (by decide +kernel)

def box27825_15_gram21 : Tree 12 := .split 0 0x0 0 8 (187705735890370) box27825_15_gram22 box27825_15_gram23
private theorem box27825_15_gram21_checked : box27825_15_gram21.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box27825_15_gram21_run box27825_15_gram21_left_eq box27825_15_gram21_right_eq box27825_15_gram22_checked box27825_15_gram23_checked

def box27825_15_gram19 : Tree 12 := .split 2 0x91409083 0 7 (71921929329129) box27825_15_gram20 box27825_15_gram21
private theorem box27825_15_gram19_checked : box27825_15_gram19.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box27825_15_gram19_run box27825_15_gram19_left_eq box27825_15_gram19_right_eq box27825_15_gram20_checked box27825_15_gram21_checked

def box27825_15_gram13 : Tree 12 := .split 1 0xa072 0 8 (165712614131302) box27825_15_gram14 box27825_15_gram19
private theorem box27825_15_gram13_checked : box27825_15_gram13.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box27825_15_gram13_run box27825_15_gram13_left_eq box27825_15_gram13_right_eq box27825_15_gram14_checked box27825_15_gram19_checked

private theorem box27825_15_gram24_run : box27825_15_gram12_right.bind (run row27825Orientation.signs 0 0x0) = box27825_15_gram12_right :=
  run_from_zero row27825Orientation.signs 0 box27825_15_gram12_right

private def box27825_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram12_right 0 0 0 8 (165712614131302) false).map Grid.toRows)
private def box27825_15_gram24_left : Option (Grid 12) := box27825_15_gram24_leftRows.map Grid.ofRows
private theorem box27825_15_gram24_left_eq : splitChild? row27825Orientation.signs box27825_15_gram12_right 0 0 0 8 (165712614131302) false = box27825_15_gram24_left := by decide +kernel

private def box27825_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram12_right 0 0 0 8 (165712614131302) true).map Grid.toRows)
private def box27825_15_gram24_right : Option (Grid 12) := box27825_15_gram24_rightRows.map Grid.ofRows
private theorem box27825_15_gram24_right_eq : splitChild? row27825Orientation.signs box27825_15_gram12_right 0 0 0 8 (165712614131302) true = box27825_15_gram24_right := by decide +kernel

private def box27825_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram24_left.bind (run row27825Orientation.signs 32 0xa93191a0a390a190a980a3809180a94040a880a4a9849184a084a07284a0a390a280a8408230321021a7a072a280a084a072a281a081a04171909180a18490838130))).map Grid.toRows)
private def box27825_15_gram25_run0 : Option (Grid 12) := box27825_15_gram25_run0Rows.map Grid.ofRows
private theorem box27825_15_gram25_run0_eq : (box27825_15_gram24_left.bind (run row27825Orientation.signs 32 0xa93191a0a390a190a980a3809180a94040a880a4a9849184a084a07284a0a390a280a8408230321021a7a072a280a084a072a281a081a04171909180a18490838130)) = box27825_15_gram25_run0 := by decide +kernel

private def box27825_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram25_run0.bind (run row27825Orientation.signs 1 0xa931))).map Grid.toRows)
private def box27825_15_gram25_run32 : Option (Grid 12) := box27825_15_gram25_run32Rows.map Grid.ofRows
private theorem box27825_15_gram25_run32_eq : (box27825_15_gram25_run0.bind (run row27825Orientation.signs 1 0xa931)) = box27825_15_gram25_run32 := by decide +kernel

private theorem box27825_15_gram25_run : box27825_15_gram24_left.bind (run row27825Orientation.signs 33 0xa93191a0a390a190a980a3809180a94040a880a4a9849184a084a07284a0a390a280a8408230321021a7a072a280a084a072a281a081a04171909180a18490838130) = box27825_15_gram25_run32 :=
  run_from_eq row27825Orientation.signs 32 1 0xa93191a0a390a190a980a3809180a94040a880a4a9849184a084a07284a0a390a280a8408230321021a7a072a280a084a072a281a081a04171909180a18490838130 box27825_15_gram25_run0_eq (box27825_15_gram25_run32_eq)

def box27825_15_gram25 : Tree 12 := .close 33 0xa93191a0a390a190a980a3809180a94040a880a4a9849184a084a07284a0a390a280a8408230321021a7a072a280a084a072a281a081a04171909180a18490838130
private theorem box27825_15_gram25_checked : box27825_15_gram25.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box27825_15_gram25_run (by decide +kernel)

private def box27825_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram24_right.bind (run row27825Orientation.signs 2 0x91409083))).map Grid.toRows)
private def box27825_15_gram26_run0 : Option (Grid 12) := box27825_15_gram26_run0Rows.map Grid.ofRows
private theorem box27825_15_gram26_run0_eq : (box27825_15_gram24_right.bind (run row27825Orientation.signs 2 0x91409083)) = box27825_15_gram26_run0 := by decide +kernel

private theorem box27825_15_gram26_run : box27825_15_gram24_right.bind (run row27825Orientation.signs 2 0x91409083) = box27825_15_gram26_run0 :=
  box27825_15_gram26_run0_eq

private def box27825_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram26_run0 0 0 0 7 (156013044080183) false).map Grid.toRows)
private def box27825_15_gram26_left : Option (Grid 12) := box27825_15_gram26_leftRows.map Grid.ofRows
private theorem box27825_15_gram26_left_eq : splitChild? row27825Orientation.signs box27825_15_gram26_run0 0 0 0 7 (156013044080183) false = box27825_15_gram26_left := by decide +kernel

private def box27825_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram26_run0 0 0 0 7 (156013044080183) true).map Grid.toRows)
private def box27825_15_gram26_right : Option (Grid 12) := box27825_15_gram26_rightRows.map Grid.ofRows
private theorem box27825_15_gram26_right_eq : splitChild? row27825Orientation.signs box27825_15_gram26_run0 0 0 0 7 (156013044080183) true = box27825_15_gram26_right := by decide +kernel

private theorem box27825_15_gram27_run : box27825_15_gram26_left.bind (run row27825Orientation.signs 0 0x0) = box27825_15_gram26_left :=
  run_from_zero row27825Orientation.signs 0 box27825_15_gram26_left

private def box27825_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram26_left 0 0 0 8 (187705735890370) false).map Grid.toRows)
private def box27825_15_gram27_left : Option (Grid 12) := box27825_15_gram27_leftRows.map Grid.ofRows
private theorem box27825_15_gram27_left_eq : splitChild? row27825Orientation.signs box27825_15_gram26_left 0 0 0 8 (187705735890370) false = box27825_15_gram27_left := by decide +kernel

private def box27825_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_15_gram26_left 0 0 0 8 (187705735890370) true).map Grid.toRows)
private def box27825_15_gram27_right : Option (Grid 12) := box27825_15_gram27_rightRows.map Grid.ofRows
private theorem box27825_15_gram27_right_eq : splitChild? row27825Orientation.signs box27825_15_gram26_left 0 0 0 8 (187705735890370) true = box27825_15_gram27_right := by decide +kernel

private def box27825_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram27_left.bind (run row27825Orientation.signs 4 0x1093918391808130))).map Grid.toRows)
private def box27825_15_gram28_run0 : Option (Grid 12) := box27825_15_gram28_run0Rows.map Grid.ofRows
private theorem box27825_15_gram28_run0_eq : (box27825_15_gram27_left.bind (run row27825Orientation.signs 4 0x1093918391808130)) = box27825_15_gram28_run0 := by decide +kernel

private theorem box27825_15_gram28_run : box27825_15_gram27_left.bind (run row27825Orientation.signs 4 0x1093918391808130) = box27825_15_gram28_run0 :=
  box27825_15_gram28_run0_eq

def box27825_15_gram28 : Tree 12 := .close 4 0x1093918391808130
private theorem box27825_15_gram28_checked : box27825_15_gram28.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box27825_15_gram28_run (by decide +kernel)

private def box27825_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram27_right.bind (run row27825Orientation.signs 3 0x983191808130))).map Grid.toRows)
private def box27825_15_gram29_run0 : Option (Grid 12) := box27825_15_gram29_run0Rows.map Grid.ofRows
private theorem box27825_15_gram29_run0_eq : (box27825_15_gram27_right.bind (run row27825Orientation.signs 3 0x983191808130)) = box27825_15_gram29_run0 := by decide +kernel

private theorem box27825_15_gram29_run : box27825_15_gram27_right.bind (run row27825Orientation.signs 3 0x983191808130) = box27825_15_gram29_run0 :=
  box27825_15_gram29_run0_eq

def box27825_15_gram29 : Tree 12 := .close 3 0x983191808130
private theorem box27825_15_gram29_checked : box27825_15_gram29.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box27825_15_gram29_run (by decide +kernel)

def box27825_15_gram27 : Tree 12 := .split 0 0x0 0 8 (187705735890370) box27825_15_gram28 box27825_15_gram29
private theorem box27825_15_gram27_checked : box27825_15_gram27.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box27825_15_gram27_run box27825_15_gram27_left_eq box27825_15_gram27_right_eq box27825_15_gram28_checked box27825_15_gram29_checked

private def box27825_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_15_gram26_right.bind (run row27825Orientation.signs 5 0x90419130915050717190))).map Grid.toRows)
private def box27825_15_gram30_run0 : Option (Grid 12) := box27825_15_gram30_run0Rows.map Grid.ofRows
private theorem box27825_15_gram30_run0_eq : (box27825_15_gram26_right.bind (run row27825Orientation.signs 5 0x90419130915050717190)) = box27825_15_gram30_run0 := by decide +kernel

private theorem box27825_15_gram30_run : box27825_15_gram26_right.bind (run row27825Orientation.signs 5 0x90419130915050717190) = box27825_15_gram30_run0 :=
  box27825_15_gram30_run0_eq

def box27825_15_gram30 : Tree 12 := .close 5 0x90419130915050717190
private theorem box27825_15_gram30_checked : box27825_15_gram30.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box27825_15_gram30_run (by decide +kernel)

def box27825_15_gram26 : Tree 12 := .split 2 0x91409083 0 7 (156013044080183) box27825_15_gram27 box27825_15_gram30
private theorem box27825_15_gram26_checked : box27825_15_gram26.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box27825_15_gram26_run box27825_15_gram26_left_eq box27825_15_gram26_right_eq box27825_15_gram27_checked box27825_15_gram30_checked

def box27825_15_gram24 : Tree 12 := .split 0 0x0 0 8 (165712614131302) box27825_15_gram25 box27825_15_gram26
private theorem box27825_15_gram24_checked : box27825_15_gram24.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box27825_15_gram24_run box27825_15_gram24_left_eq box27825_15_gram24_right_eq box27825_15_gram25_checked box27825_15_gram26_checked

def box27825_15_gram12 : Tree 12 := .split 0 0x0 0 7 (113967486704656) box27825_15_gram13 box27825_15_gram24
private theorem box27825_15_gram12_checked : box27825_15_gram12.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27825_15_gram12_run box27825_15_gram12_left_eq box27825_15_gram12_right_eq box27825_15_gram13_checked box27825_15_gram24_checked

def box27825_15_gram0 : Tree 12 := .split 6 0x215032105021215070528271 0 8 (121726370613165) box27825_15_gram1 box27825_15_gram12
private theorem box27825_15_gram0_checked : box27825_15_gram0.checkToFrom row27825Orientation.signs (fun _ => false) box27825_15_start = true :=
  Tree.checkToFrom_split_eq box27825_15_gram0_run box27825_15_gram0_left_eq box27825_15_gram0_right_eq box27825_15_gram1_checked box27825_15_gram12_checked

def box27825_15 : CoherenceTree 12 := .box box27825_15_gram0

theorem box27825_15_checked : box27825_15.withAngles row27825Pattern row27825Orientation.signs row27825Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27825Pattern) (s := row27825Orientation.signs) (cuts := row27825Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27825_15_gram0)
    box27825_15_start_eq box27825_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
