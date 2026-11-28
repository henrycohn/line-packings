module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27825 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27825_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27825Pattern row27825Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27825_9_start : Option (Grid 12) := box27825_9_startRows.map Grid.ofRows
private theorem box27825_9_start_eq : (some (angleStart row27825Pattern row27825Cuts (207112806300908, 207482242207841))) = box27825_9_start := by decide +kernel

private def box27825_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_9_start.bind (run row27825Orientation.signs 14 0x3210a2812150a341a04150212150a984a184918491b3b15270528271))).map Grid.toRows)
private def box27825_9_gram0_run0 : Option (Grid 12) := box27825_9_gram0_run0Rows.map Grid.ofRows
private theorem box27825_9_gram0_run0_eq : (box27825_9_start.bind (run row27825Orientation.signs 14 0x3210a2812150a341a04150212150a984a184918491b3b15270528271)) = box27825_9_gram0_run0 := by decide +kernel

private theorem box27825_9_gram0_run : box27825_9_start.bind (run row27825Orientation.signs 14 0x3210a2812150a341a04150212150a984a184918491b3b15270528271) = box27825_9_gram0_run0 :=
  box27825_9_gram0_run0_eq

private def box27825_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_9_gram0_run0 0 0 0 7 (113417175218204) false).map Grid.toRows)
private def box27825_9_gram0_left : Option (Grid 12) := box27825_9_gram0_leftRows.map Grid.ofRows
private theorem box27825_9_gram0_left_eq : splitChild? row27825Orientation.signs box27825_9_gram0_run0 0 0 0 7 (113417175218204) false = box27825_9_gram0_left := by decide +kernel

private def box27825_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_9_gram0_run0 0 0 0 7 (113417175218204) true).map Grid.toRows)
private def box27825_9_gram0_right : Option (Grid 12) := box27825_9_gram0_rightRows.map Grid.ofRows
private theorem box27825_9_gram0_right_eq : splitChild? row27825Orientation.signs box27825_9_gram0_run0 0 0 0 7 (113417175218204) true = box27825_9_gram0_right := by decide +kernel

private theorem box27825_9_gram1_run : box27825_9_gram0_left.bind (run row27825Orientation.signs 0 0x0) = box27825_9_gram0_left :=
  run_from_zero row27825Orientation.signs 0 box27825_9_gram0_left

private def box27825_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_9_gram0_left 0 0 0 8 (117528569079968) false).map Grid.toRows)
private def box27825_9_gram1_left : Option (Grid 12) := box27825_9_gram1_leftRows.map Grid.ofRows
private theorem box27825_9_gram1_left_eq : splitChild? row27825Orientation.signs box27825_9_gram0_left 0 0 0 8 (117528569079968) false = box27825_9_gram1_left := by decide +kernel

private def box27825_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_9_gram0_left 0 0 0 8 (117528569079968) true).map Grid.toRows)
private def box27825_9_gram1_right : Option (Grid 12) := box27825_9_gram1_rightRows.map Grid.ofRows
private theorem box27825_9_gram1_right_eq : splitChild? row27825Orientation.signs box27825_9_gram0_left 0 0 0 8 (117528569079968) true = box27825_9_gram1_right := by decide +kernel

private def box27825_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_9_gram1_left.bind (run row27825Orientation.signs 1 0xa081))).map Grid.toRows)
private def box27825_9_gram2_run0 : Option (Grid 12) := box27825_9_gram2_run0Rows.map Grid.ofRows
private theorem box27825_9_gram2_run0_eq : (box27825_9_gram1_left.bind (run row27825Orientation.signs 1 0xa081)) = box27825_9_gram2_run0 := by decide +kernel

private theorem box27825_9_gram2_run : box27825_9_gram1_left.bind (run row27825Orientation.signs 1 0xa081) = box27825_9_gram2_run0 :=
  box27825_9_gram2_run0_eq

private def box27825_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_9_gram2_run0 0 0 0 7 (68367291040059) false).map Grid.toRows)
private def box27825_9_gram2_left : Option (Grid 12) := box27825_9_gram2_leftRows.map Grid.ofRows
private theorem box27825_9_gram2_left_eq : splitChild? row27825Orientation.signs box27825_9_gram2_run0 0 0 0 7 (68367291040059) false = box27825_9_gram2_left := by decide +kernel

private def box27825_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_9_gram2_run0 0 0 0 7 (68367291040059) true).map Grid.toRows)
private def box27825_9_gram2_right : Option (Grid 12) := box27825_9_gram2_rightRows.map Grid.ofRows
private theorem box27825_9_gram2_right_eq : splitChild? row27825Orientation.signs box27825_9_gram2_run0 0 0 0 7 (68367291040059) true = box27825_9_gram2_right := by decide +kernel

private def box27825_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_9_gram2_left.bind (run row27825Orientation.signs 12 0x80a4a084803282a1a281a8218230213032102130a0723270))).map Grid.toRows)
private def box27825_9_gram3_run0 : Option (Grid 12) := box27825_9_gram3_run0Rows.map Grid.ofRows
private theorem box27825_9_gram3_run0_eq : (box27825_9_gram2_left.bind (run row27825Orientation.signs 12 0x80a4a084803282a1a281a8218230213032102130a0723270)) = box27825_9_gram3_run0 := by decide +kernel

private theorem box27825_9_gram3_run : box27825_9_gram2_left.bind (run row27825Orientation.signs 12 0x80a4a084803282a1a281a8218230213032102130a0723270) = box27825_9_gram3_run0 :=
  box27825_9_gram3_run0_eq

def box27825_9_gram3 : Tree 12 := .close 12 0x80a4a084803282a1a281a8218230213032102130a0723270
private theorem box27825_9_gram3_checked : box27825_9_gram3.checkToFrom row27825Orientation.signs (fun _ => false) box27825_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27825_9_gram3_run (by decide +kernel)

private def box27825_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_9_gram2_right.bind (run row27825Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27825_9_gram4_run0 : Option (Grid 12) := box27825_9_gram4_run0Rows.map Grid.ofRows
private theorem box27825_9_gram4_run0_eq : (box27825_9_gram2_right.bind (run row27825Orientation.signs 1 0xa072)) = box27825_9_gram4_run0 := by decide +kernel

private theorem box27825_9_gram4_run : box27825_9_gram2_right.bind (run row27825Orientation.signs 1 0xa072) = box27825_9_gram4_run0 :=
  box27825_9_gram4_run0_eq

def box27825_9_gram4 : Tree 12 := .close 1 0xa072
private theorem box27825_9_gram4_checked : box27825_9_gram4.checkToFrom row27825Orientation.signs (fun _ => false) box27825_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box27825_9_gram4_run (by decide +kernel)

def box27825_9_gram2 : Tree 12 := .split 1 0xa081 0 7 (68367291040059) box27825_9_gram3 box27825_9_gram4
private theorem box27825_9_gram2_checked : box27825_9_gram2.checkToFrom row27825Orientation.signs (fun _ => false) box27825_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27825_9_gram2_run box27825_9_gram2_left_eq box27825_9_gram2_right_eq box27825_9_gram3_checked box27825_9_gram4_checked

private theorem box27825_9_gram5_run : box27825_9_gram1_right.bind (run row27825Orientation.signs 0 0x0) = box27825_9_gram1_right :=
  run_from_zero row27825Orientation.signs 0 box27825_9_gram1_right

private def box27825_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_9_gram1_right 0 0 0 7 (68367291040059) false).map Grid.toRows)
private def box27825_9_gram5_left : Option (Grid 12) := box27825_9_gram5_leftRows.map Grid.ofRows
private theorem box27825_9_gram5_left_eq : splitChild? row27825Orientation.signs box27825_9_gram1_right 0 0 0 7 (68367291040059) false = box27825_9_gram5_left := by decide +kernel

private def box27825_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_9_gram1_right 0 0 0 7 (68367291040059) true).map Grid.toRows)
private def box27825_9_gram5_right : Option (Grid 12) := box27825_9_gram5_rightRows.map Grid.ofRows
private theorem box27825_9_gram5_right_eq : splitChild? row27825Orientation.signs box27825_9_gram1_right 0 0 0 7 (68367291040059) true = box27825_9_gram5_right := by decide +kernel

private def box27825_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_9_gram5_left.bind (run row27825Orientation.signs 13 0xa970a08490838073a03173203210a372a2812130a07232707320))).map Grid.toRows)
private def box27825_9_gram6_run0 : Option (Grid 12) := box27825_9_gram6_run0Rows.map Grid.ofRows
private theorem box27825_9_gram6_run0_eq : (box27825_9_gram5_left.bind (run row27825Orientation.signs 13 0xa970a08490838073a03173203210a372a2812130a07232707320)) = box27825_9_gram6_run0 := by decide +kernel

private theorem box27825_9_gram6_run : box27825_9_gram5_left.bind (run row27825Orientation.signs 13 0xa970a08490838073a03173203210a372a2812130a07232707320) = box27825_9_gram6_run0 :=
  box27825_9_gram6_run0_eq

private def box27825_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_9_gram6_run0 0 0 0 8 (154964084311500) false).map Grid.toRows)
private def box27825_9_gram6_left : Option (Grid 12) := box27825_9_gram6_leftRows.map Grid.ofRows
private theorem box27825_9_gram6_left_eq : splitChild? row27825Orientation.signs box27825_9_gram6_run0 0 0 0 8 (154964084311500) false = box27825_9_gram6_left := by decide +kernel

private def box27825_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_9_gram6_run0 0 0 0 8 (154964084311500) true).map Grid.toRows)
private def box27825_9_gram6_right : Option (Grid 12) := box27825_9_gram6_rightRows.map Grid.ofRows
private theorem box27825_9_gram6_right_eq : splitChild? row27825Orientation.signs box27825_9_gram6_run0 0 0 0 8 (154964084311500) true = box27825_9_gram6_right := by decide +kernel

private def box27825_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_9_gram6_left.bind (run row27825Orientation.signs 20 0x80a4a084408184a0a840813040a880a4a08484a0a84040a880a4a084408184a0a840a084a8408130))).map Grid.toRows)
private def box27825_9_gram7_run0 : Option (Grid 12) := box27825_9_gram7_run0Rows.map Grid.ofRows
private theorem box27825_9_gram7_run0_eq : (box27825_9_gram6_left.bind (run row27825Orientation.signs 20 0x80a4a084408184a0a840813040a880a4a08484a0a84040a880a4a084408184a0a840a084a8408130)) = box27825_9_gram7_run0 := by decide +kernel

private theorem box27825_9_gram7_run : box27825_9_gram6_left.bind (run row27825Orientation.signs 20 0x80a4a084408184a0a840813040a880a4a08484a0a84040a880a4a084408184a0a840a084a8408130) = box27825_9_gram7_run0 :=
  box27825_9_gram7_run0_eq

def box27825_9_gram7 : Tree 12 := .close 20 0x80a4a084408184a0a840813040a880a4a08484a0a84040a880a4a084408184a0a840a084a8408130
private theorem box27825_9_gram7_checked : box27825_9_gram7.checkToFrom row27825Orientation.signs (fun _ => false) box27825_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box27825_9_gram7_run (by decide +kernel)

private def box27825_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_9_gram6_right.bind (run row27825Orientation.signs 13 0xa931a32191a0a1909180a94040a880a7a087a0849083a372a870))).map Grid.toRows)
private def box27825_9_gram8_run0 : Option (Grid 12) := box27825_9_gram8_run0Rows.map Grid.ofRows
private theorem box27825_9_gram8_run0_eq : (box27825_9_gram6_right.bind (run row27825Orientation.signs 13 0xa931a32191a0a1909180a94040a880a7a087a0849083a372a870)) = box27825_9_gram8_run0 := by decide +kernel

private theorem box27825_9_gram8_run : box27825_9_gram6_right.bind (run row27825Orientation.signs 13 0xa931a32191a0a1909180a94040a880a7a087a0849083a372a870) = box27825_9_gram8_run0 :=
  box27825_9_gram8_run0_eq

def box27825_9_gram8 : Tree 12 := .close 13 0xa931a32191a0a1909180a94040a880a7a087a0849083a372a870
private theorem box27825_9_gram8_checked : box27825_9_gram8.checkToFrom row27825Orientation.signs (fun _ => false) box27825_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box27825_9_gram8_run (by decide +kernel)

def box27825_9_gram6 : Tree 12 := .split 13 0xa970a08490838073a03173203210a372a2812130a07232707320 0 8 (154964084311500) box27825_9_gram7 box27825_9_gram8
private theorem box27825_9_gram6_checked : box27825_9_gram6.checkToFrom row27825Orientation.signs (fun _ => false) box27825_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box27825_9_gram6_run box27825_9_gram6_left_eq box27825_9_gram6_right_eq box27825_9_gram7_checked box27825_9_gram8_checked

private def box27825_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_9_gram5_right.bind (run row27825Orientation.signs 13 0x9081803191a0819081938093908191a0a94080a4a072a2818270))).map Grid.toRows)
private def box27825_9_gram9_run0 : Option (Grid 12) := box27825_9_gram9_run0Rows.map Grid.ofRows
private theorem box27825_9_gram9_run0_eq : (box27825_9_gram5_right.bind (run row27825Orientation.signs 13 0x9081803191a0819081938093908191a0a94080a4a072a2818270)) = box27825_9_gram9_run0 := by decide +kernel

private theorem box27825_9_gram9_run : box27825_9_gram5_right.bind (run row27825Orientation.signs 13 0x9081803191a0819081938093908191a0a94080a4a072a2818270) = box27825_9_gram9_run0 :=
  box27825_9_gram9_run0_eq

def box27825_9_gram9 : Tree 12 := .close 13 0x9081803191a0819081938093908191a0a94080a4a072a2818270
private theorem box27825_9_gram9_checked : box27825_9_gram9.checkToFrom row27825Orientation.signs (fun _ => false) box27825_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box27825_9_gram9_run (by decide +kernel)

def box27825_9_gram5 : Tree 12 := .split 0 0x0 0 7 (68367291040059) box27825_9_gram6 box27825_9_gram9
private theorem box27825_9_gram5_checked : box27825_9_gram5.checkToFrom row27825Orientation.signs (fun _ => false) box27825_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27825_9_gram5_run box27825_9_gram5_left_eq box27825_9_gram5_right_eq box27825_9_gram6_checked box27825_9_gram9_checked

def box27825_9_gram1 : Tree 12 := .split 0 0x0 0 8 (117528569079968) box27825_9_gram2 box27825_9_gram5
private theorem box27825_9_gram1_checked : box27825_9_gram1.checkToFrom row27825Orientation.signs (fun _ => false) box27825_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27825_9_gram1_run box27825_9_gram1_left_eq box27825_9_gram1_right_eq box27825_9_gram2_checked box27825_9_gram5_checked

private theorem box27825_9_gram10_run : box27825_9_gram0_right.bind (run row27825Orientation.signs 0 0x0) = box27825_9_gram0_right :=
  run_from_zero row27825Orientation.signs 0 box27825_9_gram0_right

private def box27825_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_9_gram0_right 0 0 0 8 (117528569079968) false).map Grid.toRows)
private def box27825_9_gram10_left : Option (Grid 12) := box27825_9_gram10_leftRows.map Grid.ofRows
private theorem box27825_9_gram10_left_eq : splitChild? row27825Orientation.signs box27825_9_gram0_right 0 0 0 8 (117528569079968) false = box27825_9_gram10_left := by decide +kernel

private def box27825_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_9_gram0_right 0 0 0 8 (117528569079968) true).map Grid.toRows)
private def box27825_9_gram10_right : Option (Grid 12) := box27825_9_gram10_rightRows.map Grid.ofRows
private theorem box27825_9_gram10_right_eq : splitChild? row27825Orientation.signs box27825_9_gram0_right 0 0 0 8 (117528569079968) true = box27825_9_gram10_right := by decide +kernel

private def box27825_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_9_gram10_left.bind (run row27825Orientation.signs 1 0xa081))).map Grid.toRows)
private def box27825_9_gram11_run0 : Option (Grid 12) := box27825_9_gram11_run0Rows.map Grid.ofRows
private theorem box27825_9_gram11_run0_eq : (box27825_9_gram10_left.bind (run row27825Orientation.signs 1 0xa081)) = box27825_9_gram11_run0 := by decide +kernel

private theorem box27825_9_gram11_run : box27825_9_gram10_left.bind (run row27825Orientation.signs 1 0xa081) = box27825_9_gram11_run0 :=
  box27825_9_gram11_run0_eq

private def box27825_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_9_gram11_run0 0 0 0 7 (158467059396349) false).map Grid.toRows)
private def box27825_9_gram11_left : Option (Grid 12) := box27825_9_gram11_leftRows.map Grid.ofRows
private theorem box27825_9_gram11_left_eq : splitChild? row27825Orientation.signs box27825_9_gram11_run0 0 0 0 7 (158467059396349) false = box27825_9_gram11_left := by decide +kernel

private def box27825_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_9_gram11_run0 0 0 0 7 (158467059396349) true).map Grid.toRows)
private def box27825_9_gram11_right : Option (Grid 12) := box27825_9_gram11_rightRows.map Grid.ofRows
private theorem box27825_9_gram11_right_eq : splitChild? row27825Orientation.signs box27825_9_gram11_run0 0 0 0 7 (158467059396349) true = box27825_9_gram11_right := by decide +kernel

private def box27825_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_9_gram11_left.bind (run row27825Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27825_9_gram12_run0 : Option (Grid 12) := box27825_9_gram12_run0Rows.map Grid.ofRows
private theorem box27825_9_gram12_run0_eq : (box27825_9_gram11_left.bind (run row27825Orientation.signs 1 0xa072)) = box27825_9_gram12_run0 := by decide +kernel

private theorem box27825_9_gram12_run : box27825_9_gram11_left.bind (run row27825Orientation.signs 1 0xa072) = box27825_9_gram12_run0 :=
  box27825_9_gram12_run0_eq

def box27825_9_gram12 : Tree 12 := .close 1 0xa072
private theorem box27825_9_gram12_checked : box27825_9_gram12.checkToFrom row27825Orientation.signs (fun _ => false) box27825_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box27825_9_gram12_run (by decide +kernel)

private def box27825_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_9_gram11_right.bind (run row27825Orientation.signs 8 0xa072a281a08170818071719082708170))).map Grid.toRows)
private def box27825_9_gram13_run0 : Option (Grid 12) := box27825_9_gram13_run0Rows.map Grid.ofRows
private theorem box27825_9_gram13_run0_eq : (box27825_9_gram11_right.bind (run row27825Orientation.signs 8 0xa072a281a08170818071719082708170)) = box27825_9_gram13_run0 := by decide +kernel

private theorem box27825_9_gram13_run : box27825_9_gram11_right.bind (run row27825Orientation.signs 8 0xa072a281a08170818071719082708170) = box27825_9_gram13_run0 :=
  box27825_9_gram13_run0_eq

def box27825_9_gram13 : Tree 12 := .close 8 0xa072a281a08170818071719082708170
private theorem box27825_9_gram13_checked : box27825_9_gram13.checkToFrom row27825Orientation.signs (fun _ => false) box27825_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box27825_9_gram13_run (by decide +kernel)

def box27825_9_gram11 : Tree 12 := .split 1 0xa081 0 7 (158467059396349) box27825_9_gram12 box27825_9_gram13
private theorem box27825_9_gram11_checked : box27825_9_gram11.checkToFrom row27825Orientation.signs (fun _ => false) box27825_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box27825_9_gram11_run box27825_9_gram11_left_eq box27825_9_gram11_right_eq box27825_9_gram12_checked box27825_9_gram13_checked

private theorem box27825_9_gram14_run : box27825_9_gram10_right.bind (run row27825Orientation.signs 0 0x0) = box27825_9_gram10_right :=
  run_from_zero row27825Orientation.signs 0 box27825_9_gram10_right

private def box27825_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_9_gram10_right 0 0 0 7 (158467059396349) false).map Grid.toRows)
private def box27825_9_gram14_left : Option (Grid 12) := box27825_9_gram14_leftRows.map Grid.ofRows
private theorem box27825_9_gram14_left_eq : splitChild? row27825Orientation.signs box27825_9_gram10_right 0 0 0 7 (158467059396349) false = box27825_9_gram14_left := by decide +kernel

private def box27825_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_9_gram10_right 0 0 0 7 (158467059396349) true).map Grid.toRows)
private def box27825_9_gram14_right : Option (Grid 12) := box27825_9_gram14_rightRows.map Grid.ofRows
private theorem box27825_9_gram14_right_eq : splitChild? row27825Orientation.signs box27825_9_gram10_right 0 0 0 7 (158467059396349) true = box27825_9_gram14_right := by decide +kernel

private def box27825_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_9_gram14_left.bind (run row27825Orientation.signs 21 0x109880a4a084a0919081a04191a0a1848193a072a281908191a08270a94080a4a072a281827080a4a072))).map Grid.toRows)
private def box27825_9_gram15_run0 : Option (Grid 12) := box27825_9_gram15_run0Rows.map Grid.ofRows
private theorem box27825_9_gram15_run0_eq : (box27825_9_gram14_left.bind (run row27825Orientation.signs 21 0x109880a4a084a0919081a04191a0a1848193a072a281908191a08270a94080a4a072a281827080a4a072)) = box27825_9_gram15_run0 := by decide +kernel

private theorem box27825_9_gram15_run : box27825_9_gram14_left.bind (run row27825Orientation.signs 21 0x109880a4a084a0919081a04191a0a1848193a072a281908191a08270a94080a4a072a281827080a4a072) = box27825_9_gram15_run0 :=
  box27825_9_gram15_run0_eq

def box27825_9_gram15 : Tree 12 := .close 21 0x109880a4a084a0919081a04191a0a1848193a072a281908191a08270a94080a4a072a281827080a4a072
private theorem box27825_9_gram15_checked : box27825_9_gram15.checkToFrom row27825Orientation.signs (fun _ => false) box27825_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box27825_9_gram15_run (by decide +kernel)

private def box27825_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_9_gram14_right.bind (run row27825Orientation.signs 32 0x109390839173807291527052974282a17481a271827192314231732143509150923021307120a2105210321042a721a7a084a07250727481a281a071749071908270))).map Grid.toRows)
private def box27825_9_gram16_run0 : Option (Grid 12) := box27825_9_gram16_run0Rows.map Grid.ofRows
private theorem box27825_9_gram16_run0_eq : (box27825_9_gram14_right.bind (run row27825Orientation.signs 32 0x109390839173807291527052974282a17481a271827192314231732143509150923021307120a2105210321042a721a7a084a07250727481a281a071749071908270)) = box27825_9_gram16_run0 := by decide +kernel

private def box27825_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_9_gram16_run0.bind (run row27825Orientation.signs 1 0x1093))).map Grid.toRows)
private def box27825_9_gram16_run32 : Option (Grid 12) := box27825_9_gram16_run32Rows.map Grid.ofRows
private theorem box27825_9_gram16_run32_eq : (box27825_9_gram16_run0.bind (run row27825Orientation.signs 1 0x1093)) = box27825_9_gram16_run32 := by decide +kernel

private theorem box27825_9_gram16_run : box27825_9_gram14_right.bind (run row27825Orientation.signs 33 0x109390839173807291527052974282a17481a271827192314231732143509150923021307120a2105210321042a721a7a084a07250727481a281a071749071908270) = box27825_9_gram16_run32 :=
  run_from_eq row27825Orientation.signs 32 1 0x109390839173807291527052974282a17481a271827192314231732143509150923021307120a2105210321042a721a7a084a07250727481a281a071749071908270 box27825_9_gram16_run0_eq (box27825_9_gram16_run32_eq)

def box27825_9_gram16 : Tree 12 := .close 33 0x109390839173807291527052974282a17481a271827192314231732143509150923021307120a2105210321042a721a7a084a07250727481a281a071749071908270
private theorem box27825_9_gram16_checked : box27825_9_gram16.checkToFrom row27825Orientation.signs (fun _ => false) box27825_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box27825_9_gram16_run (by decide +kernel)

def box27825_9_gram14 : Tree 12 := .split 0 0x0 0 7 (158467059396349) box27825_9_gram15 box27825_9_gram16
private theorem box27825_9_gram14_checked : box27825_9_gram14.checkToFrom row27825Orientation.signs (fun _ => false) box27825_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box27825_9_gram14_run box27825_9_gram14_left_eq box27825_9_gram14_right_eq box27825_9_gram15_checked box27825_9_gram16_checked

def box27825_9_gram10 : Tree 12 := .split 0 0x0 0 8 (117528569079968) box27825_9_gram11 box27825_9_gram14
private theorem box27825_9_gram10_checked : box27825_9_gram10.checkToFrom row27825Orientation.signs (fun _ => false) box27825_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27825_9_gram10_run box27825_9_gram10_left_eq box27825_9_gram10_right_eq box27825_9_gram11_checked box27825_9_gram14_checked

def box27825_9_gram0 : Tree 12 := .split 14 0x3210a2812150a341a04150212150a984a184918491b3b15270528271 0 7 (113417175218204) box27825_9_gram1 box27825_9_gram10
private theorem box27825_9_gram0_checked : box27825_9_gram0.checkToFrom row27825Orientation.signs (fun _ => false) box27825_9_start = true :=
  Tree.checkToFrom_split_eq box27825_9_gram0_run box27825_9_gram0_left_eq box27825_9_gram0_right_eq box27825_9_gram1_checked box27825_9_gram10_checked

def box27825_9 : CoherenceTree 12 := .box box27825_9_gram0

theorem box27825_9_checked : box27825_9.withAngles row27825Pattern row27825Orientation.signs row27825Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27825Pattern) (s := row27825Orientation.signs) (cuts := row27825Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27825_9_gram0)
    box27825_9_start_eq box27825_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
