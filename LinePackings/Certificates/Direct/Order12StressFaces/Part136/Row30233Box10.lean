module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30233 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30233_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30233Pattern row30233Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box30233_10_start : Option (Grid 12) := box30233_10_startRows.map Grid.ofRows
private theorem box30233_10_start_eq : (some (angleStart row30233Pattern row30233Cuts (207482242207841, 207851678114774))) = box30233_10_start := by decide +kernel

private def box30233_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_start.bind (run row30233Orientation.signs 4 0x3140a38660724031))).map Grid.toRows)
private def box30233_10_gram0_run0 : Option (Grid 12) := box30233_10_gram0_run0Rows.map Grid.ofRows
private theorem box30233_10_gram0_run0_eq : (box30233_10_start.bind (run row30233Orientation.signs 4 0x3140a38660724031)) = box30233_10_gram0_run0 := by decide +kernel

private theorem box30233_10_gram0_run : box30233_10_start.bind (run row30233Orientation.signs 4 0x3140a38660724031) = box30233_10_gram0_run0 :=
  box30233_10_gram0_run0_eq

private def box30233_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram0_run0 0 0 0 6 (130641247215582) false).map Grid.toRows)
private def box30233_10_gram0_left : Option (Grid 12) := box30233_10_gram0_leftRows.map Grid.ofRows
private theorem box30233_10_gram0_left_eq : splitChild? row30233Orientation.signs box30233_10_gram0_run0 0 0 0 6 (130641247215582) false = box30233_10_gram0_left := by decide +kernel

private def box30233_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram0_run0 0 0 0 6 (130641247215582) true).map Grid.toRows)
private def box30233_10_gram0_right : Option (Grid 12) := box30233_10_gram0_rightRows.map Grid.ofRows
private theorem box30233_10_gram0_right_eq : splitChild? row30233Orientation.signs box30233_10_gram0_run0 0 0 0 6 (130641247215582) true = box30233_10_gram0_right := by decide +kernel

private def box30233_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_gram0_left.bind (run row30233Orientation.signs 3 0xa063a3623260))).map Grid.toRows)
private def box30233_10_gram1_run0 : Option (Grid 12) := box30233_10_gram1_run0Rows.map Grid.ofRows
private theorem box30233_10_gram1_run0_eq : (box30233_10_gram0_left.bind (run row30233Orientation.signs 3 0xa063a3623260)) = box30233_10_gram1_run0 := by decide +kernel

private theorem box30233_10_gram1_run : box30233_10_gram0_left.bind (run row30233Orientation.signs 3 0xa063a3623260) = box30233_10_gram1_run0 :=
  box30233_10_gram1_run0_eq

private def box30233_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram1_run0 0 0 1 3 (80900397915429) false).map Grid.toRows)
private def box30233_10_gram1_left : Option (Grid 12) := box30233_10_gram1_leftRows.map Grid.ofRows
private theorem box30233_10_gram1_left_eq : splitChild? row30233Orientation.signs box30233_10_gram1_run0 0 0 1 3 (80900397915429) false = box30233_10_gram1_left := by decide +kernel

private def box30233_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram1_run0 0 0 1 3 (80900397915429) true).map Grid.toRows)
private def box30233_10_gram1_right : Option (Grid 12) := box30233_10_gram1_rightRows.map Grid.ofRows
private theorem box30233_10_gram1_right_eq : splitChild? row30233Orientation.signs box30233_10_gram1_run0 0 0 1 3 (80900397915429) true = box30233_10_gram1_right := by decide +kernel

private theorem box30233_10_gram2_run : box30233_10_gram1_left.bind (run row30233Orientation.signs 0 0x0) = box30233_10_gram1_left :=
  run_from_zero row30233Orientation.signs 0 box30233_10_gram1_left

private def box30233_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram1_left 0 0 0 6 (92036031765986) false).map Grid.toRows)
private def box30233_10_gram2_left : Option (Grid 12) := box30233_10_gram2_leftRows.map Grid.ofRows
private theorem box30233_10_gram2_left_eq : splitChild? row30233Orientation.signs box30233_10_gram1_left 0 0 0 6 (92036031765986) false = box30233_10_gram2_left := by decide +kernel

private def box30233_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram1_left 0 0 0 6 (92036031765986) true).map Grid.toRows)
private def box30233_10_gram2_right : Option (Grid 12) := box30233_10_gram2_rightRows.map Grid.ofRows
private theorem box30233_10_gram2_right_eq : splitChild? row30233Orientation.signs box30233_10_gram1_left 0 0 0 6 (92036031765986) true = box30233_10_gram2_right := by decide +kernel

private def box30233_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_gram2_left.bind (run row30233Orientation.signs 14 0xb18381b08130b31080a6b083a67080a6a086a072a062a06380637063))).map Grid.toRows)
private def box30233_10_gram3_run0 : Option (Grid 12) := box30233_10_gram3_run0Rows.map Grid.ofRows
private theorem box30233_10_gram3_run0_eq : (box30233_10_gram2_left.bind (run row30233Orientation.signs 14 0xb18381b08130b31080a6b083a67080a6a086a072a062a06380637063)) = box30233_10_gram3_run0 := by decide +kernel

private theorem box30233_10_gram3_run : box30233_10_gram2_left.bind (run row30233Orientation.signs 14 0xb18381b08130b31080a6b083a67080a6a086a072a062a06380637063) = box30233_10_gram3_run0 :=
  box30233_10_gram3_run0_eq

def box30233_10_gram3 : Tree 12 := .close 14 0xb18381b08130b31080a6b083a67080a6a086a072a062a06380637063
private theorem box30233_10_gram3_checked : box30233_10_gram3.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box30233_10_gram3_run (by decide +kernel)

private def box30233_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_gram2_right.bind (run row30233Orientation.signs 7 0xb083813080a6a083a07280a6a062))).map Grid.toRows)
private def box30233_10_gram4_run0 : Option (Grid 12) := box30233_10_gram4_run0Rows.map Grid.ofRows
private theorem box30233_10_gram4_run0_eq : (box30233_10_gram2_right.bind (run row30233Orientation.signs 7 0xb083813080a6a083a07280a6a062)) = box30233_10_gram4_run0 := by decide +kernel

private theorem box30233_10_gram4_run : box30233_10_gram2_right.bind (run row30233Orientation.signs 7 0xb083813080a6a083a07280a6a062) = box30233_10_gram4_run0 :=
  box30233_10_gram4_run0_eq

private def box30233_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram4_run0 0 0 1 3 (52653058389839) false).map Grid.toRows)
private def box30233_10_gram4_left : Option (Grid 12) := box30233_10_gram4_leftRows.map Grid.ofRows
private theorem box30233_10_gram4_left_eq : splitChild? row30233Orientation.signs box30233_10_gram4_run0 0 0 1 3 (52653058389839) false = box30233_10_gram4_left := by decide +kernel

private def box30233_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram4_run0 0 0 1 3 (52653058389839) true).map Grid.toRows)
private def box30233_10_gram4_right : Option (Grid 12) := box30233_10_gram4_rightRows.map Grid.ofRows
private theorem box30233_10_gram4_right_eq : splitChild? row30233Orientation.signs box30233_10_gram4_run0 0 0 1 3 (52653058389839) true = box30233_10_gram4_right := by decide +kernel

private def box30233_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_gram4_left.bind (run row30233Orientation.signs 4 0xb183b39181b09143))).map Grid.toRows)
private def box30233_10_gram5_run0 : Option (Grid 12) := box30233_10_gram5_run0Rows.map Grid.ofRows
private theorem box30233_10_gram5_run0_eq : (box30233_10_gram4_left.bind (run row30233Orientation.signs 4 0xb183b39181b09143)) = box30233_10_gram5_run0 := by decide +kernel

private theorem box30233_10_gram5_run : box30233_10_gram4_left.bind (run row30233Orientation.signs 4 0xb183b39181b09143) = box30233_10_gram5_run0 :=
  box30233_10_gram5_run0_eq

def box30233_10_gram5 : Tree 12 := .close 4 0xb183b39181b09143
private theorem box30233_10_gram5_checked : box30233_10_gram5.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box30233_10_gram5_run (by decide +kernel)

private def box30233_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_gram4_right.bind (run row30233Orientation.signs 2 0xb1838130))).map Grid.toRows)
private def box30233_10_gram6_run0 : Option (Grid 12) := box30233_10_gram6_run0Rows.map Grid.ofRows
private theorem box30233_10_gram6_run0_eq : (box30233_10_gram4_right.bind (run row30233Orientation.signs 2 0xb1838130)) = box30233_10_gram6_run0 := by decide +kernel

private theorem box30233_10_gram6_run : box30233_10_gram4_right.bind (run row30233Orientation.signs 2 0xb1838130) = box30233_10_gram6_run0 :=
  box30233_10_gram6_run0_eq

def box30233_10_gram6 : Tree 12 := .close 2 0xb1838130
private theorem box30233_10_gram6_checked : box30233_10_gram6.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box30233_10_gram6_run (by decide +kernel)

def box30233_10_gram4 : Tree 12 := .split 7 0xb083813080a6a083a07280a6a062 1 3 (52653058389839) box30233_10_gram5 box30233_10_gram6
private theorem box30233_10_gram4_checked : box30233_10_gram4.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box30233_10_gram4_run box30233_10_gram4_left_eq box30233_10_gram4_right_eq box30233_10_gram5_checked box30233_10_gram6_checked

def box30233_10_gram2 : Tree 12 := .split 0 0x0 0 6 (92036031765986) box30233_10_gram3 box30233_10_gram4
private theorem box30233_10_gram2_checked : box30233_10_gram2.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box30233_10_gram2_run box30233_10_gram2_left_eq box30233_10_gram2_right_eq box30233_10_gram3_checked box30233_10_gram4_checked

private def box30233_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_gram1_right.bind (run row30233Orientation.signs 23 0x10a2a072a162a062a261a62121306120321021a6a18661533260813061205310806360a2a152a052502121303210))).map Grid.toRows)
private def box30233_10_gram7_run0 : Option (Grid 12) := box30233_10_gram7_run0Rows.map Grid.ofRows
private theorem box30233_10_gram7_run0_eq : (box30233_10_gram1_right.bind (run row30233Orientation.signs 23 0x10a2a072a162a062a261a62121306120321021a6a18661533260813061205310806360a2a152a052502121303210)) = box30233_10_gram7_run0 := by decide +kernel

private theorem box30233_10_gram7_run : box30233_10_gram1_right.bind (run row30233Orientation.signs 23 0x10a2a072a162a062a261a62121306120321021a6a18661533260813061205310806360a2a152a052502121303210) = box30233_10_gram7_run0 :=
  box30233_10_gram7_run0_eq

def box30233_10_gram7 : Tree 12 := .close 23 0x10a2a072a162a062a261a62121306120321021a6a18661533260813061205310806360a2a152a052502121303210
private theorem box30233_10_gram7_checked : box30233_10_gram7.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box30233_10_gram7_run (by decide +kernel)

def box30233_10_gram1 : Tree 12 := .split 3 0xa063a3623260 1 3 (80900397915429) box30233_10_gram2 box30233_10_gram7
private theorem box30233_10_gram1_checked : box30233_10_gram1.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30233_10_gram1_run box30233_10_gram1_left_eq box30233_10_gram1_right_eq box30233_10_gram2_checked box30233_10_gram7_checked

private def box30233_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_gram0_right.bind (run row30233Orientation.signs 2 0x32705062))).map Grid.toRows)
private def box30233_10_gram8_run0 : Option (Grid 12) := box30233_10_gram8_run0Rows.map Grid.ofRows
private theorem box30233_10_gram8_run0_eq : (box30233_10_gram0_right.bind (run row30233Orientation.signs 2 0x32705062)) = box30233_10_gram8_run0 := by decide +kernel

private theorem box30233_10_gram8_run : box30233_10_gram0_right.bind (run row30233Orientation.signs 2 0x32705062) = box30233_10_gram8_run0 :=
  box30233_10_gram8_run0_eq

private def box30233_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram8_run0 0 0 1 3 (80900397915429) false).map Grid.toRows)
private def box30233_10_gram8_left : Option (Grid 12) := box30233_10_gram8_leftRows.map Grid.ofRows
private theorem box30233_10_gram8_left_eq : splitChild? row30233Orientation.signs box30233_10_gram8_run0 0 0 1 3 (80900397915429) false = box30233_10_gram8_left := by decide +kernel

private def box30233_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram8_run0 0 0 1 3 (80900397915429) true).map Grid.toRows)
private def box30233_10_gram8_right : Option (Grid 12) := box30233_10_gram8_rightRows.map Grid.ofRows
private theorem box30233_10_gram8_right_eq : splitChild? row30233Orientation.signs box30233_10_gram8_run0 0 0 1 3 (80900397915429) true = box30233_10_gram8_right := by decide +kernel

private theorem box30233_10_gram9_run : box30233_10_gram8_left.bind (run row30233Orientation.signs 0 0x0) = box30233_10_gram8_left :=
  run_from_zero row30233Orientation.signs 0 box30233_10_gram8_left

private def box30233_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram8_left 0 0 0 6 (169246462665178) false).map Grid.toRows)
private def box30233_10_gram9_left : Option (Grid 12) := box30233_10_gram9_leftRows.map Grid.ofRows
private theorem box30233_10_gram9_left_eq : splitChild? row30233Orientation.signs box30233_10_gram8_left 0 0 0 6 (169246462665178) false = box30233_10_gram9_left := by decide +kernel

private def box30233_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram8_left 0 0 0 6 (169246462665178) true).map Grid.toRows)
private def box30233_10_gram9_right : Option (Grid 12) := box30233_10_gram9_rightRows.map Grid.ofRows
private theorem box30233_10_gram9_right_eq : splitChild? row30233Orientation.signs box30233_10_gram8_left 0 0 0 6 (169246462665178) true = box30233_10_gram9_right := by decide +kernel

private def box30233_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_gram9_left.bind (run row30233Orientation.signs 18 0xb18381b08130b310b08380a6a083a67060a780a6a362a0623270a076a0637063a3623260))).map Grid.toRows)
private def box30233_10_gram10_run0 : Option (Grid 12) := box30233_10_gram10_run0Rows.map Grid.ofRows
private theorem box30233_10_gram10_run0_eq : (box30233_10_gram9_left.bind (run row30233Orientation.signs 18 0xb18381b08130b310b08380a6a083a67060a780a6a362a0623270a076a0637063a3623260)) = box30233_10_gram10_run0 := by decide +kernel

private theorem box30233_10_gram10_run : box30233_10_gram9_left.bind (run row30233Orientation.signs 18 0xb18381b08130b310b08380a6a083a67060a780a6a362a0623270a076a0637063a3623260) = box30233_10_gram10_run0 :=
  box30233_10_gram10_run0_eq

def box30233_10_gram10 : Tree 12 := .close 18 0xb18381b08130b310b08380a6a083a67060a780a6a362a0623270a076a0637063a3623260
private theorem box30233_10_gram10_checked : box30233_10_gram10.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box30233_10_gram10_run (by decide +kernel)

private def box30233_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_gram9_right.bind (run row30233Orientation.signs 2 0x32707063))).map Grid.toRows)
private def box30233_10_gram11_run0 : Option (Grid 12) := box30233_10_gram11_run0Rows.map Grid.ofRows
private theorem box30233_10_gram11_run0_eq : (box30233_10_gram9_right.bind (run row30233Orientation.signs 2 0x32707063)) = box30233_10_gram11_run0 := by decide +kernel

private theorem box30233_10_gram11_run : box30233_10_gram9_right.bind (run row30233Orientation.signs 2 0x32707063) = box30233_10_gram11_run0 :=
  box30233_10_gram11_run0_eq

private def box30233_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram11_run0 0 0 1 3 (52653058389839) false).map Grid.toRows)
private def box30233_10_gram11_left : Option (Grid 12) := box30233_10_gram11_leftRows.map Grid.ofRows
private theorem box30233_10_gram11_left_eq : splitChild? row30233Orientation.signs box30233_10_gram11_run0 0 0 1 3 (52653058389839) false = box30233_10_gram11_left := by decide +kernel

private def box30233_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram11_run0 0 0 1 3 (52653058389839) true).map Grid.toRows)
private def box30233_10_gram11_right : Option (Grid 12) := box30233_10_gram11_rightRows.map Grid.ofRows
private theorem box30233_10_gram11_right_eq : splitChild? row30233Orientation.signs box30233_10_gram11_run0 0 0 1 3 (52653058389839) true = box30233_10_gram11_right := by decide +kernel

private theorem box30233_10_gram12_run : box30233_10_gram11_left.bind (run row30233Orientation.signs 0 0x0) = box30233_10_gram11_left :=
  run_from_zero row30233Orientation.signs 0 box30233_10_gram11_left

private def box30233_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram11_left 0 0 0 6 (188549070389976) false).map Grid.toRows)
private def box30233_10_gram12_left : Option (Grid 12) := box30233_10_gram12_leftRows.map Grid.ofRows
private theorem box30233_10_gram12_left_eq : splitChild? row30233Orientation.signs box30233_10_gram11_left 0 0 0 6 (188549070389976) false = box30233_10_gram12_left := by decide +kernel

private def box30233_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram11_left 0 0 0 6 (188549070389976) true).map Grid.toRows)
private def box30233_10_gram12_right : Option (Grid 12) := box30233_10_gram12_rightRows.map Grid.ofRows
private theorem box30233_10_gram12_right_eq : splitChild? row30233Orientation.signs box30233_10_gram11_left 0 0 0 6 (188549070389976) true = box30233_10_gram12_right := by decide +kernel

private def box30233_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_gram12_left.bind (run row30233Orientation.signs 8 0x30a2a372a362a0623270a07670633260))).map Grid.toRows)
private def box30233_10_gram13_run0 : Option (Grid 12) := box30233_10_gram13_run0Rows.map Grid.ofRows
private theorem box30233_10_gram13_run0_eq : (box30233_10_gram12_left.bind (run row30233Orientation.signs 8 0x30a2a372a362a0623270a07670633260)) = box30233_10_gram13_run0 := by decide +kernel

private theorem box30233_10_gram13_run : box30233_10_gram12_left.bind (run row30233Orientation.signs 8 0x30a2a372a362a0623270a07670633260) = box30233_10_gram13_run0 :=
  box30233_10_gram13_run0_eq

def box30233_10_gram13 : Tree 12 := .close 8 0x30a2a372a362a0623270a07670633260
private theorem box30233_10_gram13_checked : box30233_10_gram13.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box30233_10_gram13_run (by decide +kernel)

private def box30233_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_gram12_right.bind (run row30233Orientation.signs 8 0xa051a12050a2a0622130a086a0763260))).map Grid.toRows)
private def box30233_10_gram14_run0 : Option (Grid 12) := box30233_10_gram14_run0Rows.map Grid.ofRows
private theorem box30233_10_gram14_run0_eq : (box30233_10_gram12_right.bind (run row30233Orientation.signs 8 0xa051a12050a2a0622130a086a0763260)) = box30233_10_gram14_run0 := by decide +kernel

private theorem box30233_10_gram14_run : box30233_10_gram12_right.bind (run row30233Orientation.signs 8 0xa051a12050a2a0622130a086a0763260) = box30233_10_gram14_run0 :=
  box30233_10_gram14_run0_eq

def box30233_10_gram14 : Tree 12 := .close 8 0xa051a12050a2a0622130a086a0763260
private theorem box30233_10_gram14_checked : box30233_10_gram14.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box30233_10_gram14_run (by decide +kernel)

def box30233_10_gram12 : Tree 12 := .split 0 0x0 0 6 (188549070389976) box30233_10_gram13 box30233_10_gram14
private theorem box30233_10_gram12_checked : box30233_10_gram12.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box30233_10_gram12_run box30233_10_gram12_left_eq box30233_10_gram12_right_eq box30233_10_gram13_checked box30233_10_gram14_checked

private def box30233_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_gram11_right.bind (run row30233Orientation.signs 5 0x42704230914340312130))).map Grid.toRows)
private def box30233_10_gram15_run0 : Option (Grid 12) := box30233_10_gram15_run0Rows.map Grid.ofRows
private theorem box30233_10_gram15_run0_eq : (box30233_10_gram11_right.bind (run row30233Orientation.signs 5 0x42704230914340312130)) = box30233_10_gram15_run0 := by decide +kernel

private theorem box30233_10_gram15_run : box30233_10_gram11_right.bind (run row30233Orientation.signs 5 0x42704230914340312130) = box30233_10_gram15_run0 :=
  box30233_10_gram15_run0_eq

private def box30233_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram15_run0 0 0 0 6 (188549070389976) false).map Grid.toRows)
private def box30233_10_gram15_left : Option (Grid 12) := box30233_10_gram15_leftRows.map Grid.ofRows
private theorem box30233_10_gram15_left_eq : splitChild? row30233Orientation.signs box30233_10_gram15_run0 0 0 0 6 (188549070389976) false = box30233_10_gram15_left := by decide +kernel

private def box30233_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram15_run0 0 0 0 6 (188549070389976) true).map Grid.toRows)
private def box30233_10_gram15_right : Option (Grid 12) := box30233_10_gram15_rightRows.map Grid.ofRows
private theorem box30233_10_gram15_right_eq : splitChild? row30233Orientation.signs box30233_10_gram15_run0 0 0 0 6 (188549070389976) true = box30233_10_gram15_right := by decide +kernel

private def box30233_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_gram15_left.bind (run row30233Orientation.signs 8 0x30a2a372a362a0623270a07670633260))).map Grid.toRows)
private def box30233_10_gram16_run0 : Option (Grid 12) := box30233_10_gram16_run0Rows.map Grid.ofRows
private theorem box30233_10_gram16_run0_eq : (box30233_10_gram15_left.bind (run row30233Orientation.signs 8 0x30a2a372a362a0623270a07670633260)) = box30233_10_gram16_run0 := by decide +kernel

private theorem box30233_10_gram16_run : box30233_10_gram15_left.bind (run row30233Orientation.signs 8 0x30a2a372a362a0623270a07670633260) = box30233_10_gram16_run0 :=
  box30233_10_gram16_run0_eq

def box30233_10_gram16 : Tree 12 := .close 8 0x30a2a372a362a0623270a07670633260
private theorem box30233_10_gram16_checked : box30233_10_gram16.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box30233_10_gram16_run (by decide +kernel)

private def box30233_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_gram15_right.bind (run row30233Orientation.signs 11 0x30a2a372a362a062a3423270a0764293706392313260))).map Grid.toRows)
private def box30233_10_gram17_run0 : Option (Grid 12) := box30233_10_gram17_run0Rows.map Grid.ofRows
private theorem box30233_10_gram17_run0_eq : (box30233_10_gram15_right.bind (run row30233Orientation.signs 11 0x30a2a372a362a062a3423270a0764293706392313260)) = box30233_10_gram17_run0 := by decide +kernel

private theorem box30233_10_gram17_run : box30233_10_gram15_right.bind (run row30233Orientation.signs 11 0x30a2a372a362a062a3423270a0764293706392313260) = box30233_10_gram17_run0 :=
  box30233_10_gram17_run0_eq

def box30233_10_gram17 : Tree 12 := .close 11 0x30a2a372a362a062a3423270a0764293706392313260
private theorem box30233_10_gram17_checked : box30233_10_gram17.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box30233_10_gram17_run (by decide +kernel)

def box30233_10_gram15 : Tree 12 := .split 5 0x42704230914340312130 0 6 (188549070389976) box30233_10_gram16 box30233_10_gram17
private theorem box30233_10_gram15_checked : box30233_10_gram15.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box30233_10_gram15_run box30233_10_gram15_left_eq box30233_10_gram15_right_eq box30233_10_gram16_checked box30233_10_gram17_checked

def box30233_10_gram11 : Tree 12 := .split 2 0x32707063 1 3 (52653058389839) box30233_10_gram12 box30233_10_gram15
private theorem box30233_10_gram11_checked : box30233_10_gram11.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box30233_10_gram11_run box30233_10_gram11_left_eq box30233_10_gram11_right_eq box30233_10_gram12_checked box30233_10_gram15_checked

def box30233_10_gram9 : Tree 12 := .split 0 0x0 0 6 (169246462665178) box30233_10_gram10 box30233_10_gram11
private theorem box30233_10_gram9_checked : box30233_10_gram9.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box30233_10_gram9_run box30233_10_gram9_left_eq box30233_10_gram9_right_eq box30233_10_gram10_checked box30233_10_gram11_checked

private def box30233_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_gram8_right.bind (run row30233Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box30233_10_gram18_run0 : Option (Grid 12) := box30233_10_gram18_run0Rows.map Grid.ofRows
private theorem box30233_10_gram18_run0_eq : (box30233_10_gram8_right.bind (run row30233Orientation.signs 2 0x50212130)) = box30233_10_gram18_run0 := by decide +kernel

private theorem box30233_10_gram18_run : box30233_10_gram8_right.bind (run row30233Orientation.signs 2 0x50212130) = box30233_10_gram18_run0 :=
  box30233_10_gram18_run0_eq

private def box30233_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram18_run0 0 0 0 6 (169246462665178) false).map Grid.toRows)
private def box30233_10_gram18_left : Option (Grid 12) := box30233_10_gram18_leftRows.map Grid.ofRows
private theorem box30233_10_gram18_left_eq : splitChild? row30233Orientation.signs box30233_10_gram18_run0 0 0 0 6 (169246462665178) false = box30233_10_gram18_left := by decide +kernel

private def box30233_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_10_gram18_run0 0 0 0 6 (169246462665178) true).map Grid.toRows)
private def box30233_10_gram18_right : Option (Grid 12) := box30233_10_gram18_rightRows.map Grid.ofRows
private theorem box30233_10_gram18_right_eq : splitChild? row30233Orientation.signs box30233_10_gram18_run0 0 0 0 6 (169246462665178) true = box30233_10_gram18_right := by decide +kernel

private def box30233_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_gram18_left.bind (run row30233Orientation.signs 19 0xa051502121502130a12050a77063a062a1526052502132702130752032a7a0637063a3623260))).map Grid.toRows)
private def box30233_10_gram19_run0 : Option (Grid 12) := box30233_10_gram19_run0Rows.map Grid.ofRows
private theorem box30233_10_gram19_run0_eq : (box30233_10_gram18_left.bind (run row30233Orientation.signs 19 0xa051502121502130a12050a77063a062a1526052502132702130752032a7a0637063a3623260)) = box30233_10_gram19_run0 := by decide +kernel

private theorem box30233_10_gram19_run : box30233_10_gram18_left.bind (run row30233Orientation.signs 19 0xa051502121502130a12050a77063a062a1526052502132702130752032a7a0637063a3623260) = box30233_10_gram19_run0 :=
  box30233_10_gram19_run0_eq

def box30233_10_gram19 : Tree 12 := .close 19 0xa051502121502130a12050a77063a062a1526052502132702130752032a7a0637063a3623260
private theorem box30233_10_gram19_checked : box30233_10_gram19.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box30233_10_gram19_run (by decide +kernel)

private def box30233_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_10_gram18_right.bind (run row30233Orientation.signs 25 0x60a2a0626052a0515021215021303270a07670635062a1526052502121502130652050625021327021506520706350626520))).map Grid.toRows)
private def box30233_10_gram20_run0 : Option (Grid 12) := box30233_10_gram20_run0Rows.map Grid.ofRows
private theorem box30233_10_gram20_run0_eq : (box30233_10_gram18_right.bind (run row30233Orientation.signs 25 0x60a2a0626052a0515021215021303270a07670635062a1526052502121502130652050625021327021506520706350626520)) = box30233_10_gram20_run0 := by decide +kernel

private theorem box30233_10_gram20_run : box30233_10_gram18_right.bind (run row30233Orientation.signs 25 0x60a2a0626052a0515021215021303270a07670635062a1526052502121502130652050625021327021506520706350626520) = box30233_10_gram20_run0 :=
  box30233_10_gram20_run0_eq

def box30233_10_gram20 : Tree 12 := .close 25 0x60a2a0626052a0515021215021303270a07670635062a1526052502121502130652050625021327021506520706350626520
private theorem box30233_10_gram20_checked : box30233_10_gram20.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box30233_10_gram20_run (by decide +kernel)

def box30233_10_gram18 : Tree 12 := .split 2 0x50212130 0 6 (169246462665178) box30233_10_gram19 box30233_10_gram20
private theorem box30233_10_gram18_checked : box30233_10_gram18.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box30233_10_gram18_run box30233_10_gram18_left_eq box30233_10_gram18_right_eq box30233_10_gram19_checked box30233_10_gram20_checked

def box30233_10_gram8 : Tree 12 := .split 2 0x32705062 1 3 (80900397915429) box30233_10_gram9 box30233_10_gram18
private theorem box30233_10_gram8_checked : box30233_10_gram8.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30233_10_gram8_run box30233_10_gram8_left_eq box30233_10_gram8_right_eq box30233_10_gram9_checked box30233_10_gram18_checked

def box30233_10_gram0 : Tree 12 := .split 4 0x3140a38660724031 0 6 (130641247215582) box30233_10_gram1 box30233_10_gram8
private theorem box30233_10_gram0_checked : box30233_10_gram0.checkToFrom row30233Orientation.signs (fun _ => false) box30233_10_start = true :=
  Tree.checkToFrom_split_eq box30233_10_gram0_run box30233_10_gram0_left_eq box30233_10_gram0_right_eq box30233_10_gram1_checked box30233_10_gram8_checked

def box30233_10 : CoherenceTree 12 := .box box30233_10_gram0

theorem box30233_10_checked : box30233_10.withAngles row30233Pattern row30233Orientation.signs row30233Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30233Pattern) (s := row30233Orientation.signs) (cuts := row30233Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30233_10_gram0)
    box30233_10_start_eq box30233_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
