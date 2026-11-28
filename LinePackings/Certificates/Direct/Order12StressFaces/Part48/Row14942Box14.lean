module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14942 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14942_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14942Pattern row14942Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box14942_14_start : Option (Grid 12) := box14942_14_startRows.map Grid.ofRows
private theorem box14942_14_start_eq : (some (angleStart row14942Pattern row14942Cuts (208959985835573, 209329421742506))) = box14942_14_start := by decide +kernel

private def box14942_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_14_start.bind (run row14942Orientation.signs 6 0x213082a542a532a5b0734253))).map Grid.toRows)
private def box14942_14_gram0_run0 : Option (Grid 12) := box14942_14_gram0_run0Rows.map Grid.ofRows
private theorem box14942_14_gram0_run0_eq : (box14942_14_start.bind (run row14942Orientation.signs 6 0x213082a542a532a5b0734253)) = box14942_14_gram0_run0 := by decide +kernel

private theorem box14942_14_gram0_run : box14942_14_start.bind (run row14942Orientation.signs 6 0x213082a542a532a5b0734253) = box14942_14_gram0_run0 :=
  box14942_14_gram0_run0_eq

private def box14942_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram0_run0 0 0 3 4 (114015544846834) false).map Grid.toRows)
private def box14942_14_gram0_left : Option (Grid 12) := box14942_14_gram0_leftRows.map Grid.ofRows
private theorem box14942_14_gram0_left_eq : splitChild? row14942Orientation.signs box14942_14_gram0_run0 0 0 3 4 (114015544846834) false = box14942_14_gram0_left := by decide +kernel

private def box14942_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram0_run0 0 0 3 4 (114015544846834) true).map Grid.toRows)
private def box14942_14_gram0_right : Option (Grid 12) := box14942_14_gram0_rightRows.map Grid.ofRows
private theorem box14942_14_gram0_right_eq : splitChild? row14942Orientation.signs box14942_14_gram0_run0 0 0 3 4 (114015544846834) true = box14942_14_gram0_right := by decide +kernel

private theorem box14942_14_gram1_run : box14942_14_gram0_left.bind (run row14942Orientation.signs 0 0x0) = box14942_14_gram0_left :=
  run_from_zero row14942Orientation.signs 0 box14942_14_gram0_left

private def box14942_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram0_left 0 0 3 4 (71396953552772) false).map Grid.toRows)
private def box14942_14_gram1_left : Option (Grid 12) := box14942_14_gram1_leftRows.map Grid.ofRows
private theorem box14942_14_gram1_left_eq : splitChild? row14942Orientation.signs box14942_14_gram0_left 0 0 3 4 (71396953552772) false = box14942_14_gram1_left := by decide +kernel

private def box14942_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram0_left 0 0 3 4 (71396953552772) true).map Grid.toRows)
private def box14942_14_gram1_right : Option (Grid 12) := box14942_14_gram1_rightRows.map Grid.ofRows
private theorem box14942_14_gram1_right_eq : splitChild? row14942Orientation.signs box14942_14_gram0_left 0 0 3 4 (71396953552772) true = box14942_14_gram1_right := by decide +kernel

private theorem box14942_14_gram2_run : box14942_14_gram1_left.bind (run row14942Orientation.signs 0 0x0) = box14942_14_gram1_left :=
  run_from_zero row14942Orientation.signs 0 box14942_14_gram1_left

private def box14942_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram1_left 0 0 1 7 (54180415783051) false).map Grid.toRows)
private def box14942_14_gram2_left : Option (Grid 12) := box14942_14_gram2_leftRows.map Grid.ofRows
private theorem box14942_14_gram2_left_eq : splitChild? row14942Orientation.signs box14942_14_gram1_left 0 0 1 7 (54180415783051) false = box14942_14_gram2_left := by decide +kernel

private def box14942_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram1_left 0 0 1 7 (54180415783051) true).map Grid.toRows)
private def box14942_14_gram2_right : Option (Grid 12) := box14942_14_gram2_rightRows.map Grid.ofRows
private theorem box14942_14_gram2_right_eq : splitChild? row14942Orientation.signs box14942_14_gram1_left 0 0 1 7 (54180415783051) true = box14942_14_gram2_right := by decide +kernel

private theorem box14942_14_gram3_run : box14942_14_gram2_left.bind (run row14942Orientation.signs 0 0x0) = box14942_14_gram2_left :=
  run_from_zero row14942Orientation.signs 0 box14942_14_gram2_left

private def box14942_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram2_left 0 0 3 4 (50087657905741) false).map Grid.toRows)
private def box14942_14_gram3_left : Option (Grid 12) := box14942_14_gram3_leftRows.map Grid.ofRows
private theorem box14942_14_gram3_left_eq : splitChild? row14942Orientation.signs box14942_14_gram2_left 0 0 3 4 (50087657905741) false = box14942_14_gram3_left := by decide +kernel

private def box14942_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram2_left 0 0 3 4 (50087657905741) true).map Grid.toRows)
private def box14942_14_gram3_right : Option (Grid 12) := box14942_14_gram3_rightRows.map Grid.ofRows
private theorem box14942_14_gram3_right_eq : splitChild? row14942Orientation.signs box14942_14_gram2_left 0 0 3 4 (50087657905741) true = box14942_14_gram3_right := by decide +kernel

private theorem box14942_14_gram4_run : box14942_14_gram3_left.bind (run row14942Orientation.signs 0 0x0) = box14942_14_gram3_left :=
  run_from_zero row14942Orientation.signs 0 box14942_14_gram3_left

private def box14942_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram3_left 0 0 1 7 (43448967306862) false).map Grid.toRows)
private def box14942_14_gram4_left : Option (Grid 12) := box14942_14_gram4_leftRows.map Grid.ofRows
private theorem box14942_14_gram4_left_eq : splitChild? row14942Orientation.signs box14942_14_gram3_left 0 0 1 7 (43448967306862) false = box14942_14_gram4_left := by decide +kernel

private def box14942_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram3_left 0 0 1 7 (43448967306862) true).map Grid.toRows)
private def box14942_14_gram4_right : Option (Grid 12) := box14942_14_gram4_rightRows.map Grid.ofRows
private theorem box14942_14_gram4_right_eq : splitChild? row14942Orientation.signs box14942_14_gram3_left 0 0 1 7 (43448967306862) true = box14942_14_gram4_right := by decide +kernel

private def box14942_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_14_gram4_left.bind (run row14942Orientation.signs 6 0xa143b98791738073b8717031))).map Grid.toRows)
private def box14942_14_gram5_run0 : Option (Grid 12) := box14942_14_gram5_run0Rows.map Grid.ofRows
private theorem box14942_14_gram5_run0_eq : (box14942_14_gram4_left.bind (run row14942Orientation.signs 6 0xa143b98791738073b8717031)) = box14942_14_gram5_run0 := by decide +kernel

private theorem box14942_14_gram5_run : box14942_14_gram4_left.bind (run row14942Orientation.signs 6 0xa143b98791738073b8717031) = box14942_14_gram5_run0 :=
  box14942_14_gram5_run0_eq

private def box14942_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram5_run0 0 0 3 4 (39433010082225) false).map Grid.toRows)
private def box14942_14_gram5_left : Option (Grid 12) := box14942_14_gram5_leftRows.map Grid.ofRows
private theorem box14942_14_gram5_left_eq : splitChild? row14942Orientation.signs box14942_14_gram5_run0 0 0 3 4 (39433010082225) false = box14942_14_gram5_left := by decide +kernel

private def box14942_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram5_run0 0 0 3 4 (39433010082225) true).map Grid.toRows)
private def box14942_14_gram5_right : Option (Grid 12) := box14942_14_gram5_rightRows.map Grid.ofRows
private theorem box14942_14_gram5_right_eq : splitChild? row14942Orientation.signs box14942_14_gram5_run0 0 0 3 4 (39433010082225) true = box14942_14_gram5_right := by decide +kernel

private def box14942_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_14_gram5_left.bind (run row14942Orientation.signs 15 0x91a7a197a7b4ba81a890a840a143a043a791a741a341a041843174314031))).map Grid.toRows)
private def box14942_14_gram6_run0 : Option (Grid 12) := box14942_14_gram6_run0Rows.map Grid.ofRows
private theorem box14942_14_gram6_run0_eq : (box14942_14_gram5_left.bind (run row14942Orientation.signs 15 0x91a7a197a7b4ba81a890a840a143a043a791a741a341a041843174314031)) = box14942_14_gram6_run0 := by decide +kernel

private theorem box14942_14_gram6_run : box14942_14_gram5_left.bind (run row14942Orientation.signs 15 0x91a7a197a7b4ba81a890a840a143a043a791a741a341a041843174314031) = box14942_14_gram6_run0 :=
  box14942_14_gram6_run0_eq

def box14942_14_gram6 : Tree 12 := .close 15 0x91a7a197a7b4ba81a890a840a143a043a791a741a341a041843174314031
private theorem box14942_14_gram6_checked : box14942_14_gram6.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box14942_14_gram6_run (by decide +kernel)

private def box14942_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_14_gram5_right.bind (run row14942Orientation.signs 12 0xb197b9a4ba81b971a890a89594839543a043a04194314031))).map Grid.toRows)
private def box14942_14_gram7_run0 : Option (Grid 12) := box14942_14_gram7_run0Rows.map Grid.ofRows
private theorem box14942_14_gram7_run0_eq : (box14942_14_gram5_right.bind (run row14942Orientation.signs 12 0xb197b9a4ba81b971a890a89594839543a043a04194314031)) = box14942_14_gram7_run0 := by decide +kernel

private theorem box14942_14_gram7_run : box14942_14_gram5_right.bind (run row14942Orientation.signs 12 0xb197b9a4ba81b971a890a89594839543a043a04194314031) = box14942_14_gram7_run0 :=
  box14942_14_gram7_run0_eq

def box14942_14_gram7 : Tree 12 := .close 12 0xb197b9a4ba81b971a890a89594839543a043a04194314031
private theorem box14942_14_gram7_checked : box14942_14_gram7.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box14942_14_gram7_run (by decide +kernel)

def box14942_14_gram5 : Tree 12 := .split 6 0xa143b98791738073b8717031 3 4 (39433010082225) box14942_14_gram6 box14942_14_gram7
private theorem box14942_14_gram5_checked : box14942_14_gram5.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box14942_14_gram5_run box14942_14_gram5_left_eq box14942_14_gram5_right_eq box14942_14_gram6_checked box14942_14_gram7_checked

private def box14942_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_14_gram4_right.bind (run row14942Orientation.signs 9 0xa143ba4294b1b971b98781939173b8717031))).map Grid.toRows)
private def box14942_14_gram8_run0 : Option (Grid 12) := box14942_14_gram8_run0Rows.map Grid.ofRows
private theorem box14942_14_gram8_run0_eq : (box14942_14_gram4_right.bind (run row14942Orientation.signs 9 0xa143ba4294b1b971b98781939173b8717031)) = box14942_14_gram8_run0 := by decide +kernel

private theorem box14942_14_gram8_run : box14942_14_gram4_right.bind (run row14942Orientation.signs 9 0xa143ba4294b1b971b98781939173b8717031) = box14942_14_gram8_run0 :=
  box14942_14_gram8_run0_eq

private def box14942_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram8_run0 0 0 3 4 (39433010082225) false).map Grid.toRows)
private def box14942_14_gram8_left : Option (Grid 12) := box14942_14_gram8_leftRows.map Grid.ofRows
private theorem box14942_14_gram8_left_eq : splitChild? row14942Orientation.signs box14942_14_gram8_run0 0 0 3 4 (39433010082225) false = box14942_14_gram8_left := by decide +kernel

private def box14942_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram8_run0 0 0 3 4 (39433010082225) true).map Grid.toRows)
private def box14942_14_gram8_right : Option (Grid 12) := box14942_14_gram8_rightRows.map Grid.ofRows
private theorem box14942_14_gram8_right_eq : splitChild? row14942Orientation.signs box14942_14_gram8_run0 0 0 3 4 (39433010082225) true = box14942_14_gram8_right := by decide +kernel

private def box14942_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_14_gram8_left.bind (run row14942Orientation.signs 24 0xb9a494b1b97194a091a7a097a7b4ba81a041a890a197a7b47493a143a043a791ba81a841a741a0419431843174314031))).map Grid.toRows)
private def box14942_14_gram9_run0 : Option (Grid 12) := box14942_14_gram9_run0Rows.map Grid.ofRows
private theorem box14942_14_gram9_run0_eq : (box14942_14_gram8_left.bind (run row14942Orientation.signs 24 0xb9a494b1b97194a091a7a097a7b4ba81a041a890a197a7b47493a143a043a791ba81a841a741a0419431843174314031)) = box14942_14_gram9_run0 := by decide +kernel

private theorem box14942_14_gram9_run : box14942_14_gram8_left.bind (run row14942Orientation.signs 24 0xb9a494b1b97194a091a7a097a7b4ba81a041a890a197a7b47493a143a043a791ba81a841a741a0419431843174314031) = box14942_14_gram9_run0 :=
  box14942_14_gram9_run0_eq

def box14942_14_gram9 : Tree 12 := .close 24 0xb9a494b1b97194a091a7a097a7b4ba81a041a890a197a7b47493a143a043a791ba81a841a741a0419431843174314031
private theorem box14942_14_gram9_checked : box14942_14_gram9.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box14942_14_gram9_run (by decide +kernel)

private def box14942_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_14_gram8_right.bind (run row14942Orientation.signs 3 0xb197b9a49431))).map Grid.toRows)
private def box14942_14_gram10_run0 : Option (Grid 12) := box14942_14_gram10_run0Rows.map Grid.ofRows
private theorem box14942_14_gram10_run0_eq : (box14942_14_gram8_right.bind (run row14942Orientation.signs 3 0xb197b9a49431)) = box14942_14_gram10_run0 := by decide +kernel

private theorem box14942_14_gram10_run : box14942_14_gram8_right.bind (run row14942Orientation.signs 3 0xb197b9a49431) = box14942_14_gram10_run0 :=
  box14942_14_gram10_run0_eq

def box14942_14_gram10 : Tree 12 := .close 3 0xb197b9a49431
private theorem box14942_14_gram10_checked : box14942_14_gram10.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box14942_14_gram10_run (by decide +kernel)

def box14942_14_gram8 : Tree 12 := .split 9 0xa143ba4294b1b971b98781939173b8717031 3 4 (39433010082225) box14942_14_gram9 box14942_14_gram10
private theorem box14942_14_gram8_checked : box14942_14_gram8.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box14942_14_gram8_run box14942_14_gram8_left_eq box14942_14_gram8_right_eq box14942_14_gram9_checked box14942_14_gram10_checked

def box14942_14_gram4 : Tree 12 := .split 0 0x0 1 7 (43448967306862) box14942_14_gram5 box14942_14_gram8
private theorem box14942_14_gram4_checked : box14942_14_gram4.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box14942_14_gram4_run box14942_14_gram4_left_eq box14942_14_gram4_right_eq box14942_14_gram5_checked box14942_14_gram8_checked

private def box14942_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_14_gram3_right.bind (run row14942Orientation.signs 3 0x432032414031))).map Grid.toRows)
private def box14942_14_gram11_run0 : Option (Grid 12) := box14942_14_gram11_run0Rows.map Grid.ofRows
private theorem box14942_14_gram11_run0_eq : (box14942_14_gram3_right.bind (run row14942Orientation.signs 3 0x432032414031)) = box14942_14_gram11_run0 := by decide +kernel

private theorem box14942_14_gram11_run : box14942_14_gram3_right.bind (run row14942Orientation.signs 3 0x432032414031) = box14942_14_gram11_run0 :=
  box14942_14_gram11_run0_eq

def box14942_14_gram11 : Tree 12 := .close 3 0x432032414031
private theorem box14942_14_gram11_checked : box14942_14_gram11.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box14942_14_gram11_run (by decide +kernel)

def box14942_14_gram3 : Tree 12 := .split 0 0x0 3 4 (50087657905741) box14942_14_gram4 box14942_14_gram11
private theorem box14942_14_gram3_checked : box14942_14_gram3.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box14942_14_gram3_run box14942_14_gram3_left_eq box14942_14_gram3_right_eq box14942_14_gram4_checked box14942_14_gram11_checked

private def box14942_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_14_gram2_right.bind (run row14942Orientation.signs 7 0x9031b987819391738073b8717031))).map Grid.toRows)
private def box14942_14_gram12_run0 : Option (Grid 12) := box14942_14_gram12_run0Rows.map Grid.ofRows
private theorem box14942_14_gram12_run0_eq : (box14942_14_gram2_right.bind (run row14942Orientation.signs 7 0x9031b987819391738073b8717031)) = box14942_14_gram12_run0 := by decide +kernel

private theorem box14942_14_gram12_run : box14942_14_gram2_right.bind (run row14942Orientation.signs 7 0x9031b987819391738073b8717031) = box14942_14_gram12_run0 :=
  box14942_14_gram12_run0_eq

private def box14942_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram12_run0 0 0 3 4 (50087657905741) false).map Grid.toRows)
private def box14942_14_gram12_left : Option (Grid 12) := box14942_14_gram12_leftRows.map Grid.ofRows
private theorem box14942_14_gram12_left_eq : splitChild? row14942Orientation.signs box14942_14_gram12_run0 0 0 3 4 (50087657905741) false = box14942_14_gram12_left := by decide +kernel

private def box14942_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram12_run0 0 0 3 4 (50087657905741) true).map Grid.toRows)
private def box14942_14_gram12_right : Option (Grid 12) := box14942_14_gram12_rightRows.map Grid.ofRows
private theorem box14942_14_gram12_right_eq : splitChild? row14942Orientation.signs box14942_14_gram12_run0 0 0 3 4 (50087657905741) true = box14942_14_gram12_right := by decide +kernel

private def box14942_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_14_gram12_left.bind (run row14942Orientation.signs 17 0xa143a081a890a398a081a890a798a081a890a0417493a143a043a841943184314031))).map Grid.toRows)
private def box14942_14_gram13_run0 : Option (Grid 12) := box14942_14_gram13_run0Rows.map Grid.ofRows
private theorem box14942_14_gram13_run0_eq : (box14942_14_gram12_left.bind (run row14942Orientation.signs 17 0xa143a081a890a398a081a890a798a081a890a0417493a143a043a841943184314031)) = box14942_14_gram13_run0 := by decide +kernel

private theorem box14942_14_gram13_run : box14942_14_gram12_left.bind (run row14942Orientation.signs 17 0xa143a081a890a398a081a890a798a081a890a0417493a143a043a841943184314031) = box14942_14_gram13_run0 :=
  box14942_14_gram13_run0_eq

private def box14942_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram13_run0 0 0 1 7 (64911864259240) false).map Grid.toRows)
private def box14942_14_gram13_left : Option (Grid 12) := box14942_14_gram13_leftRows.map Grid.ofRows
private theorem box14942_14_gram13_left_eq : splitChild? row14942Orientation.signs box14942_14_gram13_run0 0 0 1 7 (64911864259240) false = box14942_14_gram13_left := by decide +kernel

private def box14942_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_14_gram13_run0 0 0 1 7 (64911864259240) true).map Grid.toRows)
private def box14942_14_gram13_right : Option (Grid 12) := box14942_14_gram13_rightRows.map Grid.ofRows
private theorem box14942_14_gram13_right_eq : splitChild? row14942Orientation.signs box14942_14_gram13_run0 0 0 1 7 (64911864259240) true = box14942_14_gram13_right := by decide +kernel

private def box14942_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_14_gram13_left.bind (run row14942Orientation.signs 32 0x92b6b9a6b273924396a2b372ba6272b142b1a281b271927121308210321021a8a2b6b2a6b3a48273924372b142b1ba81b27182a072a0a8902130321021a8a398a2b6b2a6ba81a081b27172b082a0a89021308210321021a8a097a2b6b2a6ba81a081a890b2302130a197a7b47493a25394b1ba91a791a091b381b081a081b971b8719031327072308210a197a7b4819391738073a791ba817281b87174317031a890))).map Grid.toRows)
private def box14942_14_gram14_run0 : Option (Grid 12) := box14942_14_gram14_run0Rows.map Grid.ofRows
private theorem box14942_14_gram14_run0_eq : (box14942_14_gram13_left.bind (run row14942Orientation.signs 32 0x92b6b9a6b273924396a2b372ba6272b142b1a281b271927121308210321021a8a2b6b2a6b3a48273924372b142b1ba81b27182a072a0a8902130321021a8a398a2b6b2a6ba81a081b27172b082a0a89021308210321021a8a097a2b6b2a6ba81a081a890b2302130a197a7b47493a25394b1ba91a791a091b381b081a081b971b8719031327072308210a197a7b4819391738073a791ba817281b87174317031a890)) = box14942_14_gram14_run0 := by decide +kernel

private def box14942_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_14_gram14_run0.bind (run row14942Orientation.signs 32 0x92b6b9a6b273924396a2b372ba6272b142b1a281b271927121308210321021a8a2b6b2a6b3a48273924372b142b1ba81b27182a072a0a8902130321021a8a398a2b6b2a6ba81a081b27172b082a0a89021308210321021a8a097a2b6b2a6ba81a081))).map Grid.toRows)
private def box14942_14_gram14_run32 : Option (Grid 12) := box14942_14_gram14_run32Rows.map Grid.ofRows
private theorem box14942_14_gram14_run32_eq : (box14942_14_gram14_run0.bind (run row14942Orientation.signs 32 0x92b6b9a6b273924396a2b372ba6272b142b1a281b271927121308210321021a8a2b6b2a6b3a48273924372b142b1ba81b27182a072a0a8902130321021a8a398a2b6b2a6ba81a081b27172b082a0a89021308210321021a8a097a2b6b2a6ba81a081)) = box14942_14_gram14_run32 := by decide +kernel

private def box14942_14_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_14_gram14_run32.bind (run row14942Orientation.signs 17 0x92b6b9a6b273924396a2b372ba6272b142b1a281b271927121308210321021a8a2b6))).map Grid.toRows)
private def box14942_14_gram14_run64 : Option (Grid 12) := box14942_14_gram14_run64Rows.map Grid.ofRows
private theorem box14942_14_gram14_run64_eq : (box14942_14_gram14_run32.bind (run row14942Orientation.signs 17 0x92b6b9a6b273924396a2b372ba6272b142b1a281b271927121308210321021a8a2b6)) = box14942_14_gram14_run64 := by decide +kernel

private theorem box14942_14_gram14_run : box14942_14_gram13_left.bind (run row14942Orientation.signs 81 0x92b6b9a6b273924396a2b372ba6272b142b1a281b271927121308210321021a8a2b6b2a6b3a48273924372b142b1ba81b27182a072a0a8902130321021a8a398a2b6b2a6ba81a081b27172b082a0a89021308210321021a8a097a2b6b2a6ba81a081a890b2302130a197a7b47493a25394b1ba91a791a091b381b081a081b971b8719031327072308210a197a7b4819391738073a791ba817281b87174317031a890) = box14942_14_gram14_run64 :=
  run_from_eq row14942Orientation.signs 32 49 0x92b6b9a6b273924396a2b372ba6272b142b1a281b271927121308210321021a8a2b6b2a6b3a48273924372b142b1ba81b27182a072a0a8902130321021a8a398a2b6b2a6ba81a081b27172b082a0a89021308210321021a8a097a2b6b2a6ba81a081a890b2302130a197a7b47493a25394b1ba91a791a091b381b081a081b971b8719031327072308210a197a7b4819391738073a791ba817281b87174317031a890 box14942_14_gram14_run0_eq (run_from_eq row14942Orientation.signs 32 17 0x92b6b9a6b273924396a2b372ba6272b142b1a281b271927121308210321021a8a2b6b2a6b3a48273924372b142b1ba81b27182a072a0a8902130321021a8a398a2b6b2a6ba81a081b27172b082a0a89021308210321021a8a097a2b6b2a6ba81a081 box14942_14_gram14_run32_eq (box14942_14_gram14_run64_eq))

def box14942_14_gram14 : Tree 12 := .close 81 0x92b6b9a6b273924396a2b372ba6272b142b1a281b271927121308210321021a8a2b6b2a6b3a48273924372b142b1ba81b27182a072a0a8902130321021a8a398a2b6b2a6ba81a081b27172b082a0a89021308210321021a8a097a2b6b2a6ba81a081a890b2302130a197a7b47493a25394b1ba91a791a091b381b081a081b971b8719031327072308210a197a7b4819391738073a791ba817281b87174317031a890
private theorem box14942_14_gram14_checked : box14942_14_gram14.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box14942_14_gram14_run (by decide +kernel)

private def box14942_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_14_gram13_right.bind (run row14942Orientation.signs 30 0x83a9a397a7b4a7937493a38194a0a398a897a197a097a7b47493ba91a891a7917491a091409194319031a197a7b481939173a791ba81b971b8717431))).map Grid.toRows)
private def box14942_14_gram15_run0 : Option (Grid 12) := box14942_14_gram15_run0Rows.map Grid.ofRows
private theorem box14942_14_gram15_run0_eq : (box14942_14_gram13_right.bind (run row14942Orientation.signs 30 0x83a9a397a7b4a7937493a38194a0a398a897a197a097a7b47493ba91a891a7917491a091409194319031a197a7b481939173a791ba81b971b8717431)) = box14942_14_gram15_run0 := by decide +kernel

private theorem box14942_14_gram15_run : box14942_14_gram13_right.bind (run row14942Orientation.signs 30 0x83a9a397a7b4a7937493a38194a0a398a897a197a097a7b47493ba91a891a7917491a091409194319031a197a7b481939173a791ba81b971b8717431) = box14942_14_gram15_run0 :=
  box14942_14_gram15_run0_eq

def box14942_14_gram15 : Tree 12 := .close 30 0x83a9a397a7b4a7937493a38194a0a398a897a197a097a7b47493ba91a891a7917491a091409194319031a197a7b481939173a791ba81b971b8717431
private theorem box14942_14_gram15_checked : box14942_14_gram15.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box14942_14_gram15_run (by decide +kernel)

def box14942_14_gram13 : Tree 12 := .split 17 0xa143a081a890a398a081a890a798a081a890a0417493a143a043a841943184314031 1 7 (64911864259240) box14942_14_gram14 box14942_14_gram15
private theorem box14942_14_gram13_checked : box14942_14_gram13.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box14942_14_gram13_run box14942_14_gram13_left_eq box14942_14_gram13_right_eq box14942_14_gram14_checked box14942_14_gram15_checked

private def box14942_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_14_gram12_right.bind (run row14942Orientation.signs 3 0x432032414031))).map Grid.toRows)
private def box14942_14_gram16_run0 : Option (Grid 12) := box14942_14_gram16_run0Rows.map Grid.ofRows
private theorem box14942_14_gram16_run0_eq : (box14942_14_gram12_right.bind (run row14942Orientation.signs 3 0x432032414031)) = box14942_14_gram16_run0 := by decide +kernel

private theorem box14942_14_gram16_run : box14942_14_gram12_right.bind (run row14942Orientation.signs 3 0x432032414031) = box14942_14_gram16_run0 :=
  box14942_14_gram16_run0_eq

def box14942_14_gram16 : Tree 12 := .close 3 0x432032414031
private theorem box14942_14_gram16_checked : box14942_14_gram16.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box14942_14_gram16_run (by decide +kernel)

def box14942_14_gram12 : Tree 12 := .split 7 0x9031b987819391738073b8717031 3 4 (50087657905741) box14942_14_gram13 box14942_14_gram16
private theorem box14942_14_gram12_checked : box14942_14_gram12.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box14942_14_gram12_run box14942_14_gram12_left_eq box14942_14_gram12_right_eq box14942_14_gram13_checked box14942_14_gram16_checked

def box14942_14_gram2 : Tree 12 := .split 0 0x0 1 7 (54180415783051) box14942_14_gram3 box14942_14_gram12
private theorem box14942_14_gram2_checked : box14942_14_gram2.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box14942_14_gram2_run box14942_14_gram2_left_eq box14942_14_gram2_right_eq box14942_14_gram3_checked box14942_14_gram12_checked

private def box14942_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_14_gram1_right.bind (run row14942Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box14942_14_gram17_run0 : Option (Grid 12) := box14942_14_gram17_run0Rows.map Grid.ofRows
private theorem box14942_14_gram17_run0_eq : (box14942_14_gram1_right.bind (run row14942Orientation.signs 2 0x43204031)) = box14942_14_gram17_run0 := by decide +kernel

private theorem box14942_14_gram17_run : box14942_14_gram1_right.bind (run row14942Orientation.signs 2 0x43204031) = box14942_14_gram17_run0 :=
  box14942_14_gram17_run0_eq

def box14942_14_gram17 : Tree 12 := .close 2 0x43204031
private theorem box14942_14_gram17_checked : box14942_14_gram17.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box14942_14_gram17_run (by decide +kernel)

def box14942_14_gram1 : Tree 12 := .split 0 0x0 3 4 (71396953552772) box14942_14_gram2 box14942_14_gram17
private theorem box14942_14_gram1_checked : box14942_14_gram1.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box14942_14_gram1_run box14942_14_gram1_left_eq box14942_14_gram1_right_eq box14942_14_gram2_checked box14942_14_gram17_checked

private def box14942_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_14_gram0_right.bind (run row14942Orientation.signs 1 0x3041))).map Grid.toRows)
private def box14942_14_gram18_run0 : Option (Grid 12) := box14942_14_gram18_run0Rows.map Grid.ofRows
private theorem box14942_14_gram18_run0_eq : (box14942_14_gram0_right.bind (run row14942Orientation.signs 1 0x3041)) = box14942_14_gram18_run0 := by decide +kernel

private theorem box14942_14_gram18_run : box14942_14_gram0_right.bind (run row14942Orientation.signs 1 0x3041) = box14942_14_gram18_run0 :=
  box14942_14_gram18_run0_eq

def box14942_14_gram18 : Tree 12 := .close 1 0x3041
private theorem box14942_14_gram18_checked : box14942_14_gram18.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box14942_14_gram18_run (by decide +kernel)

def box14942_14_gram0 : Tree 12 := .split 6 0x213082a542a532a5b0734253 3 4 (114015544846834) box14942_14_gram1 box14942_14_gram18
private theorem box14942_14_gram0_checked : box14942_14_gram0.checkToFrom row14942Orientation.signs (fun _ => false) box14942_14_start = true :=
  Tree.checkToFrom_split_eq box14942_14_gram0_run box14942_14_gram0_left_eq box14942_14_gram0_right_eq box14942_14_gram1_checked box14942_14_gram18_checked

def box14942_14 : CoherenceTree 12 := .box box14942_14_gram0

theorem box14942_14_checked : box14942_14.withAngles row14942Pattern row14942Orientation.signs row14942Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14942Pattern) (s := row14942Orientation.signs) (cuts := row14942Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box14942_14_gram0)
    box14942_14_start_eq box14942_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
