module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12430 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12430_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12430Pattern row12430Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12430_14_start : Option (Grid 12) := box12430_14_startRows.map Grid.ofRows
private theorem box12430_14_start_eq : (some (angleStart row12430Pattern row12430Cuts (208959985835573, 209329421742506))) = box12430_14_start := by decide +kernel

private def box12430_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_14_start.bind (run row12430Orientation.signs 2 0x21303270))).map Grid.toRows)
private def box12430_14_gram0_run0 : Option (Grid 12) := box12430_14_gram0_run0Rows.map Grid.ofRows
private theorem box12430_14_gram0_run0_eq : (box12430_14_start.bind (run row12430Orientation.signs 2 0x21303270)) = box12430_14_gram0_run0 := by decide +kernel

private theorem box12430_14_gram0_run : box12430_14_start.bind (run row12430Orientation.signs 2 0x21303270) = box12430_14_gram0_run0 :=
  box12430_14_gram0_run0_eq

private def box12430_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram0_run0 0 0 4 7 (-133202044065257) false).map Grid.toRows)
private def box12430_14_gram0_left : Option (Grid 12) := box12430_14_gram0_leftRows.map Grid.ofRows
private theorem box12430_14_gram0_left_eq : splitChild? row12430Orientation.signs box12430_14_gram0_run0 0 0 4 7 (-133202044065257) false = box12430_14_gram0_left := by decide +kernel

private def box12430_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram0_run0 0 0 4 7 (-133202044065257) true).map Grid.toRows)
private def box12430_14_gram0_right : Option (Grid 12) := box12430_14_gram0_rightRows.map Grid.ofRows
private theorem box12430_14_gram0_right_eq : splitChild? row12430Orientation.signs box12430_14_gram0_run0 0 0 4 7 (-133202044065257) true = box12430_14_gram0_right := by decide +kernel

private theorem box12430_14_gram1_run : box12430_14_gram0_left.bind (run row12430Orientation.signs 0 0x0) = box12430_14_gram0_left :=
  run_from_zero row12430Orientation.signs 0 box12430_14_gram0_left

private def box12430_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram0_left 0 0 3 4 (69818762734214) false).map Grid.toRows)
private def box12430_14_gram1_left : Option (Grid 12) := box12430_14_gram1_leftRows.map Grid.ofRows
private theorem box12430_14_gram1_left_eq : splitChild? row12430Orientation.signs box12430_14_gram0_left 0 0 3 4 (69818762734214) false = box12430_14_gram1_left := by decide +kernel

private def box12430_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram0_left 0 0 3 4 (69818762734214) true).map Grid.toRows)
private def box12430_14_gram1_right : Option (Grid 12) := box12430_14_gram1_rightRows.map Grid.ofRows
private theorem box12430_14_gram1_right_eq : splitChild? row12430Orientation.signs box12430_14_gram0_left 0 0 3 4 (69818762734214) true = box12430_14_gram1_right := by decide +kernel

private theorem box12430_14_gram2_run : box12430_14_gram1_left.bind (run row12430Orientation.signs 0 0x0) = box12430_14_gram1_left :=
  run_from_zero row12430Orientation.signs 0 box12430_14_gram1_left

private def box12430_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram1_left 0 0 4 7 (-171265732903882) false).map Grid.toRows)
private def box12430_14_gram2_left : Option (Grid 12) := box12430_14_gram2_leftRows.map Grid.ofRows
private theorem box12430_14_gram2_left_eq : splitChild? row12430Orientation.signs box12430_14_gram1_left 0 0 4 7 (-171265732903882) false = box12430_14_gram2_left := by decide +kernel

private def box12430_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram1_left 0 0 4 7 (-171265732903882) true).map Grid.toRows)
private def box12430_14_gram2_right : Option (Grid 12) := box12430_14_gram2_rightRows.map Grid.ofRows
private theorem box12430_14_gram2_right_eq : splitChild? row12430Orientation.signs box12430_14_gram1_left 0 0 4 7 (-171265732903882) true = box12430_14_gram2_right := by decide +kernel

private def box12430_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_14_gram2_left.bind (run row12430Orientation.signs 1 0x7041))).map Grid.toRows)
private def box12430_14_gram3_run0 : Option (Grid 12) := box12430_14_gram3_run0Rows.map Grid.ofRows
private theorem box12430_14_gram3_run0_eq : (box12430_14_gram2_left.bind (run row12430Orientation.signs 1 0x7041)) = box12430_14_gram3_run0 := by decide +kernel

private theorem box12430_14_gram3_run : box12430_14_gram2_left.bind (run row12430Orientation.signs 1 0x7041) = box12430_14_gram3_run0 :=
  box12430_14_gram3_run0_eq

def box12430_14_gram3 : Tree 12 := .close 1 0x7041
private theorem box12430_14_gram3_checked : box12430_14_gram3.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box12430_14_gram3_run (by decide +kernel)

private def box12430_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_14_gram2_right.bind (run row12430Orientation.signs 3 0xa965a5b4b475))).map Grid.toRows)
private def box12430_14_gram4_run0 : Option (Grid 12) := box12430_14_gram4_run0Rows.map Grid.ofRows
private theorem box12430_14_gram4_run0_eq : (box12430_14_gram2_right.bind (run row12430Orientation.signs 3 0xa965a5b4b475)) = box12430_14_gram4_run0 := by decide +kernel

private theorem box12430_14_gram4_run : box12430_14_gram2_right.bind (run row12430Orientation.signs 3 0xa965a5b4b475) = box12430_14_gram4_run0 :=
  box12430_14_gram4_run0_eq

private def box12430_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram4_run0 0 0 3 4 (49298562496462) false).map Grid.toRows)
private def box12430_14_gram4_left : Option (Grid 12) := box12430_14_gram4_leftRows.map Grid.ofRows
private theorem box12430_14_gram4_left_eq : splitChild? row12430Orientation.signs box12430_14_gram4_run0 0 0 3 4 (49298562496462) false = box12430_14_gram4_left := by decide +kernel

private def box12430_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram4_run0 0 0 3 4 (49298562496462) true).map Grid.toRows)
private def box12430_14_gram4_right : Option (Grid 12) := box12430_14_gram4_rightRows.map Grid.ofRows
private theorem box12430_14_gram4_right_eq : splitChild? row12430Orientation.signs box12430_14_gram4_run0 0 0 3 4 (49298562496462) true = box12430_14_gram4_right := by decide +kernel

private theorem box12430_14_gram5_run : box12430_14_gram4_left.bind (run row12430Orientation.signs 0 0x0) = box12430_14_gram4_left :=
  run_from_zero row12430Orientation.signs 0 box12430_14_gram4_left

private def box12430_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram4_left 0 0 4 7 (-152233888484570) false).map Grid.toRows)
private def box12430_14_gram5_left : Option (Grid 12) := box12430_14_gram5_leftRows.map Grid.ofRows
private theorem box12430_14_gram5_left_eq : splitChild? row12430Orientation.signs box12430_14_gram4_left 0 0 4 7 (-152233888484570) false = box12430_14_gram5_left := by decide +kernel

private def box12430_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram4_left 0 0 4 7 (-152233888484570) true).map Grid.toRows)
private def box12430_14_gram5_right : Option (Grid 12) := box12430_14_gram5_rightRows.map Grid.ofRows
private theorem box12430_14_gram5_right_eq : splitChild? row12430Orientation.signs box12430_14_gram4_left 0 0 4 7 (-152233888484570) true = box12430_14_gram5_right := by decide +kernel

private def box12430_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_14_gram5_left.bind (run row12430Orientation.signs 26 0xa49797a4a9747493974393b8b39843a7b975a3949374974395b893b8b398b9a497a4b374a95393b8ba75b475b9a4a574b374a374))).map Grid.toRows)
private def box12430_14_gram6_run0 : Option (Grid 12) := box12430_14_gram6_run0Rows.map Grid.ofRows
private theorem box12430_14_gram6_run0_eq : (box12430_14_gram5_left.bind (run row12430Orientation.signs 26 0xa49797a4a9747493974393b8b39843a7b975a3949374974395b893b8b398b9a497a4b374a95393b8ba75b475b9a4a574b374a374)) = box12430_14_gram6_run0 := by decide +kernel

private theorem box12430_14_gram6_run : box12430_14_gram5_left.bind (run row12430Orientation.signs 26 0xa49797a4a9747493974393b8b39843a7b975a3949374974395b893b8b398b9a497a4b374a95393b8ba75b475b9a4a574b374a374) = box12430_14_gram6_run0 :=
  box12430_14_gram6_run0_eq

def box12430_14_gram6 : Tree 12 := .close 26 0xa49797a4a9747493974393b8b39843a7b975a3949374974395b893b8b398b9a497a4b374a95393b8ba75b475b9a4a574b374a374
private theorem box12430_14_gram6_checked : box12430_14_gram6.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box12430_14_gram6_run (by decide +kernel)

private def box12430_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_14_gram5_right.bind (run row12430Orientation.signs 28 0xb398b395b985b9758594539497549354849395b893b8b975974395b893b8b398b9a497a4a95393b8ba75a5b4b374a354b475b9a4ba74a574))).map Grid.toRows)
private def box12430_14_gram7_run0 : Option (Grid 12) := box12430_14_gram7_run0Rows.map Grid.ofRows
private theorem box12430_14_gram7_run0_eq : (box12430_14_gram5_right.bind (run row12430Orientation.signs 28 0xb398b395b985b9758594539497549354849395b893b8b975974395b893b8b398b9a497a4a95393b8ba75a5b4b374a354b475b9a4ba74a574)) = box12430_14_gram7_run0 := by decide +kernel

private theorem box12430_14_gram7_run : box12430_14_gram5_right.bind (run row12430Orientation.signs 28 0xb398b395b985b9758594539497549354849395b893b8b975974395b893b8b398b9a497a4a95393b8ba75a5b4b374a354b475b9a4ba74a574) = box12430_14_gram7_run0 :=
  box12430_14_gram7_run0_eq

def box12430_14_gram7 : Tree 12 := .close 28 0xb398b395b985b9758594539497549354849395b893b8b975974395b893b8b398b9a497a4a95393b8ba75a5b4b374a354b475b9a4ba74a574
private theorem box12430_14_gram7_checked : box12430_14_gram7.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box12430_14_gram7_run (by decide +kernel)

def box12430_14_gram5 : Tree 12 := .split 0 0x0 4 7 (-152233888484570) box12430_14_gram6 box12430_14_gram7
private theorem box12430_14_gram5_checked : box12430_14_gram5.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box12430_14_gram5_run box12430_14_gram5_left_eq box12430_14_gram5_right_eq box12430_14_gram6_checked box12430_14_gram7_checked

private def box12430_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_14_gram4_right.bind (run row12430Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box12430_14_gram8_run0 : Option (Grid 12) := box12430_14_gram8_run0Rows.map Grid.ofRows
private theorem box12430_14_gram8_run0_eq : (box12430_14_gram4_right.bind (run row12430Orientation.signs 3 0x432042534031)) = box12430_14_gram8_run0 := by decide +kernel

private theorem box12430_14_gram8_run : box12430_14_gram4_right.bind (run row12430Orientation.signs 3 0x432042534031) = box12430_14_gram8_run0 :=
  box12430_14_gram8_run0_eq

def box12430_14_gram8 : Tree 12 := .close 3 0x432042534031
private theorem box12430_14_gram8_checked : box12430_14_gram8.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box12430_14_gram8_run (by decide +kernel)

def box12430_14_gram4 : Tree 12 := .split 3 0xa965a5b4b475 3 4 (49298562496462) box12430_14_gram5 box12430_14_gram8
private theorem box12430_14_gram4_checked : box12430_14_gram4.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12430_14_gram4_run box12430_14_gram4_left_eq box12430_14_gram4_right_eq box12430_14_gram5_checked box12430_14_gram8_checked

def box12430_14_gram2 : Tree 12 := .split 0 0x0 4 7 (-171265732903882) box12430_14_gram3 box12430_14_gram4
private theorem box12430_14_gram2_checked : box12430_14_gram2.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12430_14_gram2_run box12430_14_gram2_left_eq box12430_14_gram2_right_eq box12430_14_gram3_checked box12430_14_gram4_checked

private def box12430_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_14_gram1_right.bind (run row12430Orientation.signs 1 0x7043))).map Grid.toRows)
private def box12430_14_gram9_run0 : Option (Grid 12) := box12430_14_gram9_run0Rows.map Grid.ofRows
private theorem box12430_14_gram9_run0_eq : (box12430_14_gram1_right.bind (run row12430Orientation.signs 1 0x7043)) = box12430_14_gram9_run0 := by decide +kernel

private theorem box12430_14_gram9_run : box12430_14_gram1_right.bind (run row12430Orientation.signs 1 0x7043) = box12430_14_gram9_run0 :=
  box12430_14_gram9_run0_eq

def box12430_14_gram9 : Tree 12 := .close 1 0x7043
private theorem box12430_14_gram9_checked : box12430_14_gram9.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box12430_14_gram9_run (by decide +kernel)

def box12430_14_gram1 : Tree 12 := .split 0 0x0 3 4 (69818762734214) box12430_14_gram2 box12430_14_gram9
private theorem box12430_14_gram1_checked : box12430_14_gram1.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12430_14_gram1_run box12430_14_gram1_left_eq box12430_14_gram1_right_eq box12430_14_gram2_checked box12430_14_gram9_checked

private def box12430_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_14_gram0_right.bind (run row12430Orientation.signs 4 0x43b774a242a74275))).map Grid.toRows)
private def box12430_14_gram10_run0 : Option (Grid 12) := box12430_14_gram10_run0Rows.map Grid.ofRows
private theorem box12430_14_gram10_run0_eq : (box12430_14_gram0_right.bind (run row12430Orientation.signs 4 0x43b774a242a74275)) = box12430_14_gram10_run0 := by decide +kernel

private theorem box12430_14_gram10_run : box12430_14_gram0_right.bind (run row12430Orientation.signs 4 0x43b774a242a74275) = box12430_14_gram10_run0 :=
  box12430_14_gram10_run0_eq

private def box12430_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram10_run0 0 0 3 4 (96986607537119) false).map Grid.toRows)
private def box12430_14_gram10_left : Option (Grid 12) := box12430_14_gram10_leftRows.map Grid.ofRows
private theorem box12430_14_gram10_left_eq : splitChild? row12430Orientation.signs box12430_14_gram10_run0 0 0 3 4 (96986607537119) false = box12430_14_gram10_left := by decide +kernel

private def box12430_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram10_run0 0 0 3 4 (96986607537119) true).map Grid.toRows)
private def box12430_14_gram10_right : Option (Grid 12) := box12430_14_gram10_rightRows.map Grid.ofRows
private theorem box12430_14_gram10_right_eq : splitChild? row12430Orientation.signs box12430_14_gram10_run0 0 0 3 4 (96986607537119) true = box12430_14_gram10_right := by decide +kernel

private theorem box12430_14_gram11_run : box12430_14_gram10_left.bind (run row12430Orientation.signs 0 0x0) = box12430_14_gram10_left :=
  run_from_zero row12430Orientation.signs 0 box12430_14_gram10_left

private def box12430_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram10_left 0 0 3 4 (62882484897914) false).map Grid.toRows)
private def box12430_14_gram11_left : Option (Grid 12) := box12430_14_gram11_leftRows.map Grid.ofRows
private theorem box12430_14_gram11_left_eq : splitChild? row12430Orientation.signs box12430_14_gram10_left 0 0 3 4 (62882484897914) false = box12430_14_gram11_left := by decide +kernel

private def box12430_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram10_left 0 0 3 4 (62882484897914) true).map Grid.toRows)
private def box12430_14_gram11_right : Option (Grid 12) := box12430_14_gram11_rightRows.map Grid.ofRows
private theorem box12430_14_gram11_right_eq : splitChild? row12430Orientation.signs box12430_14_gram10_left 0 0 3 4 (62882484897914) true = box12430_14_gram11_right := by decide +kernel

private def box12430_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_14_gram11_left.bind (run row12430Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12430_14_gram12_run0 : Option (Grid 12) := box12430_14_gram12_run0Rows.map Grid.ofRows
private theorem box12430_14_gram12_run0_eq : (box12430_14_gram11_left.bind (run row12430Orientation.signs 1 0x4031)) = box12430_14_gram12_run0 := by decide +kernel

private theorem box12430_14_gram12_run : box12430_14_gram11_left.bind (run row12430Orientation.signs 1 0x4031) = box12430_14_gram12_run0 :=
  box12430_14_gram12_run0_eq

private def box12430_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram12_run0 0 0 4 7 (-99721014603215) false).map Grid.toRows)
private def box12430_14_gram12_left : Option (Grid 12) := box12430_14_gram12_leftRows.map Grid.ofRows
private theorem box12430_14_gram12_left_eq : splitChild? row12430Orientation.signs box12430_14_gram12_run0 0 0 4 7 (-99721014603215) false = box12430_14_gram12_left := by decide +kernel

private def box12430_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram12_run0 0 0 4 7 (-99721014603215) true).map Grid.toRows)
private def box12430_14_gram12_right : Option (Grid 12) := box12430_14_gram12_rightRows.map Grid.ofRows
private theorem box12430_14_gram12_right_eq : splitChild? row12430Orientation.signs box12430_14_gram12_run0 0 0 4 7 (-99721014603215) true = box12430_14_gram12_right := by decide +kernel

private def box12430_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_14_gram12_left.bind (run row12430Orientation.signs 5 0xb398b9a4b475a965a574))).map Grid.toRows)
private def box12430_14_gram13_run0 : Option (Grid 12) := box12430_14_gram13_run0Rows.map Grid.ofRows
private theorem box12430_14_gram13_run0_eq : (box12430_14_gram12_left.bind (run row12430Orientation.signs 5 0xb398b9a4b475a965a574)) = box12430_14_gram13_run0 := by decide +kernel

private theorem box12430_14_gram13_run : box12430_14_gram12_left.bind (run row12430Orientation.signs 5 0xb398b9a4b475a965a574) = box12430_14_gram13_run0 :=
  box12430_14_gram13_run0_eq

private def box12430_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram13_run0 0 0 3 4 (45830423578312) false).map Grid.toRows)
private def box12430_14_gram13_left : Option (Grid 12) := box12430_14_gram13_leftRows.map Grid.ofRows
private theorem box12430_14_gram13_left_eq : splitChild? row12430Orientation.signs box12430_14_gram13_run0 0 0 3 4 (45830423578312) false = box12430_14_gram13_left := by decide +kernel

private def box12430_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_14_gram13_run0 0 0 3 4 (45830423578312) true).map Grid.toRows)
private def box12430_14_gram13_right : Option (Grid 12) := box12430_14_gram13_rightRows.map Grid.ofRows
private theorem box12430_14_gram13_right_eq : splitChild? row12430Orientation.signs box12430_14_gram13_run0 0 0 3 4 (45830423578312) true = box12430_14_gram13_right := by decide +kernel

private def box12430_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_14_gram13_left.bind (run row12430Orientation.signs 23 0x42b12130321021b43274b18342738143b35232402130327442734253b243b14332404253324053a7a3b4b3744031))).map Grid.toRows)
private def box12430_14_gram14_run0 : Option (Grid 12) := box12430_14_gram14_run0Rows.map Grid.ofRows
private theorem box12430_14_gram14_run0_eq : (box12430_14_gram13_left.bind (run row12430Orientation.signs 23 0x42b12130321021b43274b18342738143b35232402130327442734253b243b14332404253324053a7a3b4b3744031)) = box12430_14_gram14_run0 := by decide +kernel

private theorem box12430_14_gram14_run : box12430_14_gram13_left.bind (run row12430Orientation.signs 23 0x42b12130321021b43274b18342738143b35232402130327442734253b243b14332404253324053a7a3b4b3744031) = box12430_14_gram14_run0 :=
  box12430_14_gram14_run0_eq

def box12430_14_gram14 : Tree 12 := .close 23 0x42b12130321021b43274b18342738143b35232402130327442734253b243b14332404253324053a7a3b4b3744031
private theorem box12430_14_gram14_checked : box12430_14_gram14.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box12430_14_gram14_run (by decide +kernel)

private def box12430_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_14_gram13_right.bind (run row12430Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12430_14_gram15_run0 : Option (Grid 12) := box12430_14_gram15_run0Rows.map Grid.ofRows
private theorem box12430_14_gram15_run0_eq : (box12430_14_gram13_right.bind (run row12430Orientation.signs 2 0x43204031)) = box12430_14_gram15_run0 := by decide +kernel

private theorem box12430_14_gram15_run : box12430_14_gram13_right.bind (run row12430Orientation.signs 2 0x43204031) = box12430_14_gram15_run0 :=
  box12430_14_gram15_run0_eq

def box12430_14_gram15 : Tree 12 := .close 2 0x43204031
private theorem box12430_14_gram15_checked : box12430_14_gram15.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box12430_14_gram15_run (by decide +kernel)

def box12430_14_gram13 : Tree 12 := .split 5 0xb398b9a4b475a965a574 3 4 (45830423578312) box12430_14_gram14 box12430_14_gram15
private theorem box12430_14_gram13_checked : box12430_14_gram13.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box12430_14_gram13_run box12430_14_gram13_left_eq box12430_14_gram13_right_eq box12430_14_gram14_checked box12430_14_gram15_checked

private def box12430_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_14_gram12_right.bind (run row12430Orientation.signs 5 0x432042a54275a5743274))).map Grid.toRows)
private def box12430_14_gram16_run0 : Option (Grid 12) := box12430_14_gram16_run0Rows.map Grid.ofRows
private theorem box12430_14_gram16_run0_eq : (box12430_14_gram12_right.bind (run row12430Orientation.signs 5 0x432042a54275a5743274)) = box12430_14_gram16_run0 := by decide +kernel

private theorem box12430_14_gram16_run : box12430_14_gram12_right.bind (run row12430Orientation.signs 5 0x432042a54275a5743274) = box12430_14_gram16_run0 :=
  box12430_14_gram16_run0_eq

def box12430_14_gram16 : Tree 12 := .close 5 0x432042a54275a5743274
private theorem box12430_14_gram16_checked : box12430_14_gram16.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box12430_14_gram16_run (by decide +kernel)

def box12430_14_gram12 : Tree 12 := .split 1 0x4031 4 7 (-99721014603215) box12430_14_gram13 box12430_14_gram16
private theorem box12430_14_gram12_checked : box12430_14_gram12.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box12430_14_gram12_run box12430_14_gram12_left_eq box12430_14_gram12_right_eq box12430_14_gram13_checked box12430_14_gram16_checked

private def box12430_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_14_gram11_right.bind (run row12430Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12430_14_gram17_run0 : Option (Grid 12) := box12430_14_gram17_run0Rows.map Grid.ofRows
private theorem box12430_14_gram17_run0_eq : (box12430_14_gram11_right.bind (run row12430Orientation.signs 2 0x43204031)) = box12430_14_gram17_run0 := by decide +kernel

private theorem box12430_14_gram17_run : box12430_14_gram11_right.bind (run row12430Orientation.signs 2 0x43204031) = box12430_14_gram17_run0 :=
  box12430_14_gram17_run0_eq

def box12430_14_gram17 : Tree 12 := .close 2 0x43204031
private theorem box12430_14_gram17_checked : box12430_14_gram17.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box12430_14_gram17_run (by decide +kernel)

def box12430_14_gram11 : Tree 12 := .split 0 0x0 3 4 (62882484897914) box12430_14_gram12 box12430_14_gram17
private theorem box12430_14_gram11_checked : box12430_14_gram11.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box12430_14_gram11_run box12430_14_gram11_left_eq box12430_14_gram11_right_eq box12430_14_gram12_checked box12430_14_gram17_checked

private def box12430_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_14_gram10_right.bind (run row12430Orientation.signs 3 0x403232414031))).map Grid.toRows)
private def box12430_14_gram18_run0 : Option (Grid 12) := box12430_14_gram18_run0Rows.map Grid.ofRows
private theorem box12430_14_gram18_run0_eq : (box12430_14_gram10_right.bind (run row12430Orientation.signs 3 0x403232414031)) = box12430_14_gram18_run0 := by decide +kernel

private theorem box12430_14_gram18_run : box12430_14_gram10_right.bind (run row12430Orientation.signs 3 0x403232414031) = box12430_14_gram18_run0 :=
  box12430_14_gram18_run0_eq

def box12430_14_gram18 : Tree 12 := .close 3 0x403232414031
private theorem box12430_14_gram18_checked : box12430_14_gram18.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box12430_14_gram18_run (by decide +kernel)

def box12430_14_gram10 : Tree 12 := .split 4 0x43b774a242a74275 3 4 (96986607537119) box12430_14_gram11 box12430_14_gram18
private theorem box12430_14_gram10_checked : box12430_14_gram10.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12430_14_gram10_run box12430_14_gram10_left_eq box12430_14_gram10_right_eq box12430_14_gram11_checked box12430_14_gram18_checked

def box12430_14_gram0 : Tree 12 := .split 2 0x21303270 4 7 (-133202044065257) box12430_14_gram1 box12430_14_gram10
private theorem box12430_14_gram0_checked : box12430_14_gram0.checkToFrom row12430Orientation.signs (fun _ => false) box12430_14_start = true :=
  Tree.checkToFrom_split_eq box12430_14_gram0_run box12430_14_gram0_left_eq box12430_14_gram0_right_eq box12430_14_gram1_checked box12430_14_gram10_checked

def box12430_14 : CoherenceTree 12 := .box box12430_14_gram0

theorem box12430_14_checked : box12430_14.withAngles row12430Pattern row12430Orientation.signs row12430Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12430Pattern) (s := row12430Orientation.signs) (cuts := row12430Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12430_14_gram0)
    box12430_14_start_eq box12430_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
