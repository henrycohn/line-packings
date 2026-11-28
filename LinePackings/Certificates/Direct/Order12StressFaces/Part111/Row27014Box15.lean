module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27014 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27014_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27014Pattern row27014Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27014_15_start : Option (Grid 12) := box27014_15_startRows.map Grid.ofRows
private theorem box27014_15_start_eq : (some (angleStart row27014Pattern row27014Cuts (209329421742506, 209698857649439))) = box27014_15_start := by decide +kernel

private def box27014_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_start.bind (run row27014Orientation.signs 8 0x541092b7b28760826152605250212150))).map Grid.toRows)
private def box27014_15_gram0_run0 : Option (Grid 12) := box27014_15_gram0_run0Rows.map Grid.ofRows
private theorem box27014_15_gram0_run0_eq : (box27014_15_start.bind (run row27014Orientation.signs 8 0x541092b7b28760826152605250212150)) = box27014_15_gram0_run0 := by decide +kernel

private theorem box27014_15_gram0_run : box27014_15_start.bind (run row27014Orientation.signs 8 0x541092b7b28760826152605250212150) = box27014_15_gram0_run0 :=
  box27014_15_gram0_run0_eq

private def box27014_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram0_run0 0 0 4 6 (-119787614801521) false).map Grid.toRows)
private def box27014_15_gram0_left : Option (Grid 12) := box27014_15_gram0_leftRows.map Grid.ofRows
private theorem box27014_15_gram0_left_eq : splitChild? row27014Orientation.signs box27014_15_gram0_run0 0 0 4 6 (-119787614801521) false = box27014_15_gram0_left := by decide +kernel

private def box27014_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram0_run0 0 0 4 6 (-119787614801521) true).map Grid.toRows)
private def box27014_15_gram0_right : Option (Grid 12) := box27014_15_gram0_rightRows.map Grid.ofRows
private theorem box27014_15_gram0_right_eq : splitChild? row27014Orientation.signs box27014_15_gram0_run0 0 0 4 6 (-119787614801521) true = box27014_15_gram0_right := by decide +kernel

private theorem box27014_15_gram1_run : box27014_15_gram0_left.bind (run row27014Orientation.signs 0 0x0) = box27014_15_gram0_left :=
  run_from_zero row27014Orientation.signs 0 box27014_15_gram0_left

private def box27014_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram0_left 0 0 0 6 (120901434100608) false).map Grid.toRows)
private def box27014_15_gram1_left : Option (Grid 12) := box27014_15_gram1_leftRows.map Grid.ofRows
private theorem box27014_15_gram1_left_eq : splitChild? row27014Orientation.signs box27014_15_gram0_left 0 0 0 6 (120901434100608) false = box27014_15_gram1_left := by decide +kernel

private def box27014_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram0_left 0 0 0 6 (120901434100608) true).map Grid.toRows)
private def box27014_15_gram1_right : Option (Grid 12) := box27014_15_gram1_rightRows.map Grid.ofRows
private theorem box27014_15_gram1_right_eq : splitChild? row27014Orientation.signs box27014_15_gram0_left 0 0 0 6 (120901434100608) true = box27014_15_gram1_right := by decide +kernel

private def box27014_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram1_left.bind (run row27014Orientation.signs 2 0x42656520))).map Grid.toRows)
private def box27014_15_gram2_run0 : Option (Grid 12) := box27014_15_gram2_run0Rows.map Grid.ofRows
private theorem box27014_15_gram2_run0_eq : (box27014_15_gram1_left.bind (run row27014Orientation.signs 2 0x42656520)) = box27014_15_gram2_run0 := by decide +kernel

private theorem box27014_15_gram2_run : box27014_15_gram1_left.bind (run row27014Orientation.signs 2 0x42656520) = box27014_15_gram2_run0 :=
  box27014_15_gram2_run0_eq

private def box27014_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram2_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27014_15_gram2_left : Option (Grid 12) := box27014_15_gram2_leftRows.map Grid.ofRows
private theorem box27014_15_gram2_left_eq : splitChild? row27014Orientation.signs box27014_15_gram2_run0 0 0 4 6 (-164743236225480) false = box27014_15_gram2_left := by decide +kernel

private def box27014_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram2_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27014_15_gram2_right : Option (Grid 12) := box27014_15_gram2_rightRows.map Grid.ofRows
private theorem box27014_15_gram2_right_eq : splitChild? row27014Orientation.signs box27014_15_gram2_run0 0 0 4 6 (-164743236225480) true = box27014_15_gram2_right := by decide +kernel

private theorem box27014_15_gram3_run : box27014_15_gram2_left.bind (run row27014Orientation.signs 0 0x0) = box27014_15_gram2_left :=
  run_from_zero row27014Orientation.signs 0 box27014_15_gram2_left

private def box27014_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram2_left 0 0 0 6 (82322850423057) false).map Grid.toRows)
private def box27014_15_gram3_left : Option (Grid 12) := box27014_15_gram3_leftRows.map Grid.ofRows
private theorem box27014_15_gram3_left_eq : splitChild? row27014Orientation.signs box27014_15_gram2_left 0 0 0 6 (82322850423057) false = box27014_15_gram3_left := by decide +kernel

private def box27014_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram2_left 0 0 0 6 (82322850423057) true).map Grid.toRows)
private def box27014_15_gram3_right : Option (Grid 12) := box27014_15_gram3_rightRows.map Grid.ofRows
private theorem box27014_15_gram3_right_eq : splitChild? row27014Orientation.signs box27014_15_gram2_left 0 0 0 6 (82322850423057) true = box27014_15_gram3_right := by decide +kernel

private def box27014_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram3_left.bind (run row27014Orientation.signs 3 0x631050626140))).map Grid.toRows)
private def box27014_15_gram4_run0 : Option (Grid 12) := box27014_15_gram4_run0Rows.map Grid.ofRows
private theorem box27014_15_gram4_run0_eq : (box27014_15_gram3_left.bind (run row27014Orientation.signs 3 0x631050626140)) = box27014_15_gram4_run0 := by decide +kernel

private theorem box27014_15_gram4_run : box27014_15_gram3_left.bind (run row27014Orientation.signs 3 0x631050626140) = box27014_15_gram4_run0 :=
  box27014_15_gram4_run0_eq

private def box27014_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram4_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27014_15_gram4_left : Option (Grid 12) := box27014_15_gram4_leftRows.map Grid.ofRows
private theorem box27014_15_gram4_left_eq : splitChild? row27014Orientation.signs box27014_15_gram4_run0 0 0 4 6 (-187221046937460) false = box27014_15_gram4_left := by decide +kernel

private def box27014_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram4_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27014_15_gram4_right : Option (Grid 12) := box27014_15_gram4_rightRows.map Grid.ofRows
private theorem box27014_15_gram4_right_eq : splitChild? row27014Orientation.signs box27014_15_gram4_run0 0 0 4 6 (-187221046937460) true = box27014_15_gram4_right := by decide +kernel

private def box27014_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram4_left.bind (run row27014Orientation.signs 8 0x60949064905390439062936463406394))).map Grid.toRows)
private def box27014_15_gram5_run0 : Option (Grid 12) := box27014_15_gram5_run0Rows.map Grid.ofRows
private theorem box27014_15_gram5_run0_eq : (box27014_15_gram4_left.bind (run row27014Orientation.signs 8 0x60949064905390439062936463406394)) = box27014_15_gram5_run0 := by decide +kernel

private theorem box27014_15_gram5_run : box27014_15_gram4_left.bind (run row27014Orientation.signs 8 0x60949064905390439062936463406394) = box27014_15_gram5_run0 :=
  box27014_15_gram5_run0_eq

def box27014_15_gram5 : Tree 12 := .close 8 0x60949064905390439062936463406394
private theorem box27014_15_gram5_checked : box27014_15_gram5.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box27014_15_gram5_run (by decide +kernel)

private def box27014_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram4_right.bind (run row27014Orientation.signs 6 0x609490649043906293646340))).map Grid.toRows)
private def box27014_15_gram6_run0 : Option (Grid 12) := box27014_15_gram6_run0Rows.map Grid.ofRows
private theorem box27014_15_gram6_run0_eq : (box27014_15_gram4_right.bind (run row27014Orientation.signs 6 0x609490649043906293646340)) = box27014_15_gram6_run0 := by decide +kernel

private theorem box27014_15_gram6_run : box27014_15_gram4_right.bind (run row27014Orientation.signs 6 0x609490649043906293646340) = box27014_15_gram6_run0 :=
  box27014_15_gram6_run0_eq

def box27014_15_gram6 : Tree 12 := .close 6 0x609490649043906293646340
private theorem box27014_15_gram6_checked : box27014_15_gram6.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box27014_15_gram6_run (by decide +kernel)

def box27014_15_gram4 : Tree 12 := .split 3 0x631050626140 4 6 (-187221046937460) box27014_15_gram5 box27014_15_gram6
private theorem box27014_15_gram4_checked : box27014_15_gram4.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box27014_15_gram4_run box27014_15_gram4_left_eq box27014_15_gram4_right_eq box27014_15_gram5_checked box27014_15_gram6_checked

private theorem box27014_15_gram7_run : box27014_15_gram3_right.bind (run row27014Orientation.signs 0 0x0) = box27014_15_gram3_right :=
  run_from_zero row27014Orientation.signs 0 box27014_15_gram3_right

private def box27014_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram3_right 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27014_15_gram7_left : Option (Grid 12) := box27014_15_gram7_leftRows.map Grid.ofRows
private theorem box27014_15_gram7_left_eq : splitChild? row27014Orientation.signs box27014_15_gram3_right 0 0 4 6 (-187221046937460) false = box27014_15_gram7_left := by decide +kernel

private def box27014_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram3_right 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27014_15_gram7_right : Option (Grid 12) := box27014_15_gram7_rightRows.map Grid.ofRows
private theorem box27014_15_gram7_right_eq : splitChild? row27014Orientation.signs box27014_15_gram3_right 0 0 4 6 (-187221046937460) true = box27014_15_gram7_right := by decide +kernel

private def box27014_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram7_left.bind (run row27014Orientation.signs 32 0x82408420429680966094906292819041918098404265986480439062928184909864804390629281849090319130986480439062928190318490913098648043903184909130906290319253914390439364328063949864804380618460216063406140))).map Grid.toRows)
private def box27014_15_gram8_run0 : Option (Grid 12) := box27014_15_gram8_run0Rows.map Grid.ofRows
private theorem box27014_15_gram8_run0_eq : (box27014_15_gram7_left.bind (run row27014Orientation.signs 32 0x82408420429680966094906292819041918098404265986480439062928184909864804390629281849090319130986480439062928190318490913098648043903184909130906290319253914390439364328063949864804380618460216063406140)) = box27014_15_gram8_run0 := by decide +kernel

private def box27014_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram8_run0.bind (run row27014Orientation.signs 18 0x824084204296809660949062928190419180984042659864804390629281849098648043))).map Grid.toRows)
private def box27014_15_gram8_run32 : Option (Grid 12) := box27014_15_gram8_run32Rows.map Grid.ofRows
private theorem box27014_15_gram8_run32_eq : (box27014_15_gram8_run0.bind (run row27014Orientation.signs 18 0x824084204296809660949062928190419180984042659864804390629281849098648043)) = box27014_15_gram8_run32 := by decide +kernel

private theorem box27014_15_gram8_run : box27014_15_gram7_left.bind (run row27014Orientation.signs 50 0x82408420429680966094906292819041918098404265986480439062928184909864804390629281849090319130986480439062928190318490913098648043903184909130906290319253914390439364328063949864804380618460216063406140) = box27014_15_gram8_run32 :=
  run_from_eq row27014Orientation.signs 32 18 0x82408420429680966094906292819041918098404265986480439062928184909864804390629281849090319130986480439062928190318490913098648043903184909130906290319253914390439364328063949864804380618460216063406140 box27014_15_gram8_run0_eq (box27014_15_gram8_run32_eq)

def box27014_15_gram8 : Tree 12 := .close 50 0x82408420429680966094906292819041918098404265986480439062928184909864804390629281849090319130986480439062928190318490913098648043903184909130906290319253914390439364328063949864804380618460216063406140
private theorem box27014_15_gram8_checked : box27014_15_gram8.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box27014_15_gram8_run (by decide +kernel)

private def box27014_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram7_right.bind (run row27014Orientation.signs 8 0x60949064906290319143904393646340))).map Grid.toRows)
private def box27014_15_gram9_run0 : Option (Grid 12) := box27014_15_gram9_run0Rows.map Grid.ofRows
private theorem box27014_15_gram9_run0_eq : (box27014_15_gram7_right.bind (run row27014Orientation.signs 8 0x60949064906290319143904393646340)) = box27014_15_gram9_run0 := by decide +kernel

private theorem box27014_15_gram9_run : box27014_15_gram7_right.bind (run row27014Orientation.signs 8 0x60949064906290319143904393646340) = box27014_15_gram9_run0 :=
  box27014_15_gram9_run0_eq

def box27014_15_gram9 : Tree 12 := .close 8 0x60949064906290319143904393646340
private theorem box27014_15_gram9_checked : box27014_15_gram9.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box27014_15_gram9_run (by decide +kernel)

def box27014_15_gram7 : Tree 12 := .split 0 0x0 4 6 (-187221046937460) box27014_15_gram8 box27014_15_gram9
private theorem box27014_15_gram7_checked : box27014_15_gram7.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box27014_15_gram7_run box27014_15_gram7_left_eq box27014_15_gram7_right_eq box27014_15_gram8_checked box27014_15_gram9_checked

def box27014_15_gram3 : Tree 12 := .split 0 0x0 0 6 (82322850423057) box27014_15_gram4 box27014_15_gram7
private theorem box27014_15_gram3_checked : box27014_15_gram3.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box27014_15_gram3_run box27014_15_gram3_left_eq box27014_15_gram3_right_eq box27014_15_gram4_checked box27014_15_gram7_checked

private theorem box27014_15_gram10_run : box27014_15_gram2_right.bind (run row27014Orientation.signs 0 0x0) = box27014_15_gram2_right :=
  run_from_zero row27014Orientation.signs 0 box27014_15_gram2_right

private def box27014_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram2_right 0 0 0 6 (82322850423057) false).map Grid.toRows)
private def box27014_15_gram10_left : Option (Grid 12) := box27014_15_gram10_leftRows.map Grid.ofRows
private theorem box27014_15_gram10_left_eq : splitChild? row27014Orientation.signs box27014_15_gram2_right 0 0 0 6 (82322850423057) false = box27014_15_gram10_left := by decide +kernel

private def box27014_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram2_right 0 0 0 6 (82322850423057) true).map Grid.toRows)
private def box27014_15_gram10_right : Option (Grid 12) := box27014_15_gram10_rightRows.map Grid.ofRows
private theorem box27014_15_gram10_right_eq : splitChild? row27014Orientation.signs box27014_15_gram2_right 0 0 0 6 (82322850423057) true = box27014_15_gram10_right := by decide +kernel

private def box27014_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram10_left.bind (run row27014Orientation.signs 9 0x3250215092b7b28732655062876163406140))).map Grid.toRows)
private def box27014_15_gram11_run0 : Option (Grid 12) := box27014_15_gram11_run0Rows.map Grid.ofRows
private theorem box27014_15_gram11_run0_eq : (box27014_15_gram10_left.bind (run row27014Orientation.signs 9 0x3250215092b7b28732655062876163406140)) = box27014_15_gram11_run0 := by decide +kernel

private theorem box27014_15_gram11_run : box27014_15_gram10_left.bind (run row27014Orientation.signs 9 0x3250215092b7b28732655062876163406140) = box27014_15_gram11_run0 :=
  box27014_15_gram11_run0_eq

private def box27014_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram11_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27014_15_gram11_left : Option (Grid 12) := box27014_15_gram11_leftRows.map Grid.ofRows
private theorem box27014_15_gram11_left_eq : splitChild? row27014Orientation.signs box27014_15_gram11_run0 0 0 4 6 (-142265425513501) false = box27014_15_gram11_left := by decide +kernel

private def box27014_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram11_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27014_15_gram11_right : Option (Grid 12) := box27014_15_gram11_rightRows.map Grid.ofRows
private theorem box27014_15_gram11_right_eq : splitChild? row27014Orientation.signs box27014_15_gram11_run0 0 0 4 6 (-142265425513501) true = box27014_15_gram11_right := by decide +kernel

private def box27014_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram11_left.bind (run row27014Orientation.signs 7 0x6094906490539043906293646340))).map Grid.toRows)
private def box27014_15_gram12_run0 : Option (Grid 12) := box27014_15_gram12_run0Rows.map Grid.ofRows
private theorem box27014_15_gram12_run0_eq : (box27014_15_gram11_left.bind (run row27014Orientation.signs 7 0x6094906490539043906293646340)) = box27014_15_gram12_run0 := by decide +kernel

private theorem box27014_15_gram12_run : box27014_15_gram11_left.bind (run row27014Orientation.signs 7 0x6094906490539043906293646340) = box27014_15_gram12_run0 :=
  box27014_15_gram12_run0_eq

def box27014_15_gram12 : Tree 12 := .close 7 0x6094906490539043906293646340
private theorem box27014_15_gram12_checked : box27014_15_gram12.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box27014_15_gram12_run (by decide +kernel)

private def box27014_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram11_right.bind (run row27014Orientation.signs 24 0x90649083906260528042604250428432543280324231324092b7b2874296986493648463986187614231216063406140))).map Grid.toRows)
private def box27014_15_gram13_run0 : Option (Grid 12) := box27014_15_gram13_run0Rows.map Grid.ofRows
private theorem box27014_15_gram13_run0_eq : (box27014_15_gram11_right.bind (run row27014Orientation.signs 24 0x90649083906260528042604250428432543280324231324092b7b2874296986493648463986187614231216063406140)) = box27014_15_gram13_run0 := by decide +kernel

private theorem box27014_15_gram13_run : box27014_15_gram11_right.bind (run row27014Orientation.signs 24 0x90649083906260528042604250428432543280324231324092b7b2874296986493648463986187614231216063406140) = box27014_15_gram13_run0 :=
  box27014_15_gram13_run0_eq

def box27014_15_gram13 : Tree 12 := .close 24 0x90649083906260528042604250428432543280324231324092b7b2874296986493648463986187614231216063406140
private theorem box27014_15_gram13_checked : box27014_15_gram13.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box27014_15_gram13_run (by decide +kernel)

def box27014_15_gram11 : Tree 12 := .split 9 0x3250215092b7b28732655062876163406140 4 6 (-142265425513501) box27014_15_gram12 box27014_15_gram13
private theorem box27014_15_gram11_checked : box27014_15_gram11.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box27014_15_gram11_run box27014_15_gram11_left_eq box27014_15_gram11_right_eq box27014_15_gram12_checked box27014_15_gram13_checked

private def box27014_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram10_right.bind (run row27014Orientation.signs 11 0x92b7b287914390438761328061409364614390626340))).map Grid.toRows)
private def box27014_15_gram14_run0 : Option (Grid 12) := box27014_15_gram14_run0Rows.map Grid.ofRows
private theorem box27014_15_gram14_run0_eq : (box27014_15_gram10_right.bind (run row27014Orientation.signs 11 0x92b7b287914390438761328061409364614390626340)) = box27014_15_gram14_run0 := by decide +kernel

private theorem box27014_15_gram14_run : box27014_15_gram10_right.bind (run row27014Orientation.signs 11 0x92b7b287914390438761328061409364614390626340) = box27014_15_gram14_run0 :=
  box27014_15_gram14_run0_eq

private def box27014_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram14_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27014_15_gram14_left : Option (Grid 12) := box27014_15_gram14_leftRows.map Grid.ofRows
private theorem box27014_15_gram14_left_eq : splitChild? row27014Orientation.signs box27014_15_gram14_run0 0 0 4 6 (-142265425513501) false = box27014_15_gram14_left := by decide +kernel

private def box27014_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram14_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27014_15_gram14_right : Option (Grid 12) := box27014_15_gram14_rightRows.map Grid.ofRows
private theorem box27014_15_gram14_right_eq : splitChild? row27014Orientation.signs box27014_15_gram14_run0 0 0 4 6 (-142265425513501) true = box27014_15_gram14_right := by decide +kernel

private def box27014_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram14_left.bind (run row27014Orientation.signs 10 0x6042423121403210423121404296423121606140))).map Grid.toRows)
private def box27014_15_gram15_run0 : Option (Grid 12) := box27014_15_gram15_run0Rows.map Grid.ofRows
private theorem box27014_15_gram15_run0_eq : (box27014_15_gram14_left.bind (run row27014Orientation.signs 10 0x6042423121403210423121404296423121606140)) = box27014_15_gram15_run0 := by decide +kernel

private theorem box27014_15_gram15_run : box27014_15_gram14_left.bind (run row27014Orientation.signs 10 0x6042423121403210423121404296423121606140) = box27014_15_gram15_run0 :=
  box27014_15_gram15_run0_eq

def box27014_15_gram15 : Tree 12 := .close 10 0x6042423121403210423121404296423121606140
private theorem box27014_15_gram15_checked : box27014_15_gram15.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box27014_15_gram15_run (by decide +kernel)

private def box27014_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram14_right.bind (run row27014Orientation.signs 4 0x9430931093649064))).map Grid.toRows)
private def box27014_15_gram16_run0 : Option (Grid 12) := box27014_15_gram16_run0Rows.map Grid.ofRows
private theorem box27014_15_gram16_run0_eq : (box27014_15_gram14_right.bind (run row27014Orientation.signs 4 0x9430931093649064)) = box27014_15_gram16_run0 := by decide +kernel

private theorem box27014_15_gram16_run : box27014_15_gram14_right.bind (run row27014Orientation.signs 4 0x9430931093649064) = box27014_15_gram16_run0 :=
  box27014_15_gram16_run0_eq

def box27014_15_gram16 : Tree 12 := .close 4 0x9430931093649064
private theorem box27014_15_gram16_checked : box27014_15_gram16.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box27014_15_gram16_run (by decide +kernel)

def box27014_15_gram14 : Tree 12 := .split 11 0x92b7b287914390438761328061409364614390626340 4 6 (-142265425513501) box27014_15_gram15 box27014_15_gram16
private theorem box27014_15_gram14_checked : box27014_15_gram14.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box27014_15_gram14_run box27014_15_gram14_left_eq box27014_15_gram14_right_eq box27014_15_gram15_checked box27014_15_gram16_checked

def box27014_15_gram10 : Tree 12 := .split 0 0x0 0 6 (82322850423057) box27014_15_gram11 box27014_15_gram14
private theorem box27014_15_gram10_checked : box27014_15_gram10.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27014_15_gram10_run box27014_15_gram10_left_eq box27014_15_gram10_right_eq box27014_15_gram11_checked box27014_15_gram14_checked

def box27014_15_gram2 : Tree 12 := .split 2 0x42656520 4 6 (-164743236225480) box27014_15_gram3 box27014_15_gram10
private theorem box27014_15_gram2_checked : box27014_15_gram2.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27014_15_gram2_run box27014_15_gram2_left_eq box27014_15_gram2_right_eq box27014_15_gram3_checked box27014_15_gram10_checked

private def box27014_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram1_right.bind (run row27014Orientation.signs 3 0x328080626120))).map Grid.toRows)
private def box27014_15_gram17_run0 : Option (Grid 12) := box27014_15_gram17_run0Rows.map Grid.ofRows
private theorem box27014_15_gram17_run0_eq : (box27014_15_gram1_right.bind (run row27014Orientation.signs 3 0x328080626120)) = box27014_15_gram17_run0 := by decide +kernel

private theorem box27014_15_gram17_run : box27014_15_gram1_right.bind (run row27014Orientation.signs 3 0x328080626120) = box27014_15_gram17_run0 :=
  box27014_15_gram17_run0_eq

private def box27014_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram17_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27014_15_gram17_left : Option (Grid 12) := box27014_15_gram17_leftRows.map Grid.ofRows
private theorem box27014_15_gram17_left_eq : splitChild? row27014Orientation.signs box27014_15_gram17_run0 0 0 4 6 (-164743236225480) false = box27014_15_gram17_left := by decide +kernel

private def box27014_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram17_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27014_15_gram17_right : Option (Grid 12) := box27014_15_gram17_rightRows.map Grid.ofRows
private theorem box27014_15_gram17_right_eq : splitChild? row27014Orientation.signs box27014_15_gram17_run0 0 0 4 6 (-164743236225480) true = box27014_15_gram17_right := by decide +kernel

private def box27014_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram17_left.bind (run row27014Orientation.signs 10 0x428092b7b2874231872121804296639480438460))).map Grid.toRows)
private def box27014_15_gram18_run0 : Option (Grid 12) := box27014_15_gram18_run0Rows.map Grid.ofRows
private theorem box27014_15_gram18_run0_eq : (box27014_15_gram17_left.bind (run row27014Orientation.signs 10 0x428092b7b2874231872121804296639480438460)) = box27014_15_gram18_run0 := by decide +kernel

private theorem box27014_15_gram18_run : box27014_15_gram17_left.bind (run row27014Orientation.signs 10 0x428092b7b2874231872121804296639480438460) = box27014_15_gram18_run0 :=
  box27014_15_gram18_run0_eq

private def box27014_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram18_run0 0 0 0 6 (159480017778159) false).map Grid.toRows)
private def box27014_15_gram18_left : Option (Grid 12) := box27014_15_gram18_leftRows.map Grid.ofRows
private theorem box27014_15_gram18_left_eq : splitChild? row27014Orientation.signs box27014_15_gram18_run0 0 0 0 6 (159480017778159) false = box27014_15_gram18_left := by decide +kernel

private def box27014_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram18_run0 0 0 0 6 (159480017778159) true).map Grid.toRows)
private def box27014_15_gram18_right : Option (Grid 12) := box27014_15_gram18_rightRows.map Grid.ofRows
private theorem box27014_15_gram18_right_eq : splitChild? row27014Orientation.signs box27014_15_gram18_run0 0 0 0 6 (159480017778159) true = box27014_15_gram18_right := by decide +kernel

private def box27014_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram18_left.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_15_gram19_run0 : Option (Grid 12) := box27014_15_gram19_run0Rows.map Grid.ofRows
private theorem box27014_15_gram19_run0_eq : (box27014_15_gram18_left.bind (run row27014Orientation.signs 1 0x9062)) = box27014_15_gram19_run0 := by decide +kernel

private theorem box27014_15_gram19_run : box27014_15_gram18_left.bind (run row27014Orientation.signs 1 0x9062) = box27014_15_gram19_run0 :=
  box27014_15_gram19_run0_eq

private def box27014_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram19_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27014_15_gram19_left : Option (Grid 12) := box27014_15_gram19_leftRows.map Grid.ofRows
private theorem box27014_15_gram19_left_eq : splitChild? row27014Orientation.signs box27014_15_gram19_run0 0 0 4 6 (-187221046937460) false = box27014_15_gram19_left := by decide +kernel

private def box27014_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram19_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27014_15_gram19_right : Option (Grid 12) := box27014_15_gram19_rightRows.map Grid.ofRows
private theorem box27014_15_gram19_right_eq : splitChild? row27014Orientation.signs box27014_15_gram19_run0 0 0 4 6 (-187221046937460) true = box27014_15_gram19_right := by decide +kernel

private def box27014_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram19_left.bind (run row27014Orientation.signs 15 0x982080969086906282619280218098609840908698648143804384606140))).map Grid.toRows)
private def box27014_15_gram20_run0 : Option (Grid 12) := box27014_15_gram20_run0Rows.map Grid.ofRows
private theorem box27014_15_gram20_run0_eq : (box27014_15_gram19_left.bind (run row27014Orientation.signs 15 0x982080969086906282619280218098609840908698648143804384606140)) = box27014_15_gram20_run0 := by decide +kernel

private theorem box27014_15_gram20_run : box27014_15_gram19_left.bind (run row27014Orientation.signs 15 0x982080969086906282619280218098609840908698648143804384606140) = box27014_15_gram20_run0 :=
  box27014_15_gram20_run0_eq

def box27014_15_gram20 : Tree 12 := .close 15 0x982080969086906282619280218098609840908698648143804384606140
private theorem box27014_15_gram20_checked : box27014_15_gram20.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box27014_15_gram20_run (by decide +kernel)

private def box27014_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram19_right.bind (run row27014Orientation.signs 9 0x843084208042428082408420429680969864))).map Grid.toRows)
private def box27014_15_gram21_run0 : Option (Grid 12) := box27014_15_gram21_run0Rows.map Grid.ofRows
private theorem box27014_15_gram21_run0_eq : (box27014_15_gram19_right.bind (run row27014Orientation.signs 9 0x843084208042428082408420429680969864)) = box27014_15_gram21_run0 := by decide +kernel

private theorem box27014_15_gram21_run : box27014_15_gram19_right.bind (run row27014Orientation.signs 9 0x843084208042428082408420429680969864) = box27014_15_gram21_run0 :=
  box27014_15_gram21_run0_eq

def box27014_15_gram21 : Tree 12 := .close 9 0x843084208042428082408420429680969864
private theorem box27014_15_gram21_checked : box27014_15_gram21.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box27014_15_gram21_run (by decide +kernel)

def box27014_15_gram19 : Tree 12 := .split 1 0x9062 4 6 (-187221046937460) box27014_15_gram20 box27014_15_gram21
private theorem box27014_15_gram19_checked : box27014_15_gram19.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box27014_15_gram19_run box27014_15_gram19_left_eq box27014_15_gram19_right_eq box27014_15_gram20_checked box27014_15_gram21_checked

private def box27014_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram18_right.bind (run row27014Orientation.signs 1 0x4360))).map Grid.toRows)
private def box27014_15_gram22_run0 : Option (Grid 12) := box27014_15_gram22_run0Rows.map Grid.ofRows
private theorem box27014_15_gram22_run0_eq : (box27014_15_gram18_right.bind (run row27014Orientation.signs 1 0x4360)) = box27014_15_gram22_run0 := by decide +kernel

private theorem box27014_15_gram22_run : box27014_15_gram18_right.bind (run row27014Orientation.signs 1 0x4360) = box27014_15_gram22_run0 :=
  box27014_15_gram22_run0_eq

def box27014_15_gram22 : Tree 12 := .close 1 0x4360
private theorem box27014_15_gram22_checked : box27014_15_gram22.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box27014_15_gram22_run (by decide +kernel)

def box27014_15_gram18 : Tree 12 := .split 10 0x428092b7b2874231872121804296639480438460 0 6 (159480017778159) box27014_15_gram19 box27014_15_gram22
private theorem box27014_15_gram18_checked : box27014_15_gram18.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box27014_15_gram18_run box27014_15_gram18_left_eq box27014_15_gram18_right_eq box27014_15_gram19_checked box27014_15_gram22_checked

private def box27014_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram17_right.bind (run row27014Orientation.signs 17 0x42656542426565424265654242656542426565424265654242656542426565424296))).map Grid.toRows)
private def box27014_15_gram23_run0 : Option (Grid 12) := box27014_15_gram23_run0Rows.map Grid.ofRows
private theorem box27014_15_gram23_run0_eq : (box27014_15_gram17_right.bind (run row27014Orientation.signs 17 0x42656542426565424265654242656542426565424265654242656542426565424296)) = box27014_15_gram23_run0 := by decide +kernel

private theorem box27014_15_gram23_run : box27014_15_gram17_right.bind (run row27014Orientation.signs 17 0x42656542426565424265654242656542426565424265654242656542426565424296) = box27014_15_gram23_run0 :=
  box27014_15_gram23_run0_eq

private def box27014_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram23_run0 0 0 0 6 (159480017778159) false).map Grid.toRows)
private def box27014_15_gram23_left : Option (Grid 12) := box27014_15_gram23_leftRows.map Grid.ofRows
private theorem box27014_15_gram23_left_eq : splitChild? row27014Orientation.signs box27014_15_gram23_run0 0 0 0 6 (159480017778159) false = box27014_15_gram23_left := by decide +kernel

private def box27014_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram23_run0 0 0 0 6 (159480017778159) true).map Grid.toRows)
private def box27014_15_gram23_right : Option (Grid 12) := box27014_15_gram23_rightRows.map Grid.ofRows
private theorem box27014_15_gram23_right_eq : splitChild? row27014Orientation.signs box27014_15_gram23_run0 0 0 0 6 (159480017778159) true = box27014_15_gram23_right := by decide +kernel

private def box27014_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram23_left.bind (run row27014Orientation.signs 6 0x903190639143936490626340))).map Grid.toRows)
private def box27014_15_gram24_run0 : Option (Grid 12) := box27014_15_gram24_run0Rows.map Grid.ofRows
private theorem box27014_15_gram24_run0_eq : (box27014_15_gram23_left.bind (run row27014Orientation.signs 6 0x903190639143936490626340)) = box27014_15_gram24_run0 := by decide +kernel

private theorem box27014_15_gram24_run : box27014_15_gram23_left.bind (run row27014Orientation.signs 6 0x903190639143936490626340) = box27014_15_gram24_run0 :=
  box27014_15_gram24_run0_eq

private def box27014_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram24_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27014_15_gram24_left : Option (Grid 12) := box27014_15_gram24_leftRows.map Grid.ofRows
private theorem box27014_15_gram24_left_eq : splitChild? row27014Orientation.signs box27014_15_gram24_run0 0 0 4 6 (-142265425513501) false = box27014_15_gram24_left := by decide +kernel

private def box27014_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram24_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27014_15_gram24_right : Option (Grid 12) := box27014_15_gram24_rightRows.map Grid.ofRows
private theorem box27014_15_gram24_right_eq : splitChild? row27014Orientation.signs box27014_15_gram24_run0 0 0 4 6 (-142265425513501) true = box27014_15_gram24_right := by decide +kernel

private def box27014_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram24_left.bind (run row27014Orientation.signs 26 0x84308420809690869864906280426042423184213280214042969253804342313280216080964265986493648463614363406140))).map Grid.toRows)
private def box27014_15_gram25_run0 : Option (Grid 12) := box27014_15_gram25_run0Rows.map Grid.ofRows
private theorem box27014_15_gram25_run0_eq : (box27014_15_gram24_left.bind (run row27014Orientation.signs 26 0x84308420809690869864906280426042423184213280214042969253804342313280216080964265986493648463614363406140)) = box27014_15_gram25_run0 := by decide +kernel

private theorem box27014_15_gram25_run : box27014_15_gram24_left.bind (run row27014Orientation.signs 26 0x84308420809690869864906280426042423184213280214042969253804342313280216080964265986493648463614363406140) = box27014_15_gram25_run0 :=
  box27014_15_gram25_run0_eq

def box27014_15_gram25 : Tree 12 := .close 26 0x84308420809690869864906280426042423184213280214042969253804342313280216080964265986493648463614363406140
private theorem box27014_15_gram25_checked : box27014_15_gram25.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box27014_15_gram25_run (by decide +kernel)

private def box27014_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram24_right.bind (run row27014Orientation.signs 11 0x42604296925360424231216061404296936461436340))).map Grid.toRows)
private def box27014_15_gram26_run0 : Option (Grid 12) := box27014_15_gram26_run0Rows.map Grid.ofRows
private theorem box27014_15_gram26_run0_eq : (box27014_15_gram24_right.bind (run row27014Orientation.signs 11 0x42604296925360424231216061404296936461436340)) = box27014_15_gram26_run0 := by decide +kernel

private theorem box27014_15_gram26_run : box27014_15_gram24_right.bind (run row27014Orientation.signs 11 0x42604296925360424231216061404296936461436340) = box27014_15_gram26_run0 :=
  box27014_15_gram26_run0_eq

def box27014_15_gram26 : Tree 12 := .close 11 0x42604296925360424231216061404296936461436340
private theorem box27014_15_gram26_checked : box27014_15_gram26.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box27014_15_gram26_run (by decide +kernel)

def box27014_15_gram24 : Tree 12 := .split 6 0x903190639143936490626340 4 6 (-142265425513501) box27014_15_gram25 box27014_15_gram26
private theorem box27014_15_gram24_checked : box27014_15_gram24.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box27014_15_gram24_run box27014_15_gram24_left_eq box27014_15_gram24_right_eq box27014_15_gram25_checked box27014_15_gram26_checked

private def box27014_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram23_right.bind (run row27014Orientation.signs 8 0x80424280804342318460216061406120))).map Grid.toRows)
private def box27014_15_gram27_run0 : Option (Grid 12) := box27014_15_gram27_run0Rows.map Grid.ofRows
private theorem box27014_15_gram27_run0_eq : (box27014_15_gram23_right.bind (run row27014Orientation.signs 8 0x80424280804342318460216061406120)) = box27014_15_gram27_run0 := by decide +kernel

private theorem box27014_15_gram27_run : box27014_15_gram23_right.bind (run row27014Orientation.signs 8 0x80424280804342318460216061406120) = box27014_15_gram27_run0 :=
  box27014_15_gram27_run0_eq

def box27014_15_gram27 : Tree 12 := .close 8 0x80424280804342318460216061406120
private theorem box27014_15_gram27_checked : box27014_15_gram27.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box27014_15_gram27_run (by decide +kernel)

def box27014_15_gram23 : Tree 12 := .split 17 0x42656542426565424265654242656542426565424265654242656542426565424296 0 6 (159480017778159) box27014_15_gram24 box27014_15_gram27
private theorem box27014_15_gram23_checked : box27014_15_gram23.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box27014_15_gram23_run box27014_15_gram23_left_eq box27014_15_gram23_right_eq box27014_15_gram24_checked box27014_15_gram27_checked

def box27014_15_gram17 : Tree 12 := .split 3 0x328080626120 4 6 (-164743236225480) box27014_15_gram18 box27014_15_gram23
private theorem box27014_15_gram17_checked : box27014_15_gram17.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27014_15_gram17_run box27014_15_gram17_left_eq box27014_15_gram17_right_eq box27014_15_gram18_checked box27014_15_gram23_checked

def box27014_15_gram1 : Tree 12 := .split 0 0x0 0 6 (120901434100608) box27014_15_gram2 box27014_15_gram17
private theorem box27014_15_gram1_checked : box27014_15_gram1.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27014_15_gram1_run box27014_15_gram1_left_eq box27014_15_gram1_right_eq box27014_15_gram2_checked box27014_15_gram17_checked

private theorem box27014_15_gram28_run : box27014_15_gram0_right.bind (run row27014Orientation.signs 0 0x0) = box27014_15_gram0_right :=
  run_from_zero row27014Orientation.signs 0 box27014_15_gram0_right

private def box27014_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram0_right 0 0 0 6 (115252138874342) false).map Grid.toRows)
private def box27014_15_gram28_left : Option (Grid 12) := box27014_15_gram28_leftRows.map Grid.ofRows
private theorem box27014_15_gram28_left_eq : splitChild? row27014Orientation.signs box27014_15_gram0_right 0 0 0 6 (115252138874342) false = box27014_15_gram28_left := by decide +kernel

private def box27014_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram0_right 0 0 0 6 (115252138874342) true).map Grid.toRows)
private def box27014_15_gram28_right : Option (Grid 12) := box27014_15_gram28_rightRows.map Grid.ofRows
private theorem box27014_15_gram28_right_eq : splitChild? row27014Orientation.signs box27014_15_gram0_right 0 0 0 6 (115252138874342) true = box27014_15_gram28_right := by decide +kernel

private def box27014_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram28_left.bind (run row27014Orientation.signs 5 0x92b7b287872121505062))).map Grid.toRows)
private def box27014_15_gram29_run0 : Option (Grid 12) := box27014_15_gram29_run0Rows.map Grid.ofRows
private theorem box27014_15_gram29_run0_eq : (box27014_15_gram28_left.bind (run row27014Orientation.signs 5 0x92b7b287872121505062)) = box27014_15_gram29_run0 := by decide +kernel

private theorem box27014_15_gram29_run : box27014_15_gram28_left.bind (run row27014Orientation.signs 5 0x92b7b287872121505062) = box27014_15_gram29_run0 :=
  box27014_15_gram29_run0_eq

private def box27014_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram29_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box27014_15_gram29_left : Option (Grid 12) := box27014_15_gram29_leftRows.map Grid.ofRows
private theorem box27014_15_gram29_left_eq : splitChild? row27014Orientation.signs box27014_15_gram29_run0 0 0 4 6 (-74831993377562) false = box27014_15_gram29_left := by decide +kernel

private def box27014_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram29_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box27014_15_gram29_right : Option (Grid 12) := box27014_15_gram29_rightRows.map Grid.ofRows
private theorem box27014_15_gram29_right_eq : splitChild? row27014Orientation.signs box27014_15_gram29_run0 0 0 4 6 (-74831993377562) true = box27014_15_gram29_right := by decide +kernel

private def box27014_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram29_left.bind (run row27014Orientation.signs 3 0x429661436340))).map Grid.toRows)
private def box27014_15_gram30_run0 : Option (Grid 12) := box27014_15_gram30_run0Rows.map Grid.ofRows
private theorem box27014_15_gram30_run0_eq : (box27014_15_gram29_left.bind (run row27014Orientation.signs 3 0x429661436340)) = box27014_15_gram30_run0 := by decide +kernel

private theorem box27014_15_gram30_run : box27014_15_gram29_left.bind (run row27014Orientation.signs 3 0x429661436340) = box27014_15_gram30_run0 :=
  box27014_15_gram30_run0_eq

private def box27014_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram30_run0 0 0 0 6 (79498202809924) false).map Grid.toRows)
private def box27014_15_gram30_left : Option (Grid 12) := box27014_15_gram30_leftRows.map Grid.ofRows
private theorem box27014_15_gram30_left_eq : splitChild? row27014Orientation.signs box27014_15_gram30_run0 0 0 0 6 (79498202809924) false = box27014_15_gram30_left := by decide +kernel

private def box27014_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram30_run0 0 0 0 6 (79498202809924) true).map Grid.toRows)
private def box27014_15_gram30_right : Option (Grid 12) := box27014_15_gram30_rightRows.map Grid.ofRows
private theorem box27014_15_gram30_right_eq : splitChild? row27014Orientation.signs box27014_15_gram30_run0 0 0 0 6 (79498202809924) true = box27014_15_gram30_right := by decide +kernel

private def box27014_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram30_left.bind (run row27014Orientation.signs 20 0x54205410521042104296504250414231546021306520321092b7b287876150614260216061406520))).map Grid.toRows)
private def box27014_15_gram31_run0 : Option (Grid 12) := box27014_15_gram31_run0Rows.map Grid.ofRows
private theorem box27014_15_gram31_run0_eq : (box27014_15_gram30_left.bind (run row27014Orientation.signs 20 0x54205410521042104296504250414231546021306520321092b7b287876150614260216061406520)) = box27014_15_gram31_run0 := by decide +kernel

private theorem box27014_15_gram31_run : box27014_15_gram30_left.bind (run row27014Orientation.signs 20 0x54205410521042104296504250414231546021306520321092b7b287876150614260216061406520) = box27014_15_gram31_run0 :=
  box27014_15_gram31_run0_eq

def box27014_15_gram31 : Tree 12 := .close 20 0x54205410521042104296504250414231546021306520321092b7b287876150614260216061406520
private theorem box27014_15_gram31_checked : box27014_15_gram31.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box27014_15_gram31_run (by decide +kernel)

private def box27014_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram30_right.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_15_gram32_run0 : Option (Grid 12) := box27014_15_gram32_run0Rows.map Grid.ofRows
private theorem box27014_15_gram32_run0_eq : (box27014_15_gram30_right.bind (run row27014Orientation.signs 1 0x9062)) = box27014_15_gram32_run0 := by decide +kernel

private theorem box27014_15_gram32_run : box27014_15_gram30_right.bind (run row27014Orientation.signs 1 0x9062) = box27014_15_gram32_run0 :=
  box27014_15_gram32_run0_eq

private def box27014_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram32_run0 0 0 4 6 (-97309804089542) false).map Grid.toRows)
private def box27014_15_gram32_left : Option (Grid 12) := box27014_15_gram32_leftRows.map Grid.ofRows
private theorem box27014_15_gram32_left_eq : splitChild? row27014Orientation.signs box27014_15_gram32_run0 0 0 4 6 (-97309804089542) false = box27014_15_gram32_left := by decide +kernel

private def box27014_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram32_run0 0 0 4 6 (-97309804089542) true).map Grid.toRows)
private def box27014_15_gram32_right : Option (Grid 12) := box27014_15_gram32_rightRows.map Grid.ofRows
private theorem box27014_15_gram32_right_eq : splitChild? row27014Orientation.signs box27014_15_gram32_run0 0 0 4 6 (-97309804089542) true = box27014_15_gram32_right := by decide +kernel

private def box27014_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram32_left.bind (run row27014Orientation.signs 8 0x31909340914093649164906463406140))).map Grid.toRows)
private def box27014_15_gram33_run0 : Option (Grid 12) := box27014_15_gram33_run0Rows.map Grid.ofRows
private theorem box27014_15_gram33_run0_eq : (box27014_15_gram32_left.bind (run row27014Orientation.signs 8 0x31909340914093649164906463406140)) = box27014_15_gram33_run0 := by decide +kernel

private theorem box27014_15_gram33_run : box27014_15_gram32_left.bind (run row27014Orientation.signs 8 0x31909340914093649164906463406140) = box27014_15_gram33_run0 :=
  box27014_15_gram33_run0_eq

def box27014_15_gram33 : Tree 12 := .close 8 0x31909340914093649164906463406140
private theorem box27014_15_gram33_checked : box27014_15_gram33.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box27014_15_gram33_run (by decide +kernel)

private def box27014_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram32_right.bind (run row27014Orientation.signs 9 0x604242314230321042969276768121606140))).map Grid.toRows)
private def box27014_15_gram34_run0 : Option (Grid 12) := box27014_15_gram34_run0Rows.map Grid.ofRows
private theorem box27014_15_gram34_run0_eq : (box27014_15_gram32_right.bind (run row27014Orientation.signs 9 0x604242314230321042969276768121606140)) = box27014_15_gram34_run0 := by decide +kernel

private theorem box27014_15_gram34_run : box27014_15_gram32_right.bind (run row27014Orientation.signs 9 0x604242314230321042969276768121606140) = box27014_15_gram34_run0 :=
  box27014_15_gram34_run0_eq

def box27014_15_gram34 : Tree 12 := .close 9 0x604242314230321042969276768121606140
private theorem box27014_15_gram34_checked : box27014_15_gram34.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box27014_15_gram34_run (by decide +kernel)

def box27014_15_gram32 : Tree 12 := .split 1 0x9062 4 6 (-97309804089542) box27014_15_gram33 box27014_15_gram34
private theorem box27014_15_gram32_checked : box27014_15_gram32.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box27014_15_gram32_run box27014_15_gram32_left_eq box27014_15_gram32_right_eq box27014_15_gram33_checked box27014_15_gram34_checked

def box27014_15_gram30 : Tree 12 := .split 3 0x429661436340 0 6 (79498202809924) box27014_15_gram31 box27014_15_gram32
private theorem box27014_15_gram30_checked : box27014_15_gram30.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box27014_15_gram30_run box27014_15_gram30_left_eq box27014_15_gram30_right_eq box27014_15_gram31_checked box27014_15_gram32_checked

private def box27014_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram29_right.bind (run row27014Orientation.signs 32 0x85a69276914376819341504154606520a8b991436052986193415041546065406520914360529341504154602160654061406520914360529341504154606540652091436052934150415460654065209143605293415041546065406520914360529341504154606540652091435041546060529341504154606540652091436052504154606540652050626052546065406520936461435062605265406340))).map Grid.toRows)
private def box27014_15_gram35_run0 : Option (Grid 12) := box27014_15_gram35_run0Rows.map Grid.ofRows
private theorem box27014_15_gram35_run0_eq : (box27014_15_gram29_right.bind (run row27014Orientation.signs 32 0x85a69276914376819341504154606520a8b991436052986193415041546065406520914360529341504154602160654061406520914360529341504154606540652091436052934150415460654065209143605293415041546065406520914360529341504154606540652091435041546060529341504154606540652091436052504154606540652050626052546065406520936461435062605265406340)) = box27014_15_gram35_run0 := by decide +kernel

private def box27014_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram35_run0.bind (run row27014Orientation.signs 32 0x85a69276914376819341504154606520a8b9914360529861934150415460654065209143605293415041546021606540614065209143605293415041546065406520914360529341504154606540652091436052934150415460654065209143))).map Grid.toRows)
private def box27014_15_gram35_run32 : Option (Grid 12) := box27014_15_gram35_run32Rows.map Grid.ofRows
private theorem box27014_15_gram35_run32_eq : (box27014_15_gram35_run0.bind (run row27014Orientation.signs 32 0x85a69276914376819341504154606520a8b9914360529861934150415460654065209143605293415041546021606540614065209143605293415041546065406520914360529341504154606540652091436052934150415460654065209143)) = box27014_15_gram35_run32 := by decide +kernel

private def box27014_15_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram35_run32.bind (run row27014Orientation.signs 16 0x85a69276914376819341504154606520a8b99143605298619341504154606540))).map Grid.toRows)
private def box27014_15_gram35_run64 : Option (Grid 12) := box27014_15_gram35_run64Rows.map Grid.ofRows
private theorem box27014_15_gram35_run64_eq : (box27014_15_gram35_run32.bind (run row27014Orientation.signs 16 0x85a69276914376819341504154606520a8b99143605298619341504154606540)) = box27014_15_gram35_run64 := by decide +kernel

private theorem box27014_15_gram35_run : box27014_15_gram29_right.bind (run row27014Orientation.signs 80 0x85a69276914376819341504154606520a8b991436052986193415041546065406520914360529341504154602160654061406520914360529341504154606540652091436052934150415460654065209143605293415041546065406520914360529341504154606540652091435041546060529341504154606540652091436052504154606540652050626052546065406520936461435062605265406340) = box27014_15_gram35_run64 :=
  run_from_eq row27014Orientation.signs 32 48 0x85a69276914376819341504154606520a8b991436052986193415041546065406520914360529341504154602160654061406520914360529341504154606540652091436052934150415460654065209143605293415041546065406520914360529341504154606540652091435041546060529341504154606540652091436052504154606540652050626052546065406520936461435062605265406340 box27014_15_gram35_run0_eq (run_from_eq row27014Orientation.signs 32 16 0x85a69276914376819341504154606520a8b9914360529861934150415460654065209143605293415041546021606540614065209143605293415041546065406520914360529341504154606540652091436052934150415460654065209143 box27014_15_gram35_run32_eq (box27014_15_gram35_run64_eq))

private def box27014_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram35_run64 0 0 0 6 (89779316476575) false).map Grid.toRows)
private def box27014_15_gram35_left : Option (Grid 12) := box27014_15_gram35_leftRows.map Grid.ofRows
private theorem box27014_15_gram35_left_eq : splitChild? row27014Orientation.signs box27014_15_gram35_run64 0 0 0 6 (89779316476575) false = box27014_15_gram35_left := by decide +kernel

private def box27014_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram35_run64 0 0 0 6 (89779316476575) true).map Grid.toRows)
private def box27014_15_gram35_right : Option (Grid 12) := box27014_15_gram35_rightRows.map Grid.ofRows
private theorem box27014_15_gram35_right_eq : splitChild? row27014Orientation.signs box27014_15_gram35_run64 0 0 0 6 (89779316476575) true = box27014_15_gram35_right := by decide +kernel

private def box27014_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram35_left.bind (run row27014Orientation.signs 28 0x846384538532549153415460845063503250954063409140652085a690538053956285629062506260528032534154605260654065203210))).map Grid.toRows)
private def box27014_15_gram36_run0 : Option (Grid 12) := box27014_15_gram36_run0Rows.map Grid.ofRows
private theorem box27014_15_gram36_run0_eq : (box27014_15_gram35_left.bind (run row27014Orientation.signs 28 0x846384538532549153415460845063503250954063409140652085a690538053956285629062506260528032534154605260654065203210)) = box27014_15_gram36_run0 := by decide +kernel

private theorem box27014_15_gram36_run : box27014_15_gram35_left.bind (run row27014Orientation.signs 28 0x846384538532549153415460845063503250954063409140652085a690538053956285629062506260528032534154605260654065203210) = box27014_15_gram36_run0 :=
  box27014_15_gram36_run0_eq

def box27014_15_gram36 : Tree 12 := .close 28 0x846384538532549153415460845063503250954063409140652085a690538053956285629062506260528032534154605260654065203210
private theorem box27014_15_gram36_checked : box27014_15_gram36.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box27014_15_gram36_run (by decide +kernel)

private def box27014_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram35_right.bind (run row27014Orientation.signs 32 0x3194935095409586853250419031546065406520321052a691439362906293415041546065402130652032108576927691437681934150415460216021506540634061406520))).map Grid.toRows)
private def box27014_15_gram37_run0 : Option (Grid 12) := box27014_15_gram37_run0Rows.map Grid.ofRows
private theorem box27014_15_gram37_run0_eq : (box27014_15_gram35_right.bind (run row27014Orientation.signs 32 0x3194935095409586853250419031546065406520321052a691439362906293415041546065402130652032108576927691437681934150415460216021506540634061406520)) = box27014_15_gram37_run0 := by decide +kernel

private def box27014_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram37_run0.bind (run row27014Orientation.signs 3 0x319493509540))).map Grid.toRows)
private def box27014_15_gram37_run32 : Option (Grid 12) := box27014_15_gram37_run32Rows.map Grid.ofRows
private theorem box27014_15_gram37_run32_eq : (box27014_15_gram37_run0.bind (run row27014Orientation.signs 3 0x319493509540)) = box27014_15_gram37_run32 := by decide +kernel

private theorem box27014_15_gram37_run : box27014_15_gram35_right.bind (run row27014Orientation.signs 35 0x3194935095409586853250419031546065406520321052a691439362906293415041546065402130652032108576927691437681934150415460216021506540634061406520) = box27014_15_gram37_run32 :=
  run_from_eq row27014Orientation.signs 32 3 0x3194935095409586853250419031546065406520321052a691439362906293415041546065402130652032108576927691437681934150415460216021506540634061406520 box27014_15_gram37_run0_eq (box27014_15_gram37_run32_eq)

def box27014_15_gram37 : Tree 12 := .close 35 0x3194935095409586853250419031546065406520321052a691439362906293415041546065402130652032108576927691437681934150415460216021506540634061406520
private theorem box27014_15_gram37_checked : box27014_15_gram37.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box27014_15_gram37_run (by decide +kernel)

def box27014_15_gram35 : Tree 12 := .split 80 0x85a69276914376819341504154606520a8b991436052986193415041546065406520914360529341504154602160654061406520914360529341504154606540652091436052934150415460654065209143605293415041546065406520914360529341504154606540652091435041546060529341504154606540652091436052504154606540652050626052546065406520936461435062605265406340 0 6 (89779316476575) box27014_15_gram36 box27014_15_gram37
private theorem box27014_15_gram35_checked : box27014_15_gram35.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box27014_15_gram35_run box27014_15_gram35_left_eq box27014_15_gram35_right_eq box27014_15_gram36_checked box27014_15_gram37_checked

def box27014_15_gram29 : Tree 12 := .split 5 0x92b7b287872121505062 4 6 (-74831993377562) box27014_15_gram30 box27014_15_gram35
private theorem box27014_15_gram29_checked : box27014_15_gram29.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box27014_15_gram29_run box27014_15_gram29_left_eq box27014_15_gram29_right_eq box27014_15_gram30_checked box27014_15_gram35_checked

private theorem box27014_15_gram38_run : box27014_15_gram28_right.bind (run row27014Orientation.signs 0 0x0) = box27014_15_gram28_right :=
  run_from_zero row27014Orientation.signs 0 box27014_15_gram28_right

private def box27014_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram28_right 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box27014_15_gram38_left : Option (Grid 12) := box27014_15_gram38_leftRows.map Grid.ofRows
private theorem box27014_15_gram38_left_eq : splitChild? row27014Orientation.signs box27014_15_gram28_right 0 0 4 6 (-74831993377562) false = box27014_15_gram38_left := by decide +kernel

private def box27014_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram28_right 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box27014_15_gram38_right : Option (Grid 12) := box27014_15_gram38_rightRows.map Grid.ofRows
private theorem box27014_15_gram38_right_eq : splitChild? row27014Orientation.signs box27014_15_gram28_right 0 0 4 6 (-74831993377562) true = box27014_15_gram38_right := by decide +kernel

private def box27014_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram38_left.bind (run row27014Orientation.signs 3 0x614360436340))).map Grid.toRows)
private def box27014_15_gram39_run0 : Option (Grid 12) := box27014_15_gram39_run0Rows.map Grid.ofRows
private theorem box27014_15_gram39_run0_eq : (box27014_15_gram38_left.bind (run row27014Orientation.signs 3 0x614360436340)) = box27014_15_gram39_run0 := by decide +kernel

private theorem box27014_15_gram39_run : box27014_15_gram38_left.bind (run row27014Orientation.signs 3 0x614360436340) = box27014_15_gram39_run0 :=
  box27014_15_gram39_run0_eq

private def box27014_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram39_run0 0 0 0 6 (148775659570703) false).map Grid.toRows)
private def box27014_15_gram39_left : Option (Grid 12) := box27014_15_gram39_leftRows.map Grid.ofRows
private theorem box27014_15_gram39_left_eq : splitChild? row27014Orientation.signs box27014_15_gram39_run0 0 0 0 6 (148775659570703) false = box27014_15_gram39_left := by decide +kernel

private def box27014_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram39_run0 0 0 0 6 (148775659570703) true).map Grid.toRows)
private def box27014_15_gram39_right : Option (Grid 12) := box27014_15_gram39_rightRows.map Grid.ofRows
private theorem box27014_15_gram39_right_eq : splitChild? row27014Orientation.signs box27014_15_gram39_run0 0 0 0 6 (148775659570703) true = box27014_15_gram39_right := by decide +kernel

private def box27014_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram39_left.bind (run row27014Orientation.signs 11 0x42606420604242313280421042969276768121606140))).map Grid.toRows)
private def box27014_15_gram40_run0 : Option (Grid 12) := box27014_15_gram40_run0Rows.map Grid.ofRows
private theorem box27014_15_gram40_run0_eq : (box27014_15_gram39_left.bind (run row27014Orientation.signs 11 0x42606420604242313280421042969276768121606140)) = box27014_15_gram40_run0 := by decide +kernel

private theorem box27014_15_gram40_run : box27014_15_gram39_left.bind (run row27014Orientation.signs 11 0x42606420604242313280421042969276768121606140) = box27014_15_gram40_run0 :=
  box27014_15_gram40_run0_eq

def box27014_15_gram40 : Tree 12 := .close 11 0x42606420604242313280421042969276768121606140
private theorem box27014_15_gram40_checked : box27014_15_gram40.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box27014_15_gram40_run (by decide +kernel)

private def box27014_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram39_right.bind (run row27014Orientation.signs 15 0x108660424231328021804210429632969276936480637681216063406140))).map Grid.toRows)
private def box27014_15_gram41_run0 : Option (Grid 12) := box27014_15_gram41_run0Rows.map Grid.ofRows
private theorem box27014_15_gram41_run0_eq : (box27014_15_gram39_right.bind (run row27014Orientation.signs 15 0x108660424231328021804210429632969276936480637681216063406140)) = box27014_15_gram41_run0 := by decide +kernel

private theorem box27014_15_gram41_run : box27014_15_gram39_right.bind (run row27014Orientation.signs 15 0x108660424231328021804210429632969276936480637681216063406140) = box27014_15_gram41_run0 :=
  box27014_15_gram41_run0_eq

def box27014_15_gram41 : Tree 12 := .close 15 0x108660424231328021804210429632969276936480637681216063406140
private theorem box27014_15_gram41_checked : box27014_15_gram41.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box27014_15_gram41_run (by decide +kernel)

def box27014_15_gram39 : Tree 12 := .split 3 0x614360436340 0 6 (148775659570703) box27014_15_gram40 box27014_15_gram41
private theorem box27014_15_gram39_checked : box27014_15_gram39.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box27014_15_gram39_run box27014_15_gram39_left_eq box27014_15_gram39_right_eq box27014_15_gram40_checked box27014_15_gram41_checked

private def box27014_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram38_right.bind (run row27014Orientation.signs 7 0x9062927693647681614360436340))).map Grid.toRows)
private def box27014_15_gram42_run0 : Option (Grid 12) := box27014_15_gram42_run0Rows.map Grid.ofRows
private theorem box27014_15_gram42_run0_eq : (box27014_15_gram38_right.bind (run row27014Orientation.signs 7 0x9062927693647681614360436340)) = box27014_15_gram42_run0 := by decide +kernel

private theorem box27014_15_gram42_run : box27014_15_gram38_right.bind (run row27014Orientation.signs 7 0x9062927693647681614360436340) = box27014_15_gram42_run0 :=
  box27014_15_gram42_run0_eq

private def box27014_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram42_run0 0 0 4 6 (-52354182665582) false).map Grid.toRows)
private def box27014_15_gram42_left : Option (Grid 12) := box27014_15_gram42_leftRows.map Grid.ofRows
private theorem box27014_15_gram42_left_eq : splitChild? row27014Orientation.signs box27014_15_gram42_run0 0 0 4 6 (-52354182665582) false = box27014_15_gram42_left := by decide +kernel

private def box27014_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_15_gram42_run0 0 0 4 6 (-52354182665582) true).map Grid.toRows)
private def box27014_15_gram42_right : Option (Grid 12) := box27014_15_gram42_rightRows.map Grid.ofRows
private theorem box27014_15_gram42_right_eq : splitChild? row27014Orientation.signs box27014_15_gram42_run0 0 0 4 6 (-52354182665582) true = box27014_15_gram42_right := by decide +kernel

private def box27014_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram42_left.bind (run row27014Orientation.signs 7 0x3190934091409130936490649143))).map Grid.toRows)
private def box27014_15_gram43_run0 : Option (Grid 12) := box27014_15_gram43_run0Rows.map Grid.ofRows
private theorem box27014_15_gram43_run0_eq : (box27014_15_gram42_left.bind (run row27014Orientation.signs 7 0x3190934091409130936490649143)) = box27014_15_gram43_run0 := by decide +kernel

private theorem box27014_15_gram43_run : box27014_15_gram42_left.bind (run row27014Orientation.signs 7 0x3190934091409130936490649143) = box27014_15_gram43_run0 :=
  box27014_15_gram43_run0_eq

def box27014_15_gram43 : Tree 12 := .close 7 0x3190934091409130936490649143
private theorem box27014_15_gram43_checked : box27014_15_gram43.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box27014_15_gram43_run (by decide +kernel)

private def box27014_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_15_gram42_right.bind (run row27014Orientation.signs 11 0x93419340914090439062934193649164906461436043))).map Grid.toRows)
private def box27014_15_gram44_run0 : Option (Grid 12) := box27014_15_gram44_run0Rows.map Grid.ofRows
private theorem box27014_15_gram44_run0_eq : (box27014_15_gram42_right.bind (run row27014Orientation.signs 11 0x93419340914090439062934193649164906461436043)) = box27014_15_gram44_run0 := by decide +kernel

private theorem box27014_15_gram44_run : box27014_15_gram42_right.bind (run row27014Orientation.signs 11 0x93419340914090439062934193649164906461436043) = box27014_15_gram44_run0 :=
  box27014_15_gram44_run0_eq

def box27014_15_gram44 : Tree 12 := .close 11 0x93419340914090439062934193649164906461436043
private theorem box27014_15_gram44_checked : box27014_15_gram44.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box27014_15_gram44_run (by decide +kernel)

def box27014_15_gram42 : Tree 12 := .split 7 0x9062927693647681614360436340 4 6 (-52354182665582) box27014_15_gram43 box27014_15_gram44
private theorem box27014_15_gram42_checked : box27014_15_gram42.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box27014_15_gram42_run box27014_15_gram42_left_eq box27014_15_gram42_right_eq box27014_15_gram43_checked box27014_15_gram44_checked

def box27014_15_gram38 : Tree 12 := .split 0 0x0 4 6 (-74831993377562) box27014_15_gram39 box27014_15_gram42
private theorem box27014_15_gram38_checked : box27014_15_gram38.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box27014_15_gram38_run box27014_15_gram38_left_eq box27014_15_gram38_right_eq box27014_15_gram39_checked box27014_15_gram42_checked

def box27014_15_gram28 : Tree 12 := .split 0 0x0 0 6 (115252138874342) box27014_15_gram29 box27014_15_gram38
private theorem box27014_15_gram28_checked : box27014_15_gram28.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27014_15_gram28_run box27014_15_gram28_left_eq box27014_15_gram28_right_eq box27014_15_gram29_checked box27014_15_gram38_checked

def box27014_15_gram0 : Tree 12 := .split 8 0x541092b7b28760826152605250212150 4 6 (-119787614801521) box27014_15_gram1 box27014_15_gram28
private theorem box27014_15_gram0_checked : box27014_15_gram0.checkToFrom row27014Orientation.signs (fun _ => false) box27014_15_start = true :=
  Tree.checkToFrom_split_eq box27014_15_gram0_run box27014_15_gram0_left_eq box27014_15_gram0_right_eq box27014_15_gram1_checked box27014_15_gram28_checked

def box27014_15 : CoherenceTree 12 := .box box27014_15_gram0

theorem box27014_15_checked : box27014_15.withAngles row27014Pattern row27014Orientation.signs row27014Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27014Pattern) (s := row27014Orientation.signs) (cuts := row27014Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27014_15_gram0)
    box27014_15_start_eq box27014_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
