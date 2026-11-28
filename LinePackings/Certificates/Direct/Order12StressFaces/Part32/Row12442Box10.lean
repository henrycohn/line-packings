module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12442 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12442_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12442Pattern row12442Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12442_10_start : Option (Grid 12) := box12442_10_startRows.map Grid.ofRows
private theorem box12442_10_start_eq : (some (angleStart row12442Pattern row12442Cuts (207482242207841, 207851678114774))) = box12442_10_start := by decide +kernel

private def box12442_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_start.bind (run row12442Orientation.signs 3 0x21303270b1a4))).map Grid.toRows)
private def box12442_10_gram0_run0 : Option (Grid 12) := box12442_10_gram0_run0Rows.map Grid.ofRows
private theorem box12442_10_gram0_run0_eq : (box12442_10_start.bind (run row12442Orientation.signs 3 0x21303270b1a4)) = box12442_10_gram0_run0 := by decide +kernel

private theorem box12442_10_gram0_run : box12442_10_start.bind (run row12442Orientation.signs 3 0x21303270b1a4) = box12442_10_gram0_run0 :=
  box12442_10_gram0_run0_eq

private def box12442_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram0_run0 0 0 4 6 (-114965182942013) false).map Grid.toRows)
private def box12442_10_gram0_left : Option (Grid 12) := box12442_10_gram0_leftRows.map Grid.ofRows
private theorem box12442_10_gram0_left_eq : splitChild? row12442Orientation.signs box12442_10_gram0_run0 0 0 4 6 (-114965182942013) false = box12442_10_gram0_left := by decide +kernel

private def box12442_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram0_run0 0 0 4 6 (-114965182942013) true).map Grid.toRows)
private def box12442_10_gram0_right : Option (Grid 12) := box12442_10_gram0_rightRows.map Grid.ofRows
private theorem box12442_10_gram0_right_eq : splitChild? row12442Orientation.signs box12442_10_gram0_run0 0 0 4 6 (-114965182942013) true = box12442_10_gram0_right := by decide +kernel

private theorem box12442_10_gram1_run : box12442_10_gram0_left.bind (run row12442Orientation.signs 0 0x0) = box12442_10_gram0_left :=
  run_from_zero row12442Orientation.signs 0 box12442_10_gram0_left

private def box12442_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram0_left 0 0 5 6 (81916699738507) false).map Grid.toRows)
private def box12442_10_gram1_left : Option (Grid 12) := box12442_10_gram1_leftRows.map Grid.ofRows
private theorem box12442_10_gram1_left_eq : splitChild? row12442Orientation.signs box12442_10_gram0_left 0 0 5 6 (81916699738507) false = box12442_10_gram1_left := by decide +kernel

private def box12442_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram0_left 0 0 5 6 (81916699738507) true).map Grid.toRows)
private def box12442_10_gram1_right : Option (Grid 12) := box12442_10_gram1_rightRows.map Grid.ofRows
private theorem box12442_10_gram1_right_eq : splitChild? row12442Orientation.signs box12442_10_gram0_left 0 0 5 6 (81916699738507) true = box12442_10_gram1_right := by decide +kernel

private theorem box12442_10_gram2_run : box12442_10_gram1_left.bind (run row12442Orientation.signs 0 0x0) = box12442_10_gram1_left :=
  run_from_zero row12442Orientation.signs 0 box12442_10_gram1_left

private def box12442_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram1_left 0 0 4 6 (-160244914980894) false).map Grid.toRows)
private def box12442_10_gram2_left : Option (Grid 12) := box12442_10_gram2_leftRows.map Grid.ofRows
private theorem box12442_10_gram2_left_eq : splitChild? row12442Orientation.signs box12442_10_gram1_left 0 0 4 6 (-160244914980894) false = box12442_10_gram2_left := by decide +kernel

private def box12442_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram1_left 0 0 4 6 (-160244914980894) true).map Grid.toRows)
private def box12442_10_gram2_right : Option (Grid 12) := box12442_10_gram2_rightRows.map Grid.ofRows
private theorem box12442_10_gram2_right_eq : splitChild? row12442Orientation.signs box12442_10_gram1_left 0 0 4 6 (-160244914980894) true = box12442_10_gram2_right := by decide +kernel

private def box12442_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram2_left.bind (run row12442Orientation.signs 1 0xb264))).map Grid.toRows)
private def box12442_10_gram3_run0 : Option (Grid 12) := box12442_10_gram3_run0Rows.map Grid.ofRows
private theorem box12442_10_gram3_run0_eq : (box12442_10_gram2_left.bind (run row12442Orientation.signs 1 0xb264)) = box12442_10_gram3_run0 := by decide +kernel

private theorem box12442_10_gram3_run : box12442_10_gram2_left.bind (run row12442Orientation.signs 1 0xb264) = box12442_10_gram3_run0 :=
  box12442_10_gram3_run0_eq

def box12442_10_gram3 : Tree 12 := .close 1 0xb264
private theorem box12442_10_gram3_checked : box12442_10_gram3.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box12442_10_gram3_run (by decide +kernel)

private def box12442_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram2_right.bind (run row12442Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12442_10_gram4_run0 : Option (Grid 12) := box12442_10_gram4_run0Rows.map Grid.ofRows
private theorem box12442_10_gram4_run0_eq : (box12442_10_gram2_right.bind (run row12442Orientation.signs 1 0xa964)) = box12442_10_gram4_run0 := by decide +kernel

private theorem box12442_10_gram4_run : box12442_10_gram2_right.bind (run row12442Orientation.signs 1 0xa964) = box12442_10_gram4_run0 :=
  box12442_10_gram4_run0_eq

private def box12442_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram4_run0 0 0 5 6 (56570044656682) false).map Grid.toRows)
private def box12442_10_gram4_left : Option (Grid 12) := box12442_10_gram4_leftRows.map Grid.ofRows
private theorem box12442_10_gram4_left_eq : splitChild? row12442Orientation.signs box12442_10_gram4_run0 0 0 5 6 (56570044656682) false = box12442_10_gram4_left := by decide +kernel

private def box12442_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram4_run0 0 0 5 6 (56570044656682) true).map Grid.toRows)
private def box12442_10_gram4_right : Option (Grid 12) := box12442_10_gram4_rightRows.map Grid.ofRows
private theorem box12442_10_gram4_right_eq : splitChild? row12442Orientation.signs box12442_10_gram4_run0 0 0 5 6 (56570044656682) true = box12442_10_gram4_right := by decide +kernel

private def box12442_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram4_left.bind (run row12442Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12442_10_gram5_run0 : Option (Grid 12) := box12442_10_gram5_run0Rows.map Grid.ofRows
private theorem box12442_10_gram5_run0_eq : (box12442_10_gram4_left.bind (run row12442Orientation.signs 1 0xb652)) = box12442_10_gram5_run0 := by decide +kernel

private theorem box12442_10_gram5_run : box12442_10_gram4_left.bind (run row12442Orientation.signs 1 0xb652) = box12442_10_gram5_run0 :=
  box12442_10_gram5_run0_eq

def box12442_10_gram5 : Tree 12 := .close 1 0xb652
private theorem box12442_10_gram5_checked : box12442_10_gram5.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box12442_10_gram5_run (by decide +kernel)

private def box12442_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram4_right.bind (run row12442Orientation.signs 14 0x213061949172324097a44371403143a751a7a59697657465b2654265))).map Grid.toRows)
private def box12442_10_gram6_run0 : Option (Grid 12) := box12442_10_gram6_run0Rows.map Grid.ofRows
private theorem box12442_10_gram6_run0_eq : (box12442_10_gram4_right.bind (run row12442Orientation.signs 14 0x213061949172324097a44371403143a751a7a59697657465b2654265)) = box12442_10_gram6_run0 := by decide +kernel

private theorem box12442_10_gram6_run : box12442_10_gram4_right.bind (run row12442Orientation.signs 14 0x213061949172324097a44371403143a751a7a59697657465b2654265) = box12442_10_gram6_run0 :=
  box12442_10_gram6_run0_eq

private def box12442_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram6_run0 0 0 4 6 (-137605048961454) false).map Grid.toRows)
private def box12442_10_gram6_left : Option (Grid 12) := box12442_10_gram6_leftRows.map Grid.ofRows
private theorem box12442_10_gram6_left_eq : splitChild? row12442Orientation.signs box12442_10_gram6_run0 0 0 4 6 (-137605048961454) false = box12442_10_gram6_left := by decide +kernel

private def box12442_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram6_run0 0 0 4 6 (-137605048961454) true).map Grid.toRows)
private def box12442_10_gram6_right : Option (Grid 12) := box12442_10_gram6_rightRows.map Grid.ofRows
private theorem box12442_10_gram6_right_eq : splitChild? row12442Orientation.signs box12442_10_gram6_run0 0 0 4 6 (-137605048961454) true = box12442_10_gram6_right := by decide +kernel

private def box12442_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram6_left.bind (run row12442Orientation.signs 3 0x312021755164))).map Grid.toRows)
private def box12442_10_gram7_run0 : Option (Grid 12) := box12442_10_gram7_run0Rows.map Grid.ofRows
private theorem box12442_10_gram7_run0_eq : (box12442_10_gram6_left.bind (run row12442Orientation.signs 3 0x312021755164)) = box12442_10_gram7_run0 := by decide +kernel

private theorem box12442_10_gram7_run : box12442_10_gram6_left.bind (run row12442Orientation.signs 3 0x312021755164) = box12442_10_gram7_run0 :=
  box12442_10_gram7_run0_eq

def box12442_10_gram7 : Tree 12 := .close 3 0x312021755164
private theorem box12442_10_gram7_checked : box12442_10_gram7.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box12442_10_gram7_run (by decide +kernel)

private def box12442_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram6_right.bind (run row12442Orientation.signs 19 0x312021b6b164b1a2b1526152a2612130321051a72197a596a27697a4a1946194a96451646154))).map Grid.toRows)
private def box12442_10_gram8_run0 : Option (Grid 12) := box12442_10_gram8_run0Rows.map Grid.ofRows
private theorem box12442_10_gram8_run0_eq : (box12442_10_gram6_right.bind (run row12442Orientation.signs 19 0x312021b6b164b1a2b1526152a2612130321051a72197a596a27697a4a1946194a96451646154)) = box12442_10_gram8_run0 := by decide +kernel

private theorem box12442_10_gram8_run : box12442_10_gram6_right.bind (run row12442Orientation.signs 19 0x312021b6b164b1a2b1526152a2612130321051a72197a596a27697a4a1946194a96451646154) = box12442_10_gram8_run0 :=
  box12442_10_gram8_run0_eq

def box12442_10_gram8 : Tree 12 := .close 19 0x312021b6b164b1a2b1526152a2612130321051a72197a596a27697a4a1946194a96451646154
private theorem box12442_10_gram8_checked : box12442_10_gram8.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box12442_10_gram8_run (by decide +kernel)

def box12442_10_gram6 : Tree 12 := .split 14 0x213061949172324097a44371403143a751a7a59697657465b2654265 4 6 (-137605048961454) box12442_10_gram7 box12442_10_gram8
private theorem box12442_10_gram6_checked : box12442_10_gram6.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box12442_10_gram6_run box12442_10_gram6_left_eq box12442_10_gram6_right_eq box12442_10_gram7_checked box12442_10_gram8_checked

def box12442_10_gram4 : Tree 12 := .split 1 0xa964 5 6 (56570044656682) box12442_10_gram5 box12442_10_gram6
private theorem box12442_10_gram4_checked : box12442_10_gram4.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box12442_10_gram4_run box12442_10_gram4_left_eq box12442_10_gram4_right_eq box12442_10_gram5_checked box12442_10_gram6_checked

def box12442_10_gram2 : Tree 12 := .split 0 0x0 4 6 (-160244914980894) box12442_10_gram3 box12442_10_gram4
private theorem box12442_10_gram2_checked : box12442_10_gram2.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box12442_10_gram2_run box12442_10_gram2_left_eq box12442_10_gram2_right_eq box12442_10_gram3_checked box12442_10_gram4_checked

private def box12442_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram1_right.bind (run row12442Orientation.signs 2 0x70417465))).map Grid.toRows)
private def box12442_10_gram9_run0 : Option (Grid 12) := box12442_10_gram9_run0Rows.map Grid.ofRows
private theorem box12442_10_gram9_run0_eq : (box12442_10_gram1_right.bind (run row12442Orientation.signs 2 0x70417465)) = box12442_10_gram9_run0 := by decide +kernel

private theorem box12442_10_gram9_run : box12442_10_gram1_right.bind (run row12442Orientation.signs 2 0x70417465) = box12442_10_gram9_run0 :=
  box12442_10_gram9_run0_eq

def box12442_10_gram9 : Tree 12 := .close 2 0x70417465
private theorem box12442_10_gram9_checked : box12442_10_gram9.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box12442_10_gram9_run (by decide +kernel)

def box12442_10_gram1 : Tree 12 := .split 0 0x0 5 6 (81916699738507) box12442_10_gram2 box12442_10_gram9
private theorem box12442_10_gram1_checked : box12442_10_gram1.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12442_10_gram1_run box12442_10_gram1_left_eq box12442_10_gram1_right_eq box12442_10_gram2_checked box12442_10_gram9_checked

private theorem box12442_10_gram10_run : box12442_10_gram0_right.bind (run row12442Orientation.signs 0 0x0) = box12442_10_gram0_right :=
  run_from_zero row12442Orientation.signs 0 box12442_10_gram0_right

private def box12442_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram0_right 0 0 5 6 (114965182942012) false).map Grid.toRows)
private def box12442_10_gram10_left : Option (Grid 12) := box12442_10_gram10_leftRows.map Grid.ofRows
private theorem box12442_10_gram10_left_eq : splitChild? row12442Orientation.signs box12442_10_gram0_right 0 0 5 6 (114965182942012) false = box12442_10_gram10_left := by decide +kernel

private def box12442_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram0_right 0 0 5 6 (114965182942012) true).map Grid.toRows)
private def box12442_10_gram10_right : Option (Grid 12) := box12442_10_gram10_rightRows.map Grid.ofRows
private theorem box12442_10_gram10_right_eq : splitChild? row12442Orientation.signs box12442_10_gram0_right 0 0 5 6 (114965182942012) true = box12442_10_gram10_right := by decide +kernel

private theorem box12442_10_gram11_run : box12442_10_gram10_left.bind (run row12442Orientation.signs 0 0x0) = box12442_10_gram10_left :=
  run_from_zero row12442Orientation.signs 0 box12442_10_gram10_left

private def box12442_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram10_left 0 0 4 6 (-69685450903132) false).map Grid.toRows)
private def box12442_10_gram11_left : Option (Grid 12) := box12442_10_gram11_leftRows.map Grid.ofRows
private theorem box12442_10_gram11_left_eq : splitChild? row12442Orientation.signs box12442_10_gram10_left 0 0 4 6 (-69685450903132) false = box12442_10_gram11_left := by decide +kernel

private def box12442_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram10_left 0 0 4 6 (-69685450903132) true).map Grid.toRows)
private def box12442_10_gram11_right : Option (Grid 12) := box12442_10_gram11_rightRows.map Grid.ofRows
private theorem box12442_10_gram11_right_eq : splitChild? row12442Orientation.signs box12442_10_gram10_left 0 0 4 6 (-69685450903132) true = box12442_10_gram11_right := by decide +kernel

private def box12442_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram11_left.bind (run row12442Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12442_10_gram12_run0 : Option (Grid 12) := box12442_10_gram12_run0Rows.map Grid.ofRows
private theorem box12442_10_gram12_run0_eq : (box12442_10_gram11_left.bind (run row12442Orientation.signs 1 0xa964)) = box12442_10_gram12_run0 := by decide +kernel

private theorem box12442_10_gram12_run : box12442_10_gram11_left.bind (run row12442Orientation.signs 1 0xa964) = box12442_10_gram12_run0 :=
  box12442_10_gram12_run0_eq

private def box12442_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram12_run0 0 0 5 6 (69685450903131) false).map Grid.toRows)
private def box12442_10_gram12_left : Option (Grid 12) := box12442_10_gram12_leftRows.map Grid.ofRows
private theorem box12442_10_gram12_left_eq : splitChild? row12442Orientation.signs box12442_10_gram12_run0 0 0 5 6 (69685450903131) false = box12442_10_gram12_left := by decide +kernel

private def box12442_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram12_run0 0 0 5 6 (69685450903131) true).map Grid.toRows)
private def box12442_10_gram12_right : Option (Grid 12) := box12442_10_gram12_rightRows.map Grid.ofRows
private theorem box12442_10_gram12_right_eq : splitChild? row12442Orientation.signs box12442_10_gram12_run0 0 0 5 6 (69685450903131) true = box12442_10_gram12_right := by decide +kernel

private def box12442_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram12_left.bind (run row12442Orientation.signs 7 0xb26565b2b26565b2b26565b2b265))).map Grid.toRows)
private def box12442_10_gram13_run0 : Option (Grid 12) := box12442_10_gram13_run0Rows.map Grid.ofRows
private theorem box12442_10_gram13_run0_eq : (box12442_10_gram12_left.bind (run row12442Orientation.signs 7 0xb26565b2b26565b2b26565b2b265)) = box12442_10_gram13_run0 := by decide +kernel

private theorem box12442_10_gram13_run : box12442_10_gram12_left.bind (run row12442Orientation.signs 7 0xb26565b2b26565b2b26565b2b265) = box12442_10_gram13_run0 :=
  box12442_10_gram13_run0_eq

def box12442_10_gram13 : Tree 12 := .close 7 0xb26565b2b26565b2b26565b2b265
private theorem box12442_10_gram13_checked : box12442_10_gram13.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box12442_10_gram13_run (by decide +kernel)

private def box12442_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265))).map Grid.toRows)
private def box12442_10_gram14_run0 : Option (Grid 12) := box12442_10_gram14_run0Rows.map Grid.ofRows
private theorem box12442_10_gram14_run0_eq : (box12442_10_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265)) = box12442_10_gram14_run0 := by decide +kernel

private theorem box12442_10_gram14_run : box12442_10_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265) = box12442_10_gram14_run0 :=
  box12442_10_gram14_run0_eq

private def box12442_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram14_run0 0 0 4 6 (-92325316922573) false).map Grid.toRows)
private def box12442_10_gram14_left : Option (Grid 12) := box12442_10_gram14_leftRows.map Grid.ofRows
private theorem box12442_10_gram14_left_eq : splitChild? row12442Orientation.signs box12442_10_gram14_run0 0 0 4 6 (-92325316922573) false = box12442_10_gram14_left := by decide +kernel

private def box12442_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram14_run0 0 0 4 6 (-92325316922573) true).map Grid.toRows)
private def box12442_10_gram14_right : Option (Grid 12) := box12442_10_gram14_rightRows.map Grid.ofRows
private theorem box12442_10_gram14_right_eq : splitChild? row12442Orientation.signs box12442_10_gram14_run0 0 0 4 6 (-92325316922573) true = box12442_10_gram14_right := by decide +kernel

private def box12442_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram14_left.bind (run row12442Orientation.signs 32 0x516261522130321021b6b1a2b152a2612130321021b6b15261522130321021bab1522130321021bab1522130321021baa276b164516476a1a19461949172b152615297a4516451a774656194a964a564))).map Grid.toRows)
private def box12442_10_gram15_run0 : Option (Grid 12) := box12442_10_gram15_run0Rows.map Grid.ofRows
private theorem box12442_10_gram15_run0_eq : (box12442_10_gram14_left.bind (run row12442Orientation.signs 32 0x516261522130321021b6b1a2b152a2612130321021b6b15261522130321021bab1522130321021bab1522130321021baa276b164516476a1a19461949172b152615297a4516451a774656194a964a564)) = box12442_10_gram15_run0 := by decide +kernel

private def box12442_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram15_run0.bind (run row12442Orientation.signs 8 0x516261522130321021b6b1a2b152a261))).map Grid.toRows)
private def box12442_10_gram15_run32 : Option (Grid 12) := box12442_10_gram15_run32Rows.map Grid.ofRows
private theorem box12442_10_gram15_run32_eq : (box12442_10_gram15_run0.bind (run row12442Orientation.signs 8 0x516261522130321021b6b1a2b152a261)) = box12442_10_gram15_run32 := by decide +kernel

private theorem box12442_10_gram15_run : box12442_10_gram14_left.bind (run row12442Orientation.signs 40 0x516261522130321021b6b1a2b152a2612130321021b6b15261522130321021bab1522130321021bab1522130321021baa276b164516476a1a19461949172b152615297a4516451a774656194a964a564) = box12442_10_gram15_run32 :=
  run_from_eq row12442Orientation.signs 32 8 0x516261522130321021b6b1a2b152a2612130321021b6b15261522130321021bab1522130321021bab1522130321021baa276b164516476a1a19461949172b152615297a4516451a774656194a964a564 box12442_10_gram15_run0_eq (box12442_10_gram15_run32_eq)

def box12442_10_gram15 : Tree 12 := .close 40 0x516261522130321021b6b1a2b152a2612130321021b6b15261522130321021bab1522130321021bab1522130321021baa276b164516476a1a19461949172b152615297a4516451a774656194a964a564
private theorem box12442_10_gram15_checked : box12442_10_gram15.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box12442_10_gram15_run (by decide +kernel)

private def box12442_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram14_right.bind (run row12442Orientation.signs 5 0x51a751a46194a964a564))).map Grid.toRows)
private def box12442_10_gram16_run0 : Option (Grid 12) := box12442_10_gram16_run0Rows.map Grid.ofRows
private theorem box12442_10_gram16_run0_eq : (box12442_10_gram14_right.bind (run row12442Orientation.signs 5 0x51a751a46194a964a564)) = box12442_10_gram16_run0 := by decide +kernel

private theorem box12442_10_gram16_run : box12442_10_gram14_right.bind (run row12442Orientation.signs 5 0x51a751a46194a964a564) = box12442_10_gram16_run0 :=
  box12442_10_gram16_run0_eq

private def box12442_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram16_run0 0 0 5 6 (92325316922571) false).map Grid.toRows)
private def box12442_10_gram16_left : Option (Grid 12) := box12442_10_gram16_leftRows.map Grid.ofRows
private theorem box12442_10_gram16_left_eq : splitChild? row12442Orientation.signs box12442_10_gram16_run0 0 0 5 6 (92325316922571) false = box12442_10_gram16_left := by decide +kernel

private def box12442_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram16_run0 0 0 5 6 (92325316922571) true).map Grid.toRows)
private def box12442_10_gram16_right : Option (Grid 12) := box12442_10_gram16_rightRows.map Grid.ofRows
private theorem box12442_10_gram16_right_eq : splitChild? row12442Orientation.signs box12442_10_gram16_run0 0 0 5 6 (92325316922571) true = box12442_10_gram16_right := by decide +kernel

private def box12442_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram16_left.bind (run row12442Orientation.signs 2 0xb9a4b265))).map Grid.toRows)
private def box12442_10_gram17_run0 : Option (Grid 12) := box12442_10_gram17_run0Rows.map Grid.ofRows
private theorem box12442_10_gram17_run0_eq : (box12442_10_gram16_left.bind (run row12442Orientation.signs 2 0xb9a4b265)) = box12442_10_gram17_run0 := by decide +kernel

private theorem box12442_10_gram17_run : box12442_10_gram16_left.bind (run row12442Orientation.signs 2 0xb9a4b265) = box12442_10_gram17_run0 :=
  box12442_10_gram17_run0_eq

private def box12442_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram17_run0 0 0 4 6 (-81005383912853) false).map Grid.toRows)
private def box12442_10_gram17_left : Option (Grid 12) := box12442_10_gram17_leftRows.map Grid.ofRows
private theorem box12442_10_gram17_left_eq : splitChild? row12442Orientation.signs box12442_10_gram17_run0 0 0 4 6 (-81005383912853) false = box12442_10_gram17_left := by decide +kernel

private def box12442_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_10_gram17_run0 0 0 4 6 (-81005383912853) true).map Grid.toRows)
private def box12442_10_gram17_right : Option (Grid 12) := box12442_10_gram17_rightRows.map Grid.ofRows
private theorem box12442_10_gram17_right_eq : splitChild? row12442Orientation.signs box12442_10_gram17_run0 0 0 4 6 (-81005383912853) true = box12442_10_gram17_right := by decide +kernel

private def box12442_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram17_left.bind (run row12442Orientation.signs 27 0x516261522130321021b6b164516461522130321021b66194b16451649172b152615251a792b6b96597a46194b964a964a56495645164))).map Grid.toRows)
private def box12442_10_gram18_run0 : Option (Grid 12) := box12442_10_gram18_run0Rows.map Grid.ofRows
private theorem box12442_10_gram18_run0_eq : (box12442_10_gram17_left.bind (run row12442Orientation.signs 27 0x516261522130321021b6b164516461522130321021b66194b16451649172b152615251a792b6b96597a46194b964a964a56495645164)) = box12442_10_gram18_run0 := by decide +kernel

private theorem box12442_10_gram18_run : box12442_10_gram17_left.bind (run row12442Orientation.signs 27 0x516261522130321021b6b164516461522130321021b66194b16451649172b152615251a792b6b96597a46194b964a964a56495645164) = box12442_10_gram18_run0 :=
  box12442_10_gram18_run0_eq

def box12442_10_gram18 : Tree 12 := .close 27 0x516261522130321021b6b164516461522130321021b66194b16451649172b152615251a792b6b96597a46194b964a964a56495645164
private theorem box12442_10_gram18_checked : box12442_10_gram18.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box12442_10_gram18_run (by decide +kernel)

private def box12442_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram17_right.bind (run row12442Orientation.signs 28 0x921090b89164b0626152904160414031432140212130321021656194916451649172615221303210619421544265b96442b6b46551a4a564))).map Grid.toRows)
private def box12442_10_gram19_run0 : Option (Grid 12) := box12442_10_gram19_run0Rows.map Grid.ofRows
private theorem box12442_10_gram19_run0_eq : (box12442_10_gram17_right.bind (run row12442Orientation.signs 28 0x921090b89164b0626152904160414031432140212130321021656194916451649172615221303210619421544265b96442b6b46551a4a564)) = box12442_10_gram19_run0 := by decide +kernel

private theorem box12442_10_gram19_run : box12442_10_gram17_right.bind (run row12442Orientation.signs 28 0x921090b89164b0626152904160414031432140212130321021656194916451649172615221303210619421544265b96442b6b46551a4a564) = box12442_10_gram19_run0 :=
  box12442_10_gram19_run0_eq

def box12442_10_gram19 : Tree 12 := .close 28 0x921090b89164b0626152904160414031432140212130321021656194916451649172615221303210619421544265b96442b6b46551a4a564
private theorem box12442_10_gram19_checked : box12442_10_gram19.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box12442_10_gram19_run (by decide +kernel)

def box12442_10_gram17 : Tree 12 := .split 2 0xb9a4b265 4 6 (-81005383912853) box12442_10_gram18 box12442_10_gram19
private theorem box12442_10_gram17_checked : box12442_10_gram17.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box12442_10_gram17_run box12442_10_gram17_left_eq box12442_10_gram17_right_eq box12442_10_gram18_checked box12442_10_gram19_checked

private def box12442_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram16_right.bind (run row12442Orientation.signs 18 0x65212130321021b6b15261522130321021b66194b152615251a791a6b26551a4a5646152))).map Grid.toRows)
private def box12442_10_gram20_run0 : Option (Grid 12) := box12442_10_gram20_run0Rows.map Grid.ofRows
private theorem box12442_10_gram20_run0_eq : (box12442_10_gram16_right.bind (run row12442Orientation.signs 18 0x65212130321021b6b15261522130321021b66194b152615251a791a6b26551a4a5646152)) = box12442_10_gram20_run0 := by decide +kernel

private theorem box12442_10_gram20_run : box12442_10_gram16_right.bind (run row12442Orientation.signs 18 0x65212130321021b6b15261522130321021b66194b152615251a791a6b26551a4a5646152) = box12442_10_gram20_run0 :=
  box12442_10_gram20_run0_eq

def box12442_10_gram20 : Tree 12 := .close 18 0x65212130321021b6b15261522130321021b66194b152615251a791a6b26551a4a5646152
private theorem box12442_10_gram20_checked : box12442_10_gram20.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box12442_10_gram20_run (by decide +kernel)

def box12442_10_gram16 : Tree 12 := .split 5 0x51a751a46194a964a564 5 6 (92325316922571) box12442_10_gram17 box12442_10_gram20
private theorem box12442_10_gram16_checked : box12442_10_gram16.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box12442_10_gram16_run box12442_10_gram16_left_eq box12442_10_gram16_right_eq box12442_10_gram17_checked box12442_10_gram20_checked

def box12442_10_gram14 : Tree 12 := .split 4 0x917297a47465b265 4 6 (-92325316922573) box12442_10_gram15 box12442_10_gram16
private theorem box12442_10_gram14_checked : box12442_10_gram14.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box12442_10_gram14_run box12442_10_gram14_left_eq box12442_10_gram14_right_eq box12442_10_gram15_checked box12442_10_gram16_checked

def box12442_10_gram12 : Tree 12 := .split 1 0xa964 5 6 (69685450903131) box12442_10_gram13 box12442_10_gram14
private theorem box12442_10_gram12_checked : box12442_10_gram12.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box12442_10_gram12_run box12442_10_gram12_left_eq box12442_10_gram12_right_eq box12442_10_gram13_checked box12442_10_gram14_checked

private def box12442_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram11_right.bind (run row12442Orientation.signs 7 0xa96464a9a96464a9a96464a9a964))).map Grid.toRows)
private def box12442_10_gram21_run0 : Option (Grid 12) := box12442_10_gram21_run0Rows.map Grid.ofRows
private theorem box12442_10_gram21_run0_eq : (box12442_10_gram11_right.bind (run row12442Orientation.signs 7 0xa96464a9a96464a9a96464a9a964)) = box12442_10_gram21_run0 := by decide +kernel

private theorem box12442_10_gram21_run : box12442_10_gram11_right.bind (run row12442Orientation.signs 7 0xa96464a9a96464a9a96464a9a964) = box12442_10_gram21_run0 :=
  box12442_10_gram21_run0_eq

def box12442_10_gram21 : Tree 12 := .close 7 0xa96464a9a96464a9a96464a9a964
private theorem box12442_10_gram21_checked : box12442_10_gram21.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box12442_10_gram21_run (by decide +kernel)

def box12442_10_gram11 : Tree 12 := .split 0 0x0 4 6 (-69685450903132) box12442_10_gram12 box12442_10_gram21
private theorem box12442_10_gram11_checked : box12442_10_gram11.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box12442_10_gram11_run box12442_10_gram11_left_eq box12442_10_gram11_right_eq box12442_10_gram12_checked box12442_10_gram21_checked

private def box12442_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram10_right.bind (run row12442Orientation.signs 32 0x312021b66175b265b16551a4b1a26152b2a16571a5612130321021baa27651766175b26551a4b1526152b2a1657176512130321021baa596a2765176b265b154a154615265717651517651a4615265717651a59651767695615265975176769597a451a46152a5965176769574656152659797a451a451a7a5b6a96597657465))).map Grid.toRows)
private def box12442_10_gram22_run0 : Option (Grid 12) := box12442_10_gram22_run0Rows.map Grid.ofRows
private theorem box12442_10_gram22_run0_eq : (box12442_10_gram10_right.bind (run row12442Orientation.signs 32 0x312021b66175b265b16551a4b1a26152b2a16571a5612130321021baa27651766175b26551a4b1526152b2a1657176512130321021baa596a2765176b265b154a154615265717651517651a4615265717651a59651767695615265975176769597a451a46152a5965176769574656152659797a451a451a7a5b6a96597657465)) = box12442_10_gram22_run0 := by decide +kernel

private def box12442_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_10_gram22_run0.bind (run row12442Orientation.signs 32 0x312021b66175b265b16551a4b1a26152b2a16571a5612130321021baa27651766175b26551a4b1526152b2a1657176512130321021baa596a2765176b265b154))).map Grid.toRows)
private def box12442_10_gram22_run32 : Option (Grid 12) := box12442_10_gram22_run32Rows.map Grid.ofRows
private theorem box12442_10_gram22_run32_eq : (box12442_10_gram22_run0.bind (run row12442Orientation.signs 32 0x312021b66175b265b16551a4b1a26152b2a16571a5612130321021baa27651766175b26551a4b1526152b2a1657176512130321021baa596a2765176b265b154)) = box12442_10_gram22_run32 := by decide +kernel

private theorem box12442_10_gram22_run : box12442_10_gram10_right.bind (run row12442Orientation.signs 64 0x312021b66175b265b16551a4b1a26152b2a16571a5612130321021baa27651766175b26551a4b1526152b2a1657176512130321021baa596a2765176b265b154a154615265717651517651a4615265717651a59651767695615265975176769597a451a46152a5965176769574656152659797a451a451a7a5b6a96597657465) = box12442_10_gram22_run32 :=
  run_from_eq row12442Orientation.signs 32 32 0x312021b66175b265b16551a4b1a26152b2a16571a5612130321021baa27651766175b26551a4b1526152b2a1657176512130321021baa596a2765176b265b154a154615265717651517651a4615265717651a59651767695615265975176769597a451a46152a5965176769574656152659797a451a451a7a5b6a96597657465 box12442_10_gram22_run0_eq (box12442_10_gram22_run32_eq)

def box12442_10_gram22 : Tree 12 := .close 64 0x312021b66175b265b16551a4b1a26152b2a16571a5612130321021baa27651766175b26551a4b1526152b2a1657176512130321021baa596a2765176b265b154a154615265717651517651a4615265717651a59651767695615265975176769597a451a46152a5965176769574656152659797a451a451a7a5b6a96597657465
private theorem box12442_10_gram22_checked : box12442_10_gram22.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box12442_10_gram22_run (by decide +kernel)

def box12442_10_gram10 : Tree 12 := .split 0 0x0 5 6 (114965182942012) box12442_10_gram11 box12442_10_gram22
private theorem box12442_10_gram10_checked : box12442_10_gram10.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12442_10_gram10_run box12442_10_gram10_left_eq box12442_10_gram10_right_eq box12442_10_gram11_checked box12442_10_gram22_checked

def box12442_10_gram0 : Tree 12 := .split 3 0x21303270b1a4 4 6 (-114965182942013) box12442_10_gram1 box12442_10_gram10
private theorem box12442_10_gram0_checked : box12442_10_gram0.checkToFrom row12442Orientation.signs (fun _ => false) box12442_10_start = true :=
  Tree.checkToFrom_split_eq box12442_10_gram0_run box12442_10_gram0_left_eq box12442_10_gram0_right_eq box12442_10_gram1_checked box12442_10_gram10_checked

def box12442_10 : CoherenceTree 12 := .box box12442_10_gram0

theorem box12442_10_checked : box12442_10.withAngles row12442Pattern row12442Orientation.signs row12442Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12442Pattern) (s := row12442Orientation.signs) (cuts := row12442Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12442_10_gram0)
    box12442_10_start_eq box12442_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
