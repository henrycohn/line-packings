module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11987 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11987_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11987Pattern row11987Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11987_0_start : Option (Grid 12) := box11987_0_startRows.map Grid.ofRows
private theorem box11987_0_start_eq : (some (angleStart row11987Pattern row11987Cuts (203787883138514, 204157319045446))) = box11987_0_start := by decide +kernel

private def box11987_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_start.bind (run row11987Orientation.signs 5 0x213053a8b8a542a54031))).map Grid.toRows)
private def box11987_0_gram0_run0 : Option (Grid 12) := box11987_0_gram0_run0Rows.map Grid.ofRows
private theorem box11987_0_gram0_run0_eq : (box11987_0_start.bind (run row11987Orientation.signs 5 0x213053a8b8a542a54031)) = box11987_0_gram0_run0 := by decide +kernel

private theorem box11987_0_gram0_run : box11987_0_start.bind (run row11987Orientation.signs 5 0x213053a8b8a542a54031) = box11987_0_gram0_run0 :=
  box11987_0_gram0_run0_eq

private def box11987_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram0_run0 0 0 0 5 (108883598559678) false).map Grid.toRows)
private def box11987_0_gram0_left : Option (Grid 12) := box11987_0_gram0_leftRows.map Grid.ofRows
private theorem box11987_0_gram0_left_eq : splitChild? row11987Orientation.signs box11987_0_gram0_run0 0 0 0 5 (108883598559678) false = box11987_0_gram0_left := by decide +kernel

private def box11987_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram0_run0 0 0 0 5 (108883598559678) true).map Grid.toRows)
private def box11987_0_gram0_right : Option (Grid 12) := box11987_0_gram0_rightRows.map Grid.ofRows
private theorem box11987_0_gram0_right_eq : splitChild? row11987Orientation.signs box11987_0_gram0_run0 0 0 0 5 (108883598559678) true = box11987_0_gram0_right := by decide +kernel

private theorem box11987_0_gram1_run : box11987_0_gram0_left.bind (run row11987Orientation.signs 0 0x0) = box11987_0_gram0_left :=
  run_from_zero row11987Orientation.signs 0 box11987_0_gram0_left

private def box11987_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram0_left 0 0 0 7 (111320701832466) false).map Grid.toRows)
private def box11987_0_gram1_left : Option (Grid 12) := box11987_0_gram1_leftRows.map Grid.ofRows
private theorem box11987_0_gram1_left_eq : splitChild? row11987Orientation.signs box11987_0_gram0_left 0 0 0 7 (111320701832466) false = box11987_0_gram1_left := by decide +kernel

private def box11987_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram0_left 0 0 0 7 (111320701832466) true).map Grid.toRows)
private def box11987_0_gram1_right : Option (Grid 12) := box11987_0_gram1_rightRows.map Grid.ofRows
private theorem box11987_0_gram1_right_eq : splitChild? row11987Orientation.signs box11987_0_gram0_left 0 0 0 7 (111320701832466) true = box11987_0_gram1_right := by decide +kernel

private def box11987_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram1_left.bind (run row11987Orientation.signs 4 0x4271421040712170))).map Grid.toRows)
private def box11987_0_gram2_run0 : Option (Grid 12) := box11987_0_gram2_run0Rows.map Grid.ofRows
private theorem box11987_0_gram2_run0_eq : (box11987_0_gram1_left.bind (run row11987Orientation.signs 4 0x4271421040712170)) = box11987_0_gram2_run0 := by decide +kernel

private theorem box11987_0_gram2_run : box11987_0_gram1_left.bind (run row11987Orientation.signs 4 0x4271421040712170) = box11987_0_gram2_run0 :=
  box11987_0_gram2_run0_eq

private def box11987_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram2_run0 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box11987_0_gram2_left : Option (Grid 12) := box11987_0_gram2_leftRows.map Grid.ofRows
private theorem box11987_0_gram2_left_eq : splitChild? row11987Orientation.signs box11987_0_gram2_run0 0 0 0 5 (61246738316794) false = box11987_0_gram2_left := by decide +kernel

private def box11987_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram2_run0 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box11987_0_gram2_right : Option (Grid 12) := box11987_0_gram2_rightRows.map Grid.ofRows
private theorem box11987_0_gram2_right_eq : splitChild? row11987Orientation.signs box11987_0_gram2_run0 0 0 0 5 (61246738316794) true = box11987_0_gram2_right := by decide +kernel

private def box11987_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram2_left.bind (run row11987Orientation.signs 6 0x548084705470875074505420))).map Grid.toRows)
private def box11987_0_gram3_run0 : Option (Grid 12) := box11987_0_gram3_run0Rows.map Grid.ofRows
private theorem box11987_0_gram3_run0_eq : (box11987_0_gram2_left.bind (run row11987Orientation.signs 6 0x548084705470875074505420)) = box11987_0_gram3_run0 := by decide +kernel

private theorem box11987_0_gram3_run : box11987_0_gram2_left.bind (run row11987Orientation.signs 6 0x548084705470875074505420) = box11987_0_gram3_run0 :=
  box11987_0_gram3_run0_eq

def box11987_0_gram3 : Tree 12 := .close 6 0x548084705470875074505420
private theorem box11987_0_gram3_checked : box11987_0_gram3.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box11987_0_gram3_run (by decide +kernel)

private theorem box11987_0_gram4_run : box11987_0_gram2_right.bind (run row11987Orientation.signs 0 0x0) = box11987_0_gram2_right :=
  run_from_zero row11987Orientation.signs 0 box11987_0_gram2_right

private def box11987_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram2_right 0 0 0 7 (64902393225976) false).map Grid.toRows)
private def box11987_0_gram4_left : Option (Grid 12) := box11987_0_gram4_leftRows.map Grid.ofRows
private theorem box11987_0_gram4_left_eq : splitChild? row11987Orientation.signs box11987_0_gram2_right 0 0 0 7 (64902393225976) false = box11987_0_gram4_left := by decide +kernel

private def box11987_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram2_right 0 0 0 7 (64902393225976) true).map Grid.toRows)
private def box11987_0_gram4_right : Option (Grid 12) := box11987_0_gram4_rightRows.map Grid.ofRows
private theorem box11987_0_gram4_right_eq : splitChild? row11987Orientation.signs box11987_0_gram2_right 0 0 0 7 (64902393225976) true = box11987_0_gram4_right := by decide +kernel

private def box11987_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram4_left.bind (run row11987Orientation.signs 4 0x5480847054708750))).map Grid.toRows)
private def box11987_0_gram5_run0 : Option (Grid 12) := box11987_0_gram5_run0Rows.map Grid.ofRows
private theorem box11987_0_gram5_run0_eq : (box11987_0_gram4_left.bind (run row11987Orientation.signs 4 0x5480847054708750)) = box11987_0_gram5_run0 := by decide +kernel

private theorem box11987_0_gram5_run : box11987_0_gram4_left.bind (run row11987Orientation.signs 4 0x5480847054708750) = box11987_0_gram5_run0 :=
  box11987_0_gram5_run0_eq

def box11987_0_gram5 : Tree 12 := .close 4 0x5480847054708750
private theorem box11987_0_gram5_checked : box11987_0_gram5.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box11987_0_gram5_run (by decide +kernel)

private def box11987_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram4_right.bind (run row11987Orientation.signs 7 0x548084704310a074b07240717130))).map Grid.toRows)
private def box11987_0_gram6_run0 : Option (Grid 12) := box11987_0_gram6_run0Rows.map Grid.ofRows
private theorem box11987_0_gram6_run0_eq : (box11987_0_gram4_right.bind (run row11987Orientation.signs 7 0x548084704310a074b07240717130)) = box11987_0_gram6_run0 := by decide +kernel

private theorem box11987_0_gram6_run : box11987_0_gram4_right.bind (run row11987Orientation.signs 7 0x548084704310a074b07240717130) = box11987_0_gram6_run0 :=
  box11987_0_gram6_run0_eq

private def box11987_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram6_run0 0 0 0 5 (85065168438236) false).map Grid.toRows)
private def box11987_0_gram6_left : Option (Grid 12) := box11987_0_gram6_leftRows.map Grid.ofRows
private theorem box11987_0_gram6_left_eq : splitChild? row11987Orientation.signs box11987_0_gram6_run0 0 0 0 5 (85065168438236) false = box11987_0_gram6_left := by decide +kernel

private def box11987_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram6_run0 0 0 0 5 (85065168438236) true).map Grid.toRows)
private def box11987_0_gram6_right : Option (Grid 12) := box11987_0_gram6_rightRows.map Grid.ofRows
private theorem box11987_0_gram6_right_eq : splitChild? row11987Orientation.signs box11987_0_gram6_run0 0 0 0 5 (85065168438236) true = box11987_0_gram6_right := by decide +kernel

private def box11987_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram6_left.bind (run row11987Orientation.signs 21 0x4310407554a04370a0b5a075b05470544071713054baa0b5a085a875b0547054b450874054ba8750b450))).map Grid.toRows)
private def box11987_0_gram7_run0 : Option (Grid 12) := box11987_0_gram7_run0Rows.map Grid.ofRows
private theorem box11987_0_gram7_run0_eq : (box11987_0_gram6_left.bind (run row11987Orientation.signs 21 0x4310407554a04370a0b5a075b05470544071713054baa0b5a085a875b0547054b450874054ba8750b450)) = box11987_0_gram7_run0 := by decide +kernel

private theorem box11987_0_gram7_run : box11987_0_gram6_left.bind (run row11987Orientation.signs 21 0x4310407554a04370a0b5a075b05470544071713054baa0b5a085a875b0547054b450874054ba8750b450) = box11987_0_gram7_run0 :=
  box11987_0_gram7_run0_eq

def box11987_0_gram7 : Tree 12 := .close 21 0x4310407554a04370a0b5a075b05470544071713054baa0b5a085a875b0547054b450874054ba8750b450
private theorem box11987_0_gram7_checked : box11987_0_gram7.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box11987_0_gram7_run (by decide +kernel)

private def box11987_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram6_right.bind (run row11987Orientation.signs 3 0xa2505340a085))).map Grid.toRows)
private def box11987_0_gram8_run0 : Option (Grid 12) := box11987_0_gram8_run0Rows.map Grid.ofRows
private theorem box11987_0_gram8_run0_eq : (box11987_0_gram6_right.bind (run row11987Orientation.signs 3 0xa2505340a085)) = box11987_0_gram8_run0 := by decide +kernel

private theorem box11987_0_gram8_run : box11987_0_gram6_right.bind (run row11987Orientation.signs 3 0xa2505340a085) = box11987_0_gram8_run0 :=
  box11987_0_gram8_run0_eq

private def box11987_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram8_run0 0 0 0 7 (88111547529221) false).map Grid.toRows)
private def box11987_0_gram8_left : Option (Grid 12) := box11987_0_gram8_leftRows.map Grid.ofRows
private theorem box11987_0_gram8_left_eq : splitChild? row11987Orientation.signs box11987_0_gram8_run0 0 0 0 7 (88111547529221) false = box11987_0_gram8_left := by decide +kernel

private def box11987_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram8_run0 0 0 0 7 (88111547529221) true).map Grid.toRows)
private def box11987_0_gram8_right : Option (Grid 12) := box11987_0_gram8_rightRows.map Grid.ofRows
private theorem box11987_0_gram8_right_eq : splitChild? row11987Orientation.signs box11987_0_gram8_run0 0 0 0 7 (88111547529221) true = box11987_0_gram8_right := by decide +kernel

private def box11987_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram8_left.bind (run row11987Orientation.signs 6 0x43104075407154a04370a075))).map Grid.toRows)
private def box11987_0_gram9_run0 : Option (Grid 12) := box11987_0_gram9_run0Rows.map Grid.ofRows
private theorem box11987_0_gram9_run0_eq : (box11987_0_gram8_left.bind (run row11987Orientation.signs 6 0x43104075407154a04370a075)) = box11987_0_gram9_run0 := by decide +kernel

private theorem box11987_0_gram9_run : box11987_0_gram8_left.bind (run row11987Orientation.signs 6 0x43104075407154a04370a075) = box11987_0_gram9_run0 :=
  box11987_0_gram9_run0_eq

def box11987_0_gram9 : Tree 12 := .close 6 0x43104075407154a04370a075
private theorem box11987_0_gram9_checked : box11987_0_gram9.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box11987_0_gram9_run (by decide +kernel)

private def box11987_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram8_right.bind (run row11987Orientation.signs 32 0xb296b985b285b87587539543924343708250425053403240431054bab4a742b6b276b2859384537480738753403184a04370b850845074306420431054bab4a75374a074b0544271403154a0b47043708250425074304310a07482a38073607240314370327087507130))).map Grid.toRows)
private def box11987_0_gram10_run0 : Option (Grid 12) := box11987_0_gram10_run0Rows.map Grid.ofRows
private theorem box11987_0_gram10_run0_eq : (box11987_0_gram8_right.bind (run row11987Orientation.signs 32 0xb296b985b285b87587539543924343708250425053403240431054bab4a742b6b276b2859384537480738753403184a04370b850845074306420431054bab4a75374a074b0544271403154a0b47043708250425074304310a07482a38073607240314370327087507130)) = box11987_0_gram10_run0 := by decide +kernel

private def box11987_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram10_run0.bind (run row11987Orientation.signs 21 0xb296b985b285b87587539543924343708250425053403240431054bab4a742b6b276b285938453748073))).map Grid.toRows)
private def box11987_0_gram10_run32 : Option (Grid 12) := box11987_0_gram10_run32Rows.map Grid.ofRows
private theorem box11987_0_gram10_run32_eq : (box11987_0_gram10_run0.bind (run row11987Orientation.signs 21 0xb296b985b285b87587539543924343708250425053403240431054bab4a742b6b276b285938453748073)) = box11987_0_gram10_run32 := by decide +kernel

private theorem box11987_0_gram10_run : box11987_0_gram8_right.bind (run row11987Orientation.signs 53 0xb296b985b285b87587539543924343708250425053403240431054bab4a742b6b276b2859384537480738753403184a04370b850845074306420431054bab4a75374a074b0544271403154a0b47043708250425074304310a07482a38073607240314370327087507130) = box11987_0_gram10_run32 :=
  run_from_eq row11987Orientation.signs 32 21 0xb296b985b285b87587539543924343708250425053403240431054bab4a742b6b276b2859384537480738753403184a04370b850845074306420431054bab4a75374a074b0544271403154a0b47043708250425074304310a07482a38073607240314370327087507130 box11987_0_gram10_run0_eq (box11987_0_gram10_run32_eq)

def box11987_0_gram10 : Tree 12 := .close 53 0xb296b985b285b87587539543924343708250425053403240431054bab4a742b6b276b2859384537480738753403184a04370b850845074306420431054bab4a75374a074b0544271403154a0b47043708250425074304310a07482a38073607240314370327087507130
private theorem box11987_0_gram10_checked : box11987_0_gram10.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box11987_0_gram10_run (by decide +kernel)

def box11987_0_gram8 : Tree 12 := .split 3 0xa2505340a085 0 7 (88111547529221) box11987_0_gram9 box11987_0_gram10
private theorem box11987_0_gram8_checked : box11987_0_gram8.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box11987_0_gram8_run box11987_0_gram8_left_eq box11987_0_gram8_right_eq box11987_0_gram9_checked box11987_0_gram10_checked

def box11987_0_gram6 : Tree 12 := .split 7 0x548084704310a074b07240717130 0 5 (85065168438236) box11987_0_gram7 box11987_0_gram8
private theorem box11987_0_gram6_checked : box11987_0_gram6.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box11987_0_gram6_run box11987_0_gram6_left_eq box11987_0_gram6_right_eq box11987_0_gram7_checked box11987_0_gram8_checked

def box11987_0_gram4 : Tree 12 := .split 0 0x0 0 7 (64902393225976) box11987_0_gram5 box11987_0_gram6
private theorem box11987_0_gram4_checked : box11987_0_gram4.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box11987_0_gram4_run box11987_0_gram4_left_eq box11987_0_gram4_right_eq box11987_0_gram5_checked box11987_0_gram6_checked

def box11987_0_gram2 : Tree 12 := .split 4 0x4271421040712170 0 5 (61246738316794) box11987_0_gram3 box11987_0_gram4
private theorem box11987_0_gram2_checked : box11987_0_gram2.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box11987_0_gram2_run box11987_0_gram2_left_eq box11987_0_gram2_right_eq box11987_0_gram3_checked box11987_0_gram4_checked

private theorem box11987_0_gram11_run : box11987_0_gram1_right.bind (run row11987Orientation.signs 0 0x0) = box11987_0_gram1_right :=
  run_from_zero row11987Orientation.signs 0 box11987_0_gram1_right

private def box11987_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram1_right 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box11987_0_gram11_left : Option (Grid 12) := box11987_0_gram11_leftRows.map Grid.ofRows
private theorem box11987_0_gram11_left_eq : splitChild? row11987Orientation.signs box11987_0_gram1_right 0 0 0 5 (61246738316794) false = box11987_0_gram11_left := by decide +kernel

private def box11987_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram1_right 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box11987_0_gram11_right : Option (Grid 12) := box11987_0_gram11_rightRows.map Grid.ofRows
private theorem box11987_0_gram11_right_eq : splitChild? row11987Orientation.signs box11987_0_gram1_right 0 0 0 5 (61246738316794) true = box11987_0_gram11_right := by decide +kernel

private def box11987_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram11_left.bind (run row11987Orientation.signs 1 0xb075))).map Grid.toRows)
private def box11987_0_gram12_run0 : Option (Grid 12) := box11987_0_gram12_run0Rows.map Grid.ofRows
private theorem box11987_0_gram12_run0_eq : (box11987_0_gram11_left.bind (run row11987Orientation.signs 1 0xb075)) = box11987_0_gram12_run0 := by decide +kernel

private theorem box11987_0_gram12_run : box11987_0_gram11_left.bind (run row11987Orientation.signs 1 0xb075) = box11987_0_gram12_run0 :=
  box11987_0_gram12_run0_eq

private def box11987_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram12_run0 0 0 0 7 (143957614696327) false).map Grid.toRows)
private def box11987_0_gram12_left : Option (Grid 12) := box11987_0_gram12_leftRows.map Grid.ofRows
private theorem box11987_0_gram12_left_eq : splitChild? row11987Orientation.signs box11987_0_gram12_run0 0 0 0 7 (143957614696327) false = box11987_0_gram12_left := by decide +kernel

private def box11987_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram12_run0 0 0 0 7 (143957614696327) true).map Grid.toRows)
private def box11987_0_gram12_right : Option (Grid 12) := box11987_0_gram12_rightRows.map Grid.ofRows
private theorem box11987_0_gram12_right_eq : splitChild? row11987Orientation.signs box11987_0_gram12_run0 0 0 0 7 (143957614696327) true = box11987_0_gram12_right := by decide +kernel

private def box11987_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram12_left.bind (run row11987Orientation.signs 18 0x50744073704354a0437074304310a0b7a0b5b054403154a043704310a0b7a07440717130))).map Grid.toRows)
private def box11987_0_gram13_run0 : Option (Grid 12) := box11987_0_gram13_run0Rows.map Grid.ofRows
private theorem box11987_0_gram13_run0_eq : (box11987_0_gram12_left.bind (run row11987Orientation.signs 18 0x50744073704354a0437074304310a0b7a0b5b054403154a043704310a0b7a07440717130)) = box11987_0_gram13_run0 := by decide +kernel

private theorem box11987_0_gram13_run : box11987_0_gram12_left.bind (run row11987Orientation.signs 18 0x50744073704354a0437074304310a0b7a0b5b054403154a043704310a0b7a07440717130) = box11987_0_gram13_run0 :=
  box11987_0_gram13_run0_eq

def box11987_0_gram13 : Tree 12 := .close 18 0x50744073704354a0437074304310a0b7a0b5b054403154a043704310a0b7a07440717130
private theorem box11987_0_gram13_checked : box11987_0_gram13.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box11987_0_gram13_run (by decide +kernel)

private def box11987_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram12_right.bind (run row11987Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11987_0_gram14_run0 : Option (Grid 12) := box11987_0_gram14_run0Rows.map Grid.ofRows
private theorem box11987_0_gram14_run0_eq : (box11987_0_gram12_right.bind (run row11987Orientation.signs 1 0x7230)) = box11987_0_gram14_run0 := by decide +kernel

private theorem box11987_0_gram14_run : box11987_0_gram12_right.bind (run row11987Orientation.signs 1 0x7230) = box11987_0_gram14_run0 :=
  box11987_0_gram14_run0_eq

def box11987_0_gram14 : Tree 12 := .close 1 0x7230
private theorem box11987_0_gram14_checked : box11987_0_gram14.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box11987_0_gram14_run (by decide +kernel)

def box11987_0_gram12 : Tree 12 := .split 1 0xb075 0 7 (143957614696327) box11987_0_gram13 box11987_0_gram14
private theorem box11987_0_gram12_checked : box11987_0_gram12.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box11987_0_gram12_run box11987_0_gram12_left_eq box11987_0_gram12_right_eq box11987_0_gram13_checked box11987_0_gram14_checked

private theorem box11987_0_gram15_run : box11987_0_gram11_right.bind (run row11987Orientation.signs 0 0x0) = box11987_0_gram11_right :=
  run_from_zero row11987Orientation.signs 0 box11987_0_gram11_right

private def box11987_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram11_right 0 0 0 7 (143957614696327) false).map Grid.toRows)
private def box11987_0_gram15_left : Option (Grid 12) := box11987_0_gram15_leftRows.map Grid.ofRows
private theorem box11987_0_gram15_left_eq : splitChild? row11987Orientation.signs box11987_0_gram11_right 0 0 0 7 (143957614696327) false = box11987_0_gram15_left := by decide +kernel

private def box11987_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram11_right 0 0 0 7 (143957614696327) true).map Grid.toRows)
private def box11987_0_gram15_right : Option (Grid 12) := box11987_0_gram15_rightRows.map Grid.ofRows
private theorem box11987_0_gram15_right_eq : splitChild? row11987Orientation.signs box11987_0_gram11_right 0 0 0 7 (143957614696327) true = box11987_0_gram15_right := by decide +kernel

private def box11987_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram15_left.bind (run row11987Orientation.signs 9 0x743043104073431040314370431040717130))).map Grid.toRows)
private def box11987_0_gram16_run0 : Option (Grid 12) := box11987_0_gram16_run0Rows.map Grid.ofRows
private theorem box11987_0_gram16_run0_eq : (box11987_0_gram15_left.bind (run row11987Orientation.signs 9 0x743043104073431040314370431040717130)) = box11987_0_gram16_run0 := by decide +kernel

private theorem box11987_0_gram16_run : box11987_0_gram15_left.bind (run row11987Orientation.signs 9 0x743043104073431040314370431040717130) = box11987_0_gram16_run0 :=
  box11987_0_gram16_run0_eq

def box11987_0_gram16 : Tree 12 := .close 9 0x743043104073431040314370431040717130
private theorem box11987_0_gram16_checked : box11987_0_gram16.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box11987_0_gram16_run (by decide +kernel)

private def box11987_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram15_right.bind (run row11987Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11987_0_gram17_run0 : Option (Grid 12) := box11987_0_gram17_run0Rows.map Grid.ofRows
private theorem box11987_0_gram17_run0_eq : (box11987_0_gram15_right.bind (run row11987Orientation.signs 1 0x7230)) = box11987_0_gram17_run0 := by decide +kernel

private theorem box11987_0_gram17_run : box11987_0_gram15_right.bind (run row11987Orientation.signs 1 0x7230) = box11987_0_gram17_run0 :=
  box11987_0_gram17_run0_eq

def box11987_0_gram17 : Tree 12 := .close 1 0x7230
private theorem box11987_0_gram17_checked : box11987_0_gram17.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box11987_0_gram17_run (by decide +kernel)

def box11987_0_gram15 : Tree 12 := .split 0 0x0 0 7 (143957614696327) box11987_0_gram16 box11987_0_gram17
private theorem box11987_0_gram15_checked : box11987_0_gram15.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box11987_0_gram15_run box11987_0_gram15_left_eq box11987_0_gram15_right_eq box11987_0_gram16_checked box11987_0_gram17_checked

def box11987_0_gram11 : Tree 12 := .split 0 0x0 0 5 (61246738316794) box11987_0_gram12 box11987_0_gram15
private theorem box11987_0_gram11_checked : box11987_0_gram11.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box11987_0_gram11_run box11987_0_gram11_left_eq box11987_0_gram11_right_eq box11987_0_gram12_checked box11987_0_gram15_checked

def box11987_0_gram1 : Tree 12 := .split 0 0x0 0 7 (111320701832466) box11987_0_gram2 box11987_0_gram11
private theorem box11987_0_gram1_checked : box11987_0_gram1.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11987_0_gram1_run box11987_0_gram1_left_eq box11987_0_gram1_right_eq box11987_0_gram2_checked box11987_0_gram11_checked

private def box11987_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram0_right.bind (run row11987Orientation.signs 4 0x70a5a085b0756052))).map Grid.toRows)
private def box11987_0_gram18_run0 : Option (Grid 12) := box11987_0_gram18_run0Rows.map Grid.ofRows
private theorem box11987_0_gram18_run0_eq : (box11987_0_gram0_right.bind (run row11987Orientation.signs 4 0x70a5a085b0756052)) = box11987_0_gram18_run0 := by decide +kernel

private theorem box11987_0_gram18_run : box11987_0_gram0_right.bind (run row11987Orientation.signs 4 0x70a5a085b0756052) = box11987_0_gram18_run0 :=
  box11987_0_gram18_run0_eq

private def box11987_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram18_run0 0 0 0 7 (78757540483278) false).map Grid.toRows)
private def box11987_0_gram18_left : Option (Grid 12) := box11987_0_gram18_leftRows.map Grid.ofRows
private theorem box11987_0_gram18_left_eq : splitChild? row11987Orientation.signs box11987_0_gram18_run0 0 0 0 7 (78757540483278) false = box11987_0_gram18_left := by decide +kernel

private def box11987_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram18_run0 0 0 0 7 (78757540483278) true).map Grid.toRows)
private def box11987_0_gram18_right : Option (Grid 12) := box11987_0_gram18_rightRows.map Grid.ofRows
private theorem box11987_0_gram18_right_eq : splitChild? row11987Orientation.signs box11987_0_gram18_run0 0 0 0 7 (78757540483278) true = box11987_0_gram18_right := by decide +kernel

private def box11987_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram18_left.bind (run row11987Orientation.signs 10 0xb276847087404210b08551a4a183407181702170))).map Grid.toRows)
private def box11987_0_gram19_run0 : Option (Grid 12) := box11987_0_gram19_run0Rows.map Grid.ofRows
private theorem box11987_0_gram19_run0_eq : (box11987_0_gram18_left.bind (run row11987Orientation.signs 10 0xb276847087404210b08551a4a183407181702170)) = box11987_0_gram19_run0 := by decide +kernel

private theorem box11987_0_gram19_run : box11987_0_gram18_left.bind (run row11987Orientation.signs 10 0xb276847087404210b08551a4a183407181702170) = box11987_0_gram19_run0 :=
  box11987_0_gram19_run0_eq

private def box11987_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram19_run0 0 0 0 5 (156520458802562) false).map Grid.toRows)
private def box11987_0_gram19_left : Option (Grid 12) := box11987_0_gram19_leftRows.map Grid.ofRows
private theorem box11987_0_gram19_left_eq : splitChild? row11987Orientation.signs box11987_0_gram19_run0 0 0 0 5 (156520458802562) false = box11987_0_gram19_left := by decide +kernel

private def box11987_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram19_run0 0 0 0 5 (156520458802562) true).map Grid.toRows)
private def box11987_0_gram19_right : Option (Grid 12) := box11987_0_gram19_rightRows.map Grid.ofRows
private theorem box11987_0_gram19_right_eq : splitChild? row11987Orientation.signs box11987_0_gram19_run0 0 0 0 5 (156520458802562) true = box11987_0_gram19_right := by decide +kernel

private def box11987_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram19_left.bind (run row11987Orientation.signs 3 0xb37553405480))).map Grid.toRows)
private def box11987_0_gram20_run0 : Option (Grid 12) := box11987_0_gram20_run0Rows.map Grid.ofRows
private theorem box11987_0_gram20_run0_eq : (box11987_0_gram19_left.bind (run row11987Orientation.signs 3 0xb37553405480)) = box11987_0_gram20_run0 := by decide +kernel

private theorem box11987_0_gram20_run : box11987_0_gram19_left.bind (run row11987Orientation.signs 3 0xb37553405480) = box11987_0_gram20_run0 :=
  box11987_0_gram20_run0_eq

private def box11987_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram20_run0 0 0 0 7 (48620812551382) false).map Grid.toRows)
private def box11987_0_gram20_left : Option (Grid 12) := box11987_0_gram20_leftRows.map Grid.ofRows
private theorem box11987_0_gram20_left_eq : splitChild? row11987Orientation.signs box11987_0_gram20_run0 0 0 0 7 (48620812551382) false = box11987_0_gram20_left := by decide +kernel

private def box11987_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram20_run0 0 0 0 7 (48620812551382) true).map Grid.toRows)
private def box11987_0_gram20_right : Option (Grid 12) := box11987_0_gram20_rightRows.map Grid.ofRows
private theorem box11987_0_gram20_right_eq : splitChild? row11987Orientation.signs box11987_0_gram20_run0 0 0 0 7 (48620812551382) true = box11987_0_gram20_right := by decide +kernel

private def box11987_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram20_left.bind (run row11987Orientation.signs 32 0x706260424271407176b06470217060b8649872b642b680b5b2858475869450748254b05470547183b07360b281527642b2714271407186b05480b470847064702170b85042b6b2768475b3755174607450748254b154b05471835183b073875376b281526052b27142714071548064708170217053b7b276b375517450748254b154718376b281525480b4708470b3704270b1705340b130512053a8b2a7b875a875a274517450748254b054b07340715480b47084704270817021708730))).map Grid.toRows)
private def box11987_0_gram21_run0 : Option (Grid 12) := box11987_0_gram21_run0Rows.map Grid.ofRows
private theorem box11987_0_gram21_run0_eq : (box11987_0_gram20_left.bind (run row11987Orientation.signs 32 0x706260424271407176b06470217060b8649872b642b680b5b2858475869450748254b05470547183b07360b281527642b2714271407186b05480b470847064702170b85042b6b2768475b3755174607450748254b154b05471835183b073875376b281526052b27142714071548064708170217053b7b276b375517450748254b154718376b281525480b4708470b3704270b1705340b130512053a8b2a7b875a875a274517450748254b054b07340715480b47084704270817021708730)) = box11987_0_gram21_run0 := by decide +kernel

private def box11987_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram21_run0.bind (run row11987Orientation.signs 32 0x706260424271407176b06470217060b8649872b642b680b5b2858475869450748254b05470547183b07360b281527642b2714271407186b05480b470847064702170b85042b6b2768475b3755174607450748254b154b05471835183b073875376b281526052b27142714071548064708170217053b7b276b37551745074))).map Grid.toRows)
private def box11987_0_gram21_run32 : Option (Grid 12) := box11987_0_gram21_run32Rows.map Grid.ofRows
private theorem box11987_0_gram21_run32_eq : (box11987_0_gram21_run0.bind (run row11987Orientation.signs 32 0x706260424271407176b06470217060b8649872b642b680b5b2858475869450748254b05470547183b07360b281527642b2714271407186b05480b470847064702170b85042b6b2768475b3755174607450748254b154b05471835183b073875376b281526052b27142714071548064708170217053b7b276b37551745074)) = box11987_0_gram21_run32 := by decide +kernel

private def box11987_0_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram21_run32.bind (run row11987Orientation.signs 31 0x706260424271407176b06470217060b8649872b642b680b5b2858475869450748254b05470547183b07360b281527642b2714271407186b05480b4708470))).map Grid.toRows)
private def box11987_0_gram21_run64 : Option (Grid 12) := box11987_0_gram21_run64Rows.map Grid.ofRows
private theorem box11987_0_gram21_run64_eq : (box11987_0_gram21_run32.bind (run row11987Orientation.signs 31 0x706260424271407176b06470217060b8649872b642b680b5b2858475869450748254b05470547183b07360b281527642b2714271407186b05480b4708470)) = box11987_0_gram21_run64 := by decide +kernel

private theorem box11987_0_gram21_run : box11987_0_gram20_left.bind (run row11987Orientation.signs 95 0x706260424271407176b06470217060b8649872b642b680b5b2858475869450748254b05470547183b07360b281527642b2714271407186b05480b470847064702170b85042b6b2768475b3755174607450748254b154b05471835183b073875376b281526052b27142714071548064708170217053b7b276b375517450748254b154718376b281525480b4708470b3704270b1705340b130512053a8b2a7b875a875a274517450748254b054b07340715480b47084704270817021708730) = box11987_0_gram21_run64 :=
  run_from_eq row11987Orientation.signs 32 63 0x706260424271407176b06470217060b8649872b642b680b5b2858475869450748254b05470547183b07360b281527642b2714271407186b05480b470847064702170b85042b6b2768475b3755174607450748254b154b05471835183b073875376b281526052b27142714071548064708170217053b7b276b375517450748254b154718376b281525480b4708470b3704270b1705340b130512053a8b2a7b875a875a274517450748254b054b07340715480b47084704270817021708730 box11987_0_gram21_run0_eq (run_from_eq row11987Orientation.signs 32 31 0x706260424271407176b06470217060b8649872b642b680b5b2858475869450748254b05470547183b07360b281527642b2714271407186b05480b470847064702170b85042b6b2768475b3755174607450748254b154b05471835183b073875376b281526052b27142714071548064708170217053b7b276b37551745074 box11987_0_gram21_run32_eq (box11987_0_gram21_run64_eq))

def box11987_0_gram21 : Tree 12 := .close 95 0x706260424271407176b06470217060b8649872b642b680b5b2858475869450748254b05470547183b07360b281527642b2714271407186b05480b470847064702170b85042b6b2768475b3755174607450748254b154b05471835183b073875376b281526052b27142714071548064708170217053b7b276b375517450748254b154718376b281525480b4708470b3704270b1705340b130512053a8b2a7b875a875a274517450748254b054b07340715480b47084704270817021708730
private theorem box11987_0_gram21_checked : box11987_0_gram21.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box11987_0_gram21_run (by decide +kernel)

private def box11987_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram20_right.bind (run row11987Orientation.signs 17 0x6470b3755374825476b284704370431054bab2a7a274607242714071b47087507130))).map Grid.toRows)
private def box11987_0_gram22_run0 : Option (Grid 12) := box11987_0_gram22_run0Rows.map Grid.ofRows
private theorem box11987_0_gram22_run0_eq : (box11987_0_gram20_right.bind (run row11987Orientation.signs 17 0x6470b3755374825476b284704370431054bab2a7a274607242714071b47087507130)) = box11987_0_gram22_run0 := by decide +kernel

private theorem box11987_0_gram22_run : box11987_0_gram20_right.bind (run row11987Orientation.signs 17 0x6470b3755374825476b284704370431054bab2a7a274607242714071b47087507130) = box11987_0_gram22_run0 :=
  box11987_0_gram22_run0_eq

private def box11987_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram22_run0 0 0 0 5 (132702028681120) false).map Grid.toRows)
private def box11987_0_gram22_left : Option (Grid 12) := box11987_0_gram22_leftRows.map Grid.ofRows
private theorem box11987_0_gram22_left_eq : splitChild? row11987Orientation.signs box11987_0_gram22_run0 0 0 0 5 (132702028681120) false = box11987_0_gram22_left := by decide +kernel

private def box11987_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram22_run0 0 0 0 5 (132702028681120) true).map Grid.toRows)
private def box11987_0_gram22_right : Option (Grid 12) := box11987_0_gram22_rightRows.map Grid.ofRows
private theorem box11987_0_gram22_right_eq : splitChild? row11987Orientation.signs box11987_0_gram22_run0 0 0 0 5 (132702028681120) true = box11987_0_gram22_right := by decide +kernel

private def box11987_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram22_left.bind (run row11987Orientation.signs 5 0xb154b054b45051745480))).map Grid.toRows)
private def box11987_0_gram23_run0 : Option (Grid 12) := box11987_0_gram23_run0Rows.map Grid.ofRows
private theorem box11987_0_gram23_run0_eq : (box11987_0_gram22_left.bind (run row11987Orientation.signs 5 0xb154b054b45051745480)) = box11987_0_gram23_run0 := by decide +kernel

private theorem box11987_0_gram23_run : box11987_0_gram22_left.bind (run row11987Orientation.signs 5 0xb154b054b45051745480) = box11987_0_gram23_run0 :=
  box11987_0_gram23_run0_eq

private def box11987_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram23_run0 0 0 0 7 (63689176517330) false).map Grid.toRows)
private def box11987_0_gram23_left : Option (Grid 12) := box11987_0_gram23_leftRows.map Grid.ofRows
private theorem box11987_0_gram23_left_eq : splitChild? row11987Orientation.signs box11987_0_gram23_run0 0 0 0 7 (63689176517330) false = box11987_0_gram23_left := by decide +kernel

private def box11987_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram23_run0 0 0 0 7 (63689176517330) true).map Grid.toRows)
private def box11987_0_gram23_right : Option (Grid 12) := box11987_0_gram23_rightRows.map Grid.ofRows
private theorem box11987_0_gram23_right_eq : splitChild? row11987Orientation.signs box11987_0_gram23_run0 0 0 0 7 (63689176517330) true = box11987_0_gram23_right := by decide +kernel

private def box11987_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram23_left.bind (run row11987Orientation.signs 7 0x4310407540715480847043707130))).map Grid.toRows)
private def box11987_0_gram24_run0 : Option (Grid 12) := box11987_0_gram24_run0Rows.map Grid.ofRows
private theorem box11987_0_gram24_run0_eq : (box11987_0_gram23_left.bind (run row11987Orientation.signs 7 0x4310407540715480847043707130)) = box11987_0_gram24_run0 := by decide +kernel

private theorem box11987_0_gram24_run : box11987_0_gram23_left.bind (run row11987Orientation.signs 7 0x4310407540715480847043707130) = box11987_0_gram24_run0 :=
  box11987_0_gram24_run0_eq

def box11987_0_gram24 : Tree 12 := .close 7 0x4310407540715480847043707130
private theorem box11987_0_gram24_checked : box11987_0_gram24.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box11987_0_gram24_run (by decide +kernel)

private def box11987_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram23_right.bind (run row11987Orientation.signs 20 0x72b6b285825476428470b850642042b66074b05476b2b271427140715480b4708470b17021707130))).map Grid.toRows)
private def box11987_0_gram25_run0 : Option (Grid 12) := box11987_0_gram25_run0Rows.map Grid.ofRows
private theorem box11987_0_gram25_run0_eq : (box11987_0_gram23_right.bind (run row11987Orientation.signs 20 0x72b6b285825476428470b850642042b66074b05476b2b271427140715480b4708470b17021707130)) = box11987_0_gram25_run0 := by decide +kernel

private theorem box11987_0_gram25_run : box11987_0_gram23_right.bind (run row11987Orientation.signs 20 0x72b6b285825476428470b850642042b66074b05476b2b271427140715480b4708470b17021707130) = box11987_0_gram25_run0 :=
  box11987_0_gram25_run0_eq

def box11987_0_gram25 : Tree 12 := .close 20 0x72b6b285825476428470b850642042b66074b05476b2b271427140715480b4708470b17021707130
private theorem box11987_0_gram25_checked : box11987_0_gram25.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box11987_0_gram25_run (by decide +kernel)

def box11987_0_gram23 : Tree 12 := .split 5 0xb154b054b45051745480 0 7 (63689176517330) box11987_0_gram24 box11987_0_gram25
private theorem box11987_0_gram23_checked : box11987_0_gram23.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box11987_0_gram23_run box11987_0_gram23_left_eq box11987_0_gram23_right_eq box11987_0_gram24_checked box11987_0_gram25_checked

private def box11987_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram22_right.bind (run row11987Orientation.signs 18 0xb08680b586946074647276b06470845042b6b285b085b875b0548753b453605254805340))).map Grid.toRows)
private def box11987_0_gram26_run0 : Option (Grid 12) := box11987_0_gram26_run0Rows.map Grid.ofRows
private theorem box11987_0_gram26_run0_eq : (box11987_0_gram22_right.bind (run row11987Orientation.signs 18 0xb08680b586946074647276b06470845042b6b285b085b875b0548753b453605254805340)) = box11987_0_gram26_run0 := by decide +kernel

private theorem box11987_0_gram26_run : box11987_0_gram22_right.bind (run row11987Orientation.signs 18 0xb08680b586946074647276b06470845042b6b285b085b875b0548753b453605254805340) = box11987_0_gram26_run0 :=
  box11987_0_gram26_run0_eq

def box11987_0_gram26 : Tree 12 := .close 18 0xb08680b586946074647276b06470845042b6b285b085b875b0548753b453605254805340
private theorem box11987_0_gram26_checked : box11987_0_gram26.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box11987_0_gram26_run (by decide +kernel)

def box11987_0_gram22 : Tree 12 := .split 17 0x6470b3755374825476b284704370431054bab2a7a274607242714071b47087507130 0 5 (132702028681120) box11987_0_gram23 box11987_0_gram26
private theorem box11987_0_gram22_checked : box11987_0_gram22.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box11987_0_gram22_run box11987_0_gram22_left_eq box11987_0_gram22_right_eq box11987_0_gram23_checked box11987_0_gram26_checked

def box11987_0_gram20 : Tree 12 := .split 3 0xb37553405480 0 7 (48620812551382) box11987_0_gram21 box11987_0_gram22
private theorem box11987_0_gram20_checked : box11987_0_gram20.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box11987_0_gram20_run box11987_0_gram20_left_eq box11987_0_gram20_right_eq box11987_0_gram21_checked box11987_0_gram22_checked

private def box11987_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram19_right.bind (run row11987Orientation.signs 4 0x513053a8a8758750))).map Grid.toRows)
private def box11987_0_gram27_run0 : Option (Grid 12) := box11987_0_gram27_run0Rows.map Grid.ofRows
private theorem box11987_0_gram27_run0_eq : (box11987_0_gram19_right.bind (run row11987Orientation.signs 4 0x513053a8a8758750)) = box11987_0_gram27_run0 := by decide +kernel

private theorem box11987_0_gram27_run : box11987_0_gram19_right.bind (run row11987Orientation.signs 4 0x513053a8a8758750) = box11987_0_gram27_run0 :=
  box11987_0_gram27_run0_eq

def box11987_0_gram27 : Tree 12 := .close 4 0x513053a8a8758750
private theorem box11987_0_gram27_checked : box11987_0_gram27.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box11987_0_gram27_run (by decide +kernel)

def box11987_0_gram19 : Tree 12 := .split 10 0xb276847087404210b08551a4a183407181702170 0 5 (156520458802562) box11987_0_gram20 box11987_0_gram27
private theorem box11987_0_gram19_checked : box11987_0_gram19.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box11987_0_gram19_run box11987_0_gram19_left_eq box11987_0_gram19_right_eq box11987_0_gram20_checked box11987_0_gram27_checked

private def box11987_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram18_right.bind (run row11987Orientation.signs 9 0x42a0a250b085b875a0748073507240718750))).map Grid.toRows)
private def box11987_0_gram28_run0 : Option (Grid 12) := box11987_0_gram28_run0Rows.map Grid.ofRows
private theorem box11987_0_gram28_run0_eq : (box11987_0_gram18_right.bind (run row11987Orientation.signs 9 0x42a0a250b085b875a0748073507240718750)) = box11987_0_gram28_run0 := by decide +kernel

private theorem box11987_0_gram28_run : box11987_0_gram18_right.bind (run row11987Orientation.signs 9 0x42a0a250b085b875a0748073507240718750) = box11987_0_gram28_run0 :=
  box11987_0_gram28_run0_eq

private def box11987_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram28_run0 0 0 0 5 (135377242179016) false).map Grid.toRows)
private def box11987_0_gram28_left : Option (Grid 12) := box11987_0_gram28_leftRows.map Grid.ofRows
private theorem box11987_0_gram28_left_eq : splitChild? row11987Orientation.signs box11987_0_gram28_run0 0 0 0 5 (135377242179016) false = box11987_0_gram28_left := by decide +kernel

private def box11987_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram28_run0 0 0 0 5 (135377242179016) true).map Grid.toRows)
private def box11987_0_gram28_right : Option (Grid 12) := box11987_0_gram28_rightRows.map Grid.ofRows
private theorem box11987_0_gram28_right_eq : splitChild? row11987Orientation.signs box11987_0_gram28_run0 0 0 0 5 (135377242179016) true = box11987_0_gram28_right := by decide +kernel

private def box11987_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram28_left.bind (run row11987Orientation.signs 13 0x76b2b27676b24310b285407182507130b27670a5b07582a0a250))).map Grid.toRows)
private def box11987_0_gram29_run0 : Option (Grid 12) := box11987_0_gram29_run0Rows.map Grid.ofRows
private theorem box11987_0_gram29_run0_eq : (box11987_0_gram28_left.bind (run row11987Orientation.signs 13 0x76b2b27676b24310b285407182507130b27670a5b07582a0a250)) = box11987_0_gram29_run0 := by decide +kernel

private theorem box11987_0_gram29_run : box11987_0_gram28_left.bind (run row11987Orientation.signs 13 0x76b2b27676b24310b285407182507130b27670a5b07582a0a250) = box11987_0_gram29_run0 :=
  box11987_0_gram29_run0_eq

private def box11987_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram29_run0 0 0 0 7 (98308020840273) false).map Grid.toRows)
private def box11987_0_gram29_left : Option (Grid 12) := box11987_0_gram29_leftRows.map Grid.ofRows
private theorem box11987_0_gram29_left_eq : splitChild? row11987Orientation.signs box11987_0_gram29_run0 0 0 0 7 (98308020840273) false = box11987_0_gram29_left := by decide +kernel

private def box11987_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_0_gram29_run0 0 0 0 7 (98308020840273) true).map Grid.toRows)
private def box11987_0_gram29_right : Option (Grid 12) := box11987_0_gram29_rightRows.map Grid.ofRows
private theorem box11987_0_gram29_right_eq : splitChild? row11987Orientation.signs box11987_0_gram29_run0 0 0 0 7 (98308020840273) true = box11987_0_gram29_right := by decide +kernel

private def box11987_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram29_left.bind (run row11987Orientation.signs 30 0x60b5b085b8658694b062604286b06520642060b842b686946074b054403154a0b470847064704370845074304310a074607480734271407121707130))).map Grid.toRows)
private def box11987_0_gram30_run0 : Option (Grid 12) := box11987_0_gram30_run0Rows.map Grid.ofRows
private theorem box11987_0_gram30_run0_eq : (box11987_0_gram29_left.bind (run row11987Orientation.signs 30 0x60b5b085b8658694b062604286b06520642060b842b686946074b054403154a0b470847064704370845074304310a074607480734271407121707130)) = box11987_0_gram30_run0 := by decide +kernel

private theorem box11987_0_gram30_run : box11987_0_gram29_left.bind (run row11987Orientation.signs 30 0x60b5b085b8658694b062604286b06520642060b842b686946074b054403154a0b470847064704370845074304310a074607480734271407121707130) = box11987_0_gram30_run0 :=
  box11987_0_gram30_run0_eq

def box11987_0_gram30 : Tree 12 := .close 30 0x60b5b085b8658694b062604286b06520642060b842b686946074b054403154a0b470847064704370845074304310a074607480734271407121707130
private theorem box11987_0_gram30_checked : box11987_0_gram30.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram29_left = true :=
  Tree.checkToFrom_close_eq box11987_0_gram30_run (by decide +kernel)

private def box11987_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram29_right.bind (run row11987Orientation.signs 32 0xb062604264324271403163b043a032a021a0b370a250a14071304310a0b850b8b3a863b7a38772b642b670b5b285b875a875b375b075607482a38073a2534031b470647053704370327087507430))).map Grid.toRows)
private def box11987_0_gram31_run0 : Option (Grid 12) := box11987_0_gram31_run0Rows.map Grid.ofRows
private theorem box11987_0_gram31_run0_eq : (box11987_0_gram29_right.bind (run row11987Orientation.signs 32 0xb062604264324271403163b043a032a021a0b370a250a14071304310a0b850b8b3a863b7a38772b642b670b5b285b875a875b375b075607482a38073a2534031b470647053704370327087507430)) = box11987_0_gram31_run0 := by decide +kernel

private def box11987_0_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram31_run0.bind (run row11987Orientation.signs 7 0xb062604264324271403163b043a0))).map Grid.toRows)
private def box11987_0_gram31_run32 : Option (Grid 12) := box11987_0_gram31_run32Rows.map Grid.ofRows
private theorem box11987_0_gram31_run32_eq : (box11987_0_gram31_run0.bind (run row11987Orientation.signs 7 0xb062604264324271403163b043a0)) = box11987_0_gram31_run32 := by decide +kernel

private theorem box11987_0_gram31_run : box11987_0_gram29_right.bind (run row11987Orientation.signs 39 0xb062604264324271403163b043a032a021a0b370a250a14071304310a0b850b8b3a863b7a38772b642b670b5b285b875a875b375b075607482a38073a2534031b470647053704370327087507430) = box11987_0_gram31_run32 :=
  run_from_eq row11987Orientation.signs 32 7 0xb062604264324271403163b043a032a021a0b370a250a14071304310a0b850b8b3a863b7a38772b642b670b5b285b875a875b375b075607482a38073a2534031b470647053704370327087507430 box11987_0_gram31_run0_eq (box11987_0_gram31_run32_eq)

def box11987_0_gram31 : Tree 12 := .close 39 0xb062604264324271403163b043a032a021a0b370a250a14071304310a0b850b8b3a863b7a38772b642b670b5b285b875a875b375b075607482a38073a2534031b470647053704370327087507430
private theorem box11987_0_gram31_checked : box11987_0_gram31.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram29_right = true :=
  Tree.checkToFrom_close_eq box11987_0_gram31_run (by decide +kernel)

def box11987_0_gram29 : Tree 12 := .split 13 0x76b2b27676b24310b285407182507130b27670a5b07582a0a250 0 7 (98308020840273) box11987_0_gram30 box11987_0_gram31
private theorem box11987_0_gram29_checked : box11987_0_gram29.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram28_left = true :=
  Tree.checkToFrom_split_eq box11987_0_gram29_run box11987_0_gram29_left_eq box11987_0_gram29_right_eq box11987_0_gram30_checked box11987_0_gram31_checked

private def box11987_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_0_gram28_right.bind (run row11987Orientation.signs 1 0x7150))).map Grid.toRows)
private def box11987_0_gram32_run0 : Option (Grid 12) := box11987_0_gram32_run0Rows.map Grid.ofRows
private theorem box11987_0_gram32_run0_eq : (box11987_0_gram28_right.bind (run row11987Orientation.signs 1 0x7150)) = box11987_0_gram32_run0 := by decide +kernel

private theorem box11987_0_gram32_run : box11987_0_gram28_right.bind (run row11987Orientation.signs 1 0x7150) = box11987_0_gram32_run0 :=
  box11987_0_gram32_run0_eq

def box11987_0_gram32 : Tree 12 := .close 1 0x7150
private theorem box11987_0_gram32_checked : box11987_0_gram32.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box11987_0_gram32_run (by decide +kernel)

def box11987_0_gram28 : Tree 12 := .split 9 0x42a0a250b085b875a0748073507240718750 0 5 (135377242179016) box11987_0_gram29 box11987_0_gram32
private theorem box11987_0_gram28_checked : box11987_0_gram28.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box11987_0_gram28_run box11987_0_gram28_left_eq box11987_0_gram28_right_eq box11987_0_gram29_checked box11987_0_gram32_checked

def box11987_0_gram18 : Tree 12 := .split 4 0x70a5a085b0756052 0 7 (78757540483278) box11987_0_gram19 box11987_0_gram28
private theorem box11987_0_gram18_checked : box11987_0_gram18.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11987_0_gram18_run box11987_0_gram18_left_eq box11987_0_gram18_right_eq box11987_0_gram19_checked box11987_0_gram28_checked

def box11987_0_gram0 : Tree 12 := .split 5 0x213053a8b8a542a54031 0 5 (108883598559678) box11987_0_gram1 box11987_0_gram18
private theorem box11987_0_gram0_checked : box11987_0_gram0.checkToFrom row11987Orientation.signs (fun _ => false) box11987_0_start = true :=
  Tree.checkToFrom_split_eq box11987_0_gram0_run box11987_0_gram0_left_eq box11987_0_gram0_right_eq box11987_0_gram1_checked box11987_0_gram18_checked

def box11987_0 : CoherenceTree 12 := .box box11987_0_gram0

theorem box11987_0_checked : box11987_0.withAngles row11987Pattern row11987Orientation.signs row11987Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11987Pattern) (s := row11987Orientation.signs) (cuts := row11987Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11987_0_gram0)
    box11987_0_start_eq box11987_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
