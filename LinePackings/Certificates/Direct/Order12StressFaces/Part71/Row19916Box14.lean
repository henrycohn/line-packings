module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19916 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19916_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19916Pattern row19916Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box19916_14_start : Option (Grid 12) := box19916_14_startRows.map Grid.ofRows
private theorem box19916_14_start_eq : (some (angleStart row19916Pattern row19916Cuts (208959985835573, 209329421742506))) = box19916_14_start := by decide +kernel

private def box19916_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_start.bind (run row19916Orientation.signs 6 0xb1757563a063215332602130))).map Grid.toRows)
private def box19916_14_gram0_run0 : Option (Grid 12) := box19916_14_gram0_run0Rows.map Grid.ofRows
private theorem box19916_14_gram0_run0_eq : (box19916_14_start.bind (run row19916Orientation.signs 6 0xb1757563a063215332602130)) = box19916_14_gram0_run0 := by decide +kernel

private theorem box19916_14_gram0_run : box19916_14_start.bind (run row19916Orientation.signs 6 0xb1757563a063215332602130) = box19916_14_gram0_run0 :=
  box19916_14_gram0_run0_eq

private def box19916_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram0_run0 0 0 1 9 (119053892000608) false).map Grid.toRows)
private def box19916_14_gram0_left : Option (Grid 12) := box19916_14_gram0_leftRows.map Grid.ofRows
private theorem box19916_14_gram0_left_eq : splitChild? row19916Orientation.signs box19916_14_gram0_run0 0 0 1 9 (119053892000608) false = box19916_14_gram0_left := by decide +kernel

private def box19916_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram0_run0 0 0 1 9 (119053892000608) true).map Grid.toRows)
private def box19916_14_gram0_right : Option (Grid 12) := box19916_14_gram0_rightRows.map Grid.ofRows
private theorem box19916_14_gram0_right_eq : splitChild? row19916Orientation.signs box19916_14_gram0_run0 0 0 1 9 (119053892000608) true = box19916_14_gram0_right := by decide +kernel

private def box19916_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_gram0_left.bind (run row19916Orientation.signs 6 0x21b921b5b192b29121303210))).map Grid.toRows)
private def box19916_14_gram1_run0 : Option (Grid 12) := box19916_14_gram1_run0Rows.map Grid.ofRows
private theorem box19916_14_gram1_run0_eq : (box19916_14_gram0_left.bind (run row19916Orientation.signs 6 0x21b921b5b192b29121303210)) = box19916_14_gram1_run0 := by decide +kernel

private theorem box19916_14_gram1_run : box19916_14_gram0_left.bind (run row19916Orientation.signs 6 0x21b921b5b192b29121303210) = box19916_14_gram1_run0 :=
  box19916_14_gram1_run0_eq

def box19916_14_gram1 : Tree 12 := .close 6 0x21b921b5b192b29121303210
private theorem box19916_14_gram1_checked : box19916_14_gram1.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box19916_14_gram1_run (by decide +kernel)

private def box19916_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_gram0_right.bind (run row19916Orientation.signs 20 0x50212130612032102153603221303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19916_14_gram2_run0 : Option (Grid 12) := box19916_14_gram2_run0Rows.map Grid.ofRows
private theorem box19916_14_gram2_run0_eq : (box19916_14_gram0_right.bind (run row19916Orientation.signs 20 0x50212130612032102153603221303210215321303210215321303210215321303210215321303210)) = box19916_14_gram2_run0 := by decide +kernel

private theorem box19916_14_gram2_run : box19916_14_gram0_right.bind (run row19916Orientation.signs 20 0x50212130612032102153603221303210215321303210215321303210215321303210215321303210) = box19916_14_gram2_run0 :=
  box19916_14_gram2_run0_eq

private def box19916_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram2_run0 0 0 1 8 (117249782644779) false).map Grid.toRows)
private def box19916_14_gram2_left : Option (Grid 12) := box19916_14_gram2_leftRows.map Grid.ofRows
private theorem box19916_14_gram2_left_eq : splitChild? row19916Orientation.signs box19916_14_gram2_run0 0 0 1 8 (117249782644779) false = box19916_14_gram2_left := by decide +kernel

private def box19916_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram2_run0 0 0 1 8 (117249782644779) true).map Grid.toRows)
private def box19916_14_gram2_right : Option (Grid 12) := box19916_14_gram2_rightRows.map Grid.ofRows
private theorem box19916_14_gram2_right_eq : splitChild? row19916Orientation.signs box19916_14_gram2_run0 0 0 1 8 (117249782644779) true = box19916_14_gram2_right := by decide +kernel

private theorem box19916_14_gram3_run : box19916_14_gram2_left.bind (run row19916Orientation.signs 0 0x0) = box19916_14_gram2_left :=
  run_from_zero row19916Orientation.signs 0 box19916_14_gram2_left

private def box19916_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram2_left 0 0 1 9 (164191656871557) false).map Grid.toRows)
private def box19916_14_gram3_left : Option (Grid 12) := box19916_14_gram3_leftRows.map Grid.ofRows
private theorem box19916_14_gram3_left_eq : splitChild? row19916Orientation.signs box19916_14_gram2_left 0 0 1 9 (164191656871557) false = box19916_14_gram3_left := by decide +kernel

private def box19916_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram2_left 0 0 1 9 (164191656871557) true).map Grid.toRows)
private def box19916_14_gram3_right : Option (Grid 12) := box19916_14_gram3_rightRows.map Grid.ofRows
private theorem box19916_14_gram3_right_eq : splitChild? row19916Orientation.signs box19916_14_gram2_left 0 0 1 9 (164191656871557) true = box19916_14_gram3_right := by decide +kernel

private def box19916_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_gram3_left.bind (run row19916Orientation.signs 10 0x3120216332616120603161206031612060316198))).map Grid.toRows)
private def box19916_14_gram4_run0 : Option (Grid 12) := box19916_14_gram4_run0Rows.map Grid.ofRows
private theorem box19916_14_gram4_run0_eq : (box19916_14_gram3_left.bind (run row19916Orientation.signs 10 0x3120216332616120603161206031612060316198)) = box19916_14_gram4_run0 := by decide +kernel

private theorem box19916_14_gram4_run : box19916_14_gram3_left.bind (run row19916Orientation.signs 10 0x3120216332616120603161206031612060316198) = box19916_14_gram4_run0 :=
  box19916_14_gram4_run0_eq

def box19916_14_gram4 : Tree 12 := .close 10 0x3120216332616120603161206031612060316198
private theorem box19916_14_gram4_checked : box19916_14_gram4.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box19916_14_gram4_run (by decide +kernel)

private def box19916_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_gram3_right.bind (run row19916Orientation.signs 2 0x90319381))).map Grid.toRows)
private def box19916_14_gram5_run0 : Option (Grid 12) := box19916_14_gram5_run0Rows.map Grid.ofRows
private theorem box19916_14_gram5_run0_eq : (box19916_14_gram3_right.bind (run row19916Orientation.signs 2 0x90319381)) = box19916_14_gram5_run0 := by decide +kernel

private theorem box19916_14_gram5_run : box19916_14_gram3_right.bind (run row19916Orientation.signs 2 0x90319381) = box19916_14_gram5_run0 :=
  box19916_14_gram5_run0_eq

private def box19916_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram5_run0 0 0 1 8 (74983650737726) false).map Grid.toRows)
private def box19916_14_gram5_left : Option (Grid 12) := box19916_14_gram5_leftRows.map Grid.ofRows
private theorem box19916_14_gram5_left_eq : splitChild? row19916Orientation.signs box19916_14_gram5_run0 0 0 1 8 (74983650737726) false = box19916_14_gram5_left := by decide +kernel

private def box19916_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram5_run0 0 0 1 8 (74983650737726) true).map Grid.toRows)
private def box19916_14_gram5_right : Option (Grid 12) := box19916_14_gram5_rightRows.map Grid.ofRows
private theorem box19916_14_gram5_right_eq : splitChild? row19916Orientation.signs box19916_14_gram5_run0 0 0 1 8 (74983650737726) true = box19916_14_gram5_right := by decide +kernel

private def box19916_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_gram5_left.bind (run row19916Orientation.signs 11 0x31202163326161206398938160316120609861839081))).map Grid.toRows)
private def box19916_14_gram6_run0 : Option (Grid 12) := box19916_14_gram6_run0Rows.map Grid.ofRows
private theorem box19916_14_gram6_run0_eq : (box19916_14_gram5_left.bind (run row19916Orientation.signs 11 0x31202163326161206398938160316120609861839081)) = box19916_14_gram6_run0 := by decide +kernel

private theorem box19916_14_gram6_run : box19916_14_gram5_left.bind (run row19916Orientation.signs 11 0x31202163326161206398938160316120609861839081) = box19916_14_gram6_run0 :=
  box19916_14_gram6_run0_eq

def box19916_14_gram6 : Tree 12 := .close 11 0x31202163326161206398938160316120609861839081
private theorem box19916_14_gram6_checked : box19916_14_gram6.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box19916_14_gram6_run (by decide +kernel)

private def box19916_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_gram5_right.bind (run row19916Orientation.signs 3 0x619893818031))).map Grid.toRows)
private def box19916_14_gram7_run0 : Option (Grid 12) := box19916_14_gram7_run0Rows.map Grid.ofRows
private theorem box19916_14_gram7_run0_eq : (box19916_14_gram5_right.bind (run row19916Orientation.signs 3 0x619893818031)) = box19916_14_gram7_run0 := by decide +kernel

private theorem box19916_14_gram7_run : box19916_14_gram5_right.bind (run row19916Orientation.signs 3 0x619893818031) = box19916_14_gram7_run0 :=
  box19916_14_gram7_run0_eq

private def box19916_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram7_run0 0 0 1 9 (186760539307031) false).map Grid.toRows)
private def box19916_14_gram7_left : Option (Grid 12) := box19916_14_gram7_leftRows.map Grid.ofRows
private theorem box19916_14_gram7_left_eq : splitChild? row19916Orientation.signs box19916_14_gram7_run0 0 0 1 9 (186760539307031) false = box19916_14_gram7_left := by decide +kernel

private def box19916_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram7_run0 0 0 1 9 (186760539307031) true).map Grid.toRows)
private def box19916_14_gram7_right : Option (Grid 12) := box19916_14_gram7_rightRows.map Grid.ofRows
private theorem box19916_14_gram7_right_eq : splitChild? row19916Orientation.signs box19916_14_gram7_run0 0 0 1 9 (186760539307031) true = box19916_14_gram7_right := by decide +kernel

private def box19916_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_gram7_left.bind (run row19916Orientation.signs 7 0x3120216332616120619860989031))).map Grid.toRows)
private def box19916_14_gram8_run0 : Option (Grid 12) := box19916_14_gram8_run0Rows.map Grid.ofRows
private theorem box19916_14_gram8_run0_eq : (box19916_14_gram7_left.bind (run row19916Orientation.signs 7 0x3120216332616120619860989031)) = box19916_14_gram8_run0 := by decide +kernel

private theorem box19916_14_gram8_run : box19916_14_gram7_left.bind (run row19916Orientation.signs 7 0x3120216332616120619860989031) = box19916_14_gram8_run0 :=
  box19916_14_gram8_run0_eq

def box19916_14_gram8 : Tree 12 := .close 7 0x3120216332616120619860989031
private theorem box19916_14_gram8_checked : box19916_14_gram8.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box19916_14_gram8_run (by decide +kernel)

private def box19916_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_gram7_right.bind (run row19916Orientation.signs 28 0x632121306120321061a4a19421636032a981a9416031213061203210a89661a4a1942163a981a941a980612064986098a184a08484919031))).map Grid.toRows)
private def box19916_14_gram9_run0 : Option (Grid 12) := box19916_14_gram9_run0Rows.map Grid.ofRows
private theorem box19916_14_gram9_run0_eq : (box19916_14_gram7_right.bind (run row19916Orientation.signs 28 0x632121306120321061a4a19421636032a981a9416031213061203210a89661a4a1942163a981a941a980612064986098a184a08484919031)) = box19916_14_gram9_run0 := by decide +kernel

private theorem box19916_14_gram9_run : box19916_14_gram7_right.bind (run row19916Orientation.signs 28 0x632121306120321061a4a19421636032a981a9416031213061203210a89661a4a1942163a981a941a980612064986098a184a08484919031) = box19916_14_gram9_run0 :=
  box19916_14_gram9_run0_eq

def box19916_14_gram9 : Tree 12 := .close 28 0x632121306120321061a4a19421636032a981a9416031213061203210a89661a4a1942163a981a941a980612064986098a184a08484919031
private theorem box19916_14_gram9_checked : box19916_14_gram9.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box19916_14_gram9_run (by decide +kernel)

def box19916_14_gram7 : Tree 12 := .split 3 0x619893818031 1 9 (186760539307031) box19916_14_gram8 box19916_14_gram9
private theorem box19916_14_gram7_checked : box19916_14_gram7.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box19916_14_gram7_run box19916_14_gram7_left_eq box19916_14_gram7_right_eq box19916_14_gram8_checked box19916_14_gram9_checked

def box19916_14_gram5 : Tree 12 := .split 2 0x90319381 1 8 (74983650737726) box19916_14_gram6 box19916_14_gram7
private theorem box19916_14_gram5_checked : box19916_14_gram5.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box19916_14_gram5_run box19916_14_gram5_left_eq box19916_14_gram5_right_eq box19916_14_gram6_checked box19916_14_gram7_checked

def box19916_14_gram3 : Tree 12 := .split 0 0x0 1 9 (164191656871557) box19916_14_gram4 box19916_14_gram5
private theorem box19916_14_gram3_checked : box19916_14_gram3.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box19916_14_gram3_run box19916_14_gram3_left_eq box19916_14_gram3_right_eq box19916_14_gram4_checked box19916_14_gram5_checked

private def box19916_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_gram2_right.bind (run row19916Orientation.signs 1 0xa174))).map Grid.toRows)
private def box19916_14_gram10_run0 : Option (Grid 12) := box19916_14_gram10_run0Rows.map Grid.ofRows
private theorem box19916_14_gram10_run0_eq : (box19916_14_gram2_right.bind (run row19916Orientation.signs 1 0xa174)) = box19916_14_gram10_run0 := by decide +kernel

private theorem box19916_14_gram10_run : box19916_14_gram2_right.bind (run row19916Orientation.signs 1 0xa174) = box19916_14_gram10_run0 :=
  box19916_14_gram10_run0_eq

private def box19916_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram10_run0 0 0 1 9 (164191656871557) false).map Grid.toRows)
private def box19916_14_gram10_left : Option (Grid 12) := box19916_14_gram10_leftRows.map Grid.ofRows
private theorem box19916_14_gram10_left_eq : splitChild? row19916Orientation.signs box19916_14_gram10_run0 0 0 1 9 (164191656871557) false = box19916_14_gram10_left := by decide +kernel

private def box19916_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram10_run0 0 0 1 9 (164191656871557) true).map Grid.toRows)
private def box19916_14_gram10_right : Option (Grid 12) := box19916_14_gram10_rightRows.map Grid.ofRows
private theorem box19916_14_gram10_right_eq : splitChild? row19916Orientation.signs box19916_14_gram10_run0 0 0 1 9 (164191656871557) true = box19916_14_gram10_right := by decide +kernel

private def box19916_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_gram10_left.bind (run row19916Orientation.signs 1 0xb192))).map Grid.toRows)
private def box19916_14_gram11_run0 : Option (Grid 12) := box19916_14_gram11_run0Rows.map Grid.ofRows
private theorem box19916_14_gram11_run0_eq : (box19916_14_gram10_left.bind (run row19916Orientation.signs 1 0xb192)) = box19916_14_gram11_run0 := by decide +kernel

private theorem box19916_14_gram11_run : box19916_14_gram10_left.bind (run row19916Orientation.signs 1 0xb192) = box19916_14_gram11_run0 :=
  box19916_14_gram11_run0_eq

private def box19916_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram11_run0 0 0 1 8 (155062776091582) false).map Grid.toRows)
private def box19916_14_gram11_left : Option (Grid 12) := box19916_14_gram11_leftRows.map Grid.ofRows
private theorem box19916_14_gram11_left_eq : splitChild? row19916Orientation.signs box19916_14_gram11_run0 0 0 1 8 (155062776091582) false = box19916_14_gram11_left := by decide +kernel

private def box19916_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram11_run0 0 0 1 8 (155062776091582) true).map Grid.toRows)
private def box19916_14_gram11_right : Option (Grid 12) := box19916_14_gram11_rightRows.map Grid.ofRows
private theorem box19916_14_gram11_right_eq : splitChild? row19916Orientation.signs box19916_14_gram11_run0 0 0 1 8 (155062776091582) true = box19916_14_gram11_right := by decide +kernel

private def box19916_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_gram11_left.bind (run row19916Orientation.signs 14 0x612021952193935295329541953154319231603161a8619843919381))).map Grid.toRows)
private def box19916_14_gram12_run0 : Option (Grid 12) := box19916_14_gram12_run0Rows.map Grid.ofRows
private theorem box19916_14_gram12_run0_eq : (box19916_14_gram11_left.bind (run row19916Orientation.signs 14 0x612021952193935295329541953154319231603161a8619843919381)) = box19916_14_gram12_run0 := by decide +kernel

private theorem box19916_14_gram12_run : box19916_14_gram11_left.bind (run row19916Orientation.signs 14 0x612021952193935295329541953154319231603161a8619843919381) = box19916_14_gram12_run0 :=
  box19916_14_gram12_run0_eq

def box19916_14_gram12 : Tree 12 := .close 14 0x612021952193935295329541953154319231603161a8619843919381
private theorem box19916_14_gram12_checked : box19916_14_gram12.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box19916_14_gram12_run (by decide +kernel)

private def box19916_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_gram11_right.bind (run row19916Orientation.signs 2 0x807687b1))).map Grid.toRows)
private def box19916_14_gram13_run0 : Option (Grid 12) := box19916_14_gram13_run0Rows.map Grid.ofRows
private theorem box19916_14_gram13_run0_eq : (box19916_14_gram11_right.bind (run row19916Orientation.signs 2 0x807687b1)) = box19916_14_gram13_run0 := by decide +kernel

private theorem box19916_14_gram13_run : box19916_14_gram11_right.bind (run row19916Orientation.signs 2 0x807687b1) = box19916_14_gram13_run0 :=
  box19916_14_gram13_run0_eq

def box19916_14_gram13 : Tree 12 := .close 2 0x807687b1
private theorem box19916_14_gram13_checked : box19916_14_gram13.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box19916_14_gram13_run (by decide +kernel)

def box19916_14_gram11 : Tree 12 := .split 1 0xb192 1 8 (155062776091582) box19916_14_gram12 box19916_14_gram13
private theorem box19916_14_gram11_checked : box19916_14_gram11.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box19916_14_gram11_run box19916_14_gram11_left_eq box19916_14_gram11_right_eq box19916_14_gram12_checked box19916_14_gram13_checked

private def box19916_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_gram10_right.bind (run row19916Orientation.signs 1 0x9341))).map Grid.toRows)
private def box19916_14_gram14_run0 : Option (Grid 12) := box19916_14_gram14_run0Rows.map Grid.ofRows
private theorem box19916_14_gram14_run0_eq : (box19916_14_gram10_right.bind (run row19916Orientation.signs 1 0x9341)) = box19916_14_gram14_run0 := by decide +kernel

private theorem box19916_14_gram14_run : box19916_14_gram10_right.bind (run row19916Orientation.signs 1 0x9341) = box19916_14_gram14_run0 :=
  box19916_14_gram14_run0_eq

private def box19916_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram14_run0 0 0 1 8 (159515914551832) false).map Grid.toRows)
private def box19916_14_gram14_left : Option (Grid 12) := box19916_14_gram14_leftRows.map Grid.ofRows
private theorem box19916_14_gram14_left_eq : splitChild? row19916Orientation.signs box19916_14_gram14_run0 0 0 1 8 (159515914551832) false = box19916_14_gram14_left := by decide +kernel

private def box19916_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram14_run0 0 0 1 8 (159515914551832) true).map Grid.toRows)
private def box19916_14_gram14_right : Option (Grid 12) := box19916_14_gram14_rightRows.map Grid.ofRows
private theorem box19916_14_gram14_right_eq : splitChild? row19916Orientation.signs box19916_14_gram14_run0 0 0 1 8 (159515914551832) true = box19916_14_gram14_right := by decide +kernel

private def box19916_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_gram14_left.bind (run row19916Orientation.signs 7 0x5431438190819031849193818031))).map Grid.toRows)
private def box19916_14_gram15_run0 : Option (Grid 12) := box19916_14_gram15_run0Rows.map Grid.ofRows
private theorem box19916_14_gram15_run0_eq : (box19916_14_gram14_left.bind (run row19916Orientation.signs 7 0x5431438190819031849193818031)) = box19916_14_gram15_run0 := by decide +kernel

private theorem box19916_14_gram15_run : box19916_14_gram14_left.bind (run row19916Orientation.signs 7 0x5431438190819031849193818031) = box19916_14_gram15_run0 :=
  box19916_14_gram15_run0_eq

private def box19916_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram15_run0 0 0 1 9 (186760539307031) false).map Grid.toRows)
private def box19916_14_gram15_left : Option (Grid 12) := box19916_14_gram15_leftRows.map Grid.ofRows
private theorem box19916_14_gram15_left_eq : splitChild? row19916Orientation.signs box19916_14_gram15_run0 0 0 1 9 (186760539307031) false = box19916_14_gram15_left := by decide +kernel

private def box19916_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_14_gram15_run0 0 0 1 9 (186760539307031) true).map Grid.toRows)
private def box19916_14_gram15_right : Option (Grid 12) := box19916_14_gram15_rightRows.map Grid.ofRows
private theorem box19916_14_gram15_right_eq : splitChild? row19916Orientation.signs box19916_14_gram15_run0 0 0 1 9 (186760539307031) true = box19916_14_gram15_right := by decide +kernel

private def box19916_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_gram15_left.bind (run row19916Orientation.signs 14 0x63212160215061306398619860985092935290529532938190819541))).map Grid.toRows)
private def box19916_14_gram16_run0 : Option (Grid 12) := box19916_14_gram16_run0Rows.map Grid.ofRows
private theorem box19916_14_gram16_run0_eq : (box19916_14_gram15_left.bind (run row19916Orientation.signs 14 0x63212160215061306398619860985092935290529532938190819541)) = box19916_14_gram16_run0 := by decide +kernel

private theorem box19916_14_gram16_run : box19916_14_gram15_left.bind (run row19916Orientation.signs 14 0x63212160215061306398619860985092935290529532938190819541) = box19916_14_gram16_run0 :=
  box19916_14_gram16_run0_eq

def box19916_14_gram16 : Tree 12 := .close 14 0x63212160215061306398619860985092935290529532938190819541
private theorem box19916_14_gram16_checked : box19916_14_gram16.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box19916_14_gram16_run (by decide +kernel)

private def box19916_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_gram15_right.bind (run row19916Orientation.signs 21 0xa18661a4a194a941a8418490a1949052a981a941954154319031a9806498a184a0848491439193419041))).map Grid.toRows)
private def box19916_14_gram17_run0 : Option (Grid 12) := box19916_14_gram17_run0Rows.map Grid.ofRows
private theorem box19916_14_gram17_run0_eq : (box19916_14_gram15_right.bind (run row19916Orientation.signs 21 0xa18661a4a194a941a8418490a1949052a981a941954154319031a9806498a184a0848491439193419041)) = box19916_14_gram17_run0 := by decide +kernel

private theorem box19916_14_gram17_run : box19916_14_gram15_right.bind (run row19916Orientation.signs 21 0xa18661a4a194a941a8418490a1949052a981a941954154319031a9806498a184a0848491439193419041) = box19916_14_gram17_run0 :=
  box19916_14_gram17_run0_eq

def box19916_14_gram17 : Tree 12 := .close 21 0xa18661a4a194a941a8418490a1949052a981a941954154319031a9806498a184a0848491439193419041
private theorem box19916_14_gram17_checked : box19916_14_gram17.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box19916_14_gram17_run (by decide +kernel)

def box19916_14_gram15 : Tree 12 := .split 7 0x5431438190819031849193818031 1 9 (186760539307031) box19916_14_gram16 box19916_14_gram17
private theorem box19916_14_gram15_checked : box19916_14_gram15.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box19916_14_gram15_run box19916_14_gram15_left_eq box19916_14_gram15_right_eq box19916_14_gram16_checked box19916_14_gram17_checked

private def box19916_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_14_gram14_right.bind (run row19916Orientation.signs 9 0x61a4a194a96464986187768387b184918431))).map Grid.toRows)
private def box19916_14_gram18_run0 : Option (Grid 12) := box19916_14_gram18_run0Rows.map Grid.ofRows
private theorem box19916_14_gram18_run0_eq : (box19916_14_gram14_right.bind (run row19916Orientation.signs 9 0x61a4a194a96464986187768387b184918431)) = box19916_14_gram18_run0 := by decide +kernel

private theorem box19916_14_gram18_run : box19916_14_gram14_right.bind (run row19916Orientation.signs 9 0x61a4a194a96464986187768387b184918431) = box19916_14_gram18_run0 :=
  box19916_14_gram18_run0_eq

def box19916_14_gram18 : Tree 12 := .close 9 0x61a4a194a96464986187768387b184918431
private theorem box19916_14_gram18_checked : box19916_14_gram18.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box19916_14_gram18_run (by decide +kernel)

def box19916_14_gram14 : Tree 12 := .split 1 0x9341 1 8 (159515914551832) box19916_14_gram15 box19916_14_gram18
private theorem box19916_14_gram14_checked : box19916_14_gram14.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box19916_14_gram14_run box19916_14_gram14_left_eq box19916_14_gram14_right_eq box19916_14_gram15_checked box19916_14_gram18_checked

def box19916_14_gram10 : Tree 12 := .split 1 0xa174 1 9 (164191656871557) box19916_14_gram11 box19916_14_gram14
private theorem box19916_14_gram10_checked : box19916_14_gram10.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box19916_14_gram10_run box19916_14_gram10_left_eq box19916_14_gram10_right_eq box19916_14_gram11_checked box19916_14_gram14_checked

def box19916_14_gram2 : Tree 12 := .split 20 0x50212130612032102153603221303210215321303210215321303210215321303210215321303210 1 8 (117249782644779) box19916_14_gram3 box19916_14_gram10
private theorem box19916_14_gram2_checked : box19916_14_gram2.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box19916_14_gram2_run box19916_14_gram2_left_eq box19916_14_gram2_right_eq box19916_14_gram3_checked box19916_14_gram10_checked

def box19916_14_gram0 : Tree 12 := .split 6 0xb1757563a063215332602130 1 9 (119053892000608) box19916_14_gram1 box19916_14_gram2
private theorem box19916_14_gram0_checked : box19916_14_gram0.checkToFrom row19916Orientation.signs (fun _ => false) box19916_14_start = true :=
  Tree.checkToFrom_split_eq box19916_14_gram0_run box19916_14_gram0_left_eq box19916_14_gram0_right_eq box19916_14_gram1_checked box19916_14_gram2_checked

def box19916_14 : CoherenceTree 12 := .box box19916_14_gram0

theorem box19916_14_checked : box19916_14.withAngles row19916Pattern row19916Orientation.signs row19916Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19916Pattern) (s := row19916Orientation.signs) (cuts := row19916Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box19916_14_gram0)
    box19916_14_start_eq box19916_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
