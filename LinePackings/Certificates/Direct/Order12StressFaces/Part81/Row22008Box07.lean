module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22008 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22008_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22008Pattern row22008Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box22008_7_start : Option (Grid 12) := box22008_7_startRows.map Grid.ofRows
private theorem box22008_7_start_eq : (some (angleStart row22008Pattern row22008Cuts (207112806300908, 207482242207841))) = box22008_7_start := by decide +kernel

private def box22008_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_start.bind (run row22008Orientation.signs 13 0x7185805150217120709421532130321073852153946021303210))).map Grid.toRows)
private def box22008_7_gram0_run0 : Option (Grid 12) := box22008_7_gram0_run0Rows.map Grid.ofRows
private theorem box22008_7_gram0_run0_eq : (box22008_7_start.bind (run row22008Orientation.signs 13 0x7185805150217120709421532130321073852153946021303210)) = box22008_7_gram0_run0 := by decide +kernel

private theorem box22008_7_gram0_run : box22008_7_start.bind (run row22008Orientation.signs 13 0x7185805150217120709421532130321073852153946021303210) = box22008_7_gram0_run0 :=
  box22008_7_gram0_run0_eq

private def box22008_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram0_run0 0 0 1 11 (114872357371953) false).map Grid.toRows)
private def box22008_7_gram0_left : Option (Grid 12) := box22008_7_gram0_leftRows.map Grid.ofRows
private theorem box22008_7_gram0_left_eq : splitChild? row22008Orientation.signs box22008_7_gram0_run0 0 0 1 11 (114872357371953) false = box22008_7_gram0_left := by decide +kernel

private def box22008_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram0_run0 0 0 1 11 (114872357371953) true).map Grid.toRows)
private def box22008_7_gram0_right : Option (Grid 12) := box22008_7_gram0_rightRows.map Grid.ofRows
private theorem box22008_7_gram0_right_eq : splitChild? row22008Orientation.signs box22008_7_gram0_run0 0 0 1 11 (114872357371953) true = box22008_7_gram0_right := by decide +kernel

private def box22008_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram0_left.bind (run row22008Orientation.signs 15 0x213032102153502121303210215321303210215321303210215321303210))).map Grid.toRows)
private def box22008_7_gram1_run0 : Option (Grid 12) := box22008_7_gram1_run0Rows.map Grid.ofRows
private theorem box22008_7_gram1_run0_eq : (box22008_7_gram0_left.bind (run row22008Orientation.signs 15 0x213032102153502121303210215321303210215321303210215321303210)) = box22008_7_gram1_run0 := by decide +kernel

private theorem box22008_7_gram1_run : box22008_7_gram0_left.bind (run row22008Orientation.signs 15 0x213032102153502121303210215321303210215321303210215321303210) = box22008_7_gram1_run0 :=
  box22008_7_gram1_run0_eq

private def box22008_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram1_run0 0 0 3 11 (-134665242821612) false).map Grid.toRows)
private def box22008_7_gram1_left : Option (Grid 12) := box22008_7_gram1_leftRows.map Grid.ofRows
private theorem box22008_7_gram1_left_eq : splitChild? row22008Orientation.signs box22008_7_gram1_run0 0 0 3 11 (-134665242821612) false = box22008_7_gram1_left := by decide +kernel

private def box22008_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram1_run0 0 0 3 11 (-134665242821612) true).map Grid.toRows)
private def box22008_7_gram1_right : Option (Grid 12) := box22008_7_gram1_rightRows.map Grid.ofRows
private theorem box22008_7_gram1_right_eq : splitChild? row22008Orientation.signs box22008_7_gram1_run0 0 0 3 11 (-134665242821612) true = box22008_7_gram1_right := by decide +kernel

private theorem box22008_7_gram2_run : box22008_7_gram1_left.bind (run row22008Orientation.signs 0 0x0) = box22008_7_gram1_left :=
  run_from_zero row22008Orientation.signs 0 box22008_7_gram1_left

private def box22008_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram1_left 0 0 1 11 (66947040058883) false).map Grid.toRows)
private def box22008_7_gram2_left : Option (Grid 12) := box22008_7_gram2_leftRows.map Grid.ofRows
private theorem box22008_7_gram2_left_eq : splitChild? row22008Orientation.signs box22008_7_gram1_left 0 0 1 11 (66947040058883) false = box22008_7_gram2_left := by decide +kernel

private def box22008_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram1_left 0 0 1 11 (66947040058883) true).map Grid.toRows)
private def box22008_7_gram2_right : Option (Grid 12) := box22008_7_gram2_rightRows.map Grid.ofRows
private theorem box22008_7_gram2_right_eq : splitChild? row22008Orientation.signs box22008_7_gram1_left 0 0 1 11 (66947040058883) true = box22008_7_gram2_right := by decide +kernel

private def box22008_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram2_left.bind (run row22008Orientation.signs 4 0xa2b5a5b1a1b8b251))).map Grid.toRows)
private def box22008_7_gram3_run0 : Option (Grid 12) := box22008_7_gram3_run0Rows.map Grid.ofRows
private theorem box22008_7_gram3_run0_eq : (box22008_7_gram2_left.bind (run row22008Orientation.signs 4 0xa2b5a5b1a1b8b251)) = box22008_7_gram3_run0 := by decide +kernel

private theorem box22008_7_gram3_run : box22008_7_gram2_left.bind (run row22008Orientation.signs 4 0xa2b5a5b1a1b8b251) = box22008_7_gram3_run0 :=
  box22008_7_gram3_run0_eq

private def box22008_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram3_run0 0 0 3 11 (-171073742514727) false).map Grid.toRows)
private def box22008_7_gram3_left : Option (Grid 12) := box22008_7_gram3_leftRows.map Grid.ofRows
private theorem box22008_7_gram3_left_eq : splitChild? row22008Orientation.signs box22008_7_gram3_run0 0 0 3 11 (-171073742514727) false = box22008_7_gram3_left := by decide +kernel

private def box22008_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram3_run0 0 0 3 11 (-171073742514727) true).map Grid.toRows)
private def box22008_7_gram3_right : Option (Grid 12) := box22008_7_gram3_rightRows.map Grid.ofRows
private theorem box22008_7_gram3_right_eq : splitChild? row22008Orientation.signs box22008_7_gram3_run0 0 0 3 11 (-171073742514727) true = box22008_7_gram3_right := by decide +kernel

private def box22008_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram3_left.bind (run row22008Orientation.signs 14 0xb05353212130321021b3b253b35253b1b2512130321021b3b183b253))).map Grid.toRows)
private def box22008_7_gram4_run0 : Option (Grid 12) := box22008_7_gram4_run0Rows.map Grid.ofRows
private theorem box22008_7_gram4_run0_eq : (box22008_7_gram3_left.bind (run row22008Orientation.signs 14 0xb05353212130321021b3b253b35253b1b2512130321021b3b183b253)) = box22008_7_gram4_run0 := by decide +kernel

private theorem box22008_7_gram4_run : box22008_7_gram3_left.bind (run row22008Orientation.signs 14 0xb05353212130321021b3b253b35253b1b2512130321021b3b183b253) = box22008_7_gram4_run0 :=
  box22008_7_gram4_run0_eq

def box22008_7_gram4 : Tree 12 := .close 14 0xb05353212130321021b3b253b35253b1b2512130321021b3b183b253
private theorem box22008_7_gram4_checked : box22008_7_gram4.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box22008_7_gram4_run (by decide +kernel)

private def box22008_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram3_right.bind (run row22008Orientation.signs 5 0x98a373b9a3b898b3b083))).map Grid.toRows)
private def box22008_7_gram5_run0 : Option (Grid 12) := box22008_7_gram5_run0Rows.map Grid.ofRows
private theorem box22008_7_gram5_run0_eq : (box22008_7_gram3_right.bind (run row22008Orientation.signs 5 0x98a373b9a3b898b3b083)) = box22008_7_gram5_run0 := by decide +kernel

private theorem box22008_7_gram5_run : box22008_7_gram3_right.bind (run row22008Orientation.signs 5 0x98a373b9a3b898b3b083) = box22008_7_gram5_run0 :=
  box22008_7_gram5_run0_eq

private def box22008_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram5_run0 0 0 1 11 (45132223460398) false).map Grid.toRows)
private def box22008_7_gram5_left : Option (Grid 12) := box22008_7_gram5_leftRows.map Grid.ofRows
private theorem box22008_7_gram5_left_eq : splitChild? row22008Orientation.signs box22008_7_gram5_run0 0 0 1 11 (45132223460398) false = box22008_7_gram5_left := by decide +kernel

private def box22008_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram5_run0 0 0 1 11 (45132223460398) true).map Grid.toRows)
private def box22008_7_gram5_right : Option (Grid 12) := box22008_7_gram5_rightRows.map Grid.ofRows
private theorem box22008_7_gram5_right_eq : splitChild? row22008Orientation.signs box22008_7_gram5_run0 0 0 1 11 (45132223460398) true = box22008_7_gram5_right := by decide +kernel

private def box22008_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram5_left.bind (run row22008Orientation.signs 11 0xa1b4a5b1b4a1a1b4b4a1a1b4b4a1a1b4b4a1a1b8a1b5))).map Grid.toRows)
private def box22008_7_gram6_run0 : Option (Grid 12) := box22008_7_gram6_run0Rows.map Grid.ofRows
private theorem box22008_7_gram6_run0_eq : (box22008_7_gram5_left.bind (run row22008Orientation.signs 11 0xa1b4a5b1b4a1a1b4b4a1a1b4b4a1a1b4b4a1a1b8a1b5)) = box22008_7_gram6_run0 := by decide +kernel

private theorem box22008_7_gram6_run : box22008_7_gram5_left.bind (run row22008Orientation.signs 11 0xa1b4a5b1b4a1a1b4b4a1a1b4b4a1a1b4b4a1a1b8a1b5) = box22008_7_gram6_run0 :=
  box22008_7_gram6_run0_eq

private def box22008_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram6_run0 0 0 3 11 (-152869492668170) false).map Grid.toRows)
private def box22008_7_gram6_left : Option (Grid 12) := box22008_7_gram6_leftRows.map Grid.ofRows
private theorem box22008_7_gram6_left_eq : splitChild? row22008Orientation.signs box22008_7_gram6_run0 0 0 3 11 (-152869492668170) false = box22008_7_gram6_left := by decide +kernel

private def box22008_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram6_run0 0 0 3 11 (-152869492668170) true).map Grid.toRows)
private def box22008_7_gram6_right : Option (Grid 12) := box22008_7_gram6_rightRows.map Grid.ofRows
private theorem box22008_7_gram6_right_eq : splitChild? row22008Orientation.signs box22008_7_gram6_run0 0 0 3 11 (-152869492668170) true = box22008_7_gram6_right := by decide +kernel

private def box22008_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram6_left.bind (run row22008Orientation.signs 27 0x2153b08380b12130321090a3b083215380b121303210a9b8a09898a3b083215380b121303210a3b898b3b083215353b180b1a051b031))).map Grid.toRows)
private def box22008_7_gram7_run0 : Option (Grid 12) := box22008_7_gram7_run0Rows.map Grid.ofRows
private theorem box22008_7_gram7_run0_eq : (box22008_7_gram6_left.bind (run row22008Orientation.signs 27 0x2153b08380b12130321090a3b083215380b121303210a9b8a09898a3b083215380b121303210a3b898b3b083215353b180b1a051b031)) = box22008_7_gram7_run0 := by decide +kernel

private theorem box22008_7_gram7_run : box22008_7_gram6_left.bind (run row22008Orientation.signs 27 0x2153b08380b12130321090a3b083215380b121303210a9b8a09898a3b083215380b121303210a3b898b3b083215353b180b1a051b031) = box22008_7_gram7_run0 :=
  box22008_7_gram7_run0_eq

private def box22008_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram7_run0 0 0 1 11 (34224815161156) false).map Grid.toRows)
private def box22008_7_gram7_left : Option (Grid 12) := box22008_7_gram7_leftRows.map Grid.ofRows
private theorem box22008_7_gram7_left_eq : splitChild? row22008Orientation.signs box22008_7_gram7_run0 0 0 1 11 (34224815161156) false = box22008_7_gram7_left := by decide +kernel

private def box22008_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram7_run0 0 0 1 11 (34224815161156) true).map Grid.toRows)
private def box22008_7_gram7_right : Option (Grid 12) := box22008_7_gram7_rightRows.map Grid.ofRows
private theorem box22008_7_gram7_right_eq : splitChild? row22008Orientation.signs box22008_7_gram7_run0 0 0 1 11 (34224815161156) true = box22008_7_gram7_right := by decide +kernel

private def box22008_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram7_left.bind (run row22008Orientation.signs 32 0x90a4906494a3a083a04394a243a240b1b4a1b0818031432194602130321043b8a1b8a2b5a1b581b521b5b2a392a3b083a253a5b153b180b140b1b4a1b251b03121303210))).map Grid.toRows)
private def box22008_7_gram8_run0 : Option (Grid 12) := box22008_7_gram8_run0Rows.map Grid.ofRows
private theorem box22008_7_gram8_run0_eq : (box22008_7_gram7_left.bind (run row22008Orientation.signs 32 0x90a4906494a3a083a04394a243a240b1b4a1b0818031432194602130321043b8a1b8a2b5a1b581b521b5b2a392a3b083a253a5b153b180b140b1b4a1b251b03121303210)) = box22008_7_gram8_run0 := by decide +kernel

private def box22008_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram8_run0.bind (run row22008Orientation.signs 2 0x90a49064))).map Grid.toRows)
private def box22008_7_gram8_run32 : Option (Grid 12) := box22008_7_gram8_run32Rows.map Grid.ofRows
private theorem box22008_7_gram8_run32_eq : (box22008_7_gram8_run0.bind (run row22008Orientation.signs 2 0x90a49064)) = box22008_7_gram8_run32 := by decide +kernel

private theorem box22008_7_gram8_run : box22008_7_gram7_left.bind (run row22008Orientation.signs 34 0x90a4906494a3a083a04394a243a240b1b4a1b0818031432194602130321043b8a1b8a2b5a1b581b521b5b2a392a3b083a253a5b153b180b140b1b4a1b251b03121303210) = box22008_7_gram8_run32 :=
  run_from_eq row22008Orientation.signs 32 2 0x90a4906494a3a083a04394a243a240b1b4a1b0818031432194602130321043b8a1b8a2b5a1b581b521b5b2a392a3b083a253a5b153b180b140b1b4a1b251b03121303210 box22008_7_gram8_run0_eq (box22008_7_gram8_run32_eq)

def box22008_7_gram8 : Tree 12 := .close 34 0x90a4906494a3a083a04394a243a240b1b4a1b0818031432194602130321043b8a1b8a2b5a1b581b521b5b2a392a3b083a253a5b153b180b140b1b4a1b251b03121303210
private theorem box22008_7_gram8_checked : box22008_7_gram8.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box22008_7_gram8_run (by decide +kernel)

private def box22008_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram7_right.bind (run row22008Orientation.signs 32 0x906494a390a3a04343a24031432121303210a094a06490a3a693a2532153a24343a26372a0514051a6415031432161b094a0b69094602130321043b8a1b87385a1b4a253215354b153b1b4a1b031))).map Grid.toRows)
private def box22008_7_gram9_run0 : Option (Grid 12) := box22008_7_gram9_run0Rows.map Grid.ofRows
private theorem box22008_7_gram9_run0_eq : (box22008_7_gram7_right.bind (run row22008Orientation.signs 32 0x906494a390a3a04343a24031432121303210a094a06490a3a693a2532153a24343a26372a0514051a6415031432161b094a0b69094602130321043b8a1b87385a1b4a253215354b153b1b4a1b031)) = box22008_7_gram9_run0 := by decide +kernel

private def box22008_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram9_run0.bind (run row22008Orientation.signs 7 0x906494a390a3a04343a240314321))).map Grid.toRows)
private def box22008_7_gram9_run32 : Option (Grid 12) := box22008_7_gram9_run32Rows.map Grid.ofRows
private theorem box22008_7_gram9_run32_eq : (box22008_7_gram9_run0.bind (run row22008Orientation.signs 7 0x906494a390a3a04343a240314321)) = box22008_7_gram9_run32 := by decide +kernel

private theorem box22008_7_gram9_run : box22008_7_gram7_right.bind (run row22008Orientation.signs 39 0x906494a390a3a04343a24031432121303210a094a06490a3a693a2532153a24343a26372a0514051a6415031432161b094a0b69094602130321043b8a1b87385a1b4a253215354b153b1b4a1b031) = box22008_7_gram9_run32 :=
  run_from_eq row22008Orientation.signs 32 7 0x906494a390a3a04343a24031432121303210a094a06490a3a693a2532153a24343a26372a0514051a6415031432161b094a0b69094602130321043b8a1b87385a1b4a253215354b153b1b4a1b031 box22008_7_gram9_run0_eq (box22008_7_gram9_run32_eq)

def box22008_7_gram9 : Tree 12 := .close 39 0x906494a390a3a04343a24031432121303210a094a06490a3a693a2532153a24343a26372a0514051a6415031432161b094a0b69094602130321043b8a1b87385a1b4a253215354b153b1b4a1b031
private theorem box22008_7_gram9_checked : box22008_7_gram9.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box22008_7_gram9_run (by decide +kernel)

def box22008_7_gram7 : Tree 12 := .split 27 0x2153b08380b12130321090a3b083215380b121303210a9b8a09898a3b083215380b121303210a3b898b3b083215353b180b1a051b031 1 11 (34224815161156) box22008_7_gram8 box22008_7_gram9
private theorem box22008_7_gram7_checked : box22008_7_gram7.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box22008_7_gram7_run box22008_7_gram7_left_eq box22008_7_gram7_right_eq box22008_7_gram8_checked box22008_7_gram9_checked

private def box22008_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram6_right.bind (run row22008Orientation.signs 6 0xa9b898a3a3b898b3b083a051))).map Grid.toRows)
private def box22008_7_gram10_run0 : Option (Grid 12) := box22008_7_gram10_run0Rows.map Grid.ofRows
private theorem box22008_7_gram10_run0_eq : (box22008_7_gram6_right.bind (run row22008Orientation.signs 6 0xa9b898a3a3b898b3b083a051)) = box22008_7_gram10_run0 := by decide +kernel

private theorem box22008_7_gram10_run : box22008_7_gram6_right.bind (run row22008Orientation.signs 6 0xa9b898a3a3b898b3b083a051) = box22008_7_gram10_run0 :=
  box22008_7_gram10_run0_eq

private def box22008_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram10_run0 0 0 1 11 (34224815161156) false).map Grid.toRows)
private def box22008_7_gram10_left : Option (Grid 12) := box22008_7_gram10_leftRows.map Grid.ofRows
private theorem box22008_7_gram10_left_eq : splitChild? row22008Orientation.signs box22008_7_gram10_run0 0 0 1 11 (34224815161156) false = box22008_7_gram10_left := by decide +kernel

private def box22008_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram10_run0 0 0 1 11 (34224815161156) true).map Grid.toRows)
private def box22008_7_gram10_right : Option (Grid 12) := box22008_7_gram10_rightRows.map Grid.ofRows
private theorem box22008_7_gram10_right_eq : splitChild? row22008Orientation.signs box22008_7_gram10_run0 0 0 1 11 (34224815161156) true = box22008_7_gram10_right := by decide +kernel

private def box22008_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram10_left.bind (run row22008Orientation.signs 2 0xb83181b5))).map Grid.toRows)
private def box22008_7_gram11_run0 : Option (Grid 12) := box22008_7_gram11_run0Rows.map Grid.ofRows
private theorem box22008_7_gram11_run0_eq : (box22008_7_gram10_left.bind (run row22008Orientation.signs 2 0xb83181b5)) = box22008_7_gram11_run0 := by decide +kernel

private theorem box22008_7_gram11_run : box22008_7_gram10_left.bind (run row22008Orientation.signs 2 0xb83181b5) = box22008_7_gram11_run0 :=
  box22008_7_gram11_run0_eq

def box22008_7_gram11 : Tree 12 := .close 2 0xb83181b5
private theorem box22008_7_gram11_checked : box22008_7_gram11.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box22008_7_gram11_run (by decide +kernel)

private def box22008_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram10_right.bind (run row22008Orientation.signs 25 0xa16461b0b690a690a094a06440b1b061a64161b094a0b690946061a490a3a0b140b1b4a1a690a1b8a1b490a3a0b1b4a1b031))).map Grid.toRows)
private def box22008_7_gram12_run0 : Option (Grid 12) := box22008_7_gram12_run0Rows.map Grid.ofRows
private theorem box22008_7_gram12_run0_eq : (box22008_7_gram10_right.bind (run row22008Orientation.signs 25 0xa16461b0b690a690a094a06440b1b061a64161b094a0b690946061a490a3a0b140b1b4a1a690a1b8a1b490a3a0b1b4a1b031)) = box22008_7_gram12_run0 := by decide +kernel

private theorem box22008_7_gram12_run : box22008_7_gram10_right.bind (run row22008Orientation.signs 25 0xa16461b0b690a690a094a06440b1b061a64161b094a0b690946061a490a3a0b140b1b4a1a690a1b8a1b490a3a0b1b4a1b031) = box22008_7_gram12_run0 :=
  box22008_7_gram12_run0_eq

def box22008_7_gram12 : Tree 12 := .close 25 0xa16461b0b690a690a094a06440b1b061a64161b094a0b690946061a490a3a0b140b1b4a1a690a1b8a1b490a3a0b1b4a1b031
private theorem box22008_7_gram12_checked : box22008_7_gram12.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box22008_7_gram12_run (by decide +kernel)

def box22008_7_gram10 : Tree 12 := .split 6 0xa9b898a3a3b898b3b083a051 1 11 (34224815161156) box22008_7_gram11 box22008_7_gram12
private theorem box22008_7_gram10_checked : box22008_7_gram10.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box22008_7_gram10_run box22008_7_gram10_left_eq box22008_7_gram10_right_eq box22008_7_gram11_checked box22008_7_gram12_checked

def box22008_7_gram6 : Tree 12 := .split 11 0xa1b4a5b1b4a1a1b4b4a1a1b4b4a1a1b4b4a1a1b8a1b5 3 11 (-152869492668170) box22008_7_gram7 box22008_7_gram10
private theorem box22008_7_gram6_checked : box22008_7_gram6.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box22008_7_gram6_run box22008_7_gram6_left_eq box22008_7_gram6_right_eq box22008_7_gram7_checked box22008_7_gram10_checked

private def box22008_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram5_right.bind (run row22008Orientation.signs 2 0xa5b1a1b8))).map Grid.toRows)
private def box22008_7_gram13_run0 : Option (Grid 12) := box22008_7_gram13_run0Rows.map Grid.ofRows
private theorem box22008_7_gram13_run0_eq : (box22008_7_gram5_right.bind (run row22008Orientation.signs 2 0xa5b1a1b8)) = box22008_7_gram13_run0 := by decide +kernel

private theorem box22008_7_gram13_run : box22008_7_gram5_right.bind (run row22008Orientation.signs 2 0xa5b1a1b8) = box22008_7_gram13_run0 :=
  box22008_7_gram13_run0_eq

private def box22008_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram13_run0 0 0 3 11 (-152869492668170) false).map Grid.toRows)
private def box22008_7_gram13_left : Option (Grid 12) := box22008_7_gram13_leftRows.map Grid.ofRows
private theorem box22008_7_gram13_left_eq : splitChild? row22008Orientation.signs box22008_7_gram13_run0 0 0 3 11 (-152869492668170) false = box22008_7_gram13_left := by decide +kernel

private def box22008_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram13_run0 0 0 3 11 (-152869492668170) true).map Grid.toRows)
private def box22008_7_gram13_right : Option (Grid 12) := box22008_7_gram13_rightRows.map Grid.ofRows
private theorem box22008_7_gram13_right_eq : splitChild? row22008Orientation.signs box22008_7_gram13_run0 0 0 3 11 (-152869492668170) true = box22008_7_gram13_right := by decide +kernel

private def box22008_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram13_left.bind (run row22008Orientation.signs 32 0xa64343a26372a241432163a0a690a64021303210a1b84296a094a0b394a392a390a3a19381939183a083a273a253215343a24051543150314321502194a094602130321073b9a9b8a3b843b8a098738598b391b3a0b380b39083a273a753a253215353b180b1b031))).map Grid.toRows)
private def box22008_7_gram14_run0 : Option (Grid 12) := box22008_7_gram14_run0Rows.map Grid.ofRows
private theorem box22008_7_gram14_run0_eq : (box22008_7_gram13_left.bind (run row22008Orientation.signs 32 0xa64343a26372a241432163a0a690a64021303210a1b84296a094a0b394a392a390a3a19381939183a083a273a253215343a24051543150314321502194a094602130321073b9a9b8a3b843b8a098738598b391b3a0b380b39083a273a753a253215353b180b1b031)) = box22008_7_gram14_run0 := by decide +kernel

private def box22008_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram14_run0.bind (run row22008Orientation.signs 20 0xa64343a26372a241432163a0a690a64021303210a1b84296a094a0b394a392a390a3a19381939183))).map Grid.toRows)
private def box22008_7_gram14_run32 : Option (Grid 12) := box22008_7_gram14_run32Rows.map Grid.ofRows
private theorem box22008_7_gram14_run32_eq : (box22008_7_gram14_run0.bind (run row22008Orientation.signs 20 0xa64343a26372a241432163a0a690a64021303210a1b84296a094a0b394a392a390a3a19381939183)) = box22008_7_gram14_run32 := by decide +kernel

private theorem box22008_7_gram14_run : box22008_7_gram13_left.bind (run row22008Orientation.signs 52 0xa64343a26372a241432163a0a690a64021303210a1b84296a094a0b394a392a390a3a19381939183a083a273a253215343a24051543150314321502194a094602130321073b9a9b8a3b843b8a098738598b391b3a0b380b39083a273a753a253215353b180b1b031) = box22008_7_gram14_run32 :=
  run_from_eq row22008Orientation.signs 32 20 0xa64343a26372a241432163a0a690a64021303210a1b84296a094a0b394a392a390a3a19381939183a083a273a253215343a24051543150314321502194a094602130321073b9a9b8a3b843b8a098738598b391b3a0b380b39083a273a753a253215353b180b1b031 box22008_7_gram14_run0_eq (box22008_7_gram14_run32_eq)

def box22008_7_gram14 : Tree 12 := .close 52 0xa64343a26372a241432163a0a690a64021303210a1b84296a094a0b394a392a390a3a19381939183a083a273a253215343a24051543150314321502194a094602130321073b9a9b8a3b843b8a098738598b391b3a0b380b39083a273a753a253215353b180b1b031
private theorem box22008_7_gram14_checked : box22008_7_gram14.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box22008_7_gram14_run (by decide +kernel)

private def box22008_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram13_right.bind (run row22008Orientation.signs 2 0x98a3a3b8))).map Grid.toRows)
private def box22008_7_gram15_run0 : Option (Grid 12) := box22008_7_gram15_run0Rows.map Grid.ofRows
private theorem box22008_7_gram15_run0_eq : (box22008_7_gram13_right.bind (run row22008Orientation.signs 2 0x98a3a3b8)) = box22008_7_gram15_run0 := by decide +kernel

private theorem box22008_7_gram15_run : box22008_7_gram13_right.bind (run row22008Orientation.signs 2 0x98a3a3b8) = box22008_7_gram15_run0 :=
  box22008_7_gram15_run0_eq

private def box22008_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram15_run0 0 0 1 11 (56039631759640) false).map Grid.toRows)
private def box22008_7_gram15_left : Option (Grid 12) := box22008_7_gram15_leftRows.map Grid.ofRows
private theorem box22008_7_gram15_left_eq : splitChild? row22008Orientation.signs box22008_7_gram15_run0 0 0 1 11 (56039631759640) false = box22008_7_gram15_left := by decide +kernel

private def box22008_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram15_run0 0 0 1 11 (56039631759640) true).map Grid.toRows)
private def box22008_7_gram15_right : Option (Grid 12) := box22008_7_gram15_rightRows.map Grid.ofRows
private theorem box22008_7_gram15_right_eq : splitChild? row22008Orientation.signs box22008_7_gram15_run0 0 0 1 11 (56039631759640) true = box22008_7_gram15_right := by decide +kernel

private def box22008_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram15_left.bind (run row22008Orientation.signs 4 0xb08380b1b083b031))).map Grid.toRows)
private def box22008_7_gram16_run0 : Option (Grid 12) := box22008_7_gram16_run0Rows.map Grid.ofRows
private theorem box22008_7_gram16_run0_eq : (box22008_7_gram15_left.bind (run row22008Orientation.signs 4 0xb08380b1b083b031)) = box22008_7_gram16_run0 := by decide +kernel

private theorem box22008_7_gram16_run : box22008_7_gram15_left.bind (run row22008Orientation.signs 4 0xb08380b1b083b031) = box22008_7_gram16_run0 :=
  box22008_7_gram16_run0_eq

private def box22008_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram16_run0 0 0 3 11 (-143767367744891) false).map Grid.toRows)
private def box22008_7_gram16_left : Option (Grid 12) := box22008_7_gram16_leftRows.map Grid.ofRows
private theorem box22008_7_gram16_left_eq : splitChild? row22008Orientation.signs box22008_7_gram16_run0 0 0 3 11 (-143767367744891) false = box22008_7_gram16_left := by decide +kernel

private def box22008_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram16_run0 0 0 3 11 (-143767367744891) true).map Grid.toRows)
private def box22008_7_gram16_right : Option (Grid 12) := box22008_7_gram16_rightRows.map Grid.ofRows
private theorem box22008_7_gram16_right_eq : splitChild? row22008Orientation.signs box22008_7_gram16_run0 0 0 3 11 (-143767367744891) true = box22008_7_gram16_right := by decide +kernel

private def box22008_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram16_left.bind (run row22008Orientation.signs 18 0x91a4a194a164918361b094a0b690a6909460a9b898b391b3a0b3b083a083908380b1b031))).map Grid.toRows)
private def box22008_7_gram17_run0 : Option (Grid 12) := box22008_7_gram17_run0Rows.map Grid.ofRows
private theorem box22008_7_gram17_run0_eq : (box22008_7_gram16_left.bind (run row22008Orientation.signs 18 0x91a4a194a164918361b094a0b690a6909460a9b898b391b3a0b3b083a083908380b1b031)) = box22008_7_gram17_run0 := by decide +kernel

private theorem box22008_7_gram17_run : box22008_7_gram16_left.bind (run row22008Orientation.signs 18 0x91a4a194a164918361b094a0b690a6909460a9b898b391b3a0b3b083a083908380b1b031) = box22008_7_gram17_run0 :=
  box22008_7_gram17_run0_eq

def box22008_7_gram17 : Tree 12 := .close 18 0x91a4a194a164918361b094a0b690a6909460a9b898b391b3a0b3b083a083908380b1b031
private theorem box22008_7_gram17_checked : box22008_7_gram17.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box22008_7_gram17_run (by decide +kernel)

private def box22008_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram16_right.bind (run row22008Orientation.signs 18 0x91a4a194a16461b094a0b690a69094609183a0839083a9b8a3b898b391b3a0b380b3b031))).map Grid.toRows)
private def box22008_7_gram18_run0 : Option (Grid 12) := box22008_7_gram18_run0Rows.map Grid.ofRows
private theorem box22008_7_gram18_run0_eq : (box22008_7_gram16_right.bind (run row22008Orientation.signs 18 0x91a4a194a16461b094a0b690a69094609183a0839083a9b8a3b898b391b3a0b380b3b031)) = box22008_7_gram18_run0 := by decide +kernel

private theorem box22008_7_gram18_run : box22008_7_gram16_right.bind (run row22008Orientation.signs 18 0x91a4a194a16461b094a0b690a69094609183a0839083a9b8a3b898b391b3a0b380b3b031) = box22008_7_gram18_run0 :=
  box22008_7_gram18_run0_eq

def box22008_7_gram18 : Tree 12 := .close 18 0x91a4a194a16461b094a0b690a69094609183a0839083a9b8a3b898b391b3a0b380b3b031
private theorem box22008_7_gram18_checked : box22008_7_gram18.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box22008_7_gram18_run (by decide +kernel)

def box22008_7_gram16 : Tree 12 := .split 4 0xb08380b1b083b031 3 11 (-143767367744891) box22008_7_gram17 box22008_7_gram18
private theorem box22008_7_gram16_checked : box22008_7_gram16.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box22008_7_gram16_run box22008_7_gram16_left_eq box22008_7_gram16_right_eq box22008_7_gram17_checked box22008_7_gram18_checked

private def box22008_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram15_right.bind (run row22008Orientation.signs 7 0xb6909460908380b3b08380b1b031))).map Grid.toRows)
private def box22008_7_gram19_run0 : Option (Grid 12) := box22008_7_gram19_run0Rows.map Grid.ofRows
private theorem box22008_7_gram19_run0_eq : (box22008_7_gram15_right.bind (run row22008Orientation.signs 7 0xb6909460908380b3b08380b1b031)) = box22008_7_gram19_run0 := by decide +kernel

private theorem box22008_7_gram19_run : box22008_7_gram15_right.bind (run row22008Orientation.signs 7 0xb6909460908380b3b08380b1b031) = box22008_7_gram19_run0 :=
  box22008_7_gram19_run0_eq

private def box22008_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram19_run0 0 0 3 11 (-143767367744891) false).map Grid.toRows)
private def box22008_7_gram19_left : Option (Grid 12) := box22008_7_gram19_leftRows.map Grid.ofRows
private theorem box22008_7_gram19_left_eq : splitChild? row22008Orientation.signs box22008_7_gram19_run0 0 0 3 11 (-143767367744891) false = box22008_7_gram19_left := by decide +kernel

private def box22008_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram19_run0 0 0 3 11 (-143767367744891) true).map Grid.toRows)
private def box22008_7_gram19_right : Option (Grid 12) := box22008_7_gram19_rightRows.map Grid.ofRows
private theorem box22008_7_gram19_right_eq : splitChild? row22008Orientation.signs box22008_7_gram19_run0 0 0 3 11 (-143767367744891) true = box22008_7_gram19_right := by decide +kernel

private def box22008_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram19_left.bind (run row22008Orientation.signs 21 0xa643637243b14321b4a063a0a690a6402130321043b8a098a094a9b398b3a0839083215353b180b1b031))).map Grid.toRows)
private def box22008_7_gram20_run0 : Option (Grid 12) := box22008_7_gram20_run0Rows.map Grid.ofRows
private theorem box22008_7_gram20_run0_eq : (box22008_7_gram19_left.bind (run row22008Orientation.signs 21 0xa643637243b14321b4a063a0a690a6402130321043b8a098a094a9b398b3a0839083215353b180b1b031)) = box22008_7_gram20_run0 := by decide +kernel

private theorem box22008_7_gram20_run : box22008_7_gram19_left.bind (run row22008Orientation.signs 21 0xa643637243b14321b4a063a0a690a6402130321043b8a098a094a9b398b3a0839083215353b180b1b031) = box22008_7_gram20_run0 :=
  box22008_7_gram20_run0_eq

def box22008_7_gram20 : Tree 12 := .close 21 0xa643637243b14321b4a063a0a690a6402130321043b8a098a094a9b398b3a0839083215353b180b1b031
private theorem box22008_7_gram20_checked : box22008_7_gram20.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box22008_7_gram20_run (by decide +kernel)

private def box22008_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram19_right.bind (run row22008Orientation.signs 16 0x91a4a194a164a193918361b094a0a690a9b8a3b8a09898b391b3a0b380b3b083))).map Grid.toRows)
private def box22008_7_gram21_run0 : Option (Grid 12) := box22008_7_gram21_run0Rows.map Grid.ofRows
private theorem box22008_7_gram21_run0_eq : (box22008_7_gram19_right.bind (run row22008Orientation.signs 16 0x91a4a194a164a193918361b094a0a690a9b8a3b8a09898b391b3a0b380b3b083)) = box22008_7_gram21_run0 := by decide +kernel

private theorem box22008_7_gram21_run : box22008_7_gram19_right.bind (run row22008Orientation.signs 16 0x91a4a194a164a193918361b094a0a690a9b8a3b8a09898b391b3a0b380b3b083) = box22008_7_gram21_run0 :=
  box22008_7_gram21_run0_eq

def box22008_7_gram21 : Tree 12 := .close 16 0x91a4a194a164a193918361b094a0a690a9b8a3b8a09898b391b3a0b380b3b083
private theorem box22008_7_gram21_checked : box22008_7_gram21.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box22008_7_gram21_run (by decide +kernel)

def box22008_7_gram19 : Tree 12 := .split 7 0xb6909460908380b3b08380b1b031 3 11 (-143767367744891) box22008_7_gram20 box22008_7_gram21
private theorem box22008_7_gram19_checked : box22008_7_gram19.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box22008_7_gram19_run box22008_7_gram19_left_eq box22008_7_gram19_right_eq box22008_7_gram20_checked box22008_7_gram21_checked

def box22008_7_gram15 : Tree 12 := .split 2 0x98a3a3b8 1 11 (56039631759640) box22008_7_gram16 box22008_7_gram19
private theorem box22008_7_gram15_checked : box22008_7_gram15.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box22008_7_gram15_run box22008_7_gram15_left_eq box22008_7_gram15_right_eq box22008_7_gram16_checked box22008_7_gram19_checked

def box22008_7_gram13 : Tree 12 := .split 2 0xa5b1a1b8 3 11 (-152869492668170) box22008_7_gram14 box22008_7_gram15
private theorem box22008_7_gram13_checked : box22008_7_gram13.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box22008_7_gram13_run box22008_7_gram13_left_eq box22008_7_gram13_right_eq box22008_7_gram14_checked box22008_7_gram15_checked

def box22008_7_gram5 : Tree 12 := .split 5 0x98a373b9a3b898b3b083 1 11 (45132223460398) box22008_7_gram6 box22008_7_gram13
private theorem box22008_7_gram5_checked : box22008_7_gram5.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box22008_7_gram5_run box22008_7_gram5_left_eq box22008_7_gram5_right_eq box22008_7_gram6_checked box22008_7_gram13_checked

def box22008_7_gram3 : Tree 12 := .split 4 0xa2b5a5b1a1b8b251 3 11 (-171073742514727) box22008_7_gram4 box22008_7_gram5
private theorem box22008_7_gram3_checked : box22008_7_gram3.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box22008_7_gram3_run box22008_7_gram3_left_eq box22008_7_gram3_right_eq box22008_7_gram4_checked box22008_7_gram5_checked

private def box22008_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram2_right.bind (run row22008Orientation.signs 1 0x71b5))).map Grid.toRows)
private def box22008_7_gram22_run0 : Option (Grid 12) := box22008_7_gram22_run0Rows.map Grid.ofRows
private theorem box22008_7_gram22_run0_eq : (box22008_7_gram2_right.bind (run row22008Orientation.signs 1 0x71b5)) = box22008_7_gram22_run0 := by decide +kernel

private theorem box22008_7_gram22_run : box22008_7_gram2_right.bind (run row22008Orientation.signs 1 0x71b5) = box22008_7_gram22_run0 :=
  box22008_7_gram22_run0_eq

private def box22008_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram22_run0 0 0 3 11 (-163051892770782) false).map Grid.toRows)
private def box22008_7_gram22_left : Option (Grid 12) := box22008_7_gram22_leftRows.map Grid.ofRows
private theorem box22008_7_gram22_left_eq : splitChild? row22008Orientation.signs box22008_7_gram22_run0 0 0 3 11 (-163051892770782) false = box22008_7_gram22_left := by decide +kernel

private def box22008_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram22_run0 0 0 3 11 (-163051892770782) true).map Grid.toRows)
private def box22008_7_gram22_right : Option (Grid 12) := box22008_7_gram22_rightRows.map Grid.ofRows
private theorem box22008_7_gram22_right_eq : splitChild? row22008Orientation.signs box22008_7_gram22_run0 0 0 3 11 (-163051892770782) true = box22008_7_gram22_right := by decide +kernel

private def box22008_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram22_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_7_gram23_run0 : Option (Grid 12) := box22008_7_gram23_run0Rows.map Grid.ofRows
private theorem box22008_7_gram23_run0_eq : (box22008_7_gram22_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_7_gram23_run0 := by decide +kernel

private theorem box22008_7_gram23_run : box22008_7_gram22_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_7_gram23_run0 :=
  box22008_7_gram23_run0_eq

def box22008_7_gram23 : Tree 12 := .close 1 0xb031
private theorem box22008_7_gram23_checked : box22008_7_gram23.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box22008_7_gram23_run (by decide +kernel)

private def box22008_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram22_right.bind (run row22008Orientation.signs 32 0x219691a4a1846184926494a384939283438261829481428198418241432194b0946086402130321084ba43b8b4a821b38491409186718271b490946084bab27661a44091b031b690a690b4909460b183a0839083b0318031a9b88697a1b371b3a0b398a3b19381939183b083809173b9a3b898b391b3))).map Grid.toRows)
private def box22008_7_gram24_run0 : Option (Grid 12) := box22008_7_gram24_run0Rows.map Grid.ofRows
private theorem box22008_7_gram24_run0_eq : (box22008_7_gram22_right.bind (run row22008Orientation.signs 32 0x219691a4a1846184926494a384939283438261829481428198418241432194b0946086402130321084ba43b8b4a821b38491409186718271b490946084bab27661a44091b031b690a690b4909460b183a0839083b0318031a9b88697a1b371b3a0b398a3b19381939183b083809173b9a3b898b391b3)) = box22008_7_gram24_run0 := by decide +kernel

private def box22008_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram24_run0.bind (run row22008Orientation.signs 27 0x219691a4a1846184926494a384939283438261829481428198418241432194b0946086402130321084ba43b8b4a821b3849140918671))).map Grid.toRows)
private def box22008_7_gram24_run32 : Option (Grid 12) := box22008_7_gram24_run32Rows.map Grid.ofRows
private theorem box22008_7_gram24_run32_eq : (box22008_7_gram24_run0.bind (run row22008Orientation.signs 27 0x219691a4a1846184926494a384939283438261829481428198418241432194b0946086402130321084ba43b8b4a821b3849140918671)) = box22008_7_gram24_run32 := by decide +kernel

private theorem box22008_7_gram24_run : box22008_7_gram22_right.bind (run row22008Orientation.signs 59 0x219691a4a1846184926494a384939283438261829481428198418241432194b0946086402130321084ba43b8b4a821b38491409186718271b490946084bab27661a44091b031b690a690b4909460b183a0839083b0318031a9b88697a1b371b3a0b398a3b19381939183b083809173b9a3b898b391b3) = box22008_7_gram24_run32 :=
  run_from_eq row22008Orientation.signs 32 27 0x219691a4a1846184926494a384939283438261829481428198418241432194b0946086402130321084ba43b8b4a821b38491409186718271b490946084bab27661a44091b031b690a690b4909460b183a0839083b0318031a9b88697a1b371b3a0b398a3b19381939183b083809173b9a3b898b391b3 box22008_7_gram24_run0_eq (box22008_7_gram24_run32_eq)

def box22008_7_gram24 : Tree 12 := .close 59 0x219691a4a1846184926494a384939283438261829481428198418241432194b0946086402130321084ba43b8b4a821b38491409186718271b490946084bab27661a44091b031b690a690b4909460b183a0839083b0318031a9b88697a1b371b3a0b398a3b19381939183b083809173b9a3b898b391b3
private theorem box22008_7_gram24_checked : box22008_7_gram24.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box22008_7_gram24_run (by decide +kernel)

def box22008_7_gram22 : Tree 12 := .split 1 0x71b5 3 11 (-163051892770782) box22008_7_gram23 box22008_7_gram24
private theorem box22008_7_gram22_checked : box22008_7_gram22.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box22008_7_gram22_run box22008_7_gram22_left_eq box22008_7_gram22_right_eq box22008_7_gram23_checked box22008_7_gram24_checked

def box22008_7_gram2 : Tree 12 := .split 0 0x0 1 11 (66947040058883) box22008_7_gram3 box22008_7_gram22
private theorem box22008_7_gram2_checked : box22008_7_gram2.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box22008_7_gram2_run box22008_7_gram2_left_eq box22008_7_gram2_right_eq box22008_7_gram3_checked box22008_7_gram22_checked

private def box22008_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram1_right.bind (run row22008Orientation.signs 1 0x73b8))).map Grid.toRows)
private def box22008_7_gram25_run0 : Option (Grid 12) := box22008_7_gram25_run0Rows.map Grid.ofRows
private theorem box22008_7_gram25_run0_eq : (box22008_7_gram1_right.bind (run row22008Orientation.signs 1 0x73b8)) = box22008_7_gram25_run0 := by decide +kernel

private theorem box22008_7_gram25_run : box22008_7_gram1_right.bind (run row22008Orientation.signs 1 0x73b8) = box22008_7_gram25_run0 :=
  box22008_7_gram25_run0_eq

private def box22008_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram25_run0 0 0 1 11 (69094882116933) false).map Grid.toRows)
private def box22008_7_gram25_left : Option (Grid 12) := box22008_7_gram25_leftRows.map Grid.ofRows
private theorem box22008_7_gram25_left_eq : splitChild? row22008Orientation.signs box22008_7_gram25_run0 0 0 1 11 (69094882116933) false = box22008_7_gram25_left := by decide +kernel

private def box22008_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram25_run0 0 0 1 11 (69094882116933) true).map Grid.toRows)
private def box22008_7_gram25_right : Option (Grid 12) := box22008_7_gram25_rightRows.map Grid.ofRows
private theorem box22008_7_gram25_right_eq : splitChild? row22008Orientation.signs box22008_7_gram25_run0 0 0 1 11 (69094882116933) true = box22008_7_gram25_right := by decide +kernel

private theorem box22008_7_gram26_run : box22008_7_gram25_left.bind (run row22008Orientation.signs 0 0x0) = box22008_7_gram25_left :=
  run_from_zero row22008Orientation.signs 0 box22008_7_gram25_left

private def box22008_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram25_left 0 0 3 11 (-100546448643719) false).map Grid.toRows)
private def box22008_7_gram26_left : Option (Grid 12) := box22008_7_gram26_leftRows.map Grid.ofRows
private theorem box22008_7_gram26_left_eq : splitChild? row22008Orientation.signs box22008_7_gram25_left 0 0 3 11 (-100546448643719) false = box22008_7_gram26_left := by decide +kernel

private def box22008_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram25_left 0 0 3 11 (-100546448643719) true).map Grid.toRows)
private def box22008_7_gram26_right : Option (Grid 12) := box22008_7_gram26_rightRows.map Grid.ofRows
private theorem box22008_7_gram26_right_eq : splitChild? row22008Orientation.signs box22008_7_gram25_left 0 0 3 11 (-100546448643719) true = box22008_7_gram26_right := by decide +kernel

private def box22008_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram26_left.bind (run row22008Orientation.signs 2 0xa3b8b083))).map Grid.toRows)
private def box22008_7_gram27_run0 : Option (Grid 12) := box22008_7_gram27_run0Rows.map Grid.ofRows
private theorem box22008_7_gram27_run0_eq : (box22008_7_gram26_left.bind (run row22008Orientation.signs 2 0xa3b8b083)) = box22008_7_gram27_run0 := by decide +kernel

private theorem box22008_7_gram27_run : box22008_7_gram26_left.bind (run row22008Orientation.signs 2 0xa3b8b083) = box22008_7_gram27_run0 :=
  box22008_7_gram27_run0_eq

private def box22008_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram27_run0 0 0 1 11 (46206144489423) false).map Grid.toRows)
private def box22008_7_gram27_left : Option (Grid 12) := box22008_7_gram27_leftRows.map Grid.ofRows
private theorem box22008_7_gram27_left_eq : splitChild? row22008Orientation.signs box22008_7_gram27_run0 0 0 1 11 (46206144489423) false = box22008_7_gram27_left := by decide +kernel

private def box22008_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram27_run0 0 0 1 11 (46206144489423) true).map Grid.toRows)
private def box22008_7_gram27_right : Option (Grid 12) := box22008_7_gram27_rightRows.map Grid.ofRows
private theorem box22008_7_gram27_right_eq : splitChild? row22008Orientation.signs box22008_7_gram27_run0 0 0 1 11 (46206144489423) true = box22008_7_gram27_right := by decide +kernel

private def box22008_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram27_left.bind (run row22008Orientation.signs 9 0xa253a5b1a1b891b7a2b5a1b571b3a5b1b251))).map Grid.toRows)
private def box22008_7_gram28_run0 : Option (Grid 12) := box22008_7_gram28_run0Rows.map Grid.ofRows
private theorem box22008_7_gram28_run0_eq : (box22008_7_gram27_left.bind (run row22008Orientation.signs 9 0xa253a5b1a1b891b7a2b5a1b571b3a5b1b251)) = box22008_7_gram28_run0 := by decide +kernel

private theorem box22008_7_gram28_run : box22008_7_gram27_left.bind (run row22008Orientation.signs 9 0xa253a5b1a1b891b7a2b5a1b571b3a5b1b251) = box22008_7_gram28_run0 :=
  box22008_7_gram28_run0_eq

private def box22008_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram28_run0 0 0 3 11 (-117605845732666) false).map Grid.toRows)
private def box22008_7_gram28_left : Option (Grid 12) := box22008_7_gram28_leftRows.map Grid.ofRows
private theorem box22008_7_gram28_left_eq : splitChild? row22008Orientation.signs box22008_7_gram28_run0 0 0 3 11 (-117605845732666) false = box22008_7_gram28_left := by decide +kernel

private def box22008_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram28_run0 0 0 3 11 (-117605845732666) true).map Grid.toRows)
private def box22008_7_gram28_right : Option (Grid 12) := box22008_7_gram28_rightRows.map Grid.ofRows
private theorem box22008_7_gram28_right_eq : splitChild? row22008Orientation.signs box22008_7_gram28_run0 0 0 3 11 (-117605845732666) true = box22008_7_gram28_right := by decide +kernel

private def box22008_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram28_left.bind (run row22008Orientation.signs 25 0x914343a24321946021303210429621a492a3a1939083a253a2434391805194313210a9b8a3b821a498b3a1b391b381b343a2))).map Grid.toRows)
private def box22008_7_gram29_run0 : Option (Grid 12) := box22008_7_gram29_run0Rows.map Grid.ofRows
private theorem box22008_7_gram29_run0_eq : (box22008_7_gram28_left.bind (run row22008Orientation.signs 25 0x914343a24321946021303210429621a492a3a1939083a253a2434391805194313210a9b8a3b821a498b3a1b391b381b343a2)) = box22008_7_gram29_run0 := by decide +kernel

private theorem box22008_7_gram29_run : box22008_7_gram28_left.bind (run row22008Orientation.signs 25 0x914343a24321946021303210429621a492a3a1939083a253a2434391805194313210a9b8a3b821a498b3a1b391b381b343a2) = box22008_7_gram29_run0 :=
  box22008_7_gram29_run0_eq

def box22008_7_gram29 : Tree 12 := .close 25 0x914343a24321946021303210429621a492a3a1939083a253a2434391805194313210a9b8a3b821a498b3a1b391b381b343a2
private theorem box22008_7_gram29_checked : box22008_7_gram29.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box22008_7_gram29_run (by decide +kernel)

private def box22008_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram28_right.bind (run row22008Orientation.signs 22 0x4193914343a243b1a2b1b4a1439194319460b2103210a3b8a1b421a4a1b391b390a343a2a0b1b4a1a051b031))).map Grid.toRows)
private def box22008_7_gram30_run0 : Option (Grid 12) := box22008_7_gram30_run0Rows.map Grid.ofRows
private theorem box22008_7_gram30_run0_eq : (box22008_7_gram28_right.bind (run row22008Orientation.signs 22 0x4193914343a243b1a2b1b4a1439194319460b2103210a3b8a1b421a4a1b391b390a343a2a0b1b4a1a051b031)) = box22008_7_gram30_run0 := by decide +kernel

private theorem box22008_7_gram30_run : box22008_7_gram28_right.bind (run row22008Orientation.signs 22 0x4193914343a243b1a2b1b4a1439194319460b2103210a3b8a1b421a4a1b391b390a343a2a0b1b4a1a051b031) = box22008_7_gram30_run0 :=
  box22008_7_gram30_run0_eq

def box22008_7_gram30 : Tree 12 := .close 22 0x4193914343a243b1a2b1b4a1439194319460b2103210a3b8a1b421a4a1b391b390a343a2a0b1b4a1a051b031
private theorem box22008_7_gram30_checked : box22008_7_gram30.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box22008_7_gram30_run (by decide +kernel)

def box22008_7_gram28 : Tree 12 := .split 9 0xa253a5b1a1b891b7a2b5a1b571b3a5b1b251 3 11 (-117605845732666) box22008_7_gram29 box22008_7_gram30
private theorem box22008_7_gram28_checked : box22008_7_gram28.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box22008_7_gram28_run box22008_7_gram28_left_eq box22008_7_gram28_right_eq box22008_7_gram29_checked box22008_7_gram30_checked

private def box22008_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram27_right.bind (run row22008Orientation.signs 3 0xa5b1a1b8b051))).map Grid.toRows)
private def box22008_7_gram31_run0 : Option (Grid 12) := box22008_7_gram31_run0Rows.map Grid.ofRows
private theorem box22008_7_gram31_run0_eq : (box22008_7_gram27_right.bind (run row22008Orientation.signs 3 0xa5b1a1b8b051)) = box22008_7_gram31_run0 := by decide +kernel

private theorem box22008_7_gram31_run : box22008_7_gram27_right.bind (run row22008Orientation.signs 3 0xa5b1a1b8b051) = box22008_7_gram31_run0 :=
  box22008_7_gram31_run0_eq

private def box22008_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram31_run0 0 0 3 11 (-117605845732666) false).map Grid.toRows)
private def box22008_7_gram31_left : Option (Grid 12) := box22008_7_gram31_leftRows.map Grid.ofRows
private theorem box22008_7_gram31_left_eq : splitChild? row22008Orientation.signs box22008_7_gram31_run0 0 0 3 11 (-117605845732666) false = box22008_7_gram31_left := by decide +kernel

private def box22008_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram31_run0 0 0 3 11 (-117605845732666) true).map Grid.toRows)
private def box22008_7_gram31_right : Option (Grid 12) := box22008_7_gram31_rightRows.map Grid.ofRows
private theorem box22008_7_gram31_right_eq : splitChild? row22008Orientation.signs box22008_7_gram31_run0 0 0 3 11 (-117605845732666) true = box22008_7_gram31_right := by decide +kernel

private def box22008_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram31_left.bind (run row22008Orientation.signs 6 0xa273a253a9b8a3b898b3a7b3))).map Grid.toRows)
private def box22008_7_gram32_run0 : Option (Grid 12) := box22008_7_gram32_run0Rows.map Grid.ofRows
private theorem box22008_7_gram32_run0_eq : (box22008_7_gram31_left.bind (run row22008Orientation.signs 6 0xa273a253a9b8a3b898b3a7b3)) = box22008_7_gram32_run0 := by decide +kernel

private theorem box22008_7_gram32_run : box22008_7_gram31_left.bind (run row22008Orientation.signs 6 0xa273a253a9b8a3b898b3a7b3) = box22008_7_gram32_run0 :=
  box22008_7_gram32_run0_eq

private def box22008_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram32_run0 0 0 1 11 (57650513303178) false).map Grid.toRows)
private def box22008_7_gram32_left : Option (Grid 12) := box22008_7_gram32_leftRows.map Grid.ofRows
private theorem box22008_7_gram32_left_eq : splitChild? row22008Orientation.signs box22008_7_gram32_run0 0 0 1 11 (57650513303178) false = box22008_7_gram32_left := by decide +kernel

private def box22008_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram32_run0 0 0 1 11 (57650513303178) true).map Grid.toRows)
private def box22008_7_gram32_right : Option (Grid 12) := box22008_7_gram32_rightRows.map Grid.ofRows
private theorem box22008_7_gram32_right_eq : splitChild? row22008Orientation.signs box22008_7_gram32_run0 0 0 1 11 (57650513303178) true = box22008_7_gram32_right := by decide +kernel

private def box22008_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram32_left.bind (run row22008Orientation.signs 14 0x90a4a0b3a0b140b1b4a0b4909460a1b8a0b3a083908380b1b051b031))).map Grid.toRows)
private def box22008_7_gram33_run0 : Option (Grid 12) := box22008_7_gram33_run0Rows.map Grid.ofRows
private theorem box22008_7_gram33_run0_eq : (box22008_7_gram32_left.bind (run row22008Orientation.signs 14 0x90a4a0b3a0b140b1b4a0b4909460a1b8a0b3a083908380b1b051b031)) = box22008_7_gram33_run0 := by decide +kernel

private theorem box22008_7_gram33_run : box22008_7_gram32_left.bind (run row22008Orientation.signs 14 0x90a4a0b3a0b140b1b4a0b4909460a1b8a0b3a083908380b1b051b031) = box22008_7_gram33_run0 :=
  box22008_7_gram33_run0_eq

def box22008_7_gram33 : Tree 12 := .close 14 0x90a4a0b3a0b140b1b4a0b4909460a1b8a0b3a083908380b1b051b031
private theorem box22008_7_gram33_checked : box22008_7_gram33.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box22008_7_gram33_run (by decide +kernel)

private def box22008_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram32_right.bind (run row22008Orientation.signs 32 0xb094b064b4a3432143b043a0b49094602130321021a4a094a253a5b1a0b140b1b4a1b06161a4a16461b0b690a690b4909460a0b3b083a0839083a1b880b3b08380b1b051))).map Grid.toRows)
private def box22008_7_gram34_run0 : Option (Grid 12) := box22008_7_gram34_run0Rows.map Grid.ofRows
private theorem box22008_7_gram34_run0_eq : (box22008_7_gram32_right.bind (run row22008Orientation.signs 32 0xb094b064b4a3432143b043a0b49094602130321021a4a094a253a5b1a0b140b1b4a1b06161a4a16461b0b690a690b4909460a0b3b083a0839083a1b880b3b08380b1b051)) = box22008_7_gram34_run0 := by decide +kernel

private def box22008_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram34_run0.bind (run row22008Orientation.signs 2 0xb094b064))).map Grid.toRows)
private def box22008_7_gram34_run32 : Option (Grid 12) := box22008_7_gram34_run32Rows.map Grid.ofRows
private theorem box22008_7_gram34_run32_eq : (box22008_7_gram34_run0.bind (run row22008Orientation.signs 2 0xb094b064)) = box22008_7_gram34_run32 := by decide +kernel

private theorem box22008_7_gram34_run : box22008_7_gram32_right.bind (run row22008Orientation.signs 34 0xb094b064b4a3432143b043a0b49094602130321021a4a094a253a5b1a0b140b1b4a1b06161a4a16461b0b690a690b4909460a0b3b083a0839083a1b880b3b08380b1b051) = box22008_7_gram34_run32 :=
  run_from_eq row22008Orientation.signs 32 2 0xb094b064b4a3432143b043a0b49094602130321021a4a094a253a5b1a0b140b1b4a1b06161a4a16461b0b690a690b4909460a0b3b083a0839083a1b880b3b08380b1b051 box22008_7_gram34_run0_eq (box22008_7_gram34_run32_eq)

def box22008_7_gram34 : Tree 12 := .close 34 0xb094b064b4a3432143b043a0b49094602130321021a4a094a253a5b1a0b140b1b4a1b06161a4a16461b0b690a690b4909460a0b3b083a0839083a1b880b3b08380b1b051
private theorem box22008_7_gram34_checked : box22008_7_gram34.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box22008_7_gram34_run (by decide +kernel)

def box22008_7_gram32 : Tree 12 := .split 6 0xa273a253a9b8a3b898b3a7b3 1 11 (57650513303178) box22008_7_gram33 box22008_7_gram34
private theorem box22008_7_gram32_checked : box22008_7_gram32.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box22008_7_gram32_run box22008_7_gram32_left_eq box22008_7_gram32_right_eq box22008_7_gram33_checked box22008_7_gram34_checked

private def box22008_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram31_right.bind (run row22008Orientation.signs 22 0x5042543243b140b1b4a154a14391a1b5a5b391b3a19350b1508191b0a9b8a3b898b391b381b390b380b3b031))).map Grid.toRows)
private def box22008_7_gram35_run0 : Option (Grid 12) := box22008_7_gram35_run0Rows.map Grid.ofRows
private theorem box22008_7_gram35_run0_eq : (box22008_7_gram31_right.bind (run row22008Orientation.signs 22 0x5042543243b140b1b4a154a14391a1b5a5b391b3a19350b1508191b0a9b8a3b898b391b381b390b380b3b031)) = box22008_7_gram35_run0 := by decide +kernel

private theorem box22008_7_gram35_run : box22008_7_gram31_right.bind (run row22008Orientation.signs 22 0x5042543243b140b1b4a154a14391a1b5a5b391b3a19350b1508191b0a9b8a3b898b391b381b390b380b3b031) = box22008_7_gram35_run0 :=
  box22008_7_gram35_run0_eq

def box22008_7_gram35 : Tree 12 := .close 22 0x5042543243b140b1b4a154a14391a1b5a5b391b3a19350b1508191b0a9b8a3b898b391b381b390b380b3b031
private theorem box22008_7_gram35_checked : box22008_7_gram35.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box22008_7_gram35_run (by decide +kernel)

def box22008_7_gram31 : Tree 12 := .split 3 0xa5b1a1b8b051 3 11 (-117605845732666) box22008_7_gram32 box22008_7_gram35
private theorem box22008_7_gram31_checked : box22008_7_gram31.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box22008_7_gram31_run box22008_7_gram31_left_eq box22008_7_gram31_right_eq box22008_7_gram32_checked box22008_7_gram35_checked

def box22008_7_gram27 : Tree 12 := .split 2 0xa3b8b083 1 11 (46206144489423) box22008_7_gram28 box22008_7_gram31
private theorem box22008_7_gram27_checked : box22008_7_gram27.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box22008_7_gram27_run box22008_7_gram27_left_eq box22008_7_gram27_right_eq box22008_7_gram28_checked box22008_7_gram31_checked

private def box22008_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram26_right.bind (run row22008Orientation.signs 3 0x73b5b37575b3))).map Grid.toRows)
private def box22008_7_gram36_run0 : Option (Grid 12) := box22008_7_gram36_run0Rows.map Grid.ofRows
private theorem box22008_7_gram36_run0_eq : (box22008_7_gram26_right.bind (run row22008Orientation.signs 3 0x73b5b37575b3)) = box22008_7_gram36_run0 := by decide +kernel

private theorem box22008_7_gram36_run : box22008_7_gram26_right.bind (run row22008Orientation.signs 3 0x73b5b37575b3) = box22008_7_gram36_run0 :=
  box22008_7_gram36_run0_eq

def box22008_7_gram36 : Tree 12 := .close 3 0x73b5b37575b3
private theorem box22008_7_gram36_checked : box22008_7_gram36.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box22008_7_gram36_run (by decide +kernel)

def box22008_7_gram26 : Tree 12 := .split 0 0x0 3 11 (-100546448643719) box22008_7_gram27 box22008_7_gram36
private theorem box22008_7_gram26_checked : box22008_7_gram26.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box22008_7_gram26_run box22008_7_gram26_left_eq box22008_7_gram26_right_eq box22008_7_gram27_checked box22008_7_gram36_checked

private def box22008_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram25_right.bind (run row22008Orientation.signs 2 0x71b871b5))).map Grid.toRows)
private def box22008_7_gram37_run0 : Option (Grid 12) := box22008_7_gram37_run0Rows.map Grid.ofRows
private theorem box22008_7_gram37_run0_eq : (box22008_7_gram25_right.bind (run row22008Orientation.signs 2 0x71b871b5)) = box22008_7_gram37_run0 := by decide +kernel

private theorem box22008_7_gram37_run : box22008_7_gram25_right.bind (run row22008Orientation.signs 2 0x71b871b5) = box22008_7_gram37_run0 :=
  box22008_7_gram37_run0_eq

private def box22008_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram37_run0 0 0 3 11 (-100744183615012) false).map Grid.toRows)
private def box22008_7_gram37_left : Option (Grid 12) := box22008_7_gram37_leftRows.map Grid.ofRows
private theorem box22008_7_gram37_left_eq : splitChild? row22008Orientation.signs box22008_7_gram37_run0 0 0 3 11 (-100744183615012) false = box22008_7_gram37_left := by decide +kernel

private def box22008_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram37_run0 0 0 3 11 (-100744183615012) true).map Grid.toRows)
private def box22008_7_gram37_right : Option (Grid 12) := box22008_7_gram37_rightRows.map Grid.ofRows
private theorem box22008_7_gram37_right_eq : splitChild? row22008Orientation.signs box22008_7_gram37_run0 0 0 3 11 (-100744183615012) true = box22008_7_gram37_right := by decide +kernel

private def box22008_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram37_left.bind (run row22008Orientation.signs 4 0xa283a3b8a587a7b3))).map Grid.toRows)
private def box22008_7_gram38_run0 : Option (Grid 12) := box22008_7_gram38_run0Rows.map Grid.ofRows
private theorem box22008_7_gram38_run0_eq : (box22008_7_gram37_left.bind (run row22008Orientation.signs 4 0xa283a3b8a587a7b3)) = box22008_7_gram38_run0 := by decide +kernel

private theorem box22008_7_gram38_run : box22008_7_gram37_left.bind (run row22008Orientation.signs 4 0xa283a3b8a587a7b3) = box22008_7_gram38_run0 :=
  box22008_7_gram38_run0_eq

private def box22008_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram38_run0 0 0 1 11 (91983619744443) false).map Grid.toRows)
private def box22008_7_gram38_left : Option (Grid 12) := box22008_7_gram38_leftRows.map Grid.ofRows
private theorem box22008_7_gram38_left_eq : splitChild? row22008Orientation.signs box22008_7_gram38_run0 0 0 1 11 (91983619744443) false = box22008_7_gram38_left := by decide +kernel

private def box22008_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram38_run0 0 0 1 11 (91983619744443) true).map Grid.toRows)
private def box22008_7_gram38_right : Option (Grid 12) := box22008_7_gram38_rightRows.map Grid.ofRows
private theorem box22008_7_gram38_right_eq : splitChild? row22008Orientation.signs box22008_7_gram38_run0 0 0 1 11 (91983619744443) true = box22008_7_gram38_right := by decide +kernel

private def box22008_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram38_left.bind (run row22008Orientation.signs 2 0xa1b8b051))).map Grid.toRows)
private def box22008_7_gram39_run0 : Option (Grid 12) := box22008_7_gram39_run0Rows.map Grid.ofRows
private theorem box22008_7_gram39_run0_eq : (box22008_7_gram38_left.bind (run row22008Orientation.signs 2 0xa1b8b051)) = box22008_7_gram39_run0 := by decide +kernel

private theorem box22008_7_gram39_run : box22008_7_gram38_left.bind (run row22008Orientation.signs 2 0xa1b8b051) = box22008_7_gram39_run0 :=
  box22008_7_gram39_run0_eq

private def box22008_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram39_run0 0 0 3 11 (-117704713218312) false).map Grid.toRows)
private def box22008_7_gram39_left : Option (Grid 12) := box22008_7_gram39_leftRows.map Grid.ofRows
private theorem box22008_7_gram39_left_eq : splitChild? row22008Orientation.signs box22008_7_gram39_run0 0 0 3 11 (-117704713218312) false = box22008_7_gram39_left := by decide +kernel

private def box22008_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram39_run0 0 0 3 11 (-117704713218312) true).map Grid.toRows)
private def box22008_7_gram39_right : Option (Grid 12) := box22008_7_gram39_rightRows.map Grid.ofRows
private theorem box22008_7_gram39_right_eq : splitChild? row22008Orientation.signs box22008_7_gram39_run0 0 0 3 11 (-117704713218312) true = box22008_7_gram39_right := by decide +kernel

private def box22008_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram39_left.bind (run row22008Orientation.signs 28 0x84bab4a8618484bab4a884bab4a884bab4a884ba61a4b690a690b4909460b083a0839083a0b380b3b08380919183a9b8a3b8869798b391b3))).map Grid.toRows)
private def box22008_7_gram40_run0 : Option (Grid 12) := box22008_7_gram40_run0Rows.map Grid.ofRows
private theorem box22008_7_gram40_run0_eq : (box22008_7_gram39_left.bind (run row22008Orientation.signs 28 0x84bab4a8618484bab4a884bab4a884bab4a884ba61a4b690a690b4909460b083a0839083a0b380b3b08380919183a9b8a3b8869798b391b3)) = box22008_7_gram40_run0 := by decide +kernel

private theorem box22008_7_gram40_run : box22008_7_gram39_left.bind (run row22008Orientation.signs 28 0x84bab4a8618484bab4a884bab4a884bab4a884ba61a4b690a690b4909460b083a0839083a0b380b3b08380919183a9b8a3b8869798b391b3) = box22008_7_gram40_run0 :=
  box22008_7_gram40_run0_eq

private def box22008_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram40_run0 0 0 1 11 (80539250930688) false).map Grid.toRows)
private def box22008_7_gram40_left : Option (Grid 12) := box22008_7_gram40_leftRows.map Grid.ofRows
private theorem box22008_7_gram40_left_eq : splitChild? row22008Orientation.signs box22008_7_gram40_run0 0 0 1 11 (80539250930688) false = box22008_7_gram40_left := by decide +kernel

private def box22008_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_7_gram40_run0 0 0 1 11 (80539250930688) true).map Grid.toRows)
private def box22008_7_gram40_right : Option (Grid 12) := box22008_7_gram40_rightRows.map Grid.ofRows
private theorem box22008_7_gram40_right_eq : splitChild? row22008Orientation.signs box22008_7_gram40_run0 0 0 1 11 (80539250930688) true = box22008_7_gram40_right := by decide +kernel

private def box22008_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram40_left.bind (run row22008Orientation.signs 22 0x3120219691a461a4a194a16492a3a273a25394a0a790a690a0949460a09770b6a0839083a1b880b3b05161b0))).map Grid.toRows)
private def box22008_7_gram41_run0 : Option (Grid 12) := box22008_7_gram41_run0Rows.map Grid.ofRows
private theorem box22008_7_gram41_run0_eq : (box22008_7_gram40_left.bind (run row22008Orientation.signs 22 0x3120219691a461a4a194a16492a3a273a25394a0a790a690a0949460a09770b6a0839083a1b880b3b05161b0)) = box22008_7_gram41_run0 := by decide +kernel

private theorem box22008_7_gram41_run : box22008_7_gram40_left.bind (run row22008Orientation.signs 22 0x3120219691a461a4a194a16492a3a273a25394a0a790a690a0949460a09770b6a0839083a1b880b3b05161b0) = box22008_7_gram41_run0 :=
  box22008_7_gram41_run0_eq

def box22008_7_gram41 : Tree 12 := .close 22 0x3120219691a461a4a194a16492a3a273a25394a0a790a690a0949460a09770b6a0839083a1b880b3b05161b0
private theorem box22008_7_gram41_checked : box22008_7_gram41.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box22008_7_gram41_run (by decide +kernel)

private def box22008_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram40_right.bind (run row22008Orientation.signs 32 0xa26442a3a253a243a5b15371a6414321a690a19021303210a1b891b761b7a0972196a0946184a0b392a38193a0839083a273a253a5b175b173b143914091b781948186715371b69084baa7b8b4a891b761b771b56184a1b391b371b380b3b7818671b031))).map Grid.toRows)
private def box22008_7_gram42_run0 : Option (Grid 12) := box22008_7_gram42_run0Rows.map Grid.ofRows
private theorem box22008_7_gram42_run0_eq : (box22008_7_gram40_right.bind (run row22008Orientation.signs 32 0xa26442a3a253a243a5b15371a6414321a690a19021303210a1b891b761b7a0972196a0946184a0b392a38193a0839083a273a253a5b175b173b143914091b781948186715371b69084baa7b8b4a891b761b771b56184a1b391b371b380b3b7818671b031)) = box22008_7_gram42_run0 := by decide +kernel

private def box22008_7_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram42_run0.bind (run row22008Orientation.signs 18 0xa26442a3a253a243a5b15371a6414321a690a19021303210a1b891b761b7a0972196a094))).map Grid.toRows)
private def box22008_7_gram42_run32 : Option (Grid 12) := box22008_7_gram42_run32Rows.map Grid.ofRows
private theorem box22008_7_gram42_run32_eq : (box22008_7_gram42_run0.bind (run row22008Orientation.signs 18 0xa26442a3a253a243a5b15371a6414321a690a19021303210a1b891b761b7a0972196a094)) = box22008_7_gram42_run32 := by decide +kernel

private theorem box22008_7_gram42_run : box22008_7_gram40_right.bind (run row22008Orientation.signs 50 0xa26442a3a253a243a5b15371a6414321a690a19021303210a1b891b761b7a0972196a0946184a0b392a38193a0839083a273a253a5b175b173b143914091b781948186715371b69084baa7b8b4a891b761b771b56184a1b391b371b380b3b7818671b031) = box22008_7_gram42_run32 :=
  run_from_eq row22008Orientation.signs 32 18 0xa26442a3a253a243a5b15371a6414321a690a19021303210a1b891b761b7a0972196a0946184a0b392a38193a0839083a273a253a5b175b173b143914091b781948186715371b69084baa7b8b4a891b761b771b56184a1b391b371b380b3b7818671b031 box22008_7_gram42_run0_eq (box22008_7_gram42_run32_eq)

def box22008_7_gram42 : Tree 12 := .close 50 0xa26442a3a253a243a5b15371a6414321a690a19021303210a1b891b761b7a0972196a0946184a0b392a38193a0839083a273a253a5b175b173b143914091b781948186715371b69084baa7b8b4a891b761b771b56184a1b391b371b380b3b7818671b031
private theorem box22008_7_gram42_checked : box22008_7_gram42.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box22008_7_gram42_run (by decide +kernel)

def box22008_7_gram40 : Tree 12 := .split 28 0x84bab4a8618484bab4a884bab4a884bab4a884ba61a4b690a690b4909460b083a0839083a0b380b3b08380919183a9b8a3b8869798b391b3 1 11 (80539250930688) box22008_7_gram41 box22008_7_gram42
private theorem box22008_7_gram40_checked : box22008_7_gram40.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box22008_7_gram40_run box22008_7_gram40_left_eq box22008_7_gram40_right_eq box22008_7_gram41_checked box22008_7_gram42_checked

private def box22008_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram39_right.bind (run row22008Orientation.signs 30 0xa04343a2a342a042403143212130321021a4a0b3b083a273a25343a25371a0512130321080b9a1b5a5b375b39083a273a25321535371a3b873b898b3))).map Grid.toRows)
private def box22008_7_gram43_run0 : Option (Grid 12) := box22008_7_gram43_run0Rows.map Grid.ofRows
private theorem box22008_7_gram43_run0_eq : (box22008_7_gram39_right.bind (run row22008Orientation.signs 30 0xa04343a2a342a042403143212130321021a4a0b3b083a273a25343a25371a0512130321080b9a1b5a5b375b39083a273a25321535371a3b873b898b3)) = box22008_7_gram43_run0 := by decide +kernel

private theorem box22008_7_gram43_run : box22008_7_gram39_right.bind (run row22008Orientation.signs 30 0xa04343a2a342a042403143212130321021a4a0b3b083a273a25343a25371a0512130321080b9a1b5a5b375b39083a273a25321535371a3b873b898b3) = box22008_7_gram43_run0 :=
  box22008_7_gram43_run0_eq

def box22008_7_gram43 : Tree 12 := .close 30 0xa04343a2a342a042403143212130321021a4a0b3b083a273a25343a25371a0512130321080b9a1b5a5b375b39083a273a25321535371a3b873b898b3
private theorem box22008_7_gram43_checked : box22008_7_gram43.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram39_right = true :=
  Tree.checkToFrom_close_eq box22008_7_gram43_run (by decide +kernel)

def box22008_7_gram39 : Tree 12 := .split 2 0xa1b8b051 3 11 (-117704713218312) box22008_7_gram40 box22008_7_gram43
private theorem box22008_7_gram39_checked : box22008_7_gram39.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram38_left = true :=
  Tree.checkToFrom_split_eq box22008_7_gram39_run box22008_7_gram39_left_eq box22008_7_gram39_right_eq box22008_7_gram40_checked box22008_7_gram43_checked

private def box22008_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram38_right.bind (run row22008Orientation.signs 31 0xa253a24343525342a5b154b1b4a1b42143213210a1b8a1b781b7b275b175217521a4a273a253a5b175b1b78143815371b271a1b871b881b771b5a7b3b781))).map Grid.toRows)
private def box22008_7_gram44_run0 : Option (Grid 12) := box22008_7_gram44_run0Rows.map Grid.ofRows
private theorem box22008_7_gram44_run0_eq : (box22008_7_gram38_right.bind (run row22008Orientation.signs 31 0xa253a24343525342a5b154b1b4a1b42143213210a1b8a1b781b7b275b175217521a4a273a253a5b175b1b78143815371b271a1b871b881b771b5a7b3b781)) = box22008_7_gram44_run0 := by decide +kernel

private theorem box22008_7_gram44_run : box22008_7_gram38_right.bind (run row22008Orientation.signs 31 0xa253a24343525342a5b154b1b4a1b42143213210a1b8a1b781b7b275b175217521a4a273a253a5b175b1b78143815371b271a1b871b881b771b5a7b3b781) = box22008_7_gram44_run0 :=
  box22008_7_gram44_run0_eq

def box22008_7_gram44 : Tree 12 := .close 31 0xa253a24343525342a5b154b1b4a1b42143213210a1b8a1b781b7b275b175217521a4a273a253a5b175b1b78143815371b271a1b871b881b771b5a7b3b781
private theorem box22008_7_gram44_checked : box22008_7_gram44.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box22008_7_gram44_run (by decide +kernel)

def box22008_7_gram38 : Tree 12 := .split 4 0xa283a3b8a587a7b3 1 11 (91983619744443) box22008_7_gram39 box22008_7_gram44
private theorem box22008_7_gram38_checked : box22008_7_gram38.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box22008_7_gram38_run box22008_7_gram38_left_eq box22008_7_gram38_right_eq box22008_7_gram39_checked box22008_7_gram44_checked

private def box22008_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram37_right.bind (run row22008Orientation.signs 3 0x73b5b37575b3))).map Grid.toRows)
private def box22008_7_gram45_run0 : Option (Grid 12) := box22008_7_gram45_run0Rows.map Grid.ofRows
private theorem box22008_7_gram45_run0_eq : (box22008_7_gram37_right.bind (run row22008Orientation.signs 3 0x73b5b37575b3)) = box22008_7_gram45_run0 := by decide +kernel

private theorem box22008_7_gram45_run : box22008_7_gram37_right.bind (run row22008Orientation.signs 3 0x73b5b37575b3) = box22008_7_gram45_run0 :=
  box22008_7_gram45_run0_eq

def box22008_7_gram45 : Tree 12 := .close 3 0x73b5b37575b3
private theorem box22008_7_gram45_checked : box22008_7_gram45.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box22008_7_gram45_run (by decide +kernel)

def box22008_7_gram37 : Tree 12 := .split 2 0x71b871b5 3 11 (-100744183615012) box22008_7_gram38 box22008_7_gram45
private theorem box22008_7_gram37_checked : box22008_7_gram37.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box22008_7_gram37_run box22008_7_gram37_left_eq box22008_7_gram37_right_eq box22008_7_gram38_checked box22008_7_gram45_checked

def box22008_7_gram25 : Tree 12 := .split 1 0x73b8 1 11 (69094882116933) box22008_7_gram26 box22008_7_gram37
private theorem box22008_7_gram25_checked : box22008_7_gram25.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box22008_7_gram25_run box22008_7_gram25_left_eq box22008_7_gram25_right_eq box22008_7_gram26_checked box22008_7_gram37_checked

def box22008_7_gram1 : Tree 12 := .split 15 0x213032102153502121303210215321303210215321303210215321303210 3 11 (-134665242821612) box22008_7_gram2 box22008_7_gram25
private theorem box22008_7_gram1_checked : box22008_7_gram1.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box22008_7_gram1_run box22008_7_gram1_left_eq box22008_7_gram1_right_eq box22008_7_gram2_checked box22008_7_gram25_checked

private def box22008_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_7_gram0_right.bind (run row22008Orientation.signs 2 0xb18771b5))).map Grid.toRows)
private def box22008_7_gram46_run0 : Option (Grid 12) := box22008_7_gram46_run0Rows.map Grid.ofRows
private theorem box22008_7_gram46_run0_eq : (box22008_7_gram0_right.bind (run row22008Orientation.signs 2 0xb18771b5)) = box22008_7_gram46_run0 := by decide +kernel

private theorem box22008_7_gram46_run : box22008_7_gram0_right.bind (run row22008Orientation.signs 2 0xb18771b5) = box22008_7_gram46_run0 :=
  box22008_7_gram46_run0_eq

def box22008_7_gram46 : Tree 12 := .close 2 0xb18771b5
private theorem box22008_7_gram46_checked : box22008_7_gram46.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box22008_7_gram46_run (by decide +kernel)

def box22008_7_gram0 : Tree 12 := .split 13 0x7185805150217120709421532130321073852153946021303210 1 11 (114872357371953) box22008_7_gram1 box22008_7_gram46
private theorem box22008_7_gram0_checked : box22008_7_gram0.checkToFrom row22008Orientation.signs (fun _ => false) box22008_7_start = true :=
  Tree.checkToFrom_split_eq box22008_7_gram0_run box22008_7_gram0_left_eq box22008_7_gram0_right_eq box22008_7_gram1_checked box22008_7_gram46_checked

def box22008_7 : CoherenceTree 12 := .box box22008_7_gram0

theorem box22008_7_checked : box22008_7.withAngles row22008Pattern row22008Orientation.signs row22008Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22008Pattern) (s := row22008Orientation.signs) (cuts := row22008Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box22008_7_gram0)
    box22008_7_start_eq box22008_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
