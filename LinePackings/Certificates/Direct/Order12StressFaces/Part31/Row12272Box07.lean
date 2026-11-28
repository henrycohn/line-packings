module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12272 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12272_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12272Pattern row12272Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12272_7_start : Option (Grid 12) := box12272_7_startRows.map Grid.ofRows
private theorem box12272_7_start_eq : (some (angleStart row12272Pattern row12272Cuts (206373934487043, 206743370393976))) = box12272_7_start := by decide +kernel

private def box12272_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_start.bind (run row12272Orientation.signs 13 0x90412130321091a4a19421303210a2b591a4a041403121303210))).map Grid.toRows)
private def box12272_7_gram0_run0 : Option (Grid 12) := box12272_7_gram0_run0Rows.map Grid.ofRows
private theorem box12272_7_gram0_run0_eq : (box12272_7_start.bind (run row12272Orientation.signs 13 0x90412130321091a4a19421303210a2b591a4a041403121303210)) = box12272_7_gram0_run0 := by decide +kernel

private theorem box12272_7_gram0_run : box12272_7_start.bind (run row12272Orientation.signs 13 0x90412130321091a4a19421303210a2b591a4a041403121303210) = box12272_7_gram0_run0 :=
  box12272_7_gram0_run0_eq

private def box12272_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram0_run0 0 0 0 9 (-24856891728057) false).map Grid.toRows)
private def box12272_7_gram0_left : Option (Grid 12) := box12272_7_gram0_leftRows.map Grid.ofRows
private theorem box12272_7_gram0_left_eq : splitChild? row12272Orientation.signs box12272_7_gram0_run0 0 0 0 9 (-24856891728057) false = box12272_7_gram0_left := by decide +kernel

private def box12272_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram0_run0 0 0 0 9 (-24856891728057) true).map Grid.toRows)
private def box12272_7_gram0_right : Option (Grid 12) := box12272_7_gram0_rightRows.map Grid.ofRows
private theorem box12272_7_gram0_right_eq : splitChild? row12272Orientation.signs box12272_7_gram0_run0 0 0 0 9 (-24856891728057) true = box12272_7_gram0_right := by decide +kernel

private theorem box12272_7_gram1_run : box12272_7_gram0_left.bind (run row12272Orientation.signs 0 0x0) = box12272_7_gram0_left :=
  run_from_zero row12272Orientation.signs 0 box12272_7_gram0_left

private def box12272_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram0_left 0 0 0 9 (-111089282272276) false).map Grid.toRows)
private def box12272_7_gram1_left : Option (Grid 12) := box12272_7_gram1_leftRows.map Grid.ofRows
private theorem box12272_7_gram1_left_eq : splitChild? row12272Orientation.signs box12272_7_gram0_left 0 0 0 9 (-111089282272276) false = box12272_7_gram1_left := by decide +kernel

private def box12272_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram0_left 0 0 0 9 (-111089282272276) true).map Grid.toRows)
private def box12272_7_gram1_right : Option (Grid 12) := box12272_7_gram1_rightRows.map Grid.ofRows
private theorem box12272_7_gram1_right_eq : splitChild? row12272Orientation.signs box12272_7_gram0_left 0 0 0 9 (-111089282272276) true = box12272_7_gram1_right := by decide +kernel

private def box12272_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram1_left.bind (run row12272Orientation.signs 1 0xa098))).map Grid.toRows)
private def box12272_7_gram2_run0 : Option (Grid 12) := box12272_7_gram2_run0Rows.map Grid.ofRows
private theorem box12272_7_gram2_run0_eq : (box12272_7_gram1_left.bind (run row12272Orientation.signs 1 0xa098)) = box12272_7_gram2_run0 := by decide +kernel

private theorem box12272_7_gram2_run : box12272_7_gram1_left.bind (run row12272Orientation.signs 1 0xa098) = box12272_7_gram2_run0 :=
  box12272_7_gram2_run0_eq

private def box12272_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram2_run0 0 0 1 9 (86702370399419) false).map Grid.toRows)
private def box12272_7_gram2_left : Option (Grid 12) := box12272_7_gram2_leftRows.map Grid.ofRows
private theorem box12272_7_gram2_left_eq : splitChild? row12272Orientation.signs box12272_7_gram2_run0 0 0 1 9 (86702370399419) false = box12272_7_gram2_left := by decide +kernel

private def box12272_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram2_run0 0 0 1 9 (86702370399419) true).map Grid.toRows)
private def box12272_7_gram2_right : Option (Grid 12) := box12272_7_gram2_rightRows.map Grid.ofRows
private theorem box12272_7_gram2_right_eq : splitChild? row12272Orientation.signs box12272_7_gram2_run0 0 0 1 9 (86702370399419) true = box12272_7_gram2_right := by decide +kernel

private def box12272_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram2_left.bind (run row12272Orientation.signs 2 0x61949310))).map Grid.toRows)
private def box12272_7_gram3_run0 : Option (Grid 12) := box12272_7_gram3_run0Rows.map Grid.ofRows
private theorem box12272_7_gram3_run0_eq : (box12272_7_gram2_left.bind (run row12272Orientation.signs 2 0x61949310)) = box12272_7_gram3_run0 := by decide +kernel

private theorem box12272_7_gram3_run : box12272_7_gram2_left.bind (run row12272Orientation.signs 2 0x61949310) = box12272_7_gram3_run0 :=
  box12272_7_gram3_run0_eq

private def box12272_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram3_run0 0 0 1 2 (86702370399419) false).map Grid.toRows)
private def box12272_7_gram3_left : Option (Grid 12) := box12272_7_gram3_leftRows.map Grid.ofRows
private theorem box12272_7_gram3_left_eq : splitChild? row12272Orientation.signs box12272_7_gram3_run0 0 0 1 2 (86702370399419) false = box12272_7_gram3_left := by decide +kernel

private def box12272_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram3_run0 0 0 1 2 (86702370399419) true).map Grid.toRows)
private def box12272_7_gram3_right : Option (Grid 12) := box12272_7_gram3_rightRows.map Grid.ofRows
private theorem box12272_7_gram3_right_eq : splitChild? row12272Orientation.signs box12272_7_gram3_run0 0 0 1 2 (86702370399419) true = box12272_7_gram3_right := by decide +kernel

private def box12272_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram3_left.bind (run row12272Orientation.signs 2 0x61203210))).map Grid.toRows)
private def box12272_7_gram4_run0 : Option (Grid 12) := box12272_7_gram4_run0Rows.map Grid.ofRows
private theorem box12272_7_gram4_run0_eq : (box12272_7_gram3_left.bind (run row12272Orientation.signs 2 0x61203210)) = box12272_7_gram4_run0 := by decide +kernel

private theorem box12272_7_gram4_run : box12272_7_gram3_left.bind (run row12272Orientation.signs 2 0x61203210) = box12272_7_gram4_run0 :=
  box12272_7_gram4_run0_eq

private def box12272_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram4_run0 0 0 0 9 (-143909698791658) false).map Grid.toRows)
private def box12272_7_gram4_left : Option (Grid 12) := box12272_7_gram4_leftRows.map Grid.ofRows
private theorem box12272_7_gram4_left_eq : splitChild? row12272Orientation.signs box12272_7_gram4_run0 0 0 0 9 (-143909698791658) false = box12272_7_gram4_left := by decide +kernel

private def box12272_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram4_run0 0 0 0 9 (-143909698791658) true).map Grid.toRows)
private def box12272_7_gram4_right : Option (Grid 12) := box12272_7_gram4_rightRows.map Grid.ofRows
private theorem box12272_7_gram4_right_eq : splitChild? row12272Orientation.signs box12272_7_gram4_run0 0 0 0 9 (-143909698791658) true = box12272_7_gram4_right := by decide +kernel

private def box12272_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram4_left.bind (run row12272Orientation.signs 4 0x9062923193106094))).map Grid.toRows)
private def box12272_7_gram5_run0 : Option (Grid 12) := box12272_7_gram5_run0Rows.map Grid.ofRows
private theorem box12272_7_gram5_run0_eq : (box12272_7_gram4_left.bind (run row12272Orientation.signs 4 0x9062923193106094)) = box12272_7_gram5_run0 := by decide +kernel

private theorem box12272_7_gram5_run : box12272_7_gram4_left.bind (run row12272Orientation.signs 4 0x9062923193106094) = box12272_7_gram5_run0 :=
  box12272_7_gram5_run0_eq

def box12272_7_gram5 : Tree 12 := .close 4 0x9062923193106094
private theorem box12272_7_gram5_checked : box12272_7_gram5.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box12272_7_gram5_run (by decide +kernel)

private def box12272_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram4_right.bind (run row12272Orientation.signs 2 0x431040a9))).map Grid.toRows)
private def box12272_7_gram6_run0 : Option (Grid 12) := box12272_7_gram6_run0Rows.map Grid.ofRows
private theorem box12272_7_gram6_run0_eq : (box12272_7_gram4_right.bind (run row12272Orientation.signs 2 0x431040a9)) = box12272_7_gram6_run0 := by decide +kernel

private theorem box12272_7_gram6_run : box12272_7_gram4_right.bind (run row12272Orientation.signs 2 0x431040a9) = box12272_7_gram6_run0 :=
  box12272_7_gram6_run0_eq

private def box12272_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram6_run0 0 0 1 9 (53924485936099) false).map Grid.toRows)
private def box12272_7_gram6_left : Option (Grid 12) := box12272_7_gram6_leftRows.map Grid.ofRows
private theorem box12272_7_gram6_left_eq : splitChild? row12272Orientation.signs box12272_7_gram6_run0 0 0 1 9 (53924485936099) false = box12272_7_gram6_left := by decide +kernel

private def box12272_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram6_run0 0 0 1 9 (53924485936099) true).map Grid.toRows)
private def box12272_7_gram6_right : Option (Grid 12) := box12272_7_gram6_rightRows.map Grid.ofRows
private theorem box12272_7_gram6_right_eq : splitChild? row12272Orientation.signs box12272_7_gram6_run0 0 0 1 9 (53924485936099) true = box12272_7_gram6_right := by decide +kernel

private def box12272_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram6_left.bind (run row12272Orientation.signs 17 0x32102196619232919341923121304310329193414031431040314310403161944391))).map Grid.toRows)
private def box12272_7_gram7_run0 : Option (Grid 12) := box12272_7_gram7_run0Rows.map Grid.ofRows
private theorem box12272_7_gram7_run0_eq : (box12272_7_gram6_left.bind (run row12272Orientation.signs 17 0x32102196619232919341923121304310329193414031431040314310403161944391)) = box12272_7_gram7_run0 := by decide +kernel

private theorem box12272_7_gram7_run : box12272_7_gram6_left.bind (run row12272Orientation.signs 17 0x32102196619232919341923121304310329193414031431040314310403161944391) = box12272_7_gram7_run0 :=
  box12272_7_gram7_run0_eq

def box12272_7_gram7 : Tree 12 := .close 17 0x32102196619232919341923121304310329193414031431040314310403161944391
private theorem box12272_7_gram7_checked : box12272_7_gram7.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box12272_7_gram7_run (by decide +kernel)

private def box12272_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram6_right.bind (run row12272Orientation.signs 6 0x61a9a693a391a394a1949310))).map Grid.toRows)
private def box12272_7_gram8_run0 : Option (Grid 12) := box12272_7_gram8_run0Rows.map Grid.ofRows
private theorem box12272_7_gram8_run0_eq : (box12272_7_gram6_right.bind (run row12272Orientation.signs 6 0x61a9a693a391a394a1949310)) = box12272_7_gram8_run0 := by decide +kernel

private theorem box12272_7_gram8_run : box12272_7_gram6_right.bind (run row12272Orientation.signs 6 0x61a9a693a391a394a1949310) = box12272_7_gram8_run0 :=
  box12272_7_gram8_run0_eq

private def box12272_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram8_run0 0 0 1 2 (53924485936099) false).map Grid.toRows)
private def box12272_7_gram8_left : Option (Grid 12) := box12272_7_gram8_leftRows.map Grid.ofRows
private theorem box12272_7_gram8_left_eq : splitChild? row12272Orientation.signs box12272_7_gram8_run0 0 0 1 2 (53924485936099) false = box12272_7_gram8_left := by decide +kernel

private def box12272_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram8_run0 0 0 1 2 (53924485936099) true).map Grid.toRows)
private def box12272_7_gram8_right : Option (Grid 12) := box12272_7_gram8_rightRows.map Grid.ofRows
private theorem box12272_7_gram8_right_eq : splitChild? row12272Orientation.signs box12272_7_gram8_run0 0 0 1 2 (53924485936099) true = box12272_7_gram8_right := by decide +kernel

private def box12272_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram8_left.bind (run row12272Orientation.signs 5 0x716272a1a29192313210))).map Grid.toRows)
private def box12272_7_gram9_run0 : Option (Grid 12) := box12272_7_gram9_run0Rows.map Grid.ofRows
private theorem box12272_7_gram9_run0_eq : (box12272_7_gram8_left.bind (run row12272Orientation.signs 5 0x716272a1a29192313210)) = box12272_7_gram9_run0 := by decide +kernel

private theorem box12272_7_gram9_run : box12272_7_gram8_left.bind (run row12272Orientation.signs 5 0x716272a1a29192313210) = box12272_7_gram9_run0 :=
  box12272_7_gram9_run0_eq

def box12272_7_gram9 : Tree 12 := .close 5 0x716272a1a29192313210
private theorem box12272_7_gram9_checked : box12272_7_gram9.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box12272_7_gram9_run (by decide +kernel)

private def box12272_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram8_right.bind (run row12272Orientation.signs 4 0x9062603292313210))).map Grid.toRows)
private def box12272_7_gram10_run0 : Option (Grid 12) := box12272_7_gram10_run0Rows.map Grid.ofRows
private theorem box12272_7_gram10_run0_eq : (box12272_7_gram8_right.bind (run row12272Orientation.signs 4 0x9062603292313210)) = box12272_7_gram10_run0 := by decide +kernel

private theorem box12272_7_gram10_run : box12272_7_gram8_right.bind (run row12272Orientation.signs 4 0x9062603292313210) = box12272_7_gram10_run0 :=
  box12272_7_gram10_run0_eq

def box12272_7_gram10 : Tree 12 := .close 4 0x9062603292313210
private theorem box12272_7_gram10_checked : box12272_7_gram10.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box12272_7_gram10_run (by decide +kernel)

def box12272_7_gram8 : Tree 12 := .split 6 0x61a9a693a391a394a1949310 1 2 (53924485936099) box12272_7_gram9 box12272_7_gram10
private theorem box12272_7_gram8_checked : box12272_7_gram8.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box12272_7_gram8_run box12272_7_gram8_left_eq box12272_7_gram8_right_eq box12272_7_gram9_checked box12272_7_gram10_checked

def box12272_7_gram6 : Tree 12 := .split 2 0x431040a9 1 9 (53924485936099) box12272_7_gram7 box12272_7_gram8
private theorem box12272_7_gram6_checked : box12272_7_gram6.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box12272_7_gram6_run box12272_7_gram6_left_eq box12272_7_gram6_right_eq box12272_7_gram7_checked box12272_7_gram8_checked

def box12272_7_gram4 : Tree 12 := .split 2 0x61203210 0 9 (-143909698791658) box12272_7_gram5 box12272_7_gram6
private theorem box12272_7_gram4_checked : box12272_7_gram4.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box12272_7_gram4_run box12272_7_gram4_left_eq box12272_7_gram4_right_eq box12272_7_gram5_checked box12272_7_gram6_checked

private def box12272_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram3_right.bind (run row12272Orientation.signs 5 0x90626032923121303210))).map Grid.toRows)
private def box12272_7_gram11_run0 : Option (Grid 12) := box12272_7_gram11_run0Rows.map Grid.ofRows
private theorem box12272_7_gram11_run0_eq : (box12272_7_gram3_right.bind (run row12272Orientation.signs 5 0x90626032923121303210)) = box12272_7_gram11_run0 := by decide +kernel

private theorem box12272_7_gram11_run : box12272_7_gram3_right.bind (run row12272Orientation.signs 5 0x90626032923121303210) = box12272_7_gram11_run0 :=
  box12272_7_gram11_run0_eq

def box12272_7_gram11 : Tree 12 := .close 5 0x90626032923121303210
private theorem box12272_7_gram11_checked : box12272_7_gram11.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box12272_7_gram11_run (by decide +kernel)

def box12272_7_gram3 : Tree 12 := .split 2 0x61949310 1 2 (86702370399419) box12272_7_gram4 box12272_7_gram11
private theorem box12272_7_gram3_checked : box12272_7_gram3.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box12272_7_gram3_run box12272_7_gram3_left_eq box12272_7_gram3_right_eq box12272_7_gram4_checked box12272_7_gram11_checked

private def box12272_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram2_right.bind (run row12272Orientation.signs 32 0x6321619032602160634061a960a9a0966394409343916091a67163716190931061a991a4a194a693a093a39160916371903161a991a4a194a693a391931091a4a394a194619443919031931091a4a194))).map Grid.toRows)
private def box12272_7_gram12_run0 : Option (Grid 12) := box12272_7_gram12_run0Rows.map Grid.ofRows
private theorem box12272_7_gram12_run0_eq : (box12272_7_gram2_right.bind (run row12272Orientation.signs 32 0x6321619032602160634061a960a9a0966394409343916091a67163716190931061a991a4a194a693a093a39160916371903161a991a4a194a693a391931091a4a394a194619443919031931091a4a194)) = box12272_7_gram12_run0 := by decide +kernel

private def box12272_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram12_run0.bind (run row12272Orientation.signs 8 0x6321619032602160634061a960a9a096))).map Grid.toRows)
private def box12272_7_gram12_run32 : Option (Grid 12) := box12272_7_gram12_run32Rows.map Grid.ofRows
private theorem box12272_7_gram12_run32_eq : (box12272_7_gram12_run0.bind (run row12272Orientation.signs 8 0x6321619032602160634061a960a9a096)) = box12272_7_gram12_run32 := by decide +kernel

private theorem box12272_7_gram12_run : box12272_7_gram2_right.bind (run row12272Orientation.signs 40 0x6321619032602160634061a960a9a0966394409343916091a67163716190931061a991a4a194a693a093a39160916371903161a991a4a194a693a391931091a4a394a194619443919031931091a4a194) = box12272_7_gram12_run32 :=
  run_from_eq row12272Orientation.signs 32 8 0x6321619032602160634061a960a9a0966394409343916091a67163716190931061a991a4a194a693a093a39160916371903161a991a4a194a693a391931091a4a394a194619443919031931091a4a194 box12272_7_gram12_run0_eq (box12272_7_gram12_run32_eq)

def box12272_7_gram12 : Tree 12 := .close 40 0x6321619032602160634061a960a9a0966394409343916091a67163716190931061a991a4a194a693a093a39160916371903161a991a4a194a693a391931091a4a394a194619443919031931091a4a194
private theorem box12272_7_gram12_checked : box12272_7_gram12.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box12272_7_gram12_run (by decide +kernel)

def box12272_7_gram2 : Tree 12 := .split 1 0xa098 1 9 (86702370399419) box12272_7_gram3 box12272_7_gram12
private theorem box12272_7_gram2_checked : box12272_7_gram2.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box12272_7_gram2_run box12272_7_gram2_left_eq box12272_7_gram2_right_eq box12272_7_gram3_checked box12272_7_gram12_checked

private theorem box12272_7_gram13_run : box12272_7_gram1_right.bind (run row12272Orientation.signs 0 0x0) = box12272_7_gram1_right :=
  run_from_zero row12272Orientation.signs 0 box12272_7_gram1_right

private def box12272_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram1_right 0 0 1 9 (86702370399419) false).map Grid.toRows)
private def box12272_7_gram13_left : Option (Grid 12) := box12272_7_gram13_leftRows.map Grid.ofRows
private theorem box12272_7_gram13_left_eq : splitChild? row12272Orientation.signs box12272_7_gram1_right 0 0 1 9 (86702370399419) false = box12272_7_gram13_left := by decide +kernel

private def box12272_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram1_right 0 0 1 9 (86702370399419) true).map Grid.toRows)
private def box12272_7_gram13_right : Option (Grid 12) := box12272_7_gram13_rightRows.map Grid.ofRows
private theorem box12272_7_gram13_right_eq : splitChild? row12272Orientation.signs box12272_7_gram1_right 0 0 1 9 (86702370399419) true = box12272_7_gram13_right := by decide +kernel

private def box12272_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram13_left.bind (run row12272Orientation.signs 7 0x403143104031a194619443919371))).map Grid.toRows)
private def box12272_7_gram14_run0 : Option (Grid 12) := box12272_7_gram14_run0Rows.map Grid.ofRows
private theorem box12272_7_gram14_run0_eq : (box12272_7_gram13_left.bind (run row12272Orientation.signs 7 0x403143104031a194619443919371)) = box12272_7_gram14_run0 := by decide +kernel

private theorem box12272_7_gram14_run : box12272_7_gram13_left.bind (run row12272Orientation.signs 7 0x403143104031a194619443919371) = box12272_7_gram14_run0 :=
  box12272_7_gram14_run0_eq

private def box12272_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram14_run0 0 0 1 2 (86702370399419) false).map Grid.toRows)
private def box12272_7_gram14_left : Option (Grid 12) := box12272_7_gram14_leftRows.map Grid.ofRows
private theorem box12272_7_gram14_left_eq : splitChild? row12272Orientation.signs box12272_7_gram14_run0 0 0 1 2 (86702370399419) false = box12272_7_gram14_left := by decide +kernel

private def box12272_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram14_run0 0 0 1 2 (86702370399419) true).map Grid.toRows)
private def box12272_7_gram14_right : Option (Grid 12) := box12272_7_gram14_rightRows.map Grid.ofRows
private theorem box12272_7_gram14_right_eq : splitChild? row12272Orientation.signs box12272_7_gram14_run0 0 0 1 2 (86702370399419) true = box12272_7_gram14_right := by decide +kernel

private def box12272_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram14_left.bind (run row12272Orientation.signs 2 0x61204310))).map Grid.toRows)
private def box12272_7_gram15_run0 : Option (Grid 12) := box12272_7_gram15_run0Rows.map Grid.ofRows
private theorem box12272_7_gram15_run0_eq : (box12272_7_gram14_left.bind (run row12272Orientation.signs 2 0x61204310)) = box12272_7_gram15_run0 := by decide +kernel

private theorem box12272_7_gram15_run : box12272_7_gram14_left.bind (run row12272Orientation.signs 2 0x61204310) = box12272_7_gram15_run0 :=
  box12272_7_gram15_run0_eq

private def box12272_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram15_run0 0 0 0 9 (-67973087000167) false).map Grid.toRows)
private def box12272_7_gram15_left : Option (Grid 12) := box12272_7_gram15_leftRows.map Grid.ofRows
private theorem box12272_7_gram15_left_eq : splitChild? row12272Orientation.signs box12272_7_gram15_run0 0 0 0 9 (-67973087000167) false = box12272_7_gram15_left := by decide +kernel

private def box12272_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram15_run0 0 0 0 9 (-67973087000167) true).map Grid.toRows)
private def box12272_7_gram15_right : Option (Grid 12) := box12272_7_gram15_rightRows.map Grid.ofRows
private theorem box12272_7_gram15_right_eq : splitChild? row12272Orientation.signs box12272_7_gram15_run0 0 0 0 9 (-67973087000167) true = box12272_7_gram15_right := by decide +kernel

private def box12272_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram15_left.bind (run row12272Orientation.signs 1 0xa098))).map Grid.toRows)
private def box12272_7_gram16_run0 : Option (Grid 12) := box12272_7_gram16_run0Rows.map Grid.ofRows
private theorem box12272_7_gram16_run0_eq : (box12272_7_gram15_left.bind (run row12272Orientation.signs 1 0xa098)) = box12272_7_gram16_run0 := by decide +kernel

private theorem box12272_7_gram16_run : box12272_7_gram15_left.bind (run row12272Orientation.signs 1 0xa098) = box12272_7_gram16_run0 :=
  box12272_7_gram16_run0_eq

private def box12272_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram16_run0 0 0 1 9 (53924485936099) false).map Grid.toRows)
private def box12272_7_gram16_left : Option (Grid 12) := box12272_7_gram16_leftRows.map Grid.ofRows
private theorem box12272_7_gram16_left_eq : splitChild? row12272Orientation.signs box12272_7_gram16_run0 0 0 1 9 (53924485936099) false = box12272_7_gram16_left := by decide +kernel

private def box12272_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram16_run0 0 0 1 9 (53924485936099) true).map Grid.toRows)
private def box12272_7_gram16_right : Option (Grid 12) := box12272_7_gram16_rightRows.map Grid.ofRows
private theorem box12272_7_gram16_right_eq : splitChild? row12272Orientation.signs box12272_7_gram16_run0 0 0 1 9 (53924485936099) true = box12272_7_gram16_right := by decide +kernel

private def box12272_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram16_left.bind (run row12272Orientation.signs 16 0x1073719270627291709192717261729692717296619470939371927197319310))).map Grid.toRows)
private def box12272_7_gram17_run0 : Option (Grid 12) := box12272_7_gram17_run0Rows.map Grid.ofRows
private theorem box12272_7_gram17_run0_eq : (box12272_7_gram16_left.bind (run row12272Orientation.signs 16 0x1073719270627291709192717261729692717296619470939371927197319310)) = box12272_7_gram17_run0 := by decide +kernel

private theorem box12272_7_gram17_run : box12272_7_gram16_left.bind (run row12272Orientation.signs 16 0x1073719270627291709192717261729692717296619470939371927197319310) = box12272_7_gram17_run0 :=
  box12272_7_gram17_run0_eq

def box12272_7_gram17 : Tree 12 := .close 16 0x1073719270627291709192717261729692717296619470939371927197319310
private theorem box12272_7_gram17_checked : box12272_7_gram17.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box12272_7_gram17_run (by decide +kernel)

private def box12272_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram16_right.bind (run row12272Orientation.signs 6 0xa3414310a2914031a1944391))).map Grid.toRows)
private def box12272_7_gram18_run0 : Option (Grid 12) := box12272_7_gram18_run0Rows.map Grid.ofRows
private theorem box12272_7_gram18_run0_eq : (box12272_7_gram16_right.bind (run row12272Orientation.signs 6 0xa3414310a2914031a1944391)) = box12272_7_gram18_run0 := by decide +kernel

private theorem box12272_7_gram18_run : box12272_7_gram16_right.bind (run row12272Orientation.signs 6 0xa3414310a2914031a1944391) = box12272_7_gram18_run0 :=
  box12272_7_gram18_run0_eq

private def box12272_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram18_run0 0 0 1 2 (53924485936099) false).map Grid.toRows)
private def box12272_7_gram18_left : Option (Grid 12) := box12272_7_gram18_leftRows.map Grid.ofRows
private theorem box12272_7_gram18_left_eq : splitChild? row12272Orientation.signs box12272_7_gram18_run0 0 0 1 2 (53924485936099) false = box12272_7_gram18_left := by decide +kernel

private def box12272_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram18_run0 0 0 1 2 (53924485936099) true).map Grid.toRows)
private def box12272_7_gram18_right : Option (Grid 12) := box12272_7_gram18_rightRows.map Grid.ofRows
private theorem box12272_7_gram18_right_eq : splitChild? row12272Orientation.signs box12272_7_gram18_run0 0 0 1 2 (53924485936099) true = box12272_7_gram18_right := by decide +kernel

private def box12272_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram18_left.bind (run row12272Orientation.signs 12 0x72a1a2919271726161a9a6939731a32193216120a2103210))).map Grid.toRows)
private def box12272_7_gram19_run0 : Option (Grid 12) := box12272_7_gram19_run0Rows.map Grid.ofRows
private theorem box12272_7_gram19_run0_eq : (box12272_7_gram18_left.bind (run row12272Orientation.signs 12 0x72a1a2919271726161a9a6939731a32193216120a2103210)) = box12272_7_gram19_run0 := by decide +kernel

private theorem box12272_7_gram19_run : box12272_7_gram18_left.bind (run row12272Orientation.signs 12 0x72a1a2919271726161a9a6939731a32193216120a2103210) = box12272_7_gram19_run0 :=
  box12272_7_gram19_run0_eq

def box12272_7_gram19 : Tree 12 := .close 12 0x72a1a2919271726161a9a6939731a32193216120a2103210
private theorem box12272_7_gram19_checked : box12272_7_gram19.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box12272_7_gram19_run (by decide +kernel)

private def box12272_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram18_right.bind (run row12272Orientation.signs 13 0x72919761726197316120931061a9a693906260329231a3213210))).map Grid.toRows)
private def box12272_7_gram20_run0 : Option (Grid 12) := box12272_7_gram20_run0Rows.map Grid.ofRows
private theorem box12272_7_gram20_run0_eq : (box12272_7_gram18_right.bind (run row12272Orientation.signs 13 0x72919761726197316120931061a9a693906260329231a3213210)) = box12272_7_gram20_run0 := by decide +kernel

private theorem box12272_7_gram20_run : box12272_7_gram18_right.bind (run row12272Orientation.signs 13 0x72919761726197316120931061a9a693906260329231a3213210) = box12272_7_gram20_run0 :=
  box12272_7_gram20_run0_eq

def box12272_7_gram20 : Tree 12 := .close 13 0x72919761726197316120931061a9a693906260329231a3213210
private theorem box12272_7_gram20_checked : box12272_7_gram20.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box12272_7_gram20_run (by decide +kernel)

def box12272_7_gram18 : Tree 12 := .split 6 0xa3414310a2914031a1944391 1 2 (53924485936099) box12272_7_gram19 box12272_7_gram20
private theorem box12272_7_gram18_checked : box12272_7_gram18.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box12272_7_gram18_run box12272_7_gram18_left_eq box12272_7_gram18_right_eq box12272_7_gram19_checked box12272_7_gram20_checked

def box12272_7_gram16 : Tree 12 := .split 1 0xa098 1 9 (53924485936099) box12272_7_gram17 box12272_7_gram18
private theorem box12272_7_gram16_checked : box12272_7_gram16.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box12272_7_gram16_run box12272_7_gram16_left_eq box12272_7_gram16_right_eq box12272_7_gram17_checked box12272_7_gram18_checked

private def box12272_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram15_right.bind (run row12272Orientation.signs 32 0x43104076607470646043439163714031749074309310431061a974966394a68497a1a791439170919041973140318490a14093104310a094a0846084a04190417431403184904310403143919310))).map Grid.toRows)
private def box12272_7_gram21_run0 : Option (Grid 12) := box12272_7_gram21_run0Rows.map Grid.ofRows
private theorem box12272_7_gram21_run0_eq : (box12272_7_gram15_right.bind (run row12272Orientation.signs 32 0x43104076607470646043439163714031749074309310431061a974966394a68497a1a791439170919041973140318490a14093104310a094a0846084a04190417431403184904310403143919310)) = box12272_7_gram21_run0 := by decide +kernel

private def box12272_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram21_run0.bind (run row12272Orientation.signs 7 0x4310407660747064604343916371))).map Grid.toRows)
private def box12272_7_gram21_run32 : Option (Grid 12) := box12272_7_gram21_run32Rows.map Grid.ofRows
private theorem box12272_7_gram21_run32_eq : (box12272_7_gram21_run0.bind (run row12272Orientation.signs 7 0x4310407660747064604343916371)) = box12272_7_gram21_run32 := by decide +kernel

private theorem box12272_7_gram21_run : box12272_7_gram15_right.bind (run row12272Orientation.signs 39 0x43104076607470646043439163714031749074309310431061a974966394a68497a1a791439170919041973140318490a14093104310a094a0846084a04190417431403184904310403143919310) = box12272_7_gram21_run32 :=
  run_from_eq row12272Orientation.signs 32 7 0x43104076607470646043439163714031749074309310431061a974966394a68497a1a791439170919041973140318490a14093104310a094a0846084a04190417431403184904310403143919310 box12272_7_gram21_run0_eq (box12272_7_gram21_run32_eq)

def box12272_7_gram21 : Tree 12 := .close 39 0x43104076607470646043439163714031749074309310431061a974966394a68497a1a791439170919041973140318490a14093104310a094a0846084a04190417431403184904310403143919310
private theorem box12272_7_gram21_checked : box12272_7_gram21.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box12272_7_gram21_run (by decide +kernel)

def box12272_7_gram15 : Tree 12 := .split 2 0x61204310 0 9 (-67973087000167) box12272_7_gram16 box12272_7_gram21
private theorem box12272_7_gram15_checked : box12272_7_gram15.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box12272_7_gram15_run box12272_7_gram15_left_eq box12272_7_gram15_right_eq box12272_7_gram16_checked box12272_7_gram21_checked

private def box12272_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram14_right.bind (run row12272Orientation.signs 25 0x3162634261424291926192314321612042639162603263214321213061204310321060324291923140312130431042103210))).map Grid.toRows)
private def box12272_7_gram22_run0 : Option (Grid 12) := box12272_7_gram22_run0Rows.map Grid.ofRows
private theorem box12272_7_gram22_run0_eq : (box12272_7_gram14_right.bind (run row12272Orientation.signs 25 0x3162634261424291926192314321612042639162603263214321213061204310321060324291923140312130431042103210)) = box12272_7_gram22_run0 := by decide +kernel

private theorem box12272_7_gram22_run : box12272_7_gram14_right.bind (run row12272Orientation.signs 25 0x3162634261424291926192314321612042639162603263214321213061204310321060324291923140312130431042103210) = box12272_7_gram22_run0 :=
  box12272_7_gram22_run0_eq

def box12272_7_gram22 : Tree 12 := .close 25 0x3162634261424291926192314321612042639162603263214321213061204310321060324291923140312130431042103210
private theorem box12272_7_gram22_checked : box12272_7_gram22.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box12272_7_gram22_run (by decide +kernel)

def box12272_7_gram14 : Tree 12 := .split 7 0x403143104031a194619443919371 1 2 (86702370399419) box12272_7_gram15 box12272_7_gram22
private theorem box12272_7_gram14_checked : box12272_7_gram14.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box12272_7_gram14_run box12272_7_gram14_left_eq box12272_7_gram14_right_eq box12272_7_gram15_checked box12272_7_gram22_checked

private def box12272_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram13_right.bind (run row12272Orientation.signs 18 0x91a4a1946194a391a29191a4a19491a4a19491a4a194a34191a4a1944391937191a4a194))).map Grid.toRows)
private def box12272_7_gram23_run0 : Option (Grid 12) := box12272_7_gram23_run0Rows.map Grid.ofRows
private theorem box12272_7_gram23_run0_eq : (box12272_7_gram13_right.bind (run row12272Orientation.signs 18 0x91a4a1946194a391a29191a4a19491a4a19491a4a194a34191a4a1944391937191a4a194)) = box12272_7_gram23_run0 := by decide +kernel

private theorem box12272_7_gram23_run : box12272_7_gram13_right.bind (run row12272Orientation.signs 18 0x91a4a1946194a391a29191a4a19491a4a19491a4a194a34191a4a1944391937191a4a194) = box12272_7_gram23_run0 :=
  box12272_7_gram23_run0_eq

private def box12272_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram23_run0 0 0 1 2 (86702370399419) false).map Grid.toRows)
private def box12272_7_gram23_left : Option (Grid 12) := box12272_7_gram23_leftRows.map Grid.ofRows
private theorem box12272_7_gram23_left_eq : splitChild? row12272Orientation.signs box12272_7_gram23_run0 0 0 1 2 (86702370399419) false = box12272_7_gram23_left := by decide +kernel

private def box12272_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram23_run0 0 0 1 2 (86702370399419) true).map Grid.toRows)
private def box12272_7_gram23_right : Option (Grid 12) := box12272_7_gram23_rightRows.map Grid.ofRows
private theorem box12272_7_gram23_right_eq : splitChild? row12272Orientation.signs box12272_7_gram23_run0 0 0 1 2 (86702370399419) true = box12272_7_gram23_right := by decide +kernel

private def box12272_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram23_left.bind (run row12272Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12272_7_gram24_run0 : Option (Grid 12) := box12272_7_gram24_run0Rows.map Grid.ofRows
private theorem box12272_7_gram24_run0_eq : (box12272_7_gram23_left.bind (run row12272Orientation.signs 1 0x3210)) = box12272_7_gram24_run0 := by decide +kernel

private theorem box12272_7_gram24_run : box12272_7_gram23_left.bind (run row12272Orientation.signs 1 0x3210) = box12272_7_gram24_run0 :=
  box12272_7_gram24_run0_eq

private def box12272_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram24_run0 0 0 0 9 (-67973087000167) false).map Grid.toRows)
private def box12272_7_gram24_left : Option (Grid 12) := box12272_7_gram24_leftRows.map Grid.ofRows
private theorem box12272_7_gram24_left_eq : splitChild? row12272Orientation.signs box12272_7_gram24_run0 0 0 0 9 (-67973087000167) false = box12272_7_gram24_left := by decide +kernel

private def box12272_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram24_run0 0 0 0 9 (-67973087000167) true).map Grid.toRows)
private def box12272_7_gram24_right : Option (Grid 12) := box12272_7_gram24_rightRows.map Grid.ofRows
private theorem box12272_7_gram24_right_eq : splitChild? row12272Orientation.signs box12272_7_gram24_run0 0 0 0 9 (-67973087000167) true = box12272_7_gram24_right := by decide +kernel

private def box12272_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram24_left.bind (run row12272Orientation.signs 6 0x61a9a693a321a29192319310))).map Grid.toRows)
private def box12272_7_gram25_run0 : Option (Grid 12) := box12272_7_gram25_run0Rows.map Grid.ofRows
private theorem box12272_7_gram25_run0_eq : (box12272_7_gram24_left.bind (run row12272Orientation.signs 6 0x61a9a693a321a29192319310)) = box12272_7_gram25_run0 := by decide +kernel

private theorem box12272_7_gram25_run : box12272_7_gram24_left.bind (run row12272Orientation.signs 6 0x61a9a693a321a29192319310) = box12272_7_gram25_run0 :=
  box12272_7_gram25_run0_eq

private def box12272_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram25_run0 0 0 1 2 (53924485936099) false).map Grid.toRows)
private def box12272_7_gram25_left : Option (Grid 12) := box12272_7_gram25_leftRows.map Grid.ofRows
private theorem box12272_7_gram25_left_eq : splitChild? row12272Orientation.signs box12272_7_gram25_run0 0 0 1 2 (53924485936099) false = box12272_7_gram25_left := by decide +kernel

private def box12272_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram25_run0 0 0 1 2 (53924485936099) true).map Grid.toRows)
private def box12272_7_gram25_right : Option (Grid 12) := box12272_7_gram25_rightRows.map Grid.ofRows
private theorem box12272_7_gram25_right_eq : splitChild? row12272Orientation.signs box12272_7_gram25_run0 0 0 1 2 (53924485936099) true = box12272_7_gram25_right := by decide +kernel

private def box12272_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram25_left.bind (run row12272Orientation.signs 9 0x21a3a29332a1a391a2919231a32193213210))).map Grid.toRows)
private def box12272_7_gram26_run0 : Option (Grid 12) := box12272_7_gram26_run0Rows.map Grid.ofRows
private theorem box12272_7_gram26_run0_eq : (box12272_7_gram25_left.bind (run row12272Orientation.signs 9 0x21a3a29332a1a391a2919231a32193213210)) = box12272_7_gram26_run0 := by decide +kernel

private theorem box12272_7_gram26_run : box12272_7_gram25_left.bind (run row12272Orientation.signs 9 0x21a3a29332a1a391a2919231a32193213210) = box12272_7_gram26_run0 :=
  box12272_7_gram26_run0_eq

def box12272_7_gram26 : Tree 12 := .close 9 0x21a3a29332a1a391a2919231a32193213210
private theorem box12272_7_gram26_checked : box12272_7_gram26.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box12272_7_gram26_run (by decide +kernel)

private def box12272_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram25_right.bind (run row12272Orientation.signs 6 0x716272a1a291923172313210))).map Grid.toRows)
private def box12272_7_gram27_run0 : Option (Grid 12) := box12272_7_gram27_run0Rows.map Grid.ofRows
private theorem box12272_7_gram27_run0_eq : (box12272_7_gram25_right.bind (run row12272Orientation.signs 6 0x716272a1a291923172313210)) = box12272_7_gram27_run0 := by decide +kernel

private theorem box12272_7_gram27_run : box12272_7_gram25_right.bind (run row12272Orientation.signs 6 0x716272a1a291923172313210) = box12272_7_gram27_run0 :=
  box12272_7_gram27_run0_eq

def box12272_7_gram27 : Tree 12 := .close 6 0x716272a1a291923172313210
private theorem box12272_7_gram27_checked : box12272_7_gram27.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box12272_7_gram27_run (by decide +kernel)

def box12272_7_gram25 : Tree 12 := .split 6 0x61a9a693a321a29192319310 1 2 (53924485936099) box12272_7_gram26 box12272_7_gram27
private theorem box12272_7_gram25_checked : box12272_7_gram25.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box12272_7_gram25_run box12272_7_gram25_left_eq box12272_7_gram25_right_eq box12272_7_gram26_checked box12272_7_gram27_checked

private def box12272_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram24_right.bind (run row12272Orientation.signs 6 0x947697a174a1a79197319310))).map Grid.toRows)
private def box12272_7_gram28_run0 : Option (Grid 12) := box12272_7_gram28_run0Rows.map Grid.ofRows
private theorem box12272_7_gram28_run0_eq : (box12272_7_gram24_right.bind (run row12272Orientation.signs 6 0x947697a174a1a79197319310)) = box12272_7_gram28_run0 := by decide +kernel

private theorem box12272_7_gram28_run : box12272_7_gram24_right.bind (run row12272Orientation.signs 6 0x947697a174a1a79197319310) = box12272_7_gram28_run0 :=
  box12272_7_gram28_run0_eq

def box12272_7_gram28 : Tree 12 := .close 6 0x947697a174a1a79197319310
private theorem box12272_7_gram28_checked : box12272_7_gram28.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box12272_7_gram28_run (by decide +kernel)

def box12272_7_gram24 : Tree 12 := .split 1 0x3210 0 9 (-67973087000167) box12272_7_gram25 box12272_7_gram28
private theorem box12272_7_gram24_checked : box12272_7_gram24.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box12272_7_gram24_run box12272_7_gram24_left_eq box12272_7_gram24_right_eq box12272_7_gram25_checked box12272_7_gram28_checked

private def box12272_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram23_right.bind (run row12272Orientation.signs 20 0xa762a73272a1a691a2717261a721a32121306120321061a9a296a6936032a2919231a32121303210))).map Grid.toRows)
private def box12272_7_gram29_run0 : Option (Grid 12) := box12272_7_gram29_run0Rows.map Grid.ofRows
private theorem box12272_7_gram29_run0_eq : (box12272_7_gram23_right.bind (run row12272Orientation.signs 20 0xa762a73272a1a691a2717261a721a32121306120321061a9a296a6936032a2919231a32121303210)) = box12272_7_gram29_run0 := by decide +kernel

private theorem box12272_7_gram29_run : box12272_7_gram23_right.bind (run row12272Orientation.signs 20 0xa762a73272a1a691a2717261a721a32121306120321061a9a296a6936032a2919231a32121303210) = box12272_7_gram29_run0 :=
  box12272_7_gram29_run0_eq

def box12272_7_gram29 : Tree 12 := .close 20 0xa762a73272a1a691a2717261a721a32121306120321061a9a296a6936032a2919231a32121303210
private theorem box12272_7_gram29_checked : box12272_7_gram29.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box12272_7_gram29_run (by decide +kernel)

def box12272_7_gram23 : Tree 12 := .split 18 0x91a4a1946194a391a29191a4a19491a4a19491a4a194a34191a4a1944391937191a4a194 1 2 (86702370399419) box12272_7_gram24 box12272_7_gram29
private theorem box12272_7_gram23_checked : box12272_7_gram23.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box12272_7_gram23_run box12272_7_gram23_left_eq box12272_7_gram23_right_eq box12272_7_gram24_checked box12272_7_gram29_checked

def box12272_7_gram13 : Tree 12 := .split 0 0x0 1 9 (86702370399419) box12272_7_gram14 box12272_7_gram23
private theorem box12272_7_gram13_checked : box12272_7_gram13.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box12272_7_gram13_run box12272_7_gram13_left_eq box12272_7_gram13_right_eq box12272_7_gram14_checked box12272_7_gram23_checked

def box12272_7_gram1 : Tree 12 := .split 0 0x0 0 9 (-111089282272276) box12272_7_gram2 box12272_7_gram13
private theorem box12272_7_gram1_checked : box12272_7_gram1.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12272_7_gram1_run box12272_7_gram1_left_eq box12272_7_gram1_right_eq box12272_7_gram2_checked box12272_7_gram13_checked

private theorem box12272_7_gram30_run : box12272_7_gram0_right.bind (run row12272Orientation.signs 0 0x0) = box12272_7_gram0_right :=
  run_from_zero row12272Orientation.signs 0 box12272_7_gram0_right

private def box12272_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram0_right 0 0 0 9 (61375498816162) false).map Grid.toRows)
private def box12272_7_gram30_left : Option (Grid 12) := box12272_7_gram30_leftRows.map Grid.ofRows
private theorem box12272_7_gram30_left_eq : splitChild? row12272Orientation.signs box12272_7_gram0_right 0 0 0 9 (61375498816162) false = box12272_7_gram30_left := by decide +kernel

private def box12272_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram0_right 0 0 0 9 (61375498816162) true).map Grid.toRows)
private def box12272_7_gram30_right : Option (Grid 12) := box12272_7_gram30_rightRows.map Grid.ofRows
private theorem box12272_7_gram30_right_eq : splitChild? row12272Orientation.signs box12272_7_gram0_right 0 0 0 9 (61375498816162) true = box12272_7_gram30_right := by decide +kernel

private theorem box12272_7_gram31_run : box12272_7_gram30_left.bind (run row12272Orientation.signs 0 0x0) = box12272_7_gram30_left :=
  run_from_zero row12272Orientation.signs 0 box12272_7_gram30_left

private def box12272_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram30_left 0 0 1 9 (86702370399419) false).map Grid.toRows)
private def box12272_7_gram31_left : Option (Grid 12) := box12272_7_gram31_leftRows.map Grid.ofRows
private theorem box12272_7_gram31_left_eq : splitChild? row12272Orientation.signs box12272_7_gram30_left 0 0 1 9 (86702370399419) false = box12272_7_gram31_left := by decide +kernel

private def box12272_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_7_gram30_left 0 0 1 9 (86702370399419) true).map Grid.toRows)
private def box12272_7_gram31_right : Option (Grid 12) := box12272_7_gram31_rightRows.map Grid.ofRows
private theorem box12272_7_gram31_right_eq : splitChild? row12272Orientation.signs box12272_7_gram30_left 0 0 1 9 (86702370399419) true = box12272_7_gram31_right := by decide +kernel

private def box12272_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram31_left.bind (run row12272Orientation.signs 9 0x908180414031819091808193439193719310))).map Grid.toRows)
private def box12272_7_gram32_run0 : Option (Grid 12) := box12272_7_gram32_run0Rows.map Grid.ofRows
private theorem box12272_7_gram32_run0_eq : (box12272_7_gram31_left.bind (run row12272Orientation.signs 9 0x908180414031819091808193439193719310)) = box12272_7_gram32_run0 := by decide +kernel

private theorem box12272_7_gram32_run : box12272_7_gram31_left.bind (run row12272Orientation.signs 9 0x908180414031819091808193439193719310) = box12272_7_gram32_run0 :=
  box12272_7_gram32_run0_eq

def box12272_7_gram32 : Tree 12 := .close 9 0x908180414031819091808193439193719310
private theorem box12272_7_gram32_checked : box12272_7_gram32.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box12272_7_gram32_run (by decide +kernel)

private def box12272_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram31_right.bind (run row12272Orientation.signs 12 0x403143104097749697a174a1a79143919731931091a4a194))).map Grid.toRows)
private def box12272_7_gram33_run0 : Option (Grid 12) := box12272_7_gram33_run0Rows.map Grid.ofRows
private theorem box12272_7_gram33_run0_eq : (box12272_7_gram31_right.bind (run row12272Orientation.signs 12 0x403143104097749697a174a1a79143919731931091a4a194)) = box12272_7_gram33_run0 := by decide +kernel

private theorem box12272_7_gram33_run : box12272_7_gram31_right.bind (run row12272Orientation.signs 12 0x403143104097749697a174a1a79143919731931091a4a194) = box12272_7_gram33_run0 :=
  box12272_7_gram33_run0_eq

def box12272_7_gram33 : Tree 12 := .close 12 0x403143104097749697a174a1a79143919731931091a4a194
private theorem box12272_7_gram33_checked : box12272_7_gram33.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box12272_7_gram33_run (by decide +kernel)

def box12272_7_gram31 : Tree 12 := .split 0 0x0 1 9 (86702370399419) box12272_7_gram32 box12272_7_gram33
private theorem box12272_7_gram31_checked : box12272_7_gram31.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box12272_7_gram31_run box12272_7_gram31_left_eq box12272_7_gram31_right_eq box12272_7_gram32_checked box12272_7_gram33_checked

private def box12272_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_7_gram30_right.bind (run row12272Orientation.signs 10 0x3091937190319130931091a4a194917393109380))).map Grid.toRows)
private def box12272_7_gram34_run0 : Option (Grid 12) := box12272_7_gram34_run0Rows.map Grid.ofRows
private theorem box12272_7_gram34_run0_eq : (box12272_7_gram30_right.bind (run row12272Orientation.signs 10 0x3091937190319130931091a4a194917393109380)) = box12272_7_gram34_run0 := by decide +kernel

private theorem box12272_7_gram34_run : box12272_7_gram30_right.bind (run row12272Orientation.signs 10 0x3091937190319130931091a4a194917393109380) = box12272_7_gram34_run0 :=
  box12272_7_gram34_run0_eq

def box12272_7_gram34 : Tree 12 := .close 10 0x3091937190319130931091a4a194917393109380
private theorem box12272_7_gram34_checked : box12272_7_gram34.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box12272_7_gram34_run (by decide +kernel)

def box12272_7_gram30 : Tree 12 := .split 0 0x0 0 9 (61375498816162) box12272_7_gram31 box12272_7_gram34
private theorem box12272_7_gram30_checked : box12272_7_gram30.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12272_7_gram30_run box12272_7_gram30_left_eq box12272_7_gram30_right_eq box12272_7_gram31_checked box12272_7_gram34_checked

def box12272_7_gram0 : Tree 12 := .split 13 0x90412130321091a4a19421303210a2b591a4a041403121303210 0 9 (-24856891728057) box12272_7_gram1 box12272_7_gram30
private theorem box12272_7_gram0_checked : box12272_7_gram0.checkToFrom row12272Orientation.signs (fun _ => false) box12272_7_start = true :=
  Tree.checkToFrom_split_eq box12272_7_gram0_run box12272_7_gram0_left_eq box12272_7_gram0_right_eq box12272_7_gram1_checked box12272_7_gram30_checked

def box12272_7 : CoherenceTree 12 := .box box12272_7_gram0

theorem box12272_7_checked : box12272_7.withAngles row12272Pattern row12272Orientation.signs row12272Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12272Pattern) (s := row12272Orientation.signs) (cuts := row12272Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12272_7_gram0)
    box12272_7_start_eq box12272_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
