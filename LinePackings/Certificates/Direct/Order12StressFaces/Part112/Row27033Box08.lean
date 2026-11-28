module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27033 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27033_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27033Pattern row27033Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27033_8_start : Option (Grid 12) := box27033_8_startRows.map Grid.ofRows
private theorem box27033_8_start_eq : (some (angleStart row27033Pattern row27033Cuts (206743370393976, 207112806300908))) = box27033_8_start := by decide +kernel

private def box27033_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_start.bind (run row27033Orientation.signs 12 0x321093419041213032109154549192b774957195915476b2))).map Grid.toRows)
private def box27033_8_gram0_run0 : Option (Grid 12) := box27033_8_gram0_run0Rows.map Grid.ofRows
private theorem box27033_8_gram0_run0_eq : (box27033_8_start.bind (run row27033Orientation.signs 12 0x321093419041213032109154549192b774957195915476b2)) = box27033_8_gram0_run0 := by decide +kernel

private theorem box27033_8_gram0_run : box27033_8_start.bind (run row27033Orientation.signs 12 0x321093419041213032109154549192b774957195915476b2) = box27033_8_gram0_run0 :=
  box27033_8_gram0_run0_eq

private def box27033_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram0_run0 0 0 0 7 (114671920349500) false).map Grid.toRows)
private def box27033_8_gram0_left : Option (Grid 12) := box27033_8_gram0_leftRows.map Grid.ofRows
private theorem box27033_8_gram0_left_eq : splitChild? row27033Orientation.signs box27033_8_gram0_run0 0 0 0 7 (114671920349500) false = box27033_8_gram0_left := by decide +kernel

private def box27033_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram0_run0 0 0 0 7 (114671920349500) true).map Grid.toRows)
private def box27033_8_gram0_right : Option (Grid 12) := box27033_8_gram0_rightRows.map Grid.ofRows
private theorem box27033_8_gram0_right_eq : splitChild? row27033Orientation.signs box27033_8_gram0_run0 0 0 0 7 (114671920349500) true = box27033_8_gram0_right := by decide +kernel

private theorem box27033_8_gram1_run : box27033_8_gram0_left.bind (run row27033Orientation.signs 0 0x0) = box27033_8_gram0_left :=
  run_from_zero row27033Orientation.signs 0 box27033_8_gram0_left

private def box27033_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram0_left 0 0 4 7 (-120600905829185) false).map Grid.toRows)
private def box27033_8_gram1_left : Option (Grid 12) := box27033_8_gram1_leftRows.map Grid.ofRows
private theorem box27033_8_gram1_left_eq : splitChild? row27033Orientation.signs box27033_8_gram0_left 0 0 4 7 (-120600905829185) false = box27033_8_gram1_left := by decide +kernel

private def box27033_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram0_left 0 0 4 7 (-120600905829185) true).map Grid.toRows)
private def box27033_8_gram1_right : Option (Grid 12) := box27033_8_gram1_rightRows.map Grid.ofRows
private theorem box27033_8_gram1_right_eq : splitChild? row27033Orientation.signs box27033_8_gram0_left 0 0 4 7 (-120600905829185) true = box27033_8_gram1_right := by decide +kernel

private theorem box27033_8_gram2_run : box27033_8_gram1_left.bind (run row27033Orientation.signs 0 0x0) = box27033_8_gram1_left :=
  run_from_zero row27033Orientation.signs 0 box27033_8_gram1_left

private def box27033_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram1_left 0 0 0 7 (68451477373796) false).map Grid.toRows)
private def box27033_8_gram2_left : Option (Grid 12) := box27033_8_gram2_leftRows.map Grid.ofRows
private theorem box27033_8_gram2_left_eq : splitChild? row27033Orientation.signs box27033_8_gram1_left 0 0 0 7 (68451477373796) false = box27033_8_gram2_left := by decide +kernel

private def box27033_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram1_left 0 0 0 7 (68451477373796) true).map Grid.toRows)
private def box27033_8_gram2_right : Option (Grid 12) := box27033_8_gram2_rightRows.map Grid.ofRows
private theorem box27033_8_gram2_right_eq : splitChild? row27033Orientation.signs box27033_8_gram1_left 0 0 0 7 (68451477373796) true = box27033_8_gram2_right := by decide +kernel

private theorem box27033_8_gram3_run : box27033_8_gram2_left.bind (run row27033Orientation.signs 0 0x0) = box27033_8_gram2_left :=
  run_from_zero row27033Orientation.signs 0 box27033_8_gram2_left

private def box27033_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram2_left 0 0 4 7 (-163856856065047) false).map Grid.toRows)
private def box27033_8_gram3_left : Option (Grid 12) := box27033_8_gram3_leftRows.map Grid.ofRows
private theorem box27033_8_gram3_left_eq : splitChild? row27033Orientation.signs box27033_8_gram2_left 0 0 4 7 (-163856856065047) false = box27033_8_gram3_left := by decide +kernel

private def box27033_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram2_left 0 0 4 7 (-163856856065047) true).map Grid.toRows)
private def box27033_8_gram3_right : Option (Grid 12) := box27033_8_gram3_rightRows.map Grid.ofRows
private theorem box27033_8_gram3_right_eq : splitChild? row27033Orientation.signs box27033_8_gram2_left 0 0 4 7 (-163856856065047) true = box27033_8_gram3_right := by decide +kernel

private def box27033_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram3_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_8_gram4_run0 : Option (Grid 12) := box27033_8_gram4_run0Rows.map Grid.ofRows
private theorem box27033_8_gram4_run0_eq : (box27033_8_gram3_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_8_gram4_run0 := by decide +kernel

private theorem box27033_8_gram4_run : box27033_8_gram3_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_8_gram4_run0 :=
  box27033_8_gram4_run0_eq

private def box27033_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram4_run0 0 0 0 7 (45341255885944) false).map Grid.toRows)
private def box27033_8_gram4_left : Option (Grid 12) := box27033_8_gram4_leftRows.map Grid.ofRows
private theorem box27033_8_gram4_left_eq : splitChild? row27033Orientation.signs box27033_8_gram4_run0 0 0 0 7 (45341255885944) false = box27033_8_gram4_left := by decide +kernel

private def box27033_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram4_run0 0 0 0 7 (45341255885944) true).map Grid.toRows)
private def box27033_8_gram4_right : Option (Grid 12) := box27033_8_gram4_rightRows.map Grid.ofRows
private theorem box27033_8_gram4_right_eq : splitChild? row27033Orientation.signs box27033_8_gram4_run0 0 0 0 7 (45341255885944) true = box27033_8_gram4_right := by decide +kernel

private def box27033_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram4_left.bind (run row27033Orientation.signs 16 0x6072764060727640607276406072764060727640607276409072607242707640))).map Grid.toRows)
private def box27033_8_gram5_run0 : Option (Grid 12) := box27033_8_gram5_run0Rows.map Grid.ofRows
private theorem box27033_8_gram5_run0_eq : (box27033_8_gram4_left.bind (run row27033Orientation.signs 16 0x6072764060727640607276406072764060727640607276409072607242707640)) = box27033_8_gram5_run0 := by decide +kernel

private theorem box27033_8_gram5_run : box27033_8_gram4_left.bind (run row27033Orientation.signs 16 0x6072764060727640607276406072764060727640607276409072607242707640) = box27033_8_gram5_run0 :=
  box27033_8_gram5_run0_eq

private def box27033_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram5_run0 0 0 4 7 (-185484831182978) false).map Grid.toRows)
private def box27033_8_gram5_left : Option (Grid 12) := box27033_8_gram5_leftRows.map Grid.ofRows
private theorem box27033_8_gram5_left_eq : splitChild? row27033Orientation.signs box27033_8_gram5_run0 0 0 4 7 (-185484831182978) false = box27033_8_gram5_left := by decide +kernel

private def box27033_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram5_run0 0 0 4 7 (-185484831182978) true).map Grid.toRows)
private def box27033_8_gram5_right : Option (Grid 12) := box27033_8_gram5_rightRows.map Grid.ofRows
private theorem box27033_8_gram5_right_eq : splitChild? row27033Orientation.signs box27033_8_gram5_run0 0 0 4 7 (-185484831182978) true = box27033_8_gram5_right := by decide +kernel

private def box27033_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram5_left.bind (run row27033Orientation.signs 5 0x70949074904191747194))).map Grid.toRows)
private def box27033_8_gram6_run0 : Option (Grid 12) := box27033_8_gram6_run0Rows.map Grid.ofRows
private theorem box27033_8_gram6_run0_eq : (box27033_8_gram5_left.bind (run row27033Orientation.signs 5 0x70949074904191747194)) = box27033_8_gram6_run0 := by decide +kernel

private theorem box27033_8_gram6_run : box27033_8_gram5_left.bind (run row27033Orientation.signs 5 0x70949074904191747194) = box27033_8_gram6_run0 :=
  box27033_8_gram6_run0_eq

def box27033_8_gram6 : Tree 12 := .close 5 0x70949074904191747194
private theorem box27033_8_gram6_checked : box27033_8_gram6.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box27033_8_gram6_run (by decide +kernel)

private def box27033_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram5_right.bind (run row27033Orientation.signs 5 0x64204297927660747640))).map Grid.toRows)
private def box27033_8_gram7_run0 : Option (Grid 12) := box27033_8_gram7_run0Rows.map Grid.ofRows
private theorem box27033_8_gram7_run0_eq : (box27033_8_gram5_right.bind (run row27033Orientation.signs 5 0x64204297927660747640)) = box27033_8_gram7_run0 := by decide +kernel

private theorem box27033_8_gram7_run : box27033_8_gram5_right.bind (run row27033Orientation.signs 5 0x64204297927660747640) = box27033_8_gram7_run0 :=
  box27033_8_gram7_run0_eq

def box27033_8_gram7 : Tree 12 := .close 5 0x64204297927660747640
private theorem box27033_8_gram7_checked : box27033_8_gram7.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box27033_8_gram7_run (by decide +kernel)

def box27033_8_gram5 : Tree 12 := .split 16 0x6072764060727640607276406072764060727640607276409072607242707640 4 7 (-185484831182978) box27033_8_gram6 box27033_8_gram7
private theorem box27033_8_gram5_checked : box27033_8_gram5.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box27033_8_gram5_run box27033_8_gram5_left_eq box27033_8_gram5_right_eq box27033_8_gram6_checked box27033_8_gram7_checked

private def box27033_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram4_right.bind (run row27033Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27033_8_gram8_run0 : Option (Grid 12) := box27033_8_gram8_run0Rows.map Grid.ofRows
private theorem box27033_8_gram8_run0_eq : (box27033_8_gram4_right.bind (run row27033Orientation.signs 1 0x9072)) = box27033_8_gram8_run0 := by decide +kernel

private theorem box27033_8_gram8_run : box27033_8_gram4_right.bind (run row27033Orientation.signs 1 0x9072) = box27033_8_gram8_run0 :=
  box27033_8_gram8_run0_eq

private def box27033_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram8_run0 0 0 4 7 (-185484831182978) false).map Grid.toRows)
private def box27033_8_gram8_left : Option (Grid 12) := box27033_8_gram8_leftRows.map Grid.ofRows
private theorem box27033_8_gram8_left_eq : splitChild? row27033Orientation.signs box27033_8_gram8_run0 0 0 4 7 (-185484831182978) false = box27033_8_gram8_left := by decide +kernel

private def box27033_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram8_run0 0 0 4 7 (-185484831182978) true).map Grid.toRows)
private def box27033_8_gram8_right : Option (Grid 12) := box27033_8_gram8_rightRows.map Grid.ofRows
private theorem box27033_8_gram8_right_eq : splitChild? row27033Orientation.signs box27033_8_gram8_run0 0 0 4 7 (-185484831182978) true = box27033_8_gram8_right := by decide +kernel

private def box27033_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram8_left.bind (run row27033Orientation.signs 3 0x913093109074))).map Grid.toRows)
private def box27033_8_gram9_run0 : Option (Grid 12) := box27033_8_gram9_run0Rows.map Grid.ofRows
private theorem box27033_8_gram9_run0_eq : (box27033_8_gram8_left.bind (run row27033Orientation.signs 3 0x913093109074)) = box27033_8_gram9_run0 := by decide +kernel

private theorem box27033_8_gram9_run : box27033_8_gram8_left.bind (run row27033Orientation.signs 3 0x913093109074) = box27033_8_gram9_run0 :=
  box27033_8_gram9_run0_eq

def box27033_8_gram9 : Tree 12 := .close 3 0x913093109074
private theorem box27033_8_gram9_checked : box27033_8_gram9.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box27033_8_gram9_run (by decide +kernel)

private def box27033_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram8_right.bind (run row27033Orientation.signs 4 0x1094917490747140))).map Grid.toRows)
private def box27033_8_gram10_run0 : Option (Grid 12) := box27033_8_gram10_run0Rows.map Grid.ofRows
private theorem box27033_8_gram10_run0_eq : (box27033_8_gram8_right.bind (run row27033Orientation.signs 4 0x1094917490747140)) = box27033_8_gram10_run0 := by decide +kernel

private theorem box27033_8_gram10_run : box27033_8_gram8_right.bind (run row27033Orientation.signs 4 0x1094917490747140) = box27033_8_gram10_run0 :=
  box27033_8_gram10_run0_eq

def box27033_8_gram10 : Tree 12 := .close 4 0x1094917490747140
private theorem box27033_8_gram10_checked : box27033_8_gram10.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box27033_8_gram10_run (by decide +kernel)

def box27033_8_gram8 : Tree 12 := .split 1 0x9072 4 7 (-185484831182978) box27033_8_gram9 box27033_8_gram10
private theorem box27033_8_gram8_checked : box27033_8_gram8.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27033_8_gram8_run box27033_8_gram8_left_eq box27033_8_gram8_right_eq box27033_8_gram9_checked box27033_8_gram10_checked

def box27033_8_gram4 : Tree 12 := .split 1 0x7194 0 7 (45341255885944) box27033_8_gram5 box27033_8_gram8
private theorem box27033_8_gram4_checked : box27033_8_gram4.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box27033_8_gram4_run box27033_8_gram4_left_eq box27033_8_gram4_right_eq box27033_8_gram5_checked box27033_8_gram8_checked

private def box27033_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram3_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640))).map Grid.toRows)
private def box27033_8_gram11_run0 : Option (Grid 12) := box27033_8_gram11_run0Rows.map Grid.ofRows
private theorem box27033_8_gram11_run0_eq : (box27033_8_gram3_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640)) = box27033_8_gram11_run0 := by decide +kernel

private theorem box27033_8_gram11_run : box27033_8_gram3_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640) = box27033_8_gram11_run0 :=
  box27033_8_gram11_run0_eq

def box27033_8_gram11 : Tree 12 := .close 6 0x706460727640607460727640
private theorem box27033_8_gram11_checked : box27033_8_gram11.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box27033_8_gram11_run (by decide +kernel)

def box27033_8_gram3 : Tree 12 := .split 0 0x0 4 7 (-163856856065047) box27033_8_gram4 box27033_8_gram11
private theorem box27033_8_gram3_checked : box27033_8_gram3.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box27033_8_gram3_run box27033_8_gram3_left_eq box27033_8_gram3_right_eq box27033_8_gram4_checked box27033_8_gram11_checked

private def box27033_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram2_right.bind (run row27033Orientation.signs 1 0x6072))).map Grid.toRows)
private def box27033_8_gram12_run0 : Option (Grid 12) := box27033_8_gram12_run0Rows.map Grid.ofRows
private theorem box27033_8_gram12_run0_eq : (box27033_8_gram2_right.bind (run row27033Orientation.signs 1 0x6072)) = box27033_8_gram12_run0 := by decide +kernel

private theorem box27033_8_gram12_run : box27033_8_gram2_right.bind (run row27033Orientation.signs 1 0x6072) = box27033_8_gram12_run0 :=
  box27033_8_gram12_run0_eq

private def box27033_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram12_run0 0 0 4 7 (-163856856065047) false).map Grid.toRows)
private def box27033_8_gram12_left : Option (Grid 12) := box27033_8_gram12_leftRows.map Grid.ofRows
private theorem box27033_8_gram12_left_eq : splitChild? row27033Orientation.signs box27033_8_gram12_run0 0 0 4 7 (-163856856065047) false = box27033_8_gram12_left := by decide +kernel

private def box27033_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram12_run0 0 0 4 7 (-163856856065047) true).map Grid.toRows)
private def box27033_8_gram12_right : Option (Grid 12) := box27033_8_gram12_rightRows.map Grid.ofRows
private theorem box27033_8_gram12_right_eq : splitChild? row27033Orientation.signs box27033_8_gram12_run0 0 0 4 7 (-163856856065047) true = box27033_8_gram12_right := by decide +kernel

private def box27033_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram12_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_8_gram13_run0 : Option (Grid 12) := box27033_8_gram13_run0Rows.map Grid.ofRows
private theorem box27033_8_gram13_run0_eq : (box27033_8_gram12_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_8_gram13_run0 := by decide +kernel

private theorem box27033_8_gram13_run : box27033_8_gram12_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_8_gram13_run0 :=
  box27033_8_gram13_run0_eq

private def box27033_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram13_run0 0 0 0 7 (91561698861648) false).map Grid.toRows)
private def box27033_8_gram13_left : Option (Grid 12) := box27033_8_gram13_leftRows.map Grid.ofRows
private theorem box27033_8_gram13_left_eq : splitChild? row27033Orientation.signs box27033_8_gram13_run0 0 0 0 7 (91561698861648) false = box27033_8_gram13_left := by decide +kernel

private def box27033_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram13_run0 0 0 0 7 (91561698861648) true).map Grid.toRows)
private def box27033_8_gram13_right : Option (Grid 12) := box27033_8_gram13_rightRows.map Grid.ofRows
private theorem box27033_8_gram13_right_eq : splitChild? row27033Orientation.signs box27033_8_gram13_run0 0 0 0 7 (91561698861648) true = box27033_8_gram13_right := by decide +kernel

private def box27033_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram13_left.bind (run row27033Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27033_8_gram14_run0 : Option (Grid 12) := box27033_8_gram14_run0Rows.map Grid.ofRows
private theorem box27033_8_gram14_run0_eq : (box27033_8_gram13_left.bind (run row27033Orientation.signs 1 0x9072)) = box27033_8_gram14_run0 := by decide +kernel

private theorem box27033_8_gram14_run : box27033_8_gram13_left.bind (run row27033Orientation.signs 1 0x9072) = box27033_8_gram14_run0 :=
  box27033_8_gram14_run0_eq

private def box27033_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram14_run0 0 0 4 7 (-185484831182978) false).map Grid.toRows)
private def box27033_8_gram14_left : Option (Grid 12) := box27033_8_gram14_leftRows.map Grid.ofRows
private theorem box27033_8_gram14_left_eq : splitChild? row27033Orientation.signs box27033_8_gram14_run0 0 0 4 7 (-185484831182978) false = box27033_8_gram14_left := by decide +kernel

private def box27033_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram14_run0 0 0 4 7 (-185484831182978) true).map Grid.toRows)
private def box27033_8_gram14_right : Option (Grid 12) := box27033_8_gram14_rightRows.map Grid.ofRows
private theorem box27033_8_gram14_right_eq : splitChild? row27033Orientation.signs box27033_8_gram14_run0 0 0 4 7 (-185484831182978) true = box27033_8_gram14_right := by decide +kernel

private def box27033_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram14_left.bind (run row27033Orientation.signs 4 0x9140913093109074))).map Grid.toRows)
private def box27033_8_gram15_run0 : Option (Grid 12) := box27033_8_gram15_run0Rows.map Grid.ofRows
private theorem box27033_8_gram15_run0_eq : (box27033_8_gram14_left.bind (run row27033Orientation.signs 4 0x9140913093109074)) = box27033_8_gram15_run0 := by decide +kernel

private theorem box27033_8_gram15_run : box27033_8_gram14_left.bind (run row27033Orientation.signs 4 0x9140913093109074) = box27033_8_gram15_run0 :=
  box27033_8_gram15_run0_eq

def box27033_8_gram15 : Tree 12 := .close 4 0x9140913093109074
private theorem box27033_8_gram15_checked : box27033_8_gram15.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box27033_8_gram15_run (by decide +kernel)

private def box27033_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram14_right.bind (run row27033Orientation.signs 4 0x1094917490747140))).map Grid.toRows)
private def box27033_8_gram16_run0 : Option (Grid 12) := box27033_8_gram16_run0Rows.map Grid.ofRows
private theorem box27033_8_gram16_run0_eq : (box27033_8_gram14_right.bind (run row27033Orientation.signs 4 0x1094917490747140)) = box27033_8_gram16_run0 := by decide +kernel

private theorem box27033_8_gram16_run : box27033_8_gram14_right.bind (run row27033Orientation.signs 4 0x1094917490747140) = box27033_8_gram16_run0 :=
  box27033_8_gram16_run0_eq

def box27033_8_gram16 : Tree 12 := .close 4 0x1094917490747140
private theorem box27033_8_gram16_checked : box27033_8_gram16.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box27033_8_gram16_run (by decide +kernel)

def box27033_8_gram14 : Tree 12 := .split 1 0x9072 4 7 (-185484831182978) box27033_8_gram15 box27033_8_gram16
private theorem box27033_8_gram14_checked : box27033_8_gram14.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box27033_8_gram14_run box27033_8_gram14_left_eq box27033_8_gram14_right_eq box27033_8_gram15_checked box27033_8_gram16_checked

private def box27033_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram13_right.bind (run row27033Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27033_8_gram17_run0 : Option (Grid 12) := box27033_8_gram17_run0Rows.map Grid.ofRows
private theorem box27033_8_gram17_run0_eq : (box27033_8_gram13_right.bind (run row27033Orientation.signs 1 0x9072)) = box27033_8_gram17_run0 := by decide +kernel

private theorem box27033_8_gram17_run : box27033_8_gram13_right.bind (run row27033Orientation.signs 1 0x9072) = box27033_8_gram17_run0 :=
  box27033_8_gram17_run0_eq

private def box27033_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram17_run0 0 0 4 7 (-185484831182978) false).map Grid.toRows)
private def box27033_8_gram17_left : Option (Grid 12) := box27033_8_gram17_leftRows.map Grid.ofRows
private theorem box27033_8_gram17_left_eq : splitChild? row27033Orientation.signs box27033_8_gram17_run0 0 0 4 7 (-185484831182978) false = box27033_8_gram17_left := by decide +kernel

private def box27033_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram17_run0 0 0 4 7 (-185484831182978) true).map Grid.toRows)
private def box27033_8_gram17_right : Option (Grid 12) := box27033_8_gram17_rightRows.map Grid.ofRows
private theorem box27033_8_gram17_right_eq : splitChild? row27033Orientation.signs box27033_8_gram17_run0 0 0 4 7 (-185484831182978) true = box27033_8_gram17_right := by decide +kernel

private def box27033_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram17_left.bind (run row27033Orientation.signs 9 0x709490749031917490719341719491747140))).map Grid.toRows)
private def box27033_8_gram18_run0 : Option (Grid 12) := box27033_8_gram18_run0Rows.map Grid.ofRows
private theorem box27033_8_gram18_run0_eq : (box27033_8_gram17_left.bind (run row27033Orientation.signs 9 0x709490749031917490719341719491747140)) = box27033_8_gram18_run0 := by decide +kernel

private theorem box27033_8_gram18_run : box27033_8_gram17_left.bind (run row27033Orientation.signs 9 0x709490749031917490719341719491747140) = box27033_8_gram18_run0 :=
  box27033_8_gram18_run0_eq

def box27033_8_gram18 : Tree 12 := .close 9 0x709490749031917490719341719491747140
private theorem box27033_8_gram18_checked : box27033_8_gram18.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box27033_8_gram18_run (by decide +kernel)

private def box27033_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram17_right.bind (run row27033Orientation.signs 4 0x1094917490747140))).map Grid.toRows)
private def box27033_8_gram19_run0 : Option (Grid 12) := box27033_8_gram19_run0Rows.map Grid.ofRows
private theorem box27033_8_gram19_run0_eq : (box27033_8_gram17_right.bind (run row27033Orientation.signs 4 0x1094917490747140)) = box27033_8_gram19_run0 := by decide +kernel

private theorem box27033_8_gram19_run : box27033_8_gram17_right.bind (run row27033Orientation.signs 4 0x1094917490747140) = box27033_8_gram19_run0 :=
  box27033_8_gram19_run0_eq

def box27033_8_gram19 : Tree 12 := .close 4 0x1094917490747140
private theorem box27033_8_gram19_checked : box27033_8_gram19.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box27033_8_gram19_run (by decide +kernel)

def box27033_8_gram17 : Tree 12 := .split 1 0x9072 4 7 (-185484831182978) box27033_8_gram18 box27033_8_gram19
private theorem box27033_8_gram17_checked : box27033_8_gram17.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box27033_8_gram17_run box27033_8_gram17_left_eq box27033_8_gram17_right_eq box27033_8_gram18_checked box27033_8_gram19_checked

def box27033_8_gram13 : Tree 12 := .split 1 0x7194 0 7 (91561698861648) box27033_8_gram14 box27033_8_gram17
private theorem box27033_8_gram13_checked : box27033_8_gram13.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box27033_8_gram13_run box27033_8_gram13_left_eq box27033_8_gram13_right_eq box27033_8_gram14_checked box27033_8_gram17_checked

private def box27033_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram12_right.bind (run row27033Orientation.signs 8 0x31949364647063406320607460727640))).map Grid.toRows)
private def box27033_8_gram20_run0 : Option (Grid 12) := box27033_8_gram20_run0Rows.map Grid.ofRows
private theorem box27033_8_gram20_run0_eq : (box27033_8_gram12_right.bind (run row27033Orientation.signs 8 0x31949364647063406320607460727640)) = box27033_8_gram20_run0 := by decide +kernel

private theorem box27033_8_gram20_run : box27033_8_gram12_right.bind (run row27033Orientation.signs 8 0x31949364647063406320607460727640) = box27033_8_gram20_run0 :=
  box27033_8_gram20_run0_eq

def box27033_8_gram20 : Tree 12 := .close 8 0x31949364647063406320607460727640
private theorem box27033_8_gram20_checked : box27033_8_gram20.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box27033_8_gram20_run (by decide +kernel)

def box27033_8_gram12 : Tree 12 := .split 1 0x6072 4 7 (-163856856065047) box27033_8_gram13 box27033_8_gram20
private theorem box27033_8_gram12_checked : box27033_8_gram12.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27033_8_gram12_run box27033_8_gram12_left_eq box27033_8_gram12_right_eq box27033_8_gram13_checked box27033_8_gram20_checked

def box27033_8_gram2 : Tree 12 := .split 0 0x0 0 7 (68451477373796) box27033_8_gram3 box27033_8_gram12
private theorem box27033_8_gram2_checked : box27033_8_gram2.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27033_8_gram2_run box27033_8_gram2_left_eq box27033_8_gram2_right_eq box27033_8_gram3_checked box27033_8_gram12_checked

private def box27033_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram1_right.bind (run row27033Orientation.signs 12 0x754054107596507470646072756270627640607460727640))).map Grid.toRows)
private def box27033_8_gram21_run0 : Option (Grid 12) := box27033_8_gram21_run0Rows.map Grid.ofRows
private theorem box27033_8_gram21_run0_eq : (box27033_8_gram1_right.bind (run row27033Orientation.signs 12 0x754054107596507470646072756270627640607460727640)) = box27033_8_gram21_run0 := by decide +kernel

private theorem box27033_8_gram21_run : box27033_8_gram1_right.bind (run row27033Orientation.signs 12 0x754054107596507470646072756270627640607460727640) = box27033_8_gram21_run0 :=
  box27033_8_gram21_run0_eq

def box27033_8_gram21 : Tree 12 := .close 12 0x754054107596507470646072756270627640607460727640
private theorem box27033_8_gram21_checked : box27033_8_gram21.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box27033_8_gram21_run (by decide +kernel)

def box27033_8_gram1 : Tree 12 := .split 0 0x0 4 7 (-120600905829185) box27033_8_gram2 box27033_8_gram21
private theorem box27033_8_gram1_checked : box27033_8_gram1.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27033_8_gram1_run box27033_8_gram1_left_eq box27033_8_gram1_right_eq box27033_8_gram2_checked box27033_8_gram21_checked

private def box27033_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram0_right.bind (run row27033Orientation.signs 8 0x6340b1406310b072b062614060727320))).map Grid.toRows)
private def box27033_8_gram22_run0 : Option (Grid 12) := box27033_8_gram22_run0Rows.map Grid.ofRows
private theorem box27033_8_gram22_run0_eq : (box27033_8_gram0_right.bind (run row27033Orientation.signs 8 0x6340b1406310b072b062614060727320)) = box27033_8_gram22_run0 := by decide +kernel

private theorem box27033_8_gram22_run : box27033_8_gram0_right.bind (run row27033Orientation.signs 8 0x6340b1406310b072b062614060727320) = box27033_8_gram22_run0 :=
  box27033_8_gram22_run0_eq

private def box27033_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram22_run0 0 0 4 7 (-120600905829185) false).map Grid.toRows)
private def box27033_8_gram22_left : Option (Grid 12) := box27033_8_gram22_leftRows.map Grid.ofRows
private theorem box27033_8_gram22_left_eq : splitChild? row27033Orientation.signs box27033_8_gram22_run0 0 0 4 7 (-120600905829185) false = box27033_8_gram22_left := by decide +kernel

private def box27033_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram22_run0 0 0 4 7 (-120600905829185) true).map Grid.toRows)
private def box27033_8_gram22_right : Option (Grid 12) := box27033_8_gram22_rightRows.map Grid.ofRows
private theorem box27033_8_gram22_right_eq : splitChild? row27033Orientation.signs box27033_8_gram22_run0 0 0 4 7 (-120600905829185) true = box27033_8_gram22_right := by decide +kernel

private def box27033_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram22_left.bind (run row27033Orientation.signs 3 0x719473645041))).map Grid.toRows)
private def box27033_8_gram23_run0 : Option (Grid 12) := box27033_8_gram23_run0Rows.map Grid.ofRows
private theorem box27033_8_gram23_run0_eq : (box27033_8_gram22_left.bind (run row27033Orientation.signs 3 0x719473645041)) = box27033_8_gram23_run0 := by decide +kernel

private theorem box27033_8_gram23_run : box27033_8_gram22_left.bind (run row27033Orientation.signs 3 0x719473645041) = box27033_8_gram23_run0 :=
  box27033_8_gram23_run0_eq

private def box27033_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram23_run0 0 0 0 7 (160892363325204) false).map Grid.toRows)
private def box27033_8_gram23_left : Option (Grid 12) := box27033_8_gram23_leftRows.map Grid.ofRows
private theorem box27033_8_gram23_left_eq : splitChild? row27033Orientation.signs box27033_8_gram23_run0 0 0 0 7 (160892363325204) false = box27033_8_gram23_left := by decide +kernel

private def box27033_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram23_run0 0 0 0 7 (160892363325204) true).map Grid.toRows)
private def box27033_8_gram23_right : Option (Grid 12) := box27033_8_gram23_rightRows.map Grid.ofRows
private theorem box27033_8_gram23_right_eq : splitChild? row27033Orientation.signs box27033_8_gram23_run0 0 0 0 7 (160892363325204) true = box27033_8_gram23_right := by decide +kernel

private def box27033_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram23_left.bind (run row27033Orientation.signs 1 0x6072))).map Grid.toRows)
private def box27033_8_gram24_run0 : Option (Grid 12) := box27033_8_gram24_run0Rows.map Grid.ofRows
private theorem box27033_8_gram24_run0_eq : (box27033_8_gram23_left.bind (run row27033Orientation.signs 1 0x6072)) = box27033_8_gram24_run0 := by decide +kernel

private theorem box27033_8_gram24_run : box27033_8_gram23_left.bind (run row27033Orientation.signs 1 0x6072) = box27033_8_gram24_run0 :=
  box27033_8_gram24_run0_eq

private def box27033_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram24_run0 0 0 4 7 (-163856856065047) false).map Grid.toRows)
private def box27033_8_gram24_left : Option (Grid 12) := box27033_8_gram24_leftRows.map Grid.ofRows
private theorem box27033_8_gram24_left_eq : splitChild? row27033Orientation.signs box27033_8_gram24_run0 0 0 4 7 (-163856856065047) false = box27033_8_gram24_left := by decide +kernel

private def box27033_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram24_run0 0 0 4 7 (-163856856065047) true).map Grid.toRows)
private def box27033_8_gram24_right : Option (Grid 12) := box27033_8_gram24_rightRows.map Grid.ofRows
private theorem box27033_8_gram24_right_eq : splitChild? row27033Orientation.signs box27033_8_gram24_run0 0 0 4 7 (-163856856065047) true = box27033_8_gram24_right := by decide +kernel

private theorem box27033_8_gram25_run : box27033_8_gram24_left.bind (run row27033Orientation.signs 0 0x0) = box27033_8_gram24_left :=
  run_from_zero row27033Orientation.signs 0 box27033_8_gram24_left

private def box27033_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram24_left 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27033_8_gram25_left : Option (Grid 12) := box27033_8_gram25_leftRows.map Grid.ofRows
private theorem box27033_8_gram25_left_eq : splitChild? row27033Orientation.signs box27033_8_gram24_left 0 0 0 7 (137782141837352) false = box27033_8_gram25_left := by decide +kernel

private def box27033_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram24_left 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27033_8_gram25_right : Option (Grid 12) := box27033_8_gram25_rightRows.map Grid.ofRows
private theorem box27033_8_gram25_right_eq : splitChild? row27033Orientation.signs box27033_8_gram24_left 0 0 0 7 (137782141837352) true = box27033_8_gram25_right := by decide +kernel

private def box27033_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram25_left.bind (run row27033Orientation.signs 5 0xb7323270732032b77340))).map Grid.toRows)
private def box27033_8_gram26_run0 : Option (Grid 12) := box27033_8_gram26_run0Rows.map Grid.ofRows
private theorem box27033_8_gram26_run0_eq : (box27033_8_gram25_left.bind (run row27033Orientation.signs 5 0xb7323270732032b77340)) = box27033_8_gram26_run0 := by decide +kernel

private theorem box27033_8_gram26_run : box27033_8_gram25_left.bind (run row27033Orientation.signs 5 0xb7323270732032b77340) = box27033_8_gram26_run0 :=
  box27033_8_gram26_run0_eq

def box27033_8_gram26 : Tree 12 := .close 5 0xb7323270732032b77340
private theorem box27033_8_gram26_checked : box27033_8_gram26.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box27033_8_gram26_run (by decide +kernel)

private def box27033_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram25_right.bind (run row27033Orientation.signs 7 0xb083b07373b2b372327073407320))).map Grid.toRows)
private def box27033_8_gram27_run0 : Option (Grid 12) := box27033_8_gram27_run0Rows.map Grid.ofRows
private theorem box27033_8_gram27_run0_eq : (box27033_8_gram25_right.bind (run row27033Orientation.signs 7 0xb083b07373b2b372327073407320)) = box27033_8_gram27_run0 := by decide +kernel

private theorem box27033_8_gram27_run : box27033_8_gram25_right.bind (run row27033Orientation.signs 7 0xb083b07373b2b372327073407320) = box27033_8_gram27_run0 :=
  box27033_8_gram27_run0_eq

def box27033_8_gram27 : Tree 12 := .close 7 0xb083b07373b2b372327073407320
private theorem box27033_8_gram27_checked : box27033_8_gram27.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box27033_8_gram27_run (by decide +kernel)

def box27033_8_gram25 : Tree 12 := .split 0 0x0 0 7 (137782141837352) box27033_8_gram26 box27033_8_gram27
private theorem box27033_8_gram25_checked : box27033_8_gram25.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box27033_8_gram25_run box27033_8_gram25_left_eq box27033_8_gram25_right_eq box27033_8_gram26_checked box27033_8_gram27_checked

private theorem box27033_8_gram28_run : box27033_8_gram24_right.bind (run row27033Orientation.signs 0 0x0) = box27033_8_gram24_right :=
  run_from_zero row27033Orientation.signs 0 box27033_8_gram24_right

private def box27033_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram24_right 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27033_8_gram28_left : Option (Grid 12) := box27033_8_gram28_leftRows.map Grid.ofRows
private theorem box27033_8_gram28_left_eq : splitChild? row27033Orientation.signs box27033_8_gram24_right 0 0 0 7 (137782141837352) false = box27033_8_gram28_left := by decide +kernel

private def box27033_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram24_right 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27033_8_gram28_right : Option (Grid 12) := box27033_8_gram28_rightRows.map Grid.ofRows
private theorem box27033_8_gram28_right_eq : splitChild? row27033Orientation.signs box27033_8_gram24_right 0 0 0 7 (137782141837352) true = box27033_8_gram28_right := by decide +kernel

private def box27033_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram28_left.bind (run row27033Orientation.signs 7 0x7560764075405410507660727640))).map Grid.toRows)
private def box27033_8_gram29_run0 : Option (Grid 12) := box27033_8_gram29_run0Rows.map Grid.ofRows
private theorem box27033_8_gram29_run0_eq : (box27033_8_gram28_left.bind (run row27033Orientation.signs 7 0x7560764075405410507660727640)) = box27033_8_gram29_run0 := by decide +kernel

private theorem box27033_8_gram29_run : box27033_8_gram28_left.bind (run row27033Orientation.signs 7 0x7560764075405410507660727640) = box27033_8_gram29_run0 :=
  box27033_8_gram29_run0_eq

def box27033_8_gram29 : Tree 12 := .close 7 0x7560764075405410507660727640
private theorem box27033_8_gram29_checked : box27033_8_gram29.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box27033_8_gram29_run (by decide +kernel)

private def box27033_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram28_right.bind (run row27033Orientation.signs 17 0xb732b271b72171b0b140b730b13071302130b483b08373b2b372b072327073407320))).map Grid.toRows)
private def box27033_8_gram30_run0 : Option (Grid 12) := box27033_8_gram30_run0Rows.map Grid.ofRows
private theorem box27033_8_gram30_run0_eq : (box27033_8_gram28_right.bind (run row27033Orientation.signs 17 0xb732b271b72171b0b140b730b13071302130b483b08373b2b372b072327073407320)) = box27033_8_gram30_run0 := by decide +kernel

private theorem box27033_8_gram30_run : box27033_8_gram28_right.bind (run row27033Orientation.signs 17 0xb732b271b72171b0b140b730b13071302130b483b08373b2b372b072327073407320) = box27033_8_gram30_run0 :=
  box27033_8_gram30_run0_eq

def box27033_8_gram30 : Tree 12 := .close 17 0xb732b271b72171b0b140b730b13071302130b483b08373b2b372b072327073407320
private theorem box27033_8_gram30_checked : box27033_8_gram30.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box27033_8_gram30_run (by decide +kernel)

def box27033_8_gram28 : Tree 12 := .split 0 0x0 0 7 (137782141837352) box27033_8_gram29 box27033_8_gram30
private theorem box27033_8_gram28_checked : box27033_8_gram28.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box27033_8_gram28_run box27033_8_gram28_left_eq box27033_8_gram28_right_eq box27033_8_gram29_checked box27033_8_gram30_checked

def box27033_8_gram24 : Tree 12 := .split 1 0x6072 4 7 (-163856856065047) box27033_8_gram25 box27033_8_gram28
private theorem box27033_8_gram24_checked : box27033_8_gram24.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box27033_8_gram24_run box27033_8_gram24_left_eq box27033_8_gram24_right_eq box27033_8_gram25_checked box27033_8_gram28_checked

private def box27033_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram23_right.bind (run row27033Orientation.signs 32 0xb732b271b7217160b1406140b1302130321021b77364b083b4737653b14373b271b2b3726072b49063402130321021b79075b1947364b0837653b37260723270756071307320))).map Grid.toRows)
private def box27033_8_gram31_run0 : Option (Grid 12) := box27033_8_gram31_run0Rows.map Grid.ofRows
private theorem box27033_8_gram31_run0_eq : (box27033_8_gram23_right.bind (run row27033Orientation.signs 32 0xb732b271b7217160b1406140b1302130321021b77364b083b4737653b14373b271b2b3726072b49063402130321021b79075b1947364b0837653b37260723270756071307320)) = box27033_8_gram31_run0 := by decide +kernel

private def box27033_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram31_run0.bind (run row27033Orientation.signs 3 0xb732b271b721))).map Grid.toRows)
private def box27033_8_gram31_run32 : Option (Grid 12) := box27033_8_gram31_run32Rows.map Grid.ofRows
private theorem box27033_8_gram31_run32_eq : (box27033_8_gram31_run0.bind (run row27033Orientation.signs 3 0xb732b271b721)) = box27033_8_gram31_run32 := by decide +kernel

private theorem box27033_8_gram31_run : box27033_8_gram23_right.bind (run row27033Orientation.signs 35 0xb732b271b7217160b1406140b1302130321021b77364b083b4737653b14373b271b2b3726072b49063402130321021b79075b1947364b0837653b37260723270756071307320) = box27033_8_gram31_run32 :=
  run_from_eq row27033Orientation.signs 32 3 0xb732b271b7217160b1406140b1302130321021b77364b083b4737653b14373b271b2b3726072b49063402130321021b79075b1947364b0837653b37260723270756071307320 box27033_8_gram31_run0_eq (box27033_8_gram31_run32_eq)

def box27033_8_gram31 : Tree 12 := .close 35 0xb732b271b7217160b1406140b1302130321021b77364b083b4737653b14373b271b2b3726072b49063402130321021b79075b1947364b0837653b37260723270756071307320
private theorem box27033_8_gram31_checked : box27033_8_gram31.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box27033_8_gram31_run (by decide +kernel)

def box27033_8_gram23 : Tree 12 := .split 3 0x719473645041 0 7 (160892363325204) box27033_8_gram24 box27033_8_gram31
private theorem box27033_8_gram23_checked : box27033_8_gram23.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box27033_8_gram23_run box27033_8_gram23_left_eq box27033_8_gram23_right_eq box27033_8_gram24_checked box27033_8_gram31_checked

private def box27033_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram22_right.bind (run row27033Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27033_8_gram32_run0 : Option (Grid 12) := box27033_8_gram32_run0Rows.map Grid.ofRows
private theorem box27033_8_gram32_run0_eq : (box27033_8_gram22_right.bind (run row27033Orientation.signs 1 0x4297)) = box27033_8_gram32_run0 := by decide +kernel

private theorem box27033_8_gram32_run : box27033_8_gram22_right.bind (run row27033Orientation.signs 1 0x4297) = box27033_8_gram32_run0 :=
  box27033_8_gram32_run0_eq

private def box27033_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram32_run0 0 0 0 7 (160892363325204) false).map Grid.toRows)
private def box27033_8_gram32_left : Option (Grid 12) := box27033_8_gram32_leftRows.map Grid.ofRows
private theorem box27033_8_gram32_left_eq : splitChild? row27033Orientation.signs box27033_8_gram32_run0 0 0 0 7 (160892363325204) false = box27033_8_gram32_left := by decide +kernel

private def box27033_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_8_gram32_run0 0 0 0 7 (160892363325204) true).map Grid.toRows)
private def box27033_8_gram32_right : Option (Grid 12) := box27033_8_gram32_rightRows.map Grid.ofRows
private theorem box27033_8_gram32_right_eq : splitChild? row27033Orientation.signs box27033_8_gram32_run0 0 0 0 7 (160892363325204) true = box27033_8_gram32_right := by decide +kernel

private def box27033_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram32_left.bind (run row27033Orientation.signs 6 0x706560745074756370627640))).map Grid.toRows)
private def box27033_8_gram33_run0 : Option (Grid 12) := box27033_8_gram33_run0Rows.map Grid.ofRows
private theorem box27033_8_gram33_run0_eq : (box27033_8_gram32_left.bind (run row27033Orientation.signs 6 0x706560745074756370627640)) = box27033_8_gram33_run0 := by decide +kernel

private theorem box27033_8_gram33_run : box27033_8_gram32_left.bind (run row27033Orientation.signs 6 0x706560745074756370627640) = box27033_8_gram33_run0 :=
  box27033_8_gram33_run0_eq

def box27033_8_gram33 : Tree 12 := .close 6 0x706560745074756370627640
private theorem box27033_8_gram33_checked : box27033_8_gram33.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box27033_8_gram33_run (by decide +kernel)

private def box27033_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_8_gram32_right.bind (run row27033Orientation.signs 16 0x421042b721b74297749671627642423142302130321021b7b194765371407320))).map Grid.toRows)
private def box27033_8_gram34_run0 : Option (Grid 12) := box27033_8_gram34_run0Rows.map Grid.ofRows
private theorem box27033_8_gram34_run0_eq : (box27033_8_gram32_right.bind (run row27033Orientation.signs 16 0x421042b721b74297749671627642423142302130321021b7b194765371407320)) = box27033_8_gram34_run0 := by decide +kernel

private theorem box27033_8_gram34_run : box27033_8_gram32_right.bind (run row27033Orientation.signs 16 0x421042b721b74297749671627642423142302130321021b7b194765371407320) = box27033_8_gram34_run0 :=
  box27033_8_gram34_run0_eq

def box27033_8_gram34 : Tree 12 := .close 16 0x421042b721b74297749671627642423142302130321021b7b194765371407320
private theorem box27033_8_gram34_checked : box27033_8_gram34.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box27033_8_gram34_run (by decide +kernel)

def box27033_8_gram32 : Tree 12 := .split 1 0x4297 0 7 (160892363325204) box27033_8_gram33 box27033_8_gram34
private theorem box27033_8_gram32_checked : box27033_8_gram32.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box27033_8_gram32_run box27033_8_gram32_left_eq box27033_8_gram32_right_eq box27033_8_gram33_checked box27033_8_gram34_checked

def box27033_8_gram22 : Tree 12 := .split 8 0x6340b1406310b072b062614060727320 4 7 (-120600905829185) box27033_8_gram23 box27033_8_gram32
private theorem box27033_8_gram22_checked : box27033_8_gram22.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27033_8_gram22_run box27033_8_gram22_left_eq box27033_8_gram22_right_eq box27033_8_gram23_checked box27033_8_gram32_checked

def box27033_8_gram0 : Tree 12 := .split 12 0x321093419041213032109154549192b774957195915476b2 0 7 (114671920349500) box27033_8_gram1 box27033_8_gram22
private theorem box27033_8_gram0_checked : box27033_8_gram0.checkToFrom row27033Orientation.signs (fun _ => false) box27033_8_start = true :=
  Tree.checkToFrom_split_eq box27033_8_gram0_run box27033_8_gram0_left_eq box27033_8_gram0_right_eq box27033_8_gram1_checked box27033_8_gram22_checked

def box27033_8 : CoherenceTree 12 := .box box27033_8_gram0

theorem box27033_8_checked : box27033_8.withAngles row27033Pattern row27033Orientation.signs row27033Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27033Pattern) (s := row27033Orientation.signs) (cuts := row27033Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27033_8_gram0)
    box27033_8_start_eq box27033_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
