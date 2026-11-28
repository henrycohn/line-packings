module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27033 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27033_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27033Pattern row27033Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27033_13_start : Option (Grid 12) := box27033_13_startRows.map Grid.ofRows
private theorem box27033_13_start_eq : (some (angleStart row27033Pattern row27033Cuts (208590549928640, 208959985835573))) = box27033_13_start := by decide +kernel

private def box27033_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_start.bind (run row27033Orientation.signs 10 0x504121303210b194549192b774957195915476b2))).map Grid.toRows)
private def box27033_13_gram0_run0 : Option (Grid 12) := box27033_13_gram0_run0Rows.map Grid.ofRows
private theorem box27033_13_gram0_run0_eq : (box27033_13_start.bind (run row27033Orientation.signs 10 0x504121303210b194549192b774957195915476b2)) = box27033_13_gram0_run0 := by decide +kernel

private theorem box27033_13_gram0_run : box27033_13_start.bind (run row27033Orientation.signs 10 0x504121303210b194549192b774957195915476b2) = box27033_13_gram0_run0 :=
  box27033_13_gram0_run0_eq

private def box27033_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram0_run0 0 0 0 7 (118321138968950) false).map Grid.toRows)
private def box27033_13_gram0_left : Option (Grid 12) := box27033_13_gram0_leftRows.map Grid.ofRows
private theorem box27033_13_gram0_left_eq : splitChild? row27033Orientation.signs box27033_13_gram0_run0 0 0 0 7 (118321138968950) false = box27033_13_gram0_left := by decide +kernel

private def box27033_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram0_run0 0 0 0 7 (118321138968950) true).map Grid.toRows)
private def box27033_13_gram0_right : Option (Grid 12) := box27033_13_gram0_rightRows.map Grid.ofRows
private theorem box27033_13_gram0_right_eq : splitChild? row27033Orientation.signs box27033_13_gram0_run0 0 0 0 7 (118321138968950) true = box27033_13_gram0_right := by decide +kernel

private theorem box27033_13_gram1_run : box27033_13_gram0_left.bind (run row27033Orientation.signs 0 0x0) = box27033_13_gram0_left :=
  run_from_zero row27033Orientation.signs 0 box27033_13_gram0_left

private def box27033_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram0_left 0 0 4 7 (-127361702122170) false).map Grid.toRows)
private def box27033_13_gram1_left : Option (Grid 12) := box27033_13_gram1_leftRows.map Grid.ofRows
private theorem box27033_13_gram1_left_eq : splitChild? row27033Orientation.signs box27033_13_gram0_left 0 0 4 7 (-127361702122170) false = box27033_13_gram1_left := by decide +kernel

private def box27033_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram0_left 0 0 4 7 (-127361702122170) true).map Grid.toRows)
private def box27033_13_gram1_right : Option (Grid 12) := box27033_13_gram1_rightRows.map Grid.ofRows
private theorem box27033_13_gram1_right_eq : splitChild? row27033Orientation.signs box27033_13_gram0_left 0 0 4 7 (-127361702122170) true = box27033_13_gram1_right := by decide +kernel

private theorem box27033_13_gram2_run : box27033_13_gram1_left.bind (run row27033Orientation.signs 0 0x0) = box27033_13_gram1_left :=
  run_from_zero row27033Orientation.signs 0 box27033_13_gram1_left

private def box27033_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram1_left 0 0 0 7 (73001715535639) false).map Grid.toRows)
private def box27033_13_gram2_left : Option (Grid 12) := box27033_13_gram2_leftRows.map Grid.ofRows
private theorem box27033_13_gram2_left_eq : splitChild? row27033Orientation.signs box27033_13_gram1_left 0 0 0 7 (73001715535639) false = box27033_13_gram2_left := by decide +kernel

private def box27033_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram1_left 0 0 0 7 (73001715535639) true).map Grid.toRows)
private def box27033_13_gram2_right : Option (Grid 12) := box27033_13_gram2_rightRows.map Grid.ofRows
private theorem box27033_13_gram2_right_eq : splitChild? row27033Orientation.signs box27033_13_gram1_left 0 0 0 7 (73001715535639) true = box27033_13_gram2_right := by decide +kernel

private theorem box27033_13_gram3_run : box27033_13_gram2_left.bind (run row27033Orientation.signs 0 0x0) = box27033_13_gram2_left :=
  run_from_zero row27033Orientation.signs 0 box27033_13_gram2_left

private def box27033_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram2_left 0 0 4 7 (-168160843978872) false).map Grid.toRows)
private def box27033_13_gram3_left : Option (Grid 12) := box27033_13_gram3_leftRows.map Grid.ofRows
private theorem box27033_13_gram3_left_eq : splitChild? row27033Orientation.signs box27033_13_gram2_left 0 0 4 7 (-168160843978872) false = box27033_13_gram3_left := by decide +kernel

private def box27033_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram2_left 0 0 4 7 (-168160843978872) true).map Grid.toRows)
private def box27033_13_gram3_right : Option (Grid 12) := box27033_13_gram3_rightRows.map Grid.ofRows
private theorem box27033_13_gram3_right_eq : splitChild? row27033Orientation.signs box27033_13_gram2_left 0 0 4 7 (-168160843978872) true = box27033_13_gram3_right := by decide +kernel

private def box27033_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram3_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_13_gram4_run0 : Option (Grid 12) := box27033_13_gram4_run0Rows.map Grid.ofRows
private theorem box27033_13_gram4_run0_eq : (box27033_13_gram3_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_13_gram4_run0 := by decide +kernel

private theorem box27033_13_gram4_run : box27033_13_gram3_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_13_gram4_run0 :=
  box27033_13_gram4_run0_eq

private def box27033_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram4_run0 0 0 0 7 (50342003818983) false).map Grid.toRows)
private def box27033_13_gram4_left : Option (Grid 12) := box27033_13_gram4_leftRows.map Grid.ofRows
private theorem box27033_13_gram4_left_eq : splitChild? row27033Orientation.signs box27033_13_gram4_run0 0 0 0 7 (50342003818983) false = box27033_13_gram4_left := by decide +kernel

private def box27033_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram4_run0 0 0 0 7 (50342003818983) true).map Grid.toRows)
private def box27033_13_gram4_right : Option (Grid 12) := box27033_13_gram4_rightRows.map Grid.ofRows
private theorem box27033_13_gram4_right_eq : splitChild? row27033Orientation.signs box27033_13_gram4_run0 0 0 0 7 (50342003818983) true = box27033_13_gram4_right := by decide +kernel

private def box27033_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram4_left.bind (run row27033Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27033_13_gram5_run0 : Option (Grid 12) := box27033_13_gram5_run0Rows.map Grid.ofRows
private theorem box27033_13_gram5_run0_eq : (box27033_13_gram4_left.bind (run row27033Orientation.signs 1 0x9072)) = box27033_13_gram5_run0 := by decide +kernel

private theorem box27033_13_gram5_run : box27033_13_gram4_left.bind (run row27033Orientation.signs 1 0x9072) = box27033_13_gram5_run0 :=
  box27033_13_gram5_run0_eq

private def box27033_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram5_run0 0 0 4 7 (-188560414907223) false).map Grid.toRows)
private def box27033_13_gram5_left : Option (Grid 12) := box27033_13_gram5_leftRows.map Grid.ofRows
private theorem box27033_13_gram5_left_eq : splitChild? row27033Orientation.signs box27033_13_gram5_run0 0 0 4 7 (-188560414907223) false = box27033_13_gram5_left := by decide +kernel

private def box27033_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram5_run0 0 0 4 7 (-188560414907223) true).map Grid.toRows)
private def box27033_13_gram5_right : Option (Grid 12) := box27033_13_gram5_rightRows.map Grid.ofRows
private theorem box27033_13_gram5_right_eq : splitChild? row27033Orientation.signs box27033_13_gram5_run0 0 0 4 7 (-188560414907223) true = box27033_13_gram5_right := by decide +kernel

private def box27033_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram5_left.bind (run row27033Orientation.signs 6 0x709490749041917471947140))).map Grid.toRows)
private def box27033_13_gram6_run0 : Option (Grid 12) := box27033_13_gram6_run0Rows.map Grid.ofRows
private theorem box27033_13_gram6_run0_eq : (box27033_13_gram5_left.bind (run row27033Orientation.signs 6 0x709490749041917471947140)) = box27033_13_gram6_run0 := by decide +kernel

private theorem box27033_13_gram6_run : box27033_13_gram5_left.bind (run row27033Orientation.signs 6 0x709490749041917471947140) = box27033_13_gram6_run0 :=
  box27033_13_gram6_run0_eq

def box27033_13_gram6 : Tree 12 := .close 6 0x709490749041917471947140
private theorem box27033_13_gram6_checked : box27033_13_gram6.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box27033_13_gram6_run (by decide +kernel)

private def box27033_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram5_right.bind (run row27033Orientation.signs 5 0x70949074904191747140))).map Grid.toRows)
private def box27033_13_gram7_run0 : Option (Grid 12) := box27033_13_gram7_run0Rows.map Grid.ofRows
private theorem box27033_13_gram7_run0_eq : (box27033_13_gram5_right.bind (run row27033Orientation.signs 5 0x70949074904191747140)) = box27033_13_gram7_run0 := by decide +kernel

private theorem box27033_13_gram7_run : box27033_13_gram5_right.bind (run row27033Orientation.signs 5 0x70949074904191747140) = box27033_13_gram7_run0 :=
  box27033_13_gram7_run0_eq

def box27033_13_gram7 : Tree 12 := .close 5 0x70949074904191747140
private theorem box27033_13_gram7_checked : box27033_13_gram7.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box27033_13_gram7_run (by decide +kernel)

def box27033_13_gram5 : Tree 12 := .split 1 0x9072 4 7 (-188560414907223) box27033_13_gram6 box27033_13_gram7
private theorem box27033_13_gram5_checked : box27033_13_gram5.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box27033_13_gram5_run box27033_13_gram5_left_eq box27033_13_gram5_right_eq box27033_13_gram6_checked box27033_13_gram7_checked

private def box27033_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram4_right.bind (run row27033Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27033_13_gram8_run0 : Option (Grid 12) := box27033_13_gram8_run0Rows.map Grid.ofRows
private theorem box27033_13_gram8_run0_eq : (box27033_13_gram4_right.bind (run row27033Orientation.signs 1 0x9072)) = box27033_13_gram8_run0 := by decide +kernel

private theorem box27033_13_gram8_run : box27033_13_gram4_right.bind (run row27033Orientation.signs 1 0x9072) = box27033_13_gram8_run0 :=
  box27033_13_gram8_run0_eq

private def box27033_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram8_run0 0 0 4 7 (-188560414907223) false).map Grid.toRows)
private def box27033_13_gram8_left : Option (Grid 12) := box27033_13_gram8_leftRows.map Grid.ofRows
private theorem box27033_13_gram8_left_eq : splitChild? row27033Orientation.signs box27033_13_gram8_run0 0 0 4 7 (-188560414907223) false = box27033_13_gram8_left := by decide +kernel

private def box27033_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram8_run0 0 0 4 7 (-188560414907223) true).map Grid.toRows)
private def box27033_13_gram8_right : Option (Grid 12) := box27033_13_gram8_rightRows.map Grid.ofRows
private theorem box27033_13_gram8_right_eq : splitChild? row27033Orientation.signs box27033_13_gram8_run0 0 0 4 7 (-188560414907223) true = box27033_13_gram8_right := by decide +kernel

private def box27033_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram8_left.bind (run row27033Orientation.signs 6 0x709490749041917471407194))).map Grid.toRows)
private def box27033_13_gram9_run0 : Option (Grid 12) := box27033_13_gram9_run0Rows.map Grid.ofRows
private theorem box27033_13_gram9_run0_eq : (box27033_13_gram8_left.bind (run row27033Orientation.signs 6 0x709490749041917471407194)) = box27033_13_gram9_run0 := by decide +kernel

private theorem box27033_13_gram9_run : box27033_13_gram8_left.bind (run row27033Orientation.signs 6 0x709490749041917471407194) = box27033_13_gram9_run0 :=
  box27033_13_gram9_run0_eq

def box27033_13_gram9 : Tree 12 := .close 6 0x709490749041917471407194
private theorem box27033_13_gram9_checked : box27033_13_gram9.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27033_13_gram9_run (by decide +kernel)

private def box27033_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram8_right.bind (run row27033Orientation.signs 4 0x1094917490747140))).map Grid.toRows)
private def box27033_13_gram10_run0 : Option (Grid 12) := box27033_13_gram10_run0Rows.map Grid.ofRows
private theorem box27033_13_gram10_run0_eq : (box27033_13_gram8_right.bind (run row27033Orientation.signs 4 0x1094917490747140)) = box27033_13_gram10_run0 := by decide +kernel

private theorem box27033_13_gram10_run : box27033_13_gram8_right.bind (run row27033Orientation.signs 4 0x1094917490747140) = box27033_13_gram10_run0 :=
  box27033_13_gram10_run0_eq

def box27033_13_gram10 : Tree 12 := .close 4 0x1094917490747140
private theorem box27033_13_gram10_checked : box27033_13_gram10.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27033_13_gram10_run (by decide +kernel)

def box27033_13_gram8 : Tree 12 := .split 1 0x9072 4 7 (-188560414907223) box27033_13_gram9 box27033_13_gram10
private theorem box27033_13_gram8_checked : box27033_13_gram8.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27033_13_gram8_run box27033_13_gram8_left_eq box27033_13_gram8_right_eq box27033_13_gram9_checked box27033_13_gram10_checked

def box27033_13_gram4 : Tree 12 := .split 1 0x7194 0 7 (50342003818983) box27033_13_gram5 box27033_13_gram8
private theorem box27033_13_gram4_checked : box27033_13_gram4.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box27033_13_gram4_run box27033_13_gram4_left_eq box27033_13_gram4_right_eq box27033_13_gram5_checked box27033_13_gram8_checked

private def box27033_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram3_right.bind (run row27033Orientation.signs 1 0x6074))).map Grid.toRows)
private def box27033_13_gram11_run0 : Option (Grid 12) := box27033_13_gram11_run0Rows.map Grid.ofRows
private theorem box27033_13_gram11_run0_eq : (box27033_13_gram3_right.bind (run row27033Orientation.signs 1 0x6074)) = box27033_13_gram11_run0 := by decide +kernel

private theorem box27033_13_gram11_run : box27033_13_gram3_right.bind (run row27033Orientation.signs 1 0x6074) = box27033_13_gram11_run0 :=
  box27033_13_gram11_run0_eq

private def box27033_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram11_run0 0 0 0 7 (50342003818983) false).map Grid.toRows)
private def box27033_13_gram11_left : Option (Grid 12) := box27033_13_gram11_leftRows.map Grid.ofRows
private theorem box27033_13_gram11_left_eq : splitChild? row27033Orientation.signs box27033_13_gram11_run0 0 0 0 7 (50342003818983) false = box27033_13_gram11_left := by decide +kernel

private def box27033_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram11_run0 0 0 0 7 (50342003818983) true).map Grid.toRows)
private def box27033_13_gram11_right : Option (Grid 12) := box27033_13_gram11_rightRows.map Grid.ofRows
private theorem box27033_13_gram11_right_eq : splitChild? row27033Orientation.signs box27033_13_gram11_run0 0 0 0 7 (50342003818983) true = box27033_13_gram11_right := by decide +kernel

private def box27033_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram11_left.bind (run row27033Orientation.signs 5 0x70646072764060727640))).map Grid.toRows)
private def box27033_13_gram12_run0 : Option (Grid 12) := box27033_13_gram12_run0Rows.map Grid.ofRows
private theorem box27033_13_gram12_run0_eq : (box27033_13_gram11_left.bind (run row27033Orientation.signs 5 0x70646072764060727640)) = box27033_13_gram12_run0 := by decide +kernel

private theorem box27033_13_gram12_run : box27033_13_gram11_left.bind (run row27033Orientation.signs 5 0x70646072764060727640) = box27033_13_gram12_run0 :=
  box27033_13_gram12_run0_eq

def box27033_13_gram12 : Tree 12 := .close 5 0x70646072764060727640
private theorem box27033_13_gram12_checked : box27033_13_gram12.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27033_13_gram12_run (by decide +kernel)

private def box27033_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram11_right.bind (run row27033Orientation.signs 6 0x647076407620607460727620))).map Grid.toRows)
private def box27033_13_gram13_run0 : Option (Grid 12) := box27033_13_gram13_run0Rows.map Grid.ofRows
private theorem box27033_13_gram13_run0_eq : (box27033_13_gram11_right.bind (run row27033Orientation.signs 6 0x647076407620607460727620)) = box27033_13_gram13_run0 := by decide +kernel

private theorem box27033_13_gram13_run : box27033_13_gram11_right.bind (run row27033Orientation.signs 6 0x647076407620607460727620) = box27033_13_gram13_run0 :=
  box27033_13_gram13_run0_eq

def box27033_13_gram13 : Tree 12 := .close 6 0x647076407620607460727620
private theorem box27033_13_gram13_checked : box27033_13_gram13.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box27033_13_gram13_run (by decide +kernel)

def box27033_13_gram11 : Tree 12 := .split 1 0x6074 0 7 (50342003818983) box27033_13_gram12 box27033_13_gram13
private theorem box27033_13_gram11_checked : box27033_13_gram11.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box27033_13_gram11_run box27033_13_gram11_left_eq box27033_13_gram11_right_eq box27033_13_gram12_checked box27033_13_gram13_checked

def box27033_13_gram3 : Tree 12 := .split 0 0x0 4 7 (-168160843978872) box27033_13_gram4 box27033_13_gram11
private theorem box27033_13_gram3_checked : box27033_13_gram3.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box27033_13_gram3_run box27033_13_gram3_left_eq box27033_13_gram3_right_eq box27033_13_gram4_checked box27033_13_gram11_checked

private def box27033_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram2_right.bind (run row27033Orientation.signs 1 0x6072))).map Grid.toRows)
private def box27033_13_gram14_run0 : Option (Grid 12) := box27033_13_gram14_run0Rows.map Grid.ofRows
private theorem box27033_13_gram14_run0_eq : (box27033_13_gram2_right.bind (run row27033Orientation.signs 1 0x6072)) = box27033_13_gram14_run0 := by decide +kernel

private theorem box27033_13_gram14_run : box27033_13_gram2_right.bind (run row27033Orientation.signs 1 0x6072) = box27033_13_gram14_run0 :=
  box27033_13_gram14_run0_eq

private def box27033_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram14_run0 0 0 4 7 (-168160843978872) false).map Grid.toRows)
private def box27033_13_gram14_left : Option (Grid 12) := box27033_13_gram14_leftRows.map Grid.ofRows
private theorem box27033_13_gram14_left_eq : splitChild? row27033Orientation.signs box27033_13_gram14_run0 0 0 4 7 (-168160843978872) false = box27033_13_gram14_left := by decide +kernel

private def box27033_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram14_run0 0 0 4 7 (-168160843978872) true).map Grid.toRows)
private def box27033_13_gram14_right : Option (Grid 12) := box27033_13_gram14_rightRows.map Grid.ofRows
private theorem box27033_13_gram14_right_eq : splitChild? row27033Orientation.signs box27033_13_gram14_run0 0 0 4 7 (-168160843978872) true = box27033_13_gram14_right := by decide +kernel

private def box27033_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram14_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_13_gram15_run0 : Option (Grid 12) := box27033_13_gram15_run0Rows.map Grid.ofRows
private theorem box27033_13_gram15_run0_eq : (box27033_13_gram14_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_13_gram15_run0 := by decide +kernel

private theorem box27033_13_gram15_run : box27033_13_gram14_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_13_gram15_run0 :=
  box27033_13_gram15_run0_eq

private def box27033_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram15_run0 0 0 0 7 (95661427252294) false).map Grid.toRows)
private def box27033_13_gram15_left : Option (Grid 12) := box27033_13_gram15_leftRows.map Grid.ofRows
private theorem box27033_13_gram15_left_eq : splitChild? row27033Orientation.signs box27033_13_gram15_run0 0 0 0 7 (95661427252294) false = box27033_13_gram15_left := by decide +kernel

private def box27033_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram15_run0 0 0 0 7 (95661427252294) true).map Grid.toRows)
private def box27033_13_gram15_right : Option (Grid 12) := box27033_13_gram15_rightRows.map Grid.ofRows
private theorem box27033_13_gram15_right_eq : splitChild? row27033Orientation.signs box27033_13_gram15_run0 0 0 0 7 (95661427252294) true = box27033_13_gram15_right := by decide +kernel

private def box27033_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram15_left.bind (run row27033Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27033_13_gram16_run0 : Option (Grid 12) := box27033_13_gram16_run0Rows.map Grid.ofRows
private theorem box27033_13_gram16_run0_eq : (box27033_13_gram15_left.bind (run row27033Orientation.signs 1 0x9072)) = box27033_13_gram16_run0 := by decide +kernel

private theorem box27033_13_gram16_run : box27033_13_gram15_left.bind (run row27033Orientation.signs 1 0x9072) = box27033_13_gram16_run0 :=
  box27033_13_gram16_run0_eq

private def box27033_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram16_run0 0 0 4 7 (-188560414907223) false).map Grid.toRows)
private def box27033_13_gram16_left : Option (Grid 12) := box27033_13_gram16_leftRows.map Grid.ofRows
private theorem box27033_13_gram16_left_eq : splitChild? row27033Orientation.signs box27033_13_gram16_run0 0 0 4 7 (-188560414907223) false = box27033_13_gram16_left := by decide +kernel

private def box27033_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram16_run0 0 0 4 7 (-188560414907223) true).map Grid.toRows)
private def box27033_13_gram16_right : Option (Grid 12) := box27033_13_gram16_rightRows.map Grid.ofRows
private theorem box27033_13_gram16_right_eq : splitChild? row27033Orientation.signs box27033_13_gram16_run0 0 0 4 7 (-188560414907223) true = box27033_13_gram16_right := by decide +kernel

private def box27033_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram16_left.bind (run row27033Orientation.signs 10 0x7094907490319174907193417140719491747140))).map Grid.toRows)
private def box27033_13_gram17_run0 : Option (Grid 12) := box27033_13_gram17_run0Rows.map Grid.ofRows
private theorem box27033_13_gram17_run0_eq : (box27033_13_gram16_left.bind (run row27033Orientation.signs 10 0x7094907490319174907193417140719491747140)) = box27033_13_gram17_run0 := by decide +kernel

private theorem box27033_13_gram17_run : box27033_13_gram16_left.bind (run row27033Orientation.signs 10 0x7094907490319174907193417140719491747140) = box27033_13_gram17_run0 :=
  box27033_13_gram17_run0_eq

def box27033_13_gram17 : Tree 12 := .close 10 0x7094907490319174907193417140719491747140
private theorem box27033_13_gram17_checked : box27033_13_gram17.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box27033_13_gram17_run (by decide +kernel)

private def box27033_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram16_right.bind (run row27033Orientation.signs 4 0x1094917490747140))).map Grid.toRows)
private def box27033_13_gram18_run0 : Option (Grid 12) := box27033_13_gram18_run0Rows.map Grid.ofRows
private theorem box27033_13_gram18_run0_eq : (box27033_13_gram16_right.bind (run row27033Orientation.signs 4 0x1094917490747140)) = box27033_13_gram18_run0 := by decide +kernel

private theorem box27033_13_gram18_run : box27033_13_gram16_right.bind (run row27033Orientation.signs 4 0x1094917490747140) = box27033_13_gram18_run0 :=
  box27033_13_gram18_run0_eq

def box27033_13_gram18 : Tree 12 := .close 4 0x1094917490747140
private theorem box27033_13_gram18_checked : box27033_13_gram18.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box27033_13_gram18_run (by decide +kernel)

def box27033_13_gram16 : Tree 12 := .split 1 0x9072 4 7 (-188560414907223) box27033_13_gram17 box27033_13_gram18
private theorem box27033_13_gram16_checked : box27033_13_gram16.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box27033_13_gram16_run box27033_13_gram16_left_eq box27033_13_gram16_right_eq box27033_13_gram17_checked box27033_13_gram18_checked

private def box27033_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram15_right.bind (run row27033Orientation.signs 4 0xb072b06260727320))).map Grid.toRows)
private def box27033_13_gram19_run0 : Option (Grid 12) := box27033_13_gram19_run0Rows.map Grid.ofRows
private theorem box27033_13_gram19_run0_eq : (box27033_13_gram15_right.bind (run row27033Orientation.signs 4 0xb072b06260727320)) = box27033_13_gram19_run0 := by decide +kernel

private theorem box27033_13_gram19_run : box27033_13_gram15_right.bind (run row27033Orientation.signs 4 0xb072b06260727320) = box27033_13_gram19_run0 :=
  box27033_13_gram19_run0_eq

private def box27033_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram19_run0 0 0 4 7 (-188560414907223) false).map Grid.toRows)
private def box27033_13_gram19_left : Option (Grid 12) := box27033_13_gram19_leftRows.map Grid.ofRows
private theorem box27033_13_gram19_left_eq : splitChild? row27033Orientation.signs box27033_13_gram19_run0 0 0 4 7 (-188560414907223) false = box27033_13_gram19_left := by decide +kernel

private def box27033_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram19_run0 0 0 4 7 (-188560414907223) true).map Grid.toRows)
private def box27033_13_gram19_right : Option (Grid 12) := box27033_13_gram19_rightRows.map Grid.ofRows
private theorem box27033_13_gram19_right_eq : splitChild? row27033Orientation.signs box27033_13_gram19_run0 0 0 4 7 (-188560414907223) true = box27033_13_gram19_right := by decide +kernel

private def box27033_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram19_left.bind (run row27033Orientation.signs 12 0x974090749072903192539341917490717194327073407140))).map Grid.toRows)
private def box27033_13_gram20_run0 : Option (Grid 12) := box27033_13_gram20_run0Rows.map Grid.ofRows
private theorem box27033_13_gram20_run0_eq : (box27033_13_gram19_left.bind (run row27033Orientation.signs 12 0x974090749072903192539341917490717194327073407140)) = box27033_13_gram20_run0 := by decide +kernel

private theorem box27033_13_gram20_run : box27033_13_gram19_left.bind (run row27033Orientation.signs 12 0x974090749072903192539341917490717194327073407140) = box27033_13_gram20_run0 :=
  box27033_13_gram20_run0_eq

def box27033_13_gram20 : Tree 12 := .close 12 0x974090749072903192539341917490717194327073407140
private theorem box27033_13_gram20_checked : box27033_13_gram20.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box27033_13_gram20_run (by decide +kernel)

private def box27033_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram19_right.bind (run row27033Orientation.signs 8 0xb083b0738073b3723270734073417140))).map Grid.toRows)
private def box27033_13_gram21_run0 : Option (Grid 12) := box27033_13_gram21_run0Rows.map Grid.ofRows
private theorem box27033_13_gram21_run0_eq : (box27033_13_gram19_right.bind (run row27033Orientation.signs 8 0xb083b0738073b3723270734073417140)) = box27033_13_gram21_run0 := by decide +kernel

private theorem box27033_13_gram21_run : box27033_13_gram19_right.bind (run row27033Orientation.signs 8 0xb083b0738073b3723270734073417140) = box27033_13_gram21_run0 :=
  box27033_13_gram21_run0_eq

def box27033_13_gram21 : Tree 12 := .close 8 0xb083b0738073b3723270734073417140
private theorem box27033_13_gram21_checked : box27033_13_gram21.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box27033_13_gram21_run (by decide +kernel)

def box27033_13_gram19 : Tree 12 := .split 4 0xb072b06260727320 4 7 (-188560414907223) box27033_13_gram20 box27033_13_gram21
private theorem box27033_13_gram19_checked : box27033_13_gram19.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box27033_13_gram19_run box27033_13_gram19_left_eq box27033_13_gram19_right_eq box27033_13_gram20_checked box27033_13_gram21_checked

def box27033_13_gram15 : Tree 12 := .split 1 0x7194 0 7 (95661427252294) box27033_13_gram16 box27033_13_gram19
private theorem box27033_13_gram15_checked : box27033_13_gram15.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box27033_13_gram15_run box27033_13_gram15_left_eq box27033_13_gram15_right_eq box27033_13_gram16_checked box27033_13_gram19_checked

private def box27033_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram14_right.bind (run row27033Orientation.signs 8 0x70655074607275607640607460727640))).map Grid.toRows)
private def box27033_13_gram22_run0 : Option (Grid 12) := box27033_13_gram22_run0Rows.map Grid.ofRows
private theorem box27033_13_gram22_run0_eq : (box27033_13_gram14_right.bind (run row27033Orientation.signs 8 0x70655074607275607640607460727640)) = box27033_13_gram22_run0 := by decide +kernel

private theorem box27033_13_gram22_run : box27033_13_gram14_right.bind (run row27033Orientation.signs 8 0x70655074607275607640607460727640) = box27033_13_gram22_run0 :=
  box27033_13_gram22_run0_eq

def box27033_13_gram22 : Tree 12 := .close 8 0x70655074607275607640607460727640
private theorem box27033_13_gram22_checked : box27033_13_gram22.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box27033_13_gram22_run (by decide +kernel)

def box27033_13_gram14 : Tree 12 := .split 1 0x6072 4 7 (-168160843978872) box27033_13_gram15 box27033_13_gram22
private theorem box27033_13_gram14_checked : box27033_13_gram14.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27033_13_gram14_run box27033_13_gram14_left_eq box27033_13_gram14_right_eq box27033_13_gram15_checked box27033_13_gram22_checked

def box27033_13_gram2 : Tree 12 := .split 0 0x0 0 7 (73001715535639) box27033_13_gram3 box27033_13_gram14
private theorem box27033_13_gram2_checked : box27033_13_gram2.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27033_13_gram2_run box27033_13_gram2_left_eq box27033_13_gram2_right_eq box27033_13_gram3_checked box27033_13_gram14_checked

private theorem box27033_13_gram23_run : box27033_13_gram1_right.bind (run row27033Orientation.signs 0 0x0) = box27033_13_gram1_right :=
  run_from_zero row27033Orientation.signs 0 box27033_13_gram1_right

private def box27033_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram1_right 0 0 0 7 (73001715535639) false).map Grid.toRows)
private def box27033_13_gram23_left : Option (Grid 12) := box27033_13_gram23_leftRows.map Grid.ofRows
private theorem box27033_13_gram23_left_eq : splitChild? row27033Orientation.signs box27033_13_gram1_right 0 0 0 7 (73001715535639) false = box27033_13_gram23_left := by decide +kernel

private def box27033_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram1_right 0 0 0 7 (73001715535639) true).map Grid.toRows)
private def box27033_13_gram23_right : Option (Grid 12) := box27033_13_gram23_rightRows.map Grid.ofRows
private theorem box27033_13_gram23_right_eq : splitChild? row27033Orientation.signs box27033_13_gram1_right 0 0 0 7 (73001715535639) true = box27033_13_gram23_right := by decide +kernel

private def box27033_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram23_left.bind (run row27033Orientation.signs 8 0x70646072764074956074607276407540))).map Grid.toRows)
private def box27033_13_gram24_run0 : Option (Grid 12) := box27033_13_gram24_run0Rows.map Grid.ofRows
private theorem box27033_13_gram24_run0_eq : (box27033_13_gram23_left.bind (run row27033Orientation.signs 8 0x70646072764074956074607276407540)) = box27033_13_gram24_run0 := by decide +kernel

private theorem box27033_13_gram24_run : box27033_13_gram23_left.bind (run row27033Orientation.signs 8 0x70646072764074956074607276407540) = box27033_13_gram24_run0 :=
  box27033_13_gram24_run0_eq

def box27033_13_gram24 : Tree 12 := .close 8 0x70646072764074956074607276407540
private theorem box27033_13_gram24_checked : box27033_13_gram24.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box27033_13_gram24_run (by decide +kernel)

private def box27033_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram23_right.bind (run row27033Orientation.signs 4 0x7640762060746072))).map Grid.toRows)
private def box27033_13_gram25_run0 : Option (Grid 12) := box27033_13_gram25_run0Rows.map Grid.ofRows
private theorem box27033_13_gram25_run0_eq : (box27033_13_gram23_right.bind (run row27033Orientation.signs 4 0x7640762060746072)) = box27033_13_gram25_run0 := by decide +kernel

private theorem box27033_13_gram25_run : box27033_13_gram23_right.bind (run row27033Orientation.signs 4 0x7640762060746072) = box27033_13_gram25_run0 :=
  box27033_13_gram25_run0_eq

def box27033_13_gram25 : Tree 12 := .close 4 0x7640762060746072
private theorem box27033_13_gram25_checked : box27033_13_gram25.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box27033_13_gram25_run (by decide +kernel)

def box27033_13_gram23 : Tree 12 := .split 0 0x0 0 7 (73001715535639) box27033_13_gram24 box27033_13_gram25
private theorem box27033_13_gram23_checked : box27033_13_gram23.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27033_13_gram23_run box27033_13_gram23_left_eq box27033_13_gram23_right_eq box27033_13_gram24_checked box27033_13_gram25_checked

def box27033_13_gram1 : Tree 12 := .split 0 0x0 4 7 (-127361702122170) box27033_13_gram2 box27033_13_gram23
private theorem box27033_13_gram1_checked : box27033_13_gram1.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27033_13_gram1_run box27033_13_gram1_left_eq box27033_13_gram1_right_eq box27033_13_gram2_checked box27033_13_gram23_checked

private def box27033_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram0_right.bind (run row27033Orientation.signs 9 0x76536340b1406310b072b062614060727320))).map Grid.toRows)
private def box27033_13_gram26_run0 : Option (Grid 12) := box27033_13_gram26_run0Rows.map Grid.ofRows
private theorem box27033_13_gram26_run0_eq : (box27033_13_gram0_right.bind (run row27033Orientation.signs 9 0x76536340b1406310b072b062614060727320)) = box27033_13_gram26_run0 := by decide +kernel

private theorem box27033_13_gram26_run : box27033_13_gram0_right.bind (run row27033Orientation.signs 9 0x76536340b1406310b072b062614060727320) = box27033_13_gram26_run0 :=
  box27033_13_gram26_run0_eq

private def box27033_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram26_run0 0 0 4 7 (-127361702122170) false).map Grid.toRows)
private def box27033_13_gram26_left : Option (Grid 12) := box27033_13_gram26_leftRows.map Grid.ofRows
private theorem box27033_13_gram26_left_eq : splitChild? row27033Orientation.signs box27033_13_gram26_run0 0 0 4 7 (-127361702122170) false = box27033_13_gram26_left := by decide +kernel

private def box27033_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram26_run0 0 0 4 7 (-127361702122170) true).map Grid.toRows)
private def box27033_13_gram26_right : Option (Grid 12) := box27033_13_gram26_rightRows.map Grid.ofRows
private theorem box27033_13_gram26_right_eq : splitChild? row27033Orientation.signs box27033_13_gram26_run0 0 0 4 7 (-127361702122170) true = box27033_13_gram26_right := by decide +kernel

private def box27033_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram26_left.bind (run row27033Orientation.signs 2 0x71947364))).map Grid.toRows)
private def box27033_13_gram27_run0 : Option (Grid 12) := box27033_13_gram27_run0Rows.map Grid.ofRows
private theorem box27033_13_gram27_run0_eq : (box27033_13_gram26_left.bind (run row27033Orientation.signs 2 0x71947364)) = box27033_13_gram27_run0 := by decide +kernel

private theorem box27033_13_gram27_run : box27033_13_gram26_left.bind (run row27033Orientation.signs 2 0x71947364) = box27033_13_gram27_run0 :=
  box27033_13_gram27_run0_eq

private def box27033_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram27_run0 0 0 0 7 (163640562402261) false).map Grid.toRows)
private def box27033_13_gram27_left : Option (Grid 12) := box27033_13_gram27_leftRows.map Grid.ofRows
private theorem box27033_13_gram27_left_eq : splitChild? row27033Orientation.signs box27033_13_gram27_run0 0 0 0 7 (163640562402261) false = box27033_13_gram27_left := by decide +kernel

private def box27033_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram27_run0 0 0 0 7 (163640562402261) true).map Grid.toRows)
private def box27033_13_gram27_right : Option (Grid 12) := box27033_13_gram27_rightRows.map Grid.ofRows
private theorem box27033_13_gram27_right_eq : splitChild? row27033Orientation.signs box27033_13_gram27_run0 0 0 0 7 (163640562402261) true = box27033_13_gram27_right := by decide +kernel

private def box27033_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram27_left.bind (run row27033Orientation.signs 1 0xb072))).map Grid.toRows)
private def box27033_13_gram28_run0 : Option (Grid 12) := box27033_13_gram28_run0Rows.map Grid.ofRows
private theorem box27033_13_gram28_run0_eq : (box27033_13_gram27_left.bind (run row27033Orientation.signs 1 0xb072)) = box27033_13_gram28_run0 := by decide +kernel

private theorem box27033_13_gram28_run : box27033_13_gram27_left.bind (run row27033Orientation.signs 1 0xb072) = box27033_13_gram28_run0 :=
  box27033_13_gram28_run0_eq

private def box27033_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram28_run0 0 0 4 7 (-168160843978872) false).map Grid.toRows)
private def box27033_13_gram28_left : Option (Grid 12) := box27033_13_gram28_leftRows.map Grid.ofRows
private theorem box27033_13_gram28_left_eq : splitChild? row27033Orientation.signs box27033_13_gram28_run0 0 0 4 7 (-168160843978872) false = box27033_13_gram28_left := by decide +kernel

private def box27033_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram28_run0 0 0 4 7 (-168160843978872) true).map Grid.toRows)
private def box27033_13_gram28_right : Option (Grid 12) := box27033_13_gram28_rightRows.map Grid.ofRows
private theorem box27033_13_gram28_right_eq : splitChild? row27033Orientation.signs box27033_13_gram28_run0 0 0 4 7 (-168160843978872) true = box27033_13_gram28_right := by decide +kernel

private def box27033_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram28_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_13_gram29_run0 : Option (Grid 12) := box27033_13_gram29_run0Rows.map Grid.ofRows
private theorem box27033_13_gram29_run0_eq : (box27033_13_gram28_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_13_gram29_run0 := by decide +kernel

private theorem box27033_13_gram29_run : box27033_13_gram28_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_13_gram29_run0 :=
  box27033_13_gram29_run0_eq

private def box27033_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram29_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27033_13_gram29_left : Option (Grid 12) := box27033_13_gram29_leftRows.map Grid.ofRows
private theorem box27033_13_gram29_left_eq : splitChild? row27033Orientation.signs box27033_13_gram29_run0 0 0 0 7 (140980850685605) false = box27033_13_gram29_left := by decide +kernel

private def box27033_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram29_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27033_13_gram29_right : Option (Grid 12) := box27033_13_gram29_rightRows.map Grid.ofRows
private theorem box27033_13_gram29_right_eq : splitChild? row27033Orientation.signs box27033_13_gram29_run0 0 0 0 7 (140980850685605) true = box27033_13_gram29_right := by decide +kernel

private def box27033_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram29_left.bind (run row27033Orientation.signs 20 0xb083b073807373b2b73273b0321021b7b083807387b1b1302130b0838073b3723270b17073407140))).map Grid.toRows)
private def box27033_13_gram30_run0 : Option (Grid 12) := box27033_13_gram30_run0Rows.map Grid.ofRows
private theorem box27033_13_gram30_run0_eq : (box27033_13_gram29_left.bind (run row27033Orientation.signs 20 0xb083b073807373b2b73273b0321021b7b083807387b1b1302130b0838073b3723270b17073407140)) = box27033_13_gram30_run0 := by decide +kernel

private theorem box27033_13_gram30_run : box27033_13_gram29_left.bind (run row27033Orientation.signs 20 0xb083b073807373b2b73273b0321021b7b083807387b1b1302130b0838073b3723270b17073407140) = box27033_13_gram30_run0 :=
  box27033_13_gram30_run0_eq

def box27033_13_gram30 : Tree 12 := .close 20 0xb083b073807373b2b73273b0321021b7b083807387b1b1302130b0838073b3723270b17073407140
private theorem box27033_13_gram30_checked : box27033_13_gram30.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box27033_13_gram30_run (by decide +kernel)

private def box27033_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram29_right.bind (run row27033Orientation.signs 7 0xb083b0738073b372327073407320))).map Grid.toRows)
private def box27033_13_gram31_run0 : Option (Grid 12) := box27033_13_gram31_run0Rows.map Grid.ofRows
private theorem box27033_13_gram31_run0_eq : (box27033_13_gram29_right.bind (run row27033Orientation.signs 7 0xb083b0738073b372327073407320)) = box27033_13_gram31_run0 := by decide +kernel

private theorem box27033_13_gram31_run : box27033_13_gram29_right.bind (run row27033Orientation.signs 7 0xb083b0738073b372327073407320) = box27033_13_gram31_run0 :=
  box27033_13_gram31_run0_eq

def box27033_13_gram31 : Tree 12 := .close 7 0xb083b0738073b372327073407320
private theorem box27033_13_gram31_checked : box27033_13_gram31.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box27033_13_gram31_run (by decide +kernel)

def box27033_13_gram29 : Tree 12 := .split 1 0x7194 0 7 (140980850685605) box27033_13_gram30 box27033_13_gram31
private theorem box27033_13_gram29_checked : box27033_13_gram29.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box27033_13_gram29_run box27033_13_gram29_left_eq box27033_13_gram29_right_eq box27033_13_gram30_checked box27033_13_gram31_checked

private theorem box27033_13_gram32_run : box27033_13_gram28_right.bind (run row27033Orientation.signs 0 0x0) = box27033_13_gram28_right :=
  run_from_zero row27033Orientation.signs 0 box27033_13_gram28_right

private def box27033_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram28_right 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27033_13_gram32_left : Option (Grid 12) := box27033_13_gram32_leftRows.map Grid.ofRows
private theorem box27033_13_gram32_left_eq : splitChild? row27033Orientation.signs box27033_13_gram28_right 0 0 0 7 (140980850685605) false = box27033_13_gram32_left := by decide +kernel

private def box27033_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram28_right 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27033_13_gram32_right : Option (Grid 12) := box27033_13_gram32_rightRows.map Grid.ofRows
private theorem box27033_13_gram32_right_eq : splitChild? row27033Orientation.signs box27033_13_gram28_right 0 0 0 7 (140980850685605) true = box27033_13_gram32_right := by decide +kernel

private def box27033_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram32_left.bind (run row27033Orientation.signs 7 0x5470756054607640507660727640))).map Grid.toRows)
private def box27033_13_gram33_run0 : Option (Grid 12) := box27033_13_gram33_run0Rows.map Grid.ofRows
private theorem box27033_13_gram33_run0_eq : (box27033_13_gram32_left.bind (run row27033Orientation.signs 7 0x5470756054607640507660727640)) = box27033_13_gram33_run0 := by decide +kernel

private theorem box27033_13_gram33_run : box27033_13_gram32_left.bind (run row27033Orientation.signs 7 0x5470756054607640507660727640) = box27033_13_gram33_run0 :=
  box27033_13_gram33_run0_eq

def box27033_13_gram33 : Tree 12 := .close 7 0x5470756054607640507660727640
private theorem box27033_13_gram33_checked : box27033_13_gram33.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box27033_13_gram33_run (by decide +kernel)

private def box27033_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram32_right.bind (run row27033Orientation.signs 18 0xb430b410b0838043b47242312160b130213084b3b4834273b372b0726072327073407320))).map Grid.toRows)
private def box27033_13_gram34_run0 : Option (Grid 12) := box27033_13_gram34_run0Rows.map Grid.ofRows
private theorem box27033_13_gram34_run0_eq : (box27033_13_gram32_right.bind (run row27033Orientation.signs 18 0xb430b410b0838043b47242312160b130213084b3b4834273b372b0726072327073407320)) = box27033_13_gram34_run0 := by decide +kernel

private theorem box27033_13_gram34_run : box27033_13_gram32_right.bind (run row27033Orientation.signs 18 0xb430b410b0838043b47242312160b130213084b3b4834273b372b0726072327073407320) = box27033_13_gram34_run0 :=
  box27033_13_gram34_run0_eq

def box27033_13_gram34 : Tree 12 := .close 18 0xb430b410b0838043b47242312160b130213084b3b4834273b372b0726072327073407320
private theorem box27033_13_gram34_checked : box27033_13_gram34.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box27033_13_gram34_run (by decide +kernel)

def box27033_13_gram32 : Tree 12 := .split 0 0x0 0 7 (140980850685605) box27033_13_gram33 box27033_13_gram34
private theorem box27033_13_gram32_checked : box27033_13_gram32.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box27033_13_gram32_run box27033_13_gram32_left_eq box27033_13_gram32_right_eq box27033_13_gram33_checked box27033_13_gram34_checked

def box27033_13_gram28 : Tree 12 := .split 1 0xb072 4 7 (-168160843978872) box27033_13_gram29 box27033_13_gram32
private theorem box27033_13_gram28_checked : box27033_13_gram28.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box27033_13_gram28_run box27033_13_gram28_left_eq box27033_13_gram28_right_eq box27033_13_gram29_checked box27033_13_gram32_checked

private def box27033_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram27_right.bind (run row27033Orientation.signs 29 0xb172b732b132b27171606140b1302130321021b77364b0837653b143b3726072b490634071302130321021b79075736476536072756071307320))).map Grid.toRows)
private def box27033_13_gram35_run0 : Option (Grid 12) := box27033_13_gram35_run0Rows.map Grid.ofRows
private theorem box27033_13_gram35_run0_eq : (box27033_13_gram27_right.bind (run row27033Orientation.signs 29 0xb172b732b132b27171606140b1302130321021b77364b0837653b143b3726072b490634071302130321021b79075736476536072756071307320)) = box27033_13_gram35_run0 := by decide +kernel

private theorem box27033_13_gram35_run : box27033_13_gram27_right.bind (run row27033Orientation.signs 29 0xb172b732b132b27171606140b1302130321021b77364b0837653b143b3726072b490634071302130321021b79075736476536072756071307320) = box27033_13_gram35_run0 :=
  box27033_13_gram35_run0_eq

def box27033_13_gram35 : Tree 12 := .close 29 0xb172b732b132b27171606140b1302130321021b77364b0837653b143b3726072b490634071302130321021b79075736476536072756071307320
private theorem box27033_13_gram35_checked : box27033_13_gram35.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box27033_13_gram35_run (by decide +kernel)

def box27033_13_gram27 : Tree 12 := .split 2 0x71947364 0 7 (163640562402261) box27033_13_gram28 box27033_13_gram35
private theorem box27033_13_gram27_checked : box27033_13_gram27.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box27033_13_gram27_run box27033_13_gram27_left_eq box27033_13_gram27_right_eq box27033_13_gram28_checked box27033_13_gram35_checked

private def box27033_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram26_right.bind (run row27033Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27033_13_gram36_run0 : Option (Grid 12) := box27033_13_gram36_run0Rows.map Grid.ofRows
private theorem box27033_13_gram36_run0_eq : (box27033_13_gram26_right.bind (run row27033Orientation.signs 1 0x4297)) = box27033_13_gram36_run0 := by decide +kernel

private theorem box27033_13_gram36_run : box27033_13_gram26_right.bind (run row27033Orientation.signs 1 0x4297) = box27033_13_gram36_run0 :=
  box27033_13_gram36_run0_eq

private def box27033_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram36_run0 0 0 0 7 (163640562402261) false).map Grid.toRows)
private def box27033_13_gram36_left : Option (Grid 12) := box27033_13_gram36_leftRows.map Grid.ofRows
private theorem box27033_13_gram36_left_eq : splitChild? row27033Orientation.signs box27033_13_gram36_run0 0 0 0 7 (163640562402261) false = box27033_13_gram36_left := by decide +kernel

private def box27033_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_13_gram36_run0 0 0 0 7 (163640562402261) true).map Grid.toRows)
private def box27033_13_gram36_right : Option (Grid 12) := box27033_13_gram36_rightRows.map Grid.ofRows
private theorem box27033_13_gram36_right_eq : splitChild? row27033Orientation.signs box27033_13_gram36_run0 0 0 0 7 (163640562402261) true = box27033_13_gram36_right := by decide +kernel

private def box27033_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram36_left.bind (run row27033Orientation.signs 5 0x70657064607264707640))).map Grid.toRows)
private def box27033_13_gram37_run0 : Option (Grid 12) := box27033_13_gram37_run0Rows.map Grid.ofRows
private theorem box27033_13_gram37_run0_eq : (box27033_13_gram36_left.bind (run row27033Orientation.signs 5 0x70657064607264707640)) = box27033_13_gram37_run0 := by decide +kernel

private theorem box27033_13_gram37_run : box27033_13_gram36_left.bind (run row27033Orientation.signs 5 0x70657064607264707640) = box27033_13_gram37_run0 :=
  box27033_13_gram37_run0_eq

def box27033_13_gram37 : Tree 12 := .close 5 0x70657064607264707640
private theorem box27033_13_gram37_checked : box27033_13_gram37.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box27033_13_gram37_run (by decide +kernel)

private def box27033_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_13_gram36_right.bind (run row27033Orientation.signs 13 0x421042b721b742b6b17471b2b472423142302130321021b77140))).map Grid.toRows)
private def box27033_13_gram38_run0 : Option (Grid 12) := box27033_13_gram38_run0Rows.map Grid.ofRows
private theorem box27033_13_gram38_run0_eq : (box27033_13_gram36_right.bind (run row27033Orientation.signs 13 0x421042b721b742b6b17471b2b472423142302130321021b77140)) = box27033_13_gram38_run0 := by decide +kernel

private theorem box27033_13_gram38_run : box27033_13_gram36_right.bind (run row27033Orientation.signs 13 0x421042b721b742b6b17471b2b472423142302130321021b77140) = box27033_13_gram38_run0 :=
  box27033_13_gram38_run0_eq

def box27033_13_gram38 : Tree 12 := .close 13 0x421042b721b742b6b17471b2b472423142302130321021b77140
private theorem box27033_13_gram38_checked : box27033_13_gram38.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box27033_13_gram38_run (by decide +kernel)

def box27033_13_gram36 : Tree 12 := .split 1 0x4297 0 7 (163640562402261) box27033_13_gram37 box27033_13_gram38
private theorem box27033_13_gram36_checked : box27033_13_gram36.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box27033_13_gram36_run box27033_13_gram36_left_eq box27033_13_gram36_right_eq box27033_13_gram37_checked box27033_13_gram38_checked

def box27033_13_gram26 : Tree 12 := .split 9 0x76536340b1406310b072b062614060727320 4 7 (-127361702122170) box27033_13_gram27 box27033_13_gram36
private theorem box27033_13_gram26_checked : box27033_13_gram26.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27033_13_gram26_run box27033_13_gram26_left_eq box27033_13_gram26_right_eq box27033_13_gram27_checked box27033_13_gram36_checked

def box27033_13_gram0 : Tree 12 := .split 10 0x504121303210b194549192b774957195915476b2 0 7 (118321138968950) box27033_13_gram1 box27033_13_gram26
private theorem box27033_13_gram0_checked : box27033_13_gram0.checkToFrom row27033Orientation.signs (fun _ => false) box27033_13_start = true :=
  Tree.checkToFrom_split_eq box27033_13_gram0_run box27033_13_gram0_left_eq box27033_13_gram0_right_eq box27033_13_gram1_checked box27033_13_gram26_checked

def box27033_13 : CoherenceTree 12 := .box box27033_13_gram0

theorem box27033_13_checked : box27033_13.withAngles row27033Pattern row27033Orientation.signs row27033Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27033Pattern) (s := row27033Orientation.signs) (cuts := row27033Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27033_13_gram0)
    box27033_13_start_eq box27033_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
