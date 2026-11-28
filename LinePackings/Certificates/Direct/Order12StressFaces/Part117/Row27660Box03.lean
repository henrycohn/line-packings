module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27660 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27660_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27660Pattern row27660Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27660_3_start : Option (Grid 12) := box27660_3_startRows.map Grid.ofRows
private theorem box27660_3_start_eq : (some (angleStart row27660Pattern row27660Cuts (204896190859312, 205265626766245))) = box27660_3_start := by decide +kernel

private def box27660_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_start.bind (run row27660Orientation.signs 5 0x321050212150b3988531))).map Grid.toRows)
private def box27660_3_gram0_run0 : Option (Grid 12) := box27660_3_gram0_run0Rows.map Grid.ofRows
private theorem box27660_3_gram0_run0_eq : (box27660_3_start.bind (run row27660Orientation.signs 5 0x321050212150b3988531)) = box27660_3_gram0_run0 := by decide +kernel

private theorem box27660_3_gram0_run : box27660_3_start.bind (run row27660Orientation.signs 5 0x321050212150b3988531) = box27660_3_gram0_run0 :=
  box27660_3_gram0_run0_eq

private def box27660_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram0_run0 0 0 1 7 (-111046945961444) false).map Grid.toRows)
private def box27660_3_gram0_left : Option (Grid 12) := box27660_3_gram0_leftRows.map Grid.ofRows
private theorem box27660_3_gram0_left_eq : splitChild? row27660Orientation.signs box27660_3_gram0_run0 0 0 1 7 (-111046945961444) false = box27660_3_gram0_left := by decide +kernel

private def box27660_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram0_run0 0 0 1 7 (-111046945961444) true).map Grid.toRows)
private def box27660_3_gram0_right : Option (Grid 12) := box27660_3_gram0_rightRows.map Grid.ofRows
private theorem box27660_3_gram0_right_eq : splitChild? row27660Orientation.signs box27660_3_gram0_run0 0 0 1 7 (-111046945961444) true = box27660_3_gram0_right := by decide +kernel

private def box27660_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram0_left.bind (run row27660Orientation.signs 2 0x82b78741))).map Grid.toRows)
private def box27660_3_gram1_run0 : Option (Grid 12) := box27660_3_gram1_run0Rows.map Grid.ofRows
private theorem box27660_3_gram1_run0_eq : (box27660_3_gram0_left.bind (run row27660Orientation.signs 2 0x82b78741)) = box27660_3_gram1_run0 := by decide +kernel

private theorem box27660_3_gram1_run : box27660_3_gram0_left.bind (run row27660Orientation.signs 2 0x82b78741) = box27660_3_gram1_run0 :=
  box27660_3_gram1_run0_eq

private def box27660_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram1_run0 0 0 3 4 (126192800193955) false).map Grid.toRows)
private def box27660_3_gram1_left : Option (Grid 12) := box27660_3_gram1_leftRows.map Grid.ofRows
private theorem box27660_3_gram1_left_eq : splitChild? row27660Orientation.signs box27660_3_gram1_run0 0 0 3 4 (126192800193955) false = box27660_3_gram1_left := by decide +kernel

private def box27660_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram1_run0 0 0 3 4 (126192800193955) true).map Grid.toRows)
private def box27660_3_gram1_right : Option (Grid 12) := box27660_3_gram1_rightRows.map Grid.ofRows
private theorem box27660_3_gram1_right_eq : splitChild? row27660Orientation.signs box27660_3_gram1_run0 0 0 3 4 (126192800193955) true = box27660_3_gram1_right := by decide +kernel

private def box27660_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram1_left.bind (run row27660Orientation.signs 14 0xb120b175b084b083b253b54384902180543082307194b38491438043))).map Grid.toRows)
private def box27660_3_gram2_run0 : Option (Grid 12) := box27660_3_gram2_run0Rows.map Grid.ofRows
private theorem box27660_3_gram2_run0_eq : (box27660_3_gram1_left.bind (run row27660Orientation.signs 14 0xb120b175b084b083b253b54384902180543082307194b38491438043)) = box27660_3_gram2_run0 := by decide +kernel

private theorem box27660_3_gram2_run : box27660_3_gram1_left.bind (run row27660Orientation.signs 14 0xb120b175b084b083b253b54384902180543082307194b38491438043) = box27660_3_gram2_run0 :=
  box27660_3_gram2_run0_eq

def box27660_3_gram2 : Tree 12 := .close 14 0xb120b175b084b083b253b54384902180543082307194b38491438043
private theorem box27660_3_gram2_checked : box27660_3_gram2.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27660_3_gram2_run (by decide +kernel)

private theorem box27660_3_gram3_run : box27660_3_gram1_right.bind (run row27660Orientation.signs 0 0x0) = box27660_3_gram1_right :=
  run_from_zero row27660Orientation.signs 0 box27660_3_gram1_right

private def box27660_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram1_right 0 0 1 7 (-158156286363845) false).map Grid.toRows)
private def box27660_3_gram3_left : Option (Grid 12) := box27660_3_gram3_leftRows.map Grid.ofRows
private theorem box27660_3_gram3_left_eq : splitChild? row27660Orientation.signs box27660_3_gram1_right 0 0 1 7 (-158156286363845) false = box27660_3_gram3_left := by decide +kernel

private def box27660_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram1_right 0 0 1 7 (-158156286363845) true).map Grid.toRows)
private def box27660_3_gram3_right : Option (Grid 12) := box27660_3_gram3_rightRows.map Grid.ofRows
private theorem box27660_3_gram3_right_eq : splitChild? row27660Orientation.signs box27660_3_gram1_right 0 0 1 7 (-158156286363845) true = box27660_3_gram3_right := by decide +kernel

private def box27660_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram3_left.bind (run row27660Orientation.signs 1 0xb5a2))).map Grid.toRows)
private def box27660_3_gram4_run0 : Option (Grid 12) := box27660_3_gram4_run0Rows.map Grid.ofRows
private theorem box27660_3_gram4_run0_eq : (box27660_3_gram3_left.bind (run row27660Orientation.signs 1 0xb5a2)) = box27660_3_gram4_run0 := by decide +kernel

private theorem box27660_3_gram4_run : box27660_3_gram3_left.bind (run row27660Orientation.signs 1 0xb5a2) = box27660_3_gram4_run0 :=
  box27660_3_gram4_run0_eq

private def box27660_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram4_run0 0 0 3 4 (165729213480100) false).map Grid.toRows)
private def box27660_3_gram4_left : Option (Grid 12) := box27660_3_gram4_leftRows.map Grid.ofRows
private theorem box27660_3_gram4_left_eq : splitChild? row27660Orientation.signs box27660_3_gram4_run0 0 0 3 4 (165729213480100) false = box27660_3_gram4_left := by decide +kernel

private def box27660_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram4_run0 0 0 3 4 (165729213480100) true).map Grid.toRows)
private def box27660_3_gram4_right : Option (Grid 12) := box27660_3_gram4_rightRows.map Grid.ofRows
private theorem box27660_3_gram4_right_eq : splitChild? row27660Orientation.signs box27660_3_gram4_run0 0 0 3 4 (165729213480100) true = box27660_3_gram4_right := by decide +kernel

private def box27660_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram4_left.bind (run row27660Orientation.signs 18 0x80b780b4b084b0548093b07390735471734150219740714054102174b074849370414031))).map Grid.toRows)
private def box27660_3_gram5_run0 : Option (Grid 12) := box27660_3_gram5_run0Rows.map Grid.ofRows
private theorem box27660_3_gram5_run0_eq : (box27660_3_gram4_left.bind (run row27660Orientation.signs 18 0x80b780b4b084b0548093b07390735471734150219740714054102174b074849370414031)) = box27660_3_gram5_run0 := by decide +kernel

private theorem box27660_3_gram5_run : box27660_3_gram4_left.bind (run row27660Orientation.signs 18 0x80b780b4b084b0548093b07390735471734150219740714054102174b074849370414031) = box27660_3_gram5_run0 :=
  box27660_3_gram5_run0_eq

def box27660_3_gram5 : Tree 12 := .close 18 0x80b780b4b084b0548093b07390735471734150219740714054102174b074849370414031
private theorem box27660_3_gram5_checked : box27660_3_gram5.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27660_3_gram5_run (by decide +kernel)

private theorem box27660_3_gram6_run : box27660_3_gram4_right.bind (run row27660Orientation.signs 0 0x0) = box27660_3_gram4_right :=
  run_from_zero row27660Orientation.signs 0 box27660_3_gram4_right

private def box27660_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram4_right 0 0 1 7 (-181710956565045) false).map Grid.toRows)
private def box27660_3_gram6_left : Option (Grid 12) := box27660_3_gram6_leftRows.map Grid.ofRows
private theorem box27660_3_gram6_left_eq : splitChild? row27660Orientation.signs box27660_3_gram4_right 0 0 1 7 (-181710956565045) false = box27660_3_gram6_left := by decide +kernel

private def box27660_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram4_right 0 0 1 7 (-181710956565045) true).map Grid.toRows)
private def box27660_3_gram6_right : Option (Grid 12) := box27660_3_gram6_rightRows.map Grid.ofRows
private theorem box27660_3_gram6_right_eq : splitChild? row27660Orientation.signs box27660_3_gram4_right 0 0 1 7 (-181710956565045) true = box27660_3_gram6_right := by decide +kernel

private def box27660_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram6_left.bind (run row27660Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27660_3_gram7_run0 : Option (Grid 12) := box27660_3_gram7_run0Rows.map Grid.ofRows
private theorem box27660_3_gram7_run0_eq : (box27660_3_gram6_left.bind (run row27660Orientation.signs 1 0x7210)) = box27660_3_gram7_run0 := by decide +kernel

private theorem box27660_3_gram7_run : box27660_3_gram6_left.bind (run row27660Orientation.signs 1 0x7210) = box27660_3_gram7_run0 :=
  box27660_3_gram7_run0_eq

def box27660_3_gram7 : Tree 12 := .close 1 0x7210
private theorem box27660_3_gram7_checked : box27660_3_gram7.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27660_3_gram7_run (by decide +kernel)

private def box27660_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram6_right.bind (run row27660Orientation.signs 9 0x73b8b375534173b8b574b354547187417341))).map Grid.toRows)
private def box27660_3_gram8_run0 : Option (Grid 12) := box27660_3_gram8_run0Rows.map Grid.ofRows
private theorem box27660_3_gram8_run0_eq : (box27660_3_gram6_right.bind (run row27660Orientation.signs 9 0x73b8b375534173b8b574b354547187417341)) = box27660_3_gram8_run0 := by decide +kernel

private theorem box27660_3_gram8_run : box27660_3_gram6_right.bind (run row27660Orientation.signs 9 0x73b8b375534173b8b574b354547187417341) = box27660_3_gram8_run0 :=
  box27660_3_gram8_run0_eq

def box27660_3_gram8 : Tree 12 := .close 9 0x73b8b375534173b8b574b354547187417341
private theorem box27660_3_gram8_checked : box27660_3_gram8.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27660_3_gram8_run (by decide +kernel)

def box27660_3_gram6 : Tree 12 := .split 0 0x0 1 7 (-181710956565045) box27660_3_gram7 box27660_3_gram8
private theorem box27660_3_gram6_checked : box27660_3_gram6.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27660_3_gram6_run box27660_3_gram6_left_eq box27660_3_gram6_right_eq box27660_3_gram7_checked box27660_3_gram8_checked

def box27660_3_gram4 : Tree 12 := .split 1 0xb5a2 3 4 (165729213480100) box27660_3_gram5 box27660_3_gram6
private theorem box27660_3_gram4_checked : box27660_3_gram4.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box27660_3_gram4_run box27660_3_gram4_left_eq box27660_3_gram4_right_eq box27660_3_gram5_checked box27660_3_gram6_checked

private def box27660_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram3_right.bind (run row27660Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27660_3_gram9_run0 : Option (Grid 12) := box27660_3_gram9_run0Rows.map Grid.ofRows
private theorem box27660_3_gram9_run0_eq : (box27660_3_gram3_right.bind (run row27660Orientation.signs 1 0x5471)) = box27660_3_gram9_run0 := by decide +kernel

private theorem box27660_3_gram9_run : box27660_3_gram3_right.bind (run row27660Orientation.signs 1 0x5471) = box27660_3_gram9_run0 :=
  box27660_3_gram9_run0_eq

private def box27660_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram9_run0 0 0 3 4 (165729213480100) false).map Grid.toRows)
private def box27660_3_gram9_left : Option (Grid 12) := box27660_3_gram9_leftRows.map Grid.ofRows
private theorem box27660_3_gram9_left_eq : splitChild? row27660Orientation.signs box27660_3_gram9_run0 0 0 3 4 (165729213480100) false = box27660_3_gram9_left := by decide +kernel

private def box27660_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram9_run0 0 0 3 4 (165729213480100) true).map Grid.toRows)
private def box27660_3_gram9_right : Option (Grid 12) := box27660_3_gram9_rightRows.map Grid.ofRows
private theorem box27660_3_gram9_right_eq : splitChild? row27660Orientation.signs box27660_3_gram9_run0 0 0 3 4 (165729213480100) true = box27660_3_gram9_right := by decide +kernel

private def box27660_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram9_left.bind (run row27660Orientation.signs 14 0x73b8b375b543b398b940b0738741b398b940b074b073734170414031))).map Grid.toRows)
private def box27660_3_gram10_run0 : Option (Grid 12) := box27660_3_gram10_run0Rows.map Grid.ofRows
private theorem box27660_3_gram10_run0_eq : (box27660_3_gram9_left.bind (run row27660Orientation.signs 14 0x73b8b375b543b398b940b0738741b398b940b074b073734170414031)) = box27660_3_gram10_run0 := by decide +kernel

private theorem box27660_3_gram10_run : box27660_3_gram9_left.bind (run row27660Orientation.signs 14 0x73b8b375b543b398b940b0738741b398b940b074b073734170414031) = box27660_3_gram10_run0 :=
  box27660_3_gram10_run0_eq

def box27660_3_gram10 : Tree 12 := .close 14 0x73b8b375b543b398b940b0738741b398b940b074b073734170414031
private theorem box27660_3_gram10_checked : box27660_3_gram10.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box27660_3_gram10_run (by decide +kernel)

private def box27660_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram9_right.bind (run row27660Orientation.signs 2 0x84934031))).map Grid.toRows)
private def box27660_3_gram11_run0 : Option (Grid 12) := box27660_3_gram11_run0Rows.map Grid.ofRows
private theorem box27660_3_gram11_run0_eq : (box27660_3_gram9_right.bind (run row27660Orientation.signs 2 0x84934031)) = box27660_3_gram11_run0 := by decide +kernel

private theorem box27660_3_gram11_run : box27660_3_gram9_right.bind (run row27660Orientation.signs 2 0x84934031) = box27660_3_gram11_run0 :=
  box27660_3_gram11_run0_eq

private def box27660_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram11_run0 0 0 1 7 (-134601616162645) false).map Grid.toRows)
private def box27660_3_gram11_left : Option (Grid 12) := box27660_3_gram11_leftRows.map Grid.ofRows
private theorem box27660_3_gram11_left_eq : splitChild? row27660Orientation.signs box27660_3_gram11_run0 0 0 1 7 (-134601616162645) false = box27660_3_gram11_left := by decide +kernel

private def box27660_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram11_run0 0 0 1 7 (-134601616162645) true).map Grid.toRows)
private def box27660_3_gram11_right : Option (Grid 12) := box27660_3_gram11_rightRows.map Grid.ofRows
private theorem box27660_3_gram11_right_eq : splitChild? row27660Orientation.signs box27660_3_gram11_run0 0 0 1 7 (-134601616162645) true = box27660_3_gram11_right := by decide +kernel

private def box27660_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram11_left.bind (run row27660Orientation.signs 19 0xb084b0545473b07380735073703173b8b398b3548793b983534173b8b574b354547187417341))).map Grid.toRows)
private def box27660_3_gram12_run0 : Option (Grid 12) := box27660_3_gram12_run0Rows.map Grid.ofRows
private theorem box27660_3_gram12_run0_eq : (box27660_3_gram11_left.bind (run row27660Orientation.signs 19 0xb084b0545473b07380735073703173b8b398b3548793b983534173b8b574b354547187417341)) = box27660_3_gram12_run0 := by decide +kernel

private theorem box27660_3_gram12_run : box27660_3_gram11_left.bind (run row27660Orientation.signs 19 0xb084b0545473b07380735073703173b8b398b3548793b983534173b8b574b354547187417341) = box27660_3_gram12_run0 :=
  box27660_3_gram12_run0_eq

def box27660_3_gram12 : Tree 12 := .close 19 0xb084b0545473b07380735073703173b8b398b3548793b983534173b8b574b354547187417341
private theorem box27660_3_gram12_checked : box27660_3_gram12.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box27660_3_gram12_run (by decide +kernel)

private def box27660_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram11_right.bind (run row27660Orientation.signs 3 0xb07454717041))).map Grid.toRows)
private def box27660_3_gram13_run0 : Option (Grid 12) := box27660_3_gram13_run0Rows.map Grid.ofRows
private theorem box27660_3_gram13_run0_eq : (box27660_3_gram11_right.bind (run row27660Orientation.signs 3 0xb07454717041)) = box27660_3_gram13_run0 := by decide +kernel

private theorem box27660_3_gram13_run : box27660_3_gram11_right.bind (run row27660Orientation.signs 3 0xb07454717041) = box27660_3_gram13_run0 :=
  box27660_3_gram13_run0_eq

private def box27660_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram13_run0 0 0 3 4 (185497420123172) false).map Grid.toRows)
private def box27660_3_gram13_left : Option (Grid 12) := box27660_3_gram13_leftRows.map Grid.ofRows
private theorem box27660_3_gram13_left_eq : splitChild? row27660Orientation.signs box27660_3_gram13_run0 0 0 3 4 (185497420123172) false = box27660_3_gram13_left := by decide +kernel

private def box27660_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram13_run0 0 0 3 4 (185497420123172) true).map Grid.toRows)
private def box27660_3_gram13_right : Option (Grid 12) := box27660_3_gram13_rightRows.map Grid.ofRows
private theorem box27660_3_gram13_right_eq : splitChild? row27660Orientation.signs box27660_3_gram13_run0 0 0 3 4 (185497420123172) true = box27660_3_gram13_right := by decide +kernel

private def box27660_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram13_left.bind (run row27660Orientation.signs 10 0x80b780b4b084b054849380438041704150414031))).map Grid.toRows)
private def box27660_3_gram14_run0 : Option (Grid 12) := box27660_3_gram14_run0Rows.map Grid.ofRows
private theorem box27660_3_gram14_run0_eq : (box27660_3_gram13_left.bind (run row27660Orientation.signs 10 0x80b780b4b084b054849380438041704150414031)) = box27660_3_gram14_run0 := by decide +kernel

private theorem box27660_3_gram14_run : box27660_3_gram13_left.bind (run row27660Orientation.signs 10 0x80b780b4b084b054849380438041704150414031) = box27660_3_gram14_run0 :=
  box27660_3_gram14_run0_eq

def box27660_3_gram14 : Tree 12 := .close 10 0x80b780b4b084b054849380438041704150414031
private theorem box27660_3_gram14_checked : box27660_3_gram14.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box27660_3_gram14_run (by decide +kernel)

private def box27660_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram13_right.bind (run row27660Orientation.signs 8 0x85b787418541b540b054849350414031))).map Grid.toRows)
private def box27660_3_gram15_run0 : Option (Grid 12) := box27660_3_gram15_run0Rows.map Grid.ofRows
private theorem box27660_3_gram15_run0_eq : (box27660_3_gram13_right.bind (run row27660Orientation.signs 8 0x85b787418541b540b054849350414031)) = box27660_3_gram15_run0 := by decide +kernel

private theorem box27660_3_gram15_run : box27660_3_gram13_right.bind (run row27660Orientation.signs 8 0x85b787418541b540b054849350414031) = box27660_3_gram15_run0 :=
  box27660_3_gram15_run0_eq

def box27660_3_gram15 : Tree 12 := .close 8 0x85b787418541b540b054849350414031
private theorem box27660_3_gram15_checked : box27660_3_gram15.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box27660_3_gram15_run (by decide +kernel)

def box27660_3_gram13 : Tree 12 := .split 3 0xb07454717041 3 4 (185497420123172) box27660_3_gram14 box27660_3_gram15
private theorem box27660_3_gram13_checked : box27660_3_gram13.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box27660_3_gram13_run box27660_3_gram13_left_eq box27660_3_gram13_right_eq box27660_3_gram14_checked box27660_3_gram15_checked

def box27660_3_gram11 : Tree 12 := .split 2 0x84934031 1 7 (-134601616162645) box27660_3_gram12 box27660_3_gram13
private theorem box27660_3_gram11_checked : box27660_3_gram11.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box27660_3_gram11_run box27660_3_gram11_left_eq box27660_3_gram11_right_eq box27660_3_gram12_checked box27660_3_gram13_checked

def box27660_3_gram9 : Tree 12 := .split 1 0x5471 3 4 (165729213480100) box27660_3_gram10 box27660_3_gram11
private theorem box27660_3_gram9_checked : box27660_3_gram9.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box27660_3_gram9_run box27660_3_gram9_left_eq box27660_3_gram9_right_eq box27660_3_gram10_checked box27660_3_gram11_checked

def box27660_3_gram3 : Tree 12 := .split 0 0x0 1 7 (-158156286363845) box27660_3_gram4 box27660_3_gram9
private theorem box27660_3_gram3_checked : box27660_3_gram3.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27660_3_gram3_run box27660_3_gram3_left_eq box27660_3_gram3_right_eq box27660_3_gram4_checked box27660_3_gram9_checked

def box27660_3_gram1 : Tree 12 := .split 2 0x82b78741 3 4 (126192800193955) box27660_3_gram2 box27660_3_gram3
private theorem box27660_3_gram1_checked : box27660_3_gram1.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27660_3_gram1_run box27660_3_gram1_left_eq box27660_3_gram1_right_eq box27660_3_gram2_checked box27660_3_gram3_checked

private theorem box27660_3_gram16_run : box27660_3_gram0_right.bind (run row27660Orientation.signs 0 0x0) = box27660_3_gram0_right :=
  run_from_zero row27660Orientation.signs 0 box27660_3_gram0_right

private def box27660_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram0_right 0 0 3 4 (126192800193955) false).map Grid.toRows)
private def box27660_3_gram16_left : Option (Grid 12) := box27660_3_gram16_leftRows.map Grid.ofRows
private theorem box27660_3_gram16_left_eq : splitChild? row27660Orientation.signs box27660_3_gram0_right 0 0 3 4 (126192800193955) false = box27660_3_gram16_left := by decide +kernel

private def box27660_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram0_right 0 0 3 4 (126192800193955) true).map Grid.toRows)
private def box27660_3_gram16_right : Option (Grid 12) := box27660_3_gram16_rightRows.map Grid.ofRows
private theorem box27660_3_gram16_right_eq : splitChild? row27660Orientation.signs box27660_3_gram0_right 0 0 3 4 (126192800193955) true = box27660_3_gram16_right := by decide +kernel

private def box27660_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram16_left.bind (run row27660Orientation.signs 9 0xb17571b4b184b193b983b183b543b3849143))).map Grid.toRows)
private def box27660_3_gram17_run0 : Option (Grid 12) := box27660_3_gram17_run0Rows.map Grid.ofRows
private theorem box27660_3_gram17_run0_eq : (box27660_3_gram16_left.bind (run row27660Orientation.signs 9 0xb17571b4b184b193b983b183b543b3849143)) = box27660_3_gram17_run0 := by decide +kernel

private theorem box27660_3_gram17_run : box27660_3_gram16_left.bind (run row27660Orientation.signs 9 0xb17571b4b184b193b983b183b543b3849143) = box27660_3_gram17_run0 :=
  box27660_3_gram17_run0_eq

def box27660_3_gram17 : Tree 12 := .close 9 0xb17571b4b184b193b983b183b543b3849143
private theorem box27660_3_gram17_checked : box27660_3_gram17.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box27660_3_gram17_run (by decide +kernel)

private def box27660_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram16_right.bind (run row27660Orientation.signs 1 0x4031))).map Grid.toRows)
private def box27660_3_gram18_run0 : Option (Grid 12) := box27660_3_gram18_run0Rows.map Grid.ofRows
private theorem box27660_3_gram18_run0_eq : (box27660_3_gram16_right.bind (run row27660Orientation.signs 1 0x4031)) = box27660_3_gram18_run0 := by decide +kernel

private theorem box27660_3_gram18_run : box27660_3_gram16_right.bind (run row27660Orientation.signs 1 0x4031) = box27660_3_gram18_run0 :=
  box27660_3_gram18_run0_eq

private def box27660_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram18_run0 0 0 1 7 (-63937605559043) false).map Grid.toRows)
private def box27660_3_gram18_left : Option (Grid 12) := box27660_3_gram18_leftRows.map Grid.ofRows
private theorem box27660_3_gram18_left_eq : splitChild? row27660Orientation.signs box27660_3_gram18_run0 0 0 1 7 (-63937605559043) false = box27660_3_gram18_left := by decide +kernel

private def box27660_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram18_run0 0 0 1 7 (-63937605559043) true).map Grid.toRows)
private def box27660_3_gram18_right : Option (Grid 12) := box27660_3_gram18_rightRows.map Grid.ofRows
private theorem box27660_3_gram18_right_eq : splitChild? row27660Orientation.signs box27660_3_gram18_run0 0 0 1 7 (-63937605559043) true = box27660_3_gram18_right := by decide +kernel

private def box27660_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram18_left.bind (run row27660Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27660_3_gram19_run0 : Option (Grid 12) := box27660_3_gram19_run0Rows.map Grid.ofRows
private theorem box27660_3_gram19_run0_eq : (box27660_3_gram18_left.bind (run row27660Orientation.signs 1 0x5471)) = box27660_3_gram19_run0 := by decide +kernel

private theorem box27660_3_gram19_run : box27660_3_gram18_left.bind (run row27660Orientation.signs 1 0x5471) = box27660_3_gram19_run0 :=
  box27660_3_gram19_run0_eq

private def box27660_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram19_run0 0 0 3 4 (165729213480100) false).map Grid.toRows)
private def box27660_3_gram19_left : Option (Grid 12) := box27660_3_gram19_leftRows.map Grid.ofRows
private theorem box27660_3_gram19_left_eq : splitChild? row27660Orientation.signs box27660_3_gram19_run0 0 0 3 4 (165729213480100) false = box27660_3_gram19_left := by decide +kernel

private def box27660_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram19_run0 0 0 3 4 (165729213480100) true).map Grid.toRows)
private def box27660_3_gram19_right : Option (Grid 12) := box27660_3_gram19_rightRows.map Grid.ofRows
private theorem box27660_3_gram19_right_eq : splitChild? row27660Orientation.signs box27660_3_gram19_run0 0 0 3 4 (165729213480100) true = box27660_3_gram19_right := by decide +kernel

private def box27660_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram19_left.bind (run row27660Orientation.signs 8 0x3210215081939140b074849391434031))).map Grid.toRows)
private def box27660_3_gram20_run0 : Option (Grid 12) := box27660_3_gram20_run0Rows.map Grid.ofRows
private theorem box27660_3_gram20_run0_eq : (box27660_3_gram19_left.bind (run row27660Orientation.signs 8 0x3210215081939140b074849391434031)) = box27660_3_gram20_run0 := by decide +kernel

private theorem box27660_3_gram20_run : box27660_3_gram19_left.bind (run row27660Orientation.signs 8 0x3210215081939140b074849391434031) = box27660_3_gram20_run0 :=
  box27660_3_gram20_run0_eq

private def box27660_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram20_run0 0 0 1 7 (-87492275760244) false).map Grid.toRows)
private def box27660_3_gram20_left : Option (Grid 12) := box27660_3_gram20_leftRows.map Grid.ofRows
private theorem box27660_3_gram20_left_eq : splitChild? row27660Orientation.signs box27660_3_gram20_run0 0 0 1 7 (-87492275760244) false = box27660_3_gram20_left := by decide +kernel

private def box27660_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram20_run0 0 0 1 7 (-87492275760244) true).map Grid.toRows)
private def box27660_3_gram20_right : Option (Grid 12) := box27660_3_gram20_rightRows.map Grid.ofRows
private theorem box27660_3_gram20_right_eq : splitChild? row27660Orientation.signs box27660_3_gram20_run0 0 0 1 7 (-87492275760244) true = box27660_3_gram20_right := by decide +kernel

private def box27660_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram20_left.bind (run row27660Orientation.signs 17 0x5493958385b7b532b398b983b273b398954185415341b940b0735471874173417041))).map Grid.toRows)
private def box27660_3_gram21_run0 : Option (Grid 12) := box27660_3_gram21_run0Rows.map Grid.ofRows
private theorem box27660_3_gram21_run0_eq : (box27660_3_gram20_left.bind (run row27660Orientation.signs 17 0x5493958385b7b532b398b983b273b398954185415341b940b0735471874173417041)) = box27660_3_gram21_run0 := by decide +kernel

private theorem box27660_3_gram21_run : box27660_3_gram20_left.bind (run row27660Orientation.signs 17 0x5493958385b7b532b398b983b273b398954185415341b940b0735471874173417041) = box27660_3_gram21_run0 :=
  box27660_3_gram21_run0_eq

def box27660_3_gram21 : Tree 12 := .close 17 0x5493958385b7b532b398b983b273b398954185415341b940b0735471874173417041
private theorem box27660_3_gram21_checked : box27660_3_gram21.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box27660_3_gram21_run (by decide +kernel)

private def box27660_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram20_right.bind (run row27660Orientation.signs 6 0x93b8b394b983b381b184b174))).map Grid.toRows)
private def box27660_3_gram22_run0 : Option (Grid 12) := box27660_3_gram22_run0Rows.map Grid.ofRows
private theorem box27660_3_gram22_run0_eq : (box27660_3_gram20_right.bind (run row27660Orientation.signs 6 0x93b8b394b983b381b184b174)) = box27660_3_gram22_run0 := by decide +kernel

private theorem box27660_3_gram22_run : box27660_3_gram20_right.bind (run row27660Orientation.signs 6 0x93b8b394b983b381b184b174) = box27660_3_gram22_run0 :=
  box27660_3_gram22_run0_eq

def box27660_3_gram22 : Tree 12 := .close 6 0x93b8b394b983b381b184b174
private theorem box27660_3_gram22_checked : box27660_3_gram22.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box27660_3_gram22_run (by decide +kernel)

def box27660_3_gram20 : Tree 12 := .split 8 0x3210215081939140b074849391434031 1 7 (-87492275760244) box27660_3_gram21 box27660_3_gram22
private theorem box27660_3_gram20_checked : box27660_3_gram20.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box27660_3_gram20_run box27660_3_gram20_left_eq box27660_3_gram20_right_eq box27660_3_gram21_checked box27660_3_gram22_checked

private def box27660_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram19_right.bind (run row27660Orientation.signs 4 0x8493734150414031))).map Grid.toRows)
private def box27660_3_gram23_run0 : Option (Grid 12) := box27660_3_gram23_run0Rows.map Grid.ofRows
private theorem box27660_3_gram23_run0_eq : (box27660_3_gram19_right.bind (run row27660Orientation.signs 4 0x8493734150414031)) = box27660_3_gram23_run0 := by decide +kernel

private theorem box27660_3_gram23_run : box27660_3_gram19_right.bind (run row27660Orientation.signs 4 0x8493734150414031) = box27660_3_gram23_run0 :=
  box27660_3_gram23_run0_eq

private def box27660_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram23_run0 0 0 1 7 (-87492275760244) false).map Grid.toRows)
private def box27660_3_gram23_left : Option (Grid 12) := box27660_3_gram23_leftRows.map Grid.ofRows
private theorem box27660_3_gram23_left_eq : splitChild? row27660Orientation.signs box27660_3_gram23_run0 0 0 1 7 (-87492275760244) false = box27660_3_gram23_left := by decide +kernel

private def box27660_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram23_run0 0 0 1 7 (-87492275760244) true).map Grid.toRows)
private def box27660_3_gram23_right : Option (Grid 12) := box27660_3_gram23_rightRows.map Grid.ofRows
private theorem box27660_3_gram23_right_eq : splitChild? row27660Orientation.signs box27660_3_gram23_run0 0 0 1 7 (-87492275760244) true = box27660_3_gram23_right := by decide +kernel

private def box27660_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram23_left.bind (run row27660Orientation.signs 8 0xb175b540b0545041b074547187417041))).map Grid.toRows)
private def box27660_3_gram24_run0 : Option (Grid 12) := box27660_3_gram24_run0Rows.map Grid.ofRows
private theorem box27660_3_gram24_run0_eq : (box27660_3_gram23_left.bind (run row27660Orientation.signs 8 0xb175b540b0545041b074547187417041)) = box27660_3_gram24_run0 := by decide +kernel

private theorem box27660_3_gram24_run : box27660_3_gram23_left.bind (run row27660Orientation.signs 8 0xb175b540b0545041b074547187417041) = box27660_3_gram24_run0 :=
  box27660_3_gram24_run0_eq

private def box27660_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram24_run0 0 0 3 4 (185497420123172) false).map Grid.toRows)
private def box27660_3_gram24_left : Option (Grid 12) := box27660_3_gram24_leftRows.map Grid.ofRows
private theorem box27660_3_gram24_left_eq : splitChild? row27660Orientation.signs box27660_3_gram24_run0 0 0 3 4 (185497420123172) false = box27660_3_gram24_left := by decide +kernel

private def box27660_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_3_gram24_run0 0 0 3 4 (185497420123172) true).map Grid.toRows)
private def box27660_3_gram24_right : Option (Grid 12) := box27660_3_gram24_rightRows.map Grid.ofRows
private theorem box27660_3_gram24_right_eq : splitChild? row27660Orientation.signs box27660_3_gram24_run0 0 0 3 4 (185497420123172) true = box27660_3_gram24_right := by decide +kernel

private def box27660_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram24_left.bind (run row27660Orientation.signs 5 0x704373b8b37573415341))).map Grid.toRows)
private def box27660_3_gram25_run0 : Option (Grid 12) := box27660_3_gram25_run0Rows.map Grid.ofRows
private theorem box27660_3_gram25_run0_eq : (box27660_3_gram24_left.bind (run row27660Orientation.signs 5 0x704373b8b37573415341)) = box27660_3_gram25_run0 := by decide +kernel

private theorem box27660_3_gram25_run : box27660_3_gram24_left.bind (run row27660Orientation.signs 5 0x704373b8b37573415341) = box27660_3_gram25_run0 :=
  box27660_3_gram25_run0_eq

def box27660_3_gram25 : Tree 12 := .close 5 0x704373b8b37573415341
private theorem box27660_3_gram25_checked : box27660_3_gram25.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box27660_3_gram25_run (by decide +kernel)

private def box27660_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram24_right.bind (run row27660Orientation.signs 9 0x80b780b4b0848043b071b184849370414031))).map Grid.toRows)
private def box27660_3_gram26_run0 : Option (Grid 12) := box27660_3_gram26_run0Rows.map Grid.ofRows
private theorem box27660_3_gram26_run0_eq : (box27660_3_gram24_right.bind (run row27660Orientation.signs 9 0x80b780b4b0848043b071b184849370414031)) = box27660_3_gram26_run0 := by decide +kernel

private theorem box27660_3_gram26_run : box27660_3_gram24_right.bind (run row27660Orientation.signs 9 0x80b780b4b0848043b071b184849370414031) = box27660_3_gram26_run0 :=
  box27660_3_gram26_run0_eq

def box27660_3_gram26 : Tree 12 := .close 9 0x80b780b4b0848043b071b184849370414031
private theorem box27660_3_gram26_checked : box27660_3_gram26.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box27660_3_gram26_run (by decide +kernel)

def box27660_3_gram24 : Tree 12 := .split 8 0xb175b540b0545041b074547187417041 3 4 (185497420123172) box27660_3_gram25 box27660_3_gram26
private theorem box27660_3_gram24_checked : box27660_3_gram24.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box27660_3_gram24_run box27660_3_gram24_left_eq box27660_3_gram24_right_eq box27660_3_gram25_checked box27660_3_gram26_checked

private def box27660_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram23_right.bind (run row27660Orientation.signs 30 0xb27373b232b1b231b321b1302130b398b375b094b983b273b5323250b940b398b9839053b381b271b071534150419540b184b1745471734170417031))).map Grid.toRows)
private def box27660_3_gram27_run0 : Option (Grid 12) := box27660_3_gram27_run0Rows.map Grid.ofRows
private theorem box27660_3_gram27_run0_eq : (box27660_3_gram23_right.bind (run row27660Orientation.signs 30 0xb27373b232b1b231b321b1302130b398b375b094b983b273b5323250b940b398b9839053b381b271b071534150419540b184b1745471734170417031)) = box27660_3_gram27_run0 := by decide +kernel

private theorem box27660_3_gram27_run : box27660_3_gram23_right.bind (run row27660Orientation.signs 30 0xb27373b232b1b231b321b1302130b398b375b094b983b273b5323250b940b398b9839053b381b271b071534150419540b184b1745471734170417031) = box27660_3_gram27_run0 :=
  box27660_3_gram27_run0_eq

def box27660_3_gram27 : Tree 12 := .close 30 0xb27373b232b1b231b321b1302130b398b375b094b983b273b5323250b940b398b9839053b381b271b071534150419540b184b1745471734170417031
private theorem box27660_3_gram27_checked : box27660_3_gram27.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box27660_3_gram27_run (by decide +kernel)

def box27660_3_gram23 : Tree 12 := .split 4 0x8493734150414031 1 7 (-87492275760244) box27660_3_gram24 box27660_3_gram27
private theorem box27660_3_gram23_checked : box27660_3_gram23.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box27660_3_gram23_run box27660_3_gram23_left_eq box27660_3_gram23_right_eq box27660_3_gram24_checked box27660_3_gram27_checked

def box27660_3_gram19 : Tree 12 := .split 1 0x5471 3 4 (165729213480100) box27660_3_gram20 box27660_3_gram23
private theorem box27660_3_gram19_checked : box27660_3_gram19.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box27660_3_gram19_run box27660_3_gram19_left_eq box27660_3_gram19_right_eq box27660_3_gram20_checked box27660_3_gram23_checked

private def box27660_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram18_right.bind (run row27660Orientation.signs 32 0x73b1b371b3417341b13043b973b8b398b375b593b983b381b57187417341b031b9409540b130b398b0947154b9835471b0717031b3987154b983b38154717341b184b174715454717351))).map Grid.toRows)
private def box27660_3_gram28_run0 : Option (Grid 12) := box27660_3_gram28_run0Rows.map Grid.ofRows
private theorem box27660_3_gram28_run0_eq : (box27660_3_gram18_right.bind (run row27660Orientation.signs 32 0x73b1b371b3417341b13043b973b8b398b375b593b983b381b57187417341b031b9409540b130b398b0947154b9835471b0717031b3987154b983b38154717341b184b174715454717351)) = box27660_3_gram28_run0 := by decide +kernel

private def box27660_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_3_gram28_run0.bind (run row27660Orientation.signs 5 0x73b1b371b3417341b130))).map Grid.toRows)
private def box27660_3_gram28_run32 : Option (Grid 12) := box27660_3_gram28_run32Rows.map Grid.ofRows
private theorem box27660_3_gram28_run32_eq : (box27660_3_gram28_run0.bind (run row27660Orientation.signs 5 0x73b1b371b3417341b130)) = box27660_3_gram28_run32 := by decide +kernel

private theorem box27660_3_gram28_run : box27660_3_gram18_right.bind (run row27660Orientation.signs 37 0x73b1b371b3417341b13043b973b8b398b375b593b983b381b57187417341b031b9409540b130b398b0947154b9835471b0717031b3987154b983b38154717341b184b174715454717351) = box27660_3_gram28_run32 :=
  run_from_eq row27660Orientation.signs 32 5 0x73b1b371b3417341b13043b973b8b398b375b593b983b381b57187417341b031b9409540b130b398b0947154b9835471b0717031b3987154b983b38154717341b184b174715454717351 box27660_3_gram28_run0_eq (box27660_3_gram28_run32_eq)

def box27660_3_gram28 : Tree 12 := .close 37 0x73b1b371b3417341b13043b973b8b398b375b593b983b381b57187417341b031b9409540b130b398b0947154b9835471b0717031b3987154b983b38154717341b184b174715454717351
private theorem box27660_3_gram28_checked : box27660_3_gram28.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box27660_3_gram28_run (by decide +kernel)

def box27660_3_gram18 : Tree 12 := .split 1 0x4031 1 7 (-63937605559043) box27660_3_gram19 box27660_3_gram28
private theorem box27660_3_gram18_checked : box27660_3_gram18.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box27660_3_gram18_run box27660_3_gram18_left_eq box27660_3_gram18_right_eq box27660_3_gram19_checked box27660_3_gram28_checked

def box27660_3_gram16 : Tree 12 := .split 0 0x0 3 4 (126192800193955) box27660_3_gram17 box27660_3_gram18
private theorem box27660_3_gram16_checked : box27660_3_gram16.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27660_3_gram16_run box27660_3_gram16_left_eq box27660_3_gram16_right_eq box27660_3_gram17_checked box27660_3_gram18_checked

def box27660_3_gram0 : Tree 12 := .split 5 0x321050212150b3988531 1 7 (-111046945961444) box27660_3_gram1 box27660_3_gram16
private theorem box27660_3_gram0_checked : box27660_3_gram0.checkToFrom row27660Orientation.signs (fun _ => false) box27660_3_start = true :=
  Tree.checkToFrom_split_eq box27660_3_gram0_run box27660_3_gram0_left_eq box27660_3_gram0_right_eq box27660_3_gram1_checked box27660_3_gram16_checked

def box27660_3 : CoherenceTree 12 := .box box27660_3_gram0

theorem box27660_3_checked : box27660_3.withAngles row27660Pattern row27660Orientation.signs row27660Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27660Pattern) (s := row27660Orientation.signs) (cuts := row27660Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27660_3_gram0)
    box27660_3_start_eq box27660_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
