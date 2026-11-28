module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box05.Bounds

/-! # Gram checks for row 8145 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_5_gram1_run : box8145_5_gram0_left.bind (run row8145Orientation.signs 0 0x0) = box8145_5_gram0_left :=
  run_from_zero row8145Orientation.signs 0 box8145_5_gram0_left

private def box8145_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram0_left 0 0 5 6 (110964286740083) false).map Grid.toRows)
private def box8145_5_gram1_left : Option (Grid 12) := box8145_5_gram1_leftRows.map Grid.ofRows
private theorem box8145_5_gram1_left_eq : splitChild? row8145Orientation.signs box8145_5_gram0_left 0 0 5 6 (110964286740083) false = box8145_5_gram1_left := by decide +kernel

private def box8145_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram0_left 0 0 5 6 (110964286740083) true).map Grid.toRows)
private def box8145_5_gram1_right : Option (Grid 12) := box8145_5_gram1_rightRows.map Grid.ofRows
private theorem box8145_5_gram1_right_eq : splitChild? row8145Orientation.signs box8145_5_gram0_left 0 0 5 6 (110964286740083) true = box8145_5_gram1_right := by decide +kernel

private theorem box8145_5_gram2_run : box8145_5_gram1_left.bind (run row8145Orientation.signs 0 0x0) = box8145_5_gram1_left :=
  run_from_zero row8145Orientation.signs 0 box8145_5_gram1_left

private def box8145_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram1_left 0 0 1 5 (-19683494398995) false).map Grid.toRows)
private def box8145_5_gram2_left : Option (Grid 12) := box8145_5_gram2_leftRows.map Grid.ofRows
private theorem box8145_5_gram2_left_eq : splitChild? row8145Orientation.signs box8145_5_gram1_left 0 0 1 5 (-19683494398995) false = box8145_5_gram2_left := by decide +kernel

private def box8145_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram1_left 0 0 1 5 (-19683494398995) true).map Grid.toRows)
private def box8145_5_gram2_right : Option (Grid 12) := box8145_5_gram2_rightRows.map Grid.ofRows
private theorem box8145_5_gram2_right_eq : splitChild? row8145Orientation.signs box8145_5_gram1_left 0 0 1 5 (-19683494398995) true = box8145_5_gram2_right := by decide +kernel

private def box8145_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram2_left.bind (run row8145Orientation.signs 11 0xa184a461a184a162a461a195a2658194915421545461))).map Grid.toRows)
private def box8145_5_gram3_run0 : Option (Grid 12) := box8145_5_gram3_run0Rows.map Grid.ofRows
private theorem box8145_5_gram3_run0_eq : (box8145_5_gram2_left.bind (run row8145Orientation.signs 11 0xa184a461a184a162a461a195a2658194915421545461)) = box8145_5_gram3_run0 := by decide +kernel

private theorem box8145_5_gram3_run : box8145_5_gram2_left.bind (run row8145Orientation.signs 11 0xa184a461a184a162a461a195a2658194915421545461) = box8145_5_gram3_run0 :=
  box8145_5_gram3_run0_eq

private def box8145_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram3_run0 0 0 5 6 (68908291173940) false).map Grid.toRows)
private def box8145_5_gram3_left : Option (Grid 12) := box8145_5_gram3_leftRows.map Grid.ofRows
private theorem box8145_5_gram3_left_eq : splitChild? row8145Orientation.signs box8145_5_gram3_run0 0 0 5 6 (68908291173940) false = box8145_5_gram3_left := by decide +kernel

private def box8145_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram3_run0 0 0 5 6 (68908291173940) true).map Grid.toRows)
private def box8145_5_gram3_right : Option (Grid 12) := box8145_5_gram3_rightRows.map Grid.ofRows
private theorem box8145_5_gram3_right_eq : splitChild? row8145Orientation.signs box8145_5_gram3_run0 0 0 5 6 (68908291173940) true = box8145_5_gram3_right := by decide +kernel

private def box8145_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram3_left.bind (run row8145Orientation.signs 27 0x652121a661a5a184615465a2a46181a6a265a1658165a1845164615465a2a162a45254618651a26581652165516465a28651a2658165))).map Grid.toRows)
private def box8145_5_gram4_run0 : Option (Grid 12) := box8145_5_gram4_run0Rows.map Grid.ofRows
private theorem box8145_5_gram4_run0_eq : (box8145_5_gram3_left.bind (run row8145Orientation.signs 27 0x652121a661a5a184615465a2a46181a6a265a1658165a1845164615465a2a162a45254618651a26581652165516465a28651a2658165)) = box8145_5_gram4_run0 := by decide +kernel

private theorem box8145_5_gram4_run : box8145_5_gram3_left.bind (run row8145Orientation.signs 27 0x652121a661a5a184615465a2a46181a6a265a1658165a1845164615465a2a162a45254618651a26581652165516465a28651a2658165) = box8145_5_gram4_run0 :=
  box8145_5_gram4_run0_eq

def box8145_5_gram4 : Tree 12 := .close 27 0x652121a661a5a184615465a2a46181a6a265a1658165a1845164615465a2a162a45254618651a26581652165516465a28651a2658165
private theorem box8145_5_gram4_checked : box8145_5_gram4.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box8145_5_gram4_run (by decide +kernel)

private def box8145_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram3_right.bind (run row8145Orientation.signs 11 0x61a5a1846154a4615461a16581655164865461545461))).map Grid.toRows)
private def box8145_5_gram5_run0 : Option (Grid 12) := box8145_5_gram5_run0Rows.map Grid.ofRows
private theorem box8145_5_gram5_run0_eq : (box8145_5_gram3_right.bind (run row8145Orientation.signs 11 0x61a5a1846154a4615461a16581655164865461545461)) = box8145_5_gram5_run0 := by decide +kernel

private theorem box8145_5_gram5_run : box8145_5_gram3_right.bind (run row8145Orientation.signs 11 0x61a5a1846154a4615461a16581655164865461545461) = box8145_5_gram5_run0 :=
  box8145_5_gram5_run0_eq

def box8145_5_gram5 : Tree 12 := .close 11 0x61a5a1846154a4615461a16581655164865461545461
private theorem box8145_5_gram5_checked : box8145_5_gram5.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram5_run (by decide +kernel)

def box8145_5_gram3 : Tree 12 := .split 11 0xa184a461a184a162a461a195a2658194915421545461 5 6 (68908291173940) box8145_5_gram4 box8145_5_gram5
private theorem box8145_5_gram3_checked : box8145_5_gram3.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram3_run box8145_5_gram3_left_eq box8145_5_gram3_right_eq box8145_5_gram4_checked box8145_5_gram5_checked

private theorem box8145_5_gram6_run : box8145_5_gram2_right.bind (run row8145Orientation.signs 0 0x0) = box8145_5_gram2_right :=
  run_from_zero row8145Orientation.signs 0 box8145_5_gram2_right

private def box8145_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram2_right 0 0 4 5 (83828261690807) false).map Grid.toRows)
private def box8145_5_gram6_left : Option (Grid 12) := box8145_5_gram6_leftRows.map Grid.ofRows
private theorem box8145_5_gram6_left_eq : splitChild? row8145Orientation.signs box8145_5_gram2_right 0 0 4 5 (83828261690807) false = box8145_5_gram6_left := by decide +kernel

private def box8145_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram2_right 0 0 4 5 (83828261690807) true).map Grid.toRows)
private def box8145_5_gram6_right : Option (Grid 12) := box8145_5_gram6_rightRows.map Grid.ofRows
private theorem box8145_5_gram6_right_eq : splitChild? row8145Orientation.signs box8145_5_gram2_right 0 0 4 5 (83828261690807) true = box8145_5_gram6_right := by decide +kernel

private theorem box8145_5_gram7_run : box8145_5_gram6_left.bind (run row8145Orientation.signs 0 0x0) = box8145_5_gram6_left :=
  run_from_zero row8145Orientation.signs 0 box8145_5_gram6_left

private def box8145_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram6_left 0 0 5 6 (64973920488884) false).map Grid.toRows)
private def box8145_5_gram7_left : Option (Grid 12) := box8145_5_gram7_leftRows.map Grid.ofRows
private theorem box8145_5_gram7_left_eq : splitChild? row8145Orientation.signs box8145_5_gram6_left 0 0 5 6 (64973920488884) false = box8145_5_gram7_left := by decide +kernel

private def box8145_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram6_left 0 0 5 6 (64973920488884) true).map Grid.toRows)
private def box8145_5_gram7_right : Option (Grid 12) := box8145_5_gram7_rightRows.map Grid.ofRows
private theorem box8145_5_gram7_right_eq : splitChild? row8145Orientation.signs box8145_5_gram6_left 0 0 5 6 (64973920488884) true = box8145_5_gram7_right := by decide +kernel

private def box8145_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram7_left.bind (run row8145Orientation.signs 7 0xa26565a2a26565a2a26565a2a265))).map Grid.toRows)
private def box8145_5_gram8_run0 : Option (Grid 12) := box8145_5_gram8_run0Rows.map Grid.ofRows
private theorem box8145_5_gram8_run0_eq : (box8145_5_gram7_left.bind (run row8145Orientation.signs 7 0xa26565a2a26565a2a26565a2a265)) = box8145_5_gram8_run0 := by decide +kernel

private theorem box8145_5_gram8_run : box8145_5_gram7_left.bind (run row8145Orientation.signs 7 0xa26565a2a26565a2a26565a2a265) = box8145_5_gram8_run0 :=
  box8145_5_gram8_run0_eq

def box8145_5_gram8 : Tree 12 := .close 7 0xa26565a2a26565a2a26565a2a265
private theorem box8145_5_gram8_checked : box8145_5_gram8.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box8145_5_gram8_run (by decide +kernel)

private def box8145_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram7_right.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_5_gram9_run0 : Option (Grid 12) := box8145_5_gram9_run0Rows.map Grid.ofRows
private theorem box8145_5_gram9_run0_eq : (box8145_5_gram7_right.bind (run row8145Orientation.signs 1 0xa265)) = box8145_5_gram9_run0 := by decide +kernel

private theorem box8145_5_gram9_run : box8145_5_gram7_right.bind (run row8145Orientation.signs 1 0xa265) = box8145_5_gram9_run0 :=
  box8145_5_gram9_run0_eq

private def box8145_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram9_run0 0 0 1 5 (17931171097522) false).map Grid.toRows)
private def box8145_5_gram9_left : Option (Grid 12) := box8145_5_gram9_leftRows.map Grid.ofRows
private theorem box8145_5_gram9_left_eq : splitChild? row8145Orientation.signs box8145_5_gram9_run0 0 0 1 5 (17931171097522) false = box8145_5_gram9_left := by decide +kernel

private def box8145_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram9_run0 0 0 1 5 (17931171097522) true).map Grid.toRows)
private def box8145_5_gram9_right : Option (Grid 12) := box8145_5_gram9_rightRows.map Grid.ofRows
private theorem box8145_5_gram9_right_eq : splitChild? row8145Orientation.signs box8145_5_gram9_run0 0 0 1 5 (17931171097522) true = box8145_5_gram9_right := by decide +kernel

private def box8145_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram9_left.bind (run row8145Orientation.signs 1 0xa152))).map Grid.toRows)
private def box8145_5_gram10_run0 : Option (Grid 12) := box8145_5_gram10_run0Rows.map Grid.ofRows
private theorem box8145_5_gram10_run0_eq : (box8145_5_gram9_left.bind (run row8145Orientation.signs 1 0xa152)) = box8145_5_gram10_run0 := by decide +kernel

private theorem box8145_5_gram10_run : box8145_5_gram9_left.bind (run row8145Orientation.signs 1 0xa152) = box8145_5_gram10_run0 :=
  box8145_5_gram10_run0_eq

private def box8145_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram10_run0 0 0 4 5 (51405907964246) false).map Grid.toRows)
private def box8145_5_gram10_left : Option (Grid 12) := box8145_5_gram10_leftRows.map Grid.ofRows
private theorem box8145_5_gram10_left_eq : splitChild? row8145Orientation.signs box8145_5_gram10_run0 0 0 4 5 (51405907964246) false = box8145_5_gram10_left := by decide +kernel

private def box8145_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram10_run0 0 0 4 5 (51405907964246) true).map Grid.toRows)
private def box8145_5_gram10_right : Option (Grid 12) := box8145_5_gram10_rightRows.map Grid.ofRows
private theorem box8145_5_gram10_right_eq : splitChild? row8145Orientation.signs box8145_5_gram10_run0 0 0 4 5 (51405907964246) true = box8145_5_gram10_right := by decide +kernel

private def box8145_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram10_left.bind (run row8145Orientation.signs 1 0x8654))).map Grid.toRows)
private def box8145_5_gram11_run0 : Option (Grid 12) := box8145_5_gram11_run0Rows.map Grid.ofRows
private theorem box8145_5_gram11_run0_eq : (box8145_5_gram10_left.bind (run row8145Orientation.signs 1 0x8654)) = box8145_5_gram11_run0 := by decide +kernel

private theorem box8145_5_gram11_run : box8145_5_gram10_left.bind (run row8145Orientation.signs 1 0x8654) = box8145_5_gram11_run0 :=
  box8145_5_gram11_run0_eq

private def box8145_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram11_run0 0 0 5 6 (87969103614483) false).map Grid.toRows)
private def box8145_5_gram11_left : Option (Grid 12) := box8145_5_gram11_leftRows.map Grid.ofRows
private theorem box8145_5_gram11_left_eq : splitChild? row8145Orientation.signs box8145_5_gram11_run0 0 0 5 6 (87969103614483) false = box8145_5_gram11_left := by decide +kernel

private def box8145_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram11_run0 0 0 5 6 (87969103614483) true).map Grid.toRows)
private def box8145_5_gram11_right : Option (Grid 12) := box8145_5_gram11_rightRows.map Grid.ofRows
private theorem box8145_5_gram11_right_eq : splitChild? row8145Orientation.signs box8145_5_gram11_run0 0 0 5 6 (87969103614483) true = box8145_5_gram11_right := by decide +kernel

private def box8145_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram11_left.bind (run row8145Orientation.signs 13 0x61a5a18481a6a4658165a1848654a4528541a265a16581656154))).map Grid.toRows)
private def box8145_5_gram12_run0 : Option (Grid 12) := box8145_5_gram12_run0Rows.map Grid.ofRows
private theorem box8145_5_gram12_run0_eq : (box8145_5_gram11_left.bind (run row8145Orientation.signs 13 0x61a5a18481a6a4658165a1848654a4528541a265a16581656154)) = box8145_5_gram12_run0 := by decide +kernel

private theorem box8145_5_gram12_run : box8145_5_gram11_left.bind (run row8145Orientation.signs 13 0x61a5a18481a6a4658165a1848654a4528541a265a16581656154) = box8145_5_gram12_run0 :=
  box8145_5_gram12_run0_eq

def box8145_5_gram12 : Tree 12 := .close 13 0x61a5a18481a6a4658165a1848654a4528541a265a16581656154
private theorem box8145_5_gram12_checked : box8145_5_gram12.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box8145_5_gram12_run (by decide +kernel)

private def box8145_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram11_right.bind (run row8145Orientation.signs 8 0x61a5a184a461a1658165869496546154))).map Grid.toRows)
private def box8145_5_gram13_run0 : Option (Grid 12) := box8145_5_gram13_run0Rows.map Grid.ofRows
private theorem box8145_5_gram13_run0_eq : (box8145_5_gram11_right.bind (run row8145Orientation.signs 8 0x61a5a184a461a1658165869496546154)) = box8145_5_gram13_run0 := by decide +kernel

private theorem box8145_5_gram13_run : box8145_5_gram11_right.bind (run row8145Orientation.signs 8 0x61a5a184a461a1658165869496546154) = box8145_5_gram13_run0 :=
  box8145_5_gram13_run0_eq

def box8145_5_gram13 : Tree 12 := .close 8 0x61a5a184a461a1658165869496546154
private theorem box8145_5_gram13_checked : box8145_5_gram13.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram13_run (by decide +kernel)

def box8145_5_gram11 : Tree 12 := .split 1 0x8654 5 6 (87969103614483) box8145_5_gram12 box8145_5_gram13
private theorem box8145_5_gram11_checked : box8145_5_gram11.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram11_run box8145_5_gram11_left_eq box8145_5_gram11_right_eq box8145_5_gram12_checked box8145_5_gram13_checked

private def box8145_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram10_right.bind (run row8145Orientation.signs 12 0x61a8a19881a6a1848691a4619651a1658194915461546541))).map Grid.toRows)
private def box8145_5_gram14_run0 : Option (Grid 12) := box8145_5_gram14_run0Rows.map Grid.ofRows
private theorem box8145_5_gram14_run0_eq : (box8145_5_gram10_right.bind (run row8145Orientation.signs 12 0x61a8a19881a6a1848691a4619651a1658194915461546541)) = box8145_5_gram14_run0 := by decide +kernel

private theorem box8145_5_gram14_run : box8145_5_gram10_right.bind (run row8145Orientation.signs 12 0x61a8a19881a6a1848691a4619651a1658194915461546541) = box8145_5_gram14_run0 :=
  box8145_5_gram14_run0_eq

def box8145_5_gram14 : Tree 12 := .close 12 0x61a8a19881a6a1848691a4619651a1658194915461546541
private theorem box8145_5_gram14_checked : box8145_5_gram14.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram14_run (by decide +kernel)

def box8145_5_gram10 : Tree 12 := .split 1 0xa152 4 5 (51405907964246) box8145_5_gram11 box8145_5_gram14
private theorem box8145_5_gram10_checked : box8145_5_gram10.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram10_run box8145_5_gram10_left_eq box8145_5_gram10_right_eq box8145_5_gram11_checked box8145_5_gram14_checked

private def box8145_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram9_right.bind (run row8145Orientation.signs 4 0x213032102165a152))).map Grid.toRows)
private def box8145_5_gram15_run0 : Option (Grid 12) := box8145_5_gram15_run0Rows.map Grid.ofRows
private theorem box8145_5_gram15_run0_eq : (box8145_5_gram9_right.bind (run row8145Orientation.signs 4 0x213032102165a152)) = box8145_5_gram15_run0 := by decide +kernel

private theorem box8145_5_gram15_run : box8145_5_gram9_right.bind (run row8145Orientation.signs 4 0x213032102165a152) = box8145_5_gram15_run0 :=
  box8145_5_gram15_run0_eq

private def box8145_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram15_run0 0 0 4 5 (51405907964246) false).map Grid.toRows)
private def box8145_5_gram15_left : Option (Grid 12) := box8145_5_gram15_leftRows.map Grid.ofRows
private theorem box8145_5_gram15_left_eq : splitChild? row8145Orientation.signs box8145_5_gram15_run0 0 0 4 5 (51405907964246) false = box8145_5_gram15_left := by decide +kernel

private def box8145_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram15_run0 0 0 4 5 (51405907964246) true).map Grid.toRows)
private def box8145_5_gram15_right : Option (Grid 12) := box8145_5_gram15_rightRows.map Grid.ofRows
private theorem box8145_5_gram15_right_eq : splitChild? row8145Orientation.signs box8145_5_gram15_run0 0 0 4 5 (51405907964246) true = box8145_5_gram15_right := by decide +kernel

private def box8145_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram15_left.bind (run row8145Orientation.signs 1 0x8654))).map Grid.toRows)
private def box8145_5_gram16_run0 : Option (Grid 12) := box8145_5_gram16_run0Rows.map Grid.ofRows
private theorem box8145_5_gram16_run0_eq : (box8145_5_gram15_left.bind (run row8145Orientation.signs 1 0x8654)) = box8145_5_gram16_run0 := by decide +kernel

private theorem box8145_5_gram16_run : box8145_5_gram15_left.bind (run row8145Orientation.signs 1 0x8654) = box8145_5_gram16_run0 :=
  box8145_5_gram16_run0_eq

private def box8145_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram16_run0 0 0 5 6 (87969103614483) false).map Grid.toRows)
private def box8145_5_gram16_left : Option (Grid 12) := box8145_5_gram16_leftRows.map Grid.ofRows
private theorem box8145_5_gram16_left_eq : splitChild? row8145Orientation.signs box8145_5_gram16_run0 0 0 5 6 (87969103614483) false = box8145_5_gram16_left := by decide +kernel

private def box8145_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram16_run0 0 0 5 6 (87969103614483) true).map Grid.toRows)
private def box8145_5_gram16_right : Option (Grid 12) := box8145_5_gram16_rightRows.map Grid.ofRows
private theorem box8145_5_gram16_right_eq : splitChild? row8145Orientation.signs box8145_5_gram16_run0 0 0 5 6 (87969103614483) true = box8145_5_gram16_right := by decide +kernel

private def box8145_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram16_left.bind (run row8145Orientation.signs 4 0xa465a452a2658165))).map Grid.toRows)
private def box8145_5_gram17_run0 : Option (Grid 12) := box8145_5_gram17_run0Rows.map Grid.ofRows
private theorem box8145_5_gram17_run0_eq : (box8145_5_gram16_left.bind (run row8145Orientation.signs 4 0xa465a452a2658165)) = box8145_5_gram17_run0 := by decide +kernel

private theorem box8145_5_gram17_run : box8145_5_gram16_left.bind (run row8145Orientation.signs 4 0xa465a452a2658165) = box8145_5_gram17_run0 :=
  box8145_5_gram17_run0_eq

private def box8145_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram17_run0 0 0 1 5 (36738503845781) false).map Grid.toRows)
private def box8145_5_gram17_left : Option (Grid 12) := box8145_5_gram17_leftRows.map Grid.ofRows
private theorem box8145_5_gram17_left_eq : splitChild? row8145Orientation.signs box8145_5_gram17_run0 0 0 1 5 (36738503845781) false = box8145_5_gram17_left := by decide +kernel

private def box8145_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram17_run0 0 0 1 5 (36738503845781) true).map Grid.toRows)
private def box8145_5_gram17_right : Option (Grid 12) := box8145_5_gram17_rightRows.map Grid.ofRows
private theorem box8145_5_gram17_right_eq : splitChild? row8145Orientation.signs box8145_5_gram17_run0 0 0 1 5 (36738503845781) true = box8145_5_gram17_right := by decide +kernel

private def box8145_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram17_left.bind (run row8145Orientation.signs 17 0xa18686a561a5a1848654854181a686a58165a18486548541a1658165865461548541))).map Grid.toRows)
private def box8145_5_gram18_run0 : Option (Grid 12) := box8145_5_gram18_run0Rows.map Grid.ofRows
private theorem box8145_5_gram18_run0_eq : (box8145_5_gram17_left.bind (run row8145Orientation.signs 17 0xa18686a561a5a1848654854181a686a58165a18486548541a1658165865461548541)) = box8145_5_gram18_run0 := by decide +kernel

private theorem box8145_5_gram18_run : box8145_5_gram17_left.bind (run row8145Orientation.signs 17 0xa18686a561a5a1848654854181a686a58165a18486548541a1658165865461548541) = box8145_5_gram18_run0 :=
  box8145_5_gram18_run0_eq

def box8145_5_gram18 : Tree 12 := .close 17 0xa18686a561a5a1848654854181a686a58165a18486548541a1658165865461548541
private theorem box8145_5_gram18_checked : box8145_5_gram18.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box8145_5_gram18_run (by decide +kernel)

private def box8145_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram17_right.bind (run row8145Orientation.signs 26 0x82a686a58654854182412130321081a6a184a1528152615282412130321082a58165865485412130321081652165865461548541))).map Grid.toRows)
private def box8145_5_gram19_run0 : Option (Grid 12) := box8145_5_gram19_run0Rows.map Grid.ofRows
private theorem box8145_5_gram19_run0_eq : (box8145_5_gram17_right.bind (run row8145Orientation.signs 26 0x82a686a58654854182412130321081a6a184a1528152615282412130321082a58165865485412130321081652165865461548541)) = box8145_5_gram19_run0 := by decide +kernel

private theorem box8145_5_gram19_run : box8145_5_gram17_right.bind (run row8145Orientation.signs 26 0x82a686a58654854182412130321081a6a184a1528152615282412130321082a58165865485412130321081652165865461548541) = box8145_5_gram19_run0 :=
  box8145_5_gram19_run0_eq

def box8145_5_gram19 : Tree 12 := .close 26 0x82a686a58654854182412130321081a6a184a1528152615282412130321082a58165865485412130321081652165865461548541
private theorem box8145_5_gram19_checked : box8145_5_gram19.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram19_run (by decide +kernel)

def box8145_5_gram17 : Tree 12 := .split 4 0xa465a452a2658165 1 5 (36738503845781) box8145_5_gram18 box8145_5_gram19
private theorem box8145_5_gram17_checked : box8145_5_gram17.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram17_run box8145_5_gram17_left_eq box8145_5_gram17_right_eq box8145_5_gram18_checked box8145_5_gram19_checked

private def box8145_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram16_right.bind (run row8145Orientation.signs 20 0x61a5a18481526152854282412130321082a642a6a4658165a4522130321086b9a265216586949654))).map Grid.toRows)
private def box8145_5_gram20_run0 : Option (Grid 12) := box8145_5_gram20_run0Rows.map Grid.ofRows
private theorem box8145_5_gram20_run0_eq : (box8145_5_gram16_right.bind (run row8145Orientation.signs 20 0x61a5a18481526152854282412130321082a642a6a4658165a4522130321086b9a265216586949654)) = box8145_5_gram20_run0 := by decide +kernel

private theorem box8145_5_gram20_run : box8145_5_gram16_right.bind (run row8145Orientation.signs 20 0x61a5a18481526152854282412130321082a642a6a4658165a4522130321086b9a265216586949654) = box8145_5_gram20_run0 :=
  box8145_5_gram20_run0_eq

def box8145_5_gram20 : Tree 12 := .close 20 0x61a5a18481526152854282412130321082a642a6a4658165a4522130321086b9a265216586949654
private theorem box8145_5_gram20_checked : box8145_5_gram20.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram20_run (by decide +kernel)

def box8145_5_gram16 : Tree 12 := .split 1 0x8654 5 6 (87969103614483) box8145_5_gram17 box8145_5_gram20
private theorem box8145_5_gram16_checked : box8145_5_gram16.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram16_run box8145_5_gram16_left_eq box8145_5_gram16_right_eq box8145_5_gram17_checked box8145_5_gram20_checked

private def box8145_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram15_right.bind (run row8145Orientation.signs 32 0x61a8a19886a5a184a152854291428132a46183212130321082a686a5618421848654a1528542834285412130321082a686a52184865443828542834281428541824143212130321082a681a686a5a1842184a1528691a461854121304310321082a681a6a1842184819286918291a46182a6a18481928691a461964182a6a165819496548654925491546154a452))).map Grid.toRows)
private def box8145_5_gram21_run0 : Option (Grid 12) := box8145_5_gram21_run0Rows.map Grid.ofRows
private theorem box8145_5_gram21_run0_eq : (box8145_5_gram15_right.bind (run row8145Orientation.signs 32 0x61a8a19886a5a184a152854291428132a46183212130321082a686a5618421848654a1528542834285412130321082a686a52184865443828542834281428541824143212130321082a681a686a5a1842184a1528691a461854121304310321082a681a6a1842184819286918291a46182a6a18481928691a461964182a6a165819496548654925491546154a452)) = box8145_5_gram21_run0 := by decide +kernel

private def box8145_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram21_run0.bind (run row8145Orientation.signs 32 0x61a8a19886a5a184a152854291428132a46183212130321082a686a5618421848654a1528542834285412130321082a686a52184865443828542834281428541824143212130321082a681a686a5))).map Grid.toRows)
private def box8145_5_gram21_run32 : Option (Grid 12) := box8145_5_gram21_run32Rows.map Grid.ofRows
private theorem box8145_5_gram21_run32_eq : (box8145_5_gram21_run0.bind (run row8145Orientation.signs 32 0x61a8a19886a5a184a152854291428132a46183212130321082a686a5618421848654a1528542834285412130321082a686a52184865443828542834281428541824143212130321082a681a686a5)) = box8145_5_gram21_run32 := by decide +kernel

private def box8145_5_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram21_run32.bind (run row8145Orientation.signs 7 0x61a8a19886a5a184a15285429142))).map Grid.toRows)
private def box8145_5_gram21_run64 : Option (Grid 12) := box8145_5_gram21_run64Rows.map Grid.ofRows
private theorem box8145_5_gram21_run64_eq : (box8145_5_gram21_run32.bind (run row8145Orientation.signs 7 0x61a8a19886a5a184a15285429142)) = box8145_5_gram21_run64 := by decide +kernel

private theorem box8145_5_gram21_run : box8145_5_gram15_right.bind (run row8145Orientation.signs 71 0x61a8a19886a5a184a152854291428132a46183212130321082a686a5618421848654a1528542834285412130321082a686a52184865443828542834281428541824143212130321082a681a686a5a1842184a1528691a461854121304310321082a681a6a1842184819286918291a46182a6a18481928691a461964182a6a165819496548654925491546154a452) = box8145_5_gram21_run64 :=
  run_from_eq row8145Orientation.signs 32 39 0x61a8a19886a5a184a152854291428132a46183212130321082a686a5618421848654a1528542834285412130321082a686a52184865443828542834281428541824143212130321082a681a686a5a1842184a1528691a461854121304310321082a681a6a1842184819286918291a46182a6a18481928691a461964182a6a165819496548654925491546154a452 box8145_5_gram21_run0_eq (run_from_eq row8145Orientation.signs 32 7 0x61a8a19886a5a184a152854291428132a46183212130321082a686a5618421848654a1528542834285412130321082a686a52184865443828542834281428541824143212130321082a681a686a5 box8145_5_gram21_run32_eq (box8145_5_gram21_run64_eq))

def box8145_5_gram21 : Tree 12 := .close 71 0x61a8a19886a5a184a152854291428132a46183212130321082a686a5618421848654a1528542834285412130321082a686a52184865443828542834281428541824143212130321082a681a686a5a1842184a1528691a461854121304310321082a681a6a1842184819286918291a46182a6a18481928691a461964182a6a165819496548654925491546154a452
private theorem box8145_5_gram21_checked : box8145_5_gram21.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram21_run (by decide +kernel)

def box8145_5_gram15 : Tree 12 := .split 4 0x213032102165a152 4 5 (51405907964246) box8145_5_gram16 box8145_5_gram21
private theorem box8145_5_gram15_checked : box8145_5_gram15.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box8145_5_gram15_run box8145_5_gram15_left_eq box8145_5_gram15_right_eq box8145_5_gram16_checked box8145_5_gram21_checked

def box8145_5_gram9 : Tree 12 := .split 1 0xa265 1 5 (17931171097522) box8145_5_gram10 box8145_5_gram15
private theorem box8145_5_gram9_checked : box8145_5_gram9.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box8145_5_gram9_run box8145_5_gram9_left_eq box8145_5_gram9_right_eq box8145_5_gram10_checked box8145_5_gram15_checked

def box8145_5_gram7 : Tree 12 := .split 0 0x0 5 6 (64973920488884) box8145_5_gram8 box8145_5_gram9
private theorem box8145_5_gram7_checked : box8145_5_gram7.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram7_run box8145_5_gram7_left_eq box8145_5_gram7_right_eq box8145_5_gram8_checked box8145_5_gram9_checked

private def box8145_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram6_right.bind (run row8145Orientation.signs 4 0xa1526541a2655164))).map Grid.toRows)
private def box8145_5_gram22_run0 : Option (Grid 12) := box8145_5_gram22_run0Rows.map Grid.ofRows
private theorem box8145_5_gram22_run0_eq : (box8145_5_gram6_right.bind (run row8145Orientation.signs 4 0xa1526541a2655164)) = box8145_5_gram22_run0 := by decide +kernel

private theorem box8145_5_gram22_run : box8145_5_gram6_right.bind (run row8145Orientation.signs 4 0xa1526541a2655164) = box8145_5_gram22_run0 :=
  box8145_5_gram22_run0_eq

private def box8145_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram22_run0 0 0 5 6 (56468286713036) false).map Grid.toRows)
private def box8145_5_gram22_left : Option (Grid 12) := box8145_5_gram22_leftRows.map Grid.ofRows
private theorem box8145_5_gram22_left_eq : splitChild? row8145Orientation.signs box8145_5_gram22_run0 0 0 5 6 (56468286713036) false = box8145_5_gram22_left := by decide +kernel

private def box8145_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram22_run0 0 0 5 6 (56468286713036) true).map Grid.toRows)
private def box8145_5_gram22_right : Option (Grid 12) := box8145_5_gram22_rightRows.map Grid.ofRows
private theorem box8145_5_gram22_right_eq : splitChild? row8145Orientation.signs box8145_5_gram22_run0 0 0 5 6 (56468286713036) true = box8145_5_gram22_right := by decide +kernel

private def box8145_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram22_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_5_gram23_run0 : Option (Grid 12) := box8145_5_gram23_run0Rows.map Grid.ofRows
private theorem box8145_5_gram23_run0_eq : (box8145_5_gram22_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_5_gram23_run0 := by decide +kernel

private theorem box8145_5_gram23_run : box8145_5_gram22_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_5_gram23_run0 :=
  box8145_5_gram23_run0_eq

def box8145_5_gram23 : Tree 12 := .close 1 0xa652
private theorem box8145_5_gram23_checked : box8145_5_gram23.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box8145_5_gram23_run (by decide +kernel)

private def box8145_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram22_right.bind (run row8145Orientation.signs 32 0xa184a4828291a461a2519251425121303210a19882a681a621a6a165a1849154615421548192a45291428691a461546196516541219882a6a265a1658194516486549254915461545461))).map Grid.toRows)
private def box8145_5_gram24_run0 : Option (Grid 12) := box8145_5_gram24_run0Rows.map Grid.ofRows
private theorem box8145_5_gram24_run0_eq : (box8145_5_gram22_right.bind (run row8145Orientation.signs 32 0xa184a4828291a461a2519251425121303210a19882a681a621a6a165a1849154615421548192a45291428691a461546196516541219882a6a265a1658194516486549254915461545461)) = box8145_5_gram24_run0 := by decide +kernel

private def box8145_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram24_run0.bind (run row8145Orientation.signs 5 0xa184a4828291a461a251))).map Grid.toRows)
private def box8145_5_gram24_run32 : Option (Grid 12) := box8145_5_gram24_run32Rows.map Grid.ofRows
private theorem box8145_5_gram24_run32_eq : (box8145_5_gram24_run0.bind (run row8145Orientation.signs 5 0xa184a4828291a461a251)) = box8145_5_gram24_run32 := by decide +kernel

private theorem box8145_5_gram24_run : box8145_5_gram22_right.bind (run row8145Orientation.signs 37 0xa184a4828291a461a2519251425121303210a19882a681a621a6a165a1849154615421548192a45291428691a461546196516541219882a6a265a1658194516486549254915461545461) = box8145_5_gram24_run32 :=
  run_from_eq row8145Orientation.signs 32 5 0xa184a4828291a461a2519251425121303210a19882a681a621a6a165a1849154615421548192a45291428691a461546196516541219882a6a265a1658194516486549254915461545461 box8145_5_gram24_run0_eq (box8145_5_gram24_run32_eq)

def box8145_5_gram24 : Tree 12 := .close 37 0xa184a4828291a461a2519251425121303210a19882a681a621a6a165a1849154615421548192a45291428691a461546196516541219882a6a265a1658194516486549254915461545461
private theorem box8145_5_gram24_checked : box8145_5_gram24.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram24_run (by decide +kernel)

def box8145_5_gram22 : Tree 12 := .split 4 0xa1526541a2655164 5 6 (56468286713036) box8145_5_gram23 box8145_5_gram24
private theorem box8145_5_gram22_checked : box8145_5_gram22.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box8145_5_gram22_run box8145_5_gram22_left_eq box8145_5_gram22_right_eq box8145_5_gram23_checked box8145_5_gram24_checked

def box8145_5_gram6 : Tree 12 := .split 0 0x0 4 5 (83828261690807) box8145_5_gram7 box8145_5_gram22
private theorem box8145_5_gram6_checked : box8145_5_gram6.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box8145_5_gram6_run box8145_5_gram6_left_eq box8145_5_gram6_right_eq box8145_5_gram7_checked box8145_5_gram22_checked

def box8145_5_gram2 : Tree 12 := .split 0 0x0 1 5 (-19683494398995) box8145_5_gram3 box8145_5_gram6
private theorem box8145_5_gram2_checked : box8145_5_gram2.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram2_run box8145_5_gram2_left_eq box8145_5_gram2_right_eq box8145_5_gram3_checked box8145_5_gram6_checked

private def box8145_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram1_right.bind (run row8145Orientation.signs 14 0x81b5b561b154b561a195b194b1649164965491545461a4b8b4655164))).map Grid.toRows)
private def box8145_5_gram25_run0 : Option (Grid 12) := box8145_5_gram25_run0Rows.map Grid.ofRows
private theorem box8145_5_gram25_run0_eq : (box8145_5_gram1_right.bind (run row8145Orientation.signs 14 0x81b5b561b154b561a195b194b1649164965491545461a4b8b4655164)) = box8145_5_gram25_run0 := by decide +kernel

private theorem box8145_5_gram25_run : box8145_5_gram1_right.bind (run row8145Orientation.signs 14 0x81b5b561b154b561a195b194b1649164965491545461a4b8b4655164) = box8145_5_gram25_run0 :=
  box8145_5_gram25_run0_eq

private def box8145_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram25_run0 0 0 1 5 (18176751779098) false).map Grid.toRows)
private def box8145_5_gram25_left : Option (Grid 12) := box8145_5_gram25_leftRows.map Grid.ofRows
private theorem box8145_5_gram25_left_eq : splitChild? row8145Orientation.signs box8145_5_gram25_run0 0 0 1 5 (18176751779098) false = box8145_5_gram25_left := by decide +kernel

private def box8145_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram25_run0 0 0 1 5 (18176751779098) true).map Grid.toRows)
private def box8145_5_gram25_right : Option (Grid 12) := box8145_5_gram25_rightRows.map Grid.ofRows
private theorem box8145_5_gram25_right_eq : splitChild? row8145Orientation.signs box8145_5_gram25_run0 0 0 1 5 (18176751779098) true = box8145_5_gram25_right := by decide +kernel

private def box8145_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram25_left.bind (run row8145Orientation.signs 11 0xa184a46181b5a165a184b164b1546154b56154616541))).map Grid.toRows)
private def box8145_5_gram26_run0 : Option (Grid 12) := box8145_5_gram26_run0Rows.map Grid.ofRows
private theorem box8145_5_gram26_run0_eq : (box8145_5_gram25_left.bind (run row8145Orientation.signs 11 0xa184a46181b5a165a184b164b1546154b56154616541)) = box8145_5_gram26_run0 := by decide +kernel

private theorem box8145_5_gram26_run : box8145_5_gram25_left.bind (run row8145Orientation.signs 11 0xa184a46181b5a165a184b164b1546154b56154616541) = box8145_5_gram26_run0 :=
  box8145_5_gram26_run0_eq

def box8145_5_gram26 : Tree 12 := .close 11 0xa184a46181b5a165a184b164b1546154b56154616541
private theorem box8145_5_gram26_checked : box8145_5_gram26.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box8145_5_gram26_run (by decide +kernel)

private def box8145_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram25_right.bind (run row8145Orientation.signs 14 0x81b5a184b56185b981b5b154b56186b985b996548654b154b5615461))).map Grid.toRows)
private def box8145_5_gram27_run0 : Option (Grid 12) := box8145_5_gram27_run0Rows.map Grid.ofRows
private theorem box8145_5_gram27_run0_eq : (box8145_5_gram25_right.bind (run row8145Orientation.signs 14 0x81b5a184b56185b981b5b154b56186b985b996548654b154b5615461)) = box8145_5_gram27_run0 := by decide +kernel

private theorem box8145_5_gram27_run : box8145_5_gram25_right.bind (run row8145Orientation.signs 14 0x81b5a184b56185b981b5b154b56186b985b996548654b154b5615461) = box8145_5_gram27_run0 :=
  box8145_5_gram27_run0_eq

private def box8145_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram27_run0 0 0 5 6 (145088103791017) false).map Grid.toRows)
private def box8145_5_gram27_left : Option (Grid 12) := box8145_5_gram27_leftRows.map Grid.ofRows
private theorem box8145_5_gram27_left_eq : splitChild? row8145Orientation.signs box8145_5_gram27_run0 0 0 5 6 (145088103791017) false = box8145_5_gram27_left := by decide +kernel

private def box8145_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram27_run0 0 0 5 6 (145088103791017) true).map Grid.toRows)
private def box8145_5_gram27_right : Option (Grid 12) := box8145_5_gram27_rightRows.map Grid.ofRows
private theorem box8145_5_gram27_right_eq : splitChild? row8145Orientation.signs box8145_5_gram27_run0 0 0 5 6 (145088103791017) true = box8145_5_gram27_right := by decide +kernel

private def box8145_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram27_left.bind (run row8145Orientation.signs 13 0x61a5a184516281526152a46182412130321082a6a265a1652165))).map Grid.toRows)
private def box8145_5_gram28_run0 : Option (Grid 12) := box8145_5_gram28_run0Rows.map Grid.ofRows
private theorem box8145_5_gram28_run0_eq : (box8145_5_gram27_left.bind (run row8145Orientation.signs 13 0x61a5a184516281526152a46182412130321082a6a265a1652165)) = box8145_5_gram28_run0 := by decide +kernel

private theorem box8145_5_gram28_run : box8145_5_gram27_left.bind (run row8145Orientation.signs 13 0x61a5a184516281526152a46182412130321082a6a265a1652165) = box8145_5_gram28_run0 :=
  box8145_5_gram28_run0_eq

def box8145_5_gram28 : Tree 12 := .close 13 0x61a5a184516281526152a46182412130321082a6a265a1652165
private theorem box8145_5_gram28_checked : box8145_5_gram28.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box8145_5_gram28_run (by decide +kernel)

private def box8145_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram27_right.bind (run row8145Orientation.signs 2 0x40b7b465))).map Grid.toRows)
private def box8145_5_gram29_run0 : Option (Grid 12) := box8145_5_gram29_run0Rows.map Grid.ofRows
private theorem box8145_5_gram29_run0_eq : (box8145_5_gram27_right.bind (run row8145Orientation.signs 2 0x40b7b465)) = box8145_5_gram29_run0 := by decide +kernel

private theorem box8145_5_gram29_run : box8145_5_gram27_right.bind (run row8145Orientation.signs 2 0x40b7b465) = box8145_5_gram29_run0 :=
  box8145_5_gram29_run0_eq

def box8145_5_gram29 : Tree 12 := .close 2 0x40b7b465
private theorem box8145_5_gram29_checked : box8145_5_gram29.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram29_run (by decide +kernel)

def box8145_5_gram27 : Tree 12 := .split 14 0x81b5a184b56185b981b5b154b56186b985b996548654b154b5615461 5 6 (145088103791017) box8145_5_gram28 box8145_5_gram29
private theorem box8145_5_gram27_checked : box8145_5_gram27.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box8145_5_gram27_run box8145_5_gram27_left_eq box8145_5_gram27_right_eq box8145_5_gram28_checked box8145_5_gram29_checked

def box8145_5_gram25 : Tree 12 := .split 14 0x81b5b561b154b561a195b194b1649164965491545461a4b8b4655164 1 5 (18176751779098) box8145_5_gram26 box8145_5_gram27
private theorem box8145_5_gram25_checked : box8145_5_gram25.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box8145_5_gram25_run box8145_5_gram25_left_eq box8145_5_gram25_right_eq box8145_5_gram26_checked box8145_5_gram27_checked

def box8145_5_gram1 : Tree 12 := .split 0 0x0 5 6 (110964286740083) box8145_5_gram2 box8145_5_gram25
theorem box8145_5_gram1_checked : box8145_5_gram1.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram1_run box8145_5_gram1_left_eq box8145_5_gram1_right_eq box8145_5_gram2_checked box8145_5_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
