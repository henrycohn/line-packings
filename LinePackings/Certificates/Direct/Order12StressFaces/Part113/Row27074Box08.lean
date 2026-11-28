module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27074 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27074_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27074Pattern row27074Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27074_8_start : Option (Grid 12) := box27074_8_startRows.map Grid.ofRows
private theorem box27074_8_start_eq : (some (angleStart row27074Pattern row27074Cuts (206743370393976, 207112806300908))) = box27074_8_start := by decide +kernel

private def box27074_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_start.bind (run row27074Orientation.signs 7 0xa253321021505021a573a0439041))).map Grid.toRows)
private def box27074_8_gram0_run0 : Option (Grid 12) := box27074_8_gram0_run0Rows.map Grid.ofRows
private theorem box27074_8_gram0_run0_eq : (box27074_8_start.bind (run row27074Orientation.signs 7 0xa253321021505021a573a0439041)) = box27074_8_gram0_run0 := by decide +kernel

private theorem box27074_8_gram0_run : box27074_8_start.bind (run row27074Orientation.signs 7 0xa253321021505021a573a0439041) = box27074_8_gram0_run0 :=
  box27074_8_gram0_run0_eq

private def box27074_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram0_run0 0 0 4 7 (-114671920349500) false).map Grid.toRows)
private def box27074_8_gram0_left : Option (Grid 12) := box27074_8_gram0_leftRows.map Grid.ofRows
private theorem box27074_8_gram0_left_eq : splitChild? row27074Orientation.signs box27074_8_gram0_run0 0 0 4 7 (-114671920349500) false = box27074_8_gram0_left := by decide +kernel

private def box27074_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram0_run0 0 0 4 7 (-114671920349500) true).map Grid.toRows)
private def box27074_8_gram0_right : Option (Grid 12) := box27074_8_gram0_rightRows.map Grid.ofRows
private theorem box27074_8_gram0_right_eq : splitChild? row27074Orientation.signs box27074_8_gram0_run0 0 0 4 7 (-114671920349500) true = box27074_8_gram0_right := by decide +kernel

private theorem box27074_8_gram1_run : box27074_8_gram0_left.bind (run row27074Orientation.signs 0 0x0) = box27074_8_gram0_left :=
  run_from_zero row27074Orientation.signs 0 box27074_8_gram0_left

private def box27074_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram0_left 0 0 0 7 (113305408813951) false).map Grid.toRows)
private def box27074_8_gram1_left : Option (Grid 12) := box27074_8_gram1_leftRows.map Grid.ofRows
private theorem box27074_8_gram1_left_eq : splitChild? row27074Orientation.signs box27074_8_gram0_left 0 0 0 7 (113305408813951) false = box27074_8_gram1_left := by decide +kernel

private def box27074_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram0_left 0 0 0 7 (113305408813951) true).map Grid.toRows)
private def box27074_8_gram1_right : Option (Grid 12) := box27074_8_gram1_rightRows.map Grid.ofRows
private theorem box27074_8_gram1_right_eq : splitChild? row27074Orientation.signs box27074_8_gram0_left 0 0 0 7 (113305408813951) true = box27074_8_gram1_right := by decide +kernel

private theorem box27074_8_gram2_run : box27074_8_gram1_left.bind (run row27074Orientation.signs 0 0x0) = box27074_8_gram1_left :=
  run_from_zero row27074Orientation.signs 0 box27074_8_gram1_left

private def box27074_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram1_left 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box27074_8_gram2_left : Option (Grid 12) := box27074_8_gram2_leftRows.map Grid.ofRows
private theorem box27074_8_gram2_left_eq : splitChild? row27074Orientation.signs box27074_8_gram1_left 0 0 4 7 (-160892363325204) false = box27074_8_gram2_left := by decide +kernel

private def box27074_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram1_left 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box27074_8_gram2_right : Option (Grid 12) := box27074_8_gram2_rightRows.map Grid.ofRows
private theorem box27074_8_gram2_right_eq : splitChild? row27074Orientation.signs box27074_8_gram1_left 0 0 4 7 (-160892363325204) true = box27074_8_gram2_right := by decide +kernel

private def box27074_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340))).map Grid.toRows)
private def box27074_8_gram3_run0 : Option (Grid 12) := box27074_8_gram3_run0Rows.map Grid.ofRows
private theorem box27074_8_gram3_run0_eq : (box27074_8_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340)) = box27074_8_gram3_run0 := by decide +kernel

private theorem box27074_8_gram3_run : box27074_8_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340) = box27074_8_gram3_run0 :=
  box27074_8_gram3_run0_eq

def box27074_8_gram3 : Tree 12 := .close 4 0x732032a770437340
private theorem box27074_8_gram3_checked : box27074_8_gram3.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27074_8_gram3_run (by decide +kernel)

private theorem box27074_8_gram4_run : box27074_8_gram2_right.bind (run row27074Orientation.signs 0 0x0) = box27074_8_gram2_right :=
  run_from_zero row27074Orientation.signs 0 box27074_8_gram2_right

private def box27074_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram2_right 0 0 0 7 (67768221606021) false).map Grid.toRows)
private def box27074_8_gram4_left : Option (Grid 12) := box27074_8_gram4_leftRows.map Grid.ofRows
private theorem box27074_8_gram4_left_eq : splitChild? row27074Orientation.signs box27074_8_gram2_right 0 0 0 7 (67768221606021) false = box27074_8_gram4_left := by decide +kernel

private def box27074_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram2_right 0 0 0 7 (67768221606021) true).map Grid.toRows)
private def box27074_8_gram4_right : Option (Grid 12) := box27074_8_gram4_rightRows.map Grid.ofRows
private theorem box27074_8_gram4_right_eq : splitChild? row27074Orientation.signs box27074_8_gram2_right 0 0 0 7 (67768221606021) true = box27074_8_gram4_right := by decide +kernel

private def box27074_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram4_left.bind (run row27074Orientation.signs 10 0x321032402140423042a732a74231427032707340))).map Grid.toRows)
private def box27074_8_gram5_run0 : Option (Grid 12) := box27074_8_gram5_run0Rows.map Grid.ofRows
private theorem box27074_8_gram5_run0_eq : (box27074_8_gram4_left.bind (run row27074Orientation.signs 10 0x321032402140423042a732a74231427032707340)) = box27074_8_gram5_run0 := by decide +kernel

private theorem box27074_8_gram5_run : box27074_8_gram4_left.bind (run row27074Orientation.signs 10 0x321032402140423042a732a74231427032707340) = box27074_8_gram5_run0 :=
  box27074_8_gram5_run0_eq

def box27074_8_gram5 : Tree 12 := .close 10 0x321032402140423042a732a74231427032707340
private theorem box27074_8_gram5_checked : box27074_8_gram5.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27074_8_gram5_run (by decide +kernel)

private def box27074_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram4_right.bind (run row27074Orientation.signs 2 0xa074a072))).map Grid.toRows)
private def box27074_8_gram6_run0 : Option (Grid 12) := box27074_8_gram6_run0Rows.map Grid.ofRows
private theorem box27074_8_gram6_run0_eq : (box27074_8_gram4_right.bind (run row27074Orientation.signs 2 0xa074a072)) = box27074_8_gram6_run0 := by decide +kernel

private theorem box27074_8_gram6_run : box27074_8_gram4_right.bind (run row27074Orientation.signs 2 0xa074a072) = box27074_8_gram6_run0 :=
  box27074_8_gram6_run0_eq

def box27074_8_gram6 : Tree 12 := .close 2 0xa074a072
private theorem box27074_8_gram6_checked : box27074_8_gram6.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box27074_8_gram6_run (by decide +kernel)

def box27074_8_gram4 : Tree 12 := .split 0 0x0 0 7 (67768221606021) box27074_8_gram5 box27074_8_gram6
private theorem box27074_8_gram4_checked : box27074_8_gram4.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27074_8_gram4_run box27074_8_gram4_left_eq box27074_8_gram4_right_eq box27074_8_gram5_checked box27074_8_gram6_checked

def box27074_8_gram2 : Tree 12 := .split 0 0x0 4 7 (-160892363325204) box27074_8_gram3 box27074_8_gram4
private theorem box27074_8_gram2_checked : box27074_8_gram2.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27074_8_gram2_run box27074_8_gram2_left_eq box27074_8_gram2_right_eq box27074_8_gram3_checked box27074_8_gram4_checked

private def box27074_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram1_right.bind (run row27074Orientation.signs 1 0x9740))).map Grid.toRows)
private def box27074_8_gram7_run0 : Option (Grid 12) := box27074_8_gram7_run0Rows.map Grid.ofRows
private theorem box27074_8_gram7_run0_eq : (box27074_8_gram1_right.bind (run row27074Orientation.signs 1 0x9740)) = box27074_8_gram7_run0 := by decide +kernel

private theorem box27074_8_gram7_run : box27074_8_gram1_right.bind (run row27074Orientation.signs 1 0x9740) = box27074_8_gram7_run0 :=
  box27074_8_gram7_run0_eq

private def box27074_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram7_run0 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box27074_8_gram7_left : Option (Grid 12) := box27074_8_gram7_leftRows.map Grid.ofRows
private theorem box27074_8_gram7_left_eq : splitChild? row27074Orientation.signs box27074_8_gram7_run0 0 0 4 7 (-160892363325204) false = box27074_8_gram7_left := by decide +kernel

private def box27074_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram7_run0 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box27074_8_gram7_right : Option (Grid 12) := box27074_8_gram7_rightRows.map Grid.ofRows
private theorem box27074_8_gram7_right_eq : splitChild? row27074Orientation.signs box27074_8_gram7_run0 0 0 4 7 (-160892363325204) true = box27074_8_gram7_right := by decide +kernel

private def box27074_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4))).map Grid.toRows)
private def box27074_8_gram8_run0 : Option (Grid 12) := box27074_8_gram8_run0Rows.map Grid.ofRows
private theorem box27074_8_gram8_run0_eq : (box27074_8_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4)) = box27074_8_gram8_run0 := by decide +kernel

private theorem box27074_8_gram8_run : box27074_8_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4) = box27074_8_gram8_run0 :=
  box27074_8_gram8_run0_eq

def box27074_8_gram8 : Tree 12 := .close 3 0x732032a773a4
private theorem box27074_8_gram8_checked : box27074_8_gram8.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box27074_8_gram8_run (by decide +kernel)

private def box27074_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram7_right.bind (run row27074Orientation.signs 13 0x4231324021403210324142312140429797a4a98142a7a1747140))).map Grid.toRows)
private def box27074_8_gram9_run0 : Option (Grid 12) := box27074_8_gram9_run0Rows.map Grid.ofRows
private theorem box27074_8_gram9_run0_eq : (box27074_8_gram7_right.bind (run row27074Orientation.signs 13 0x4231324021403210324142312140429797a4a98142a7a1747140)) = box27074_8_gram9_run0 := by decide +kernel

private theorem box27074_8_gram9_run : box27074_8_gram7_right.bind (run row27074Orientation.signs 13 0x4231324021403210324142312140429797a4a98142a7a1747140) = box27074_8_gram9_run0 :=
  box27074_8_gram9_run0_eq

def box27074_8_gram9 : Tree 12 := .close 13 0x4231324021403210324142312140429797a4a98142a7a1747140
private theorem box27074_8_gram9_checked : box27074_8_gram9.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box27074_8_gram9_run (by decide +kernel)

def box27074_8_gram7 : Tree 12 := .split 1 0x9740 4 7 (-160892363325204) box27074_8_gram8 box27074_8_gram9
private theorem box27074_8_gram7_checked : box27074_8_gram7.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27074_8_gram7_run box27074_8_gram7_left_eq box27074_8_gram7_right_eq box27074_8_gram8_checked box27074_8_gram9_checked

def box27074_8_gram1 : Tree 12 := .split 0 0x0 0 7 (113305408813951) box27074_8_gram2 box27074_8_gram7
private theorem box27074_8_gram1_checked : box27074_8_gram1.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27074_8_gram1_run box27074_8_gram1_left_eq box27074_8_gram1_right_eq box27074_8_gram2_checked box27074_8_gram7_checked

private def box27074_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram0_right.bind (run row27074Orientation.signs 1 0x7041))).map Grid.toRows)
private def box27074_8_gram10_run0 : Option (Grid 12) := box27074_8_gram10_run0Rows.map Grid.ofRows
private theorem box27074_8_gram10_run0_eq : (box27074_8_gram0_right.bind (run row27074Orientation.signs 1 0x7041)) = box27074_8_gram10_run0 := by decide +kernel

private theorem box27074_8_gram10_run : box27074_8_gram0_right.bind (run row27074Orientation.signs 1 0x7041) = box27074_8_gram10_run0 :=
  box27074_8_gram10_run0_eq

private def box27074_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram10_run0 0 0 0 7 (108784367391895) false).map Grid.toRows)
private def box27074_8_gram10_left : Option (Grid 12) := box27074_8_gram10_leftRows.map Grid.ofRows
private theorem box27074_8_gram10_left_eq : splitChild? row27074Orientation.signs box27074_8_gram10_run0 0 0 0 7 (108784367391895) false = box27074_8_gram10_left := by decide +kernel

private def box27074_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram10_run0 0 0 0 7 (108784367391895) true).map Grid.toRows)
private def box27074_8_gram10_right : Option (Grid 12) := box27074_8_gram10_rightRows.map Grid.ofRows
private theorem box27074_8_gram10_right_eq : splitChild? row27074Orientation.signs box27074_8_gram10_run0 0 0 0 7 (108784367391895) true = box27074_8_gram10_right := by decide +kernel

private theorem box27074_8_gram11_run : box27074_8_gram10_left.bind (run row27074Orientation.signs 0 0x0) = box27074_8_gram10_left :=
  run_from_zero row27074Orientation.signs 0 box27074_8_gram10_left

private def box27074_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram10_left 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box27074_8_gram11_left : Option (Grid 12) := box27074_8_gram11_leftRows.map Grid.ofRows
private theorem box27074_8_gram11_left_eq : splitChild? row27074Orientation.signs box27074_8_gram10_left 0 0 4 7 (-68451477373796) false = box27074_8_gram11_left := by decide +kernel

private def box27074_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram10_left 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box27074_8_gram11_right : Option (Grid 12) := box27074_8_gram11_rightRows.map Grid.ofRows
private theorem box27074_8_gram11_right_eq : splitChild? row27074Orientation.signs box27074_8_gram10_left 0 0 4 7 (-68451477373796) true = box27074_8_gram11_right := by decide +kernel

private theorem box27074_8_gram12_run : box27074_8_gram11_left.bind (run row27074Orientation.signs 0 0x0) = box27074_8_gram11_left :=
  run_from_zero row27074Orientation.signs 0 box27074_8_gram11_left

private def box27074_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram11_left 0 0 0 7 (65507700894993) false).map Grid.toRows)
private def box27074_8_gram12_left : Option (Grid 12) := box27074_8_gram12_leftRows.map Grid.ofRows
private theorem box27074_8_gram12_left_eq : splitChild? row27074Orientation.signs box27074_8_gram11_left 0 0 0 7 (65507700894993) false = box27074_8_gram12_left := by decide +kernel

private def box27074_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram11_left 0 0 0 7 (65507700894993) true).map Grid.toRows)
private def box27074_8_gram12_right : Option (Grid 12) := box27074_8_gram12_rightRows.map Grid.ofRows
private theorem box27074_8_gram12_right_eq : splitChild? row27074Orientation.signs box27074_8_gram11_left 0 0 0 7 (65507700894993) true = box27074_8_gram12_right := by decide +kernel

private def box27074_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram12_left.bind (run row27074Orientation.signs 8 0x4230321032414231213042a742703270))).map Grid.toRows)
private def box27074_8_gram13_run0 : Option (Grid 12) := box27074_8_gram13_run0Rows.map Grid.ofRows
private theorem box27074_8_gram13_run0_eq : (box27074_8_gram12_left.bind (run row27074Orientation.signs 8 0x4230321032414231213042a742703270)) = box27074_8_gram13_run0 := by decide +kernel

private theorem box27074_8_gram13_run : box27074_8_gram12_left.bind (run row27074Orientation.signs 8 0x4230321032414231213042a742703270) = box27074_8_gram13_run0 :=
  box27074_8_gram13_run0_eq

def box27074_8_gram13 : Tree 12 := .close 8 0x4230321032414231213042a742703270
private theorem box27074_8_gram13_checked : box27074_8_gram13.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box27074_8_gram13_run (by decide +kernel)

private def box27074_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram12_right.bind (run row27074Orientation.signs 3 0x40a770a4a072))).map Grid.toRows)
private def box27074_8_gram14_run0 : Option (Grid 12) := box27074_8_gram14_run0Rows.map Grid.ofRows
private theorem box27074_8_gram14_run0_eq : (box27074_8_gram12_right.bind (run row27074Orientation.signs 3 0x40a770a4a072)) = box27074_8_gram14_run0 := by decide +kernel

private theorem box27074_8_gram14_run : box27074_8_gram12_right.bind (run row27074Orientation.signs 3 0x40a770a4a072) = box27074_8_gram14_run0 :=
  box27074_8_gram14_run0_eq

def box27074_8_gram14 : Tree 12 := .close 3 0x40a770a4a072
private theorem box27074_8_gram14_checked : box27074_8_gram14.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box27074_8_gram14_run (by decide +kernel)

def box27074_8_gram12 : Tree 12 := .split 0 0x0 0 7 (65507700894993) box27074_8_gram13 box27074_8_gram14
private theorem box27074_8_gram12_checked : box27074_8_gram12.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box27074_8_gram12_run box27074_8_gram12_left_eq box27074_8_gram12_right_eq box27074_8_gram13_checked box27074_8_gram14_checked

private theorem box27074_8_gram15_run : box27074_8_gram11_right.bind (run row27074Orientation.signs 0 0x0) = box27074_8_gram11_right :=
  run_from_zero row27074Orientation.signs 0 box27074_8_gram11_right

private def box27074_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram11_right 0 0 0 7 (65507700894993) false).map Grid.toRows)
private def box27074_8_gram15_left : Option (Grid 12) := box27074_8_gram15_leftRows.map Grid.ofRows
private theorem box27074_8_gram15_left_eq : splitChild? row27074Orientation.signs box27074_8_gram11_right 0 0 0 7 (65507700894993) false = box27074_8_gram15_left := by decide +kernel

private def box27074_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram11_right 0 0 0 7 (65507700894993) true).map Grid.toRows)
private def box27074_8_gram15_right : Option (Grid 12) := box27074_8_gram15_rightRows.map Grid.ofRows
private theorem box27074_8_gram15_right_eq : splitChild? row27074Orientation.signs box27074_8_gram11_right 0 0 0 7 (65507700894993) true = box27074_8_gram15_right := by decide +kernel

private def box27074_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram15_left.bind (run row27074Orientation.signs 8 0x72a3a273a37273203210213032707340))).map Grid.toRows)
private def box27074_8_gram16_run0 : Option (Grid 12) := box27074_8_gram16_run0Rows.map Grid.ofRows
private theorem box27074_8_gram16_run0_eq : (box27074_8_gram15_left.bind (run row27074Orientation.signs 8 0x72a3a273a37273203210213032707340)) = box27074_8_gram16_run0 := by decide +kernel

private theorem box27074_8_gram16_run : box27074_8_gram15_left.bind (run row27074Orientation.signs 8 0x72a3a273a37273203210213032707340) = box27074_8_gram16_run0 :=
  box27074_8_gram16_run0_eq

def box27074_8_gram16 : Tree 12 := .close 8 0x72a3a273a37273203210213032707340
private theorem box27074_8_gram16_checked : box27074_8_gram16.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box27074_8_gram16_run (by decide +kernel)

private def box27074_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram15_right.bind (run row27074Orientation.signs 9 0x321080a3a0722130a253a530a07232707340))).map Grid.toRows)
private def box27074_8_gram17_run0 : Option (Grid 12) := box27074_8_gram17_run0Rows.map Grid.ofRows
private theorem box27074_8_gram17_run0_eq : (box27074_8_gram15_right.bind (run row27074Orientation.signs 9 0x321080a3a0722130a253a530a07232707340)) = box27074_8_gram17_run0 := by decide +kernel

private theorem box27074_8_gram17_run : box27074_8_gram15_right.bind (run row27074Orientation.signs 9 0x321080a3a0722130a253a530a07232707340) = box27074_8_gram17_run0 :=
  box27074_8_gram17_run0_eq

private def box27074_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram17_run0 0 0 4 7 (-45341255885944) false).map Grid.toRows)
private def box27074_8_gram17_left : Option (Grid 12) := box27074_8_gram17_leftRows.map Grid.ofRows
private theorem box27074_8_gram17_left_eq : splitChild? row27074Orientation.signs box27074_8_gram17_run0 0 0 4 7 (-45341255885944) false = box27074_8_gram17_left := by decide +kernel

private def box27074_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram17_run0 0 0 4 7 (-45341255885944) true).map Grid.toRows)
private def box27074_8_gram17_right : Option (Grid 12) := box27074_8_gram17_rightRows.map Grid.ofRows
private theorem box27074_8_gram17_right_eq : splitChild? row27074Orientation.signs box27074_8_gram17_run0 0 0 4 7 (-45341255885944) true = box27074_8_gram17_right := by decide +kernel

private def box27074_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram17_left.bind (run row27074Orientation.signs 2 0x40a770a4))).map Grid.toRows)
private def box27074_8_gram18_run0 : Option (Grid 12) := box27074_8_gram18_run0Rows.map Grid.ofRows
private theorem box27074_8_gram18_run0_eq : (box27074_8_gram17_left.bind (run row27074Orientation.signs 2 0x40a770a4)) = box27074_8_gram18_run0 := by decide +kernel

private theorem box27074_8_gram18_run : box27074_8_gram17_left.bind (run row27074Orientation.signs 2 0x40a770a4) = box27074_8_gram18_run0 :=
  box27074_8_gram18_run0_eq

def box27074_8_gram18 : Tree 12 := .close 2 0x40a770a4
private theorem box27074_8_gram18_checked : box27074_8_gram18.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box27074_8_gram18_run (by decide +kernel)

private def box27074_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram17_right.bind (run row27074Orientation.signs 32 0x429692749781423121307120321064a992a69174a2539843a9629742714281329781928182714231982193215321a5409340823021307120321092a691749074a253a072a962714290427042813297819281827150414231982154215321a5408230423021307120321097b892a6a974a2539742928150419821542153215021a540823042302130541032103240214050414231972154212140321092a6a253423150212140a5303210423150212140321081434231847021403210804342318470214042303210804342318470213042a797a4b75380438470327073407140))).map Grid.toRows)
private def box27074_8_gram19_run0 : Option (Grid 12) := box27074_8_gram19_run0Rows.map Grid.ofRows
private theorem box27074_8_gram19_run0_eq : (box27074_8_gram17_right.bind (run row27074Orientation.signs 32 0x429692749781423121307120321064a992a69174a2539843a9629742714281329781928182714231982193215321a5409340823021307120321092a691749074a253a072a962714290427042813297819281827150414231982154215321a5408230423021307120321097b892a6a974a2539742928150419821542153215021a540823042302130541032103240214050414231972154212140321092a6a253423150212140a5303210423150212140321081434231847021403210804342318470214042303210804342318470213042a797a4b75380438470327073407140)) = box27074_8_gram19_run0 := by decide +kernel

private def box27074_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram19_run0.bind (run row27074Orientation.signs 32 0x429692749781423121307120321064a992a69174a2539843a9629742714281329781928182714231982193215321a5409340823021307120321092a691749074a253a072a962714290427042813297819281827150414231982154215321a5408230423021307120321097b892a6a974a2539742928150419821542153215021a540823042302130541032103240214050414231972154212140321092a6a253))).map Grid.toRows)
private def box27074_8_gram19_run32 : Option (Grid 12) := box27074_8_gram19_run32Rows.map Grid.ofRows
private theorem box27074_8_gram19_run32_eq : (box27074_8_gram19_run0.bind (run row27074Orientation.signs 32 0x429692749781423121307120321064a992a69174a2539843a9629742714281329781928182714231982193215321a5409340823021307120321092a691749074a253a072a962714290427042813297819281827150414231982154215321a5408230423021307120321097b892a6a974a2539742928150419821542153215021a540823042302130541032103240214050414231972154212140321092a6a253)) = box27074_8_gram19_run32 := by decide +kernel

private def box27074_8_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram19_run32.bind (run row27074Orientation.signs 32 0x429692749781423121307120321064a992a69174a2539843a9629742714281329781928182714231982193215321a5409340823021307120321092a691749074a253a072a962714290427042813297819281827150414231982154215321a540))).map Grid.toRows)
private def box27074_8_gram19_run64 : Option (Grid 12) := box27074_8_gram19_run64Rows.map Grid.ofRows
private theorem box27074_8_gram19_run64_eq : (box27074_8_gram19_run32.bind (run row27074Orientation.signs 32 0x429692749781423121307120321064a992a69174a2539843a9629742714281329781928182714231982193215321a5409340823021307120321092a691749074a253a072a962714290427042813297819281827150414231982154215321a540)) = box27074_8_gram19_run64 := by decide +kernel

private def box27074_8_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram19_run64.bind (run row27074Orientation.signs 16 0x429692749781423121307120321064a992a69174a2539843a962974271428132))).map Grid.toRows)
private def box27074_8_gram19_run96 : Option (Grid 12) := box27074_8_gram19_run96Rows.map Grid.ofRows
private theorem box27074_8_gram19_run96_eq : (box27074_8_gram19_run64.bind (run row27074Orientation.signs 16 0x429692749781423121307120321064a992a69174a2539843a962974271428132)) = box27074_8_gram19_run96 := by decide +kernel

private theorem box27074_8_gram19_run : box27074_8_gram17_right.bind (run row27074Orientation.signs 112 0x429692749781423121307120321064a992a69174a2539843a9629742714281329781928182714231982193215321a5409340823021307120321092a691749074a253a072a962714290427042813297819281827150414231982154215321a5408230423021307120321097b892a6a974a2539742928150419821542153215021a540823042302130541032103240214050414231972154212140321092a6a253423150212140a5303210423150212140321081434231847021403210804342318470214042303210804342318470213042a797a4b75380438470327073407140) = box27074_8_gram19_run96 :=
  run_from_eq row27074Orientation.signs 32 80 0x429692749781423121307120321064a992a69174a2539843a9629742714281329781928182714231982193215321a5409340823021307120321092a691749074a253a072a962714290427042813297819281827150414231982154215321a5408230423021307120321097b892a6a974a2539742928150419821542153215021a540823042302130541032103240214050414231972154212140321092a6a253423150212140a5303210423150212140321081434231847021403210804342318470214042303210804342318470213042a797a4b75380438470327073407140 box27074_8_gram19_run0_eq (run_from_eq row27074Orientation.signs 32 48 0x429692749781423121307120321064a992a69174a2539843a9629742714281329781928182714231982193215321a5409340823021307120321092a691749074a253a072a962714290427042813297819281827150414231982154215321a5408230423021307120321097b892a6a974a2539742928150419821542153215021a540823042302130541032103240214050414231972154212140321092a6a253 box27074_8_gram19_run32_eq (run_from_eq row27074Orientation.signs 32 16 0x429692749781423121307120321064a992a69174a2539843a9629742714281329781928182714231982193215321a5409340823021307120321092a691749074a253a072a962714290427042813297819281827150414231982154215321a540 box27074_8_gram19_run64_eq (box27074_8_gram19_run96_eq)))

def box27074_8_gram19 : Tree 12 := .close 112 0x429692749781423121307120321064a992a69174a2539843a9629742714281329781928182714231982193215321a5409340823021307120321092a691749074a253a072a962714290427042813297819281827150414231982154215321a5408230423021307120321097b892a6a974a2539742928150419821542153215021a540823042302130541032103240214050414231972154212140321092a6a253423150212140a5303210423150212140321081434231847021403210804342318470214042303210804342318470213042a797a4b75380438470327073407140
private theorem box27074_8_gram19_checked : box27074_8_gram19.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box27074_8_gram19_run (by decide +kernel)

def box27074_8_gram17 : Tree 12 := .split 9 0x321080a3a0722130a253a530a07232707340 4 7 (-45341255885944) box27074_8_gram18 box27074_8_gram19
private theorem box27074_8_gram17_checked : box27074_8_gram17.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box27074_8_gram17_run box27074_8_gram17_left_eq box27074_8_gram17_right_eq box27074_8_gram18_checked box27074_8_gram19_checked

def box27074_8_gram15 : Tree 12 := .split 0 0x0 0 7 (65507700894993) box27074_8_gram16 box27074_8_gram17
private theorem box27074_8_gram15_checked : box27074_8_gram15.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box27074_8_gram15_run box27074_8_gram15_left_eq box27074_8_gram15_right_eq box27074_8_gram16_checked box27074_8_gram17_checked

def box27074_8_gram11 : Tree 12 := .split 0 0x0 4 7 (-68451477373796) box27074_8_gram12 box27074_8_gram15
private theorem box27074_8_gram11_checked : box27074_8_gram11.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box27074_8_gram11_run box27074_8_gram11_left_eq box27074_8_gram11_right_eq box27074_8_gram12_checked box27074_8_gram15_checked

private theorem box27074_8_gram20_run : box27074_8_gram10_right.bind (run row27074Orientation.signs 0 0x0) = box27074_8_gram10_right :=
  run_from_zero row27074Orientation.signs 0 box27074_8_gram10_right

private def box27074_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram10_right 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box27074_8_gram20_left : Option (Grid 12) := box27074_8_gram20_leftRows.map Grid.ofRows
private theorem box27074_8_gram20_left_eq : splitChild? row27074Orientation.signs box27074_8_gram10_right 0 0 4 7 (-68451477373796) false = box27074_8_gram20_left := by decide +kernel

private def box27074_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram10_right 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box27074_8_gram20_right : Option (Grid 12) := box27074_8_gram20_rightRows.map Grid.ofRows
private theorem box27074_8_gram20_right_eq : splitChild? row27074Orientation.signs box27074_8_gram10_right 0 0 4 7 (-68451477373796) true = box27074_8_gram20_right := by decide +kernel

private def box27074_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram20_left.bind (run row27074Orientation.signs 20 0xa17474a1a1407140a13070a4a174a072a0417140a13070a4a174a0317140a130a174a07270417140))).map Grid.toRows)
private def box27074_8_gram21_run0 : Option (Grid 12) := box27074_8_gram21_run0Rows.map Grid.ofRows
private theorem box27074_8_gram21_run0_eq : (box27074_8_gram20_left.bind (run row27074Orientation.signs 20 0xa17474a1a1407140a13070a4a174a072a0417140a13070a4a174a0317140a130a174a07270417140)) = box27074_8_gram21_run0 := by decide +kernel

private theorem box27074_8_gram21_run : box27074_8_gram20_left.bind (run row27074Orientation.signs 20 0xa17474a1a1407140a13070a4a174a072a0417140a13070a4a174a0317140a130a174a07270417140) = box27074_8_gram21_run0 :=
  box27074_8_gram21_run0_eq

def box27074_8_gram21 : Tree 12 := .close 20 0xa17474a1a1407140a13070a4a174a072a0417140a13070a4a174a0317140a130a174a07270417140
private theorem box27074_8_gram21_checked : box27074_8_gram21.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box27074_8_gram21_run (by decide +kernel)

private def box27074_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram20_right.bind (run row27074Orientation.signs 11 0x4283a25384a0a130827080a3a573a072734170417140))).map Grid.toRows)
private def box27074_8_gram22_run0 : Option (Grid 12) := box27074_8_gram22_run0Rows.map Grid.ofRows
private theorem box27074_8_gram22_run0_eq : (box27074_8_gram20_right.bind (run row27074Orientation.signs 11 0x4283a25384a0a130827080a3a573a072734170417140)) = box27074_8_gram22_run0 := by decide +kernel

private theorem box27074_8_gram22_run : box27074_8_gram20_right.bind (run row27074Orientation.signs 11 0x4283a25384a0a130827080a3a573a072734170417140) = box27074_8_gram22_run0 :=
  box27074_8_gram22_run0_eq

private def box27074_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram22_run0 0 0 0 7 (137079556898925) false).map Grid.toRows)
private def box27074_8_gram22_left : Option (Grid 12) := box27074_8_gram22_leftRows.map Grid.ofRows
private theorem box27074_8_gram22_left_eq : splitChild? row27074Orientation.signs box27074_8_gram22_run0 0 0 0 7 (137079556898925) false = box27074_8_gram22_left := by decide +kernel

private def box27074_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram22_run0 0 0 0 7 (137079556898925) true).map Grid.toRows)
private def box27074_8_gram22_right : Option (Grid 12) := box27074_8_gram22_rightRows.map Grid.ofRows
private theorem box27074_8_gram22_right_eq : splitChild? row27074Orientation.signs box27074_8_gram22_run0 0 0 0 7 (137079556898925) true = box27074_8_gram22_right := by decide +kernel

private def box27074_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram22_left.bind (run row27074Orientation.signs 31 0x92a681438043928184a0a270827097b88043a041982184a02180847092a6a2708270a140a041a17480a3b753a253a0729751423121808270327073407140))).map Grid.toRows)
private def box27074_8_gram23_run0 : Option (Grid 12) := box27074_8_gram23_run0Rows.map Grid.ofRows
private theorem box27074_8_gram23_run0_eq : (box27074_8_gram22_left.bind (run row27074Orientation.signs 31 0x92a681438043928184a0a270827097b88043a041982184a02180847092a6a2708270a140a041a17480a3b753a253a0729751423121808270327073407140)) = box27074_8_gram23_run0 := by decide +kernel

private theorem box27074_8_gram23_run : box27074_8_gram22_left.bind (run row27074Orientation.signs 31 0x92a681438043928184a0a270827097b88043a041982184a02180847092a6a2708270a140a041a17480a3b753a253a0729751423121808270327073407140) = box27074_8_gram23_run0 :=
  box27074_8_gram23_run0_eq

private def box27074_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram23_run0 0 0 4 7 (-45058956091371) false).map Grid.toRows)
private def box27074_8_gram23_left : Option (Grid 12) := box27074_8_gram23_leftRows.map Grid.ofRows
private theorem box27074_8_gram23_left_eq : splitChild? row27074Orientation.signs box27074_8_gram23_run0 0 0 4 7 (-45058956091371) false = box27074_8_gram23_left := by decide +kernel

private def box27074_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_8_gram23_run0 0 0 4 7 (-45058956091371) true).map Grid.toRows)
private def box27074_8_gram23_right : Option (Grid 12) := box27074_8_gram23_rightRows.map Grid.ofRows
private theorem box27074_8_gram23_right_eq : splitChild? row27074Orientation.signs box27074_8_gram23_run0 0 0 4 7 (-45058956091371) true = box27074_8_gram23_right := by decide +kernel

private def box27074_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram23_left.bind (run row27074Orientation.signs 1 0xa174))).map Grid.toRows)
private def box27074_8_gram24_run0 : Option (Grid 12) := box27074_8_gram24_run0Rows.map Grid.ofRows
private theorem box27074_8_gram24_run0_eq : (box27074_8_gram23_left.bind (run row27074Orientation.signs 1 0xa174)) = box27074_8_gram24_run0 := by decide +kernel

private theorem box27074_8_gram24_run : box27074_8_gram23_left.bind (run row27074Orientation.signs 1 0xa174) = box27074_8_gram24_run0 :=
  box27074_8_gram24_run0_eq

def box27074_8_gram24 : Tree 12 := .close 1 0xa174
private theorem box27074_8_gram24_checked : box27074_8_gram24.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box27074_8_gram24_run (by decide +kernel)

private def box27074_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram23_right.bind (run row27074Orientation.signs 16 0x42a7a29692818271a940214042a7917490749781982197212180827042707140))).map Grid.toRows)
private def box27074_8_gram25_run0 : Option (Grid 12) := box27074_8_gram25_run0Rows.map Grid.ofRows
private theorem box27074_8_gram25_run0_eq : (box27074_8_gram23_right.bind (run row27074Orientation.signs 16 0x42a7a29692818271a940214042a7917490749781982197212180827042707140)) = box27074_8_gram25_run0 := by decide +kernel

private theorem box27074_8_gram25_run : box27074_8_gram23_right.bind (run row27074Orientation.signs 16 0x42a7a29692818271a940214042a7917490749781982197212180827042707140) = box27074_8_gram25_run0 :=
  box27074_8_gram25_run0_eq

def box27074_8_gram25 : Tree 12 := .close 16 0x42a7a29692818271a940214042a7917490749781982197212180827042707140
private theorem box27074_8_gram25_checked : box27074_8_gram25.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box27074_8_gram25_run (by decide +kernel)

def box27074_8_gram23 : Tree 12 := .split 31 0x92a681438043928184a0a270827097b88043a041982184a02180847092a6a2708270a140a041a17480a3b753a253a0729751423121808270327073407140 4 7 (-45058956091371) box27074_8_gram24 box27074_8_gram25
private theorem box27074_8_gram23_checked : box27074_8_gram23.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box27074_8_gram23_run box27074_8_gram23_left_eq box27074_8_gram23_right_eq box27074_8_gram24_checked box27074_8_gram25_checked

private def box27074_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_8_gram22_right.bind (run row27074Orientation.signs 13 0x1075504154a0a530508750a3a053a07285715471807150717140))).map Grid.toRows)
private def box27074_8_gram26_run0 : Option (Grid 12) := box27074_8_gram26_run0Rows.map Grid.ofRows
private theorem box27074_8_gram26_run0_eq : (box27074_8_gram22_right.bind (run row27074Orientation.signs 13 0x1075504154a0a530508750a3a053a07285715471807150717140)) = box27074_8_gram26_run0 := by decide +kernel

private theorem box27074_8_gram26_run : box27074_8_gram22_right.bind (run row27074Orientation.signs 13 0x1075504154a0a530508750a3a053a07285715471807150717140) = box27074_8_gram26_run0 :=
  box27074_8_gram26_run0_eq

def box27074_8_gram26 : Tree 12 := .close 13 0x1075504154a0a530508750a3a053a07285715471807150717140
private theorem box27074_8_gram26_checked : box27074_8_gram26.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box27074_8_gram26_run (by decide +kernel)

def box27074_8_gram22 : Tree 12 := .split 11 0x4283a25384a0a130827080a3a573a072734170417140 0 7 (137079556898925) box27074_8_gram23 box27074_8_gram26
private theorem box27074_8_gram22_checked : box27074_8_gram22.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box27074_8_gram22_run box27074_8_gram22_left_eq box27074_8_gram22_right_eq box27074_8_gram23_checked box27074_8_gram26_checked

def box27074_8_gram20 : Tree 12 := .split 0 0x0 4 7 (-68451477373796) box27074_8_gram21 box27074_8_gram22
private theorem box27074_8_gram20_checked : box27074_8_gram20.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box27074_8_gram20_run box27074_8_gram20_left_eq box27074_8_gram20_right_eq box27074_8_gram21_checked box27074_8_gram22_checked

def box27074_8_gram10 : Tree 12 := .split 1 0x7041 0 7 (108784367391895) box27074_8_gram11 box27074_8_gram20
private theorem box27074_8_gram10_checked : box27074_8_gram10.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27074_8_gram10_run box27074_8_gram10_left_eq box27074_8_gram10_right_eq box27074_8_gram11_checked box27074_8_gram20_checked

def box27074_8_gram0 : Tree 12 := .split 7 0xa253321021505021a573a0439041 4 7 (-114671920349500) box27074_8_gram1 box27074_8_gram10
private theorem box27074_8_gram0_checked : box27074_8_gram0.checkToFrom row27074Orientation.signs (fun _ => false) box27074_8_start = true :=
  Tree.checkToFrom_split_eq box27074_8_gram0_run box27074_8_gram0_left_eq box27074_8_gram0_right_eq box27074_8_gram1_checked box27074_8_gram10_checked

def box27074_8 : CoherenceTree 12 := .box box27074_8_gram0

theorem box27074_8_checked : box27074_8.withAngles row27074Pattern row27074Orientation.signs row27074Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27074Pattern) (s := row27074Orientation.signs) (cuts := row27074Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27074_8_gram0)
    box27074_8_start_eq box27074_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
