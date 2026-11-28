module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27033 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27033_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27033Pattern row27033Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27033_15_start : Option (Grid 12) := box27033_15_startRows.map Grid.ofRows
private theorem box27033_15_start_eq : (some (angleStart row27033Pattern row27033Cuts (209329421742506, 209698857649439))) = box27033_15_start := by decide +kernel

private def box27033_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_start.bind (run row27033Orientation.signs 13 0x504121303210b194915454912130321092b774957195915476b2))).map Grid.toRows)
private def box27033_15_gram0_run0 : Option (Grid 12) := box27033_15_gram0_run0Rows.map Grid.ofRows
private theorem box27033_15_gram0_run0_eq : (box27033_15_start.bind (run row27033Orientation.signs 13 0x504121303210b194915454912130321092b774957195915476b2)) = box27033_15_gram0_run0 := by decide +kernel

private theorem box27033_15_gram0_run : box27033_15_start.bind (run row27033Orientation.signs 13 0x504121303210b194915454912130321092b774957195915476b2) = box27033_15_gram0_run0 :=
  box27033_15_gram0_run0_eq

private def box27033_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram0_run0 0 0 0 7 (119787614801520) false).map Grid.toRows)
private def box27033_15_gram0_left : Option (Grid 12) := box27033_15_gram0_leftRows.map Grid.ofRows
private theorem box27033_15_gram0_left_eq : splitChild? row27033Orientation.signs box27033_15_gram0_run0 0 0 0 7 (119787614801520) false = box27033_15_gram0_left := by decide +kernel

private def box27033_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram0_run0 0 0 0 7 (119787614801520) true).map Grid.toRows)
private def box27033_15_gram0_right : Option (Grid 12) := box27033_15_gram0_rightRows.map Grid.ofRows
private theorem box27033_15_gram0_right_eq : splitChild? row27033Orientation.signs box27033_15_gram0_run0 0 0 0 7 (119787614801520) true = box27033_15_gram0_right := by decide +kernel

private theorem box27033_15_gram1_run : box27033_15_gram0_left.bind (run row27033Orientation.signs 0 0x0) = box27033_15_gram0_left :=
  run_from_zero row27033Orientation.signs 0 box27033_15_gram0_left

private def box27033_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram0_left 0 0 4 7 (-130279726401372) false).map Grid.toRows)
private def box27033_15_gram1_left : Option (Grid 12) := box27033_15_gram1_leftRows.map Grid.ofRows
private theorem box27033_15_gram1_left_eq : splitChild? row27033Orientation.signs box27033_15_gram0_left 0 0 4 7 (-130279726401372) false = box27033_15_gram1_left := by decide +kernel

private def box27033_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram0_left 0 0 4 7 (-130279726401372) true).map Grid.toRows)
private def box27033_15_gram1_right : Option (Grid 12) := box27033_15_gram1_rightRows.map Grid.ofRows
private theorem box27033_15_gram1_right_eq : splitChild? row27033Orientation.signs box27033_15_gram0_left 0 0 4 7 (-130279726401372) true = box27033_15_gram1_right := by decide +kernel

private theorem box27033_15_gram2_run : box27033_15_gram1_left.bind (run row27033Orientation.signs 0 0x0) = box27033_15_gram1_left :=
  run_from_zero row27033Orientation.signs 0 box27033_15_gram1_left

private def box27033_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram1_left 0 0 0 7 (74831993377561) false).map Grid.toRows)
private def box27033_15_gram2_left : Option (Grid 12) := box27033_15_gram2_leftRows.map Grid.ofRows
private theorem box27033_15_gram2_left_eq : splitChild? row27033Orientation.signs box27033_15_gram1_left 0 0 0 7 (74831993377561) false = box27033_15_gram2_left := by decide +kernel

private def box27033_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram1_left 0 0 0 7 (74831993377561) true).map Grid.toRows)
private def box27033_15_gram2_right : Option (Grid 12) := box27033_15_gram2_rightRows.map Grid.ofRows
private theorem box27033_15_gram2_right_eq : splitChild? row27033Orientation.signs box27033_15_gram1_left 0 0 0 7 (74831993377561) true = box27033_15_gram2_right := by decide +kernel

private theorem box27033_15_gram3_run : box27033_15_gram2_left.bind (run row27033Orientation.signs 0 0x0) = box27033_15_gram2_left :=
  run_from_zero row27033Orientation.signs 0 box27033_15_gram2_left

private def box27033_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram2_left 0 0 4 7 (-169989292025406) false).map Grid.toRows)
private def box27033_15_gram3_left : Option (Grid 12) := box27033_15_gram3_leftRows.map Grid.ofRows
private theorem box27033_15_gram3_left_eq : splitChild? row27033Orientation.signs box27033_15_gram2_left 0 0 4 7 (-169989292025406) false = box27033_15_gram3_left := by decide +kernel

private def box27033_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram2_left 0 0 4 7 (-169989292025406) true).map Grid.toRows)
private def box27033_15_gram3_right : Option (Grid 12) := box27033_15_gram3_rightRows.map Grid.ofRows
private theorem box27033_15_gram3_right_eq : splitChild? row27033Orientation.signs box27033_15_gram2_left 0 0 4 7 (-169989292025406) true = box27033_15_gram3_right := by decide +kernel

private def box27033_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram3_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_15_gram4_run0 : Option (Grid 12) := box27033_15_gram4_run0Rows.map Grid.ofRows
private theorem box27033_15_gram4_run0_eq : (box27033_15_gram3_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_15_gram4_run0 := by decide +kernel

private theorem box27033_15_gram4_run : box27033_15_gram3_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_15_gram4_run0 :=
  box27033_15_gram4_run0_eq

private def box27033_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram4_run0 0 0 0 7 (52354182665581) false).map Grid.toRows)
private def box27033_15_gram4_left : Option (Grid 12) := box27033_15_gram4_leftRows.map Grid.ofRows
private theorem box27033_15_gram4_left_eq : splitChild? row27033Orientation.signs box27033_15_gram4_run0 0 0 0 7 (52354182665581) false = box27033_15_gram4_left := by decide +kernel

private def box27033_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram4_run0 0 0 0 7 (52354182665581) true).map Grid.toRows)
private def box27033_15_gram4_right : Option (Grid 12) := box27033_15_gram4_rightRows.map Grid.ofRows
private theorem box27033_15_gram4_right_eq : splitChild? row27033Orientation.signs box27033_15_gram4_run0 0 0 0 7 (52354182665581) true = box27033_15_gram4_right := by decide +kernel

private def box27033_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram4_left.bind (run row27033Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27033_15_gram5_run0 : Option (Grid 12) := box27033_15_gram5_run0Rows.map Grid.ofRows
private theorem box27033_15_gram5_run0_eq : (box27033_15_gram4_left.bind (run row27033Orientation.signs 1 0x9072)) = box27033_15_gram5_run0 := by decide +kernel

private theorem box27033_15_gram5_run : box27033_15_gram4_left.bind (run row27033Orientation.signs 1 0x9072) = box27033_15_gram5_run0 :=
  box27033_15_gram5_run0_eq

private def box27033_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram5_run0 0 0 4 7 (-189844074837423) false).map Grid.toRows)
private def box27033_15_gram5_left : Option (Grid 12) := box27033_15_gram5_leftRows.map Grid.ofRows
private theorem box27033_15_gram5_left_eq : splitChild? row27033Orientation.signs box27033_15_gram5_run0 0 0 4 7 (-189844074837423) false = box27033_15_gram5_left := by decide +kernel

private def box27033_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram5_run0 0 0 4 7 (-189844074837423) true).map Grid.toRows)
private def box27033_15_gram5_right : Option (Grid 12) := box27033_15_gram5_rightRows.map Grid.ofRows
private theorem box27033_15_gram5_right_eq : splitChild? row27033Orientation.signs box27033_15_gram5_run0 0 0 4 7 (-189844074837423) true = box27033_15_gram5_right := by decide +kernel

private def box27033_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram5_left.bind (run row27033Orientation.signs 6 0x974090749041917471947140))).map Grid.toRows)
private def box27033_15_gram6_run0 : Option (Grid 12) := box27033_15_gram6_run0Rows.map Grid.ofRows
private theorem box27033_15_gram6_run0_eq : (box27033_15_gram5_left.bind (run row27033Orientation.signs 6 0x974090749041917471947140)) = box27033_15_gram6_run0 := by decide +kernel

private theorem box27033_15_gram6_run : box27033_15_gram5_left.bind (run row27033Orientation.signs 6 0x974090749041917471947140) = box27033_15_gram6_run0 :=
  box27033_15_gram6_run0_eq

def box27033_15_gram6 : Tree 12 := .close 6 0x974090749041917471947140
private theorem box27033_15_gram6_checked : box27033_15_gram6.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box27033_15_gram6_run (by decide +kernel)

private def box27033_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram5_right.bind (run row27033Orientation.signs 5 0x70949074904191747140))).map Grid.toRows)
private def box27033_15_gram7_run0 : Option (Grid 12) := box27033_15_gram7_run0Rows.map Grid.ofRows
private theorem box27033_15_gram7_run0_eq : (box27033_15_gram5_right.bind (run row27033Orientation.signs 5 0x70949074904191747140)) = box27033_15_gram7_run0 := by decide +kernel

private theorem box27033_15_gram7_run : box27033_15_gram5_right.bind (run row27033Orientation.signs 5 0x70949074904191747140) = box27033_15_gram7_run0 :=
  box27033_15_gram7_run0_eq

def box27033_15_gram7 : Tree 12 := .close 5 0x70949074904191747140
private theorem box27033_15_gram7_checked : box27033_15_gram7.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box27033_15_gram7_run (by decide +kernel)

def box27033_15_gram5 : Tree 12 := .split 1 0x9072 4 7 (-189844074837423) box27033_15_gram6 box27033_15_gram7
private theorem box27033_15_gram5_checked : box27033_15_gram5.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box27033_15_gram5_run box27033_15_gram5_left_eq box27033_15_gram5_right_eq box27033_15_gram6_checked box27033_15_gram7_checked

private def box27033_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram4_right.bind (run row27033Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27033_15_gram8_run0 : Option (Grid 12) := box27033_15_gram8_run0Rows.map Grid.ofRows
private theorem box27033_15_gram8_run0_eq : (box27033_15_gram4_right.bind (run row27033Orientation.signs 1 0x9072)) = box27033_15_gram8_run0 := by decide +kernel

private theorem box27033_15_gram8_run : box27033_15_gram4_right.bind (run row27033Orientation.signs 1 0x9072) = box27033_15_gram8_run0 :=
  box27033_15_gram8_run0_eq

private def box27033_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram8_run0 0 0 4 7 (-189844074837423) false).map Grid.toRows)
private def box27033_15_gram8_left : Option (Grid 12) := box27033_15_gram8_leftRows.map Grid.ofRows
private theorem box27033_15_gram8_left_eq : splitChild? row27033Orientation.signs box27033_15_gram8_run0 0 0 4 7 (-189844074837423) false = box27033_15_gram8_left := by decide +kernel

private def box27033_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram8_run0 0 0 4 7 (-189844074837423) true).map Grid.toRows)
private def box27033_15_gram8_right : Option (Grid 12) := box27033_15_gram8_rightRows.map Grid.ofRows
private theorem box27033_15_gram8_right_eq : splitChild? row27033Orientation.signs box27033_15_gram8_run0 0 0 4 7 (-189844074837423) true = box27033_15_gram8_right := by decide +kernel

private def box27033_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram8_left.bind (run row27033Orientation.signs 6 0x709490749041917471407194))).map Grid.toRows)
private def box27033_15_gram9_run0 : Option (Grid 12) := box27033_15_gram9_run0Rows.map Grid.ofRows
private theorem box27033_15_gram9_run0_eq : (box27033_15_gram8_left.bind (run row27033Orientation.signs 6 0x709490749041917471407194)) = box27033_15_gram9_run0 := by decide +kernel

private theorem box27033_15_gram9_run : box27033_15_gram8_left.bind (run row27033Orientation.signs 6 0x709490749041917471407194) = box27033_15_gram9_run0 :=
  box27033_15_gram9_run0_eq

def box27033_15_gram9 : Tree 12 := .close 6 0x709490749041917471407194
private theorem box27033_15_gram9_checked : box27033_15_gram9.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box27033_15_gram9_run (by decide +kernel)

private def box27033_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram8_right.bind (run row27033Orientation.signs 5 0x70949074904191747140))).map Grid.toRows)
private def box27033_15_gram10_run0 : Option (Grid 12) := box27033_15_gram10_run0Rows.map Grid.ofRows
private theorem box27033_15_gram10_run0_eq : (box27033_15_gram8_right.bind (run row27033Orientation.signs 5 0x70949074904191747140)) = box27033_15_gram10_run0 := by decide +kernel

private theorem box27033_15_gram10_run : box27033_15_gram8_right.bind (run row27033Orientation.signs 5 0x70949074904191747140) = box27033_15_gram10_run0 :=
  box27033_15_gram10_run0_eq

def box27033_15_gram10 : Tree 12 := .close 5 0x70949074904191747140
private theorem box27033_15_gram10_checked : box27033_15_gram10.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box27033_15_gram10_run (by decide +kernel)

def box27033_15_gram8 : Tree 12 := .split 1 0x9072 4 7 (-189844074837423) box27033_15_gram9 box27033_15_gram10
private theorem box27033_15_gram8_checked : box27033_15_gram8.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box27033_15_gram8_run box27033_15_gram8_left_eq box27033_15_gram8_right_eq box27033_15_gram9_checked box27033_15_gram10_checked

def box27033_15_gram4 : Tree 12 := .split 1 0x7194 0 7 (52354182665581) box27033_15_gram5 box27033_15_gram8
private theorem box27033_15_gram4_checked : box27033_15_gram4.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box27033_15_gram4_run box27033_15_gram4_left_eq box27033_15_gram4_right_eq box27033_15_gram5_checked box27033_15_gram8_checked

private def box27033_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram3_right.bind (run row27033Orientation.signs 1 0x6074))).map Grid.toRows)
private def box27033_15_gram11_run0 : Option (Grid 12) := box27033_15_gram11_run0Rows.map Grid.ofRows
private theorem box27033_15_gram11_run0_eq : (box27033_15_gram3_right.bind (run row27033Orientation.signs 1 0x6074)) = box27033_15_gram11_run0 := by decide +kernel

private theorem box27033_15_gram11_run : box27033_15_gram3_right.bind (run row27033Orientation.signs 1 0x6074) = box27033_15_gram11_run0 :=
  box27033_15_gram11_run0_eq

private def box27033_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram11_run0 0 0 0 7 (52354182665581) false).map Grid.toRows)
private def box27033_15_gram11_left : Option (Grid 12) := box27033_15_gram11_leftRows.map Grid.ofRows
private theorem box27033_15_gram11_left_eq : splitChild? row27033Orientation.signs box27033_15_gram11_run0 0 0 0 7 (52354182665581) false = box27033_15_gram11_left := by decide +kernel

private def box27033_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram11_run0 0 0 0 7 (52354182665581) true).map Grid.toRows)
private def box27033_15_gram11_right : Option (Grid 12) := box27033_15_gram11_rightRows.map Grid.ofRows
private theorem box27033_15_gram11_right_eq : splitChild? row27033Orientation.signs box27033_15_gram11_run0 0 0 0 7 (52354182665581) true = box27033_15_gram11_right := by decide +kernel

private def box27033_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram11_left.bind (run row27033Orientation.signs 6 0x706576407540607460727640))).map Grid.toRows)
private def box27033_15_gram12_run0 : Option (Grid 12) := box27033_15_gram12_run0Rows.map Grid.ofRows
private theorem box27033_15_gram12_run0_eq : (box27033_15_gram11_left.bind (run row27033Orientation.signs 6 0x706576407540607460727640)) = box27033_15_gram12_run0 := by decide +kernel

private theorem box27033_15_gram12_run : box27033_15_gram11_left.bind (run row27033Orientation.signs 6 0x706576407540607460727640) = box27033_15_gram12_run0 :=
  box27033_15_gram12_run0_eq

def box27033_15_gram12 : Tree 12 := .close 6 0x706576407540607460727640
private theorem box27033_15_gram12_checked : box27033_15_gram12.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box27033_15_gram12_run (by decide +kernel)

private def box27033_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram11_right.bind (run row27033Orientation.signs 4 0x6074607276406072))).map Grid.toRows)
private def box27033_15_gram13_run0 : Option (Grid 12) := box27033_15_gram13_run0Rows.map Grid.ofRows
private theorem box27033_15_gram13_run0_eq : (box27033_15_gram11_right.bind (run row27033Orientation.signs 4 0x6074607276406072)) = box27033_15_gram13_run0 := by decide +kernel

private theorem box27033_15_gram13_run : box27033_15_gram11_right.bind (run row27033Orientation.signs 4 0x6074607276406072) = box27033_15_gram13_run0 :=
  box27033_15_gram13_run0_eq

def box27033_15_gram13 : Tree 12 := .close 4 0x6074607276406072
private theorem box27033_15_gram13_checked : box27033_15_gram13.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box27033_15_gram13_run (by decide +kernel)

def box27033_15_gram11 : Tree 12 := .split 1 0x6074 0 7 (52354182665581) box27033_15_gram12 box27033_15_gram13
private theorem box27033_15_gram11_checked : box27033_15_gram11.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box27033_15_gram11_run box27033_15_gram11_left_eq box27033_15_gram11_right_eq box27033_15_gram12_checked box27033_15_gram13_checked

def box27033_15_gram3 : Tree 12 := .split 0 0x0 4 7 (-169989292025406) box27033_15_gram4 box27033_15_gram11
private theorem box27033_15_gram3_checked : box27033_15_gram3.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box27033_15_gram3_run box27033_15_gram3_left_eq box27033_15_gram3_right_eq box27033_15_gram4_checked box27033_15_gram11_checked

private def box27033_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram2_right.bind (run row27033Orientation.signs 1 0x6072))).map Grid.toRows)
private def box27033_15_gram14_run0 : Option (Grid 12) := box27033_15_gram14_run0Rows.map Grid.ofRows
private theorem box27033_15_gram14_run0_eq : (box27033_15_gram2_right.bind (run row27033Orientation.signs 1 0x6072)) = box27033_15_gram14_run0 := by decide +kernel

private theorem box27033_15_gram14_run : box27033_15_gram2_right.bind (run row27033Orientation.signs 1 0x6072) = box27033_15_gram14_run0 :=
  box27033_15_gram14_run0_eq

private def box27033_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram14_run0 0 0 4 7 (-169989292025406) false).map Grid.toRows)
private def box27033_15_gram14_left : Option (Grid 12) := box27033_15_gram14_leftRows.map Grid.ofRows
private theorem box27033_15_gram14_left_eq : splitChild? row27033Orientation.signs box27033_15_gram14_run0 0 0 4 7 (-169989292025406) false = box27033_15_gram14_left := by decide +kernel

private def box27033_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram14_run0 0 0 4 7 (-169989292025406) true).map Grid.toRows)
private def box27033_15_gram14_right : Option (Grid 12) := box27033_15_gram14_rightRows.map Grid.ofRows
private theorem box27033_15_gram14_right_eq : splitChild? row27033Orientation.signs box27033_15_gram14_run0 0 0 4 7 (-169989292025406) true = box27033_15_gram14_right := by decide +kernel

private def box27033_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram14_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_15_gram15_run0 : Option (Grid 12) := box27033_15_gram15_run0Rows.map Grid.ofRows
private theorem box27033_15_gram15_run0_eq : (box27033_15_gram14_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_15_gram15_run0 := by decide +kernel

private theorem box27033_15_gram15_run : box27033_15_gram14_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_15_gram15_run0 :=
  box27033_15_gram15_run0_eq

private def box27033_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram15_run0 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box27033_15_gram15_left : Option (Grid 12) := box27033_15_gram15_leftRows.map Grid.ofRows
private theorem box27033_15_gram15_left_eq : splitChild? row27033Orientation.signs box27033_15_gram15_run0 0 0 0 7 (97309804089540) false = box27033_15_gram15_left := by decide +kernel

private def box27033_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram15_run0 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box27033_15_gram15_right : Option (Grid 12) := box27033_15_gram15_rightRows.map Grid.ofRows
private theorem box27033_15_gram15_right_eq : splitChild? row27033Orientation.signs box27033_15_gram15_run0 0 0 0 7 (97309804089540) true = box27033_15_gram15_right := by decide +kernel

private def box27033_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram15_left.bind (run row27033Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27033_15_gram16_run0 : Option (Grid 12) := box27033_15_gram16_run0Rows.map Grid.ofRows
private theorem box27033_15_gram16_run0_eq : (box27033_15_gram15_left.bind (run row27033Orientation.signs 1 0x9072)) = box27033_15_gram16_run0 := by decide +kernel

private theorem box27033_15_gram16_run : box27033_15_gram15_left.bind (run row27033Orientation.signs 1 0x9072) = box27033_15_gram16_run0 :=
  box27033_15_gram16_run0_eq

private def box27033_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram16_run0 0 0 4 7 (-189844074837423) false).map Grid.toRows)
private def box27033_15_gram16_left : Option (Grid 12) := box27033_15_gram16_leftRows.map Grid.ofRows
private theorem box27033_15_gram16_left_eq : splitChild? row27033Orientation.signs box27033_15_gram16_run0 0 0 4 7 (-189844074837423) false = box27033_15_gram16_left := by decide +kernel

private def box27033_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram16_run0 0 0 4 7 (-189844074837423) true).map Grid.toRows)
private def box27033_15_gram16_right : Option (Grid 12) := box27033_15_gram16_rightRows.map Grid.ofRows
private theorem box27033_15_gram16_right_eq : splitChild? row27033Orientation.signs box27033_15_gram16_run0 0 0 4 7 (-189844074837423) true = box27033_15_gram16_right := by decide +kernel

private def box27033_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram16_left.bind (run row27033Orientation.signs 10 0x7094907490319174907193417140719491747140))).map Grid.toRows)
private def box27033_15_gram17_run0 : Option (Grid 12) := box27033_15_gram17_run0Rows.map Grid.ofRows
private theorem box27033_15_gram17_run0_eq : (box27033_15_gram16_left.bind (run row27033Orientation.signs 10 0x7094907490319174907193417140719491747140)) = box27033_15_gram17_run0 := by decide +kernel

private theorem box27033_15_gram17_run : box27033_15_gram16_left.bind (run row27033Orientation.signs 10 0x7094907490319174907193417140719491747140) = box27033_15_gram17_run0 :=
  box27033_15_gram17_run0_eq

def box27033_15_gram17 : Tree 12 := .close 10 0x7094907490319174907193417140719491747140
private theorem box27033_15_gram17_checked : box27033_15_gram17.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box27033_15_gram17_run (by decide +kernel)

private def box27033_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram16_right.bind (run row27033Orientation.signs 5 0x70949074907191747140))).map Grid.toRows)
private def box27033_15_gram18_run0 : Option (Grid 12) := box27033_15_gram18_run0Rows.map Grid.ofRows
private theorem box27033_15_gram18_run0_eq : (box27033_15_gram16_right.bind (run row27033Orientation.signs 5 0x70949074907191747140)) = box27033_15_gram18_run0 := by decide +kernel

private theorem box27033_15_gram18_run : box27033_15_gram16_right.bind (run row27033Orientation.signs 5 0x70949074907191747140) = box27033_15_gram18_run0 :=
  box27033_15_gram18_run0_eq

def box27033_15_gram18 : Tree 12 := .close 5 0x70949074907191747140
private theorem box27033_15_gram18_checked : box27033_15_gram18.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box27033_15_gram18_run (by decide +kernel)

def box27033_15_gram16 : Tree 12 := .split 1 0x9072 4 7 (-189844074837423) box27033_15_gram17 box27033_15_gram18
private theorem box27033_15_gram16_checked : box27033_15_gram16.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box27033_15_gram16_run box27033_15_gram16_left_eq box27033_15_gram16_right_eq box27033_15_gram17_checked box27033_15_gram18_checked

private def box27033_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram15_right.bind (run row27033Orientation.signs 4 0xb072b06260727320))).map Grid.toRows)
private def box27033_15_gram19_run0 : Option (Grid 12) := box27033_15_gram19_run0Rows.map Grid.ofRows
private theorem box27033_15_gram19_run0_eq : (box27033_15_gram15_right.bind (run row27033Orientation.signs 4 0xb072b06260727320)) = box27033_15_gram19_run0 := by decide +kernel

private theorem box27033_15_gram19_run : box27033_15_gram15_right.bind (run row27033Orientation.signs 4 0xb072b06260727320) = box27033_15_gram19_run0 :=
  box27033_15_gram19_run0_eq

private def box27033_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram19_run0 0 0 4 7 (-189844074837423) false).map Grid.toRows)
private def box27033_15_gram19_left : Option (Grid 12) := box27033_15_gram19_leftRows.map Grid.ofRows
private theorem box27033_15_gram19_left_eq : splitChild? row27033Orientation.signs box27033_15_gram19_run0 0 0 4 7 (-189844074837423) false = box27033_15_gram19_left := by decide +kernel

private def box27033_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram19_run0 0 0 4 7 (-189844074837423) true).map Grid.toRows)
private def box27033_15_gram19_right : Option (Grid 12) := box27033_15_gram19_rightRows.map Grid.ofRows
private theorem box27033_15_gram19_right_eq : splitChild? row27033Orientation.signs box27033_15_gram19_run0 0 0 4 7 (-189844074837423) true = box27033_15_gram19_right := by decide +kernel

private def box27033_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram19_left.bind (run row27033Orientation.signs 23 0x9043907292b193419340914093109074907292b19031b1739341b19491749041b17021307194b372327073407140))).map Grid.toRows)
private def box27033_15_gram20_run0 : Option (Grid 12) := box27033_15_gram20_run0Rows.map Grid.ofRows
private theorem box27033_15_gram20_run0_eq : (box27033_15_gram19_left.bind (run row27033Orientation.signs 23 0x9043907292b193419340914093109074907292b19031b1739341b19491749041b17021307194b372327073407140)) = box27033_15_gram20_run0 := by decide +kernel

private theorem box27033_15_gram20_run : box27033_15_gram19_left.bind (run row27033Orientation.signs 23 0x9043907292b193419340914093109074907292b19031b1739341b19491749041b17021307194b372327073407140) = box27033_15_gram20_run0 :=
  box27033_15_gram20_run0_eq

def box27033_15_gram20 : Tree 12 := .close 23 0x9043907292b193419340914093109074907292b19031b1739341b19491749041b17021307194b372327073407140
private theorem box27033_15_gram20_checked : box27033_15_gram20.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box27033_15_gram20_run (by decide +kernel)

private def box27033_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram19_right.bind (run row27033Orientation.signs 9 0xb083b073807373b2b3723270734073417140))).map Grid.toRows)
private def box27033_15_gram21_run0 : Option (Grid 12) := box27033_15_gram21_run0Rows.map Grid.ofRows
private theorem box27033_15_gram21_run0_eq : (box27033_15_gram19_right.bind (run row27033Orientation.signs 9 0xb083b073807373b2b3723270734073417140)) = box27033_15_gram21_run0 := by decide +kernel

private theorem box27033_15_gram21_run : box27033_15_gram19_right.bind (run row27033Orientation.signs 9 0xb083b073807373b2b3723270734073417140) = box27033_15_gram21_run0 :=
  box27033_15_gram21_run0_eq

def box27033_15_gram21 : Tree 12 := .close 9 0xb083b073807373b2b3723270734073417140
private theorem box27033_15_gram21_checked : box27033_15_gram21.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box27033_15_gram21_run (by decide +kernel)

def box27033_15_gram19 : Tree 12 := .split 4 0xb072b06260727320 4 7 (-189844074837423) box27033_15_gram20 box27033_15_gram21
private theorem box27033_15_gram19_checked : box27033_15_gram19.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box27033_15_gram19_run box27033_15_gram19_left_eq box27033_15_gram19_right_eq box27033_15_gram20_checked box27033_15_gram21_checked

def box27033_15_gram15 : Tree 12 := .split 1 0x7194 0 7 (97309804089540) box27033_15_gram16 box27033_15_gram19
private theorem box27033_15_gram15_checked : box27033_15_gram15.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box27033_15_gram15_run box27033_15_gram15_left_eq box27033_15_gram15_right_eq box27033_15_gram16_checked box27033_15_gram19_checked

private theorem box27033_15_gram22_run : box27033_15_gram14_right.bind (run row27033Orientation.signs 0 0x0) = box27033_15_gram14_right :=
  run_from_zero row27033Orientation.signs 0 box27033_15_gram14_right

private def box27033_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram14_right 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box27033_15_gram22_left : Option (Grid 12) := box27033_15_gram22_leftRows.map Grid.ofRows
private theorem box27033_15_gram22_left_eq : splitChild? row27033Orientation.signs box27033_15_gram14_right 0 0 0 7 (97309804089540) false = box27033_15_gram22_left := by decide +kernel

private def box27033_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram14_right 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box27033_15_gram22_right : Option (Grid 12) := box27033_15_gram22_rightRows.map Grid.ofRows
private theorem box27033_15_gram22_right_eq : splitChild? row27033Orientation.signs box27033_15_gram14_right 0 0 0 7 (97309804089540) true = box27033_15_gram22_right := by decide +kernel

private def box27033_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram22_left.bind (run row27033Orientation.signs 7 0x7650764075405076607460727640))).map Grid.toRows)
private def box27033_15_gram23_run0 : Option (Grid 12) := box27033_15_gram23_run0Rows.map Grid.ofRows
private theorem box27033_15_gram23_run0_eq : (box27033_15_gram22_left.bind (run row27033Orientation.signs 7 0x7650764075405076607460727640)) = box27033_15_gram23_run0 := by decide +kernel

private theorem box27033_15_gram23_run : box27033_15_gram22_left.bind (run row27033Orientation.signs 7 0x7650764075405076607460727640) = box27033_15_gram23_run0 :=
  box27033_15_gram23_run0_eq

def box27033_15_gram23 : Tree 12 := .close 7 0x7650764075405076607460727640
private theorem box27033_15_gram23_checked : box27033_15_gram23.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box27033_15_gram23_run (by decide +kernel)

private def box27033_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram22_right.bind (run row27033Orientation.signs 8 0x75607640754054105076607276406072))).map Grid.toRows)
private def box27033_15_gram24_run0 : Option (Grid 12) := box27033_15_gram24_run0Rows.map Grid.ofRows
private theorem box27033_15_gram24_run0_eq : (box27033_15_gram22_right.bind (run row27033Orientation.signs 8 0x75607640754054105076607276406072)) = box27033_15_gram24_run0 := by decide +kernel

private theorem box27033_15_gram24_run : box27033_15_gram22_right.bind (run row27033Orientation.signs 8 0x75607640754054105076607276406072) = box27033_15_gram24_run0 :=
  box27033_15_gram24_run0_eq

def box27033_15_gram24 : Tree 12 := .close 8 0x75607640754054105076607276406072
private theorem box27033_15_gram24_checked : box27033_15_gram24.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box27033_15_gram24_run (by decide +kernel)

def box27033_15_gram22 : Tree 12 := .split 0 0x0 0 7 (97309804089540) box27033_15_gram23 box27033_15_gram24
private theorem box27033_15_gram22_checked : box27033_15_gram22.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box27033_15_gram22_run box27033_15_gram22_left_eq box27033_15_gram22_right_eq box27033_15_gram23_checked box27033_15_gram24_checked

def box27033_15_gram14 : Tree 12 := .split 1 0x6072 4 7 (-169989292025406) box27033_15_gram15 box27033_15_gram22
private theorem box27033_15_gram14_checked : box27033_15_gram14.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27033_15_gram14_run box27033_15_gram14_left_eq box27033_15_gram14_right_eq box27033_15_gram15_checked box27033_15_gram22_checked

def box27033_15_gram2 : Tree 12 := .split 0 0x0 0 7 (74831993377561) box27033_15_gram3 box27033_15_gram14
private theorem box27033_15_gram2_checked : box27033_15_gram2.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27033_15_gram2_run box27033_15_gram2_left_eq box27033_15_gram2_right_eq box27033_15_gram3_checked box27033_15_gram14_checked

private def box27033_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram1_right.bind (run row27033Orientation.signs 1 0x6074))).map Grid.toRows)
private def box27033_15_gram25_run0 : Option (Grid 12) := box27033_15_gram25_run0Rows.map Grid.ofRows
private theorem box27033_15_gram25_run0_eq : (box27033_15_gram1_right.bind (run row27033Orientation.signs 1 0x6074)) = box27033_15_gram25_run0 := by decide +kernel

private theorem box27033_15_gram25_run : box27033_15_gram1_right.bind (run row27033Orientation.signs 1 0x6074) = box27033_15_gram25_run0 :=
  box27033_15_gram25_run0_eq

private def box27033_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram25_run0 0 0 0 7 (74831993377561) false).map Grid.toRows)
private def box27033_15_gram25_left : Option (Grid 12) := box27033_15_gram25_leftRows.map Grid.ofRows
private theorem box27033_15_gram25_left_eq : splitChild? row27033Orientation.signs box27033_15_gram25_run0 0 0 0 7 (74831993377561) false = box27033_15_gram25_left := by decide +kernel

private def box27033_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram25_run0 0 0 0 7 (74831993377561) true).map Grid.toRows)
private def box27033_15_gram25_right : Option (Grid 12) := box27033_15_gram25_rightRows.map Grid.ofRows
private theorem box27033_15_gram25_right_eq : splitChild? row27033Orientation.signs box27033_15_gram25_run0 0 0 0 7 (74831993377561) true = box27033_15_gram25_right := by decide +kernel

private def box27033_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram25_left.bind (run row27033Orientation.signs 10 0x7540541075965074706460727562764060727640))).map Grid.toRows)
private def box27033_15_gram26_run0 : Option (Grid 12) := box27033_15_gram26_run0Rows.map Grid.ofRows
private theorem box27033_15_gram26_run0_eq : (box27033_15_gram25_left.bind (run row27033Orientation.signs 10 0x7540541075965074706460727562764060727640)) = box27033_15_gram26_run0 := by decide +kernel

private theorem box27033_15_gram26_run : box27033_15_gram25_left.bind (run row27033Orientation.signs 10 0x7540541075965074706460727562764060727640) = box27033_15_gram26_run0 :=
  box27033_15_gram26_run0_eq

def box27033_15_gram26 : Tree 12 := .close 10 0x7540541075965074706460727562764060727640
private theorem box27033_15_gram26_checked : box27033_15_gram26.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box27033_15_gram26_run (by decide +kernel)

private def box27033_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram25_right.bind (run row27033Orientation.signs 4 0x7640762060746072))).map Grid.toRows)
private def box27033_15_gram27_run0 : Option (Grid 12) := box27033_15_gram27_run0Rows.map Grid.ofRows
private theorem box27033_15_gram27_run0_eq : (box27033_15_gram25_right.bind (run row27033Orientation.signs 4 0x7640762060746072)) = box27033_15_gram27_run0 := by decide +kernel

private theorem box27033_15_gram27_run : box27033_15_gram25_right.bind (run row27033Orientation.signs 4 0x7640762060746072) = box27033_15_gram27_run0 :=
  box27033_15_gram27_run0_eq

def box27033_15_gram27 : Tree 12 := .close 4 0x7640762060746072
private theorem box27033_15_gram27_checked : box27033_15_gram27.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box27033_15_gram27_run (by decide +kernel)

def box27033_15_gram25 : Tree 12 := .split 1 0x6074 0 7 (74831993377561) box27033_15_gram26 box27033_15_gram27
private theorem box27033_15_gram25_checked : box27033_15_gram25.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27033_15_gram25_run box27033_15_gram25_left_eq box27033_15_gram25_right_eq box27033_15_gram26_checked box27033_15_gram27_checked

def box27033_15_gram1 : Tree 12 := .split 0 0x0 4 7 (-130279726401372) box27033_15_gram2 box27033_15_gram25
private theorem box27033_15_gram1_checked : box27033_15_gram1.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27033_15_gram1_run box27033_15_gram1_left_eq box27033_15_gram1_right_eq box27033_15_gram2_checked box27033_15_gram25_checked

private def box27033_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram0_right.bind (run row27033Orientation.signs 9 0x76536340b1406310b072b062614060727320))).map Grid.toRows)
private def box27033_15_gram28_run0 : Option (Grid 12) := box27033_15_gram28_run0Rows.map Grid.ofRows
private theorem box27033_15_gram28_run0_eq : (box27033_15_gram0_right.bind (run row27033Orientation.signs 9 0x76536340b1406310b072b062614060727320)) = box27033_15_gram28_run0 := by decide +kernel

private theorem box27033_15_gram28_run : box27033_15_gram0_right.bind (run row27033Orientation.signs 9 0x76536340b1406310b072b062614060727320) = box27033_15_gram28_run0 :=
  box27033_15_gram28_run0_eq

private def box27033_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram28_run0 0 0 4 7 (-130279726401372) false).map Grid.toRows)
private def box27033_15_gram28_left : Option (Grid 12) := box27033_15_gram28_leftRows.map Grid.ofRows
private theorem box27033_15_gram28_left_eq : splitChild? row27033Orientation.signs box27033_15_gram28_run0 0 0 4 7 (-130279726401372) false = box27033_15_gram28_left := by decide +kernel

private def box27033_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram28_run0 0 0 4 7 (-130279726401372) true).map Grid.toRows)
private def box27033_15_gram28_right : Option (Grid 12) := box27033_15_gram28_rightRows.map Grid.ofRows
private theorem box27033_15_gram28_right_eq : splitChild? row27033Orientation.signs box27033_15_gram28_run0 0 0 4 7 (-130279726401372) true = box27033_15_gram28_right := by decide +kernel

private def box27033_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram28_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_15_gram29_run0 : Option (Grid 12) := box27033_15_gram29_run0Rows.map Grid.ofRows
private theorem box27033_15_gram29_run0_eq : (box27033_15_gram28_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_15_gram29_run0 := by decide +kernel

private theorem box27033_15_gram29_run : box27033_15_gram28_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_15_gram29_run0 :=
  box27033_15_gram29_run0_eq

private def box27033_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram29_run0 0 0 0 7 (164743236225479) false).map Grid.toRows)
private def box27033_15_gram29_left : Option (Grid 12) := box27033_15_gram29_leftRows.map Grid.ofRows
private theorem box27033_15_gram29_left_eq : splitChild? row27033Orientation.signs box27033_15_gram29_run0 0 0 0 7 (164743236225479) false = box27033_15_gram29_left := by decide +kernel

private def box27033_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram29_run0 0 0 0 7 (164743236225479) true).map Grid.toRows)
private def box27033_15_gram29_right : Option (Grid 12) := box27033_15_gram29_rightRows.map Grid.ofRows
private theorem box27033_15_gram29_right_eq : splitChild? row27033Orientation.signs box27033_15_gram29_run0 0 0 0 7 (164743236225479) true = box27033_15_gram29_right := by decide +kernel

private def box27033_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram29_left.bind (run row27033Orientation.signs 2 0xb0726072))).map Grid.toRows)
private def box27033_15_gram30_run0 : Option (Grid 12) := box27033_15_gram30_run0Rows.map Grid.ofRows
private theorem box27033_15_gram30_run0_eq : (box27033_15_gram29_left.bind (run row27033Orientation.signs 2 0xb0726072)) = box27033_15_gram30_run0 := by decide +kernel

private theorem box27033_15_gram30_run : box27033_15_gram29_left.bind (run row27033Orientation.signs 2 0xb0726072) = box27033_15_gram30_run0 :=
  box27033_15_gram30_run0_eq

private def box27033_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram30_run0 0 0 4 7 (-169989292025406) false).map Grid.toRows)
private def box27033_15_gram30_left : Option (Grid 12) := box27033_15_gram30_leftRows.map Grid.ofRows
private theorem box27033_15_gram30_left_eq : splitChild? row27033Orientation.signs box27033_15_gram30_run0 0 0 4 7 (-169989292025406) false = box27033_15_gram30_left := by decide +kernel

private def box27033_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram30_run0 0 0 4 7 (-169989292025406) true).map Grid.toRows)
private def box27033_15_gram30_right : Option (Grid 12) := box27033_15_gram30_rightRows.map Grid.ofRows
private theorem box27033_15_gram30_right_eq : splitChild? row27033Orientation.signs box27033_15_gram30_run0 0 0 4 7 (-169989292025406) true = box27033_15_gram30_right := by decide +kernel

private def box27033_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram30_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_15_gram31_run0 : Option (Grid 12) := box27033_15_gram31_run0Rows.map Grid.ofRows
private theorem box27033_15_gram31_run0_eq : (box27033_15_gram30_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_15_gram31_run0 := by decide +kernel

private theorem box27033_15_gram31_run : box27033_15_gram30_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_15_gram31_run0 :=
  box27033_15_gram31_run0_eq

private def box27033_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram31_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27033_15_gram31_left : Option (Grid 12) := box27033_15_gram31_leftRows.map Grid.ofRows
private theorem box27033_15_gram31_left_eq : splitChild? row27033Orientation.signs box27033_15_gram31_run0 0 0 0 7 (142265425513499) false = box27033_15_gram31_left := by decide +kernel

private def box27033_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram31_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27033_15_gram31_right : Option (Grid 12) := box27033_15_gram31_rightRows.map Grid.ofRows
private theorem box27033_15_gram31_right_eq : splitChild? row27033Orientation.signs box27033_15_gram31_run0 0 0 0 7 (142265425513499) true = box27033_15_gram31_right := by decide +kernel

private def box27033_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram31_left.bind (run row27033Orientation.signs 20 0x312032b721b773b271b0b130321021b7b083807387b1b1302130b0838073b3723270b17073407140))).map Grid.toRows)
private def box27033_15_gram32_run0 : Option (Grid 12) := box27033_15_gram32_run0Rows.map Grid.ofRows
private theorem box27033_15_gram32_run0_eq : (box27033_15_gram31_left.bind (run row27033Orientation.signs 20 0x312032b721b773b271b0b130321021b7b083807387b1b1302130b0838073b3723270b17073407140)) = box27033_15_gram32_run0 := by decide +kernel

private theorem box27033_15_gram32_run : box27033_15_gram31_left.bind (run row27033Orientation.signs 20 0x312032b721b773b271b0b130321021b7b083807387b1b1302130b0838073b3723270b17073407140) = box27033_15_gram32_run0 :=
  box27033_15_gram32_run0_eq

def box27033_15_gram32 : Tree 12 := .close 20 0x312032b721b773b271b0b130321021b7b083807387b1b1302130b0838073b3723270b17073407140
private theorem box27033_15_gram32_checked : box27033_15_gram32.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box27033_15_gram32_run (by decide +kernel)

private def box27033_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram31_right.bind (run row27033Orientation.signs 7 0xb07373b2b372b732327073407320))).map Grid.toRows)
private def box27033_15_gram33_run0 : Option (Grid 12) := box27033_15_gram33_run0Rows.map Grid.ofRows
private theorem box27033_15_gram33_run0_eq : (box27033_15_gram31_right.bind (run row27033Orientation.signs 7 0xb07373b2b372b732327073407320)) = box27033_15_gram33_run0 := by decide +kernel

private theorem box27033_15_gram33_run : box27033_15_gram31_right.bind (run row27033Orientation.signs 7 0xb07373b2b372b732327073407320) = box27033_15_gram33_run0 :=
  box27033_15_gram33_run0_eq

def box27033_15_gram33 : Tree 12 := .close 7 0xb07373b2b372b732327073407320
private theorem box27033_15_gram33_checked : box27033_15_gram33.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box27033_15_gram33_run (by decide +kernel)

def box27033_15_gram31 : Tree 12 := .split 1 0x7194 0 7 (142265425513499) box27033_15_gram32 box27033_15_gram33
private theorem box27033_15_gram31_checked : box27033_15_gram31.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box27033_15_gram31_run box27033_15_gram31_left_eq box27033_15_gram31_right_eq box27033_15_gram32_checked box27033_15_gram33_checked

private theorem box27033_15_gram34_run : box27033_15_gram30_right.bind (run row27033Orientation.signs 0 0x0) = box27033_15_gram30_right :=
  run_from_zero row27033Orientation.signs 0 box27033_15_gram30_right

private def box27033_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram30_right 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27033_15_gram34_left : Option (Grid 12) := box27033_15_gram34_leftRows.map Grid.ofRows
private theorem box27033_15_gram34_left_eq : splitChild? row27033Orientation.signs box27033_15_gram30_right 0 0 0 7 (142265425513499) false = box27033_15_gram34_left := by decide +kernel

private def box27033_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram30_right 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27033_15_gram34_right : Option (Grid 12) := box27033_15_gram34_rightRows.map Grid.ofRows
private theorem box27033_15_gram34_right_eq : splitChild? row27033Orientation.signs box27033_15_gram30_right 0 0 0 7 (142265425513499) true = box27033_15_gram34_right := by decide +kernel

private def box27033_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram34_left.bind (run row27033Orientation.signs 7 0x5470756054607640507660727640))).map Grid.toRows)
private def box27033_15_gram35_run0 : Option (Grid 12) := box27033_15_gram35_run0Rows.map Grid.ofRows
private theorem box27033_15_gram35_run0_eq : (box27033_15_gram34_left.bind (run row27033Orientation.signs 7 0x5470756054607640507660727640)) = box27033_15_gram35_run0 := by decide +kernel

private theorem box27033_15_gram35_run : box27033_15_gram34_left.bind (run row27033Orientation.signs 7 0x5470756054607640507660727640) = box27033_15_gram35_run0 :=
  box27033_15_gram35_run0_eq

def box27033_15_gram35 : Tree 12 := .close 7 0x5470756054607640507660727640
private theorem box27033_15_gram35_checked : box27033_15_gram35.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box27033_15_gram35_run (by decide +kernel)

private def box27033_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram34_right.bind (run row27033Orientation.signs 13 0xb72171b0b1302130b083804384b3b483b372b072327073407320))).map Grid.toRows)
private def box27033_15_gram36_run0 : Option (Grid 12) := box27033_15_gram36_run0Rows.map Grid.ofRows
private theorem box27033_15_gram36_run0_eq : (box27033_15_gram34_right.bind (run row27033Orientation.signs 13 0xb72171b0b1302130b083804384b3b483b372b072327073407320)) = box27033_15_gram36_run0 := by decide +kernel

private theorem box27033_15_gram36_run : box27033_15_gram34_right.bind (run row27033Orientation.signs 13 0xb72171b0b1302130b083804384b3b483b372b072327073407320) = box27033_15_gram36_run0 :=
  box27033_15_gram36_run0_eq

def box27033_15_gram36 : Tree 12 := .close 13 0xb72171b0b1302130b083804384b3b483b372b072327073407320
private theorem box27033_15_gram36_checked : box27033_15_gram36.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box27033_15_gram36_run (by decide +kernel)

def box27033_15_gram34 : Tree 12 := .split 0 0x0 0 7 (142265425513499) box27033_15_gram35 box27033_15_gram36
private theorem box27033_15_gram34_checked : box27033_15_gram34.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box27033_15_gram34_run box27033_15_gram34_left_eq box27033_15_gram34_right_eq box27033_15_gram35_checked box27033_15_gram36_checked

def box27033_15_gram30 : Tree 12 := .split 2 0xb0726072 4 7 (-169989292025406) box27033_15_gram31 box27033_15_gram34
private theorem box27033_15_gram30_checked : box27033_15_gram30.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box27033_15_gram30_run box27033_15_gram30_left_eq box27033_15_gram30_right_eq box27033_15_gram31_checked box27033_15_gram34_checked

private def box27033_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram29_right.bind (run row27033Orientation.signs 31 0xb172b732b132b271b7217160b1406140b1302130321021b77364b0837653b143b3726072b490634071302130321021b79075736476536072756071307320))).map Grid.toRows)
private def box27033_15_gram37_run0 : Option (Grid 12) := box27033_15_gram37_run0Rows.map Grid.ofRows
private theorem box27033_15_gram37_run0_eq : (box27033_15_gram29_right.bind (run row27033Orientation.signs 31 0xb172b732b132b271b7217160b1406140b1302130321021b77364b0837653b143b3726072b490634071302130321021b79075736476536072756071307320)) = box27033_15_gram37_run0 := by decide +kernel

private theorem box27033_15_gram37_run : box27033_15_gram29_right.bind (run row27033Orientation.signs 31 0xb172b732b132b271b7217160b1406140b1302130321021b77364b0837653b143b3726072b490634071302130321021b79075736476536072756071307320) = box27033_15_gram37_run0 :=
  box27033_15_gram37_run0_eq

def box27033_15_gram37 : Tree 12 := .close 31 0xb172b732b132b271b7217160b1406140b1302130321021b77364b0837653b143b3726072b490634071302130321021b79075736476536072756071307320
private theorem box27033_15_gram37_checked : box27033_15_gram37.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box27033_15_gram37_run (by decide +kernel)

def box27033_15_gram29 : Tree 12 := .split 1 0x7194 0 7 (164743236225479) box27033_15_gram30 box27033_15_gram37
private theorem box27033_15_gram29_checked : box27033_15_gram29.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box27033_15_gram29_run box27033_15_gram29_left_eq box27033_15_gram29_right_eq box27033_15_gram30_checked box27033_15_gram37_checked

private def box27033_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram28_right.bind (run row27033Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27033_15_gram38_run0 : Option (Grid 12) := box27033_15_gram38_run0Rows.map Grid.ofRows
private theorem box27033_15_gram38_run0_eq : (box27033_15_gram28_right.bind (run row27033Orientation.signs 1 0x4297)) = box27033_15_gram38_run0 := by decide +kernel

private theorem box27033_15_gram38_run : box27033_15_gram28_right.bind (run row27033Orientation.signs 1 0x4297) = box27033_15_gram38_run0 :=
  box27033_15_gram38_run0_eq

private def box27033_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram38_run0 0 0 0 7 (164743236225479) false).map Grid.toRows)
private def box27033_15_gram38_left : Option (Grid 12) := box27033_15_gram38_leftRows.map Grid.ofRows
private theorem box27033_15_gram38_left_eq : splitChild? row27033Orientation.signs box27033_15_gram38_run0 0 0 0 7 (164743236225479) false = box27033_15_gram38_left := by decide +kernel

private def box27033_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_15_gram38_run0 0 0 0 7 (164743236225479) true).map Grid.toRows)
private def box27033_15_gram38_right : Option (Grid 12) := box27033_15_gram38_rightRows.map Grid.ofRows
private theorem box27033_15_gram38_right_eq : splitChild? row27033Orientation.signs box27033_15_gram38_run0 0 0 0 7 (164743236225479) true = box27033_15_gram38_right := by decide +kernel

private def box27033_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram38_left.bind (run row27033Orientation.signs 11 0x76307620637560757365706570647354756360727640))).map Grid.toRows)
private def box27033_15_gram39_run0 : Option (Grid 12) := box27033_15_gram39_run0Rows.map Grid.ofRows
private theorem box27033_15_gram39_run0_eq : (box27033_15_gram38_left.bind (run row27033Orientation.signs 11 0x76307620637560757365706570647354756360727640)) = box27033_15_gram39_run0 := by decide +kernel

private theorem box27033_15_gram39_run : box27033_15_gram38_left.bind (run row27033Orientation.signs 11 0x76307620637560757365706570647354756360727640) = box27033_15_gram39_run0 :=
  box27033_15_gram39_run0_eq

def box27033_15_gram39 : Tree 12 := .close 11 0x76307620637560757365706570647354756360727640
private theorem box27033_15_gram39_checked : box27033_15_gram39.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box27033_15_gram39_run (by decide +kernel)

private def box27033_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_15_gram38_right.bind (run row27033Orientation.signs 13 0x2140421042b721b742b671b2b472423142302130321021b77140))).map Grid.toRows)
private def box27033_15_gram40_run0 : Option (Grid 12) := box27033_15_gram40_run0Rows.map Grid.ofRows
private theorem box27033_15_gram40_run0_eq : (box27033_15_gram38_right.bind (run row27033Orientation.signs 13 0x2140421042b721b742b671b2b472423142302130321021b77140)) = box27033_15_gram40_run0 := by decide +kernel

private theorem box27033_15_gram40_run : box27033_15_gram38_right.bind (run row27033Orientation.signs 13 0x2140421042b721b742b671b2b472423142302130321021b77140) = box27033_15_gram40_run0 :=
  box27033_15_gram40_run0_eq

def box27033_15_gram40 : Tree 12 := .close 13 0x2140421042b721b742b671b2b472423142302130321021b77140
private theorem box27033_15_gram40_checked : box27033_15_gram40.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box27033_15_gram40_run (by decide +kernel)

def box27033_15_gram38 : Tree 12 := .split 1 0x4297 0 7 (164743236225479) box27033_15_gram39 box27033_15_gram40
private theorem box27033_15_gram38_checked : box27033_15_gram38.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box27033_15_gram38_run box27033_15_gram38_left_eq box27033_15_gram38_right_eq box27033_15_gram39_checked box27033_15_gram40_checked

def box27033_15_gram28 : Tree 12 := .split 9 0x76536340b1406310b072b062614060727320 4 7 (-130279726401372) box27033_15_gram29 box27033_15_gram38
private theorem box27033_15_gram28_checked : box27033_15_gram28.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27033_15_gram28_run box27033_15_gram28_left_eq box27033_15_gram28_right_eq box27033_15_gram29_checked box27033_15_gram38_checked

def box27033_15_gram0 : Tree 12 := .split 13 0x504121303210b194915454912130321092b774957195915476b2 0 7 (119787614801520) box27033_15_gram1 box27033_15_gram28
private theorem box27033_15_gram0_checked : box27033_15_gram0.checkToFrom row27033Orientation.signs (fun _ => false) box27033_15_start = true :=
  Tree.checkToFrom_split_eq box27033_15_gram0_run box27033_15_gram0_left_eq box27033_15_gram0_right_eq box27033_15_gram1_checked box27033_15_gram28_checked

def box27033_15 : CoherenceTree 12 := .box box27033_15_gram0

theorem box27033_15_checked : box27033_15.withAngles row27033Pattern row27033Orientation.signs row27033Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27033Pattern) (s := row27033Orientation.signs) (cuts := row27033Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27033_15_gram0)
    box27033_15_start_eq box27033_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
