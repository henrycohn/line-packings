module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30233 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30233_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30233Pattern row30233Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30233_5_start : Option (Grid 12) := box30233_5_startRows.map Grid.ofRows
private theorem box30233_5_start_eq : (some (angleStart row30233Pattern row30233Cuts (205635062673177, 206004498580110))) = box30233_5_start := by decide +kernel

private def box30233_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_5_start.bind (run row30233Orientation.signs 3 0x87a6a3866072))).map Grid.toRows)
private def box30233_5_gram0_run0 : Option (Grid 12) := box30233_5_gram0_run0Rows.map Grid.ofRows
private theorem box30233_5_gram0_run0_eq : (box30233_5_start.bind (run row30233Orientation.signs 3 0x87a6a3866072)) = box30233_5_gram0_run0 := by decide +kernel

private theorem box30233_5_gram0_run : box30233_5_start.bind (run row30233Orientation.signs 3 0x87a6a3866072) = box30233_5_gram0_run0 :=
  box30233_5_gram0_run0_eq

private def box30233_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_5_gram0_run0 0 0 0 6 (127459561297800) false).map Grid.toRows)
private def box30233_5_gram0_left : Option (Grid 12) := box30233_5_gram0_leftRows.map Grid.ofRows
private theorem box30233_5_gram0_left_eq : splitChild? row30233Orientation.signs box30233_5_gram0_run0 0 0 0 6 (127459561297800) false = box30233_5_gram0_left := by decide +kernel

private def box30233_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_5_gram0_run0 0 0 0 6 (127459561297800) true).map Grid.toRows)
private def box30233_5_gram0_right : Option (Grid 12) := box30233_5_gram0_rightRows.map Grid.ofRows
private theorem box30233_5_gram0_right_eq : splitChild? row30233Orientation.signs box30233_5_gram0_run0 0 0 0 6 (127459561297800) true = box30233_5_gram0_right := by decide +kernel

private def box30233_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_5_gram0_left.bind (run row30233Orientation.signs 21 0x807281b08230b083807287a2823082a680a6a086823080a6a086a08380a6a072a062a0638063a3623260))).map Grid.toRows)
private def box30233_5_gram1_run0 : Option (Grid 12) := box30233_5_gram1_run0Rows.map Grid.ofRows
private theorem box30233_5_gram1_run0_eq : (box30233_5_gram0_left.bind (run row30233Orientation.signs 21 0x807281b08230b083807287a2823082a680a6a086823080a6a086a08380a6a072a062a0638063a3623260)) = box30233_5_gram1_run0 := by decide +kernel

private theorem box30233_5_gram1_run : box30233_5_gram0_left.bind (run row30233Orientation.signs 21 0x807281b08230b083807287a2823082a680a6a086823080a6a086a08380a6a072a062a0638063a3623260) = box30233_5_gram1_run0 :=
  box30233_5_gram1_run0_eq

private def box30233_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_5_gram1_run0 0 0 1 3 (78765876776121) false).map Grid.toRows)
private def box30233_5_gram1_left : Option (Grid 12) := box30233_5_gram1_leftRows.map Grid.ofRows
private theorem box30233_5_gram1_left_eq : splitChild? row30233Orientation.signs box30233_5_gram1_run0 0 0 1 3 (78765876776121) false = box30233_5_gram1_left := by decide +kernel

private def box30233_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_5_gram1_run0 0 0 1 3 (78765876776121) true).map Grid.toRows)
private def box30233_5_gram1_right : Option (Grid 12) := box30233_5_gram1_rightRows.map Grid.ofRows
private theorem box30233_5_gram1_right_eq : splitChild? row30233Orientation.signs box30233_5_gram1_run0 0 0 1 3 (78765876776121) true = box30233_5_gram1_right := by decide +kernel

private def box30233_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_5_gram1_left.bind (run row30233Orientation.signs 6 0xb1838130b310b083b3919143))).map Grid.toRows)
private def box30233_5_gram2_run0 : Option (Grid 12) := box30233_5_gram2_run0Rows.map Grid.ofRows
private theorem box30233_5_gram2_run0_eq : (box30233_5_gram1_left.bind (run row30233Orientation.signs 6 0xb1838130b310b083b3919143)) = box30233_5_gram2_run0 := by decide +kernel

private theorem box30233_5_gram2_run : box30233_5_gram1_left.bind (run row30233Orientation.signs 6 0xb1838130b310b083b3919143) = box30233_5_gram2_run0 :=
  box30233_5_gram2_run0_eq

def box30233_5_gram2 : Tree 12 := .close 6 0xb1838130b310b083b3919143
private theorem box30233_5_gram2_checked : box30233_5_gram2.checkToFrom row30233Orientation.signs (fun _ => false) box30233_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box30233_5_gram2_run (by decide +kernel)

private def box30233_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_5_gram1_right.bind (run row30233Orientation.signs 1 0x8130))).map Grid.toRows)
private def box30233_5_gram3_run0 : Option (Grid 12) := box30233_5_gram3_run0Rows.map Grid.ofRows
private theorem box30233_5_gram3_run0_eq : (box30233_5_gram1_right.bind (run row30233Orientation.signs 1 0x8130)) = box30233_5_gram3_run0 := by decide +kernel

private theorem box30233_5_gram3_run : box30233_5_gram1_right.bind (run row30233Orientation.signs 1 0x8130) = box30233_5_gram3_run0 :=
  box30233_5_gram3_run0_eq

def box30233_5_gram3 : Tree 12 := .close 1 0x8130
private theorem box30233_5_gram3_checked : box30233_5_gram3.checkToFrom row30233Orientation.signs (fun _ => false) box30233_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box30233_5_gram3_run (by decide +kernel)

def box30233_5_gram1 : Tree 12 := .split 21 0x807281b08230b083807287a2823082a680a6a086823080a6a086a08380a6a072a062a0638063a3623260 1 3 (78765876776121) box30233_5_gram2 box30233_5_gram3
private theorem box30233_5_gram1_checked : box30233_5_gram1.checkToFrom row30233Orientation.signs (fun _ => false) box30233_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30233_5_gram1_run box30233_5_gram1_left_eq box30233_5_gram1_right_eq box30233_5_gram2_checked box30233_5_gram3_checked

private def box30233_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_5_gram0_right.bind (run row30233Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30233_5_gram4_run0 : Option (Grid 12) := box30233_5_gram4_run0Rows.map Grid.ofRows
private theorem box30233_5_gram4_run0_eq : (box30233_5_gram0_right.bind (run row30233Orientation.signs 1 0x3270)) = box30233_5_gram4_run0 := by decide +kernel

private theorem box30233_5_gram4_run : box30233_5_gram0_right.bind (run row30233Orientation.signs 1 0x3270) = box30233_5_gram4_run0 :=
  box30233_5_gram4_run0_eq

private def box30233_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_5_gram4_run0 0 0 1 3 (78765876776121) false).map Grid.toRows)
private def box30233_5_gram4_left : Option (Grid 12) := box30233_5_gram4_leftRows.map Grid.ofRows
private theorem box30233_5_gram4_left_eq : splitChild? row30233Orientation.signs box30233_5_gram4_run0 0 0 1 3 (78765876776121) false = box30233_5_gram4_left := by decide +kernel

private def box30233_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_5_gram4_run0 0 0 1 3 (78765876776121) true).map Grid.toRows)
private def box30233_5_gram4_right : Option (Grid 12) := box30233_5_gram4_rightRows.map Grid.ofRows
private theorem box30233_5_gram4_right_eq : splitChild? row30233Orientation.signs box30233_5_gram4_run0 0 0 1 3 (78765876776121) true = box30233_5_gram4_right := by decide +kernel

private def box30233_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_5_gram4_left.bind (run row30233Orientation.signs 4 0xb3919143b0414031))).map Grid.toRows)
private def box30233_5_gram5_run0 : Option (Grid 12) := box30233_5_gram5_run0Rows.map Grid.ofRows
private theorem box30233_5_gram5_run0_eq : (box30233_5_gram4_left.bind (run row30233Orientation.signs 4 0xb3919143b0414031)) = box30233_5_gram5_run0 := by decide +kernel

private theorem box30233_5_gram5_run : box30233_5_gram4_left.bind (run row30233Orientation.signs 4 0xb3919143b0414031) = box30233_5_gram5_run0 :=
  box30233_5_gram5_run0_eq

private def box30233_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_5_gram5_run0 0 0 0 6 (166732029938955) false).map Grid.toRows)
private def box30233_5_gram5_left : Option (Grid 12) := box30233_5_gram5_leftRows.map Grid.ofRows
private theorem box30233_5_gram5_left_eq : splitChild? row30233Orientation.signs box30233_5_gram5_run0 0 0 0 6 (166732029938955) false = box30233_5_gram5_left := by decide +kernel

private def box30233_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_5_gram5_run0 0 0 0 6 (166732029938955) true).map Grid.toRows)
private def box30233_5_gram5_right : Option (Grid 12) := box30233_5_gram5_rightRows.map Grid.ofRows
private theorem box30233_5_gram5_right_eq : splitChild? row30233Orientation.signs box30233_5_gram5_run0 0 0 0 6 (166732029938955) true = box30233_5_gram5_right := by decide +kernel

private def box30233_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_5_gram5_left.bind (run row30233Orientation.signs 14 0xb18381b08130b0a880a6a076706360a2a062a076a0637063a3623260))).map Grid.toRows)
private def box30233_5_gram6_run0 : Option (Grid 12) := box30233_5_gram6_run0Rows.map Grid.ofRows
private theorem box30233_5_gram6_run0_eq : (box30233_5_gram5_left.bind (run row30233Orientation.signs 14 0xb18381b08130b0a880a6a076706360a2a062a076a0637063a3623260)) = box30233_5_gram6_run0 := by decide +kernel

private theorem box30233_5_gram6_run : box30233_5_gram5_left.bind (run row30233Orientation.signs 14 0xb18381b08130b0a880a6a076706360a2a062a076a0637063a3623260) = box30233_5_gram6_run0 :=
  box30233_5_gram6_run0_eq

def box30233_5_gram6 : Tree 12 := .close 14 0xb18381b08130b0a880a6a076706360a2a062a076a0637063a3623260
private theorem box30233_5_gram6_checked : box30233_5_gram6.checkToFrom row30233Orientation.signs (fun _ => false) box30233_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box30233_5_gram6_run (by decide +kernel)

private def box30233_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_5_gram5_right.bind (run row30233Orientation.signs 3 0x327070633260))).map Grid.toRows)
private def box30233_5_gram7_run0 : Option (Grid 12) := box30233_5_gram7_run0Rows.map Grid.ofRows
private theorem box30233_5_gram7_run0_eq : (box30233_5_gram5_right.bind (run row30233Orientation.signs 3 0x327070633260)) = box30233_5_gram7_run0 := by decide +kernel

private theorem box30233_5_gram7_run : box30233_5_gram5_right.bind (run row30233Orientation.signs 3 0x327070633260) = box30233_5_gram7_run0 :=
  box30233_5_gram7_run0_eq

private def box30233_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_5_gram7_run0 0 0 1 3 (48874715506903) false).map Grid.toRows)
private def box30233_5_gram7_left : Option (Grid 12) := box30233_5_gram7_leftRows.map Grid.ofRows
private theorem box30233_5_gram7_left_eq : splitChild? row30233Orientation.signs box30233_5_gram7_run0 0 0 1 3 (48874715506903) false = box30233_5_gram7_left := by decide +kernel

private def box30233_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_5_gram7_run0 0 0 1 3 (48874715506903) true).map Grid.toRows)
private def box30233_5_gram7_right : Option (Grid 12) := box30233_5_gram7_rightRows.map Grid.ofRows
private theorem box30233_5_gram7_right_eq : splitChild? row30233Orientation.signs box30233_5_gram7_run0 0 0 1 3 (48874715506903) true = box30233_5_gram7_right := by decide +kernel

private def box30233_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_5_gram7_left.bind (run row30233Orientation.signs 8 0xa3b8ba61b691b391b631612091432130))).map Grid.toRows)
private def box30233_5_gram8_run0 : Option (Grid 12) := box30233_5_gram8_run0Rows.map Grid.ofRows
private theorem box30233_5_gram8_run0_eq : (box30233_5_gram7_left.bind (run row30233Orientation.signs 8 0xa3b8ba61b691b391b631612091432130)) = box30233_5_gram8_run0 := by decide +kernel

private theorem box30233_5_gram8_run : box30233_5_gram7_left.bind (run row30233Orientation.signs 8 0xa3b8ba61b691b391b631612091432130) = box30233_5_gram8_run0 :=
  box30233_5_gram8_run0_eq

private def box30233_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_5_gram8_run0 0 0 0 6 (186368264259532) false).map Grid.toRows)
private def box30233_5_gram8_left : Option (Grid 12) := box30233_5_gram8_leftRows.map Grid.ofRows
private theorem box30233_5_gram8_left_eq : splitChild? row30233Orientation.signs box30233_5_gram8_run0 0 0 0 6 (186368264259532) false = box30233_5_gram8_left := by decide +kernel

private def box30233_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_5_gram8_run0 0 0 0 6 (186368264259532) true).map Grid.toRows)
private def box30233_5_gram8_right : Option (Grid 12) := box30233_5_gram8_rightRows.map Grid.ofRows
private theorem box30233_5_gram8_right_eq : splitChild? row30233Orientation.signs box30233_5_gram8_run0 0 0 0 6 (186368264259532) true = box30233_5_gram8_right := by decide +kernel

private def box30233_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_5_gram8_left.bind (run row30233Orientation.signs 3 0xa372a3623260))).map Grid.toRows)
private def box30233_5_gram9_run0 : Option (Grid 12) := box30233_5_gram9_run0Rows.map Grid.ofRows
private theorem box30233_5_gram9_run0_eq : (box30233_5_gram8_left.bind (run row30233Orientation.signs 3 0xa372a3623260)) = box30233_5_gram9_run0 := by decide +kernel

private theorem box30233_5_gram9_run : box30233_5_gram8_left.bind (run row30233Orientation.signs 3 0xa372a3623260) = box30233_5_gram9_run0 :=
  box30233_5_gram9_run0_eq

def box30233_5_gram9 : Tree 12 := .close 3 0xa372a3623260
private theorem box30233_5_gram9_checked : box30233_5_gram9.checkToFrom row30233Orientation.signs (fun _ => false) box30233_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box30233_5_gram9_run (by decide +kernel)

private def box30233_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_5_gram8_right.bind (run row30233Orientation.signs 6 0xa372a362a361326061306120))).map Grid.toRows)
private def box30233_5_gram10_run0 : Option (Grid 12) := box30233_5_gram10_run0Rows.map Grid.ofRows
private theorem box30233_5_gram10_run0_eq : (box30233_5_gram8_right.bind (run row30233Orientation.signs 6 0xa372a362a361326061306120)) = box30233_5_gram10_run0 := by decide +kernel

private theorem box30233_5_gram10_run : box30233_5_gram8_right.bind (run row30233Orientation.signs 6 0xa372a362a361326061306120) = box30233_5_gram10_run0 :=
  box30233_5_gram10_run0_eq

def box30233_5_gram10 : Tree 12 := .close 6 0xa372a362a361326061306120
private theorem box30233_5_gram10_checked : box30233_5_gram10.checkToFrom row30233Orientation.signs (fun _ => false) box30233_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box30233_5_gram10_run (by decide +kernel)

def box30233_5_gram8 : Tree 12 := .split 8 0xa3b8ba61b691b391b631612091432130 0 6 (186368264259532) box30233_5_gram9 box30233_5_gram10
private theorem box30233_5_gram8_checked : box30233_5_gram8.checkToFrom row30233Orientation.signs (fun _ => false) box30233_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box30233_5_gram8_run box30233_5_gram8_left_eq box30233_5_gram8_right_eq box30233_5_gram9_checked box30233_5_gram10_checked

private def box30233_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_5_gram7_right.bind (run row30233Orientation.signs 15 0xa372a362a36161b9a3b8b6a8ba61b36161b9b6a8ba619143b691b6316130))).map Grid.toRows)
private def box30233_5_gram11_run0 : Option (Grid 12) := box30233_5_gram11_run0Rows.map Grid.ofRows
private theorem box30233_5_gram11_run0_eq : (box30233_5_gram7_right.bind (run row30233Orientation.signs 15 0xa372a362a36161b9a3b8b6a8ba61b36161b9b6a8ba619143b691b6316130)) = box30233_5_gram11_run0 := by decide +kernel

private theorem box30233_5_gram11_run : box30233_5_gram7_right.bind (run row30233Orientation.signs 15 0xa372a362a36161b9a3b8b6a8ba61b36161b9b6a8ba619143b691b6316130) = box30233_5_gram11_run0 :=
  box30233_5_gram11_run0_eq

def box30233_5_gram11 : Tree 12 := .close 15 0xa372a362a36161b9a3b8b6a8ba61b36161b9b6a8ba619143b691b6316130
private theorem box30233_5_gram11_checked : box30233_5_gram11.checkToFrom row30233Orientation.signs (fun _ => false) box30233_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box30233_5_gram11_run (by decide +kernel)

def box30233_5_gram7 : Tree 12 := .split 3 0x327070633260 1 3 (48874715506903) box30233_5_gram8 box30233_5_gram11
private theorem box30233_5_gram7_checked : box30233_5_gram7.checkToFrom row30233Orientation.signs (fun _ => false) box30233_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box30233_5_gram7_run box30233_5_gram7_left_eq box30233_5_gram7_right_eq box30233_5_gram8_checked box30233_5_gram11_checked

def box30233_5_gram5 : Tree 12 := .split 4 0xb3919143b0414031 0 6 (166732029938955) box30233_5_gram6 box30233_5_gram7
private theorem box30233_5_gram5_checked : box30233_5_gram5.checkToFrom row30233Orientation.signs (fun _ => false) box30233_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box30233_5_gram5_run box30233_5_gram5_left_eq box30233_5_gram5_right_eq box30233_5_gram6_checked box30233_5_gram7_checked

private def box30233_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_5_gram4_right.bind (run row30233Orientation.signs 6 0x21505062a152652050212130))).map Grid.toRows)
private def box30233_5_gram12_run0 : Option (Grid 12) := box30233_5_gram12_run0Rows.map Grid.ofRows
private theorem box30233_5_gram12_run0_eq : (box30233_5_gram4_right.bind (run row30233Orientation.signs 6 0x21505062a152652050212130)) = box30233_5_gram12_run0 := by decide +kernel

private theorem box30233_5_gram12_run : box30233_5_gram4_right.bind (run row30233Orientation.signs 6 0x21505062a152652050212130) = box30233_5_gram12_run0 :=
  box30233_5_gram12_run0_eq

private def box30233_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_5_gram12_run0 0 0 0 6 (166732029938955) false).map Grid.toRows)
private def box30233_5_gram12_left : Option (Grid 12) := box30233_5_gram12_leftRows.map Grid.ofRows
private theorem box30233_5_gram12_left_eq : splitChild? row30233Orientation.signs box30233_5_gram12_run0 0 0 0 6 (166732029938955) false = box30233_5_gram12_left := by decide +kernel

private def box30233_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_5_gram12_run0 0 0 0 6 (166732029938955) true).map Grid.toRows)
private def box30233_5_gram12_right : Option (Grid 12) := box30233_5_gram12_rightRows.map Grid.ofRows
private theorem box30233_5_gram12_right_eq : splitChild? row30233Orientation.signs box30233_5_gram12_run0 0 0 0 6 (166732029938955) true = box30233_5_gram12_right := by decide +kernel

private def box30233_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_5_gram12_left.bind (run row30233Orientation.signs 6 0x20515021213032a7a3623260))).map Grid.toRows)
private def box30233_5_gram13_run0 : Option (Grid 12) := box30233_5_gram13_run0Rows.map Grid.ofRows
private theorem box30233_5_gram13_run0_eq : (box30233_5_gram12_left.bind (run row30233Orientation.signs 6 0x20515021213032a7a3623260)) = box30233_5_gram13_run0 := by decide +kernel

private theorem box30233_5_gram13_run : box30233_5_gram12_left.bind (run row30233Orientation.signs 6 0x20515021213032a7a3623260) = box30233_5_gram13_run0 :=
  box30233_5_gram13_run0_eq

def box30233_5_gram13 : Tree 12 := .close 6 0x20515021213032a7a3623260
private theorem box30233_5_gram13_checked : box30233_5_gram13.checkToFrom row30233Orientation.signs (fun _ => false) box30233_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box30233_5_gram13_run (by decide +kernel)

private def box30233_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_5_gram12_right.bind (run row30233Orientation.signs 17 0xa0626052a051502121502130a07660a2a152a051502132702150a076706350626520))).map Grid.toRows)
private def box30233_5_gram14_run0 : Option (Grid 12) := box30233_5_gram14_run0Rows.map Grid.ofRows
private theorem box30233_5_gram14_run0_eq : (box30233_5_gram12_right.bind (run row30233Orientation.signs 17 0xa0626052a051502121502130a07660a2a152a051502132702150a076706350626520)) = box30233_5_gram14_run0 := by decide +kernel

private theorem box30233_5_gram14_run : box30233_5_gram12_right.bind (run row30233Orientation.signs 17 0xa0626052a051502121502130a07660a2a152a051502132702150a076706350626520) = box30233_5_gram14_run0 :=
  box30233_5_gram14_run0_eq

def box30233_5_gram14 : Tree 12 := .close 17 0xa0626052a051502121502130a07660a2a152a051502132702150a076706350626520
private theorem box30233_5_gram14_checked : box30233_5_gram14.checkToFrom row30233Orientation.signs (fun _ => false) box30233_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box30233_5_gram14_run (by decide +kernel)

def box30233_5_gram12 : Tree 12 := .split 6 0x21505062a152652050212130 0 6 (166732029938955) box30233_5_gram13 box30233_5_gram14
private theorem box30233_5_gram12_checked : box30233_5_gram12.checkToFrom row30233Orientation.signs (fun _ => false) box30233_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box30233_5_gram12_run box30233_5_gram12_left_eq box30233_5_gram12_right_eq box30233_5_gram13_checked box30233_5_gram14_checked

def box30233_5_gram4 : Tree 12 := .split 1 0x3270 1 3 (78765876776121) box30233_5_gram5 box30233_5_gram12
private theorem box30233_5_gram4_checked : box30233_5_gram4.checkToFrom row30233Orientation.signs (fun _ => false) box30233_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30233_5_gram4_run box30233_5_gram4_left_eq box30233_5_gram4_right_eq box30233_5_gram5_checked box30233_5_gram12_checked

def box30233_5_gram0 : Tree 12 := .split 3 0x87a6a3866072 0 6 (127459561297800) box30233_5_gram1 box30233_5_gram4
private theorem box30233_5_gram0_checked : box30233_5_gram0.checkToFrom row30233Orientation.signs (fun _ => false) box30233_5_start = true :=
  Tree.checkToFrom_split_eq box30233_5_gram0_run box30233_5_gram0_left_eq box30233_5_gram0_right_eq box30233_5_gram1_checked box30233_5_gram4_checked

def box30233_5 : CoherenceTree 12 := .box box30233_5_gram0

theorem box30233_5_checked : box30233_5.withAngles row30233Pattern row30233Orientation.signs row30233Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30233Pattern) (s := row30233Orientation.signs) (cuts := row30233Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30233_5_gram0)
    box30233_5_start_eq box30233_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
