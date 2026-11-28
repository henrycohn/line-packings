module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30308 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30308_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30308Pattern row30308Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box30308_12_start : Option (Grid 12) := box30308_12_startRows.map Grid.ofRows
private theorem box30308_12_start_eq : (some (angleStart row30308Pattern row30308Cuts (208221114021707, 208590549928640))) = box30308_12_start := by decide +kernel

private def box30308_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_start.bind (run row30308Orientation.signs 6 0xba76a27691a4875321536572))).map Grid.toRows)
private def box30308_12_gram0_run0 : Option (Grid 12) := box30308_12_gram0_run0Rows.map Grid.ofRows
private theorem box30308_12_gram0_run0_eq : (box30308_12_start.bind (run row30308Orientation.signs 6 0xba76a27691a4875321536572)) = box30308_12_gram0_run0 := by decide +kernel

private theorem box30308_12_gram0_run : box30308_12_start.bind (run row30308Orientation.signs 6 0xba76a27691a4875321536572) = box30308_12_gram0_run0 :=
  box30308_12_gram0_run0_eq

private def box30308_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram0_run0 0 0 7 11 (113718984572452) false).map Grid.toRows)
private def box30308_12_gram0_left : Option (Grid 12) := box30308_12_gram0_leftRows.map Grid.ofRows
private theorem box30308_12_gram0_left_eq : splitChild? row30308Orientation.signs box30308_12_gram0_run0 0 0 7 11 (113718984572452) false = box30308_12_gram0_left := by decide +kernel

private def box30308_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram0_run0 0 0 7 11 (113718984572452) true).map Grid.toRows)
private def box30308_12_gram0_right : Option (Grid 12) := box30308_12_gram0_rightRows.map Grid.ofRows
private theorem box30308_12_gram0_right_eq : splitChild? row30308Orientation.signs box30308_12_gram0_run0 0 0 7 11 (113718984572452) true = box30308_12_gram0_right := by decide +kernel

private theorem box30308_12_gram1_run : box30308_12_gram0_left.bind (run row30308Orientation.signs 0 0x0) = box30308_12_gram0_left :=
  run_from_zero row30308Orientation.signs 0 box30308_12_gram0_left

private def box30308_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram0_left 0 0 10 11 (117166467163331) false).map Grid.toRows)
private def box30308_12_gram1_left : Option (Grid 12) := box30308_12_gram1_leftRows.map Grid.ofRows
private theorem box30308_12_gram1_left_eq : splitChild? row30308Orientation.signs box30308_12_gram0_left 0 0 10 11 (117166467163331) false = box30308_12_gram1_left := by decide +kernel

private def box30308_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram0_left 0 0 10 11 (117166467163331) true).map Grid.toRows)
private def box30308_12_gram1_right : Option (Grid 12) := box30308_12_gram1_rightRows.map Grid.ofRows
private theorem box30308_12_gram1_right_eq : splitChild? row30308Orientation.signs box30308_12_gram0_left 0 0 10 11 (117166467163331) true = box30308_12_gram1_right := by decide +kernel

private def box30308_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram1_left.bind (run row30308Orientation.signs 4 0xb194a3b8b4a8b1a8))).map Grid.toRows)
private def box30308_12_gram2_run0 : Option (Grid 12) := box30308_12_gram2_run0Rows.map Grid.ofRows
private theorem box30308_12_gram2_run0_eq : (box30308_12_gram1_left.bind (run row30308Orientation.signs 4 0xb194a3b8b4a8b1a8)) = box30308_12_gram2_run0 := by decide +kernel

private theorem box30308_12_gram2_run : box30308_12_gram1_left.bind (run row30308Orientation.signs 4 0xb194a3b8b4a8b1a8) = box30308_12_gram2_run0 :=
  box30308_12_gram2_run0_eq

private def box30308_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram2_run0 0 0 7 11 (70153573028455) false).map Grid.toRows)
private def box30308_12_gram2_left : Option (Grid 12) := box30308_12_gram2_leftRows.map Grid.ofRows
private theorem box30308_12_gram2_left_eq : splitChild? row30308Orientation.signs box30308_12_gram2_run0 0 0 7 11 (70153573028455) false = box30308_12_gram2_left := by decide +kernel

private def box30308_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram2_run0 0 0 7 11 (70153573028455) true).map Grid.toRows)
private def box30308_12_gram2_right : Option (Grid 12) := box30308_12_gram2_rightRows.map Grid.ofRows
private theorem box30308_12_gram2_right_eq : splitChild? row30308Orientation.signs box30308_12_gram2_run0 0 0 7 11 (70153573028455) true = box30308_12_gram2_right := by decide +kernel

private def box30308_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram2_left.bind (run row30308Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30308_12_gram3_run0 : Option (Grid 12) := box30308_12_gram3_run0Rows.map Grid.ofRows
private theorem box30308_12_gram3_run0_eq : (box30308_12_gram2_left.bind (run row30308Orientation.signs 1 0xb276)) = box30308_12_gram3_run0 := by decide +kernel

private theorem box30308_12_gram3_run : box30308_12_gram2_left.bind (run row30308Orientation.signs 1 0xb276) = box30308_12_gram3_run0 :=
  box30308_12_gram3_run0_eq

private def box30308_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram3_run0 0 0 10 11 (73909542334549) false).map Grid.toRows)
private def box30308_12_gram3_left : Option (Grid 12) := box30308_12_gram3_leftRows.map Grid.ofRows
private theorem box30308_12_gram3_left_eq : splitChild? row30308Orientation.signs box30308_12_gram3_run0 0 0 10 11 (73909542334549) false = box30308_12_gram3_left := by decide +kernel

private def box30308_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram3_run0 0 0 10 11 (73909542334549) true).map Grid.toRows)
private def box30308_12_gram3_right : Option (Grid 12) := box30308_12_gram3_rightRows.map Grid.ofRows
private theorem box30308_12_gram3_right_eq : splitChild? row30308Orientation.signs box30308_12_gram3_run0 0 0 10 11 (73909542334549) true = box30308_12_gram3_right := by decide +kernel

private def box30308_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7))).map Grid.toRows)
private def box30308_12_gram4_run0 : Option (Grid 12) := box30308_12_gram4_run0Rows.map Grid.ofRows
private theorem box30308_12_gram4_run0_eq : (box30308_12_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7)) = box30308_12_gram4_run0 := by decide +kernel

private theorem box30308_12_gram4_run : box30308_12_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7) = box30308_12_gram4_run0 :=
  box30308_12_gram4_run0_eq

def box30308_12_gram4 : Tree 12 := .close 4 0x43ba43b9b4a9a3b7
private theorem box30308_12_gram4_checked : box30308_12_gram4.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box30308_12_gram4_run (by decide +kernel)

private def box30308_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram3_right.bind (run row30308Orientation.signs 1 0xb5a6))).map Grid.toRows)
private def box30308_12_gram5_run0 : Option (Grid 12) := box30308_12_gram5_run0Rows.map Grid.ofRows
private theorem box30308_12_gram5_run0_eq : (box30308_12_gram3_right.bind (run row30308Orientation.signs 1 0xb5a6)) = box30308_12_gram5_run0 := by decide +kernel

private theorem box30308_12_gram5_run : box30308_12_gram3_right.bind (run row30308Orientation.signs 1 0xb5a6) = box30308_12_gram5_run0 :=
  box30308_12_gram5_run0_eq

private def box30308_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram5_run0 0 0 7 11 (48370867256456) false).map Grid.toRows)
private def box30308_12_gram5_left : Option (Grid 12) := box30308_12_gram5_leftRows.map Grid.ofRows
private theorem box30308_12_gram5_left_eq : splitChild? row30308Orientation.signs box30308_12_gram5_run0 0 0 7 11 (48370867256456) false = box30308_12_gram5_left := by decide +kernel

private def box30308_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram5_run0 0 0 7 11 (48370867256456) true).map Grid.toRows)
private def box30308_12_gram5_right : Option (Grid 12) := box30308_12_gram5_rightRows.map Grid.ofRows
private theorem box30308_12_gram5_right_eq : splitChild? row30308Orientation.signs box30308_12_gram5_run0 0 0 7 11 (48370867256456) true = box30308_12_gram5_right := by decide +kernel

private def box30308_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram5_left.bind (run row30308Orientation.signs 18 0xb16261526532b13221303120321031ba21ba65b7a3b763b753b7a2b732b7b5a7b597b276))).map Grid.toRows)
private def box30308_12_gram6_run0 : Option (Grid 12) := box30308_12_gram6_run0Rows.map Grid.ofRows
private theorem box30308_12_gram6_run0_eq : (box30308_12_gram5_left.bind (run row30308Orientation.signs 18 0xb16261526532b13221303120321031ba21ba65b7a3b763b753b7a2b732b7b5a7b597b276)) = box30308_12_gram6_run0 := by decide +kernel

private theorem box30308_12_gram6_run : box30308_12_gram5_left.bind (run row30308Orientation.signs 18 0xb16261526532b13221303120321031ba21ba65b7a3b763b753b7a2b732b7b5a7b597b276) = box30308_12_gram6_run0 :=
  box30308_12_gram6_run0_eq

def box30308_12_gram6 : Tree 12 := .close 18 0xb16261526532b13221303120321031ba21ba65b7a3b763b753b7a2b732b7b5a7b597b276
private theorem box30308_12_gram6_checked : box30308_12_gram6.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box30308_12_gram6_run (by decide +kernel)

private def box30308_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram5_right.bind (run row30308Orientation.signs 8 0xb597b573957353a7a39796b7a3b793b7))).map Grid.toRows)
private def box30308_12_gram7_run0 : Option (Grid 12) := box30308_12_gram7_run0Rows.map Grid.ofRows
private theorem box30308_12_gram7_run0_eq : (box30308_12_gram5_right.bind (run row30308Orientation.signs 8 0xb597b573957353a7a39796b7a3b793b7)) = box30308_12_gram7_run0 := by decide +kernel

private theorem box30308_12_gram7_run : box30308_12_gram5_right.bind (run row30308Orientation.signs 8 0xb597b573957353a7a39796b7a3b793b7) = box30308_12_gram7_run0 :=
  box30308_12_gram7_run0_eq

private def box30308_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram7_run0 0 0 10 11 (95538004748940) false).map Grid.toRows)
private def box30308_12_gram7_left : Option (Grid 12) := box30308_12_gram7_leftRows.map Grid.ofRows
private theorem box30308_12_gram7_left_eq : splitChild? row30308Orientation.signs box30308_12_gram7_run0 0 0 10 11 (95538004748940) false = box30308_12_gram7_left := by decide +kernel

private def box30308_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram7_run0 0 0 10 11 (95538004748940) true).map Grid.toRows)
private def box30308_12_gram7_right : Option (Grid 12) := box30308_12_gram7_rightRows.map Grid.ofRows
private theorem box30308_12_gram7_right_eq : splitChild? row30308Orientation.signs box30308_12_gram7_run0 0 0 10 11 (95538004748940) true = box30308_12_gram7_right := by decide +kernel

private def box30308_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram7_left.bind (run row30308Orientation.signs 1 0xb5a7))).map Grid.toRows)
private def box30308_12_gram8_run0 : Option (Grid 12) := box30308_12_gram8_run0Rows.map Grid.ofRows
private theorem box30308_12_gram8_run0_eq : (box30308_12_gram7_left.bind (run row30308Orientation.signs 1 0xb5a7)) = box30308_12_gram8_run0 := by decide +kernel

private theorem box30308_12_gram8_run : box30308_12_gram7_left.bind (run row30308Orientation.signs 1 0xb5a7) = box30308_12_gram8_run0 :=
  box30308_12_gram8_run0_eq

def box30308_12_gram8 : Tree 12 := .close 1 0xb5a7
private theorem box30308_12_gram8_checked : box30308_12_gram8.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box30308_12_gram8_run (by decide +kernel)

private def box30308_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram7_right.bind (run row30308Orientation.signs 32 0x316443b2b472437263526152653264a16471b2714271746142513120321074b964b8b3a863a861b721b7b1a731a76197b487b27687b572b571b5b1a5615286ba76ba65ba21ba65b7b5a7))).map Grid.toRows)
private def box30308_12_gram9_run0 : Option (Grid 12) := box30308_12_gram9_run0Rows.map Grid.ofRows
private theorem box30308_12_gram9_run0_eq : (box30308_12_gram7_right.bind (run row30308Orientation.signs 32 0x316443b2b472437263526152653264a16471b2714271746142513120321074b964b8b3a863a861b721b7b1a731a76197b487b27687b572b571b5b1a5615286ba76ba65ba21ba65b7b5a7)) = box30308_12_gram9_run0 := by decide +kernel

private def box30308_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram9_run0.bind (run row30308Orientation.signs 5 0x316443b2b47243726352))).map Grid.toRows)
private def box30308_12_gram9_run32 : Option (Grid 12) := box30308_12_gram9_run32Rows.map Grid.ofRows
private theorem box30308_12_gram9_run32_eq : (box30308_12_gram9_run0.bind (run row30308Orientation.signs 5 0x316443b2b47243726352)) = box30308_12_gram9_run32 := by decide +kernel

private theorem box30308_12_gram9_run : box30308_12_gram7_right.bind (run row30308Orientation.signs 37 0x316443b2b472437263526152653264a16471b2714271746142513120321074b964b8b3a863a861b721b7b1a731a76197b487b27687b572b571b5b1a5615286ba76ba65ba21ba65b7b5a7) = box30308_12_gram9_run32 :=
  run_from_eq row30308Orientation.signs 32 5 0x316443b2b472437263526152653264a16471b2714271746142513120321074b964b8b3a863a861b721b7b1a731a76197b487b27687b572b571b5b1a5615286ba76ba65ba21ba65b7b5a7 box30308_12_gram9_run0_eq (box30308_12_gram9_run32_eq)

def box30308_12_gram9 : Tree 12 := .close 37 0x316443b2b472437263526152653264a16471b2714271746142513120321074b964b8b3a863a861b721b7b1a731a76197b487b27687b572b571b5b1a5615286ba76ba65ba21ba65b7b5a7
private theorem box30308_12_gram9_checked : box30308_12_gram9.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box30308_12_gram9_run (by decide +kernel)

def box30308_12_gram7 : Tree 12 := .split 8 0xb597b573957353a7a39796b7a3b793b7 10 11 (95538004748940) box30308_12_gram8 box30308_12_gram9
private theorem box30308_12_gram7_checked : box30308_12_gram7.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box30308_12_gram7_run box30308_12_gram7_left_eq box30308_12_gram7_right_eq box30308_12_gram8_checked box30308_12_gram9_checked

def box30308_12_gram5 : Tree 12 := .split 1 0xb5a6 7 11 (48370867256456) box30308_12_gram6 box30308_12_gram7
private theorem box30308_12_gram5_checked : box30308_12_gram5.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box30308_12_gram5_run box30308_12_gram5_left_eq box30308_12_gram5_right_eq box30308_12_gram6_checked box30308_12_gram7_checked

def box30308_12_gram3 : Tree 12 := .split 1 0xb276 10 11 (73909542334549) box30308_12_gram4 box30308_12_gram5
private theorem box30308_12_gram3_checked : box30308_12_gram3.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box30308_12_gram3_run box30308_12_gram3_left_eq box30308_12_gram3_right_eq box30308_12_gram4_checked box30308_12_gram5_checked

private def box30308_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram2_right.bind (run row30308Orientation.signs 3 0x957393b7b573))).map Grid.toRows)
private def box30308_12_gram10_run0 : Option (Grid 12) := box30308_12_gram10_run0Rows.map Grid.ofRows
private theorem box30308_12_gram10_run0_eq : (box30308_12_gram2_right.bind (run row30308Orientation.signs 3 0x957393b7b573)) = box30308_12_gram10_run0 := by decide +kernel

private theorem box30308_12_gram10_run : box30308_12_gram2_right.bind (run row30308Orientation.signs 3 0x957393b7b573) = box30308_12_gram10_run0 :=
  box30308_12_gram10_run0_eq

private def box30308_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram10_run0 0 0 10 11 (73909542334549) false).map Grid.toRows)
private def box30308_12_gram10_left : Option (Grid 12) := box30308_12_gram10_leftRows.map Grid.ofRows
private theorem box30308_12_gram10_left_eq : splitChild? row30308Orientation.signs box30308_12_gram10_run0 0 0 10 11 (73909542334549) false = box30308_12_gram10_left := by decide +kernel

private def box30308_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram10_run0 0 0 10 11 (73909542334549) true).map Grid.toRows)
private def box30308_12_gram10_right : Option (Grid 12) := box30308_12_gram10_rightRows.map Grid.ofRows
private theorem box30308_12_gram10_right_eq : splitChild? row30308Orientation.signs box30308_12_gram10_run0 0 0 10 11 (73909542334549) true = box30308_12_gram10_right := by decide +kernel

private def box30308_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram10_left.bind (run row30308Orientation.signs 6 0xba4343baa4b943b9b4a9b4a8))).map Grid.toRows)
private def box30308_12_gram11_run0 : Option (Grid 12) := box30308_12_gram11_run0Rows.map Grid.ofRows
private theorem box30308_12_gram11_run0_eq : (box30308_12_gram10_left.bind (run row30308Orientation.signs 6 0xba4343baa4b943b9b4a9b4a8)) = box30308_12_gram11_run0 := by decide +kernel

private theorem box30308_12_gram11_run : box30308_12_gram10_left.bind (run row30308Orientation.signs 6 0xba4343baa4b943b9b4a9b4a8) = box30308_12_gram11_run0 :=
  box30308_12_gram11_run0_eq

def box30308_12_gram11 : Tree 12 := .close 6 0xba4343baa4b943b9b4a9b4a8
private theorem box30308_12_gram11_checked : box30308_12_gram11.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box30308_12_gram11_run (by decide +kernel)

private def box30308_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram10_right.bind (run row30308Orientation.signs 2 0x63a886ba))).map Grid.toRows)
private def box30308_12_gram12_run0 : Option (Grid 12) := box30308_12_gram12_run0Rows.map Grid.ofRows
private theorem box30308_12_gram12_run0_eq : (box30308_12_gram10_right.bind (run row30308Orientation.signs 2 0x63a886ba)) = box30308_12_gram12_run0 := by decide +kernel

private theorem box30308_12_gram12_run : box30308_12_gram10_right.bind (run row30308Orientation.signs 2 0x63a886ba) = box30308_12_gram12_run0 :=
  box30308_12_gram12_run0_eq

private def box30308_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram12_run0 0 0 7 11 (91936278800453) false).map Grid.toRows)
private def box30308_12_gram12_left : Option (Grid 12) := box30308_12_gram12_leftRows.map Grid.ofRows
private theorem box30308_12_gram12_left_eq : splitChild? row30308Orientation.signs box30308_12_gram12_run0 0 0 7 11 (91936278800453) false = box30308_12_gram12_left := by decide +kernel

private def box30308_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram12_run0 0 0 7 11 (91936278800453) true).map Grid.toRows)
private def box30308_12_gram12_right : Option (Grid 12) := box30308_12_gram12_rightRows.map Grid.ofRows
private theorem box30308_12_gram12_right_eq : splitChild? row30308Orientation.signs box30308_12_gram12_run0 0 0 7 11 (91936278800453) true = box30308_12_gram12_right := by decide +kernel

private def box30308_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram12_left.bind (run row30308Orientation.signs 13 0x74b94297b487875353b792b7b5979276957396b793b763b7b276))).map Grid.toRows)
private def box30308_12_gram13_run0 : Option (Grid 12) := box30308_12_gram13_run0Rows.map Grid.ofRows
private theorem box30308_12_gram13_run0_eq : (box30308_12_gram12_left.bind (run row30308Orientation.signs 13 0x74b94297b487875353b792b7b5979276957396b793b763b7b276)) = box30308_12_gram13_run0 := by decide +kernel

private theorem box30308_12_gram13_run : box30308_12_gram12_left.bind (run row30308Orientation.signs 13 0x74b94297b487875353b792b7b5979276957396b793b763b7b276) = box30308_12_gram13_run0 :=
  box30308_12_gram13_run0_eq

private def box30308_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram13_run0 0 0 10 11 (95538004748940) false).map Grid.toRows)
private def box30308_12_gram13_left : Option (Grid 12) := box30308_12_gram13_leftRows.map Grid.ofRows
private theorem box30308_12_gram13_left_eq : splitChild? row30308Orientation.signs box30308_12_gram13_run0 0 0 10 11 (95538004748940) false = box30308_12_gram13_left := by decide +kernel

private def box30308_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram13_run0 0 0 10 11 (95538004748940) true).map Grid.toRows)
private def box30308_12_gram13_right : Option (Grid 12) := box30308_12_gram13_rightRows.map Grid.ofRows
private theorem box30308_12_gram13_right_eq : splitChild? row30308Orientation.signs box30308_12_gram13_run0 0 0 10 11 (95538004748940) true = box30308_12_gram13_right := by decide +kernel

private def box30308_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram13_left.bind (run row30308Orientation.signs 3 0x75b995b7b5a7))).map Grid.toRows)
private def box30308_12_gram14_run0 : Option (Grid 12) := box30308_12_gram14_run0Rows.map Grid.ofRows
private theorem box30308_12_gram14_run0_eq : (box30308_12_gram13_left.bind (run row30308Orientation.signs 3 0x75b995b7b5a7)) = box30308_12_gram14_run0 := by decide +kernel

private theorem box30308_12_gram14_run : box30308_12_gram13_left.bind (run row30308Orientation.signs 3 0x75b995b7b5a7) = box30308_12_gram14_run0 :=
  box30308_12_gram14_run0_eq

def box30308_12_gram14 : Tree 12 := .close 3 0x75b995b7b5a7
private theorem box30308_12_gram14_checked : box30308_12_gram14.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box30308_12_gram14_run (by decide +kernel)

private def box30308_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram13_right.bind (run row30308Orientation.signs 8 0x427665b364b863a886ba21bab3a8a3b7))).map Grid.toRows)
private def box30308_12_gram15_run0 : Option (Grid 12) := box30308_12_gram15_run0Rows.map Grid.ofRows
private theorem box30308_12_gram15_run0_eq : (box30308_12_gram13_right.bind (run row30308Orientation.signs 8 0x427665b364b863a886ba21bab3a8a3b7)) = box30308_12_gram15_run0 := by decide +kernel

private theorem box30308_12_gram15_run : box30308_12_gram13_right.bind (run row30308Orientation.signs 8 0x427665b364b863a886ba21bab3a8a3b7) = box30308_12_gram15_run0 :=
  box30308_12_gram15_run0_eq

private def box30308_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram15_run0 0 0 7 11 (81044925914454) false).map Grid.toRows)
private def box30308_12_gram15_left : Option (Grid 12) := box30308_12_gram15_leftRows.map Grid.ofRows
private theorem box30308_12_gram15_left_eq : splitChild? row30308Orientation.signs box30308_12_gram15_run0 0 0 7 11 (81044925914454) false = box30308_12_gram15_left := by decide +kernel

private def box30308_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram15_run0 0 0 7 11 (81044925914454) true).map Grid.toRows)
private def box30308_12_gram15_right : Option (Grid 12) := box30308_12_gram15_rightRows.map Grid.ofRows
private theorem box30308_12_gram15_right_eq : splitChild? row30308Orientation.signs box30308_12_gram15_run0 0 0 7 11 (81044925914454) true = box30308_12_gram15_right := by decide +kernel

private def box30308_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram15_left.bind (run row30308Orientation.signs 27 0xb1a6b19461939163b47261524251312074b921a954b793b792b7b487b2a6a2b532b5b573875365bab3a896b7a3b753b7b597a2b6b276))).map Grid.toRows)
private def box30308_12_gram16_run0 : Option (Grid 12) := box30308_12_gram16_run0Rows.map Grid.ofRows
private theorem box30308_12_gram16_run0_eq : (box30308_12_gram15_left.bind (run row30308Orientation.signs 27 0xb1a6b19461939163b47261524251312074b921a954b793b792b7b487b2a6a2b532b5b573875365bab3a896b7a3b753b7b597a2b6b276)) = box30308_12_gram16_run0 := by decide +kernel

private theorem box30308_12_gram16_run : box30308_12_gram15_left.bind (run row30308Orientation.signs 27 0xb1a6b19461939163b47261524251312074b921a954b793b792b7b487b2a6a2b532b5b573875365bab3a896b7a3b753b7b597a2b6b276) = box30308_12_gram16_run0 :=
  box30308_12_gram16_run0_eq

def box30308_12_gram16 : Tree 12 := .close 27 0xb1a6b19461939163b47261524251312074b921a954b793b792b7b487b2a6a2b532b5b573875365bab3a896b7a3b753b7b597a2b6b276
private theorem box30308_12_gram16_checked : box30308_12_gram16.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box30308_12_gram16_run (by decide +kernel)

private def box30308_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram15_right.bind (run row30308Orientation.signs 13 0x724121b7b1974276b1a571959175425174b995b754b7b487b573))).map Grid.toRows)
private def box30308_12_gram17_run0 : Option (Grid 12) := box30308_12_gram17_run0Rows.map Grid.ofRows
private theorem box30308_12_gram17_run0_eq : (box30308_12_gram15_right.bind (run row30308Orientation.signs 13 0x724121b7b1974276b1a571959175425174b995b754b7b487b573)) = box30308_12_gram17_run0 := by decide +kernel

private theorem box30308_12_gram17_run : box30308_12_gram15_right.bind (run row30308Orientation.signs 13 0x724121b7b1974276b1a571959175425174b995b754b7b487b573) = box30308_12_gram17_run0 :=
  box30308_12_gram17_run0_eq

def box30308_12_gram17 : Tree 12 := .close 13 0x724121b7b1974276b1a571959175425174b995b754b7b487b573
private theorem box30308_12_gram17_checked : box30308_12_gram17.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box30308_12_gram17_run (by decide +kernel)

def box30308_12_gram15 : Tree 12 := .split 8 0x427665b364b863a886ba21bab3a8a3b7 7 11 (81044925914454) box30308_12_gram16 box30308_12_gram17
private theorem box30308_12_gram15_checked : box30308_12_gram15.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box30308_12_gram15_run box30308_12_gram15_left_eq box30308_12_gram15_right_eq box30308_12_gram16_checked box30308_12_gram17_checked

def box30308_12_gram13 : Tree 12 := .split 13 0x74b94297b487875353b792b7b5979276957396b793b763b7b276 10 11 (95538004748940) box30308_12_gram14 box30308_12_gram15
private theorem box30308_12_gram13_checked : box30308_12_gram13.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box30308_12_gram13_run box30308_12_gram13_left_eq box30308_12_gram13_right_eq box30308_12_gram14_checked box30308_12_gram15_checked

private def box30308_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram12_right.bind (run row30308Orientation.signs 30 0x76424271425174b964a964b842b721b754a74297b197b487b276927671b5b1a5b1a4b1947194917496b3b573875374b993b763b753b7b597b397b487))).map Grid.toRows)
private def box30308_12_gram18_run0 : Option (Grid 12) := box30308_12_gram18_run0Rows.map Grid.ofRows
private theorem box30308_12_gram18_run0_eq : (box30308_12_gram12_right.bind (run row30308Orientation.signs 30 0x76424271425174b964a964b842b721b754a74297b197b487b276927671b5b1a5b1a4b1947194917496b3b573875374b993b763b753b7b597b397b487)) = box30308_12_gram18_run0 := by decide +kernel

private theorem box30308_12_gram18_run : box30308_12_gram12_right.bind (run row30308Orientation.signs 30 0x76424271425174b964a964b842b721b754a74297b197b487b276927671b5b1a5b1a4b1947194917496b3b573875374b993b763b753b7b597b397b487) = box30308_12_gram18_run0 :=
  box30308_12_gram18_run0_eq

def box30308_12_gram18 : Tree 12 := .close 30 0x76424271425174b964a964b842b721b754a74297b197b487b276927671b5b1a5b1a4b1947194917496b3b573875374b993b763b753b7b597b397b487
private theorem box30308_12_gram18_checked : box30308_12_gram18.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box30308_12_gram18_run (by decide +kernel)

def box30308_12_gram12 : Tree 12 := .split 2 0x63a886ba 7 11 (91936278800453) box30308_12_gram13 box30308_12_gram18
private theorem box30308_12_gram12_checked : box30308_12_gram12.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box30308_12_gram12_run box30308_12_gram12_left_eq box30308_12_gram12_right_eq box30308_12_gram13_checked box30308_12_gram18_checked

def box30308_12_gram10 : Tree 12 := .split 3 0x957393b7b573 10 11 (73909542334549) box30308_12_gram11 box30308_12_gram12
private theorem box30308_12_gram10_checked : box30308_12_gram10.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box30308_12_gram10_run box30308_12_gram10_left_eq box30308_12_gram10_right_eq box30308_12_gram11_checked box30308_12_gram12_checked

def box30308_12_gram2 : Tree 12 := .split 4 0xb194a3b8b4a8b1a8 7 11 (70153573028455) box30308_12_gram3 box30308_12_gram10
private theorem box30308_12_gram2_checked : box30308_12_gram2.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box30308_12_gram2_run box30308_12_gram2_left_eq box30308_12_gram2_right_eq box30308_12_gram3_checked box30308_12_gram10_checked

private def box30308_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram1_right.bind (run row30308Orientation.signs 2 0xb4a9a2b6))).map Grid.toRows)
private def box30308_12_gram19_run0 : Option (Grid 12) := box30308_12_gram19_run0Rows.map Grid.ofRows
private theorem box30308_12_gram19_run0_eq : (box30308_12_gram1_right.bind (run row30308Orientation.signs 2 0xb4a9a2b6)) = box30308_12_gram19_run0 := by decide +kernel

private theorem box30308_12_gram19_run : box30308_12_gram1_right.bind (run row30308Orientation.signs 2 0xb4a9a2b6) = box30308_12_gram19_run0 :=
  box30308_12_gram19_run0_eq

private def box30308_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram19_run0 0 0 7 11 (70153573028455) false).map Grid.toRows)
private def box30308_12_gram19_left : Option (Grid 12) := box30308_12_gram19_leftRows.map Grid.ofRows
private theorem box30308_12_gram19_left_eq : splitChild? row30308Orientation.signs box30308_12_gram19_run0 0 0 7 11 (70153573028455) false = box30308_12_gram19_left := by decide +kernel

private def box30308_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram19_run0 0 0 7 11 (70153573028455) true).map Grid.toRows)
private def box30308_12_gram19_right : Option (Grid 12) := box30308_12_gram19_rightRows.map Grid.ofRows
private theorem box30308_12_gram19_right_eq : splitChild? row30308Orientation.signs box30308_12_gram19_run0 0 0 7 11 (70153573028455) true = box30308_12_gram19_right := by decide +kernel

private def box30308_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram19_left.bind (run row30308Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30308_12_gram20_run0 : Option (Grid 12) := box30308_12_gram20_run0Rows.map Grid.ofRows
private theorem box30308_12_gram20_run0_eq : (box30308_12_gram19_left.bind (run row30308Orientation.signs 1 0xb276)) = box30308_12_gram20_run0 := by decide +kernel

private theorem box30308_12_gram20_run : box30308_12_gram19_left.bind (run row30308Orientation.signs 1 0xb276) = box30308_12_gram20_run0 :=
  box30308_12_gram20_run0_eq

private def box30308_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram20_run0 0 0 10 11 (160423391992112) false).map Grid.toRows)
private def box30308_12_gram20_left : Option (Grid 12) := box30308_12_gram20_leftRows.map Grid.ofRows
private theorem box30308_12_gram20_left_eq : splitChild? row30308Orientation.signs box30308_12_gram20_run0 0 0 10 11 (160423391992112) false = box30308_12_gram20_left := by decide +kernel

private def box30308_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram20_run0 0 0 10 11 (160423391992112) true).map Grid.toRows)
private def box30308_12_gram20_right : Option (Grid 12) := box30308_12_gram20_rightRows.map Grid.ofRows
private theorem box30308_12_gram20_right_eq : splitChild? row30308Orientation.signs box30308_12_gram20_run0 0 0 10 11 (160423391992112) true = box30308_12_gram20_right := by decide +kernel

private def box30308_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram20_left.bind (run row30308Orientation.signs 3 0xb19491a4a4b8))).map Grid.toRows)
private def box30308_12_gram21_run0 : Option (Grid 12) := box30308_12_gram21_run0Rows.map Grid.ofRows
private theorem box30308_12_gram21_run0_eq : (box30308_12_gram20_left.bind (run row30308Orientation.signs 3 0xb19491a4a4b8)) = box30308_12_gram21_run0 := by decide +kernel

private theorem box30308_12_gram21_run : box30308_12_gram20_left.bind (run row30308Orientation.signs 3 0xb19491a4a4b8) = box30308_12_gram21_run0 :=
  box30308_12_gram21_run0_eq

private def box30308_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram21_run0 0 0 7 11 (48370867256456) false).map Grid.toRows)
private def box30308_12_gram21_left : Option (Grid 12) := box30308_12_gram21_leftRows.map Grid.ofRows
private theorem box30308_12_gram21_left_eq : splitChild? row30308Orientation.signs box30308_12_gram21_run0 0 0 7 11 (48370867256456) false = box30308_12_gram21_left := by decide +kernel

private def box30308_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram21_run0 0 0 7 11 (48370867256456) true).map Grid.toRows)
private def box30308_12_gram21_right : Option (Grid 12) := box30308_12_gram21_rightRows.map Grid.ofRows
private theorem box30308_12_gram21_right_eq : splitChild? row30308Orientation.signs box30308_12_gram21_run0 0 0 7 11 (48370867256456) true = box30308_12_gram21_right := by decide +kernel

private def box30308_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram21_left.bind (run row30308Orientation.signs 4 0x32b7b3a8a3b7b276))).map Grid.toRows)
private def box30308_12_gram22_run0 : Option (Grid 12) := box30308_12_gram22_run0Rows.map Grid.ofRows
private theorem box30308_12_gram22_run0_eq : (box30308_12_gram21_left.bind (run row30308Orientation.signs 4 0x32b7b3a8a3b7b276)) = box30308_12_gram22_run0 := by decide +kernel

private theorem box30308_12_gram22_run : box30308_12_gram21_left.bind (run row30308Orientation.signs 4 0x32b7b3a8a3b7b276) = box30308_12_gram22_run0 :=
  box30308_12_gram22_run0_eq

private def box30308_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram22_run0 0 0 10 11 (138794929577721) false).map Grid.toRows)
private def box30308_12_gram22_left : Option (Grid 12) := box30308_12_gram22_leftRows.map Grid.ofRows
private theorem box30308_12_gram22_left_eq : splitChild? row30308Orientation.signs box30308_12_gram22_run0 0 0 10 11 (138794929577721) false = box30308_12_gram22_left := by decide +kernel

private def box30308_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram22_run0 0 0 10 11 (138794929577721) true).map Grid.toRows)
private def box30308_12_gram22_right : Option (Grid 12) := box30308_12_gram22_rightRows.map Grid.ofRows
private theorem box30308_12_gram22_right_eq : splitChild? row30308Orientation.signs box30308_12_gram22_run0 0 0 10 11 (138794929577721) true = box30308_12_gram22_right := by decide +kernel

private def box30308_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram22_left.bind (run row30308Orientation.signs 16 0x3120321032b721b731a7b2a671b572a5b1a5312021bab1a8a3b7a2b7b5a7b5a6))).map Grid.toRows)
private def box30308_12_gram23_run0 : Option (Grid 12) := box30308_12_gram23_run0Rows.map Grid.ofRows
private theorem box30308_12_gram23_run0_eq : (box30308_12_gram22_left.bind (run row30308Orientation.signs 16 0x3120321032b721b731a7b2a671b572a5b1a5312021bab1a8a3b7a2b7b5a7b5a6)) = box30308_12_gram23_run0 := by decide +kernel

private theorem box30308_12_gram23_run : box30308_12_gram22_left.bind (run row30308Orientation.signs 16 0x3120321032b721b731a7b2a671b572a5b1a5312021bab1a8a3b7a2b7b5a7b5a6) = box30308_12_gram23_run0 :=
  box30308_12_gram23_run0_eq

def box30308_12_gram23 : Tree 12 := .close 16 0x3120321032b721b731a7b2a671b572a5b1a5312021bab1a8a3b7a2b7b5a7b5a6
private theorem box30308_12_gram23_checked : box30308_12_gram23.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box30308_12_gram23_run (by decide +kernel)

private def box30308_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram22_right.bind (run row30308Orientation.signs 31 0xb193b15331b2b1323270b1203120b5a691a4b19465b321b370b3b06360323120a4b893b763b732b7b5a691a4b07321bab4a9b1a9a4b8b3a8a3b7b5a7a2b6))).map Grid.toRows)
private def box30308_12_gram24_run0 : Option (Grid 12) := box30308_12_gram24_run0Rows.map Grid.ofRows
private theorem box30308_12_gram24_run0_eq : (box30308_12_gram22_right.bind (run row30308Orientation.signs 31 0xb193b15331b2b1323270b1203120b5a691a4b19465b321b370b3b06360323120a4b893b763b732b7b5a691a4b07321bab4a9b1a9a4b8b3a8a3b7b5a7a2b6)) = box30308_12_gram24_run0 := by decide +kernel

private theorem box30308_12_gram24_run : box30308_12_gram22_right.bind (run row30308Orientation.signs 31 0xb193b15331b2b1323270b1203120b5a691a4b19465b321b370b3b06360323120a4b893b763b732b7b5a691a4b07321bab4a9b1a9a4b8b3a8a3b7b5a7a2b6) = box30308_12_gram24_run0 :=
  box30308_12_gram24_run0_eq

def box30308_12_gram24 : Tree 12 := .close 31 0xb193b15331b2b1323270b1203120b5a691a4b19465b321b370b3b06360323120a4b893b763b732b7b5a691a4b07321bab4a9b1a9a4b8b3a8a3b7b5a7a2b6
private theorem box30308_12_gram24_checked : box30308_12_gram24.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box30308_12_gram24_run (by decide +kernel)

def box30308_12_gram22 : Tree 12 := .split 4 0x32b7b3a8a3b7b276 10 11 (138794929577721) box30308_12_gram23 box30308_12_gram24
private theorem box30308_12_gram22_checked : box30308_12_gram22.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box30308_12_gram22_run box30308_12_gram22_left_eq box30308_12_gram22_right_eq box30308_12_gram23_checked box30308_12_gram24_checked

private def box30308_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram21_right.bind (run row30308Orientation.signs 16 0x327065b39573706393b763b7b5979276b573957331a9b3a896b7a3b793b792b7))).map Grid.toRows)
private def box30308_12_gram25_run0 : Option (Grid 12) := box30308_12_gram25_run0Rows.map Grid.ofRows
private theorem box30308_12_gram25_run0_eq : (box30308_12_gram21_right.bind (run row30308Orientation.signs 16 0x327065b39573706393b763b7b5979276b573957331a9b3a896b7a3b793b792b7)) = box30308_12_gram25_run0 := by decide +kernel

private theorem box30308_12_gram25_run : box30308_12_gram21_right.bind (run row30308Orientation.signs 16 0x327065b39573706393b763b7b5979276b573957331a9b3a896b7a3b793b792b7) = box30308_12_gram25_run0 :=
  box30308_12_gram25_run0_eq

private def box30308_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram25_run0 0 0 10 11 (138794929577721) false).map Grid.toRows)
private def box30308_12_gram25_left : Option (Grid 12) := box30308_12_gram25_leftRows.map Grid.ofRows
private theorem box30308_12_gram25_left_eq : splitChild? row30308Orientation.signs box30308_12_gram25_run0 0 0 10 11 (138794929577721) false = box30308_12_gram25_left := by decide +kernel

private def box30308_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram25_run0 0 0 10 11 (138794929577721) true).map Grid.toRows)
private def box30308_12_gram25_right : Option (Grid 12) := box30308_12_gram25_rightRows.map Grid.ofRows
private theorem box30308_12_gram25_right_eq : splitChild? row30308Orientation.signs box30308_12_gram25_run0 0 0 10 11 (138794929577721) true = box30308_12_gram25_right := by decide +kernel

private def box30308_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram25_left.bind (run row30308Orientation.signs 4 0x63a8b1a586bab5a6))).map Grid.toRows)
private def box30308_12_gram26_run0 : Option (Grid 12) := box30308_12_gram26_run0Rows.map Grid.ofRows
private theorem box30308_12_gram26_run0_eq : (box30308_12_gram25_left.bind (run row30308Orientation.signs 4 0x63a8b1a586bab5a6)) = box30308_12_gram26_run0 := by decide +kernel

private theorem box30308_12_gram26_run : box30308_12_gram25_left.bind (run row30308Orientation.signs 4 0x63a8b1a586bab5a6) = box30308_12_gram26_run0 :=
  box30308_12_gram26_run0_eq

private def box30308_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram26_run0 0 0 7 11 (59262220142455) false).map Grid.toRows)
private def box30308_12_gram26_left : Option (Grid 12) := box30308_12_gram26_leftRows.map Grid.ofRows
private theorem box30308_12_gram26_left_eq : splitChild? row30308Orientation.signs box30308_12_gram26_run0 0 0 7 11 (59262220142455) false = box30308_12_gram26_left := by decide +kernel

private def box30308_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram26_run0 0 0 7 11 (59262220142455) true).map Grid.toRows)
private def box30308_12_gram26_right : Option (Grid 12) := box30308_12_gram26_rightRows.map Grid.ofRows
private theorem box30308_12_gram26_right_eq : splitChild? row30308Orientation.signs box30308_12_gram26_run0 0 0 7 11 (59262220142455) true = box30308_12_gram26_right := by decide +kernel

private def box30308_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram26_left.bind (run row30308Orientation.signs 24 0xb13232b121303120321031ba21bab194b19391636152312021ba31a996b765b793b763b732b7b5976197a2b6b27671b3))).map Grid.toRows)
private def box30308_12_gram27_run0 : Option (Grid 12) := box30308_12_gram27_run0Rows.map Grid.ofRows
private theorem box30308_12_gram27_run0_eq : (box30308_12_gram26_left.bind (run row30308Orientation.signs 24 0xb13232b121303120321031ba21bab194b19391636152312021ba31a996b765b793b763b732b7b5976197a2b6b27671b3)) = box30308_12_gram27_run0 := by decide +kernel

private theorem box30308_12_gram27_run : box30308_12_gram26_left.bind (run row30308Orientation.signs 24 0xb13232b121303120321031ba21bab194b19391636152312021ba31a996b765b793b763b732b7b5976197a2b6b27671b3) = box30308_12_gram27_run0 :=
  box30308_12_gram27_run0_eq

def box30308_12_gram27 : Tree 12 := .close 24 0xb13232b121303120321031ba21bab194b19391636152312021ba31a996b765b793b763b732b7b5976197a2b6b27671b3
private theorem box30308_12_gram27_checked : box30308_12_gram27.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box30308_12_gram27_run (by decide +kernel)

private def box30308_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram26_right.bind (run row30308Orientation.signs 28 0x613232b121303120321061ba21ba61a96197319632b5b19471b3b19391636152312031a921a9b3a896b765b7a3b793b792b732b7b597b573))).map Grid.toRows)
private def box30308_12_gram28_run0 : Option (Grid 12) := box30308_12_gram28_run0Rows.map Grid.ofRows
private theorem box30308_12_gram28_run0_eq : (box30308_12_gram26_right.bind (run row30308Orientation.signs 28 0x613232b121303120321061ba21ba61a96197319632b5b19471b3b19391636152312031a921a9b3a896b765b7a3b793b792b732b7b597b573)) = box30308_12_gram28_run0 := by decide +kernel

private theorem box30308_12_gram28_run : box30308_12_gram26_right.bind (run row30308Orientation.signs 28 0x613232b121303120321061ba21ba61a96197319632b5b19471b3b19391636152312031a921a9b3a896b765b7a3b793b792b732b7b597b573) = box30308_12_gram28_run0 :=
  box30308_12_gram28_run0_eq

def box30308_12_gram28 : Tree 12 := .close 28 0x613232b121303120321061ba21ba61a96197319632b5b19471b3b19391636152312031a921a9b3a896b765b7a3b793b792b732b7b597b573
private theorem box30308_12_gram28_checked : box30308_12_gram28.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box30308_12_gram28_run (by decide +kernel)

def box30308_12_gram26 : Tree 12 := .split 4 0x63a8b1a586bab5a6 7 11 (59262220142455) box30308_12_gram27 box30308_12_gram28
private theorem box30308_12_gram26_checked : box30308_12_gram26.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box30308_12_gram26_run box30308_12_gram26_left_eq box30308_12_gram26_right_eq box30308_12_gram27_checked box30308_12_gram28_checked

private def box30308_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram25_right.bind (run row30308Orientation.signs 21 0x913292a13291923121303120321031a921a993b732b591a492b3b573312021a9a4b8b3a8a3b7b5a7a2b6))).map Grid.toRows)
private def box30308_12_gram29_run0 : Option (Grid 12) := box30308_12_gram29_run0Rows.map Grid.ofRows
private theorem box30308_12_gram29_run0_eq : (box30308_12_gram25_right.bind (run row30308Orientation.signs 21 0x913292a13291923121303120321031a921a993b732b591a492b3b573312021a9a4b8b3a8a3b7b5a7a2b6)) = box30308_12_gram29_run0 := by decide +kernel

private theorem box30308_12_gram29_run : box30308_12_gram25_right.bind (run row30308Orientation.signs 21 0x913292a13291923121303120321031a921a993b732b591a492b3b573312021a9a4b8b3a8a3b7b5a7a2b6) = box30308_12_gram29_run0 :=
  box30308_12_gram29_run0_eq

def box30308_12_gram29 : Tree 12 := .close 21 0x913292a13291923121303120321031a921a993b732b591a492b3b573312021a9a4b8b3a8a3b7b5a7a2b6
private theorem box30308_12_gram29_checked : box30308_12_gram29.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box30308_12_gram29_run (by decide +kernel)

def box30308_12_gram25 : Tree 12 := .split 16 0x327065b39573706393b763b7b5979276b573957331a9b3a896b7a3b793b792b7 10 11 (138794929577721) box30308_12_gram26 box30308_12_gram29
private theorem box30308_12_gram25_checked : box30308_12_gram25.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box30308_12_gram25_run box30308_12_gram25_left_eq box30308_12_gram25_right_eq box30308_12_gram26_checked box30308_12_gram29_checked

def box30308_12_gram21 : Tree 12 := .split 3 0xb19491a4a4b8 7 11 (48370867256456) box30308_12_gram22 box30308_12_gram25
private theorem box30308_12_gram21_checked : box30308_12_gram21.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box30308_12_gram21_run box30308_12_gram21_left_eq box30308_12_gram21_right_eq box30308_12_gram22_checked box30308_12_gram25_checked

private def box30308_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram20_right.bind (run row30308Orientation.signs 11 0x3270b19470323270b1a991a4a4b8b573b4a9b3a8a3b7))).map Grid.toRows)
private def box30308_12_gram30_run0 : Option (Grid 12) := box30308_12_gram30_run0Rows.map Grid.ofRows
private theorem box30308_12_gram30_run0_eq : (box30308_12_gram20_right.bind (run row30308Orientation.signs 11 0x3270b19470323270b1a991a4a4b8b573b4a9b3a8a3b7)) = box30308_12_gram30_run0 := by decide +kernel

private theorem box30308_12_gram30_run : box30308_12_gram20_right.bind (run row30308Orientation.signs 11 0x3270b19470323270b1a991a4a4b8b573b4a9b3a8a3b7) = box30308_12_gram30_run0 :=
  box30308_12_gram30_run0_eq

private def box30308_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram30_run0 0 0 7 11 (48370867256456) false).map Grid.toRows)
private def box30308_12_gram30_left : Option (Grid 12) := box30308_12_gram30_leftRows.map Grid.ofRows
private theorem box30308_12_gram30_left_eq : splitChild? row30308Orientation.signs box30308_12_gram30_run0 0 0 7 11 (48370867256456) false = box30308_12_gram30_left := by decide +kernel

private def box30308_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram30_run0 0 0 7 11 (48370867256456) true).map Grid.toRows)
private def box30308_12_gram30_right : Option (Grid 12) := box30308_12_gram30_rightRows.map Grid.ofRows
private theorem box30308_12_gram30_right_eq : splitChild? row30308Orientation.signs box30308_12_gram30_run0 0 0 7 11 (48370867256456) true = box30308_12_gram30_right := by decide +kernel

private def box30308_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram30_left.bind (run row30308Orientation.signs 32 0xb2313210b19771b631b6b1a631b521b5b19461b3916361526391b5313120b1a632b5b19465b361b321b391636152b132b531312021b3b15232703120b19465b321b3706360323270312053a732b591a421b3706360323120b1a9a9b796b793b763b732b721b7b5a7b276))).map Grid.toRows)
private def box30308_12_gram31_run0 : Option (Grid 12) := box30308_12_gram31_run0Rows.map Grid.ofRows
private theorem box30308_12_gram31_run0_eq : (box30308_12_gram30_left.bind (run row30308Orientation.signs 32 0xb2313210b19771b631b6b1a631b521b5b19461b3916361526391b5313120b1a632b5b19465b361b321b391636152b132b531312021b3b15232703120b19465b321b3706360323270312053a732b591a421b3706360323120b1a9a9b796b793b763b732b721b7b5a7b276)) = box30308_12_gram31_run0 := by decide +kernel

private def box30308_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram31_run0.bind (run row30308Orientation.signs 21 0xb2313210b19771b631b6b1a631b521b5b19461b3916361526391b5313120b1a632b5b19465b361b321b3))).map Grid.toRows)
private def box30308_12_gram31_run32 : Option (Grid 12) := box30308_12_gram31_run32Rows.map Grid.ofRows
private theorem box30308_12_gram31_run32_eq : (box30308_12_gram31_run0.bind (run row30308Orientation.signs 21 0xb2313210b19771b631b6b1a631b521b5b19461b3916361526391b5313120b1a632b5b19465b361b321b3)) = box30308_12_gram31_run32 := by decide +kernel

private theorem box30308_12_gram31_run : box30308_12_gram30_left.bind (run row30308Orientation.signs 53 0xb2313210b19771b631b6b1a631b521b5b19461b3916361526391b5313120b1a632b5b19465b361b321b391636152b132b531312021b3b15232703120b19465b321b3706360323270312053a732b591a421b3706360323120b1a9a9b796b793b763b732b721b7b5a7b276) = box30308_12_gram31_run32 :=
  run_from_eq row30308Orientation.signs 32 21 0xb2313210b19771b631b6b1a631b521b5b19461b3916361526391b5313120b1a632b5b19465b361b321b391636152b132b531312021b3b15232703120b19465b321b3706360323270312053a732b591a421b3706360323120b1a9a9b796b793b763b732b721b7b5a7b276 box30308_12_gram31_run0_eq (box30308_12_gram31_run32_eq)

def box30308_12_gram31 : Tree 12 := .close 53 0xb2313210b19771b631b6b1a631b521b5b19461b3916361526391b5313120b1a632b5b19465b361b321b391636152b132b531312021b3b15232703120b19465b321b3706360323270312053a732b591a421b3706360323120b1a9a9b796b793b763b732b721b7b5a7b276
private theorem box30308_12_gram31_checked : box30308_12_gram31.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box30308_12_gram31_run (by decide +kernel)

private def box30308_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram30_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_12_gram32_run0 : Option (Grid 12) := box30308_12_gram32_run0Rows.map Grid.ofRows
private theorem box30308_12_gram32_run0_eq : (box30308_12_gram30_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_12_gram32_run0 := by decide +kernel

private theorem box30308_12_gram32_run : box30308_12_gram30_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_12_gram32_run0 :=
  box30308_12_gram32_run0_eq

def box30308_12_gram32 : Tree 12 := .close 1 0xb0a7
private theorem box30308_12_gram32_checked : box30308_12_gram32.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box30308_12_gram32_run (by decide +kernel)

def box30308_12_gram30 : Tree 12 := .split 11 0x3270b19470323270b1a991a4a4b8b573b4a9b3a8a3b7 7 11 (48370867256456) box30308_12_gram31 box30308_12_gram32
private theorem box30308_12_gram30_checked : box30308_12_gram30.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box30308_12_gram30_run box30308_12_gram30_left_eq box30308_12_gram30_right_eq box30308_12_gram31_checked box30308_12_gram32_checked

def box30308_12_gram20 : Tree 12 := .split 1 0xb276 10 11 (160423391992112) box30308_12_gram21 box30308_12_gram30
private theorem box30308_12_gram20_checked : box30308_12_gram20.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box30308_12_gram20_run box30308_12_gram20_left_eq box30308_12_gram20_right_eq box30308_12_gram21_checked box30308_12_gram30_checked

private def box30308_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram19_right.bind (run row30308Orientation.signs 12 0xb19491a474b9a4b886b7b487ba73875353a7a3b763b7b5a7))).map Grid.toRows)
private def box30308_12_gram33_run0 : Option (Grid 12) := box30308_12_gram33_run0Rows.map Grid.ofRows
private theorem box30308_12_gram33_run0_eq : (box30308_12_gram19_right.bind (run row30308Orientation.signs 12 0xb19491a474b9a4b886b7b487ba73875353a7a3b763b7b5a7)) = box30308_12_gram33_run0 := by decide +kernel

private theorem box30308_12_gram33_run : box30308_12_gram19_right.bind (run row30308Orientation.signs 12 0xb19491a474b9a4b886b7b487ba73875353a7a3b763b7b5a7) = box30308_12_gram33_run0 :=
  box30308_12_gram33_run0_eq

private def box30308_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram33_run0 0 0 10 11 (141558613601457) false).map Grid.toRows)
private def box30308_12_gram33_left : Option (Grid 12) := box30308_12_gram33_leftRows.map Grid.ofRows
private theorem box30308_12_gram33_left_eq : splitChild? row30308Orientation.signs box30308_12_gram33_run0 0 0 10 11 (141558613601457) false = box30308_12_gram33_left := by decide +kernel

private def box30308_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram33_run0 0 0 10 11 (141558613601457) true).map Grid.toRows)
private def box30308_12_gram33_right : Option (Grid 12) := box30308_12_gram33_rightRows.map Grid.ofRows
private theorem box30308_12_gram33_right_eq : splitChild? row30308Orientation.signs box30308_12_gram33_run0 0 0 10 11 (141558613601457) true = box30308_12_gram33_right := by decide +kernel

private def box30308_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram33_left.bind (run row30308Orientation.signs 12 0x927696b395b364b863a893b7b1a565b3b57386bab3a863a8))).map Grid.toRows)
private def box30308_12_gram34_run0 : Option (Grid 12) := box30308_12_gram34_run0Rows.map Grid.ofRows
private theorem box30308_12_gram34_run0_eq : (box30308_12_gram33_left.bind (run row30308Orientation.signs 12 0x927696b395b364b863a893b7b1a565b3b57386bab3a863a8)) = box30308_12_gram34_run0 := by decide +kernel

private theorem box30308_12_gram34_run : box30308_12_gram33_left.bind (run row30308Orientation.signs 12 0x927696b395b364b863a893b7b1a565b3b57386bab3a863a8) = box30308_12_gram34_run0 :=
  box30308_12_gram34_run0_eq

private def box30308_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram34_run0 0 0 7 11 (91936278800453) false).map Grid.toRows)
private def box30308_12_gram34_left : Option (Grid 12) := box30308_12_gram34_leftRows.map Grid.ofRows
private theorem box30308_12_gram34_left_eq : splitChild? row30308Orientation.signs box30308_12_gram34_run0 0 0 7 11 (91936278800453) false = box30308_12_gram34_left := by decide +kernel

private def box30308_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_12_gram34_run0 0 0 7 11 (91936278800453) true).map Grid.toRows)
private def box30308_12_gram34_right : Option (Grid 12) := box30308_12_gram34_rightRows.map Grid.ofRows
private theorem box30308_12_gram34_right_eq : splitChild? row30308Orientation.signs box30308_12_gram34_run0 0 0 7 11 (91936278800453) true = box30308_12_gram34_right := by decide +kernel

private def box30308_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram34_left.bind (run row30308Orientation.signs 19 0x9175916461727162647161a921b7619771b5719596b3615221a995b793b763b792b7b597b276))).map Grid.toRows)
private def box30308_12_gram35_run0 : Option (Grid 12) := box30308_12_gram35_run0Rows.map Grid.ofRows
private theorem box30308_12_gram35_run0_eq : (box30308_12_gram34_left.bind (run row30308Orientation.signs 19 0x9175916461727162647161a921b7619771b5719596b3615221a995b793b763b792b7b597b276)) = box30308_12_gram35_run0 := by decide +kernel

private theorem box30308_12_gram35_run : box30308_12_gram34_left.bind (run row30308Orientation.signs 19 0x9175916461727162647161a921b7619771b5719596b3615221a995b793b763b792b7b597b276) = box30308_12_gram35_run0 :=
  box30308_12_gram35_run0_eq

def box30308_12_gram35 : Tree 12 := .close 19 0x9175916461727162647161a921b7619771b5719596b3615221a995b793b763b792b7b597b276
private theorem box30308_12_gram35_checked : box30308_12_gram35.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box30308_12_gram35_run (by decide +kernel)

private def box30308_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram34_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_12_gram36_run0 : Option (Grid 12) := box30308_12_gram36_run0Rows.map Grid.ofRows
private theorem box30308_12_gram36_run0_eq : (box30308_12_gram34_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_12_gram36_run0 := by decide +kernel

private theorem box30308_12_gram36_run : box30308_12_gram34_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_12_gram36_run0 :=
  box30308_12_gram36_run0_eq

def box30308_12_gram36 : Tree 12 := .close 1 0xb0a7
private theorem box30308_12_gram36_checked : box30308_12_gram36.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box30308_12_gram36_run (by decide +kernel)

def box30308_12_gram34 : Tree 12 := .split 12 0x927696b395b364b863a893b7b1a565b3b57386bab3a863a8 7 11 (91936278800453) box30308_12_gram35 box30308_12_gram36
private theorem box30308_12_gram34_checked : box30308_12_gram34.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box30308_12_gram34_run box30308_12_gram34_left_eq box30308_12_gram34_right_eq box30308_12_gram35_checked box30308_12_gram36_checked

private def box30308_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram33_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_12_gram37_run0 : Option (Grid 12) := box30308_12_gram37_run0Rows.map Grid.ofRows
private theorem box30308_12_gram37_run0_eq : (box30308_12_gram33_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_12_gram37_run0 := by decide +kernel

private theorem box30308_12_gram37_run : box30308_12_gram33_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_12_gram37_run0 :=
  box30308_12_gram37_run0_eq

def box30308_12_gram37 : Tree 12 := .close 1 0xb0a7
private theorem box30308_12_gram37_checked : box30308_12_gram37.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box30308_12_gram37_run (by decide +kernel)

def box30308_12_gram33 : Tree 12 := .split 12 0xb19491a474b9a4b886b7b487ba73875353a7a3b763b7b5a7 10 11 (141558613601457) box30308_12_gram34 box30308_12_gram37
private theorem box30308_12_gram33_checked : box30308_12_gram33.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box30308_12_gram33_run box30308_12_gram33_left_eq box30308_12_gram33_right_eq box30308_12_gram34_checked box30308_12_gram37_checked

def box30308_12_gram19 : Tree 12 := .split 2 0xb4a9a2b6 7 11 (70153573028455) box30308_12_gram20 box30308_12_gram33
private theorem box30308_12_gram19_checked : box30308_12_gram19.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box30308_12_gram19_run box30308_12_gram19_left_eq box30308_12_gram19_right_eq box30308_12_gram20_checked box30308_12_gram33_checked

def box30308_12_gram1 : Tree 12 := .split 0 0x0 10 11 (117166467163331) box30308_12_gram2 box30308_12_gram19
private theorem box30308_12_gram1_checked : box30308_12_gram1.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30308_12_gram1_run box30308_12_gram1_left_eq box30308_12_gram1_right_eq box30308_12_gram2_checked box30308_12_gram19_checked

private def box30308_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_12_gram0_right.bind (run row30308Orientation.signs 1 0xb397))).map Grid.toRows)
private def box30308_12_gram38_run0 : Option (Grid 12) := box30308_12_gram38_run0Rows.map Grid.ofRows
private theorem box30308_12_gram38_run0_eq : (box30308_12_gram0_right.bind (run row30308Orientation.signs 1 0xb397)) = box30308_12_gram38_run0 := by decide +kernel

private theorem box30308_12_gram38_run : box30308_12_gram0_right.bind (run row30308Orientation.signs 1 0xb397) = box30308_12_gram38_run0 :=
  box30308_12_gram38_run0_eq

def box30308_12_gram38 : Tree 12 := .close 1 0xb397
private theorem box30308_12_gram38_checked : box30308_12_gram38.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box30308_12_gram38_run (by decide +kernel)

def box30308_12_gram0 : Tree 12 := .split 6 0xba76a27691a4875321536572 7 11 (113718984572452) box30308_12_gram1 box30308_12_gram38
private theorem box30308_12_gram0_checked : box30308_12_gram0.checkToFrom row30308Orientation.signs (fun _ => false) box30308_12_start = true :=
  Tree.checkToFrom_split_eq box30308_12_gram0_run box30308_12_gram0_left_eq box30308_12_gram0_right_eq box30308_12_gram1_checked box30308_12_gram38_checked

def box30308_12 : CoherenceTree 12 := .box box30308_12_gram0

theorem box30308_12_checked : box30308_12.withAngles row30308Pattern row30308Orientation.signs row30308Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30308Pattern) (s := row30308Orientation.signs) (cuts := row30308Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30308_12_gram0)
    box30308_12_start_eq box30308_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
