module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27924 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27924_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27924Pattern row27924Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27924_1_start : Option (Grid 12) := box27924_1_startRows.map Grid.ofRows
private theorem box27924_1_start_eq : (some (angleStart row27924Pattern row27924Cuts (204157319045446, 204526754952379))) = box27924_1_start := by decide +kernel

private def box27924_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_start.bind (run row27924Orientation.signs 5 0x3210a0412150a184b093))).map Grid.toRows)
private def box27924_1_gram0_run0 : Option (Grid 12) := box27924_1_gram0_run0Rows.map Grid.ofRows
private theorem box27924_1_gram0_run0_eq : (box27924_1_start.bind (run row27924Orientation.signs 5 0x3210a0412150a184b093)) = box27924_1_gram0_run0 := by decide +kernel

private theorem box27924_1_gram0_run : box27924_1_start.bind (run row27924Orientation.signs 5 0x3210a0412150a184b093) = box27924_1_gram0_run0 :=
  box27924_1_gram0_run0_eq

private def box27924_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram0_run0 0 0 1 7 (-109603744591010) false).map Grid.toRows)
private def box27924_1_gram0_left : Option (Grid 12) := box27924_1_gram0_leftRows.map Grid.ofRows
private theorem box27924_1_gram0_left_eq : splitChild? row27924Orientation.signs box27924_1_gram0_run0 0 0 1 7 (-109603744591010) false = box27924_1_gram0_left := by decide +kernel

private def box27924_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram0_run0 0 0 1 7 (-109603744591010) true).map Grid.toRows)
private def box27924_1_gram0_right : Option (Grid 12) := box27924_1_gram0_rightRows.map Grid.ofRows
private theorem box27924_1_gram0_right_eq : splitChild? row27924Orientation.signs box27924_1_gram0_run0 0 0 1 7 (-109603744591010) true = box27924_1_gram0_right := by decide +kernel

private theorem box27924_1_gram1_run : box27924_1_gram0_left.bind (run row27924Orientation.signs 0 0x0) = box27924_1_gram0_left :=
  run_from_zero row27924Orientation.signs 0 box27924_1_gram0_left

private def box27924_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram0_left 0 0 3 7 (82113814793138) false).map Grid.toRows)
private def box27924_1_gram1_left : Option (Grid 12) := box27924_1_gram1_leftRows.map Grid.ofRows
private theorem box27924_1_gram1_left_eq : splitChild? row27924Orientation.signs box27924_1_gram0_left 0 0 3 7 (82113814793138) false = box27924_1_gram1_left := by decide +kernel

private def box27924_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram0_left 0 0 3 7 (82113814793138) true).map Grid.toRows)
private def box27924_1_gram1_right : Option (Grid 12) := box27924_1_gram1_rightRows.map Grid.ofRows
private theorem box27924_1_gram1_right_eq : splitChild? row27924Orientation.signs box27924_1_gram0_left 0 0 3 7 (82113814793138) true = box27924_1_gram1_right := by decide +kernel

private theorem box27924_1_gram2_run : box27924_1_gram1_left.bind (run row27924Orientation.signs 0 0x0) = box27924_1_gram1_left :=
  run_from_zero row27924Orientation.signs 0 box27924_1_gram1_left

private def box27924_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram1_left 0 0 1 7 (-157065249771695) false).map Grid.toRows)
private def box27924_1_gram2_left : Option (Grid 12) := box27924_1_gram2_leftRows.map Grid.ofRows
private theorem box27924_1_gram2_left_eq : splitChild? row27924Orientation.signs box27924_1_gram1_left 0 0 1 7 (-157065249771695) false = box27924_1_gram2_left := by decide +kernel

private def box27924_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram1_left 0 0 1 7 (-157065249771695) true).map Grid.toRows)
private def box27924_1_gram2_right : Option (Grid 12) := box27924_1_gram2_rightRows.map Grid.ofRows
private theorem box27924_1_gram2_right_eq : splitChild? row27924Orientation.signs box27924_1_gram1_left 0 0 1 7 (-157065249771695) true = box27924_1_gram2_right := by decide +kernel

private def box27924_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram2_left.bind (run row27924Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27924_1_gram3_run0 : Option (Grid 12) := box27924_1_gram3_run0Rows.map Grid.ofRows
private theorem box27924_1_gram3_run0_eq : (box27924_1_gram2_left.bind (run row27924Orientation.signs 2 0x31203271)) = box27924_1_gram3_run0 := by decide +kernel

private theorem box27924_1_gram3_run : box27924_1_gram2_left.bind (run row27924Orientation.signs 2 0x31203271) = box27924_1_gram3_run0 :=
  box27924_1_gram3_run0_eq

def box27924_1_gram3 : Tree 12 := .close 2 0x31203271
private theorem box27924_1_gram3_checked : box27924_1_gram3.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27924_1_gram3_run (by decide +kernel)

private theorem box27924_1_gram4_run : box27924_1_gram2_right.bind (run row27924Orientation.signs 0 0x0) = box27924_1_gram2_right :=
  run_from_zero row27924Orientation.signs 0 box27924_1_gram2_right

private def box27924_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram2_right 0 0 3 7 (48397274511389) false).map Grid.toRows)
private def box27924_1_gram4_left : Option (Grid 12) := box27924_1_gram4_leftRows.map Grid.ofRows
private theorem box27924_1_gram4_left_eq : splitChild? row27924Orientation.signs box27924_1_gram2_right 0 0 3 7 (48397274511389) false = box27924_1_gram4_left := by decide +kernel

private def box27924_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram2_right 0 0 3 7 (48397274511389) true).map Grid.toRows)
private def box27924_1_gram4_right : Option (Grid 12) := box27924_1_gram4_rightRows.map Grid.ofRows
private theorem box27924_1_gram4_right_eq : splitChild? row27924Orientation.signs box27924_1_gram2_right 0 0 3 7 (48397274511389) true = box27924_1_gram4_right := by decide +kernel

private def box27924_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram4_left.bind (run row27924Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27924_1_gram5_run0 : Option (Grid 12) := box27924_1_gram5_run0Rows.map Grid.ofRows
private theorem box27924_1_gram5_run0_eq : (box27924_1_gram4_left.bind (run row27924Orientation.signs 1 0xb753)) = box27924_1_gram5_run0 := by decide +kernel

private theorem box27924_1_gram5_run : box27924_1_gram4_left.bind (run row27924Orientation.signs 1 0xb753) = box27924_1_gram5_run0 :=
  box27924_1_gram5_run0_eq

private def box27924_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram5_run0 0 0 1 7 (-133334497181353) false).map Grid.toRows)
private def box27924_1_gram5_left : Option (Grid 12) := box27924_1_gram5_leftRows.map Grid.ofRows
private theorem box27924_1_gram5_left_eq : splitChild? row27924Orientation.signs box27924_1_gram5_run0 0 0 1 7 (-133334497181353) false = box27924_1_gram5_left := by decide +kernel

private def box27924_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram5_run0 0 0 1 7 (-133334497181353) true).map Grid.toRows)
private def box27924_1_gram5_right : Option (Grid 12) := box27924_1_gram5_rightRows.map Grid.ofRows
private theorem box27924_1_gram5_right_eq : splitChild? row27924Orientation.signs box27924_1_gram5_run0 0 0 1 7 (-133334497181353) true = box27924_1_gram5_right := by decide +kernel

private def box27924_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram5_left.bind (run row27924Orientation.signs 9 0xa2812130321021303210b175217382713271))).map Grid.toRows)
private def box27924_1_gram6_run0 : Option (Grid 12) := box27924_1_gram6_run0Rows.map Grid.ofRows
private theorem box27924_1_gram6_run0_eq : (box27924_1_gram5_left.bind (run row27924Orientation.signs 9 0xa2812130321021303210b175217382713271)) = box27924_1_gram6_run0 := by decide +kernel

private theorem box27924_1_gram6_run : box27924_1_gram5_left.bind (run row27924Orientation.signs 9 0xa2812130321021303210b175217382713271) = box27924_1_gram6_run0 :=
  box27924_1_gram6_run0_eq

private def box27924_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram6_run0 0 0 3 7 (31539004370514) false).map Grid.toRows)
private def box27924_1_gram6_left : Option (Grid 12) := box27924_1_gram6_leftRows.map Grid.ofRows
private theorem box27924_1_gram6_left_eq : splitChild? row27924Orientation.signs box27924_1_gram6_run0 0 0 3 7 (31539004370514) false = box27924_1_gram6_left := by decide +kernel

private def box27924_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram6_run0 0 0 3 7 (31539004370514) true).map Grid.toRows)
private def box27924_1_gram6_right : Option (Grid 12) := box27924_1_gram6_rightRows.map Grid.ofRows
private theorem box27924_1_gram6_right_eq : splitChild? row27924Orientation.signs box27924_1_gram6_run0 0 0 3 7 (31539004370514) true = box27924_1_gram6_right := by decide +kernel

private def box27924_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram6_left.bind (run row27924Orientation.signs 14 0x321021a832b7a2b6b2a6b273b753ba815321b3979783b8735273b753))).map Grid.toRows)
private def box27924_1_gram7_run0 : Option (Grid 12) := box27924_1_gram7_run0Rows.map Grid.ofRows
private theorem box27924_1_gram7_run0_eq : (box27924_1_gram6_left.bind (run row27924Orientation.signs 14 0x321021a832b7a2b6b2a6b273b753ba815321b3979783b8735273b753)) = box27924_1_gram7_run0 := by decide +kernel

private theorem box27924_1_gram7_run : box27924_1_gram6_left.bind (run row27924Orientation.signs 14 0x321021a832b7a2b6b2a6b273b753ba815321b3979783b8735273b753) = box27924_1_gram7_run0 :=
  box27924_1_gram7_run0_eq

def box27924_1_gram7 : Tree 12 := .close 14 0x321021a832b7a2b6b2a6b273b753ba815321b3979783b8735273b753
private theorem box27924_1_gram7_checked : box27924_1_gram7.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box27924_1_gram7_run (by decide +kernel)

private def box27924_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram6_right.bind (run row27924Orientation.signs 16 0xb2a6b273b753a2815321ba9021303210b397a08497838273b073807332717031))).map Grid.toRows)
private def box27924_1_gram8_run0 : Option (Grid 12) := box27924_1_gram8_run0Rows.map Grid.ofRows
private theorem box27924_1_gram8_run0_eq : (box27924_1_gram6_right.bind (run row27924Orientation.signs 16 0xb2a6b273b753a2815321ba9021303210b397a08497838273b073807332717031)) = box27924_1_gram8_run0 := by decide +kernel

private theorem box27924_1_gram8_run : box27924_1_gram6_right.bind (run row27924Orientation.signs 16 0xb2a6b273b753a2815321ba9021303210b397a08497838273b073807332717031) = box27924_1_gram8_run0 :=
  box27924_1_gram8_run0_eq

def box27924_1_gram8 : Tree 12 := .close 16 0xb2a6b273b753a2815321ba9021303210b397a08497838273b073807332717031
private theorem box27924_1_gram8_checked : box27924_1_gram8.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box27924_1_gram8_run (by decide +kernel)

def box27924_1_gram6 : Tree 12 := .split 9 0xa2812130321021303210b175217382713271 3 7 (31539004370514) box27924_1_gram7 box27924_1_gram8
private theorem box27924_1_gram6_checked : box27924_1_gram6.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box27924_1_gram6_run box27924_1_gram6_left_eq box27924_1_gram6_right_eq box27924_1_gram7_checked box27924_1_gram8_checked

private def box27924_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram5_right.bind (run row27924Orientation.signs 6 0x5341b1754371a54143755471))).map Grid.toRows)
private def box27924_1_gram9_run0 : Option (Grid 12) := box27924_1_gram9_run0Rows.map Grid.ofRows
private theorem box27924_1_gram9_run0_eq : (box27924_1_gram5_right.bind (run row27924Orientation.signs 6 0x5341b1754371a54143755471)) = box27924_1_gram9_run0 := by decide +kernel

private theorem box27924_1_gram9_run : box27924_1_gram5_right.bind (run row27924Orientation.signs 6 0x5341b1754371a54143755471) = box27924_1_gram9_run0 :=
  box27924_1_gram9_run0_eq

private def box27924_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram9_run0 0 0 3 7 (31539004370514) false).map Grid.toRows)
private def box27924_1_gram9_left : Option (Grid 12) := box27924_1_gram9_leftRows.map Grid.ofRows
private theorem box27924_1_gram9_left_eq : splitChild? row27924Orientation.signs box27924_1_gram9_run0 0 0 3 7 (31539004370514) false = box27924_1_gram9_left := by decide +kernel

private def box27924_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram9_run0 0 0 3 7 (31539004370514) true).map Grid.toRows)
private def box27924_1_gram9_right : Option (Grid 12) := box27924_1_gram9_rightRows.map Grid.ofRows
private theorem box27924_1_gram9_right_eq : splitChild? row27924Orientation.signs box27924_1_gram9_run0 0 0 3 7 (31539004370514) true = box27924_1_gram9_right := by decide +kernel

private def box27924_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram9_left.bind (run row27924Orientation.signs 32 0x21a8a2b6a174a793b27382732173a35282a13210a5b921a8a2b6b273b75382a1ba815341b397a2b64375b8739573b2732173b753ba8153413270b3979783b873b75343717031))).map Grid.toRows)
private def box27924_1_gram10_run0 : Option (Grid 12) := box27924_1_gram10_run0Rows.map Grid.ofRows
private theorem box27924_1_gram10_run0_eq : (box27924_1_gram9_left.bind (run row27924Orientation.signs 32 0x21a8a2b6a174a793b27382732173a35282a13210a5b921a8a2b6b273b75382a1ba815341b397a2b64375b8739573b2732173b753ba8153413270b3979783b873b75343717031)) = box27924_1_gram10_run0 := by decide +kernel

private def box27924_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram10_run0.bind (run row27924Orientation.signs 3 0x21a8a2b6a174))).map Grid.toRows)
private def box27924_1_gram10_run32 : Option (Grid 12) := box27924_1_gram10_run32Rows.map Grid.ofRows
private theorem box27924_1_gram10_run32_eq : (box27924_1_gram10_run0.bind (run row27924Orientation.signs 3 0x21a8a2b6a174)) = box27924_1_gram10_run32 := by decide +kernel

private theorem box27924_1_gram10_run : box27924_1_gram9_left.bind (run row27924Orientation.signs 35 0x21a8a2b6a174a793b27382732173a35282a13210a5b921a8a2b6b273b75382a1ba815341b397a2b64375b8739573b2732173b753ba8153413270b3979783b873b75343717031) = box27924_1_gram10_run32 :=
  run_from_eq row27924Orientation.signs 32 3 0x21a8a2b6a174a793b27382732173a35282a13210a5b921a8a2b6b273b75382a1ba815341b397a2b64375b8739573b2732173b753ba8153413270b3979783b873b75343717031 box27924_1_gram10_run0_eq (box27924_1_gram10_run32_eq)

def box27924_1_gram10 : Tree 12 := .close 35 0x21a8a2b6a174a793b27382732173a35282a13210a5b921a8a2b6b273b75382a1ba815341b397a2b64375b8739573b2732173b753ba8153413270b3979783b873b75343717031
private theorem box27924_1_gram10_checked : box27924_1_gram10.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box27924_1_gram10_run (by decide +kernel)

private def box27924_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram9_right.bind (run row27924Orientation.signs 22 0x321021a832b7b397a2b6b2a6ba81a281b873b27382732173b75353413210b397b17597832173b75343713271))).map Grid.toRows)
private def box27924_1_gram11_run0 : Option (Grid 12) := box27924_1_gram11_run0Rows.map Grid.ofRows
private theorem box27924_1_gram11_run0_eq : (box27924_1_gram9_right.bind (run row27924Orientation.signs 22 0x321021a832b7b397a2b6b2a6ba81a281b873b27382732173b75353413210b397b17597832173b75343713271)) = box27924_1_gram11_run0 := by decide +kernel

private theorem box27924_1_gram11_run : box27924_1_gram9_right.bind (run row27924Orientation.signs 22 0x321021a832b7b397a2b6b2a6ba81a281b873b27382732173b75353413210b397b17597832173b75343713271) = box27924_1_gram11_run0 :=
  box27924_1_gram11_run0_eq

def box27924_1_gram11 : Tree 12 := .close 22 0x321021a832b7b397a2b6b2a6ba81a281b873b27382732173b75353413210b397b17597832173b75343713271
private theorem box27924_1_gram11_checked : box27924_1_gram11.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box27924_1_gram11_run (by decide +kernel)

def box27924_1_gram9 : Tree 12 := .split 6 0x5341b1754371a54143755471 3 7 (31539004370514) box27924_1_gram10 box27924_1_gram11
private theorem box27924_1_gram9_checked : box27924_1_gram9.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box27924_1_gram9_run box27924_1_gram9_left_eq box27924_1_gram9_right_eq box27924_1_gram10_checked box27924_1_gram11_checked

def box27924_1_gram5 : Tree 12 := .split 1 0xb753 1 7 (-133334497181353) box27924_1_gram6 box27924_1_gram9
private theorem box27924_1_gram5_checked : box27924_1_gram5.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box27924_1_gram5_run box27924_1_gram5_left_eq box27924_1_gram5_right_eq box27924_1_gram6_checked box27924_1_gram9_checked

private def box27924_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram4_right.bind (run row27924Orientation.signs 32 0x321021ba32b7a2b6b2a6b175ba62b732ba21a2b6b2a6b253ba62a281ba21532121303210b2a68273b253a281213032108273ba9021303210b175a0842173b0738073b75332717031))).map Grid.toRows)
private def box27924_1_gram12_run0 : Option (Grid 12) := box27924_1_gram12_run0Rows.map Grid.ofRows
private theorem box27924_1_gram12_run0_eq : (box27924_1_gram4_right.bind (run row27924Orientation.signs 32 0x321021ba32b7a2b6b2a6b175ba62b732ba21a2b6b2a6b253ba62a281ba21532121303210b2a68273b253a281213032108273ba9021303210b175a0842173b0738073b75332717031)) = box27924_1_gram12_run0 := by decide +kernel

private def box27924_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram12_run0.bind (run row27924Orientation.signs 4 0x321021ba32b7a2b6))).map Grid.toRows)
private def box27924_1_gram12_run32 : Option (Grid 12) := box27924_1_gram12_run32Rows.map Grid.ofRows
private theorem box27924_1_gram12_run32_eq : (box27924_1_gram12_run0.bind (run row27924Orientation.signs 4 0x321021ba32b7a2b6)) = box27924_1_gram12_run32 := by decide +kernel

private theorem box27924_1_gram12_run : box27924_1_gram4_right.bind (run row27924Orientation.signs 36 0x321021ba32b7a2b6b2a6b175ba62b732ba21a2b6b2a6b253ba62a281ba21532121303210b2a68273b253a281213032108273ba9021303210b175a0842173b0738073b75332717031) = box27924_1_gram12_run32 :=
  run_from_eq row27924Orientation.signs 32 4 0x321021ba32b7a2b6b2a6b175ba62b732ba21a2b6b2a6b253ba62a281ba21532121303210b2a68273b253a281213032108273ba9021303210b175a0842173b0738073b75332717031 box27924_1_gram12_run0_eq (box27924_1_gram12_run32_eq)

def box27924_1_gram12 : Tree 12 := .close 36 0x321021ba32b7a2b6b2a6b175ba62b732ba21a2b6b2a6b253ba62a281ba21532121303210b2a68273b253a281213032108273ba9021303210b175a0842173b0738073b75332717031
private theorem box27924_1_gram12_checked : box27924_1_gram12.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27924_1_gram12_run (by decide +kernel)

def box27924_1_gram4 : Tree 12 := .split 0 0x0 3 7 (48397274511389) box27924_1_gram5 box27924_1_gram12
private theorem box27924_1_gram4_checked : box27924_1_gram4.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27924_1_gram4_run box27924_1_gram4_left_eq box27924_1_gram4_right_eq box27924_1_gram5_checked box27924_1_gram12_checked

def box27924_1_gram2 : Tree 12 := .split 0 0x0 1 7 (-157065249771695) box27924_1_gram3 box27924_1_gram4
private theorem box27924_1_gram2_checked : box27924_1_gram2.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27924_1_gram2_run box27924_1_gram2_left_eq box27924_1_gram2_right_eq box27924_1_gram3_checked box27924_1_gram4_checked

private def box27924_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram1_right.bind (run row27924Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27924_1_gram13_run0 : Option (Grid 12) := box27924_1_gram13_run0Rows.map Grid.ofRows
private theorem box27924_1_gram13_run0_eq : (box27924_1_gram1_right.bind (run row27924Orientation.signs 2 0x31203271)) = box27924_1_gram13_run0 := by decide +kernel

private theorem box27924_1_gram13_run : box27924_1_gram1_right.bind (run row27924Orientation.signs 2 0x31203271) = box27924_1_gram13_run0 :=
  box27924_1_gram13_run0_eq

def box27924_1_gram13 : Tree 12 := .close 2 0x31203271
private theorem box27924_1_gram13_checked : box27924_1_gram13.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27924_1_gram13_run (by decide +kernel)

def box27924_1_gram1 : Tree 12 := .split 0 0x0 3 7 (82113814793138) box27924_1_gram2 box27924_1_gram13
private theorem box27924_1_gram1_checked : box27924_1_gram1.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27924_1_gram1_run box27924_1_gram1_left_eq box27924_1_gram1_right_eq box27924_1_gram2_checked box27924_1_gram13_checked

private theorem box27924_1_gram14_run : box27924_1_gram0_right.bind (run row27924Orientation.signs 0 0x0) = box27924_1_gram0_right :=
  run_from_zero row27924Orientation.signs 0 box27924_1_gram0_right

private def box27924_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram0_right 0 0 3 7 (91235238517800) false).map Grid.toRows)
private def box27924_1_gram14_left : Option (Grid 12) := box27924_1_gram14_leftRows.map Grid.ofRows
private theorem box27924_1_gram14_left_eq : splitChild? row27924Orientation.signs box27924_1_gram0_right 0 0 3 7 (91235238517800) false = box27924_1_gram14_left := by decide +kernel

private def box27924_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram0_right 0 0 3 7 (91235238517800) true).map Grid.toRows)
private def box27924_1_gram14_right : Option (Grid 12) := box27924_1_gram14_rightRows.map Grid.ofRows
private theorem box27924_1_gram14_right_eq : splitChild? row27924Orientation.signs box27924_1_gram0_right 0 0 3 7 (91235238517800) true = box27924_1_gram14_right := by decide +kernel

private theorem box27924_1_gram15_run : box27924_1_gram14_left.bind (run row27924Orientation.signs 0 0x0) = box27924_1_gram14_left :=
  run_from_zero row27924Orientation.signs 0 box27924_1_gram14_left

private def box27924_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram14_left 0 0 1 7 (-62142239410325) false).map Grid.toRows)
private def box27924_1_gram15_left : Option (Grid 12) := box27924_1_gram15_leftRows.map Grid.ofRows
private theorem box27924_1_gram15_left_eq : splitChild? row27924Orientation.signs box27924_1_gram14_left 0 0 1 7 (-62142239410325) false = box27924_1_gram15_left := by decide +kernel

private def box27924_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram14_left 0 0 1 7 (-62142239410325) true).map Grid.toRows)
private def box27924_1_gram15_right : Option (Grid 12) := box27924_1_gram15_rightRows.map Grid.ofRows
private theorem box27924_1_gram15_right_eq : splitChild? row27924Orientation.signs box27924_1_gram14_left 0 0 1 7 (-62142239410325) true = box27924_1_gram15_right := by decide +kernel

private def box27924_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram15_left.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_1_gram16_run0 : Option (Grid 12) := box27924_1_gram16_run0Rows.map Grid.ofRows
private theorem box27924_1_gram16_run0_eq : (box27924_1_gram15_left.bind (run row27924Orientation.signs 1 0x5471)) = box27924_1_gram16_run0 := by decide +kernel

private theorem box27924_1_gram16_run : box27924_1_gram15_left.bind (run row27924Orientation.signs 1 0x5471) = box27924_1_gram16_run0 :=
  box27924_1_gram16_run0_eq

private def box27924_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram16_run0 0 0 3 7 (52957986373720) false).map Grid.toRows)
private def box27924_1_gram16_left : Option (Grid 12) := box27924_1_gram16_leftRows.map Grid.ofRows
private theorem box27924_1_gram16_left_eq : splitChild? row27924Orientation.signs box27924_1_gram16_run0 0 0 3 7 (52957986373720) false = box27924_1_gram16_left := by decide +kernel

private def box27924_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram16_run0 0 0 3 7 (52957986373720) true).map Grid.toRows)
private def box27924_1_gram16_right : Option (Grid 12) := box27924_1_gram16_rightRows.map Grid.ofRows
private theorem box27924_1_gram16_right_eq : splitChild? row27924Orientation.signs box27924_1_gram16_run0 0 0 3 7 (52957986373720) true = box27924_1_gram16_right := by decide +kernel

private def box27924_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram16_left.bind (run row27924Orientation.signs 3 0x43759783b753))).map Grid.toRows)
private def box27924_1_gram17_run0 : Option (Grid 12) := box27924_1_gram17_run0Rows.map Grid.ofRows
private theorem box27924_1_gram17_run0_eq : (box27924_1_gram16_left.bind (run row27924Orientation.signs 3 0x43759783b753)) = box27924_1_gram17_run0 := by decide +kernel

private theorem box27924_1_gram17_run : box27924_1_gram16_left.bind (run row27924Orientation.signs 3 0x43759783b753) = box27924_1_gram17_run0 :=
  box27924_1_gram17_run0_eq

private def box27924_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram17_run0 0 0 1 7 (-85872992000668) false).map Grid.toRows)
private def box27924_1_gram17_left : Option (Grid 12) := box27924_1_gram17_leftRows.map Grid.ofRows
private theorem box27924_1_gram17_left_eq : splitChild? row27924Orientation.signs box27924_1_gram17_run0 0 0 1 7 (-85872992000668) false = box27924_1_gram17_left := by decide +kernel

private def box27924_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram17_run0 0 0 1 7 (-85872992000668) true).map Grid.toRows)
private def box27924_1_gram17_right : Option (Grid 12) := box27924_1_gram17_rightRows.map Grid.ofRows
private theorem box27924_1_gram17_right_eq : splitChild? row27924Orientation.signs box27924_1_gram17_run0 0 0 1 7 (-85872992000668) true = box27924_1_gram17_right := by decide +kernel

private def box27924_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram17_left.bind (run row27924Orientation.signs 7 0x91b7b173b7535341b17554714371))).map Grid.toRows)
private def box27924_1_gram18_run0 : Option (Grid 12) := box27924_1_gram18_run0Rows.map Grid.ofRows
private theorem box27924_1_gram18_run0_eq : (box27924_1_gram17_left.bind (run row27924Orientation.signs 7 0x91b7b173b7535341b17554714371)) = box27924_1_gram18_run0 := by decide +kernel

private theorem box27924_1_gram18_run : box27924_1_gram17_left.bind (run row27924Orientation.signs 7 0x91b7b173b7535341b17554714371) = box27924_1_gram18_run0 :=
  box27924_1_gram18_run0_eq

private def box27924_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram18_run0 0 0 3 7 (33819360301680) false).map Grid.toRows)
private def box27924_1_gram18_left : Option (Grid 12) := box27924_1_gram18_leftRows.map Grid.ofRows
private theorem box27924_1_gram18_left_eq : splitChild? row27924Orientation.signs box27924_1_gram18_run0 0 0 3 7 (33819360301680) false = box27924_1_gram18_left := by decide +kernel

private def box27924_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram18_run0 0 0 3 7 (33819360301680) true).map Grid.toRows)
private def box27924_1_gram18_right : Option (Grid 12) := box27924_1_gram18_rightRows.map Grid.ofRows
private theorem box27924_1_gram18_right_eq : splitChild? row27924Orientation.signs box27924_1_gram18_run0 0 0 3 7 (33819360301680) true = box27924_1_gram18_right := by decide +kernel

private def box27924_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram18_left.bind (run row27924Orientation.signs 32 0x321021a932b7a2b6b2a6ba84b873b273b753a291b451ba902190b3979273b1739173b073b753a09197819281219032709287a0849783908392738273917380737031))).map Grid.toRows)
private def box27924_1_gram19_run0 : Option (Grid 12) := box27924_1_gram19_run0Rows.map Grid.ofRows
private theorem box27924_1_gram19_run0_eq : (box27924_1_gram18_left.bind (run row27924Orientation.signs 32 0x321021a932b7a2b6b2a6ba84b873b273b753a291b451ba902190b3979273b1739173b073b753a09197819281219032709287a0849783908392738273917380737031)) = box27924_1_gram19_run0 := by decide +kernel

private def box27924_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram19_run0.bind (run row27924Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27924_1_gram19_run32 : Option (Grid 12) := box27924_1_gram19_run32Rows.map Grid.ofRows
private theorem box27924_1_gram19_run32_eq : (box27924_1_gram19_run0.bind (run row27924Orientation.signs 1 0x3210)) = box27924_1_gram19_run32 := by decide +kernel

private theorem box27924_1_gram19_run : box27924_1_gram18_left.bind (run row27924Orientation.signs 33 0x321021a932b7a2b6b2a6ba84b873b273b753a291b451ba902190b3979273b1739173b073b753a09197819281219032709287a0849783908392738273917380737031) = box27924_1_gram19_run32 :=
  run_from_eq row27924Orientation.signs 32 1 0x321021a932b7a2b6b2a6ba84b873b273b753a291b451ba902190b3979273b1739173b073b753a09197819281219032709287a0849783908392738273917380737031 box27924_1_gram19_run0_eq (box27924_1_gram19_run32_eq)

def box27924_1_gram19 : Tree 12 := .close 33 0x321021a932b7a2b6b2a6ba84b873b273b753a291b451ba902190b3979273b1739173b073b753a09197819281219032709287a0849783908392738273917380737031
private theorem box27924_1_gram19_checked : box27924_1_gram19.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box27924_1_gram19_run (by decide +kernel)

private def box27924_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram18_right.bind (run row27924Orientation.signs 22 0xb2a6ba84b873b273b753a281ba71b451b3978273b1732173b753a78153413270b397b1759783b75343717031))).map Grid.toRows)
private def box27924_1_gram20_run0 : Option (Grid 12) := box27924_1_gram20_run0Rows.map Grid.ofRows
private theorem box27924_1_gram20_run0_eq : (box27924_1_gram18_right.bind (run row27924Orientation.signs 22 0xb2a6ba84b873b273b753a281ba71b451b3978273b1732173b753a78153413270b397b1759783b75343717031)) = box27924_1_gram20_run0 := by decide +kernel

private theorem box27924_1_gram20_run : box27924_1_gram18_right.bind (run row27924Orientation.signs 22 0xb2a6ba84b873b273b753a281ba71b451b3978273b1732173b753a78153413270b397b1759783b75343717031) = box27924_1_gram20_run0 :=
  box27924_1_gram20_run0_eq

def box27924_1_gram20 : Tree 12 := .close 22 0xb2a6ba84b873b273b753a281ba71b451b3978273b1732173b753a78153413270b397b1759783b75343717031
private theorem box27924_1_gram20_checked : box27924_1_gram20.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box27924_1_gram20_run (by decide +kernel)

def box27924_1_gram18 : Tree 12 := .split 7 0x91b7b173b7535341b17554714371 3 7 (33819360301680) box27924_1_gram19 box27924_1_gram20
private theorem box27924_1_gram18_checked : box27924_1_gram18.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box27924_1_gram18_run box27924_1_gram18_left_eq box27924_1_gram18_right_eq box27924_1_gram19_checked box27924_1_gram20_checked

private def box27924_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram17_right.bind (run row27924Orientation.signs 8 0x978192309173327091b3b17354717031))).map Grid.toRows)
private def box27924_1_gram21_run0 : Option (Grid 12) := box27924_1_gram21_run0Rows.map Grid.ofRows
private theorem box27924_1_gram21_run0_eq : (box27924_1_gram17_right.bind (run row27924Orientation.signs 8 0x978192309173327091b3b17354717031)) = box27924_1_gram21_run0 := by decide +kernel

private theorem box27924_1_gram21_run : box27924_1_gram17_right.bind (run row27924Orientation.signs 8 0x978192309173327091b3b17354717031) = box27924_1_gram21_run0 :=
  box27924_1_gram21_run0_eq

private def box27924_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram21_run0 0 0 3 7 (33819360301680) false).map Grid.toRows)
private def box27924_1_gram21_left : Option (Grid 12) := box27924_1_gram21_leftRows.map Grid.ofRows
private theorem box27924_1_gram21_left_eq : splitChild? row27924Orientation.signs box27924_1_gram21_run0 0 0 3 7 (33819360301680) false = box27924_1_gram21_left := by decide +kernel

private def box27924_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram21_run0 0 0 3 7 (33819360301680) true).map Grid.toRows)
private def box27924_1_gram21_right : Option (Grid 12) := box27924_1_gram21_rightRows.map Grid.ofRows
private theorem box27924_1_gram21_right_eq : splitChild? row27924Orientation.signs box27924_1_gram21_run0 0 0 3 7 (33819360301680) true = box27924_1_gram21_right := by decide +kernel

private def box27924_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram21_left.bind (run row27924Orientation.signs 23 0x21a9a2b6ba84a174b873b2739273b753a791a2919781b451219092703270b39797839273b17391738173b7537031))).map Grid.toRows)
private def box27924_1_gram22_run0 : Option (Grid 12) := box27924_1_gram22_run0Rows.map Grid.ofRows
private theorem box27924_1_gram22_run0_eq : (box27924_1_gram21_left.bind (run row27924Orientation.signs 23 0x21a9a2b6ba84a174b873b2739273b753a791a2919781b451219092703270b39797839273b17391738173b7537031)) = box27924_1_gram22_run0 := by decide +kernel

private theorem box27924_1_gram22_run : box27924_1_gram21_left.bind (run row27924Orientation.signs 23 0x21a9a2b6ba84a174b873b2739273b753a791a2919781b451219092703270b39797839273b17391738173b7537031) = box27924_1_gram22_run0 :=
  box27924_1_gram22_run0_eq

def box27924_1_gram22 : Tree 12 := .close 23 0x21a9a2b6ba84a174b873b2739273b753a791a2919781b451219092703270b39797839273b17391738173b7537031
private theorem box27924_1_gram22_checked : box27924_1_gram22.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box27924_1_gram22_run (by decide +kernel)

private def box27924_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram21_right.bind (run row27924Orientation.signs 28 0x521021a9a2b6ba84a174b873b27392739173b753a791a281b451534132702130b897b397b197b475978382739173b7535371437170313270))).map Grid.toRows)
private def box27924_1_gram23_run0 : Option (Grid 12) := box27924_1_gram23_run0Rows.map Grid.ofRows
private theorem box27924_1_gram23_run0_eq : (box27924_1_gram21_right.bind (run row27924Orientation.signs 28 0x521021a9a2b6ba84a174b873b27392739173b753a791a281b451534132702130b897b397b197b475978382739173b7535371437170313270)) = box27924_1_gram23_run0 := by decide +kernel

private theorem box27924_1_gram23_run : box27924_1_gram21_right.bind (run row27924Orientation.signs 28 0x521021a9a2b6ba84a174b873b27392739173b753a791a281b451534132702130b897b397b197b475978382739173b7535371437170313270) = box27924_1_gram23_run0 :=
  box27924_1_gram23_run0_eq

def box27924_1_gram23 : Tree 12 := .close 28 0x521021a9a2b6ba84a174b873b27392739173b753a791a281b451534132702130b897b397b197b475978382739173b7535371437170313270
private theorem box27924_1_gram23_checked : box27924_1_gram23.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box27924_1_gram23_run (by decide +kernel)

def box27924_1_gram21 : Tree 12 := .split 8 0x978192309173327091b3b17354717031 3 7 (33819360301680) box27924_1_gram22 box27924_1_gram23
private theorem box27924_1_gram21_checked : box27924_1_gram21.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box27924_1_gram21_run box27924_1_gram21_left_eq box27924_1_gram21_right_eq box27924_1_gram22_checked box27924_1_gram23_checked

def box27924_1_gram17 : Tree 12 := .split 3 0x43759783b753 1 7 (-85872992000668) box27924_1_gram18 box27924_1_gram21
private theorem box27924_1_gram17_checked : box27924_1_gram17.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box27924_1_gram17_run box27924_1_gram17_left_eq box27924_1_gram17_right_eq box27924_1_gram18_checked box27924_1_gram21_checked

private def box27924_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram16_right.bind (run row27924Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27924_1_gram24_run0 : Option (Grid 12) := box27924_1_gram24_run0Rows.map Grid.ofRows
private theorem box27924_1_gram24_run0_eq : (box27924_1_gram16_right.bind (run row27924Orientation.signs 1 0x9783)) = box27924_1_gram24_run0 := by decide +kernel

private theorem box27924_1_gram24_run : box27924_1_gram16_right.bind (run row27924Orientation.signs 1 0x9783) = box27924_1_gram24_run0 :=
  box27924_1_gram24_run0_eq

private def box27924_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram24_run0 0 0 1 7 (-85872992000668) false).map Grid.toRows)
private def box27924_1_gram24_left : Option (Grid 12) := box27924_1_gram24_leftRows.map Grid.ofRows
private theorem box27924_1_gram24_left_eq : splitChild? row27924Orientation.signs box27924_1_gram24_run0 0 0 1 7 (-85872992000668) false = box27924_1_gram24_left := by decide +kernel

private def box27924_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram24_run0 0 0 1 7 (-85872992000668) true).map Grid.toRows)
private def box27924_1_gram24_right : Option (Grid 12) := box27924_1_gram24_rightRows.map Grid.ofRows
private theorem box27924_1_gram24_right_eq : splitChild? row27924Orientation.signs box27924_1_gram24_run0 0 0 1 7 (-85872992000668) true = box27924_1_gram24_right := by decide +kernel

private def box27924_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram24_left.bind (run row27924Orientation.signs 2 0x91755471))).map Grid.toRows)
private def box27924_1_gram25_run0 : Option (Grid 12) := box27924_1_gram25_run0Rows.map Grid.ofRows
private theorem box27924_1_gram25_run0_eq : (box27924_1_gram24_left.bind (run row27924Orientation.signs 2 0x91755471)) = box27924_1_gram25_run0 := by decide +kernel

private theorem box27924_1_gram25_run : box27924_1_gram24_left.bind (run row27924Orientation.signs 2 0x91755471) = box27924_1_gram25_run0 :=
  box27924_1_gram25_run0_eq

private def box27924_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram25_run0 0 0 3 7 (72096612445760) false).map Grid.toRows)
private def box27924_1_gram25_left : Option (Grid 12) := box27924_1_gram25_leftRows.map Grid.ofRows
private theorem box27924_1_gram25_left_eq : splitChild? row27924Orientation.signs box27924_1_gram25_run0 0 0 3 7 (72096612445760) false = box27924_1_gram25_left := by decide +kernel

private def box27924_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram25_run0 0 0 3 7 (72096612445760) true).map Grid.toRows)
private def box27924_1_gram25_right : Option (Grid 12) := box27924_1_gram25_rightRows.map Grid.ofRows
private theorem box27924_1_gram25_right_eq : splitChild? row27924Orientation.signs box27924_1_gram25_run0 0 0 3 7 (72096612445760) true = box27924_1_gram25_right := by decide +kernel

private def box27924_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram25_left.bind (run row27924Orientation.signs 25 0x321021a832b7b397a2b6b2a6b273ba53b753a391a2815341a574a17482739173a791437132104375a1849783917381732173))).map Grid.toRows)
private def box27924_1_gram26_run0 : Option (Grid 12) := box27924_1_gram26_run0Rows.map Grid.ofRows
private theorem box27924_1_gram26_run0_eq : (box27924_1_gram25_left.bind (run row27924Orientation.signs 25 0x321021a832b7b397a2b6b2a6b273ba53b753a391a2815341a574a17482739173a791437132104375a1849783917381732173)) = box27924_1_gram26_run0 := by decide +kernel

private theorem box27924_1_gram26_run : box27924_1_gram25_left.bind (run row27924Orientation.signs 25 0x321021a832b7b397a2b6b2a6b273ba53b753a391a2815341a574a17482739173a791437132104375a1849783917381732173) = box27924_1_gram26_run0 :=
  box27924_1_gram26_run0_eq

def box27924_1_gram26 : Tree 12 := .close 25 0x321021a832b7b397a2b6b2a6b273ba53b753a391a2815341a574a17482739173a791437132104375a1849783917381732173
private theorem box27924_1_gram26_checked : box27924_1_gram26.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box27924_1_gram26_run (by decide +kernel)

private def box27924_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram25_right.bind (run row27924Orientation.signs 32 0xa2b6ba84b273b4a2ba62b73232b1a281ba21b821b3212130b4a9a2b6b2a6b475b1758273b253ba62b732a2814281ba903210b2a68273b253ba62a281a0819471ba9021303210b2a6a1848193b27382739173a281a081ba90213032109175a084978382732173b0738073b753537132717031))).map Grid.toRows)
private def box27924_1_gram27_run0 : Option (Grid 12) := box27924_1_gram27_run0Rows.map Grid.ofRows
private theorem box27924_1_gram27_run0_eq : (box27924_1_gram25_right.bind (run row27924Orientation.signs 32 0xa2b6ba84b273b4a2ba62b73232b1a281ba21b821b3212130b4a9a2b6b2a6b475b1758273b253ba62b732a2814281ba903210b2a68273b253ba62a281a0819471ba9021303210b2a6a1848193b27382739173a281a081ba90213032109175a084978382732173b0738073b753537132717031)) = box27924_1_gram27_run0 := by decide +kernel

private def box27924_1_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram27_run0.bind (run row27924Orientation.signs 25 0xa2b6ba84b273b4a2ba62b73232b1a281ba21b821b3212130b4a9a2b6b2a6b475b1758273b253ba62b732a2814281ba903210))).map Grid.toRows)
private def box27924_1_gram27_run32 : Option (Grid 12) := box27924_1_gram27_run32Rows.map Grid.ofRows
private theorem box27924_1_gram27_run32_eq : (box27924_1_gram27_run0.bind (run row27924Orientation.signs 25 0xa2b6ba84b273b4a2ba62b73232b1a281ba21b821b3212130b4a9a2b6b2a6b475b1758273b253ba62b732a2814281ba903210)) = box27924_1_gram27_run32 := by decide +kernel

private theorem box27924_1_gram27_run : box27924_1_gram25_right.bind (run row27924Orientation.signs 57 0xa2b6ba84b273b4a2ba62b73232b1a281ba21b821b3212130b4a9a2b6b2a6b475b1758273b253ba62b732a2814281ba903210b2a68273b253ba62a281a0819471ba9021303210b2a6a1848193b27382739173a281a081ba90213032109175a084978382732173b0738073b753537132717031) = box27924_1_gram27_run32 :=
  run_from_eq row27924Orientation.signs 32 25 0xa2b6ba84b273b4a2ba62b73232b1a281ba21b821b3212130b4a9a2b6b2a6b475b1758273b253ba62b732a2814281ba903210b2a68273b253ba62a281a0819471ba9021303210b2a6a1848193b27382739173a281a081ba90213032109175a084978382732173b0738073b753537132717031 box27924_1_gram27_run0_eq (box27924_1_gram27_run32_eq)

def box27924_1_gram27 : Tree 12 := .close 57 0xa2b6ba84b273b4a2ba62b73232b1a281ba21b821b3212130b4a9a2b6b2a6b475b1758273b253ba62b732a2814281ba903210b2a68273b253ba62a281a0819471ba9021303210b2a6a1848193b27382739173a281a081ba90213032109175a084978382732173b0738073b753537132717031
private theorem box27924_1_gram27_checked : box27924_1_gram27.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box27924_1_gram27_run (by decide +kernel)

def box27924_1_gram25 : Tree 12 := .split 2 0x91755471 3 7 (72096612445760) box27924_1_gram26 box27924_1_gram27
private theorem box27924_1_gram25_checked : box27924_1_gram25.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box27924_1_gram25_run box27924_1_gram25_left_eq box27924_1_gram25_right_eq box27924_1_gram26_checked box27924_1_gram27_checked

private def box27924_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram24_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_1_gram28_run0 : Option (Grid 12) := box27924_1_gram28_run0Rows.map Grid.ofRows
private theorem box27924_1_gram28_run0_eq : (box27924_1_gram24_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_1_gram28_run0 := by decide +kernel

private theorem box27924_1_gram28_run : box27924_1_gram24_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_1_gram28_run0 :=
  box27924_1_gram28_run0_eq

private def box27924_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram28_run0 0 0 3 7 (72096612445760) false).map Grid.toRows)
private def box27924_1_gram28_left : Option (Grid 12) := box27924_1_gram28_leftRows.map Grid.ofRows
private theorem box27924_1_gram28_left_eq : splitChild? row27924Orientation.signs box27924_1_gram28_run0 0 0 3 7 (72096612445760) false = box27924_1_gram28_left := by decide +kernel

private def box27924_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram28_run0 0 0 3 7 (72096612445760) true).map Grid.toRows)
private def box27924_1_gram28_right : Option (Grid 12) := box27924_1_gram28_rightRows.map Grid.ofRows
private theorem box27924_1_gram28_right_eq : splitChild? row27924Orientation.signs box27924_1_gram28_run0 0 0 3 7 (72096612445760) true = box27924_1_gram28_right := by decide +kernel

private def box27924_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram28_left.bind (run row27924Orientation.signs 22 0x32b7b397b2a6ba53b753a352a391a2815341a574a174827391732173a7914371327043759783917381737031))).map Grid.toRows)
private def box27924_1_gram29_run0 : Option (Grid 12) := box27924_1_gram29_run0Rows.map Grid.ofRows
private theorem box27924_1_gram29_run0_eq : (box27924_1_gram28_left.bind (run row27924Orientation.signs 22 0x32b7b397b2a6ba53b753a352a391a2815341a574a174827391732173a7914371327043759783917381737031)) = box27924_1_gram29_run0 := by decide +kernel

private theorem box27924_1_gram29_run : box27924_1_gram28_left.bind (run row27924Orientation.signs 22 0x32b7b397b2a6ba53b753a352a391a2815341a574a174827391732173a7914371327043759783917381737031) = box27924_1_gram29_run0 :=
  box27924_1_gram29_run0_eq

def box27924_1_gram29 : Tree 12 := .close 22 0x32b7b397b2a6ba53b753a352a391a2815341a574a174827391732173a7914371327043759783917381737031
private theorem box27924_1_gram29_checked : box27924_1_gram29.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box27924_1_gram29_run (by decide +kernel)

private def box27924_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram28_right.bind (run row27924Orientation.signs 32 0x321021a932b73297a2b692b6b2a6b273ba53b753a391a2815341a574a174927382739173a791437132702150509792874375a184978382739173817353717031))).map Grid.toRows)
private def box27924_1_gram30_run0 : Option (Grid 12) := box27924_1_gram30_run0Rows.map Grid.ofRows
private theorem box27924_1_gram30_run0_eq : (box27924_1_gram28_right.bind (run row27924Orientation.signs 32 0x321021a932b73297a2b692b6b2a6b273ba53b753a391a2815341a574a174927382739173a791437132702150509792874375a184978382739173817353717031)) = box27924_1_gram30_run0 := by decide +kernel

private theorem box27924_1_gram30_run : box27924_1_gram28_right.bind (run row27924Orientation.signs 32 0x321021a932b73297a2b692b6b2a6b273ba53b753a391a2815341a574a174927382739173a791437132702150509792874375a184978382739173817353717031) = box27924_1_gram30_run0 :=
  box27924_1_gram30_run0_eq

def box27924_1_gram30 : Tree 12 := .close 32 0x321021a932b73297a2b692b6b2a6b273ba53b753a391a2815341a574a174927382739173a791437132702150509792874375a184978382739173817353717031
private theorem box27924_1_gram30_checked : box27924_1_gram30.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box27924_1_gram30_run (by decide +kernel)

def box27924_1_gram28 : Tree 12 := .split 1 0x5471 3 7 (72096612445760) box27924_1_gram29 box27924_1_gram30
private theorem box27924_1_gram28_checked : box27924_1_gram28.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box27924_1_gram28_run box27924_1_gram28_left_eq box27924_1_gram28_right_eq box27924_1_gram29_checked box27924_1_gram30_checked

def box27924_1_gram24 : Tree 12 := .split 1 0x9783 1 7 (-85872992000668) box27924_1_gram25 box27924_1_gram28
private theorem box27924_1_gram24_checked : box27924_1_gram24.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box27924_1_gram24_run box27924_1_gram24_left_eq box27924_1_gram24_right_eq box27924_1_gram25_checked box27924_1_gram28_checked

def box27924_1_gram16 : Tree 12 := .split 1 0x5471 3 7 (52957986373720) box27924_1_gram17 box27924_1_gram24
private theorem box27924_1_gram16_checked : box27924_1_gram16.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box27924_1_gram16_run box27924_1_gram16_left_eq box27924_1_gram16_right_eq box27924_1_gram17_checked box27924_1_gram24_checked

private def box27924_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram15_right.bind (run row27924Orientation.signs 10 0x4375a57470317154a78154717154547171545471))).map Grid.toRows)
private def box27924_1_gram31_run0 : Option (Grid 12) := box27924_1_gram31_run0Rows.map Grid.ofRows
private theorem box27924_1_gram31_run0_eq : (box27924_1_gram15_right.bind (run row27924Orientation.signs 10 0x4375a57470317154a78154717154547171545471)) = box27924_1_gram31_run0 := by decide +kernel

private theorem box27924_1_gram31_run : box27924_1_gram15_right.bind (run row27924Orientation.signs 10 0x4375a57470317154a78154717154547171545471) = box27924_1_gram31_run0 :=
  box27924_1_gram31_run0_eq

private def box27924_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram31_run0 0 0 3 7 (52957986373720) false).map Grid.toRows)
private def box27924_1_gram31_left : Option (Grid 12) := box27924_1_gram31_leftRows.map Grid.ofRows
private theorem box27924_1_gram31_left_eq : splitChild? row27924Orientation.signs box27924_1_gram31_run0 0 0 3 7 (52957986373720) false = box27924_1_gram31_left := by decide +kernel

private def box27924_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram31_run0 0 0 3 7 (52957986373720) true).map Grid.toRows)
private def box27924_1_gram31_right : Option (Grid 12) := box27924_1_gram31_rightRows.map Grid.ofRows
private theorem box27924_1_gram31_right_eq : splitChild? row27924Orientation.signs box27924_1_gram31_run0 0 0 3 7 (52957986373720) true = box27924_1_gram31_right := by decide +kernel

private def box27924_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram31_left.bind (run row27924Orientation.signs 16 0xb2a6b273ba53b753a253a35253413270a2b6b273ba53b7535371437170313270))).map Grid.toRows)
private def box27924_1_gram32_run0 : Option (Grid 12) := box27924_1_gram32_run0Rows.map Grid.ofRows
private theorem box27924_1_gram32_run0_eq : (box27924_1_gram31_left.bind (run row27924Orientation.signs 16 0xb2a6b273ba53b753a253a35253413270a2b6b273ba53b7535371437170313270)) = box27924_1_gram32_run0 := by decide +kernel

private theorem box27924_1_gram32_run : box27924_1_gram31_left.bind (run row27924Orientation.signs 16 0xb2a6b273ba53b753a253a35253413270a2b6b273ba53b7535371437170313270) = box27924_1_gram32_run0 :=
  box27924_1_gram32_run0_eq

def box27924_1_gram32 : Tree 12 := .close 16 0xb2a6b273ba53b753a253a35253413270a2b6b273ba53b7535371437170313270
private theorem box27924_1_gram32_checked : box27924_1_gram32.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram31_left = true :=
  Tree.checkToFrom_close_eq box27924_1_gram32_run (by decide +kernel)

private def box27924_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram31_right.bind (run row27924Orientation.signs 30 0x42a842a7a2b682a5a5748273ba53a753b253a2534253a352a781a28153413270a2b6a574a17471548273ba53b253a352857154715371437170313270))).map Grid.toRows)
private def box27924_1_gram33_run0 : Option (Grid 12) := box27924_1_gram33_run0Rows.map Grid.ofRows
private theorem box27924_1_gram33_run0_eq : (box27924_1_gram31_right.bind (run row27924Orientation.signs 30 0x42a842a7a2b682a5a5748273ba53a753b253a2534253a352a781a28153413270a2b6a574a17471548273ba53b253a352857154715371437170313270)) = box27924_1_gram33_run0 := by decide +kernel

private theorem box27924_1_gram33_run : box27924_1_gram31_right.bind (run row27924Orientation.signs 30 0x42a842a7a2b682a5a5748273ba53a753b253a2534253a352a781a28153413270a2b6a574a17471548273ba53b253a352857154715371437170313270) = box27924_1_gram33_run0 :=
  box27924_1_gram33_run0_eq

def box27924_1_gram33 : Tree 12 := .close 30 0x42a842a7a2b682a5a5748273ba53a753b253a2534253a352a781a28153413270a2b6a574a17471548273ba53b253a352857154715371437170313270
private theorem box27924_1_gram33_checked : box27924_1_gram33.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram31_right = true :=
  Tree.checkToFrom_close_eq box27924_1_gram33_run (by decide +kernel)

def box27924_1_gram31 : Tree 12 := .split 10 0x4375a57470317154a78154717154547171545471 3 7 (52957986373720) box27924_1_gram32 box27924_1_gram33
private theorem box27924_1_gram31_checked : box27924_1_gram31.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box27924_1_gram31_run box27924_1_gram31_left_eq box27924_1_gram31_right_eq box27924_1_gram32_checked box27924_1_gram33_checked

def box27924_1_gram15 : Tree 12 := .split 0 0x0 1 7 (-62142239410325) box27924_1_gram16 box27924_1_gram31
private theorem box27924_1_gram15_checked : box27924_1_gram15.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box27924_1_gram15_run box27924_1_gram15_left_eq box27924_1_gram15_right_eq box27924_1_gram16_checked box27924_1_gram31_checked

private def box27924_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram14_right.bind (run row27924Orientation.signs 32 0x7398b39753977095b79397839573b753502121807398b397b793978382738073b75332107398b3977095b79397839573b753502121807398b397978382738073b7537398b3977095b79397839573b75350217398b397917597837398978392838273b75373989783))).map Grid.toRows)
private def box27924_1_gram34_run0 : Option (Grid 12) := box27924_1_gram34_run0Rows.map Grid.ofRows
private theorem box27924_1_gram34_run0_eq : (box27924_1_gram14_right.bind (run row27924Orientation.signs 32 0x7398b39753977095b79397839573b753502121807398b397b793978382738073b75332107398b3977095b79397839573b753502121807398b397978382738073b7537398b3977095b79397839573b75350217398b397917597837398978392838273b75373989783)) = box27924_1_gram34_run0 := by decide +kernel

private def box27924_1_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram34_run0.bind (run row27924Orientation.signs 20 0x7398b39753977095b79397839573b753502121807398b397b793978382738073b75332107398b397))).map Grid.toRows)
private def box27924_1_gram34_run32 : Option (Grid 12) := box27924_1_gram34_run32Rows.map Grid.ofRows
private theorem box27924_1_gram34_run32_eq : (box27924_1_gram34_run0.bind (run row27924Orientation.signs 20 0x7398b39753977095b79397839573b753502121807398b397b793978382738073b75332107398b397)) = box27924_1_gram34_run32 := by decide +kernel

private theorem box27924_1_gram34_run : box27924_1_gram14_right.bind (run row27924Orientation.signs 52 0x7398b39753977095b79397839573b753502121807398b397b793978382738073b75332107398b3977095b79397839573b753502121807398b397978382738073b7537398b3977095b79397839573b75350217398b397917597837398978392838273b75373989783) = box27924_1_gram34_run32 :=
  run_from_eq row27924Orientation.signs 32 20 0x7398b39753977095b79397839573b753502121807398b397b793978382738073b75332107398b3977095b79397839573b753502121807398b397978382738073b7537398b3977095b79397839573b75350217398b397917597837398978392838273b75373989783 box27924_1_gram34_run0_eq (box27924_1_gram34_run32_eq)

private def box27924_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram34_run32 0 0 1 7 (-62142239410325) false).map Grid.toRows)
private def box27924_1_gram34_left : Option (Grid 12) := box27924_1_gram34_leftRows.map Grid.ofRows
private theorem box27924_1_gram34_left_eq : splitChild? row27924Orientation.signs box27924_1_gram34_run32 0 0 1 7 (-62142239410325) false = box27924_1_gram34_left := by decide +kernel

private def box27924_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_1_gram34_run32 0 0 1 7 (-62142239410325) true).map Grid.toRows)
private def box27924_1_gram34_right : Option (Grid 12) := box27924_1_gram34_rightRows.map Grid.ofRows
private theorem box27924_1_gram34_right_eq : splitChild? row27924Orientation.signs box27924_1_gram34_run32 0 0 1 7 (-62142239410325) true = box27924_1_gram34_right := by decide +kernel

private def box27924_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram34_left.bind (run row27924Orientation.signs 25 0xa2b6b273b753a281ba90218032107398b3972197a184a084b79381939783927382739173b0738073b7538271327170313210))).map Grid.toRows)
private def box27924_1_gram35_run0 : Option (Grid 12) := box27924_1_gram35_run0Rows.map Grid.ofRows
private theorem box27924_1_gram35_run0_eq : (box27924_1_gram34_left.bind (run row27924Orientation.signs 25 0xa2b6b273b753a281ba90218032107398b3972197a184a084b79381939783927382739173b0738073b7538271327170313210)) = box27924_1_gram35_run0 := by decide +kernel

private theorem box27924_1_gram35_run : box27924_1_gram34_left.bind (run row27924Orientation.signs 25 0xa2b6b273b753a281ba90218032107398b3972197a184a084b79381939783927382739173b0738073b7538271327170313210) = box27924_1_gram35_run0 :=
  box27924_1_gram35_run0_eq

def box27924_1_gram35 : Tree 12 := .close 25 0xa2b6b273b753a281ba90218032107398b3972197a184a084b79381939783927382739173b0738073b7538271327170313210
private theorem box27924_1_gram35_checked : box27924_1_gram35.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box27924_1_gram35_run (by decide +kernel)

private def box27924_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_1_gram34_right.bind (run row27924Orientation.signs 15 0x92a1a281927182712130321032a5a395a184a574715491738173a7815471))).map Grid.toRows)
private def box27924_1_gram36_run0 : Option (Grid 12) := box27924_1_gram36_run0Rows.map Grid.ofRows
private theorem box27924_1_gram36_run0_eq : (box27924_1_gram34_right.bind (run row27924Orientation.signs 15 0x92a1a281927182712130321032a5a395a184a574715491738173a7815471)) = box27924_1_gram36_run0 := by decide +kernel

private theorem box27924_1_gram36_run : box27924_1_gram34_right.bind (run row27924Orientation.signs 15 0x92a1a281927182712130321032a5a395a184a574715491738173a7815471) = box27924_1_gram36_run0 :=
  box27924_1_gram36_run0_eq

def box27924_1_gram36 : Tree 12 := .close 15 0x92a1a281927182712130321032a5a395a184a574715491738173a7815471
private theorem box27924_1_gram36_checked : box27924_1_gram36.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box27924_1_gram36_run (by decide +kernel)

def box27924_1_gram34 : Tree 12 := .split 52 0x7398b39753977095b79397839573b753502121807398b397b793978382738073b75332107398b3977095b79397839573b753502121807398b397978382738073b7537398b3977095b79397839573b75350217398b397917597837398978392838273b75373989783 1 7 (-62142239410325) box27924_1_gram35 box27924_1_gram36
private theorem box27924_1_gram34_checked : box27924_1_gram34.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box27924_1_gram34_run box27924_1_gram34_left_eq box27924_1_gram34_right_eq box27924_1_gram35_checked box27924_1_gram36_checked

def box27924_1_gram14 : Tree 12 := .split 0 0x0 3 7 (91235238517800) box27924_1_gram15 box27924_1_gram34
private theorem box27924_1_gram14_checked : box27924_1_gram14.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27924_1_gram14_run box27924_1_gram14_left_eq box27924_1_gram14_right_eq box27924_1_gram15_checked box27924_1_gram34_checked

def box27924_1_gram0 : Tree 12 := .split 5 0x3210a0412150a184b093 1 7 (-109603744591010) box27924_1_gram1 box27924_1_gram14
private theorem box27924_1_gram0_checked : box27924_1_gram0.checkToFrom row27924Orientation.signs (fun _ => false) box27924_1_start = true :=
  Tree.checkToFrom_split_eq box27924_1_gram0_run box27924_1_gram0_left_eq box27924_1_gram0_right_eq box27924_1_gram1_checked box27924_1_gram14_checked

def box27924_1 : CoherenceTree 12 := .box box27924_1_gram0

theorem box27924_1_checked : box27924_1.withAngles row27924Pattern row27924Orientation.signs row27924Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27924Pattern) (s := row27924Orientation.signs) (cuts := row27924Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27924_1_gram0)
    box27924_1_start_eq box27924_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
