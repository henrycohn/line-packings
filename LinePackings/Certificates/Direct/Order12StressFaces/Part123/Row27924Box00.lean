module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27924 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27924_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27924Pattern row27924Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27924_0_start : Option (Grid 12) := box27924_0_startRows.map Grid.ofRows
private theorem box27924_0_start_eq : (some (angleStart row27924Pattern row27924Cuts (203787883138514, 204157319045446))) = box27924_0_start := by decide +kernel

private def box27924_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_start.bind (run row27924Orientation.signs 5 0xa0413210a184b0932150))).map Grid.toRows)
private def box27924_0_gram0_run0 : Option (Grid 12) := box27924_0_gram0_run0Rows.map Grid.ofRows
private theorem box27924_0_gram0_run0_eq : (box27924_0_start.bind (run row27924Orientation.signs 5 0xa0413210a184b0932150)) = box27924_0_gram0_run0 := by decide +kernel

private theorem box27924_0_gram0_run : box27924_0_start.bind (run row27924Orientation.signs 5 0xa0413210a184b0932150) = box27924_0_gram0_run0 :=
  box27924_0_gram0_run0_eq

private def box27924_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram0_run0 0 0 1 7 (-108883598559678) false).map Grid.toRows)
private def box27924_0_gram0_left : Option (Grid 12) := box27924_0_gram0_leftRows.map Grid.ofRows
private theorem box27924_0_gram0_left_eq : splitChild? row27924Orientation.signs box27924_0_gram0_run0 0 0 1 7 (-108883598559678) false = box27924_0_gram0_left := by decide +kernel

private def box27924_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram0_run0 0 0 1 7 (-108883598559678) true).map Grid.toRows)
private def box27924_0_gram0_right : Option (Grid 12) := box27924_0_gram0_rightRows.map Grid.ofRows
private theorem box27924_0_gram0_right_eq : splitChild? row27924Orientation.signs box27924_0_gram0_run0 0 0 1 7 (-108883598559678) true = box27924_0_gram0_right := by decide +kernel

private theorem box27924_0_gram1_run : box27924_0_gram0_left.bind (run row27924Orientation.signs 0 0x0) = box27924_0_gram0_left :=
  run_from_zero row27924Orientation.signs 0 box27924_0_gram0_left

private def box27924_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram0_left 0 0 3 7 (82219221017798) false).map Grid.toRows)
private def box27924_0_gram1_left : Option (Grid 12) := box27924_0_gram1_leftRows.map Grid.ofRows
private theorem box27924_0_gram1_left_eq : splitChild? row27924Orientation.signs box27924_0_gram0_left 0 0 3 7 (82219221017798) false = box27924_0_gram1_left := by decide +kernel

private def box27924_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram0_left 0 0 3 7 (82219221017798) true).map Grid.toRows)
private def box27924_0_gram1_right : Option (Grid 12) := box27924_0_gram1_rightRows.map Grid.ofRows
private theorem box27924_0_gram1_right_eq : splitChild? row27924Orientation.signs box27924_0_gram0_left 0 0 3 7 (82219221017798) true = box27924_0_gram1_right := by decide +kernel

private theorem box27924_0_gram2_run : box27924_0_gram1_left.bind (run row27924Orientation.signs 0 0x0) = box27924_0_gram1_left :=
  run_from_zero row27924Orientation.signs 0 box27924_0_gram1_left

private def box27924_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram1_left 0 0 1 7 (-156520458802562) false).map Grid.toRows)
private def box27924_0_gram2_left : Option (Grid 12) := box27924_0_gram2_leftRows.map Grid.ofRows
private theorem box27924_0_gram2_left_eq : splitChild? row27924Orientation.signs box27924_0_gram1_left 0 0 1 7 (-156520458802562) false = box27924_0_gram2_left := by decide +kernel

private def box27924_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram1_left 0 0 1 7 (-156520458802562) true).map Grid.toRows)
private def box27924_0_gram2_right : Option (Grid 12) := box27924_0_gram2_rightRows.map Grid.ofRows
private theorem box27924_0_gram2_right_eq : splitChild? row27924Orientation.signs box27924_0_gram1_left 0 0 1 7 (-156520458802562) true = box27924_0_gram2_right := by decide +kernel

private def box27924_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram2_left.bind (run row27924Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27924_0_gram3_run0 : Option (Grid 12) := box27924_0_gram3_run0Rows.map Grid.ofRows
private theorem box27924_0_gram3_run0_eq : (box27924_0_gram2_left.bind (run row27924Orientation.signs 2 0x31203271)) = box27924_0_gram3_run0 := by decide +kernel

private theorem box27924_0_gram3_run : box27924_0_gram2_left.bind (run row27924Orientation.signs 2 0x31203271) = box27924_0_gram3_run0 :=
  box27924_0_gram3_run0_eq

def box27924_0_gram3 : Tree 12 := .close 2 0x31203271
private theorem box27924_0_gram3_checked : box27924_0_gram3.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27924_0_gram3_run (by decide +kernel)

private theorem box27924_0_gram4_run : box27924_0_gram2_right.bind (run row27924Orientation.signs 0 0x0) = box27924_0_gram2_right :=
  run_from_zero row27924Orientation.signs 0 box27924_0_gram2_right

private def box27924_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram2_right 0 0 3 7 (47914549545854) false).map Grid.toRows)
private def box27924_0_gram4_left : Option (Grid 12) := box27924_0_gram4_leftRows.map Grid.ofRows
private theorem box27924_0_gram4_left_eq : splitChild? row27924Orientation.signs box27924_0_gram2_right 0 0 3 7 (47914549545854) false = box27924_0_gram4_left := by decide +kernel

private def box27924_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram2_right 0 0 3 7 (47914549545854) true).map Grid.toRows)
private def box27924_0_gram4_right : Option (Grid 12) := box27924_0_gram4_rightRows.map Grid.ofRows
private theorem box27924_0_gram4_right_eq : splitChild? row27924Orientation.signs box27924_0_gram2_right 0 0 3 7 (47914549545854) true = box27924_0_gram4_right := by decide +kernel

private def box27924_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram4_left.bind (run row27924Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27924_0_gram5_run0 : Option (Grid 12) := box27924_0_gram5_run0Rows.map Grid.ofRows
private theorem box27924_0_gram5_run0_eq : (box27924_0_gram4_left.bind (run row27924Orientation.signs 1 0xb753)) = box27924_0_gram5_run0 := by decide +kernel

private theorem box27924_0_gram5_run : box27924_0_gram4_left.bind (run row27924Orientation.signs 1 0xb753) = box27924_0_gram5_run0 :=
  box27924_0_gram5_run0_eq

private def box27924_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram5_run0 0 0 1 7 (-132702028681120) false).map Grid.toRows)
private def box27924_0_gram5_left : Option (Grid 12) := box27924_0_gram5_leftRows.map Grid.ofRows
private theorem box27924_0_gram5_left_eq : splitChild? row27924Orientation.signs box27924_0_gram5_run0 0 0 1 7 (-132702028681120) false = box27924_0_gram5_left := by decide +kernel

private def box27924_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram5_run0 0 0 1 7 (-132702028681120) true).map Grid.toRows)
private def box27924_0_gram5_right : Option (Grid 12) := box27924_0_gram5_rightRows.map Grid.ofRows
private theorem box27924_0_gram5_right_eq : splitChild? row27924Orientation.signs box27924_0_gram5_run0 0 0 1 7 (-132702028681120) true = box27924_0_gram5_right := by decide +kernel

private def box27924_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram5_left.bind (run row27924Orientation.signs 5 0x3210a2812130b1753271))).map Grid.toRows)
private def box27924_0_gram6_run0 : Option (Grid 12) := box27924_0_gram6_run0Rows.map Grid.ofRows
private theorem box27924_0_gram6_run0_eq : (box27924_0_gram5_left.bind (run row27924Orientation.signs 5 0x3210a2812130b1753271)) = box27924_0_gram6_run0 := by decide +kernel

private theorem box27924_0_gram6_run : box27924_0_gram5_left.bind (run row27924Orientation.signs 5 0x3210a2812130b1753271) = box27924_0_gram6_run0 :=
  box27924_0_gram6_run0_eq

private def box27924_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram6_run0 0 0 3 7 (30762213809882) false).map Grid.toRows)
private def box27924_0_gram6_left : Option (Grid 12) := box27924_0_gram6_leftRows.map Grid.ofRows
private theorem box27924_0_gram6_left_eq : splitChild? row27924Orientation.signs box27924_0_gram6_run0 0 0 3 7 (30762213809882) false = box27924_0_gram6_left := by decide +kernel

private def box27924_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram6_run0 0 0 3 7 (30762213809882) true).map Grid.toRows)
private def box27924_0_gram6_right : Option (Grid 12) := box27924_0_gram6_rightRows.map Grid.ofRows
private theorem box27924_0_gram6_right_eq : splitChild? row27924Orientation.signs box27924_0_gram6_run0 0 0 3 7 (30762213809882) true = box27924_0_gram6_right := by decide +kernel

private def box27924_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram6_left.bind (run row27924Orientation.signs 9 0x321021a832b7a2b6b2a6b273ba81b873b753))).map Grid.toRows)
private def box27924_0_gram7_run0 : Option (Grid 12) := box27924_0_gram7_run0Rows.map Grid.ofRows
private theorem box27924_0_gram7_run0_eq : (box27924_0_gram6_left.bind (run row27924Orientation.signs 9 0x321021a832b7a2b6b2a6b273ba81b873b753)) = box27924_0_gram7_run0 := by decide +kernel

private theorem box27924_0_gram7_run : box27924_0_gram6_left.bind (run row27924Orientation.signs 9 0x321021a832b7a2b6b2a6b273ba81b873b753) = box27924_0_gram7_run0 :=
  box27924_0_gram7_run0_eq

def box27924_0_gram7 : Tree 12 := .close 9 0x321021a832b7a2b6b2a6b273ba81b873b753
private theorem box27924_0_gram7_checked : box27924_0_gram7.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box27924_0_gram7_run (by decide +kernel)

private def box27924_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram6_right.bind (run row27924Orientation.signs 17 0xb2a6b273b753ba62a2815321ba902130b397a0849783b2738273b073807332717031))).map Grid.toRows)
private def box27924_0_gram8_run0 : Option (Grid 12) := box27924_0_gram8_run0Rows.map Grid.ofRows
private theorem box27924_0_gram8_run0_eq : (box27924_0_gram6_right.bind (run row27924Orientation.signs 17 0xb2a6b273b753ba62a2815321ba902130b397a0849783b2738273b073807332717031)) = box27924_0_gram8_run0 := by decide +kernel

private theorem box27924_0_gram8_run : box27924_0_gram6_right.bind (run row27924Orientation.signs 17 0xb2a6b273b753ba62a2815321ba902130b397a0849783b2738273b073807332717031) = box27924_0_gram8_run0 :=
  box27924_0_gram8_run0_eq

def box27924_0_gram8 : Tree 12 := .close 17 0xb2a6b273b753ba62a2815321ba902130b397a0849783b2738273b073807332717031
private theorem box27924_0_gram8_checked : box27924_0_gram8.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box27924_0_gram8_run (by decide +kernel)

def box27924_0_gram6 : Tree 12 := .split 5 0x3210a2812130b1753271 3 7 (30762213809882) box27924_0_gram7 box27924_0_gram8
private theorem box27924_0_gram6_checked : box27924_0_gram6.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box27924_0_gram6_run box27924_0_gram6_left_eq box27924_0_gram6_right_eq box27924_0_gram7_checked box27924_0_gram8_checked

private def box27924_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram5_right.bind (run row27924Orientation.signs 6 0xb17553414371a54143755471))).map Grid.toRows)
private def box27924_0_gram9_run0 : Option (Grid 12) := box27924_0_gram9_run0Rows.map Grid.ofRows
private theorem box27924_0_gram9_run0_eq : (box27924_0_gram5_right.bind (run row27924Orientation.signs 6 0xb17553414371a54143755471)) = box27924_0_gram9_run0 := by decide +kernel

private theorem box27924_0_gram9_run : box27924_0_gram5_right.bind (run row27924Orientation.signs 6 0xb17553414371a54143755471) = box27924_0_gram9_run0 :=
  box27924_0_gram9_run0_eq

private def box27924_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram9_run0 0 0 3 7 (30762213809882) false).map Grid.toRows)
private def box27924_0_gram9_left : Option (Grid 12) := box27924_0_gram9_leftRows.map Grid.ofRows
private theorem box27924_0_gram9_left_eq : splitChild? row27924Orientation.signs box27924_0_gram9_run0 0 0 3 7 (30762213809882) false = box27924_0_gram9_left := by decide +kernel

private def box27924_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram9_run0 0 0 3 7 (30762213809882) true).map Grid.toRows)
private def box27924_0_gram9_right : Option (Grid 12) := box27924_0_gram9_rightRows.map Grid.ofRows
private theorem box27924_0_gram9_right_eq : splitChild? row27924Orientation.signs box27924_0_gram9_run0 0 0 3 7 (30762213809882) true = box27924_0_gram9_right := by decide +kernel

private def box27924_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram9_left.bind (run row27924Orientation.signs 22 0x21a8a2b6b2732173ba81321021a8a2b6b873b27382732173b753ba8153413270b3979783b873b75343717031))).map Grid.toRows)
private def box27924_0_gram10_run0 : Option (Grid 12) := box27924_0_gram10_run0Rows.map Grid.ofRows
private theorem box27924_0_gram10_run0_eq : (box27924_0_gram9_left.bind (run row27924Orientation.signs 22 0x21a8a2b6b2732173ba81321021a8a2b6b873b27382732173b753ba8153413270b3979783b873b75343717031)) = box27924_0_gram10_run0 := by decide +kernel

private theorem box27924_0_gram10_run : box27924_0_gram9_left.bind (run row27924Orientation.signs 22 0x21a8a2b6b2732173ba81321021a8a2b6b873b27382732173b753ba8153413270b3979783b873b75343717031) = box27924_0_gram10_run0 :=
  box27924_0_gram10_run0_eq

def box27924_0_gram10 : Tree 12 := .close 22 0x21a8a2b6b2732173ba81321021a8a2b6b873b27382732173b753ba8153413270b3979783b873b75343717031
private theorem box27924_0_gram10_checked : box27924_0_gram10.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box27924_0_gram10_run (by decide +kernel)

private def box27924_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram9_right.bind (run row27924Orientation.signs 32 0x21a8a2b6a174a793b27382732173b753a352ba813210a5b9b397a2b6b8739573b27352732173b7535341ba903210b397b097b175a084978390832173b0738073b75343717031))).map Grid.toRows)
private def box27924_0_gram11_run0 : Option (Grid 12) := box27924_0_gram11_run0Rows.map Grid.ofRows
private theorem box27924_0_gram11_run0_eq : (box27924_0_gram9_right.bind (run row27924Orientation.signs 32 0x21a8a2b6a174a793b27382732173b753a352ba813210a5b9b397a2b6b8739573b27352732173b7535341ba903210b397b097b175a084978390832173b0738073b75343717031)) = box27924_0_gram11_run0 := by decide +kernel

private def box27924_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram11_run0.bind (run row27924Orientation.signs 3 0x21a8a2b6a174))).map Grid.toRows)
private def box27924_0_gram11_run32 : Option (Grid 12) := box27924_0_gram11_run32Rows.map Grid.ofRows
private theorem box27924_0_gram11_run32_eq : (box27924_0_gram11_run0.bind (run row27924Orientation.signs 3 0x21a8a2b6a174)) = box27924_0_gram11_run32 := by decide +kernel

private theorem box27924_0_gram11_run : box27924_0_gram9_right.bind (run row27924Orientation.signs 35 0x21a8a2b6a174a793b27382732173b753a352ba813210a5b9b397a2b6b8739573b27352732173b7535341ba903210b397b097b175a084978390832173b0738073b75343717031) = box27924_0_gram11_run32 :=
  run_from_eq row27924Orientation.signs 32 3 0x21a8a2b6a174a793b27382732173b753a352ba813210a5b9b397a2b6b8739573b27352732173b7535341ba903210b397b097b175a084978390832173b0738073b75343717031 box27924_0_gram11_run0_eq (box27924_0_gram11_run32_eq)

def box27924_0_gram11 : Tree 12 := .close 35 0x21a8a2b6a174a793b27382732173b753a352ba813210a5b9b397a2b6b8739573b27352732173b7535341ba903210b397b097b175a084978390832173b0738073b75343717031
private theorem box27924_0_gram11_checked : box27924_0_gram11.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box27924_0_gram11_run (by decide +kernel)

def box27924_0_gram9 : Tree 12 := .split 6 0xb17553414371a54143755471 3 7 (30762213809882) box27924_0_gram10 box27924_0_gram11
private theorem box27924_0_gram9_checked : box27924_0_gram9.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box27924_0_gram9_run box27924_0_gram9_left_eq box27924_0_gram9_right_eq box27924_0_gram10_checked box27924_0_gram11_checked

def box27924_0_gram5 : Tree 12 := .split 1 0xb753 1 7 (-132702028681120) box27924_0_gram6 box27924_0_gram9
private theorem box27924_0_gram5_checked : box27924_0_gram5.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box27924_0_gram5_run box27924_0_gram5_left_eq box27924_0_gram5_right_eq box27924_0_gram6_checked box27924_0_gram9_checked

private def box27924_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram4_right.bind (run row27924Orientation.signs 32 0x21baa2b6b2a6b175ba62b732a281ba21a2b6b2a68273b253ba62a281ba2121303210b2a68273b253a281213032108273ba9021303210b175a0842173b0738073b75332717031))).map Grid.toRows)
private def box27924_0_gram12_run0 : Option (Grid 12) := box27924_0_gram12_run0Rows.map Grid.ofRows
private theorem box27924_0_gram12_run0_eq : (box27924_0_gram4_right.bind (run row27924Orientation.signs 32 0x21baa2b6b2a6b175ba62b732a281ba21a2b6b2a68273b253ba62a281ba2121303210b2a68273b253a281213032108273ba9021303210b175a0842173b0738073b75332717031)) = box27924_0_gram12_run0 := by decide +kernel

private def box27924_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram12_run0.bind (run row27924Orientation.signs 3 0x21baa2b6b2a6))).map Grid.toRows)
private def box27924_0_gram12_run32 : Option (Grid 12) := box27924_0_gram12_run32Rows.map Grid.ofRows
private theorem box27924_0_gram12_run32_eq : (box27924_0_gram12_run0.bind (run row27924Orientation.signs 3 0x21baa2b6b2a6)) = box27924_0_gram12_run32 := by decide +kernel

private theorem box27924_0_gram12_run : box27924_0_gram4_right.bind (run row27924Orientation.signs 35 0x21baa2b6b2a6b175ba62b732a281ba21a2b6b2a68273b253ba62a281ba2121303210b2a68273b253a281213032108273ba9021303210b175a0842173b0738073b75332717031) = box27924_0_gram12_run32 :=
  run_from_eq row27924Orientation.signs 32 3 0x21baa2b6b2a6b175ba62b732a281ba21a2b6b2a68273b253ba62a281ba2121303210b2a68273b253a281213032108273ba9021303210b175a0842173b0738073b75332717031 box27924_0_gram12_run0_eq (box27924_0_gram12_run32_eq)

def box27924_0_gram12 : Tree 12 := .close 35 0x21baa2b6b2a6b175ba62b732a281ba21a2b6b2a68273b253ba62a281ba2121303210b2a68273b253a281213032108273ba9021303210b175a0842173b0738073b75332717031
private theorem box27924_0_gram12_checked : box27924_0_gram12.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box27924_0_gram12_run (by decide +kernel)

def box27924_0_gram4 : Tree 12 := .split 0 0x0 3 7 (47914549545854) box27924_0_gram5 box27924_0_gram12
private theorem box27924_0_gram4_checked : box27924_0_gram4.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27924_0_gram4_run box27924_0_gram4_left_eq box27924_0_gram4_right_eq box27924_0_gram5_checked box27924_0_gram12_checked

def box27924_0_gram2 : Tree 12 := .split 0 0x0 1 7 (-156520458802562) box27924_0_gram3 box27924_0_gram4
private theorem box27924_0_gram2_checked : box27924_0_gram2.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27924_0_gram2_run box27924_0_gram2_left_eq box27924_0_gram2_right_eq box27924_0_gram3_checked box27924_0_gram4_checked

private def box27924_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram1_right.bind (run row27924Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27924_0_gram13_run0 : Option (Grid 12) := box27924_0_gram13_run0Rows.map Grid.ofRows
private theorem box27924_0_gram13_run0_eq : (box27924_0_gram1_right.bind (run row27924Orientation.signs 2 0x31203271)) = box27924_0_gram13_run0 := by decide +kernel

private theorem box27924_0_gram13_run : box27924_0_gram1_right.bind (run row27924Orientation.signs 2 0x31203271) = box27924_0_gram13_run0 :=
  box27924_0_gram13_run0_eq

def box27924_0_gram13 : Tree 12 := .close 2 0x31203271
private theorem box27924_0_gram13_checked : box27924_0_gram13.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27924_0_gram13_run (by decide +kernel)

def box27924_0_gram1 : Tree 12 := .split 0 0x0 3 7 (82219221017798) box27924_0_gram2 box27924_0_gram13
private theorem box27924_0_gram1_checked : box27924_0_gram1.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27924_0_gram1_run box27924_0_gram1_left_eq box27924_0_gram1_right_eq box27924_0_gram2_checked box27924_0_gram13_checked

private theorem box27924_0_gram14_run : box27924_0_gram0_right.bind (run row27924Orientation.signs 0 0x0) = box27924_0_gram0_right :=
  run_from_zero row27924Orientation.signs 0 box27924_0_gram0_right

private def box27924_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram0_right 0 0 3 7 (89913142071613) false).map Grid.toRows)
private def box27924_0_gram14_left : Option (Grid 12) := box27924_0_gram14_leftRows.map Grid.ofRows
private theorem box27924_0_gram14_left_eq : splitChild? row27924Orientation.signs box27924_0_gram0_right 0 0 3 7 (89913142071613) false = box27924_0_gram14_left := by decide +kernel

private def box27924_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram0_right 0 0 3 7 (89913142071613) true).map Grid.toRows)
private def box27924_0_gram14_right : Option (Grid 12) := box27924_0_gram14_rightRows.map Grid.ofRows
private theorem box27924_0_gram14_right_eq : splitChild? row27924Orientation.signs box27924_0_gram0_right 0 0 3 7 (89913142071613) true = box27924_0_gram14_right := by decide +kernel

private theorem box27924_0_gram15_run : box27924_0_gram14_left.bind (run row27924Orientation.signs 0 0x0) = box27924_0_gram14_left :=
  run_from_zero row27924Orientation.signs 0 box27924_0_gram14_left

private def box27924_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram14_left 0 0 1 7 (-61246738316794) false).map Grid.toRows)
private def box27924_0_gram15_left : Option (Grid 12) := box27924_0_gram15_leftRows.map Grid.ofRows
private theorem box27924_0_gram15_left_eq : splitChild? row27924Orientation.signs box27924_0_gram14_left 0 0 1 7 (-61246738316794) false = box27924_0_gram15_left := by decide +kernel

private def box27924_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram14_left 0 0 1 7 (-61246738316794) true).map Grid.toRows)
private def box27924_0_gram15_right : Option (Grid 12) := box27924_0_gram15_rightRows.map Grid.ofRows
private theorem box27924_0_gram15_right_eq : splitChild? row27924Orientation.signs box27924_0_gram14_left 0 0 1 7 (-61246738316794) true = box27924_0_gram15_right := by decide +kernel

private def box27924_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram15_left.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_0_gram16_run0 : Option (Grid 12) := box27924_0_gram16_run0Rows.map Grid.ofRows
private theorem box27924_0_gram16_run0_eq : (box27924_0_gram15_left.bind (run row27924Orientation.signs 1 0x5471)) = box27924_0_gram16_run0 := by decide +kernel

private theorem box27924_0_gram16_run : box27924_0_gram15_left.bind (run row27924Orientation.signs 1 0x5471) = box27924_0_gram16_run0 :=
  box27924_0_gram16_run0_eq

private def box27924_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram16_run0 0 0 3 7 (51761510072761) false).map Grid.toRows)
private def box27924_0_gram16_left : Option (Grid 12) := box27924_0_gram16_leftRows.map Grid.ofRows
private theorem box27924_0_gram16_left_eq : splitChild? row27924Orientation.signs box27924_0_gram16_run0 0 0 3 7 (51761510072761) false = box27924_0_gram16_left := by decide +kernel

private def box27924_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram16_run0 0 0 3 7 (51761510072761) true).map Grid.toRows)
private def box27924_0_gram16_right : Option (Grid 12) := box27924_0_gram16_rightRows.map Grid.ofRows
private theorem box27924_0_gram16_right_eq : splitChild? row27924Orientation.signs box27924_0_gram16_run0 0 0 3 7 (51761510072761) true = box27924_0_gram16_right := by decide +kernel

private def box27924_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram16_left.bind (run row27924Orientation.signs 5 0x437591b39783b173b753))).map Grid.toRows)
private def box27924_0_gram17_run0 : Option (Grid 12) := box27924_0_gram17_run0Rows.map Grid.ofRows
private theorem box27924_0_gram17_run0_eq : (box27924_0_gram16_left.bind (run row27924Orientation.signs 5 0x437591b39783b173b753)) = box27924_0_gram17_run0 := by decide +kernel

private theorem box27924_0_gram17_run : box27924_0_gram16_left.bind (run row27924Orientation.signs 5 0x437591b39783b173b753) = box27924_0_gram17_run0 :=
  box27924_0_gram17_run0_eq

private def box27924_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram17_run0 0 0 1 7 (-85065168438236) false).map Grid.toRows)
private def box27924_0_gram17_left : Option (Grid 12) := box27924_0_gram17_leftRows.map Grid.ofRows
private theorem box27924_0_gram17_left_eq : splitChild? row27924Orientation.signs box27924_0_gram17_run0 0 0 1 7 (-85065168438236) false = box27924_0_gram17_left := by decide +kernel

private def box27924_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram17_run0 0 0 1 7 (-85065168438236) true).map Grid.toRows)
private def box27924_0_gram17_right : Option (Grid 12) := box27924_0_gram17_rightRows.map Grid.ofRows
private theorem box27924_0_gram17_right_eq : splitChild? row27924Orientation.signs box27924_0_gram17_run0 0 0 1 7 (-85065168438236) true = box27924_0_gram17_right := by decide +kernel

private def box27924_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram17_left.bind (run row27924Orientation.signs 8 0x91b7b7535341b175a781547143717031))).map Grid.toRows)
private def box27924_0_gram18_run0 : Option (Grid 12) := box27924_0_gram18_run0Rows.map Grid.ofRows
private theorem box27924_0_gram18_run0_eq : (box27924_0_gram17_left.bind (run row27924Orientation.signs 8 0x91b7b7535341b175a781547143717031)) = box27924_0_gram18_run0 := by decide +kernel

private theorem box27924_0_gram18_run : box27924_0_gram17_left.bind (run row27924Orientation.signs 8 0x91b7b7535341b175a781547143717031) = box27924_0_gram18_run0 :=
  box27924_0_gram18_run0_eq

private def box27924_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram18_run0 0 0 3 7 (32685694073335) false).map Grid.toRows)
private def box27924_0_gram18_left : Option (Grid 12) := box27924_0_gram18_leftRows.map Grid.ofRows
private theorem box27924_0_gram18_left_eq : splitChild? row27924Orientation.signs box27924_0_gram18_run0 0 0 3 7 (32685694073335) false = box27924_0_gram18_left := by decide +kernel

private def box27924_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram18_run0 0 0 3 7 (32685694073335) true).map Grid.toRows)
private def box27924_0_gram18_right : Option (Grid 12) := box27924_0_gram18_rightRows.map Grid.ofRows
private theorem box27924_0_gram18_right_eq : splitChild? row27924Orientation.signs box27924_0_gram18_run0 0 0 3 7 (32685694073335) true = box27924_0_gram18_right := by decide +kernel

private def box27924_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram18_left.bind (run row27924Orientation.signs 26 0x312021a9a2b6ba84b873b27392739781a2819281ba71b451219032709230a7939783908392738273b17391738073b75370313270))).map Grid.toRows)
private def box27924_0_gram19_run0 : Option (Grid 12) := box27924_0_gram19_run0Rows.map Grid.ofRows
private theorem box27924_0_gram19_run0_eq : (box27924_0_gram18_left.bind (run row27924Orientation.signs 26 0x312021a9a2b6ba84b873b27392739781a2819281ba71b451219032709230a7939783908392738273b17391738073b75370313270)) = box27924_0_gram19_run0 := by decide +kernel

private theorem box27924_0_gram19_run : box27924_0_gram18_left.bind (run row27924Orientation.signs 26 0x312021a9a2b6ba84b873b27392739781a2819281ba71b451219032709230a7939783908392738273b17391738073b75370313270) = box27924_0_gram19_run0 :=
  box27924_0_gram19_run0_eq

def box27924_0_gram19 : Tree 12 := .close 26 0x312021a9a2b6ba84b873b27392739781a2819281ba71b451219032709230a7939783908392738273b17391738073b75370313270
private theorem box27924_0_gram19_checked : box27924_0_gram19.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box27924_0_gram19_run (by decide +kernel)

private def box27924_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram18_right.bind (run row27924Orientation.signs 32 0x92a1a291a28121309210321021a8a2b6a174b2739273827391732173b753a791ba7153413270b397b1979287b175a1849783827391738173b753437170313270))).map Grid.toRows)
private def box27924_0_gram20_run0 : Option (Grid 12) := box27924_0_gram20_run0Rows.map Grid.ofRows
private theorem box27924_0_gram20_run0_eq : (box27924_0_gram18_right.bind (run row27924Orientation.signs 32 0x92a1a291a28121309210321021a8a2b6a174b2739273827391732173b753a791ba7153413270b397b1979287b175a1849783827391738173b753437170313270)) = box27924_0_gram20_run0 := by decide +kernel

private theorem box27924_0_gram20_run : box27924_0_gram18_right.bind (run row27924Orientation.signs 32 0x92a1a291a28121309210321021a8a2b6a174b2739273827391732173b753a791ba7153413270b397b1979287b175a1849783827391738173b753437170313270) = box27924_0_gram20_run0 :=
  box27924_0_gram20_run0_eq

def box27924_0_gram20 : Tree 12 := .close 32 0x92a1a291a28121309210321021a8a2b6a174b2739273827391732173b753a791ba7153413270b397b1979287b175a1849783827391738173b753437170313270
private theorem box27924_0_gram20_checked : box27924_0_gram20.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box27924_0_gram20_run (by decide +kernel)

def box27924_0_gram18 : Tree 12 := .split 8 0x91b7b7535341b175a781547143717031 3 7 (32685694073335) box27924_0_gram19 box27924_0_gram20
private theorem box27924_0_gram18_checked : box27924_0_gram18.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box27924_0_gram18_run box27924_0_gram18_left_eq box27924_0_gram18_right_eq box27924_0_gram19_checked box27924_0_gram20_checked

private def box27924_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram17_right.bind (run row27924Orientation.signs 15 0xb397a574b173b753a791b897b39797819230917397813270917354717031))).map Grid.toRows)
private def box27924_0_gram21_run0 : Option (Grid 12) := box27924_0_gram21_run0Rows.map Grid.ofRows
private theorem box27924_0_gram21_run0_eq : (box27924_0_gram17_right.bind (run row27924Orientation.signs 15 0xb397a574b173b753a791b897b39797819230917397813270917354717031)) = box27924_0_gram21_run0 := by decide +kernel

private theorem box27924_0_gram21_run : box27924_0_gram17_right.bind (run row27924Orientation.signs 15 0xb397a574b173b753a791b897b39797819230917397813270917354717031) = box27924_0_gram21_run0 :=
  box27924_0_gram21_run0_eq

private def box27924_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram21_run0 0 0 3 7 (32685694073335) false).map Grid.toRows)
private def box27924_0_gram21_left : Option (Grid 12) := box27924_0_gram21_leftRows.map Grid.ofRows
private theorem box27924_0_gram21_left_eq : splitChild? row27924Orientation.signs box27924_0_gram21_run0 0 0 3 7 (32685694073335) false = box27924_0_gram21_left := by decide +kernel

private def box27924_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram21_run0 0 0 3 7 (32685694073335) true).map Grid.toRows)
private def box27924_0_gram21_right : Option (Grid 12) := box27924_0_gram21_rightRows.map Grid.ofRows
private theorem box27924_0_gram21_right_eq : splitChild? row27924Orientation.signs box27924_0_gram21_run0 0 0 3 7 (32685694073335) true = box27924_0_gram21_right := by decide +kernel

private def box27924_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram21_left.bind (run row27924Orientation.signs 15 0xa29121309210321021a9a2b6ba84b873b27392739173b753a253b4513270))).map Grid.toRows)
private def box27924_0_gram22_run0 : Option (Grid 12) := box27924_0_gram22_run0Rows.map Grid.ofRows
private theorem box27924_0_gram22_run0_eq : (box27924_0_gram21_left.bind (run row27924Orientation.signs 15 0xa29121309210321021a9a2b6ba84b873b27392739173b753a253b4513270)) = box27924_0_gram22_run0 := by decide +kernel

private theorem box27924_0_gram22_run : box27924_0_gram21_left.bind (run row27924Orientation.signs 15 0xa29121309210321021a9a2b6ba84b873b27392739173b753a253b4513270) = box27924_0_gram22_run0 :=
  box27924_0_gram22_run0_eq

def box27924_0_gram22 : Tree 12 := .close 15 0xa29121309210321021a9a2b6ba84b873b27392739173b753a253b4513270
private theorem box27924_0_gram22_checked : box27924_0_gram22.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box27924_0_gram22_run (by decide +kernel)

private def box27924_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram21_right.bind (run row27924Orientation.signs 22 0x21a8a2b6ba84a174b873b27382732173b753a791b45153413270b397b197b47597839173b753537143717031))).map Grid.toRows)
private def box27924_0_gram23_run0 : Option (Grid 12) := box27924_0_gram23_run0Rows.map Grid.ofRows
private theorem box27924_0_gram23_run0_eq : (box27924_0_gram21_right.bind (run row27924Orientation.signs 22 0x21a8a2b6ba84a174b873b27382732173b753a791b45153413270b397b197b47597839173b753537143717031)) = box27924_0_gram23_run0 := by decide +kernel

private theorem box27924_0_gram23_run : box27924_0_gram21_right.bind (run row27924Orientation.signs 22 0x21a8a2b6ba84a174b873b27382732173b753a791b45153413270b397b197b47597839173b753537143717031) = box27924_0_gram23_run0 :=
  box27924_0_gram23_run0_eq

def box27924_0_gram23 : Tree 12 := .close 22 0x21a8a2b6ba84a174b873b27382732173b753a791b45153413270b397b197b47597839173b753537143717031
private theorem box27924_0_gram23_checked : box27924_0_gram23.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box27924_0_gram23_run (by decide +kernel)

def box27924_0_gram21 : Tree 12 := .split 15 0xb397a574b173b753a791b897b39797819230917397813270917354717031 3 7 (32685694073335) box27924_0_gram22 box27924_0_gram23
private theorem box27924_0_gram21_checked : box27924_0_gram21.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box27924_0_gram21_run box27924_0_gram21_left_eq box27924_0_gram21_right_eq box27924_0_gram22_checked box27924_0_gram23_checked

def box27924_0_gram17 : Tree 12 := .split 5 0x437591b39783b173b753 1 7 (-85065168438236) box27924_0_gram18 box27924_0_gram21
private theorem box27924_0_gram17_checked : box27924_0_gram17.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box27924_0_gram17_run box27924_0_gram17_left_eq box27924_0_gram17_right_eq box27924_0_gram18_checked box27924_0_gram21_checked

private def box27924_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram16_right.bind (run row27924Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27924_0_gram24_run0 : Option (Grid 12) := box27924_0_gram24_run0Rows.map Grid.ofRows
private theorem box27924_0_gram24_run0_eq : (box27924_0_gram16_right.bind (run row27924Orientation.signs 1 0x9783)) = box27924_0_gram24_run0 := by decide +kernel

private theorem box27924_0_gram24_run : box27924_0_gram16_right.bind (run row27924Orientation.signs 1 0x9783) = box27924_0_gram24_run0 :=
  box27924_0_gram24_run0_eq

private def box27924_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram24_run0 0 0 1 7 (-85065168438236) false).map Grid.toRows)
private def box27924_0_gram24_left : Option (Grid 12) := box27924_0_gram24_leftRows.map Grid.ofRows
private theorem box27924_0_gram24_left_eq : splitChild? row27924Orientation.signs box27924_0_gram24_run0 0 0 1 7 (-85065168438236) false = box27924_0_gram24_left := by decide +kernel

private def box27924_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram24_run0 0 0 1 7 (-85065168438236) true).map Grid.toRows)
private def box27924_0_gram24_right : Option (Grid 12) := box27924_0_gram24_rightRows.map Grid.ofRows
private theorem box27924_0_gram24_right_eq : splitChild? row27924Orientation.signs box27924_0_gram24_run0 0 0 1 7 (-85065168438236) true = box27924_0_gram24_right := by decide +kernel

private def box27924_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram24_left.bind (run row27924Orientation.signs 2 0x54718271))).map Grid.toRows)
private def box27924_0_gram25_run0 : Option (Grid 12) := box27924_0_gram25_run0Rows.map Grid.ofRows
private theorem box27924_0_gram25_run0_eq : (box27924_0_gram24_left.bind (run row27924Orientation.signs 2 0x54718271)) = box27924_0_gram25_run0 := by decide +kernel

private theorem box27924_0_gram25_run : box27924_0_gram24_left.bind (run row27924Orientation.signs 2 0x54718271) = box27924_0_gram25_run0 :=
  box27924_0_gram25_run0_eq

private def box27924_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram25_run0 0 0 3 7 (70837326072187) false).map Grid.toRows)
private def box27924_0_gram25_left : Option (Grid 12) := box27924_0_gram25_leftRows.map Grid.ofRows
private theorem box27924_0_gram25_left_eq : splitChild? row27924Orientation.signs box27924_0_gram25_run0 0 0 3 7 (70837326072187) false = box27924_0_gram25_left := by decide +kernel

private def box27924_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram25_run0 0 0 3 7 (70837326072187) true).map Grid.toRows)
private def box27924_0_gram25_right : Option (Grid 12) := box27924_0_gram25_rightRows.map Grid.ofRows
private theorem box27924_0_gram25_right_eq : splitChild? row27924Orientation.signs box27924_0_gram25_run0 0 0 3 7 (70837326072187) true = box27924_0_gram25_right := by decide +kernel

private def box27924_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram25_left.bind (run row27924Orientation.signs 29 0x32b7b397b2a6ba53b753a391a28153413210b3972197a574a174927382739173b753a7914371327092874375a184978382739173817353717031))).map Grid.toRows)
private def box27924_0_gram26_run0 : Option (Grid 12) := box27924_0_gram26_run0Rows.map Grid.ofRows
private theorem box27924_0_gram26_run0_eq : (box27924_0_gram25_left.bind (run row27924Orientation.signs 29 0x32b7b397b2a6ba53b753a391a28153413210b3972197a574a174927382739173b753a7914371327092874375a184978382739173817353717031)) = box27924_0_gram26_run0 := by decide +kernel

private theorem box27924_0_gram26_run : box27924_0_gram25_left.bind (run row27924Orientation.signs 29 0x32b7b397b2a6ba53b753a391a28153413210b3972197a574a174927382739173b753a7914371327092874375a184978382739173817353717031) = box27924_0_gram26_run0 :=
  box27924_0_gram26_run0_eq

def box27924_0_gram26 : Tree 12 := .close 29 0x32b7b397b2a6ba53b753a391a28153413210b3972197a574a174927382739173b753a7914371327092874375a184978382739173817353717031
private theorem box27924_0_gram26_checked : box27924_0_gram26.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box27924_0_gram26_run (by decide +kernel)

private def box27924_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram25_right.bind (run row27924Orientation.signs 32 0xa174a793a3b2a1b2b1a2ba62b152a2812130321021a8a2b6b2a6b2738273ba62b732a281a371ba9021303210b2a6b2738273a781a281a081ba9021303210a184a0849783827381732173b0738073b753537132717031))).map Grid.toRows)
private def box27924_0_gram27_run0 : Option (Grid 12) := box27924_0_gram27_run0Rows.map Grid.ofRows
private theorem box27924_0_gram27_run0_eq : (box27924_0_gram25_right.bind (run row27924Orientation.signs 32 0xa174a793a3b2a1b2b1a2ba62b152a2812130321021a8a2b6b2a6b2738273ba62b732a281a371ba9021303210b2a6b2738273a781a281a081ba9021303210a184a0849783827381732173b0738073b753537132717031)) = box27924_0_gram27_run0 := by decide +kernel

private def box27924_0_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram27_run0.bind (run row27924Orientation.signs 11 0xa174a793a3b2a1b2b1a2ba62b152a2812130321021a8))).map Grid.toRows)
private def box27924_0_gram27_run32 : Option (Grid 12) := box27924_0_gram27_run32Rows.map Grid.ofRows
private theorem box27924_0_gram27_run32_eq : (box27924_0_gram27_run0.bind (run row27924Orientation.signs 11 0xa174a793a3b2a1b2b1a2ba62b152a2812130321021a8)) = box27924_0_gram27_run32 := by decide +kernel

private theorem box27924_0_gram27_run : box27924_0_gram25_right.bind (run row27924Orientation.signs 43 0xa174a793a3b2a1b2b1a2ba62b152a2812130321021a8a2b6b2a6b2738273ba62b732a281a371ba9021303210b2a6b2738273a781a281a081ba9021303210a184a0849783827381732173b0738073b753537132717031) = box27924_0_gram27_run32 :=
  run_from_eq row27924Orientation.signs 32 11 0xa174a793a3b2a1b2b1a2ba62b152a2812130321021a8a2b6b2a6b2738273ba62b732a281a371ba9021303210b2a6b2738273a781a281a081ba9021303210a184a0849783827381732173b0738073b753537132717031 box27924_0_gram27_run0_eq (box27924_0_gram27_run32_eq)

def box27924_0_gram27 : Tree 12 := .close 43 0xa174a793a3b2a1b2b1a2ba62b152a2812130321021a8a2b6b2a6b2738273ba62b732a281a371ba9021303210b2a6b2738273a781a281a081ba9021303210a184a0849783827381732173b0738073b753537132717031
private theorem box27924_0_gram27_checked : box27924_0_gram27.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box27924_0_gram27_run (by decide +kernel)

def box27924_0_gram25 : Tree 12 := .split 2 0x54718271 3 7 (70837326072187) box27924_0_gram26 box27924_0_gram27
private theorem box27924_0_gram25_checked : box27924_0_gram25.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box27924_0_gram25_run box27924_0_gram25_left_eq box27924_0_gram25_right_eq box27924_0_gram26_checked box27924_0_gram27_checked

private def box27924_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram24_right.bind (run row27924Orientation.signs 3 0xa574a7815471))).map Grid.toRows)
private def box27924_0_gram28_run0 : Option (Grid 12) := box27924_0_gram28_run0Rows.map Grid.ofRows
private theorem box27924_0_gram28_run0_eq : (box27924_0_gram24_right.bind (run row27924Orientation.signs 3 0xa574a7815471)) = box27924_0_gram28_run0 := by decide +kernel

private theorem box27924_0_gram28_run : box27924_0_gram24_right.bind (run row27924Orientation.signs 3 0xa574a7815471) = box27924_0_gram28_run0 :=
  box27924_0_gram28_run0_eq

private def box27924_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram28_run0 0 0 3 7 (70837326072187) false).map Grid.toRows)
private def box27924_0_gram28_left : Option (Grid 12) := box27924_0_gram28_leftRows.map Grid.ofRows
private theorem box27924_0_gram28_left_eq : splitChild? row27924Orientation.signs box27924_0_gram28_run0 0 0 3 7 (70837326072187) false = box27924_0_gram28_left := by decide +kernel

private def box27924_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram28_run0 0 0 3 7 (70837326072187) true).map Grid.toRows)
private def box27924_0_gram28_right : Option (Grid 12) := box27924_0_gram28_rightRows.map Grid.ofRows
private theorem box27924_0_gram28_right_eq : splitChild? row27924Orientation.signs box27924_0_gram28_run0 0 0 3 7 (70837326072187) true = box27924_0_gram28_right := by decide +kernel

private def box27924_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram28_left.bind (run row27924Orientation.signs 20 0xb2a6b273ba53b753a352a391a2815341a574a174827391732173a791437132704375978391737031))).map Grid.toRows)
private def box27924_0_gram29_run0 : Option (Grid 12) := box27924_0_gram29_run0Rows.map Grid.ofRows
private theorem box27924_0_gram29_run0_eq : (box27924_0_gram28_left.bind (run row27924Orientation.signs 20 0xb2a6b273ba53b753a352a391a2815341a574a174827391732173a791437132704375978391737031)) = box27924_0_gram29_run0 := by decide +kernel

private theorem box27924_0_gram29_run : box27924_0_gram28_left.bind (run row27924Orientation.signs 20 0xb2a6b273ba53b753a352a391a2815341a574a174827391732173a791437132704375978391737031) = box27924_0_gram29_run0 :=
  box27924_0_gram29_run0_eq

def box27924_0_gram29 : Tree 12 := .close 20 0xb2a6b273ba53b753a352a391a2815341a574a174827391732173a791437132704375978391737031
private theorem box27924_0_gram29_checked : box27924_0_gram29.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box27924_0_gram29_run (by decide +kernel)

private def box27924_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram28_right.bind (run row27924Orientation.signs 32 0xb2a6b273ba53b753ba62a352a391a281827153412190a2b692b6b2a6a574a174b2739273827391739073ba53a791a2814371ba902180327092874375a184a0849783827391738173b0738073b75353717031))).map Grid.toRows)
private def box27924_0_gram30_run0 : Option (Grid 12) := box27924_0_gram30_run0Rows.map Grid.ofRows
private theorem box27924_0_gram30_run0_eq : (box27924_0_gram28_right.bind (run row27924Orientation.signs 32 0xb2a6b273ba53b753ba62a352a391a281827153412190a2b692b6b2a6a574a174b2739273827391739073ba53a791a2814371ba902180327092874375a184a0849783827391738173b0738073b75353717031)) = box27924_0_gram30_run0 := by decide +kernel

private def box27924_0_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram30_run0.bind (run row27924Orientation.signs 9 0xb2a6b273ba53b753ba62a352a391a2818271))).map Grid.toRows)
private def box27924_0_gram30_run32 : Option (Grid 12) := box27924_0_gram30_run32Rows.map Grid.ofRows
private theorem box27924_0_gram30_run32_eq : (box27924_0_gram30_run0.bind (run row27924Orientation.signs 9 0xb2a6b273ba53b753ba62a352a391a2818271)) = box27924_0_gram30_run32 := by decide +kernel

private theorem box27924_0_gram30_run : box27924_0_gram28_right.bind (run row27924Orientation.signs 41 0xb2a6b273ba53b753ba62a352a391a281827153412190a2b692b6b2a6a574a174b2739273827391739073ba53a791a2814371ba902180327092874375a184a0849783827391738173b0738073b75353717031) = box27924_0_gram30_run32 :=
  run_from_eq row27924Orientation.signs 32 9 0xb2a6b273ba53b753ba62a352a391a281827153412190a2b692b6b2a6a574a174b2739273827391739073ba53a791a2814371ba902180327092874375a184a0849783827391738173b0738073b75353717031 box27924_0_gram30_run0_eq (box27924_0_gram30_run32_eq)

def box27924_0_gram30 : Tree 12 := .close 41 0xb2a6b273ba53b753ba62a352a391a281827153412190a2b692b6b2a6a574a174b2739273827391739073ba53a791a2814371ba902180327092874375a184a0849783827391738173b0738073b75353717031
private theorem box27924_0_gram30_checked : box27924_0_gram30.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box27924_0_gram30_run (by decide +kernel)

def box27924_0_gram28 : Tree 12 := .split 3 0xa574a7815471 3 7 (70837326072187) box27924_0_gram29 box27924_0_gram30
private theorem box27924_0_gram28_checked : box27924_0_gram28.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box27924_0_gram28_run box27924_0_gram28_left_eq box27924_0_gram28_right_eq box27924_0_gram29_checked box27924_0_gram30_checked

def box27924_0_gram24 : Tree 12 := .split 1 0x9783 1 7 (-85065168438236) box27924_0_gram25 box27924_0_gram28
private theorem box27924_0_gram24_checked : box27924_0_gram24.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box27924_0_gram24_run box27924_0_gram24_left_eq box27924_0_gram24_right_eq box27924_0_gram25_checked box27924_0_gram28_checked

def box27924_0_gram16 : Tree 12 := .split 1 0x5471 3 7 (51761510072761) box27924_0_gram17 box27924_0_gram24
private theorem box27924_0_gram16_checked : box27924_0_gram16.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box27924_0_gram16_run box27924_0_gram16_left_eq box27924_0_gram16_right_eq box27924_0_gram17_checked box27924_0_gram24_checked

private def box27924_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram15_right.bind (run row27924Orientation.signs 32 0xa172a742a281827142714231a721213032102187a2b682a532a5a574ba53a352a78185712150a2b6a1747154ba53b253a352a78153413250a2b6ba53b253a253a352547143715071703132504375a574a17471545471507170317154a781547171545471854171545471))).map Grid.toRows)
private def box27924_0_gram31_run0 : Option (Grid 12) := box27924_0_gram31_run0Rows.map Grid.ofRows
private theorem box27924_0_gram31_run0_eq : (box27924_0_gram15_right.bind (run row27924Orientation.signs 32 0xa172a742a281827142714231a721213032102187a2b682a532a5a574ba53a352a78185712150a2b6a1747154ba53b253a352a78153413250a2b6ba53b253a253a352547143715071703132504375a574a17471545471507170317154a781547171545471854171545471)) = box27924_0_gram31_run0 := by decide +kernel

private def box27924_0_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram31_run0.bind (run row27924Orientation.signs 21 0xa172a742a281827142714231a721213032102187a2b682a532a5a574ba53a352a78185712150a2b6a174))).map Grid.toRows)
private def box27924_0_gram31_run32 : Option (Grid 12) := box27924_0_gram31_run32Rows.map Grid.ofRows
private theorem box27924_0_gram31_run32_eq : (box27924_0_gram31_run0.bind (run row27924Orientation.signs 21 0xa172a742a281827142714231a721213032102187a2b682a532a5a574ba53a352a78185712150a2b6a174)) = box27924_0_gram31_run32 := by decide +kernel

private theorem box27924_0_gram31_run : box27924_0_gram15_right.bind (run row27924Orientation.signs 53 0xa172a742a281827142714231a721213032102187a2b682a532a5a574ba53a352a78185712150a2b6a1747154ba53b253a352a78153413250a2b6ba53b253a253a352547143715071703132504375a574a17471545471507170317154a781547171545471854171545471) = box27924_0_gram31_run32 :=
  run_from_eq row27924Orientation.signs 32 21 0xa172a742a281827142714231a721213032102187a2b682a532a5a574ba53a352a78185712150a2b6a1747154ba53b253a352a78153413250a2b6ba53b253a253a352547143715071703132504375a574a17471545471507170317154a781547171545471854171545471 box27924_0_gram31_run0_eq (box27924_0_gram31_run32_eq)

def box27924_0_gram31 : Tree 12 := .close 53 0xa172a742a281827142714231a721213032102187a2b682a532a5a574ba53a352a78185712150a2b6a1747154ba53b253a352a78153413250a2b6ba53b253a253a352547143715071703132504375a574a17471545471507170317154a781547171545471854171545471
private theorem box27924_0_gram31_checked : box27924_0_gram31.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box27924_0_gram31_run (by decide +kernel)

def box27924_0_gram15 : Tree 12 := .split 0 0x0 1 7 (-61246738316794) box27924_0_gram16 box27924_0_gram31
private theorem box27924_0_gram15_checked : box27924_0_gram15.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box27924_0_gram15_run box27924_0_gram15_left_eq box27924_0_gram15_right_eq box27924_0_gram16_checked box27924_0_gram31_checked

private def box27924_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram14_right.bind (run row27924Orientation.signs 32 0x7398b39753977095b7939783502121807398978395738073b7537398709597839573827350217398b397b79397837398917597837398928797838273b75373989783))).map Grid.toRows)
private def box27924_0_gram32_run0 : Option (Grid 12) := box27924_0_gram32_run0Rows.map Grid.ofRows
private theorem box27924_0_gram32_run0_eq : (box27924_0_gram14_right.bind (run row27924Orientation.signs 32 0x7398b39753977095b7939783502121807398978395738073b7537398709597839573827350217398b397b79397837398917597837398928797838273b75373989783)) = box27924_0_gram32_run0 := by decide +kernel

private def box27924_0_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram32_run0.bind (run row27924Orientation.signs 1 0x7398))).map Grid.toRows)
private def box27924_0_gram32_run32 : Option (Grid 12) := box27924_0_gram32_run32Rows.map Grid.ofRows
private theorem box27924_0_gram32_run32_eq : (box27924_0_gram32_run0.bind (run row27924Orientation.signs 1 0x7398)) = box27924_0_gram32_run32 := by decide +kernel

private theorem box27924_0_gram32_run : box27924_0_gram14_right.bind (run row27924Orientation.signs 33 0x7398b39753977095b7939783502121807398978395738073b7537398709597839573827350217398b397b79397837398917597837398928797838273b75373989783) = box27924_0_gram32_run32 :=
  run_from_eq row27924Orientation.signs 32 1 0x7398b39753977095b7939783502121807398978395738073b7537398709597839573827350217398b397b79397837398917597837398928797838273b75373989783 box27924_0_gram32_run0_eq (box27924_0_gram32_run32_eq)

private def box27924_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram32_run32 0 0 1 7 (-61246738316794) false).map Grid.toRows)
private def box27924_0_gram32_left : Option (Grid 12) := box27924_0_gram32_leftRows.map Grid.ofRows
private theorem box27924_0_gram32_left_eq : splitChild? row27924Orientation.signs box27924_0_gram32_run32 0 0 1 7 (-61246738316794) false = box27924_0_gram32_left := by decide +kernel

private def box27924_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_0_gram32_run32 0 0 1 7 (-61246738316794) true).map Grid.toRows)
private def box27924_0_gram32_right : Option (Grid 12) := box27924_0_gram32_rightRows.map Grid.ofRows
private theorem box27924_0_gram32_right_eq : splitChild? row27924Orientation.signs box27924_0_gram32_run32 0 0 1 7 (-61246738316794) true = box27924_0_gram32_right := by decide +kernel

private def box27924_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram32_left.bind (run row27924Orientation.signs 30 0x21a8a2b6a1848193b27382739173b75382a1ba90218032107398b3972197a184a084b79381939783927382739173b0738073b7538271327170313210))).map Grid.toRows)
private def box27924_0_gram33_run0 : Option (Grid 12) := box27924_0_gram33_run0Rows.map Grid.ofRows
private theorem box27924_0_gram33_run0_eq : (box27924_0_gram32_left.bind (run row27924Orientation.signs 30 0x21a8a2b6a1848193b27382739173b75382a1ba90218032107398b3972197a184a084b79381939783927382739173b0738073b7538271327170313210)) = box27924_0_gram33_run0 := by decide +kernel

private theorem box27924_0_gram33_run : box27924_0_gram32_left.bind (run row27924Orientation.signs 30 0x21a8a2b6a1848193b27382739173b75382a1ba90218032107398b3972197a184a084b79381939783927382739173b0738073b7538271327170313210) = box27924_0_gram33_run0 :=
  box27924_0_gram33_run0_eq

def box27924_0_gram33 : Tree 12 := .close 30 0x21a8a2b6a1848193b27382739173b75382a1ba90218032107398b3972197a184a084b79381939783927382739173b0738073b7538271327170313210
private theorem box27924_0_gram33_checked : box27924_0_gram33.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box27924_0_gram33_run (by decide +kernel)

private def box27924_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_0_gram32_right.bind (run row27924Orientation.signs 14 0x92a1a28192718271213032a5a395a184a574715491738173a7815471))).map Grid.toRows)
private def box27924_0_gram34_run0 : Option (Grid 12) := box27924_0_gram34_run0Rows.map Grid.ofRows
private theorem box27924_0_gram34_run0_eq : (box27924_0_gram32_right.bind (run row27924Orientation.signs 14 0x92a1a28192718271213032a5a395a184a574715491738173a7815471)) = box27924_0_gram34_run0 := by decide +kernel

private theorem box27924_0_gram34_run : box27924_0_gram32_right.bind (run row27924Orientation.signs 14 0x92a1a28192718271213032a5a395a184a574715491738173a7815471) = box27924_0_gram34_run0 :=
  box27924_0_gram34_run0_eq

def box27924_0_gram34 : Tree 12 := .close 14 0x92a1a28192718271213032a5a395a184a574715491738173a7815471
private theorem box27924_0_gram34_checked : box27924_0_gram34.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box27924_0_gram34_run (by decide +kernel)

def box27924_0_gram32 : Tree 12 := .split 33 0x7398b39753977095b7939783502121807398978395738073b7537398709597839573827350217398b397b79397837398917597837398928797838273b75373989783 1 7 (-61246738316794) box27924_0_gram33 box27924_0_gram34
private theorem box27924_0_gram32_checked : box27924_0_gram32.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box27924_0_gram32_run box27924_0_gram32_left_eq box27924_0_gram32_right_eq box27924_0_gram33_checked box27924_0_gram34_checked

def box27924_0_gram14 : Tree 12 := .split 0 0x0 3 7 (89913142071613) box27924_0_gram15 box27924_0_gram32
private theorem box27924_0_gram14_checked : box27924_0_gram14.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27924_0_gram14_run box27924_0_gram14_left_eq box27924_0_gram14_right_eq box27924_0_gram15_checked box27924_0_gram32_checked

def box27924_0_gram0 : Tree 12 := .split 5 0xa0413210a184b0932150 1 7 (-108883598559678) box27924_0_gram1 box27924_0_gram14
private theorem box27924_0_gram0_checked : box27924_0_gram0.checkToFrom row27924Orientation.signs (fun _ => false) box27924_0_start = true :=
  Tree.checkToFrom_split_eq box27924_0_gram0_run box27924_0_gram0_left_eq box27924_0_gram0_right_eq box27924_0_gram1_checked box27924_0_gram14_checked

def box27924_0 : CoherenceTree 12 := .box box27924_0_gram0

theorem box27924_0_checked : box27924_0.withAngles row27924Pattern row27924Orientation.signs row27924Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27924Pattern) (s := row27924Orientation.signs) (cuts := row27924Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27924_0_gram0)
    box27924_0_start_eq box27924_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
