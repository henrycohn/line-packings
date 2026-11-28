module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27924 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27924_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27924Pattern row27924Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27924_2_start : Option (Grid 12) := box27924_2_startRows.map Grid.ofRows
private theorem box27924_2_start_eq : (some (angleStart row27924Pattern row27924Cuts (204526754952379, 204896190859312))) = box27924_2_start := by decide +kernel

private def box27924_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_start.bind (run row27924Orientation.signs 5 0x3210a0412150a184b093))).map Grid.toRows)
private def box27924_2_gram0_run0 : Option (Grid 12) := box27924_2_gram0_run0Rows.map Grid.ofRows
private theorem box27924_2_gram0_run0_eq : (box27924_2_start.bind (run row27924Orientation.signs 5 0x3210a0412150a184b093)) = box27924_2_gram0_run0 := by decide +kernel

private theorem box27924_2_gram0_run : box27924_2_start.bind (run row27924Orientation.signs 5 0x3210a0412150a184b093) = box27924_2_gram0_run0 :=
  box27924_2_gram0_run0_eq

private def box27924_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram0_run0 0 0 1 7 (-110324860391599) false).map Grid.toRows)
private def box27924_2_gram0_left : Option (Grid 12) := box27924_2_gram0_leftRows.map Grid.ofRows
private theorem box27924_2_gram0_left_eq : splitChild? row27924Orientation.signs box27924_2_gram0_run0 0 0 1 7 (-110324860391599) false = box27924_2_gram0_left := by decide +kernel

private def box27924_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram0_run0 0 0 1 7 (-110324860391599) true).map Grid.toRows)
private def box27924_2_gram0_right : Option (Grid 12) := box27924_2_gram0_rightRows.map Grid.ofRows
private theorem box27924_2_gram0_right_eq : splitChild? row27924Orientation.signs box27924_2_gram0_run0 0 0 1 7 (-110324860391599) true = box27924_2_gram0_right := by decide +kernel

private def box27924_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram0_left.bind (run row27924Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27924_2_gram1_run0 : Option (Grid 12) := box27924_2_gram1_run0Rows.map Grid.ofRows
private theorem box27924_2_gram1_run0_eq : (box27924_2_gram0_left.bind (run row27924Orientation.signs 1 0x8271)) = box27924_2_gram1_run0 := by decide +kernel

private theorem box27924_2_gram1_run : box27924_2_gram0_left.bind (run row27924Orientation.signs 1 0x8271) = box27924_2_gram1_run0 :=
  box27924_2_gram1_run0_eq

private def box27924_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram1_run0 0 0 3 7 (82005977891477) false).map Grid.toRows)
private def box27924_2_gram1_left : Option (Grid 12) := box27924_2_gram1_leftRows.map Grid.ofRows
private theorem box27924_2_gram1_left_eq : splitChild? row27924Orientation.signs box27924_2_gram1_run0 0 0 3 7 (82005977891477) false = box27924_2_gram1_left := by decide +kernel

private def box27924_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram1_run0 0 0 3 7 (82005977891477) true).map Grid.toRows)
private def box27924_2_gram1_right : Option (Grid 12) := box27924_2_gram1_rightRows.map Grid.ofRows
private theorem box27924_2_gram1_right_eq : splitChild? row27924Orientation.signs box27924_2_gram1_run0 0 0 3 7 (82005977891477) true = box27924_2_gram1_right := by decide +kernel

private theorem box27924_2_gram2_run : box27924_2_gram1_left.bind (run row27924Orientation.signs 0 0x0) = box27924_2_gram1_left :=
  run_from_zero row27924Orientation.signs 0 box27924_2_gram1_left

private def box27924_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram1_left 0 0 1 7 (-157151860105217) false).map Grid.toRows)
private def box27924_2_gram2_left : Option (Grid 12) := box27924_2_gram2_leftRows.map Grid.ofRows
private theorem box27924_2_gram2_left_eq : splitChild? row27924Orientation.signs box27924_2_gram1_left 0 0 1 7 (-157151860105217) false = box27924_2_gram2_left := by decide +kernel

private def box27924_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram1_left 0 0 1 7 (-157151860105217) true).map Grid.toRows)
private def box27924_2_gram2_right : Option (Grid 12) := box27924_2_gram2_rightRows.map Grid.ofRows
private theorem box27924_2_gram2_right_eq : splitChild? row27924Orientation.signs box27924_2_gram1_left 0 0 1 7 (-157151860105217) true = box27924_2_gram2_right := by decide +kernel

private def box27924_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram2_left.bind (run row27924Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27924_2_gram3_run0 : Option (Grid 12) := box27924_2_gram3_run0Rows.map Grid.ofRows
private theorem box27924_2_gram3_run0_eq : (box27924_2_gram2_left.bind (run row27924Orientation.signs 2 0x31203271)) = box27924_2_gram3_run0 := by decide +kernel

private theorem box27924_2_gram3_run : box27924_2_gram2_left.bind (run row27924Orientation.signs 2 0x31203271) = box27924_2_gram3_run0 :=
  box27924_2_gram3_run0_eq

def box27924_2_gram3 : Tree 12 := .close 2 0x31203271
private theorem box27924_2_gram3_checked : box27924_2_gram3.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27924_2_gram3_run (by decide +kernel)

private theorem box27924_2_gram4_run : box27924_2_gram2_right.bind (run row27924Orientation.signs 0 0x0) = box27924_2_gram2_right :=
  run_from_zero row27924Orientation.signs 0 box27924_2_gram2_right

private def box27924_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram2_right 0 0 3 7 (48879753907681) false).map Grid.toRows)
private def box27924_2_gram4_left : Option (Grid 12) := box27924_2_gram4_leftRows.map Grid.ofRows
private theorem box27924_2_gram4_left_eq : splitChild? row27924Orientation.signs box27924_2_gram2_right 0 0 3 7 (48879753907681) false = box27924_2_gram4_left := by decide +kernel

private def box27924_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram2_right 0 0 3 7 (48879753907681) true).map Grid.toRows)
private def box27924_2_gram4_right : Option (Grid 12) := box27924_2_gram4_rightRows.map Grid.ofRows
private theorem box27924_2_gram4_right_eq : splitChild? row27924Orientation.signs box27924_2_gram2_right 0 0 3 7 (48879753907681) true = box27924_2_gram4_right := by decide +kernel

private def box27924_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram4_left.bind (run row27924Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27924_2_gram5_run0 : Option (Grid 12) := box27924_2_gram5_run0Rows.map Grid.ofRows
private theorem box27924_2_gram5_run0_eq : (box27924_2_gram4_left.bind (run row27924Orientation.signs 1 0xb753)) = box27924_2_gram5_run0 := by decide +kernel

private theorem box27924_2_gram5_run : box27924_2_gram4_left.bind (run row27924Orientation.signs 1 0xb753) = box27924_2_gram5_run0 :=
  box27924_2_gram5_run0_eq

private def box27924_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram5_run0 0 0 1 7 (-133738360248408) false).map Grid.toRows)
private def box27924_2_gram5_left : Option (Grid 12) := box27924_2_gram5_leftRows.map Grid.ofRows
private theorem box27924_2_gram5_left_eq : splitChild? row27924Orientation.signs box27924_2_gram5_run0 0 0 1 7 (-133738360248408) false = box27924_2_gram5_left := by decide +kernel

private def box27924_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram5_run0 0 0 1 7 (-133738360248408) true).map Grid.toRows)
private def box27924_2_gram5_right : Option (Grid 12) := box27924_2_gram5_rightRows.map Grid.ofRows
private theorem box27924_2_gram5_right_eq : splitChild? row27924Orientation.signs box27924_2_gram5_run0 0 0 1 7 (-133738360248408) true = box27924_2_gram5_right := by decide +kernel

private def box27924_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram5_left.bind (run row27924Orientation.signs 9 0x2130321021303210a2812130b17582713271))).map Grid.toRows)
private def box27924_2_gram6_run0 : Option (Grid 12) := box27924_2_gram6_run0Rows.map Grid.ofRows
private theorem box27924_2_gram6_run0_eq : (box27924_2_gram5_left.bind (run row27924Orientation.signs 9 0x2130321021303210a2812130b17582713271)) = box27924_2_gram6_run0 := by decide +kernel

private theorem box27924_2_gram6_run : box27924_2_gram5_left.bind (run row27924Orientation.signs 9 0x2130321021303210a2812130b17582713271) = box27924_2_gram6_run0 :=
  box27924_2_gram6_run0_eq

private def box27924_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram6_run0 0 0 3 7 (32316641915783) false).map Grid.toRows)
private def box27924_2_gram6_left : Option (Grid 12) := box27924_2_gram6_leftRows.map Grid.ofRows
private theorem box27924_2_gram6_left_eq : splitChild? row27924Orientation.signs box27924_2_gram6_run0 0 0 3 7 (32316641915783) false = box27924_2_gram6_left := by decide +kernel

private def box27924_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram6_run0 0 0 3 7 (32316641915783) true).map Grid.toRows)
private def box27924_2_gram6_right : Option (Grid 12) := box27924_2_gram6_rightRows.map Grid.ofRows
private theorem box27924_2_gram6_right_eq : splitChild? row27924Orientation.signs box27924_2_gram6_run0 0 0 3 7 (32316641915783) true = box27924_2_gram6_right := by decide +kernel

private def box27924_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram6_left.bind (run row27924Orientation.signs 16 0x321021a832b7b397a2b6b2a6b273b753ba815321b3979783b8735273b7535321))).map Grid.toRows)
private def box27924_2_gram7_run0 : Option (Grid 12) := box27924_2_gram7_run0Rows.map Grid.ofRows
private theorem box27924_2_gram7_run0_eq : (box27924_2_gram6_left.bind (run row27924Orientation.signs 16 0x321021a832b7b397a2b6b2a6b273b753ba815321b3979783b8735273b7535321)) = box27924_2_gram7_run0 := by decide +kernel

private theorem box27924_2_gram7_run : box27924_2_gram6_left.bind (run row27924Orientation.signs 16 0x321021a832b7b397a2b6b2a6b273b753ba815321b3979783b8735273b7535321) = box27924_2_gram7_run0 :=
  box27924_2_gram7_run0_eq

def box27924_2_gram7 : Tree 12 := .close 16 0x321021a832b7b397a2b6b2a6b273b753ba815321b3979783b8735273b7535321
private theorem box27924_2_gram7_checked : box27924_2_gram7.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27924_2_gram7_run (by decide +kernel)

private def box27924_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram6_right.bind (run row27924Orientation.signs 22 0xb2a6b253ba62a281ba215321ba9021303210b397b175a0849783b273827352732173b0738073b75332717031))).map Grid.toRows)
private def box27924_2_gram8_run0 : Option (Grid 12) := box27924_2_gram8_run0Rows.map Grid.ofRows
private theorem box27924_2_gram8_run0_eq : (box27924_2_gram6_right.bind (run row27924Orientation.signs 22 0xb2a6b253ba62a281ba215321ba9021303210b397b175a0849783b273827352732173b0738073b75332717031)) = box27924_2_gram8_run0 := by decide +kernel

private theorem box27924_2_gram8_run : box27924_2_gram6_right.bind (run row27924Orientation.signs 22 0xb2a6b253ba62a281ba215321ba9021303210b397b175a0849783b273827352732173b0738073b75332717031) = box27924_2_gram8_run0 :=
  box27924_2_gram8_run0_eq

def box27924_2_gram8 : Tree 12 := .close 22 0xb2a6b253ba62a281ba215321ba9021303210b397b175a0849783b273827352732173b0738073b75332717031
private theorem box27924_2_gram8_checked : box27924_2_gram8.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box27924_2_gram8_run (by decide +kernel)

def box27924_2_gram6 : Tree 12 := .split 9 0x2130321021303210a2812130b17582713271 3 7 (32316641915783) box27924_2_gram7 box27924_2_gram8
private theorem box27924_2_gram6_checked : box27924_2_gram6.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box27924_2_gram6_run box27924_2_gram6_left_eq box27924_2_gram6_right_eq box27924_2_gram7_checked box27924_2_gram8_checked

private def box27924_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram5_right.bind (run row27924Orientation.signs 9 0x91b7b175b753534143713210437521735471))).map Grid.toRows)
private def box27924_2_gram9_run0 : Option (Grid 12) := box27924_2_gram9_run0Rows.map Grid.ofRows
private theorem box27924_2_gram9_run0_eq : (box27924_2_gram5_right.bind (run row27924Orientation.signs 9 0x91b7b175b753534143713210437521735471)) = box27924_2_gram9_run0 := by decide +kernel

private theorem box27924_2_gram9_run : box27924_2_gram5_right.bind (run row27924Orientation.signs 9 0x91b7b175b753534143713210437521735471) = box27924_2_gram9_run0 :=
  box27924_2_gram9_run0_eq

private def box27924_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram9_run0 0 0 3 7 (32316641915783) false).map Grid.toRows)
private def box27924_2_gram9_left : Option (Grid 12) := box27924_2_gram9_leftRows.map Grid.ofRows
private theorem box27924_2_gram9_left_eq : splitChild? row27924Orientation.signs box27924_2_gram9_run0 0 0 3 7 (32316641915783) false = box27924_2_gram9_left := by decide +kernel

private def box27924_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram9_run0 0 0 3 7 (32316641915783) true).map Grid.toRows)
private def box27924_2_gram9_right : Option (Grid 12) := box27924_2_gram9_rightRows.map Grid.ofRows
private theorem box27924_2_gram9_right_eq : splitChild? row27924Orientation.signs box27924_2_gram9_run0 0 0 3 7 (32316641915783) true = box27924_2_gram9_right := by decide +kernel

private def box27924_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram9_left.bind (run row27924Orientation.signs 17 0xa793b873b273b173b753a281b4515341b39743752173b75353413270978343717031))).map Grid.toRows)
private def box27924_2_gram10_run0 : Option (Grid 12) := box27924_2_gram10_run0Rows.map Grid.ofRows
private theorem box27924_2_gram10_run0_eq : (box27924_2_gram9_left.bind (run row27924Orientation.signs 17 0xa793b873b273b173b753a281b4515341b39743752173b75353413270978343717031)) = box27924_2_gram10_run0 := by decide +kernel

private theorem box27924_2_gram10_run : box27924_2_gram9_left.bind (run row27924Orientation.signs 17 0xa793b873b273b173b753a281b4515341b39743752173b75353413270978343717031) = box27924_2_gram10_run0 :=
  box27924_2_gram10_run0_eq

private def box27924_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram10_run0 0 0 1 7 (-122031610320004) false).map Grid.toRows)
private def box27924_2_gram10_left : Option (Grid 12) := box27924_2_gram10_leftRows.map Grid.ofRows
private theorem box27924_2_gram10_left_eq : splitChild? row27924Orientation.signs box27924_2_gram10_run0 0 0 1 7 (-122031610320004) false = box27924_2_gram10_left := by decide +kernel

private def box27924_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram10_run0 0 0 1 7 (-122031610320004) true).map Grid.toRows)
private def box27924_2_gram10_right : Option (Grid 12) := box27924_2_gram10_rightRows.map Grid.ofRows
private theorem box27924_2_gram10_right_eq : splitChild? row27924Orientation.signs box27924_2_gram10_run0 0 0 1 7 (-122031610320004) true = box27924_2_gram10_right := by decide +kernel

private def box27924_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram10_left.bind (run row27924Orientation.signs 16 0xb2a6ba84b873b273b753b453a281ba71827153413270b1752173547143717031))).map Grid.toRows)
private def box27924_2_gram11_run0 : Option (Grid 12) := box27924_2_gram11_run0Rows.map Grid.ofRows
private theorem box27924_2_gram11_run0_eq : (box27924_2_gram10_left.bind (run row27924Orientation.signs 16 0xb2a6ba84b873b273b753b453a281ba71827153413270b1752173547143717031)) = box27924_2_gram11_run0 := by decide +kernel

private theorem box27924_2_gram11_run : box27924_2_gram10_left.bind (run row27924Orientation.signs 16 0xb2a6ba84b873b273b753b453a281ba71827153413270b1752173547143717031) = box27924_2_gram11_run0 :=
  box27924_2_gram11_run0_eq

def box27924_2_gram11 : Tree 12 := .close 16 0xb2a6ba84b873b273b753b453a281ba71827153413270b1752173547143717031
private theorem box27924_2_gram11_checked : box27924_2_gram11.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box27924_2_gram11_run (by decide +kernel)

private def box27924_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram10_right.bind (run row27924Orientation.signs 10 0x321021a832b7a2b6b2a6ba84b453ba7154714371))).map Grid.toRows)
private def box27924_2_gram12_run0 : Option (Grid 12) := box27924_2_gram12_run0Rows.map Grid.ofRows
private theorem box27924_2_gram12_run0_eq : (box27924_2_gram10_right.bind (run row27924Orientation.signs 10 0x321021a832b7a2b6b2a6ba84b453ba7154714371)) = box27924_2_gram12_run0 := by decide +kernel

private theorem box27924_2_gram12_run : box27924_2_gram10_right.bind (run row27924Orientation.signs 10 0x321021a832b7a2b6b2a6ba84b453ba7154714371) = box27924_2_gram12_run0 :=
  box27924_2_gram12_run0_eq

def box27924_2_gram12 : Tree 12 := .close 10 0x321021a832b7a2b6b2a6ba84b453ba7154714371
private theorem box27924_2_gram12_checked : box27924_2_gram12.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box27924_2_gram12_run (by decide +kernel)

def box27924_2_gram10 : Tree 12 := .split 17 0xa793b873b273b173b753a281b4515341b39743752173b75353413270978343717031 1 7 (-122031610320004) box27924_2_gram11 box27924_2_gram12
private theorem box27924_2_gram10_checked : box27924_2_gram10.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box27924_2_gram10_run box27924_2_gram10_left_eq box27924_2_gram10_right_eq box27924_2_gram11_checked box27924_2_gram12_checked

private def box27924_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram9_right.bind (run row27924Orientation.signs 31 0x321021a832b7a2b6b2a6a174b2738273b753a791a281ba9021303210b397a08482739173b073b7535341403121303210b397978321738073437132717031))).map Grid.toRows)
private def box27924_2_gram13_run0 : Option (Grid 12) := box27924_2_gram13_run0Rows.map Grid.ofRows
private theorem box27924_2_gram13_run0_eq : (box27924_2_gram9_right.bind (run row27924Orientation.signs 31 0x321021a832b7a2b6b2a6a174b2738273b753a791a281ba9021303210b397a08482739173b073b7535341403121303210b397978321738073437132717031)) = box27924_2_gram13_run0 := by decide +kernel

private theorem box27924_2_gram13_run : box27924_2_gram9_right.bind (run row27924Orientation.signs 31 0x321021a832b7a2b6b2a6a174b2738273b753a791a281ba9021303210b397a08482739173b073b7535341403121303210b397978321738073437132717031) = box27924_2_gram13_run0 :=
  box27924_2_gram13_run0_eq

def box27924_2_gram13 : Tree 12 := .close 31 0x321021a832b7a2b6b2a6a174b2738273b753a791a281ba9021303210b397a08482739173b073b7535341403121303210b397978321738073437132717031
private theorem box27924_2_gram13_checked : box27924_2_gram13.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box27924_2_gram13_run (by decide +kernel)

def box27924_2_gram9 : Tree 12 := .split 9 0x91b7b175b753534143713210437521735471 3 7 (32316641915783) box27924_2_gram10 box27924_2_gram13
private theorem box27924_2_gram9_checked : box27924_2_gram9.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box27924_2_gram9_run box27924_2_gram9_left_eq box27924_2_gram9_right_eq box27924_2_gram10_checked box27924_2_gram13_checked

def box27924_2_gram5 : Tree 12 := .split 1 0xb753 1 7 (-133738360248408) box27924_2_gram6 box27924_2_gram9
private theorem box27924_2_gram5_checked : box27924_2_gram5.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box27924_2_gram5_run box27924_2_gram5_left_eq box27924_2_gram5_right_eq box27924_2_gram6_checked box27924_2_gram9_checked

private def box27924_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram4_right.bind (run row27924Orientation.signs 32 0x321021ba32b7a2b6b2a6b175b273b753ba62b732a281ba21532121303210a2b6b2a6b2738273b753ba62a281ba21532121303210b2a6b2738273b753a2815321ba9021303210827321303210b175a0842173b0738073b75332717031))).map Grid.toRows)
private def box27924_2_gram14_run0 : Option (Grid 12) := box27924_2_gram14_run0Rows.map Grid.ofRows
private theorem box27924_2_gram14_run0_eq : (box27924_2_gram4_right.bind (run row27924Orientation.signs 32 0x321021ba32b7a2b6b2a6b175b273b753ba62b732a281ba21532121303210a2b6b2a6b2738273b753ba62a281ba21532121303210b2a6b2738273b753a2815321ba9021303210827321303210b175a0842173b0738073b75332717031)) = box27924_2_gram14_run0 := by decide +kernel

private def box27924_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram14_run0.bind (run row27924Orientation.signs 14 0x321021ba32b7a2b6b2a6b175b273b753ba62b732a281ba2153212130))).map Grid.toRows)
private def box27924_2_gram14_run32 : Option (Grid 12) := box27924_2_gram14_run32Rows.map Grid.ofRows
private theorem box27924_2_gram14_run32_eq : (box27924_2_gram14_run0.bind (run row27924Orientation.signs 14 0x321021ba32b7a2b6b2a6b175b273b753ba62b732a281ba2153212130)) = box27924_2_gram14_run32 := by decide +kernel

private theorem box27924_2_gram14_run : box27924_2_gram4_right.bind (run row27924Orientation.signs 46 0x321021ba32b7a2b6b2a6b175b273b753ba62b732a281ba21532121303210a2b6b2a6b2738273b753ba62a281ba21532121303210b2a6b2738273b753a2815321ba9021303210827321303210b175a0842173b0738073b75332717031) = box27924_2_gram14_run32 :=
  run_from_eq row27924Orientation.signs 32 14 0x321021ba32b7a2b6b2a6b175b273b753ba62b732a281ba21532121303210a2b6b2a6b2738273b753ba62a281ba21532121303210b2a6b2738273b753a2815321ba9021303210827321303210b175a0842173b0738073b75332717031 box27924_2_gram14_run0_eq (box27924_2_gram14_run32_eq)

def box27924_2_gram14 : Tree 12 := .close 46 0x321021ba32b7a2b6b2a6b175b273b753ba62b732a281ba21532121303210a2b6b2a6b2738273b753ba62a281ba21532121303210b2a6b2738273b753a2815321ba9021303210827321303210b175a0842173b0738073b75332717031
private theorem box27924_2_gram14_checked : box27924_2_gram14.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box27924_2_gram14_run (by decide +kernel)

def box27924_2_gram4 : Tree 12 := .split 0 0x0 3 7 (48879753907681) box27924_2_gram5 box27924_2_gram14
private theorem box27924_2_gram4_checked : box27924_2_gram4.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27924_2_gram4_run box27924_2_gram4_left_eq box27924_2_gram4_right_eq box27924_2_gram5_checked box27924_2_gram14_checked

def box27924_2_gram2 : Tree 12 := .split 0 0x0 1 7 (-157151860105217) box27924_2_gram3 box27924_2_gram4
private theorem box27924_2_gram2_checked : box27924_2_gram2.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27924_2_gram2_run box27924_2_gram2_left_eq box27924_2_gram2_right_eq box27924_2_gram3_checked box27924_2_gram4_checked

private def box27924_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram1_right.bind (run row27924Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27924_2_gram15_run0 : Option (Grid 12) := box27924_2_gram15_run0Rows.map Grid.ofRows
private theorem box27924_2_gram15_run0_eq : (box27924_2_gram1_right.bind (run row27924Orientation.signs 2 0x31203271)) = box27924_2_gram15_run0 := by decide +kernel

private theorem box27924_2_gram15_run : box27924_2_gram1_right.bind (run row27924Orientation.signs 2 0x31203271) = box27924_2_gram15_run0 :=
  box27924_2_gram15_run0_eq

def box27924_2_gram15 : Tree 12 := .close 2 0x31203271
private theorem box27924_2_gram15_checked : box27924_2_gram15.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27924_2_gram15_run (by decide +kernel)

def box27924_2_gram1 : Tree 12 := .split 1 0x8271 3 7 (82005977891477) box27924_2_gram2 box27924_2_gram15
private theorem box27924_2_gram1_checked : box27924_2_gram1.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27924_2_gram1_run box27924_2_gram1_left_eq box27924_2_gram1_right_eq box27924_2_gram2_checked box27924_2_gram15_checked

private theorem box27924_2_gram16_run : box27924_2_gram0_right.bind (run row27924Orientation.signs 0 0x0) = box27924_2_gram0_right :=
  run_from_zero row27924Orientation.signs 0 box27924_2_gram0_right

private def box27924_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram0_right 0 0 3 7 (92566417962461) false).map Grid.toRows)
private def box27924_2_gram16_left : Option (Grid 12) := box27924_2_gram16_leftRows.map Grid.ofRows
private theorem box27924_2_gram16_left_eq : splitChild? row27924Orientation.signs box27924_2_gram0_right 0 0 3 7 (92566417962461) false = box27924_2_gram16_left := by decide +kernel

private def box27924_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram0_right 0 0 3 7 (92566417962461) true).map Grid.toRows)
private def box27924_2_gram16_right : Option (Grid 12) := box27924_2_gram16_rightRows.map Grid.ofRows
private theorem box27924_2_gram16_right_eq : splitChild? row27924Orientation.signs box27924_2_gram0_right 0 0 3 7 (92566417962461) true = box27924_2_gram16_right := by decide +kernel

private def box27924_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram16_left.bind (run row27924Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27924_2_gram17_run0 : Option (Grid 12) := box27924_2_gram17_run0Rows.map Grid.ofRows
private theorem box27924_2_gram17_run0_eq : (box27924_2_gram16_left.bind (run row27924Orientation.signs 1 0x9783)) = box27924_2_gram17_run0 := by decide +kernel

private theorem box27924_2_gram17_run : box27924_2_gram16_left.bind (run row27924Orientation.signs 1 0x9783) = box27924_2_gram17_run0 :=
  box27924_2_gram17_run0_eq

private def box27924_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram17_run0 0 0 1 7 (-63039195157743) false).map Grid.toRows)
private def box27924_2_gram17_left : Option (Grid 12) := box27924_2_gram17_leftRows.map Grid.ofRows
private theorem box27924_2_gram17_left_eq : splitChild? row27924Orientation.signs box27924_2_gram17_run0 0 0 1 7 (-63039195157743) false = box27924_2_gram17_left := by decide +kernel

private def box27924_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram17_run0 0 0 1 7 (-63039195157743) true).map Grid.toRows)
private def box27924_2_gram17_right : Option (Grid 12) := box27924_2_gram17_rightRows.map Grid.ofRows
private theorem box27924_2_gram17_right_eq : splitChild? row27924Orientation.signs box27924_2_gram17_run0 0 0 1 7 (-63039195157743) true = box27924_2_gram17_right := by decide +kernel

private def box27924_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram17_left.bind (run row27924Orientation.signs 2 0x54718271))).map Grid.toRows)
private def box27924_2_gram18_run0 : Option (Grid 12) := box27924_2_gram18_run0Rows.map Grid.ofRows
private theorem box27924_2_gram18_run0_eq : (box27924_2_gram17_left.bind (run row27924Orientation.signs 2 0x54718271)) = box27924_2_gram18_run0 := by decide +kernel

private theorem box27924_2_gram18_run : box27924_2_gram17_left.bind (run row27924Orientation.signs 2 0x54718271) = box27924_2_gram18_run0 :=
  box27924_2_gram18_run0_eq

private def box27924_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram18_run0 0 0 3 7 (54159973943173) false).map Grid.toRows)
private def box27924_2_gram18_left : Option (Grid 12) := box27924_2_gram18_leftRows.map Grid.ofRows
private theorem box27924_2_gram18_left_eq : splitChild? row27924Orientation.signs box27924_2_gram18_run0 0 0 3 7 (54159973943173) false = box27924_2_gram18_left := by decide +kernel

private def box27924_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram18_run0 0 0 3 7 (54159973943173) true).map Grid.toRows)
private def box27924_2_gram18_right : Option (Grid 12) := box27924_2_gram18_rightRows.map Grid.ofRows
private theorem box27924_2_gram18_right_eq : splitChild? row27924Orientation.signs box27924_2_gram18_run0 0 0 3 7 (54159973943173) true = box27924_2_gram18_right := by decide +kernel

private def box27924_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram18_left.bind (run row27924Orientation.signs 3 0x43759783b753))).map Grid.toRows)
private def box27924_2_gram19_run0 : Option (Grid 12) := box27924_2_gram19_run0Rows.map Grid.ofRows
private theorem box27924_2_gram19_run0_eq : (box27924_2_gram18_left.bind (run row27924Orientation.signs 3 0x43759783b753)) = box27924_2_gram19_run0 := by decide +kernel

private theorem box27924_2_gram19_run : box27924_2_gram18_left.bind (run row27924Orientation.signs 3 0x43759783b753) = box27924_2_gram19_run0 :=
  box27924_2_gram19_run0_eq

private def box27924_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram19_run0 0 0 1 7 (-86682027774671) false).map Grid.toRows)
private def box27924_2_gram19_left : Option (Grid 12) := box27924_2_gram19_leftRows.map Grid.ofRows
private theorem box27924_2_gram19_left_eq : splitChild? row27924Orientation.signs box27924_2_gram19_run0 0 0 1 7 (-86682027774671) false = box27924_2_gram19_left := by decide +kernel

private def box27924_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram19_run0 0 0 1 7 (-86682027774671) true).map Grid.toRows)
private def box27924_2_gram19_right : Option (Grid 12) := box27924_2_gram19_rightRows.map Grid.ofRows
private theorem box27924_2_gram19_right_eq : splitChild? row27924Orientation.signs box27924_2_gram19_run0 0 0 1 7 (-86682027774671) true = box27924_2_gram19_right := by decide +kernel

private def box27924_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram19_left.bind (run row27924Orientation.signs 4 0x5341b17554714371))).map Grid.toRows)
private def box27924_2_gram20_run0 : Option (Grid 12) := box27924_2_gram20_run0Rows.map Grid.ofRows
private theorem box27924_2_gram20_run0_eq : (box27924_2_gram19_left.bind (run row27924Orientation.signs 4 0x5341b17554714371)) = box27924_2_gram20_run0 := by decide +kernel

private theorem box27924_2_gram20_run : box27924_2_gram19_left.bind (run row27924Orientation.signs 4 0x5341b17554714371) = box27924_2_gram20_run0 :=
  box27924_2_gram20_run0_eq

private def box27924_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram20_run0 0 0 3 7 (34956751933529) false).map Grid.toRows)
private def box27924_2_gram20_left : Option (Grid 12) := box27924_2_gram20_leftRows.map Grid.ofRows
private theorem box27924_2_gram20_left_eq : splitChild? row27924Orientation.signs box27924_2_gram20_run0 0 0 3 7 (34956751933529) false = box27924_2_gram20_left := by decide +kernel

private def box27924_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram20_run0 0 0 3 7 (34956751933529) true).map Grid.toRows)
private def box27924_2_gram20_right : Option (Grid 12) := box27924_2_gram20_rightRows.map Grid.ofRows
private theorem box27924_2_gram20_right_eq : splitChild? row27924Orientation.signs box27924_2_gram20_run0 0 0 3 7 (34956751933529) true = box27924_2_gram20_right := by decide +kernel

private def box27924_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram20_left.bind (run row27924Orientation.signs 32 0x7321321021a9a2b6ba84b873b273b753a291b451ba902190b3979273b173b073b753a091b3979173b75397819230a0849173327091b397839083b17380737031))).map Grid.toRows)
private def box27924_2_gram21_run0 : Option (Grid 12) := box27924_2_gram21_run0Rows.map Grid.ofRows
private theorem box27924_2_gram21_run0_eq : (box27924_2_gram20_left.bind (run row27924Orientation.signs 32 0x7321321021a9a2b6ba84b873b273b753a291b451ba902190b3979273b173b073b753a091b3979173b75397819230a0849173327091b397839083b17380737031)) = box27924_2_gram21_run0 := by decide +kernel

private theorem box27924_2_gram21_run : box27924_2_gram20_left.bind (run row27924Orientation.signs 32 0x7321321021a9a2b6ba84b873b273b753a291b451ba902190b3979273b173b073b753a091b3979173b75397819230a0849173327091b397839083b17380737031) = box27924_2_gram21_run0 :=
  box27924_2_gram21_run0_eq

def box27924_2_gram21 : Tree 12 := .close 32 0x7321321021a9a2b6ba84b873b273b753a291b451ba902190b3979273b173b073b753a091b3979173b75397819230a0849173327091b397839083b17380737031
private theorem box27924_2_gram21_checked : box27924_2_gram21.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box27924_2_gram21_run (by decide +kernel)

private def box27924_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram20_right.bind (run row27924Orientation.signs 31 0x73212130321021a9a2b6a174b2739273b753a791a281ba7192b7b397b2738273b17391732173b753a78153413270b397b175a18497838173b75343717031))).map Grid.toRows)
private def box27924_2_gram22_run0 : Option (Grid 12) := box27924_2_gram22_run0Rows.map Grid.ofRows
private theorem box27924_2_gram22_run0_eq : (box27924_2_gram20_right.bind (run row27924Orientation.signs 31 0x73212130321021a9a2b6a174b2739273b753a791a281ba7192b7b397b2738273b17391732173b753a78153413270b397b175a18497838173b75343717031)) = box27924_2_gram22_run0 := by decide +kernel

private theorem box27924_2_gram22_run : box27924_2_gram20_right.bind (run row27924Orientation.signs 31 0x73212130321021a9a2b6a174b2739273b753a791a281ba7192b7b397b2738273b17391732173b753a78153413270b397b175a18497838173b75343717031) = box27924_2_gram22_run0 :=
  box27924_2_gram22_run0_eq

def box27924_2_gram22 : Tree 12 := .close 31 0x73212130321021a9a2b6a174b2739273b753a791a281ba7192b7b397b2738273b17391732173b753a78153413270b397b175a18497838173b75343717031
private theorem box27924_2_gram22_checked : box27924_2_gram22.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box27924_2_gram22_run (by decide +kernel)

def box27924_2_gram20 : Tree 12 := .split 4 0x5341b17554714371 3 7 (34956751933529) box27924_2_gram21 box27924_2_gram22
private theorem box27924_2_gram20_checked : box27924_2_gram20.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box27924_2_gram20_run box27924_2_gram20_left_eq box27924_2_gram20_right_eq box27924_2_gram21_checked box27924_2_gram22_checked

private def box27924_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram19_right.bind (run row27924Orientation.signs 13 0x97819173978191735341923043713270437591b3b17354717031))).map Grid.toRows)
private def box27924_2_gram23_run0 : Option (Grid 12) := box27924_2_gram23_run0Rows.map Grid.ofRows
private theorem box27924_2_gram23_run0_eq : (box27924_2_gram19_right.bind (run row27924Orientation.signs 13 0x97819173978191735341923043713270437591b3b17354717031)) = box27924_2_gram23_run0 := by decide +kernel

private theorem box27924_2_gram23_run : box27924_2_gram19_right.bind (run row27924Orientation.signs 13 0x97819173978191735341923043713270437591b3b17354717031) = box27924_2_gram23_run0 :=
  box27924_2_gram23_run0_eq

private def box27924_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram23_run0 0 0 3 7 (34956751933529) false).map Grid.toRows)
private def box27924_2_gram23_left : Option (Grid 12) := box27924_2_gram23_leftRows.map Grid.ofRows
private theorem box27924_2_gram23_left_eq : splitChild? row27924Orientation.signs box27924_2_gram23_run0 0 0 3 7 (34956751933529) false = box27924_2_gram23_left := by decide +kernel

private def box27924_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram23_run0 0 0 3 7 (34956751933529) true).map Grid.toRows)
private def box27924_2_gram23_right : Option (Grid 12) := box27924_2_gram23_rightRows.map Grid.ofRows
private theorem box27924_2_gram23_right_eq : splitChild? row27924Orientation.signs box27924_2_gram23_run0 0 0 3 7 (34956751933529) true = box27924_2_gram23_right := by decide +kernel

private def box27924_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram23_left.bind (run row27924Orientation.signs 26 0x312021a9a2b6ba84a174b873b27392739173b753a791a2919781b451219092703270b397b47597839273b17391738173b7537031))).map Grid.toRows)
private def box27924_2_gram24_run0 : Option (Grid 12) := box27924_2_gram24_run0Rows.map Grid.ofRows
private theorem box27924_2_gram24_run0_eq : (box27924_2_gram23_left.bind (run row27924Orientation.signs 26 0x312021a9a2b6ba84a174b873b27392739173b753a791a2919781b451219092703270b397b47597839273b17391738173b7537031)) = box27924_2_gram24_run0 := by decide +kernel

private theorem box27924_2_gram24_run : box27924_2_gram23_left.bind (run row27924Orientation.signs 26 0x312021a9a2b6ba84a174b873b27392739173b753a791a2919781b451219092703270b397b47597839273b17391738173b7537031) = box27924_2_gram24_run0 :=
  box27924_2_gram24_run0_eq

def box27924_2_gram24 : Tree 12 := .close 26 0x312021a9a2b6ba84a174b873b27392739173b753a791a2919781b451219092703270b397b47597839273b17391738173b7537031
private theorem box27924_2_gram24_checked : box27924_2_gram24.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box27924_2_gram24_run (by decide +kernel)

private def box27924_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram23_right.bind (run row27924Orientation.signs 29 0x21a9a2b692b6b2a6a174b273ba53b753a352a791a2812130b397a2b6a574a174b2739273827352739173b753a79153413270b397978343717031))).map Grid.toRows)
private def box27924_2_gram25_run0 : Option (Grid 12) := box27924_2_gram25_run0Rows.map Grid.ofRows
private theorem box27924_2_gram25_run0_eq : (box27924_2_gram23_right.bind (run row27924Orientation.signs 29 0x21a9a2b692b6b2a6a174b273ba53b753a352a791a2812130b397a2b6a574a174b2739273827352739173b753a79153413270b397978343717031)) = box27924_2_gram25_run0 := by decide +kernel

private theorem box27924_2_gram25_run : box27924_2_gram23_right.bind (run row27924Orientation.signs 29 0x21a9a2b692b6b2a6a174b273ba53b753a352a791a2812130b397a2b6a574a174b2739273827352739173b753a79153413270b397978343717031) = box27924_2_gram25_run0 :=
  box27924_2_gram25_run0_eq

def box27924_2_gram25 : Tree 12 := .close 29 0x21a9a2b692b6b2a6a174b273ba53b753a352a791a2812130b397a2b6a574a174b2739273827352739173b753a79153413270b397978343717031
private theorem box27924_2_gram25_checked : box27924_2_gram25.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box27924_2_gram25_run (by decide +kernel)

def box27924_2_gram23 : Tree 12 := .split 13 0x97819173978191735341923043713270437591b3b17354717031 3 7 (34956751933529) box27924_2_gram24 box27924_2_gram25
private theorem box27924_2_gram23_checked : box27924_2_gram23.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box27924_2_gram23_run box27924_2_gram23_left_eq box27924_2_gram23_right_eq box27924_2_gram24_checked box27924_2_gram25_checked

def box27924_2_gram19 : Tree 12 := .split 3 0x43759783b753 1 7 (-86682027774671) box27924_2_gram20 box27924_2_gram23
private theorem box27924_2_gram19_checked : box27924_2_gram19.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box27924_2_gram19_run box27924_2_gram19_left_eq box27924_2_gram19_right_eq box27924_2_gram20_checked box27924_2_gram23_checked

private def box27924_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram18_right.bind (run row27924Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27924_2_gram26_run0 : Option (Grid 12) := box27924_2_gram26_run0Rows.map Grid.ofRows
private theorem box27924_2_gram26_run0_eq : (box27924_2_gram18_right.bind (run row27924Orientation.signs 1 0x9783)) = box27924_2_gram26_run0 := by decide +kernel

private theorem box27924_2_gram26_run : box27924_2_gram18_right.bind (run row27924Orientation.signs 1 0x9783) = box27924_2_gram26_run0 :=
  box27924_2_gram26_run0_eq

private def box27924_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram26_run0 0 0 1 7 (-86682027774671) false).map Grid.toRows)
private def box27924_2_gram26_left : Option (Grid 12) := box27924_2_gram26_leftRows.map Grid.ofRows
private theorem box27924_2_gram26_left_eq : splitChild? row27924Orientation.signs box27924_2_gram26_run0 0 0 1 7 (-86682027774671) false = box27924_2_gram26_left := by decide +kernel

private def box27924_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram26_run0 0 0 1 7 (-86682027774671) true).map Grid.toRows)
private def box27924_2_gram26_right : Option (Grid 12) := box27924_2_gram26_rightRows.map Grid.ofRows
private theorem box27924_2_gram26_right_eq : splitChild? row27924Orientation.signs box27924_2_gram26_run0 0 0 1 7 (-86682027774671) true = box27924_2_gram26_right := by decide +kernel

private def box27924_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram26_left.bind (run row27924Orientation.signs 3 0x917521735471))).map Grid.toRows)
private def box27924_2_gram27_run0 : Option (Grid 12) := box27924_2_gram27_run0Rows.map Grid.ofRows
private theorem box27924_2_gram27_run0_eq : (box27924_2_gram26_left.bind (run row27924Orientation.signs 3 0x917521735471)) = box27924_2_gram27_run0 := by decide +kernel

private theorem box27924_2_gram27_run : box27924_2_gram26_left.bind (run row27924Orientation.signs 3 0x917521735471) = box27924_2_gram27_run0 :=
  box27924_2_gram27_run0_eq

private def box27924_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram27_run0 0 0 3 7 (73363195952817) false).map Grid.toRows)
private def box27924_2_gram27_left : Option (Grid 12) := box27924_2_gram27_leftRows.map Grid.ofRows
private theorem box27924_2_gram27_left_eq : splitChild? row27924Orientation.signs box27924_2_gram27_run0 0 0 3 7 (73363195952817) false = box27924_2_gram27_left := by decide +kernel

private def box27924_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram27_run0 0 0 3 7 (73363195952817) true).map Grid.toRows)
private def box27924_2_gram27_right : Option (Grid 12) := box27924_2_gram27_rightRows.map Grid.ofRows
private theorem box27924_2_gram27_right_eq : splitChild? row27924Orientation.signs box27924_2_gram27_run0 0 0 3 7 (73363195952817) true = box27924_2_gram27_right := by decide +kernel

private def box27924_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram27_left.bind (run row27924Orientation.signs 32 0xb2a6b273b753a28182713271ba212190321021a9b397a2b692b6b2a6b175a174b27392738273ba53b753a791a391a2815341ba9032102197b097a574a1749273827391739073a791a0814371321092874375a184978382739173817321738073b75353717031))).map Grid.toRows)
private def box27924_2_gram28_run0 : Option (Grid 12) := box27924_2_gram28_run0Rows.map Grid.ofRows
private theorem box27924_2_gram28_run0_eq : (box27924_2_gram27_left.bind (run row27924Orientation.signs 32 0xb2a6b273b753a28182713271ba212190321021a9b397a2b692b6b2a6b175a174b27392738273ba53b753a791a391a2815341ba9032102197b097a574a1749273827391739073a791a0814371321092874375a184978382739173817321738073b75353717031)) = box27924_2_gram28_run0 := by decide +kernel

private def box27924_2_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram28_run0.bind (run row27924Orientation.signs 19 0xb2a6b273b753a28182713271ba212190321021a9b397a2b692b6b2a6b175a174b27392738273))).map Grid.toRows)
private def box27924_2_gram28_run32 : Option (Grid 12) := box27924_2_gram28_run32Rows.map Grid.ofRows
private theorem box27924_2_gram28_run32_eq : (box27924_2_gram28_run0.bind (run row27924Orientation.signs 19 0xb2a6b273b753a28182713271ba212190321021a9b397a2b692b6b2a6b175a174b27392738273)) = box27924_2_gram28_run32 := by decide +kernel

private theorem box27924_2_gram28_run : box27924_2_gram27_left.bind (run row27924Orientation.signs 51 0xb2a6b273b753a28182713271ba212190321021a9b397a2b692b6b2a6b175a174b27392738273ba53b753a791a391a2815341ba9032102197b097a574a1749273827391739073a791a0814371321092874375a184978382739173817321738073b75353717031) = box27924_2_gram28_run32 :=
  run_from_eq row27924Orientation.signs 32 19 0xb2a6b273b753a28182713271ba212190321021a9b397a2b692b6b2a6b175a174b27392738273ba53b753a791a391a2815341ba9032102197b097a574a1749273827391739073a791a0814371321092874375a184978382739173817321738073b75353717031 box27924_2_gram28_run0_eq (box27924_2_gram28_run32_eq)

def box27924_2_gram28 : Tree 12 := .close 51 0xb2a6b273b753a28182713271ba212190321021a9b397a2b692b6b2a6b175a174b27392738273ba53b753a791a391a2815341ba9032102197b097a574a1749273827391739073a791a0814371321092874375a184978382739173817321738073b75353717031
private theorem box27924_2_gram28_checked : box27924_2_gram28.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box27924_2_gram28_run (by decide +kernel)

private def box27924_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram27_right.bind (run row27924Orientation.signs 32 0xb73232b1b2a1b7512130329792b6b2a6b175b253ba62b732b132a281ba212130321096bab2a6b1758273b253ba62b732a281ba9021303210b2a68273b253a281a081ba9021303210a184819382739173a081213032109287917597832173b0738073b753327170313210))).map Grid.toRows)
private def box27924_2_gram29_run0 : Option (Grid 12) := box27924_2_gram29_run0Rows.map Grid.ofRows
private theorem box27924_2_gram29_run0_eq : (box27924_2_gram27_right.bind (run row27924Orientation.signs 32 0xb73232b1b2a1b7512130329792b6b2a6b175b253ba62b732b132a281ba212130321096bab2a6b1758273b253ba62b732a281ba9021303210b2a68273b253a281a081ba9021303210a184819382739173a081213032109287917597832173b0738073b753327170313210)) = box27924_2_gram29_run0 := by decide +kernel

private def box27924_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram29_run0.bind (run row27924Orientation.signs 21 0xb73232b1b2a1b7512130329792b6b2a6b175b253ba62b732b132a281ba212130321096bab2a6b1758273))).map Grid.toRows)
private def box27924_2_gram29_run32 : Option (Grid 12) := box27924_2_gram29_run32Rows.map Grid.ofRows
private theorem box27924_2_gram29_run32_eq : (box27924_2_gram29_run0.bind (run row27924Orientation.signs 21 0xb73232b1b2a1b7512130329792b6b2a6b175b253ba62b732b132a281ba212130321096bab2a6b1758273)) = box27924_2_gram29_run32 := by decide +kernel

private theorem box27924_2_gram29_run : box27924_2_gram27_right.bind (run row27924Orientation.signs 53 0xb73232b1b2a1b7512130329792b6b2a6b175b253ba62b732b132a281ba212130321096bab2a6b1758273b253ba62b732a281ba9021303210b2a68273b253a281a081ba9021303210a184819382739173a081213032109287917597832173b0738073b753327170313210) = box27924_2_gram29_run32 :=
  run_from_eq row27924Orientation.signs 32 21 0xb73232b1b2a1b7512130329792b6b2a6b175b253ba62b732b132a281ba212130321096bab2a6b1758273b253ba62b732a281ba9021303210b2a68273b253a281a081ba9021303210a184819382739173a081213032109287917597832173b0738073b753327170313210 box27924_2_gram29_run0_eq (box27924_2_gram29_run32_eq)

def box27924_2_gram29 : Tree 12 := .close 53 0xb73232b1b2a1b7512130329792b6b2a6b175b253ba62b732b132a281ba212130321096bab2a6b1758273b253ba62b732a281ba9021303210b2a68273b253a281a081ba9021303210a184819382739173a081213032109287917597832173b0738073b753327170313210
private theorem box27924_2_gram29_checked : box27924_2_gram29.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box27924_2_gram29_run (by decide +kernel)

def box27924_2_gram27 : Tree 12 := .split 3 0x917521735471 3 7 (73363195952817) box27924_2_gram28 box27924_2_gram29
private theorem box27924_2_gram27_checked : box27924_2_gram27.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box27924_2_gram27_run box27924_2_gram27_left_eq box27924_2_gram27_right_eq box27924_2_gram28_checked box27924_2_gram29_checked

private def box27924_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram26_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_2_gram30_run0 : Option (Grid 12) := box27924_2_gram30_run0Rows.map Grid.ofRows
private theorem box27924_2_gram30_run0_eq : (box27924_2_gram26_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_2_gram30_run0 := by decide +kernel

private theorem box27924_2_gram30_run : box27924_2_gram26_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_2_gram30_run0 :=
  box27924_2_gram30_run0_eq

private def box27924_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram30_run0 0 0 3 7 (73363195952817) false).map Grid.toRows)
private def box27924_2_gram30_left : Option (Grid 12) := box27924_2_gram30_leftRows.map Grid.ofRows
private theorem box27924_2_gram30_left_eq : splitChild? row27924Orientation.signs box27924_2_gram30_run0 0 0 3 7 (73363195952817) false = box27924_2_gram30_left := by decide +kernel

private def box27924_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram30_run0 0 0 3 7 (73363195952817) true).map Grid.toRows)
private def box27924_2_gram30_right : Option (Grid 12) := box27924_2_gram30_rightRows.map Grid.ofRows
private theorem box27924_2_gram30_right_eq : splitChild? row27924Orientation.signs box27924_2_gram30_run0 0 0 3 7 (73363195952817) true = box27924_2_gram30_right := by decide +kernel

private def box27924_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram30_left.bind (run row27924Orientation.signs 25 0x321021a832b7a2b6b2a6b273ba53b753a352a391a2815341a574827391732173a791437132704375a1849783917381737031))).map Grid.toRows)
private def box27924_2_gram31_run0 : Option (Grid 12) := box27924_2_gram31_run0Rows.map Grid.ofRows
private theorem box27924_2_gram31_run0_eq : (box27924_2_gram30_left.bind (run row27924Orientation.signs 25 0x321021a832b7a2b6b2a6b273ba53b753a352a391a2815341a574827391732173a791437132704375a1849783917381737031)) = box27924_2_gram31_run0 := by decide +kernel

private theorem box27924_2_gram31_run : box27924_2_gram30_left.bind (run row27924Orientation.signs 25 0x321021a832b7a2b6b2a6b273ba53b753a352a391a2815341a574827391732173a791437132704375a1849783917381737031) = box27924_2_gram31_run0 :=
  box27924_2_gram31_run0_eq

def box27924_2_gram31 : Tree 12 := .close 25 0x321021a832b7a2b6b2a6b273ba53b753a352a391a2815341a574827391732173a791437132704375a1849783917381737031
private theorem box27924_2_gram31_checked : box27924_2_gram31.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box27924_2_gram31_run (by decide +kernel)

private def box27924_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram30_right.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a6b2738273ba53a352b73282a1a281219032103297a2b692b6b2a68273ba53b253ba62a391a28121903210a2b692b6b2a6a574a1749273ba53b253a791a391a2812180a574a174827391739073a79132709287a18497838273917381738073b75353717031))).map Grid.toRows)
private def box27924_2_gram32_run0 : Option (Grid 12) := box27924_2_gram32_run0Rows.map Grid.ofRows
private theorem box27924_2_gram32_run0_eq : (box27924_2_gram30_right.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a6b2738273ba53a352b73282a1a281219032103297a2b692b6b2a68273ba53b253ba62a391a28121903210a2b692b6b2a6a574a1749273ba53b253a791a391a2812180a574a174827391739073a79132709287a18497838273917381738073b75353717031)) = box27924_2_gram32_run0 := by decide +kernel

private def box27924_2_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram32_run0.bind (run row27924Orientation.signs 23 0x321021a832b7a2b6b2a6b2738273ba53a352b73282a1a281219032103297a2b692b6b2a68273ba53b253ba62a391))).map Grid.toRows)
private def box27924_2_gram32_run32 : Option (Grid 12) := box27924_2_gram32_run32Rows.map Grid.ofRows
private theorem box27924_2_gram32_run32_eq : (box27924_2_gram32_run0.bind (run row27924Orientation.signs 23 0x321021a832b7a2b6b2a6b2738273ba53a352b73282a1a281219032103297a2b692b6b2a68273ba53b253ba62a391)) = box27924_2_gram32_run32 := by decide +kernel

private theorem box27924_2_gram32_run : box27924_2_gram30_right.bind (run row27924Orientation.signs 55 0x321021a832b7a2b6b2a6b2738273ba53a352b73282a1a281219032103297a2b692b6b2a68273ba53b253ba62a391a28121903210a2b692b6b2a6a574a1749273ba53b253a791a391a2812180a574a174827391739073a79132709287a18497838273917381738073b75353717031) = box27924_2_gram32_run32 :=
  run_from_eq row27924Orientation.signs 32 23 0x321021a832b7a2b6b2a6b2738273ba53a352b73282a1a281219032103297a2b692b6b2a68273ba53b253ba62a391a28121903210a2b692b6b2a6a574a1749273ba53b253a791a391a2812180a574a174827391739073a79132709287a18497838273917381738073b75353717031 box27924_2_gram32_run0_eq (box27924_2_gram32_run32_eq)

def box27924_2_gram32 : Tree 12 := .close 55 0x321021a832b7a2b6b2a6b2738273ba53a352b73282a1a281219032103297a2b692b6b2a68273ba53b253ba62a391a28121903210a2b692b6b2a6a574a1749273ba53b253a791a391a2812180a574a174827391739073a79132709287a18497838273917381738073b75353717031
private theorem box27924_2_gram32_checked : box27924_2_gram32.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box27924_2_gram32_run (by decide +kernel)

def box27924_2_gram30 : Tree 12 := .split 1 0x5471 3 7 (73363195952817) box27924_2_gram31 box27924_2_gram32
private theorem box27924_2_gram30_checked : box27924_2_gram30.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box27924_2_gram30_run box27924_2_gram30_left_eq box27924_2_gram30_right_eq box27924_2_gram31_checked box27924_2_gram32_checked

def box27924_2_gram26 : Tree 12 := .split 1 0x9783 1 7 (-86682027774671) box27924_2_gram27 box27924_2_gram30
private theorem box27924_2_gram26_checked : box27924_2_gram26.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box27924_2_gram26_run box27924_2_gram26_left_eq box27924_2_gram26_right_eq box27924_2_gram27_checked box27924_2_gram30_checked

def box27924_2_gram18 : Tree 12 := .split 2 0x54718271 3 7 (54159973943173) box27924_2_gram19 box27924_2_gram26
private theorem box27924_2_gram18_checked : box27924_2_gram18.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box27924_2_gram18_run box27924_2_gram18_left_eq box27924_2_gram18_right_eq box27924_2_gram19_checked box27924_2_gram26_checked

private def box27924_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram17_right.bind (run row27924Orientation.signs 15 0x4375a574a17471547054a781547150717031715454717154547171545471))).map Grid.toRows)
private def box27924_2_gram33_run0 : Option (Grid 12) := box27924_2_gram33_run0Rows.map Grid.ofRows
private theorem box27924_2_gram33_run0_eq : (box27924_2_gram17_right.bind (run row27924Orientation.signs 15 0x4375a574a17471547054a781547150717031715454717154547171545471)) = box27924_2_gram33_run0 := by decide +kernel

private theorem box27924_2_gram33_run : box27924_2_gram17_right.bind (run row27924Orientation.signs 15 0x4375a574a17471547054a781547150717031715454717154547171545471) = box27924_2_gram33_run0 :=
  box27924_2_gram33_run0_eq

private def box27924_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram33_run0 0 0 3 7 (54159973943173) false).map Grid.toRows)
private def box27924_2_gram33_left : Option (Grid 12) := box27924_2_gram33_leftRows.map Grid.ofRows
private theorem box27924_2_gram33_left_eq : splitChild? row27924Orientation.signs box27924_2_gram33_run0 0 0 3 7 (54159973943173) false = box27924_2_gram33_left := by decide +kernel

private def box27924_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram33_run0 0 0 3 7 (54159973943173) true).map Grid.toRows)
private def box27924_2_gram33_right : Option (Grid 12) := box27924_2_gram33_rightRows.map Grid.ofRows
private theorem box27924_2_gram33_right_eq : splitChild? row27924Orientation.signs box27924_2_gram33_run0 0 0 3 7 (54159973943173) true = box27924_2_gram33_right := by decide +kernel

private def box27924_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram33_left.bind (run row27924Orientation.signs 32 0x32b7b397b2a6ba53b753a253a3529781a28153418270327021303210a2b6a5747154b2738273917321738073ba53b7539143a352a781547153714371703132702150))).map Grid.toRows)
private def box27924_2_gram34_run0 : Option (Grid 12) := box27924_2_gram34_run0Rows.map Grid.ofRows
private theorem box27924_2_gram34_run0_eq : (box27924_2_gram33_left.bind (run row27924Orientation.signs 32 0x32b7b397b2a6ba53b753a253a3529781a28153418270327021303210a2b6a5747154b2738273917321738073ba53b7539143a352a781547153714371703132702150)) = box27924_2_gram34_run0 := by decide +kernel

private def box27924_2_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram34_run0.bind (run row27924Orientation.signs 1 0x32b7))).map Grid.toRows)
private def box27924_2_gram34_run32 : Option (Grid 12) := box27924_2_gram34_run32Rows.map Grid.ofRows
private theorem box27924_2_gram34_run32_eq : (box27924_2_gram34_run0.bind (run row27924Orientation.signs 1 0x32b7)) = box27924_2_gram34_run32 := by decide +kernel

private theorem box27924_2_gram34_run : box27924_2_gram33_left.bind (run row27924Orientation.signs 33 0x32b7b397b2a6ba53b753a253a3529781a28153418270327021303210a2b6a5747154b2738273917321738073ba53b7539143a352a781547153714371703132702150) = box27924_2_gram34_run32 :=
  run_from_eq row27924Orientation.signs 32 1 0x32b7b397b2a6ba53b753a253a3529781a28153418270327021303210a2b6a5747154b2738273917321738073ba53b7539143a352a781547153714371703132702150 box27924_2_gram34_run0_eq (box27924_2_gram34_run32_eq)

def box27924_2_gram34 : Tree 12 := .close 33 0x32b7b397b2a6ba53b753a253a3529781a28153418270327021303210a2b6a5747154b2738273917321738073ba53b7539143a352a781547153714371703132702150
private theorem box27924_2_gram34_checked : box27924_2_gram34.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram33_left = true :=
  Tree.checkToFrom_close_eq box27924_2_gram34_run (by decide +kernel)

private def box27924_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram33_right.bind (run row27924Orientation.signs 20 0x421042a821a8a2b68273ba53b253a2534253a352534140313270a2b6ba53b2535371437170313270))).map Grid.toRows)
private def box27924_2_gram35_run0 : Option (Grid 12) := box27924_2_gram35_run0Rows.map Grid.ofRows
private theorem box27924_2_gram35_run0_eq : (box27924_2_gram33_right.bind (run row27924Orientation.signs 20 0x421042a821a8a2b68273ba53b253a2534253a352534140313270a2b6ba53b2535371437170313270)) = box27924_2_gram35_run0 := by decide +kernel

private theorem box27924_2_gram35_run : box27924_2_gram33_right.bind (run row27924Orientation.signs 20 0x421042a821a8a2b68273ba53b253a2534253a352534140313270a2b6ba53b2535371437170313270) = box27924_2_gram35_run0 :=
  box27924_2_gram35_run0_eq

def box27924_2_gram35 : Tree 12 := .close 20 0x421042a821a8a2b68273ba53b253a2534253a352534140313270a2b6ba53b2535371437170313270
private theorem box27924_2_gram35_checked : box27924_2_gram35.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram33_right = true :=
  Tree.checkToFrom_close_eq box27924_2_gram35_run (by decide +kernel)

def box27924_2_gram33 : Tree 12 := .split 15 0x4375a574a17471547054a781547150717031715454717154547171545471 3 7 (54159973943173) box27924_2_gram34 box27924_2_gram35
private theorem box27924_2_gram33_checked : box27924_2_gram33.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box27924_2_gram33_run box27924_2_gram33_left_eq box27924_2_gram33_right_eq box27924_2_gram34_checked box27924_2_gram35_checked

def box27924_2_gram17 : Tree 12 := .split 1 0x9783 1 7 (-63039195157743) box27924_2_gram18 box27924_2_gram33
private theorem box27924_2_gram17_checked : box27924_2_gram17.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box27924_2_gram17_run box27924_2_gram17_left_eq box27924_2_gram17_right_eq box27924_2_gram18_checked box27924_2_gram33_checked

private def box27924_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram16_right.bind (run row27924Orientation.signs 32 0xa79873988597b3975397b2a6b79397839573b273b753a281ba9021807398b397a084b79397838273b0738073b75332107398b397709597839573b753502121807398b397b7939783827380737398709597839573502173989783739897837398928797838273b75373989783))).map Grid.toRows)
private def box27924_2_gram36_run0 : Option (Grid 12) := box27924_2_gram36_run0Rows.map Grid.ofRows
private theorem box27924_2_gram36_run0_eq : (box27924_2_gram16_right.bind (run row27924Orientation.signs 32 0xa79873988597b3975397b2a6b79397839573b273b753a281ba9021807398b397a084b79397838273b0738073b75332107398b397709597839573b753502121807398b397b7939783827380737398709597839573502173989783739897837398928797838273b75373989783)) = box27924_2_gram36_run0 := by decide +kernel

private def box27924_2_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram36_run0.bind (run row27924Orientation.signs 22 0xa79873988597b3975397b2a6b79397839573b273b753a281ba9021807398b397a084b79397838273b0738073))).map Grid.toRows)
private def box27924_2_gram36_run32 : Option (Grid 12) := box27924_2_gram36_run32Rows.map Grid.ofRows
private theorem box27924_2_gram36_run32_eq : (box27924_2_gram36_run0.bind (run row27924Orientation.signs 22 0xa79873988597b3975397b2a6b79397839573b273b753a281ba9021807398b397a084b79397838273b0738073)) = box27924_2_gram36_run32 := by decide +kernel

private theorem box27924_2_gram36_run : box27924_2_gram16_right.bind (run row27924Orientation.signs 54 0xa79873988597b3975397b2a6b79397839573b273b753a281ba9021807398b397a084b79397838273b0738073b75332107398b397709597839573b753502121807398b397b7939783827380737398709597839573502173989783739897837398928797838273b75373989783) = box27924_2_gram36_run32 :=
  run_from_eq row27924Orientation.signs 32 22 0xa79873988597b3975397b2a6b79397839573b273b753a281ba9021807398b397a084b79397838273b0738073b75332107398b397709597839573b753502121807398b397b7939783827380737398709597839573502173989783739897837398928797838273b75373989783 box27924_2_gram36_run0_eq (box27924_2_gram36_run32_eq)

private def box27924_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram36_run32 0 0 1 7 (-63039195157743) false).map Grid.toRows)
private def box27924_2_gram36_left : Option (Grid 12) := box27924_2_gram36_leftRows.map Grid.ofRows
private theorem box27924_2_gram36_left_eq : splitChild? row27924Orientation.signs box27924_2_gram36_run32 0 0 1 7 (-63039195157743) false = box27924_2_gram36_left := by decide +kernel

private def box27924_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_2_gram36_run32 0 0 1 7 (-63039195157743) true).map Grid.toRows)
private def box27924_2_gram36_right : Option (Grid 12) := box27924_2_gram36_rightRows.map Grid.ofRows
private theorem box27924_2_gram36_right_eq : splitChild? row27924Orientation.signs box27924_2_gram36_run32 0 0 1 7 (-63039195157743) true = box27924_2_gram36_right := by decide +kernel

private def box27924_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram36_left.bind (run row27924Orientation.signs 18 0xa2b6b273a281ba90218032102197a084a174927382739173b07380738271327170313210))).map Grid.toRows)
private def box27924_2_gram37_run0 : Option (Grid 12) := box27924_2_gram37_run0Rows.map Grid.ofRows
private theorem box27924_2_gram37_run0_eq : (box27924_2_gram36_left.bind (run row27924Orientation.signs 18 0xa2b6b273a281ba90218032102197a084a174927382739173b07380738271327170313210)) = box27924_2_gram37_run0 := by decide +kernel

private theorem box27924_2_gram37_run : box27924_2_gram36_left.bind (run row27924Orientation.signs 18 0xa2b6b273a281ba90218032102197a084a174927382739173b07380738271327170313210) = box27924_2_gram37_run0 :=
  box27924_2_gram37_run0_eq

def box27924_2_gram37 : Tree 12 := .close 18 0xa2b6b273a281ba90218032102197a084a174927382739173b07380738271327170313210
private theorem box27924_2_gram37_checked : box27924_2_gram37.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box27924_2_gram37_run (by decide +kernel)

private def box27924_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_2_gram36_right.bind (run row27924Orientation.signs 27 0xa28182712130321021a9a2b692b6b2a632a5a395a295ba859175a184a5747154b8738573b273927391738173b753ba62a78154713210))).map Grid.toRows)
private def box27924_2_gram38_run0 : Option (Grid 12) := box27924_2_gram38_run0Rows.map Grid.ofRows
private theorem box27924_2_gram38_run0_eq : (box27924_2_gram36_right.bind (run row27924Orientation.signs 27 0xa28182712130321021a9a2b692b6b2a632a5a395a295ba859175a184a5747154b8738573b273927391738173b753ba62a78154713210)) = box27924_2_gram38_run0 := by decide +kernel

private theorem box27924_2_gram38_run : box27924_2_gram36_right.bind (run row27924Orientation.signs 27 0xa28182712130321021a9a2b692b6b2a632a5a395a295ba859175a184a5747154b8738573b273927391738173b753ba62a78154713210) = box27924_2_gram38_run0 :=
  box27924_2_gram38_run0_eq

def box27924_2_gram38 : Tree 12 := .close 27 0xa28182712130321021a9a2b692b6b2a632a5a395a295ba859175a184a5747154b8738573b273927391738173b753ba62a78154713210
private theorem box27924_2_gram38_checked : box27924_2_gram38.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box27924_2_gram38_run (by decide +kernel)

def box27924_2_gram36 : Tree 12 := .split 54 0xa79873988597b3975397b2a6b79397839573b273b753a281ba9021807398b397a084b79397838273b0738073b75332107398b397709597839573b753502121807398b397b7939783827380737398709597839573502173989783739897837398928797838273b75373989783 1 7 (-63039195157743) box27924_2_gram37 box27924_2_gram38
private theorem box27924_2_gram36_checked : box27924_2_gram36.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box27924_2_gram36_run box27924_2_gram36_left_eq box27924_2_gram36_right_eq box27924_2_gram37_checked box27924_2_gram38_checked

def box27924_2_gram16 : Tree 12 := .split 0 0x0 3 7 (92566417962461) box27924_2_gram17 box27924_2_gram36
private theorem box27924_2_gram16_checked : box27924_2_gram16.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27924_2_gram16_run box27924_2_gram16_left_eq box27924_2_gram16_right_eq box27924_2_gram17_checked box27924_2_gram36_checked

def box27924_2_gram0 : Tree 12 := .split 5 0x3210a0412150a184b093 1 7 (-110324860391599) box27924_2_gram1 box27924_2_gram16
private theorem box27924_2_gram0_checked : box27924_2_gram0.checkToFrom row27924Orientation.signs (fun _ => false) box27924_2_start = true :=
  Tree.checkToFrom_split_eq box27924_2_gram0_run box27924_2_gram0_left_eq box27924_2_gram0_right_eq box27924_2_gram1_checked box27924_2_gram16_checked

def box27924_2 : CoherenceTree 12 := .box box27924_2_gram0

theorem box27924_2_checked : box27924_2.withAngles row27924Pattern row27924Orientation.signs row27924Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27924Pattern) (s := row27924Orientation.signs) (cuts := row27924Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27924_2_gram0)
    box27924_2_start_eq box27924_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
