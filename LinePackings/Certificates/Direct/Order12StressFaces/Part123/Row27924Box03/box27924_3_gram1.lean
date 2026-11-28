module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box03.Bounds

/-! # Gram checks for row 27924 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram0_left.bind (run row27924Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27924_3_gram1_run0 : Option (Grid 12) := box27924_3_gram1_run0Rows.map Grid.ofRows
private theorem box27924_3_gram1_run0_eq : (box27924_3_gram0_left.bind (run row27924Orientation.signs 1 0x8271)) = box27924_3_gram1_run0 := by decide +kernel

private theorem box27924_3_gram1_run : box27924_3_gram0_left.bind (run row27924Orientation.signs 1 0x8271) = box27924_3_gram1_run0 :=
  box27924_3_gram1_run0_eq

private def box27924_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram1_run0 0 0 3 7 (81895707081688) false).map Grid.toRows)
private def box27924_3_gram1_left : Option (Grid 12) := box27924_3_gram1_leftRows.map Grid.ofRows
private theorem box27924_3_gram1_left_eq : splitChild? row27924Orientation.signs box27924_3_gram1_run0 0 0 3 7 (81895707081688) false = box27924_3_gram1_left := by decide +kernel

private def box27924_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram1_run0 0 0 3 7 (81895707081688) true).map Grid.toRows)
private def box27924_3_gram1_right : Option (Grid 12) := box27924_3_gram1_rightRows.map Grid.ofRows
private theorem box27924_3_gram1_right_eq : splitChild? row27924Orientation.signs box27924_3_gram1_run0 0 0 3 7 (81895707081688) true = box27924_3_gram1_right := by decide +kernel

private theorem box27924_3_gram2_run : box27924_3_gram1_left.bind (run row27924Orientation.signs 0 0x0) = box27924_3_gram1_left :=
  run_from_zero row27924Orientation.signs 0 box27924_3_gram1_left

private def box27924_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram1_left 0 0 1 7 (-156530024248980) false).map Grid.toRows)
private def box27924_3_gram2_left : Option (Grid 12) := box27924_3_gram2_leftRows.map Grid.ofRows
private theorem box27924_3_gram2_left_eq : splitChild? row27924Orientation.signs box27924_3_gram1_left 0 0 1 7 (-156530024248980) false = box27924_3_gram2_left := by decide +kernel

private def box27924_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram1_left 0 0 1 7 (-156530024248980) true).map Grid.toRows)
private def box27924_3_gram2_right : Option (Grid 12) := box27924_3_gram2_rightRows.map Grid.ofRows
private theorem box27924_3_gram2_right_eq : splitChild? row27924Orientation.signs box27924_3_gram1_left 0 0 1 7 (-156530024248980) true = box27924_3_gram2_right := by decide +kernel

private def box27924_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram2_left.bind (run row27924Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27924_3_gram3_run0 : Option (Grid 12) := box27924_3_gram3_run0Rows.map Grid.ofRows
private theorem box27924_3_gram3_run0_eq : (box27924_3_gram2_left.bind (run row27924Orientation.signs 2 0x31203271)) = box27924_3_gram3_run0 := by decide +kernel

private theorem box27924_3_gram3_run : box27924_3_gram2_left.bind (run row27924Orientation.signs 2 0x31203271) = box27924_3_gram3_run0 :=
  box27924_3_gram3_run0_eq

def box27924_3_gram3 : Tree 12 := .close 2 0x31203271
private theorem box27924_3_gram3_checked : box27924_3_gram3.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27924_3_gram3_run (by decide +kernel)

private theorem box27924_3_gram4_run : box27924_3_gram2_right.bind (run row27924Orientation.signs 0 0x0) = box27924_3_gram2_right :=
  run_from_zero row27924Orientation.signs 0 box27924_3_gram2_right

private def box27924_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram2_right 0 0 3 7 (49361986119165) false).map Grid.toRows)
private def box27924_3_gram4_left : Option (Grid 12) := box27924_3_gram4_leftRows.map Grid.ofRows
private theorem box27924_3_gram4_left_eq : splitChild? row27924Orientation.signs box27924_3_gram2_right 0 0 3 7 (49361986119165) false = box27924_3_gram4_left := by decide +kernel

private def box27924_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram2_right 0 0 3 7 (49361986119165) true).map Grid.toRows)
private def box27924_3_gram4_right : Option (Grid 12) := box27924_3_gram4_rightRows.map Grid.ofRows
private theorem box27924_3_gram4_right_eq : splitChild? row27924Orientation.signs box27924_3_gram2_right 0 0 3 7 (49361986119165) true = box27924_3_gram4_right := by decide +kernel

private def box27924_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram4_left.bind (run row27924Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27924_3_gram5_run0 : Option (Grid 12) := box27924_3_gram5_run0Rows.map Grid.ofRows
private theorem box27924_3_gram5_run0_eq : (box27924_3_gram4_left.bind (run row27924Orientation.signs 1 0xb753)) = box27924_3_gram5_run0 := by decide +kernel

private theorem box27924_3_gram5_run : box27924_3_gram4_left.bind (run row27924Orientation.signs 1 0xb753) = box27924_3_gram5_run0 :=
  box27924_3_gram5_run0_eq

private def box27924_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram5_run0 0 0 1 7 (-133788485105212) false).map Grid.toRows)
private def box27924_3_gram5_left : Option (Grid 12) := box27924_3_gram5_leftRows.map Grid.ofRows
private theorem box27924_3_gram5_left_eq : splitChild? row27924Orientation.signs box27924_3_gram5_run0 0 0 1 7 (-133788485105212) false = box27924_3_gram5_left := by decide +kernel

private def box27924_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram5_run0 0 0 1 7 (-133788485105212) true).map Grid.toRows)
private def box27924_3_gram5_right : Option (Grid 12) := box27924_3_gram5_rightRows.map Grid.ofRows
private theorem box27924_3_gram5_right_eq : splitChild? row27924Orientation.signs box27924_3_gram5_run0 0 0 1 7 (-133788485105212) true = box27924_3_gram5_right := by decide +kernel

private def box27924_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram5_left.bind (run row27924Orientation.signs 14 0x3210213032105273a28153212130321021303210b175217382713271))).map Grid.toRows)
private def box27924_3_gram6_run0 : Option (Grid 12) := box27924_3_gram6_run0Rows.map Grid.ofRows
private theorem box27924_3_gram6_run0_eq : (box27924_3_gram5_left.bind (run row27924Orientation.signs 14 0x3210213032105273a28153212130321021303210b175217382713271)) = box27924_3_gram6_run0 := by decide +kernel

private theorem box27924_3_gram6_run : box27924_3_gram5_left.bind (run row27924Orientation.signs 14 0x3210213032105273a28153212130321021303210b175217382713271) = box27924_3_gram6_run0 :=
  box27924_3_gram6_run0_eq

private def box27924_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram6_run0 0 0 3 7 (33095125637903) false).map Grid.toRows)
private def box27924_3_gram6_left : Option (Grid 12) := box27924_3_gram6_leftRows.map Grid.ofRows
private theorem box27924_3_gram6_left_eq : splitChild? row27924Orientation.signs box27924_3_gram6_run0 0 0 3 7 (33095125637903) false = box27924_3_gram6_left := by decide +kernel

private def box27924_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram6_run0 0 0 3 7 (33095125637903) true).map Grid.toRows)
private def box27924_3_gram6_right : Option (Grid 12) := box27924_3_gram6_rightRows.map Grid.ofRows
private theorem box27924_3_gram6_right_eq : splitChild? row27924Orientation.signs box27924_3_gram6_run0 0 0 3 7 (33095125637903) true = box27924_3_gram6_right := by decide +kernel

private def box27924_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram6_left.bind (run row27924Orientation.signs 15 0x321021a832b7a2b6b2a6b273b753ba815321b3979783b8735273b7535321))).map Grid.toRows)
private def box27924_3_gram7_run0 : Option (Grid 12) := box27924_3_gram7_run0Rows.map Grid.ofRows
private theorem box27924_3_gram7_run0_eq : (box27924_3_gram6_left.bind (run row27924Orientation.signs 15 0x321021a832b7a2b6b2a6b273b753ba815321b3979783b8735273b7535321)) = box27924_3_gram7_run0 := by decide +kernel

private theorem box27924_3_gram7_run : box27924_3_gram6_left.bind (run row27924Orientation.signs 15 0x321021a832b7a2b6b2a6b273b753ba815321b3979783b8735273b7535321) = box27924_3_gram7_run0 :=
  box27924_3_gram7_run0_eq

def box27924_3_gram7 : Tree 12 := .close 15 0x321021a832b7a2b6b2a6b273b753ba815321b3979783b8735273b7535321
private theorem box27924_3_gram7_checked : box27924_3_gram7.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27924_3_gram7_run (by decide +kernel)

private def box27924_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram6_right.bind (run row27924Orientation.signs 20 0xb2a6b253ba62a281ba215321ba902130b397b175a0849783b27382735273b0738073b75332717031))).map Grid.toRows)
private def box27924_3_gram8_run0 : Option (Grid 12) := box27924_3_gram8_run0Rows.map Grid.ofRows
private theorem box27924_3_gram8_run0_eq : (box27924_3_gram6_right.bind (run row27924Orientation.signs 20 0xb2a6b253ba62a281ba215321ba902130b397b175a0849783b27382735273b0738073b75332717031)) = box27924_3_gram8_run0 := by decide +kernel

private theorem box27924_3_gram8_run : box27924_3_gram6_right.bind (run row27924Orientation.signs 20 0xb2a6b253ba62a281ba215321ba902130b397b175a0849783b27382735273b0738073b75332717031) = box27924_3_gram8_run0 :=
  box27924_3_gram8_run0_eq

def box27924_3_gram8 : Tree 12 := .close 20 0xb2a6b253ba62a281ba215321ba902130b397b175a0849783b27382735273b0738073b75332717031
private theorem box27924_3_gram8_checked : box27924_3_gram8.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27924_3_gram8_run (by decide +kernel)

def box27924_3_gram6 : Tree 12 := .split 14 0x3210213032105273a28153212130321021303210b175217382713271 3 7 (33095125637903) box27924_3_gram7 box27924_3_gram8
private theorem box27924_3_gram6_checked : box27924_3_gram6.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box27924_3_gram6_run box27924_3_gram6_left_eq box27924_3_gram6_right_eq box27924_3_gram7_checked box27924_3_gram8_checked

private def box27924_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram5_right.bind (run row27924Orientation.signs 9 0x91b7b175b753534132102173437143755471))).map Grid.toRows)
private def box27924_3_gram9_run0 : Option (Grid 12) := box27924_3_gram9_run0Rows.map Grid.ofRows
private theorem box27924_3_gram9_run0_eq : (box27924_3_gram5_right.bind (run row27924Orientation.signs 9 0x91b7b175b753534132102173437143755471)) = box27924_3_gram9_run0 := by decide +kernel

private theorem box27924_3_gram9_run : box27924_3_gram5_right.bind (run row27924Orientation.signs 9 0x91b7b175b753534132102173437143755471) = box27924_3_gram9_run0 :=
  box27924_3_gram9_run0_eq

private def box27924_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram9_run0 0 0 3 7 (33095125637903) false).map Grid.toRows)
private def box27924_3_gram9_left : Option (Grid 12) := box27924_3_gram9_leftRows.map Grid.ofRows
private theorem box27924_3_gram9_left_eq : splitChild? row27924Orientation.signs box27924_3_gram9_run0 0 0 3 7 (33095125637903) false = box27924_3_gram9_left := by decide +kernel

private def box27924_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram9_run0 0 0 3 7 (33095125637903) true).map Grid.toRows)
private def box27924_3_gram9_right : Option (Grid 12) := box27924_3_gram9_rightRows.map Grid.ofRows
private theorem box27924_3_gram9_right_eq : splitChild? row27924Orientation.signs box27924_3_gram9_run0 0 0 3 7 (33095125637903) true = box27924_3_gram9_right := by decide +kernel

private def box27924_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram9_left.bind (run row27924Orientation.signs 7 0xb873b7535341b3979783b7534371))).map Grid.toRows)
private def box27924_3_gram10_run0 : Option (Grid 12) := box27924_3_gram10_run0Rows.map Grid.ofRows
private theorem box27924_3_gram10_run0_eq : (box27924_3_gram9_left.bind (run row27924Orientation.signs 7 0xb873b7535341b3979783b7534371)) = box27924_3_gram10_run0 := by decide +kernel

private theorem box27924_3_gram10_run : box27924_3_gram9_left.bind (run row27924Orientation.signs 7 0xb873b7535341b3979783b7534371) = box27924_3_gram10_run0 :=
  box27924_3_gram10_run0_eq

private def box27924_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram10_run0 0 0 1 7 (-122417715533328) false).map Grid.toRows)
private def box27924_3_gram10_left : Option (Grid 12) := box27924_3_gram10_leftRows.map Grid.ofRows
private theorem box27924_3_gram10_left_eq : splitChild? row27924Orientation.signs box27924_3_gram10_run0 0 0 1 7 (-122417715533328) false = box27924_3_gram10_left := by decide +kernel

private def box27924_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram10_run0 0 0 1 7 (-122417715533328) true).map Grid.toRows)
private def box27924_3_gram10_right : Option (Grid 12) := box27924_3_gram10_rightRows.map Grid.ofRows
private theorem box27924_3_gram10_right_eq : splitChild? row27924Orientation.signs box27924_3_gram10_run0 0 0 1 7 (-122417715533328) true = box27924_3_gram10_right := by decide +kernel

private def box27924_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram10_left.bind (run row27924Orientation.signs 16 0x21a8a2b6ba84b873b2732173b753b453ba81b45153413270b175547143717031))).map Grid.toRows)
private def box27924_3_gram11_run0 : Option (Grid 12) := box27924_3_gram11_run0Rows.map Grid.ofRows
private theorem box27924_3_gram11_run0_eq : (box27924_3_gram10_left.bind (run row27924Orientation.signs 16 0x21a8a2b6ba84b873b2732173b753b453ba81b45153413270b175547143717031)) = box27924_3_gram11_run0 := by decide +kernel

private theorem box27924_3_gram11_run : box27924_3_gram10_left.bind (run row27924Orientation.signs 16 0x21a8a2b6ba84b873b2732173b753b453ba81b45153413270b175547143717031) = box27924_3_gram11_run0 :=
  box27924_3_gram11_run0_eq

def box27924_3_gram11 : Tree 12 := .close 16 0x21a8a2b6ba84b873b2732173b753b453ba81b45153413270b175547143717031
private theorem box27924_3_gram11_checked : box27924_3_gram11.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box27924_3_gram11_run (by decide +kernel)

private def box27924_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram10_right.bind (run row27924Orientation.signs 12 0x21a8a2b6ba84b2732173ba71b4513270a793b17354717031))).map Grid.toRows)
private def box27924_3_gram12_run0 : Option (Grid 12) := box27924_3_gram12_run0Rows.map Grid.ofRows
private theorem box27924_3_gram12_run0_eq : (box27924_3_gram10_right.bind (run row27924Orientation.signs 12 0x21a8a2b6ba84b2732173ba71b4513270a793b17354717031)) = box27924_3_gram12_run0 := by decide +kernel

private theorem box27924_3_gram12_run : box27924_3_gram10_right.bind (run row27924Orientation.signs 12 0x21a8a2b6ba84b2732173ba71b4513270a793b17354717031) = box27924_3_gram12_run0 :=
  box27924_3_gram12_run0_eq

def box27924_3_gram12 : Tree 12 := .close 12 0x21a8a2b6ba84b2732173ba71b4513270a793b17354717031
private theorem box27924_3_gram12_checked : box27924_3_gram12.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box27924_3_gram12_run (by decide +kernel)

def box27924_3_gram10 : Tree 12 := .split 7 0xb873b7535341b3979783b7534371 1 7 (-122417715533328) box27924_3_gram11 box27924_3_gram12
private theorem box27924_3_gram10_checked : box27924_3_gram10.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box27924_3_gram10_run box27924_3_gram10_left_eq box27924_3_gram10_right_eq box27924_3_gram11_checked box27924_3_gram12_checked

private def box27924_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram9_right.bind (run row27924Orientation.signs 32 0x321021a932b7b397a2b6b2a6a174b2739273b753a791a281ba9021303210b397a084928382739173b073b7535341403121303210b397978321738073b753437132717031))).map Grid.toRows)
private def box27924_3_gram13_run0 : Option (Grid 12) := box27924_3_gram13_run0Rows.map Grid.ofRows
private theorem box27924_3_gram13_run0_eq : (box27924_3_gram9_right.bind (run row27924Orientation.signs 32 0x321021a932b7b397a2b6b2a6a174b2739273b753a791a281ba9021303210b397a084928382739173b073b7535341403121303210b397978321738073b753437132717031)) = box27924_3_gram13_run0 := by decide +kernel

private def box27924_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram13_run0.bind (run row27924Orientation.signs 2 0x321021a9))).map Grid.toRows)
private def box27924_3_gram13_run32 : Option (Grid 12) := box27924_3_gram13_run32Rows.map Grid.ofRows
private theorem box27924_3_gram13_run32_eq : (box27924_3_gram13_run0.bind (run row27924Orientation.signs 2 0x321021a9)) = box27924_3_gram13_run32 := by decide +kernel

private theorem box27924_3_gram13_run : box27924_3_gram9_right.bind (run row27924Orientation.signs 34 0x321021a932b7b397a2b6b2a6a174b2739273b753a791a281ba9021303210b397a084928382739173b073b7535341403121303210b397978321738073b753437132717031) = box27924_3_gram13_run32 :=
  run_from_eq row27924Orientation.signs 32 2 0x321021a932b7b397a2b6b2a6a174b2739273b753a791a281ba9021303210b397a084928382739173b073b7535341403121303210b397978321738073b753437132717031 box27924_3_gram13_run0_eq (box27924_3_gram13_run32_eq)

def box27924_3_gram13 : Tree 12 := .close 34 0x321021a932b7b397a2b6b2a6a174b2739273b753a791a281ba9021303210b397a084928382739173b073b7535341403121303210b397978321738073b753437132717031
private theorem box27924_3_gram13_checked : box27924_3_gram13.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box27924_3_gram13_run (by decide +kernel)

def box27924_3_gram9 : Tree 12 := .split 9 0x91b7b175b753534132102173437143755471 3 7 (33095125637903) box27924_3_gram10 box27924_3_gram13
private theorem box27924_3_gram9_checked : box27924_3_gram9.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box27924_3_gram9_run box27924_3_gram9_left_eq box27924_3_gram9_right_eq box27924_3_gram10_checked box27924_3_gram13_checked

def box27924_3_gram5 : Tree 12 := .split 1 0xb753 1 7 (-133788485105212) box27924_3_gram6 box27924_3_gram9
private theorem box27924_3_gram5_checked : box27924_3_gram5.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box27924_3_gram5_run box27924_3_gram5_left_eq box27924_3_gram5_right_eq box27924_3_gram6_checked box27924_3_gram9_checked

private def box27924_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram4_right.bind (run row27924Orientation.signs 32 0xa174a793a3b2a1b2ba62a281b231ba21b321a2b6b2a6b175b273ba62b732ba2121303210a2b6b2a6b2738273b753ba62b132a281ba21532121303210b2a6b2738273b753a2815321ba90213032108273907321303210b175a08497832173b0738073b75332717031))).map Grid.toRows)
private def box27924_3_gram14_run0 : Option (Grid 12) := box27924_3_gram14_run0Rows.map Grid.ofRows
private theorem box27924_3_gram14_run0_eq : (box27924_3_gram4_right.bind (run row27924Orientation.signs 32 0xa174a793a3b2a1b2ba62a281b231ba21b321a2b6b2a6b175b273ba62b732ba2121303210a2b6b2a6b2738273b753ba62b132a281ba21532121303210b2a6b2738273b753a2815321ba90213032108273907321303210b175a08497832173b0738073b75332717031)) = box27924_3_gram14_run0 := by decide +kernel

private def box27924_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram14_run0.bind (run row27924Orientation.signs 20 0xa174a793a3b2a1b2ba62a281b231ba21b321a2b6b2a6b175b273ba62b732ba2121303210a2b6b2a6))).map Grid.toRows)
private def box27924_3_gram14_run32 : Option (Grid 12) := box27924_3_gram14_run32Rows.map Grid.ofRows
private theorem box27924_3_gram14_run32_eq : (box27924_3_gram14_run0.bind (run row27924Orientation.signs 20 0xa174a793a3b2a1b2ba62a281b231ba21b321a2b6b2a6b175b273ba62b732ba2121303210a2b6b2a6)) = box27924_3_gram14_run32 := by decide +kernel

private theorem box27924_3_gram14_run : box27924_3_gram4_right.bind (run row27924Orientation.signs 52 0xa174a793a3b2a1b2ba62a281b231ba21b321a2b6b2a6b175b273ba62b732ba2121303210a2b6b2a6b2738273b753ba62b132a281ba21532121303210b2a6b2738273b753a2815321ba90213032108273907321303210b175a08497832173b0738073b75332717031) = box27924_3_gram14_run32 :=
  run_from_eq row27924Orientation.signs 32 20 0xa174a793a3b2a1b2ba62a281b231ba21b321a2b6b2a6b175b273ba62b732ba2121303210a2b6b2a6b2738273b753ba62b132a281ba21532121303210b2a6b2738273b753a2815321ba90213032108273907321303210b175a08497832173b0738073b75332717031 box27924_3_gram14_run0_eq (box27924_3_gram14_run32_eq)

def box27924_3_gram14 : Tree 12 := .close 52 0xa174a793a3b2a1b2ba62a281b231ba21b321a2b6b2a6b175b273ba62b732ba2121303210a2b6b2a6b2738273b753ba62b132a281ba21532121303210b2a6b2738273b753a2815321ba90213032108273907321303210b175a08497832173b0738073b75332717031
private theorem box27924_3_gram14_checked : box27924_3_gram14.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box27924_3_gram14_run (by decide +kernel)

def box27924_3_gram4 : Tree 12 := .split 0 0x0 3 7 (49361986119165) box27924_3_gram5 box27924_3_gram14
private theorem box27924_3_gram4_checked : box27924_3_gram4.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27924_3_gram4_run box27924_3_gram4_left_eq box27924_3_gram4_right_eq box27924_3_gram5_checked box27924_3_gram14_checked

def box27924_3_gram2 : Tree 12 := .split 0 0x0 1 7 (-156530024248980) box27924_3_gram3 box27924_3_gram4
private theorem box27924_3_gram2_checked : box27924_3_gram2.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27924_3_gram2_run box27924_3_gram2_left_eq box27924_3_gram2_right_eq box27924_3_gram3_checked box27924_3_gram4_checked

private def box27924_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_gram1_right.bind (run row27924Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27924_3_gram15_run0 : Option (Grid 12) := box27924_3_gram15_run0Rows.map Grid.ofRows
private theorem box27924_3_gram15_run0_eq : (box27924_3_gram1_right.bind (run row27924Orientation.signs 2 0x31203271)) = box27924_3_gram15_run0 := by decide +kernel

private theorem box27924_3_gram15_run : box27924_3_gram1_right.bind (run row27924Orientation.signs 2 0x31203271) = box27924_3_gram15_run0 :=
  box27924_3_gram15_run0_eq

def box27924_3_gram15 : Tree 12 := .close 2 0x31203271
private theorem box27924_3_gram15_checked : box27924_3_gram15.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27924_3_gram15_run (by decide +kernel)

def box27924_3_gram1 : Tree 12 := .split 1 0x8271 3 7 (81895707081688) box27924_3_gram2 box27924_3_gram15
theorem box27924_3_gram1_checked : box27924_3_gram1.checkToFrom row27924Orientation.signs (fun _ => false) box27924_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27924_3_gram1_run box27924_3_gram1_left_eq box27924_3_gram1_right_eq box27924_3_gram2_checked box27924_3_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
