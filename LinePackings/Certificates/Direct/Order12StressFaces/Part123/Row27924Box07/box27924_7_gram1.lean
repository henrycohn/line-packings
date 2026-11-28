module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box07.Bounds

/-! # Gram checks for row 27924 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram0_left.bind (run row27924Orientation.signs 4 0x3210213082713271))).map Grid.toRows)
private def box27924_7_gram1_run0 : Option (Grid 12) := box27924_7_gram1_run0Rows.map Grid.ofRows
private theorem box27924_7_gram1_run0_eq : (box27924_7_gram0_left.bind (run row27924Orientation.signs 4 0x3210213082713271)) = box27924_7_gram1_run0 := by decide +kernel

private theorem box27924_7_gram1_run : box27924_7_gram0_left.bind (run row27924Orientation.signs 4 0x3210213082713271) = box27924_7_gram1_run0 :=
  box27924_7_gram1_run0_eq

private def box27924_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram1_run0 0 0 3 7 (81452778202250) false).map Grid.toRows)
private def box27924_7_gram1_left : Option (Grid 12) := box27924_7_gram1_leftRows.map Grid.ofRows
private theorem box27924_7_gram1_left_eq : splitChild? row27924Orientation.signs box27924_7_gram1_run0 0 0 3 7 (81452778202250) false = box27924_7_gram1_left := by decide +kernel

private def box27924_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram1_run0 0 0 3 7 (81452778202250) true).map Grid.toRows)
private def box27924_7_gram1_right : Option (Grid 12) := box27924_7_gram1_rightRows.map Grid.ofRows
private theorem box27924_7_gram1_right_eq : splitChild? row27924Orientation.signs box27924_7_gram1_run0 0 0 3 7 (81452778202250) true = box27924_7_gram1_right := by decide +kernel

private theorem box27924_7_gram2_run : box27924_7_gram1_left.bind (run row27924Orientation.signs 0 0x0) = box27924_7_gram1_left :=
  run_from_zero row27924Orientation.signs 0 box27924_7_gram1_left

private def box27924_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram1_left 0 0 1 7 (-153694331038831) false).map Grid.toRows)
private def box27924_7_gram2_left : Option (Grid 12) := box27924_7_gram2_leftRows.map Grid.ofRows
private theorem box27924_7_gram2_left_eq : splitChild? row27924Orientation.signs box27924_7_gram1_left 0 0 1 7 (-153694331038831) false = box27924_7_gram2_left := by decide +kernel

private def box27924_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram1_left 0 0 1 7 (-153694331038831) true).map Grid.toRows)
private def box27924_7_gram2_right : Option (Grid 12) := box27924_7_gram2_rightRows.map Grid.ofRows
private theorem box27924_7_gram2_right_eq : splitChild? row27924Orientation.signs box27924_7_gram1_left 0 0 1 7 (-153694331038831) true = box27924_7_gram2_right := by decide +kernel

private def box27924_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram2_left.bind (run row27924Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27924_7_gram3_run0 : Option (Grid 12) := box27924_7_gram3_run0Rows.map Grid.ofRows
private theorem box27924_7_gram3_run0_eq : (box27924_7_gram2_left.bind (run row27924Orientation.signs 3 0x321021733271)) = box27924_7_gram3_run0 := by decide +kernel

private theorem box27924_7_gram3_run : box27924_7_gram2_left.bind (run row27924Orientation.signs 3 0x321021733271) = box27924_7_gram3_run0 :=
  box27924_7_gram3_run0_eq

def box27924_7_gram3 : Tree 12 := .close 3 0x321021733271
private theorem box27924_7_gram3_checked : box27924_7_gram3.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27924_7_gram3_run (by decide +kernel)

private def box27924_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram2_right.bind (run row27924Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27924_7_gram4_run0 : Option (Grid 12) := box27924_7_gram4_run0Rows.map Grid.ofRows
private theorem box27924_7_gram4_run0_eq : (box27924_7_gram2_right.bind (run row27924Orientation.signs 2 0x85415471)) = box27924_7_gram4_run0 := by decide +kernel

private theorem box27924_7_gram4_run : box27924_7_gram2_right.bind (run row27924Orientation.signs 2 0x85415471) = box27924_7_gram4_run0 :=
  box27924_7_gram4_run0_eq

private def box27924_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram4_run0 0 0 3 7 (51299689837515) false).map Grid.toRows)
private def box27924_7_gram4_left : Option (Grid 12) := box27924_7_gram4_leftRows.map Grid.ofRows
private theorem box27924_7_gram4_left_eq : splitChild? row27924Orientation.signs box27924_7_gram4_run0 0 0 3 7 (51299689837515) false = box27924_7_gram4_left := by decide +kernel

private def box27924_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram4_run0 0 0 3 7 (51299689837515) true).map Grid.toRows)
private def box27924_7_gram4_right : Option (Grid 12) := box27924_7_gram4_rightRows.map Grid.ofRows
private theorem box27924_7_gram4_right_eq : splitChild? row27924Orientation.signs box27924_7_gram4_run0 0 0 3 7 (51299689837515) true = box27924_7_gram4_right := by decide +kernel

private def box27924_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram4_left.bind (run row27924Orientation.signs 2 0x9783b753))).map Grid.toRows)
private def box27924_7_gram5_run0 : Option (Grid 12) := box27924_7_gram5_run0Rows.map Grid.ofRows
private theorem box27924_7_gram5_run0_eq : (box27924_7_gram4_left.bind (run row27924Orientation.signs 2 0x9783b753)) = box27924_7_gram5_run0 := by decide +kernel

private theorem box27924_7_gram5_run : box27924_7_gram4_left.bind (run row27924Orientation.signs 2 0x9783b753) = box27924_7_gram5_run0 :=
  box27924_7_gram5_run0_eq

private def box27924_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram5_run0 0 0 1 7 (-133804338998473) false).map Grid.toRows)
private def box27924_7_gram5_left : Option (Grid 12) := box27924_7_gram5_leftRows.map Grid.ofRows
private theorem box27924_7_gram5_left_eq : splitChild? row27924Orientation.signs box27924_7_gram5_run0 0 0 1 7 (-133804338998473) false = box27924_7_gram5_left := by decide +kernel

private def box27924_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram5_run0 0 0 1 7 (-133804338998473) true).map Grid.toRows)
private def box27924_7_gram5_right : Option (Grid 12) := box27924_7_gram5_rightRows.map Grid.ofRows
private theorem box27924_7_gram5_right_eq : splitChild? row27924Orientation.signs box27924_7_gram5_run0 0 0 1 7 (-133804338998473) true = box27924_7_gram5_right := by decide +kernel

private def box27924_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram5_left.bind (run row27924Orientation.signs 32 0x76b3b753635253216320321052736052532121303210527353212130321052735073a281a041403153214350213032105273a54185415321502121303210b175217354714371827132717031))).map Grid.toRows)
private def box27924_7_gram6_run0 : Option (Grid 12) := box27924_7_gram6_run0Rows.map Grid.ofRows
private theorem box27924_7_gram6_run0_eq : (box27924_7_gram5_left.bind (run row27924Orientation.signs 32 0x76b3b753635253216320321052736052532121303210527353212130321052735073a281a041403153214350213032105273a54185415321502121303210b175217354714371827132717031)) = box27924_7_gram6_run0 := by decide +kernel

private def box27924_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram6_run0.bind (run row27924Orientation.signs 6 0x76b3b7536352532163203210))).map Grid.toRows)
private def box27924_7_gram6_run32 : Option (Grid 12) := box27924_7_gram6_run32Rows.map Grid.ofRows
private theorem box27924_7_gram6_run32_eq : (box27924_7_gram6_run0.bind (run row27924Orientation.signs 6 0x76b3b7536352532163203210)) = box27924_7_gram6_run32 := by decide +kernel

private theorem box27924_7_gram6_run : box27924_7_gram5_left.bind (run row27924Orientation.signs 38 0x76b3b753635253216320321052736052532121303210527353212130321052735073a281a041403153214350213032105273a54185415321502121303210b175217354714371827132717031) = box27924_7_gram6_run32 :=
  run_from_eq row27924Orientation.signs 32 6 0x76b3b753635253216320321052736052532121303210527353212130321052735073a281a041403153214350213032105273a54185415321502121303210b175217354714371827132717031 box27924_7_gram6_run0_eq (box27924_7_gram6_run32_eq)

private def box27924_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram6_run32 0 0 3 7 (36223145655147) false).map Grid.toRows)
private def box27924_7_gram6_left : Option (Grid 12) := box27924_7_gram6_leftRows.map Grid.ofRows
private theorem box27924_7_gram6_left_eq : splitChild? row27924Orientation.signs box27924_7_gram6_run32 0 0 3 7 (36223145655147) false = box27924_7_gram6_left := by decide +kernel

private def box27924_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram6_run32 0 0 3 7 (36223145655147) true).map Grid.toRows)
private def box27924_7_gram6_right : Option (Grid 12) := box27924_7_gram6_rightRows.map Grid.ofRows
private theorem box27924_7_gram6_right_eq : splitChild? row27924Orientation.signs box27924_7_gram6_run32 0 0 3 7 (36223145655147) true = box27924_7_gram6_right := by decide +kernel

private def box27924_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram6_left.bind (run row27924Orientation.signs 25 0xa054a562a0626052a2b6a58465b36573b27352735073b75363726352ba815321b397a08476b39783b87352738073b7537031))).map Grid.toRows)
private def box27924_7_gram7_run0 : Option (Grid 12) := box27924_7_gram7_run0Rows.map Grid.ofRows
private theorem box27924_7_gram7_run0_eq : (box27924_7_gram6_left.bind (run row27924Orientation.signs 25 0xa054a562a0626052a2b6a58465b36573b27352735073b75363726352ba815321b397a08476b39783b87352738073b7537031)) = box27924_7_gram7_run0 := by decide +kernel

private theorem box27924_7_gram7_run : box27924_7_gram6_left.bind (run row27924Orientation.signs 25 0xa054a562a0626052a2b6a58465b36573b27352735073b75363726352ba815321b397a08476b39783b87352738073b7537031) = box27924_7_gram7_run0 :=
  box27924_7_gram7_run0_eq

def box27924_7_gram7 : Tree 12 := .close 25 0xa054a562a0626052a2b6a58465b36573b27352735073b75363726352ba815321b397a08476b39783b87352738073b7537031
private theorem box27924_7_gram7_checked : box27924_7_gram7.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27924_7_gram7_run (by decide +kernel)

private def box27924_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram6_right.bind (run row27924Orientation.signs 21 0xa154a562a1626152a2815471813021303210a58465b38273527321738073637265327132803270323271))).map Grid.toRows)
private def box27924_7_gram8_run0 : Option (Grid 12) := box27924_7_gram8_run0Rows.map Grid.ofRows
private theorem box27924_7_gram8_run0_eq : (box27924_7_gram6_right.bind (run row27924Orientation.signs 21 0xa154a562a1626152a2815471813021303210a58465b38273527321738073637265327132803270323271)) = box27924_7_gram8_run0 := by decide +kernel

private theorem box27924_7_gram8_run : box27924_7_gram6_right.bind (run row27924Orientation.signs 21 0xa154a562a1626152a2815471813021303210a58465b38273527321738073637265327132803270323271) = box27924_7_gram8_run0 :=
  box27924_7_gram8_run0_eq

def box27924_7_gram8 : Tree 12 := .close 21 0xa154a562a1626152a2815471813021303210a58465b38273527321738073637265327132803270323271
private theorem box27924_7_gram8_checked : box27924_7_gram8.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box27924_7_gram8_run (by decide +kernel)

def box27924_7_gram6 : Tree 12 := .split 38 0x76b3b753635253216320321052736052532121303210527353212130321052735073a281a041403153214350213032105273a54185415321502121303210b175217354714371827132717031 3 7 (36223145655147) box27924_7_gram7 box27924_7_gram8
private theorem box27924_7_gram6_checked : box27924_7_gram6.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box27924_7_gram6_run box27924_7_gram6_left_eq box27924_7_gram6_right_eq box27924_7_gram7_checked box27924_7_gram8_checked

private def box27924_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram5_right.bind (run row27924Orientation.signs 4 0x5341437143505471))).map Grid.toRows)
private def box27924_7_gram9_run0 : Option (Grid 12) := box27924_7_gram9_run0Rows.map Grid.ofRows
private theorem box27924_7_gram9_run0_eq : (box27924_7_gram5_right.bind (run row27924Orientation.signs 4 0x5341437143505471)) = box27924_7_gram9_run0 := by decide +kernel

private theorem box27924_7_gram9_run : box27924_7_gram5_right.bind (run row27924Orientation.signs 4 0x5341437143505471) = box27924_7_gram9_run0 :=
  box27924_7_gram9_run0_eq

private def box27924_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram9_run0 0 0 3 7 (36223145655147) false).map Grid.toRows)
private def box27924_7_gram9_left : Option (Grid 12) := box27924_7_gram9_leftRows.map Grid.ofRows
private theorem box27924_7_gram9_left_eq : splitChild? row27924Orientation.signs box27924_7_gram9_run0 0 0 3 7 (36223145655147) false = box27924_7_gram9_left := by decide +kernel

private def box27924_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram9_run0 0 0 3 7 (36223145655147) true).map Grid.toRows)
private def box27924_7_gram9_right : Option (Grid 12) := box27924_7_gram9_rightRows.map Grid.ofRows
private theorem box27924_7_gram9_right_eq : splitChild? row27924Orientation.signs box27924_7_gram9_run0 0 0 3 7 (36223145655147) true = box27924_7_gram9_right := by decide +kernel

private def box27924_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram9_left.bind (run row27924Orientation.signs 9 0xa793b873b7535341b397b4759783b7534371))).map Grid.toRows)
private def box27924_7_gram10_run0 : Option (Grid 12) := box27924_7_gram10_run0Rows.map Grid.ofRows
private theorem box27924_7_gram10_run0_eq : (box27924_7_gram9_left.bind (run row27924Orientation.signs 9 0xa793b873b7535341b397b4759783b7534371)) = box27924_7_gram10_run0 := by decide +kernel

private theorem box27924_7_gram10_run : box27924_7_gram9_left.bind (run row27924Orientation.signs 9 0xa793b873b7535341b397b4759783b7534371) = box27924_7_gram10_run0 :=
  box27924_7_gram10_run0_eq

private def box27924_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram10_run0 0 0 1 7 (-123859342978294) false).map Grid.toRows)
private def box27924_7_gram10_left : Option (Grid 12) := box27924_7_gram10_leftRows.map Grid.ofRows
private theorem box27924_7_gram10_left_eq : splitChild? row27924Orientation.signs box27924_7_gram10_run0 0 0 1 7 (-123859342978294) false = box27924_7_gram10_left := by decide +kernel

private def box27924_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram10_run0 0 0 1 7 (-123859342978294) true).map Grid.toRows)
private def box27924_7_gram10_right : Option (Grid 12) := box27924_7_gram10_rightRows.map Grid.ofRows
private theorem box27924_7_gram10_right_eq : splitChild? row27924Orientation.signs box27924_7_gram10_run0 0 0 1 7 (-123859342978294) true = box27924_7_gram10_right := by decide +kernel

private def box27924_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram10_left.bind (run row27924Orientation.signs 32 0x321021a882b7a2b6b2a6ba84b873b273b753b453ba43a352a2813210a5b9b397a2b69573b2735273b753b453ba43ba8153412130b175a384b453547143713271))).map Grid.toRows)
private def box27924_7_gram11_run0 : Option (Grid 12) := box27924_7_gram11_run0Rows.map Grid.ofRows
private theorem box27924_7_gram11_run0_eq : (box27924_7_gram10_left.bind (run row27924Orientation.signs 32 0x321021a882b7a2b6b2a6ba84b873b273b753b453ba43a352a2813210a5b9b397a2b69573b2735273b753b453ba43ba8153412130b175a384b453547143713271)) = box27924_7_gram11_run0 := by decide +kernel

private theorem box27924_7_gram11_run : box27924_7_gram10_left.bind (run row27924Orientation.signs 32 0x321021a882b7a2b6b2a6ba84b873b273b753b453ba43a352a2813210a5b9b397a2b69573b2735273b753b453ba43ba8153412130b175a384b453547143713271) = box27924_7_gram11_run0 :=
  box27924_7_gram11_run0_eq

def box27924_7_gram11 : Tree 12 := .close 32 0x321021a882b7a2b6b2a6ba84b873b273b753b453ba43a352a2813210a5b9b397a2b69573b2735273b753b453ba43ba8153412130b175a384b453547143713271
private theorem box27924_7_gram11_checked : box27924_7_gram11.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27924_7_gram11_run (by decide +kernel)

private def box27924_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram10_right.bind (run row27924Orientation.signs 19 0x521021a8a2b6ba84b873b2735073b753b453ba43ba71b45153413270b175a384547143717031))).map Grid.toRows)
private def box27924_7_gram12_run0 : Option (Grid 12) := box27924_7_gram12_run0Rows.map Grid.ofRows
private theorem box27924_7_gram12_run0_eq : (box27924_7_gram10_right.bind (run row27924Orientation.signs 19 0x521021a8a2b6ba84b873b2735073b753b453ba43ba71b45153413270b175a384547143717031)) = box27924_7_gram12_run0 := by decide +kernel

private theorem box27924_7_gram12_run : box27924_7_gram10_right.bind (run row27924Orientation.signs 19 0x521021a8a2b6ba84b873b2735073b753b453ba43ba71b45153413270b175a384547143717031) = box27924_7_gram12_run0 :=
  box27924_7_gram12_run0_eq

def box27924_7_gram12 : Tree 12 := .close 19 0x521021a8a2b6ba84b873b2735073b753b453ba43ba71b45153413270b175a384547143717031
private theorem box27924_7_gram12_checked : box27924_7_gram12.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27924_7_gram12_run (by decide +kernel)

def box27924_7_gram10 : Tree 12 := .split 9 0xa793b873b7535341b397b4759783b7534371 1 7 (-123859342978294) box27924_7_gram11 box27924_7_gram12
private theorem box27924_7_gram10_checked : box27924_7_gram10.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box27924_7_gram10_run box27924_7_gram10_left_eq box27924_7_gram10_right_eq box27924_7_gram11_checked box27924_7_gram12_checked

private def box27924_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram9_right.bind (run row27924Orientation.signs 32 0xa174a792a19292a1a28121303210a2b6b27392738273b753ba9021303210b397a0849173b0738073b753403121303210b39791759783928395732173b753437132717031))).map Grid.toRows)
private def box27924_7_gram13_run0 : Option (Grid 12) := box27924_7_gram13_run0Rows.map Grid.ofRows
private theorem box27924_7_gram13_run0_eq : (box27924_7_gram9_right.bind (run row27924Orientation.signs 32 0xa174a792a19292a1a28121303210a2b6b27392738273b753ba9021303210b397a0849173b0738073b753403121303210b39791759783928395732173b753437132717031)) = box27924_7_gram13_run0 := by decide +kernel

private def box27924_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram13_run0.bind (run row27924Orientation.signs 2 0xa174a792))).map Grid.toRows)
private def box27924_7_gram13_run32 : Option (Grid 12) := box27924_7_gram13_run32Rows.map Grid.ofRows
private theorem box27924_7_gram13_run32_eq : (box27924_7_gram13_run0.bind (run row27924Orientation.signs 2 0xa174a792)) = box27924_7_gram13_run32 := by decide +kernel

private theorem box27924_7_gram13_run : box27924_7_gram9_right.bind (run row27924Orientation.signs 34 0xa174a792a19292a1a28121303210a2b6b27392738273b753ba9021303210b397a0849173b0738073b753403121303210b39791759783928395732173b753437132717031) = box27924_7_gram13_run32 :=
  run_from_eq row27924Orientation.signs 32 2 0xa174a792a19292a1a28121303210a2b6b27392738273b753ba9021303210b397a0849173b0738073b753403121303210b39791759783928395732173b753437132717031 box27924_7_gram13_run0_eq (box27924_7_gram13_run32_eq)

def box27924_7_gram13 : Tree 12 := .close 34 0xa174a792a19292a1a28121303210a2b6b27392738273b753ba9021303210b397a0849173b0738073b753403121303210b39791759783928395732173b753437132717031
private theorem box27924_7_gram13_checked : box27924_7_gram13.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box27924_7_gram13_run (by decide +kernel)

def box27924_7_gram9 : Tree 12 := .split 4 0x5341437143505471 3 7 (36223145655147) box27924_7_gram10 box27924_7_gram13
private theorem box27924_7_gram9_checked : box27924_7_gram9.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box27924_7_gram9_run box27924_7_gram9_left_eq box27924_7_gram9_right_eq box27924_7_gram10_checked box27924_7_gram13_checked

def box27924_7_gram5 : Tree 12 := .split 2 0x9783b753 1 7 (-133804338998473) box27924_7_gram6 box27924_7_gram9
private theorem box27924_7_gram5_checked : box27924_7_gram5.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box27924_7_gram5_run box27924_7_gram5_left_eq box27924_7_gram5_right_eq box27924_7_gram6_checked box27924_7_gram9_checked

private def box27924_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram4_right.bind (run row27924Orientation.signs 32 0x21a8a2b68273b253a1626152ba215321213032105287a2b6b2a665b38573b25365b25321ba90213063203210b0975287b2a6a0848573b273b07390738073b75360527032a2817031403185215321ba9043502130321052878273b07390735073b753713285215321502121303210827321303210b175a084978321738073b7536352437132717031))).map Grid.toRows)
private def box27924_7_gram14_run0 : Option (Grid 12) := box27924_7_gram14_run0Rows.map Grid.ofRows
private theorem box27924_7_gram14_run0_eq : (box27924_7_gram4_right.bind (run row27924Orientation.signs 32 0x21a8a2b68273b253a1626152ba215321213032105287a2b6b2a665b38573b25365b25321ba90213063203210b0975287b2a6a0848573b273b07390738073b75360527032a2817031403185215321ba9043502130321052878273b07390735073b753713285215321502121303210827321303210b175a084978321738073b7536352437132717031)) = box27924_7_gram14_run0 := by decide +kernel

private def box27924_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram14_run0.bind (run row27924Orientation.signs 32 0x21a8a2b68273b253a1626152ba215321213032105287a2b6b2a665b38573b25365b25321ba90213063203210b0975287b2a6a0848573b273b07390738073b75360527032a2817031))).map Grid.toRows)
private def box27924_7_gram14_run32 : Option (Grid 12) := box27924_7_gram14_run32Rows.map Grid.ofRows
private theorem box27924_7_gram14_run32_eq : (box27924_7_gram14_run0.bind (run row27924Orientation.signs 32 0x21a8a2b68273b253a1626152ba215321213032105287a2b6b2a665b38573b25365b25321ba90213063203210b0975287b2a6a0848573b273b07390738073b75360527032a2817031)) = box27924_7_gram14_run32 := by decide +kernel

private def box27924_7_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram14_run32.bind (run row27924Orientation.signs 4 0x21a8a2b68273b253))).map Grid.toRows)
private def box27924_7_gram14_run64 : Option (Grid 12) := box27924_7_gram14_run64Rows.map Grid.ofRows
private theorem box27924_7_gram14_run64_eq : (box27924_7_gram14_run32.bind (run row27924Orientation.signs 4 0x21a8a2b68273b253)) = box27924_7_gram14_run64 := by decide +kernel

private theorem box27924_7_gram14_run : box27924_7_gram4_right.bind (run row27924Orientation.signs 68 0x21a8a2b68273b253a1626152ba215321213032105287a2b6b2a665b38573b25365b25321ba90213063203210b0975287b2a6a0848573b273b07390738073b75360527032a2817031403185215321ba9043502130321052878273b07390735073b753713285215321502121303210827321303210b175a084978321738073b7536352437132717031) = box27924_7_gram14_run64 :=
  run_from_eq row27924Orientation.signs 32 36 0x21a8a2b68273b253a1626152ba215321213032105287a2b6b2a665b38573b25365b25321ba90213063203210b0975287b2a6a0848573b273b07390738073b75360527032a2817031403185215321ba9043502130321052878273b07390735073b753713285215321502121303210827321303210b175a084978321738073b7536352437132717031 box27924_7_gram14_run0_eq (run_from_eq row27924Orientation.signs 32 4 0x21a8a2b68273b253a1626152ba215321213032105287a2b6b2a665b38573b25365b25321ba90213063203210b0975287b2a6a0848573b273b07390738073b75360527032a2817031 box27924_7_gram14_run32_eq (box27924_7_gram14_run64_eq))

def box27924_7_gram14 : Tree 12 := .close 68 0x21a8a2b68273b253a1626152ba215321213032105287a2b6b2a665b38573b25365b25321ba90213063203210b0975287b2a6a0848573b273b07390738073b75360527032a2817031403185215321ba9043502130321052878273b07390735073b753713285215321502121303210827321303210b175a084978321738073b7536352437132717031
private theorem box27924_7_gram14_checked : box27924_7_gram14.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box27924_7_gram14_run (by decide +kernel)

def box27924_7_gram4 : Tree 12 := .split 2 0x85415471 3 7 (51299689837515) box27924_7_gram5 box27924_7_gram14
private theorem box27924_7_gram4_checked : box27924_7_gram4.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27924_7_gram4_run box27924_7_gram4_left_eq box27924_7_gram4_right_eq box27924_7_gram5_checked box27924_7_gram14_checked

def box27924_7_gram2 : Tree 12 := .split 0 0x0 1 7 (-153694331038831) box27924_7_gram3 box27924_7_gram4
private theorem box27924_7_gram2_checked : box27924_7_gram2.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27924_7_gram2_run box27924_7_gram2_left_eq box27924_7_gram2_right_eq box27924_7_gram3_checked box27924_7_gram4_checked

private def box27924_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram1_right.bind (run row27924Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27924_7_gram15_run0 : Option (Grid 12) := box27924_7_gram15_run0Rows.map Grid.ofRows
private theorem box27924_7_gram15_run0_eq : (box27924_7_gram1_right.bind (run row27924Orientation.signs 3 0x321021733271)) = box27924_7_gram15_run0 := by decide +kernel

private theorem box27924_7_gram15_run : box27924_7_gram1_right.bind (run row27924Orientation.signs 3 0x321021733271) = box27924_7_gram15_run0 :=
  box27924_7_gram15_run0_eq

def box27924_7_gram15 : Tree 12 := .close 3 0x321021733271
private theorem box27924_7_gram15_checked : box27924_7_gram15.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box27924_7_gram15_run (by decide +kernel)

def box27924_7_gram1 : Tree 12 := .split 4 0x3210213082713271 3 7 (81452778202250) box27924_7_gram2 box27924_7_gram15
theorem box27924_7_gram1_checked : box27924_7_gram1.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27924_7_gram1_run box27924_7_gram1_left_eq box27924_7_gram1_right_eq box27924_7_gram2_checked box27924_7_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
