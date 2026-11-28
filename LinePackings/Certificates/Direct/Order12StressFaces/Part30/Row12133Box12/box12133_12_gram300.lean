module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

/-! # Gram checks for row 12133 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_12_gram300_run : box12133_12_gram256_right.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram256_right :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram256_right

private def box12133_12_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram256_right 0 0 4 8 (102312193020560) false).map Grid.toRows)
private def box12133_12_gram300_left : Option (Grid 12) := box12133_12_gram300_leftRows.map Grid.ofRows
private theorem box12133_12_gram300_left_eq : splitChild? row12133Orientation.signs box12133_12_gram256_right 0 0 4 8 (102312193020560) false = box12133_12_gram300_left := by decide +kernel

private def box12133_12_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram256_right 0 0 4 8 (102312193020560) true).map Grid.toRows)
private def box12133_12_gram300_right : Option (Grid 12) := box12133_12_gram300_rightRows.map Grid.ofRows
private theorem box12133_12_gram300_right_eq : splitChild? row12133Orientation.signs box12133_12_gram256_right 0 0 4 8 (102312193020560) true = box12133_12_gram300_right := by decide +kernel

private def box12133_12_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram300_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_12_gram301_run0 : Option (Grid 12) := box12133_12_gram301_run0Rows.map Grid.ofRows
private theorem box12133_12_gram301_run0_eq : (box12133_12_gram300_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_12_gram301_run0 := by decide +kernel

private theorem box12133_12_gram301_run : box12133_12_gram300_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_12_gram301_run0 :=
  box12133_12_gram301_run0_eq

private def box12133_12_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram301_run0 0 0 1 10 (163089952817594) false).map Grid.toRows)
private def box12133_12_gram301_left : Option (Grid 12) := box12133_12_gram301_leftRows.map Grid.ofRows
private theorem box12133_12_gram301_left_eq : splitChild? row12133Orientation.signs box12133_12_gram301_run0 0 0 1 10 (163089952817594) false = box12133_12_gram301_left := by decide +kernel

private def box12133_12_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram301_run0 0 0 1 10 (163089952817594) true).map Grid.toRows)
private def box12133_12_gram301_right : Option (Grid 12) := box12133_12_gram301_rightRows.map Grid.ofRows
private theorem box12133_12_gram301_right_eq : splitChild? row12133Orientation.signs box12133_12_gram301_run0 0 0 1 10 (163089952817594) true = box12133_12_gram301_right := by decide +kernel

private theorem box12133_12_gram302_run : box12133_12_gram301_left.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram301_left :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram301_left

private def box12133_12_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram301_left 0 0 1 8 (164106066822922) false).map Grid.toRows)
private def box12133_12_gram302_left : Option (Grid 12) := box12133_12_gram302_leftRows.map Grid.ofRows
private theorem box12133_12_gram302_left_eq : splitChild? row12133Orientation.signs box12133_12_gram301_left 0 0 1 8 (164106066822922) false = box12133_12_gram302_left := by decide +kernel

private def box12133_12_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram301_left 0 0 1 8 (164106066822922) true).map Grid.toRows)
private def box12133_12_gram302_right : Option (Grid 12) := box12133_12_gram302_rightRows.map Grid.ofRows
private theorem box12133_12_gram302_right_eq : splitChild? row12133Orientation.signs box12133_12_gram301_left 0 0 1 8 (164106066822922) true = box12133_12_gram302_right := by decide +kernel

private def box12133_12_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram302_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_12_gram303_run0 : Option (Grid 12) := box12133_12_gram303_run0Rows.map Grid.ofRows
private theorem box12133_12_gram303_run0_eq : (box12133_12_gram302_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_12_gram303_run0 := by decide +kernel

private theorem box12133_12_gram303_run : box12133_12_gram302_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_12_gram303_run0 :=
  box12133_12_gram303_run0_eq

private def box12133_12_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram303_run0 0 0 4 8 (64450177252509) false).map Grid.toRows)
private def box12133_12_gram303_left : Option (Grid 12) := box12133_12_gram303_leftRows.map Grid.ofRows
private theorem box12133_12_gram303_left_eq : splitChild? row12133Orientation.signs box12133_12_gram303_run0 0 0 4 8 (64450177252509) false = box12133_12_gram303_left := by decide +kernel

private def box12133_12_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram303_run0 0 0 4 8 (64450177252509) true).map Grid.toRows)
private def box12133_12_gram303_right : Option (Grid 12) := box12133_12_gram303_rightRows.map Grid.ofRows
private theorem box12133_12_gram303_right_eq : splitChild? row12133Orientation.signs box12133_12_gram303_run0 0 0 4 8 (64450177252509) true = box12133_12_gram303_right := by decide +kernel

private def box12133_12_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram303_left.bind (run row12133Orientation.signs 4 0x90319381b4989184))).map Grid.toRows)
private def box12133_12_gram304_run0 : Option (Grid 12) := box12133_12_gram304_run0Rows.map Grid.ofRows
private theorem box12133_12_gram304_run0_eq : (box12133_12_gram303_left.bind (run row12133Orientation.signs 4 0x90319381b4989184)) = box12133_12_gram304_run0 := by decide +kernel

private theorem box12133_12_gram304_run : box12133_12_gram303_left.bind (run row12133Orientation.signs 4 0x90319381b4989184) = box12133_12_gram304_run0 :=
  box12133_12_gram304_run0_eq

private def box12133_12_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram304_run0 0 0 1 10 (140339654262071) false).map Grid.toRows)
private def box12133_12_gram304_left : Option (Grid 12) := box12133_12_gram304_leftRows.map Grid.ofRows
private theorem box12133_12_gram304_left_eq : splitChild? row12133Orientation.signs box12133_12_gram304_run0 0 0 1 10 (140339654262071) false = box12133_12_gram304_left := by decide +kernel

private def box12133_12_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram304_run0 0 0 1 10 (140339654262071) true).map Grid.toRows)
private def box12133_12_gram304_right : Option (Grid 12) := box12133_12_gram304_rightRows.map Grid.ofRows
private theorem box12133_12_gram304_right_eq : splitChild? row12133Orientation.signs box12133_12_gram304_run0 0 0 1 10 (140339654262071) true = box12133_12_gram304_right := by decide +kernel

private theorem box12133_12_gram305_run : box12133_12_gram304_left.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram304_left :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram304_left

private def box12133_12_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram304_left 0 0 1 8 (141863825270063) false).map Grid.toRows)
private def box12133_12_gram305_left : Option (Grid 12) := box12133_12_gram305_leftRows.map Grid.ofRows
private theorem box12133_12_gram305_left_eq : splitChild? row12133Orientation.signs box12133_12_gram304_left 0 0 1 8 (141863825270063) false = box12133_12_gram305_left := by decide +kernel

private def box12133_12_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram304_left 0 0 1 8 (141863825270063) true).map Grid.toRows)
private def box12133_12_gram305_right : Option (Grid 12) := box12133_12_gram305_rightRows.map Grid.ofRows
private theorem box12133_12_gram305_right_eq : splitChild? row12133Orientation.signs box12133_12_gram304_left 0 0 1 8 (141863825270063) true = box12133_12_gram305_right := by decide +kernel

private def box12133_12_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram305_left.bind (run row12133Orientation.signs 4 0xb580b09890818031))).map Grid.toRows)
private def box12133_12_gram306_run0 : Option (Grid 12) := box12133_12_gram306_run0Rows.map Grid.ofRows
private theorem box12133_12_gram306_run0_eq : (box12133_12_gram305_left.bind (run row12133Orientation.signs 4 0xb580b09890818031)) = box12133_12_gram306_run0 := by decide +kernel

private theorem box12133_12_gram306_run : box12133_12_gram305_left.bind (run row12133Orientation.signs 4 0xb580b09890818031) = box12133_12_gram306_run0 :=
  box12133_12_gram306_run0_eq

private def box12133_12_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram306_run0 0 0 4 8 (45519169368483) false).map Grid.toRows)
private def box12133_12_gram306_left : Option (Grid 12) := box12133_12_gram306_leftRows.map Grid.ofRows
private theorem box12133_12_gram306_left_eq : splitChild? row12133Orientation.signs box12133_12_gram306_run0 0 0 4 8 (45519169368483) false = box12133_12_gram306_left := by decide +kernel

private def box12133_12_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram306_run0 0 0 4 8 (45519169368483) true).map Grid.toRows)
private def box12133_12_gram306_right : Option (Grid 12) := box12133_12_gram306_rightRows.map Grid.ofRows
private theorem box12133_12_gram306_right_eq : splitChild? row12133Orientation.signs box12133_12_gram306_run0 0 0 4 8 (45519169368483) true = box12133_12_gram306_right := by decide +kernel

private def box12133_12_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram306_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184))).map Grid.toRows)
private def box12133_12_gram307_run0 : Option (Grid 12) := box12133_12_gram307_run0Rows.map Grid.ofRows
private theorem box12133_12_gram307_run0_eq : (box12133_12_gram306_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184)) = box12133_12_gram307_run0 := by decide +kernel

private theorem box12133_12_gram307_run : box12133_12_gram306_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184) = box12133_12_gram307_run0 :=
  box12133_12_gram307_run0_eq

def box12133_12_gram307 : Tree 12 := .close 7 0x805151a951a4a94154b8b4989184
private theorem box12133_12_gram307_checked : box12133_12_gram307.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram306_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram307_run (by decide +kernel)

private def box12133_12_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram306_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_12_gram308_run0 : Option (Grid 12) := box12133_12_gram308_run0Rows.map Grid.ofRows
private theorem box12133_12_gram308_run0_eq : (box12133_12_gram306_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_12_gram308_run0 := by decide +kernel

private theorem box12133_12_gram308_run : box12133_12_gram306_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_12_gram308_run0 :=
  box12133_12_gram308_run0_eq

def box12133_12_gram308 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_12_gram308_checked : box12133_12_gram308.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram306_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram308_run (by decide +kernel)

def box12133_12_gram306 : Tree 12 := .split 4 0xb580b09890818031 4 8 (45519169368483) box12133_12_gram307 box12133_12_gram308
private theorem box12133_12_gram306_checked : box12133_12_gram306.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram305_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram306_run box12133_12_gram306_left_eq box12133_12_gram306_right_eq box12133_12_gram307_checked box12133_12_gram308_checked

private def box12133_12_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram305_right.bind (run row12133Orientation.signs 21 0x805151a951a454b8b58151a454b8b4935183b580b398b0989381a9419031b19893849184438190818031))).map Grid.toRows)
private def box12133_12_gram309_run0 : Option (Grid 12) := box12133_12_gram309_run0Rows.map Grid.ofRows
private theorem box12133_12_gram309_run0_eq : (box12133_12_gram305_right.bind (run row12133Orientation.signs 21 0x805151a951a454b8b58151a454b8b4935183b580b398b0989381a9419031b19893849184438190818031)) = box12133_12_gram309_run0 := by decide +kernel

private theorem box12133_12_gram309_run : box12133_12_gram305_right.bind (run row12133Orientation.signs 21 0x805151a951a454b8b58151a454b8b4935183b580b398b0989381a9419031b19893849184438190818031) = box12133_12_gram309_run0 :=
  box12133_12_gram309_run0_eq

def box12133_12_gram309 : Tree 12 := .close 21 0x805151a951a454b8b58151a454b8b4935183b580b398b0989381a9419031b19893849184438190818031
private theorem box12133_12_gram309_checked : box12133_12_gram309.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram305_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram309_run (by decide +kernel)

def box12133_12_gram305 : Tree 12 := .split 0 0x0 1 8 (141863825270063) box12133_12_gram306 box12133_12_gram309
private theorem box12133_12_gram305_checked : box12133_12_gram305.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram304_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram305_run box12133_12_gram305_left_eq box12133_12_gram305_right_eq box12133_12_gram306_checked box12133_12_gram309_checked

private def box12133_12_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram304_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4))).map Grid.toRows)
private def box12133_12_gram310_run0 : Option (Grid 12) := box12133_12_gram310_run0Rows.map Grid.ofRows
private theorem box12133_12_gram310_run0_eq : (box12133_12_gram304_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4)) = box12133_12_gram310_run0 := by decide +kernel

private theorem box12133_12_gram310_run : box12133_12_gram304_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4) = box12133_12_gram310_run0 :=
  box12133_12_gram310_run0_eq

private def box12133_12_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram310_run0 0 0 1 8 (140308864100866) false).map Grid.toRows)
private def box12133_12_gram310_left : Option (Grid 12) := box12133_12_gram310_leftRows.map Grid.ofRows
private theorem box12133_12_gram310_left_eq : splitChild? row12133Orientation.signs box12133_12_gram310_run0 0 0 1 8 (140308864100866) false = box12133_12_gram310_left := by decide +kernel

private def box12133_12_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram310_run0 0 0 1 8 (140308864100866) true).map Grid.toRows)
private def box12133_12_gram310_right : Option (Grid 12) := box12133_12_gram310_rightRows.map Grid.ofRows
private theorem box12133_12_gram310_right_eq : splitChild? row12133Orientation.signs box12133_12_gram310_run0 0 0 1 8 (140308864100866) true = box12133_12_gram310_right := by decide +kernel

private def box12133_12_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram310_left.bind (run row12133Orientation.signs 12 0xa15454835183538053a953985098a3919381438190818031))).map Grid.toRows)
private def box12133_12_gram311_run0 : Option (Grid 12) := box12133_12_gram311_run0Rows.map Grid.ofRows
private theorem box12133_12_gram311_run0_eq : (box12133_12_gram310_left.bind (run row12133Orientation.signs 12 0xa15454835183538053a953985098a3919381438190818031)) = box12133_12_gram311_run0 := by decide +kernel

private theorem box12133_12_gram311_run : box12133_12_gram310_left.bind (run row12133Orientation.signs 12 0xa15454835183538053a953985098a3919381438190818031) = box12133_12_gram311_run0 :=
  box12133_12_gram311_run0_eq

def box12133_12_gram311 : Tree 12 := .close 12 0xa15454835183538053a953985098a3919381438190818031
private theorem box12133_12_gram311_checked : box12133_12_gram311.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram310_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram311_run (by decide +kernel)

private def box12133_12_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram310_right.bind (run row12133Orientation.signs 4 0xa95151a951989184))).map Grid.toRows)
private def box12133_12_gram312_run0 : Option (Grid 12) := box12133_12_gram312_run0Rows.map Grid.ofRows
private theorem box12133_12_gram312_run0_eq : (box12133_12_gram310_right.bind (run row12133Orientation.signs 4 0xa95151a951989184)) = box12133_12_gram312_run0 := by decide +kernel

private theorem box12133_12_gram312_run : box12133_12_gram310_right.bind (run row12133Orientation.signs 4 0xa95151a951989184) = box12133_12_gram312_run0 :=
  box12133_12_gram312_run0_eq

def box12133_12_gram312 : Tree 12 := .close 4 0xa95151a951989184
private theorem box12133_12_gram312_checked : box12133_12_gram312.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram310_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram312_run (by decide +kernel)

def box12133_12_gram310 : Tree 12 := .split 5 0x54a1a941519891a451a4 1 8 (140308864100866) box12133_12_gram311 box12133_12_gram312
private theorem box12133_12_gram310_checked : box12133_12_gram310.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram304_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram310_run box12133_12_gram310_left_eq box12133_12_gram310_right_eq box12133_12_gram311_checked box12133_12_gram312_checked

def box12133_12_gram304 : Tree 12 := .split 4 0x90319381b4989184 1 10 (140339654262071) box12133_12_gram305 box12133_12_gram310
private theorem box12133_12_gram304_checked : box12133_12_gram304.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram303_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram304_run box12133_12_gram304_left_eq box12133_12_gram304_right_eq box12133_12_gram305_checked box12133_12_gram310_checked

private def box12133_12_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram303_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081))).map Grid.toRows)
private def box12133_12_gram313_run0 : Option (Grid 12) := box12133_12_gram313_run0Rows.map Grid.ofRows
private theorem box12133_12_gram313_run0_eq : (box12133_12_gram303_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081)) = box12133_12_gram313_run0 := by decide +kernel

private theorem box12133_12_gram313_run : box12133_12_gram303_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081) = box12133_12_gram313_run0 :=
  box12133_12_gram313_run0_eq

private def box12133_12_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram313_run0 0 0 1 10 (140339654262071) false).map Grid.toRows)
private def box12133_12_gram313_left : Option (Grid 12) := box12133_12_gram313_leftRows.map Grid.ofRows
private theorem box12133_12_gram313_left_eq : splitChild? row12133Orientation.signs box12133_12_gram313_run0 0 0 1 10 (140339654262071) false = box12133_12_gram313_left := by decide +kernel

private def box12133_12_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram313_run0 0 0 1 10 (140339654262071) true).map Grid.toRows)
private def box12133_12_gram313_right : Option (Grid 12) := box12133_12_gram313_rightRows.map Grid.ofRows
private theorem box12133_12_gram313_right_eq : splitChild? row12133Orientation.signs box12133_12_gram313_run0 0 0 1 10 (140339654262071) true = box12133_12_gram313_right := by decide +kernel

private def box12133_12_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram313_left.bind (run row12133Orientation.signs 1 0xba84))).map Grid.toRows)
private def box12133_12_gram314_run0 : Option (Grid 12) := box12133_12_gram314_run0Rows.map Grid.ofRows
private theorem box12133_12_gram314_run0_eq : (box12133_12_gram313_left.bind (run row12133Orientation.signs 1 0xba84)) = box12133_12_gram314_run0 := by decide +kernel

private theorem box12133_12_gram314_run : box12133_12_gram313_left.bind (run row12133Orientation.signs 1 0xba84) = box12133_12_gram314_run0 :=
  box12133_12_gram314_run0_eq

private def box12133_12_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram314_run0 0 0 1 8 (141863825270063) false).map Grid.toRows)
private def box12133_12_gram314_left : Option (Grid 12) := box12133_12_gram314_leftRows.map Grid.ofRows
private theorem box12133_12_gram314_left_eq : splitChild? row12133Orientation.signs box12133_12_gram314_run0 0 0 1 8 (141863825270063) false = box12133_12_gram314_left := by decide +kernel

private def box12133_12_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram314_run0 0 0 1 8 (141863825270063) true).map Grid.toRows)
private def box12133_12_gram314_right : Option (Grid 12) := box12133_12_gram314_rightRows.map Grid.ofRows
private theorem box12133_12_gram314_right_eq : splitChild? row12133Orientation.signs box12133_12_gram314_run0 0 0 1 8 (141863825270063) true = box12133_12_gram314_right := by decide +kernel

private def box12133_12_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram314_left.bind (run row12133Orientation.signs 31 0xb2a1a27121b0b276ba8571b3b052a8b172b1b2a1b581a251ba41b73151b8b1a451a454b85098ba8590849031b580b19893849184b08443814081a8418031))).map Grid.toRows)
private def box12133_12_gram315_run0 : Option (Grid 12) := box12133_12_gram315_run0Rows.map Grid.ofRows
private theorem box12133_12_gram315_run0_eq : (box12133_12_gram314_left.bind (run row12133Orientation.signs 31 0xb2a1a27121b0b276ba8571b3b052a8b172b1b2a1b581a251ba41b73151b8b1a451a454b85098ba8590849031b580b19893849184b08443814081a8418031)) = box12133_12_gram315_run0 := by decide +kernel

private theorem box12133_12_gram315_run : box12133_12_gram314_left.bind (run row12133Orientation.signs 31 0xb2a1a27121b0b276ba8571b3b052a8b172b1b2a1b581a251ba41b73151b8b1a451a454b85098ba8590849031b580b19893849184b08443814081a8418031) = box12133_12_gram315_run0 :=
  box12133_12_gram315_run0_eq

def box12133_12_gram315 : Tree 12 := .close 31 0xb2a1a27121b0b276ba8571b3b052a8b172b1b2a1b581a251ba41b73151b8b1a451a454b85098ba8590849031b580b19893849184b08443814081a8418031
private theorem box12133_12_gram315_checked : box12133_12_gram315.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram314_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram315_run (by decide +kernel)

private def box12133_12_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram314_right.bind (run row12133Orientation.signs 8 0x108551a454b8b581b1a4b198ba85a841))).map Grid.toRows)
private def box12133_12_gram316_run0 : Option (Grid 12) := box12133_12_gram316_run0Rows.map Grid.ofRows
private theorem box12133_12_gram316_run0_eq : (box12133_12_gram314_right.bind (run row12133Orientation.signs 8 0x108551a454b8b581b1a4b198ba85a841)) = box12133_12_gram316_run0 := by decide +kernel

private theorem box12133_12_gram316_run : box12133_12_gram314_right.bind (run row12133Orientation.signs 8 0x108551a454b8b581b1a4b198ba85a841) = box12133_12_gram316_run0 :=
  box12133_12_gram316_run0_eq

def box12133_12_gram316 : Tree 12 := .close 8 0x108551a454b8b581b1a4b198ba85a841
private theorem box12133_12_gram316_checked : box12133_12_gram316.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram314_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram316_run (by decide +kernel)

def box12133_12_gram314 : Tree 12 := .split 1 0xba84 1 8 (141863825270063) box12133_12_gram315 box12133_12_gram316
private theorem box12133_12_gram314_checked : box12133_12_gram314.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram313_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram314_run box12133_12_gram314_left_eq box12133_12_gram314_right_eq box12133_12_gram315_checked box12133_12_gram316_checked

private def box12133_12_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram313_right.bind (run row12133Orientation.signs 7 0xb1a4ba94a9415198ba8551a4a841))).map Grid.toRows)
private def box12133_12_gram317_run0 : Option (Grid 12) := box12133_12_gram317_run0Rows.map Grid.ofRows
private theorem box12133_12_gram317_run0_eq : (box12133_12_gram313_right.bind (run row12133Orientation.signs 7 0xb1a4ba94a9415198ba8551a4a841)) = box12133_12_gram317_run0 := by decide +kernel

private theorem box12133_12_gram317_run : box12133_12_gram313_right.bind (run row12133Orientation.signs 7 0xb1a4ba94a9415198ba8551a4a841) = box12133_12_gram317_run0 :=
  box12133_12_gram317_run0_eq

private def box12133_12_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram317_run0 0 0 1 8 (141863825270063) false).map Grid.toRows)
private def box12133_12_gram317_left : Option (Grid 12) := box12133_12_gram317_leftRows.map Grid.ofRows
private theorem box12133_12_gram317_left_eq : splitChild? row12133Orientation.signs box12133_12_gram317_run0 0 0 1 8 (141863825270063) false = box12133_12_gram317_left := by decide +kernel

private def box12133_12_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram317_run0 0 0 1 8 (141863825270063) true).map Grid.toRows)
private def box12133_12_gram317_right : Option (Grid 12) := box12133_12_gram317_rightRows.map Grid.ofRows
private theorem box12133_12_gram317_right_eq : splitChild? row12133Orientation.signs box12133_12_gram317_run0 0 0 1 8 (141863825270063) true = box12133_12_gram317_right := by decide +kernel

private def box12133_12_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram317_left.bind (run row12133Orientation.signs 8 0xba81ba85b1a4b580ba85b0844081a841))).map Grid.toRows)
private def box12133_12_gram318_run0 : Option (Grid 12) := box12133_12_gram318_run0Rows.map Grid.ofRows
private theorem box12133_12_gram318_run0_eq : (box12133_12_gram317_left.bind (run row12133Orientation.signs 8 0xba81ba85b1a4b580ba85b0844081a841)) = box12133_12_gram318_run0 := by decide +kernel

private theorem box12133_12_gram318_run : box12133_12_gram317_left.bind (run row12133Orientation.signs 8 0xba81ba85b1a4b580ba85b0844081a841) = box12133_12_gram318_run0 :=
  box12133_12_gram318_run0_eq

def box12133_12_gram318 : Tree 12 := .close 8 0xba81ba85b1a4b580ba85b0844081a841
private theorem box12133_12_gram318_checked : box12133_12_gram318.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram317_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram318_run (by decide +kernel)

private def box12133_12_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram317_right.bind (run row12133Orientation.signs 6 0xb1a4b198ba859184b581a841))).map Grid.toRows)
private def box12133_12_gram319_run0 : Option (Grid 12) := box12133_12_gram319_run0Rows.map Grid.ofRows
private theorem box12133_12_gram319_run0_eq : (box12133_12_gram317_right.bind (run row12133Orientation.signs 6 0xb1a4b198ba859184b581a841)) = box12133_12_gram319_run0 := by decide +kernel

private theorem box12133_12_gram319_run : box12133_12_gram317_right.bind (run row12133Orientation.signs 6 0xb1a4b198ba859184b581a841) = box12133_12_gram319_run0 :=
  box12133_12_gram319_run0_eq

def box12133_12_gram319 : Tree 12 := .close 6 0xb1a4b198ba859184b581a841
private theorem box12133_12_gram319_checked : box12133_12_gram319.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram317_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram319_run (by decide +kernel)

def box12133_12_gram317 : Tree 12 := .split 7 0xb1a4ba94a9415198ba8551a4a841 1 8 (141863825270063) box12133_12_gram318 box12133_12_gram319
private theorem box12133_12_gram317_checked : box12133_12_gram317.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram313_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram317_run box12133_12_gram317_left_eq box12133_12_gram317_right_eq box12133_12_gram318_checked box12133_12_gram319_checked

def box12133_12_gram313 : Tree 12 := .split 4 0xb580b084b4984081 1 10 (140339654262071) box12133_12_gram314 box12133_12_gram317
private theorem box12133_12_gram313_checked : box12133_12_gram313.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram303_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram313_run box12133_12_gram313_left_eq box12133_12_gram313_right_eq box12133_12_gram314_checked box12133_12_gram317_checked

def box12133_12_gram303 : Tree 12 := .split 1 0x8031 4 8 (64450177252509) box12133_12_gram304 box12133_12_gram313
private theorem box12133_12_gram303_checked : box12133_12_gram303.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram302_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram303_run box12133_12_gram303_left_eq box12133_12_gram303_right_eq box12133_12_gram304_checked box12133_12_gram313_checked

private def box12133_12_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram302_right.bind (run row12133Orientation.signs 3 0xa94191848031))).map Grid.toRows)
private def box12133_12_gram320_run0 : Option (Grid 12) := box12133_12_gram320_run0Rows.map Grid.ofRows
private theorem box12133_12_gram320_run0_eq : (box12133_12_gram302_right.bind (run row12133Orientation.signs 3 0xa94191848031)) = box12133_12_gram320_run0 := by decide +kernel

private theorem box12133_12_gram320_run : box12133_12_gram302_right.bind (run row12133Orientation.signs 3 0xa94191848031) = box12133_12_gram320_run0 :=
  box12133_12_gram320_run0_eq

private def box12133_12_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram320_run0 0 0 4 8 (67882384651564) false).map Grid.toRows)
private def box12133_12_gram320_left : Option (Grid 12) := box12133_12_gram320_leftRows.map Grid.ofRows
private theorem box12133_12_gram320_left_eq : splitChild? row12133Orientation.signs box12133_12_gram320_run0 0 0 4 8 (67882384651564) false = box12133_12_gram320_left := by decide +kernel

private def box12133_12_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram320_run0 0 0 4 8 (67882384651564) true).map Grid.toRows)
private def box12133_12_gram320_right : Option (Grid 12) := box12133_12_gram320_rightRows.map Grid.ofRows
private theorem box12133_12_gram320_right_eq : splitChild? row12133Orientation.signs box12133_12_gram320_run0 0 0 4 8 (67882384651564) true = box12133_12_gram320_right := by decide +kernel

private def box12133_12_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram320_left.bind (run row12133Orientation.signs 9 0xa95151a4a194549151a95198a941a1949184))).map Grid.toRows)
private def box12133_12_gram321_run0 : Option (Grid 12) := box12133_12_gram321_run0Rows.map Grid.ofRows
private theorem box12133_12_gram321_run0_eq : (box12133_12_gram320_left.bind (run row12133Orientation.signs 9 0xa95151a4a194549151a95198a941a1949184)) = box12133_12_gram321_run0 := by decide +kernel

private theorem box12133_12_gram321_run : box12133_12_gram320_left.bind (run row12133Orientation.signs 9 0xa95151a4a194549151a95198a941a1949184) = box12133_12_gram321_run0 :=
  box12133_12_gram321_run0_eq

def box12133_12_gram321 : Tree 12 := .close 9 0xa95151a4a194549151a95198a941a1949184
private theorem box12133_12_gram321_checked : box12133_12_gram321.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram320_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram321_run (by decide +kernel)

private def box12133_12_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram320_right.bind (run row12133Orientation.signs 7 0xb0844031ba9443b1b498b1989184))).map Grid.toRows)
private def box12133_12_gram322_run0 : Option (Grid 12) := box12133_12_gram322_run0Rows.map Grid.ofRows
private theorem box12133_12_gram322_run0_eq : (box12133_12_gram320_right.bind (run row12133Orientation.signs 7 0xb0844031ba9443b1b498b1989184)) = box12133_12_gram322_run0 := by decide +kernel

private theorem box12133_12_gram322_run : box12133_12_gram320_right.bind (run row12133Orientation.signs 7 0xb0844031ba9443b1b498b1989184) = box12133_12_gram322_run0 :=
  box12133_12_gram322_run0_eq

private def box12133_12_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram322_run0 0 0 1 10 (140339654262071) false).map Grid.toRows)
private def box12133_12_gram322_left : Option (Grid 12) := box12133_12_gram322_leftRows.map Grid.ofRows
private theorem box12133_12_gram322_left_eq : splitChild? row12133Orientation.signs box12133_12_gram322_run0 0 0 1 10 (140339654262071) false = box12133_12_gram322_left := by decide +kernel

private def box12133_12_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram322_run0 0 0 1 10 (140339654262071) true).map Grid.toRows)
private def box12133_12_gram322_right : Option (Grid 12) := box12133_12_gram322_rightRows.map Grid.ofRows
private theorem box12133_12_gram322_right_eq : splitChild? row12133Orientation.signs box12133_12_gram322_run0 0 0 1 10 (140339654262071) true = box12133_12_gram322_right := by decide +kernel

private def box12133_12_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram322_left.bind (run row12133Orientation.signs 1 0xb580))).map Grid.toRows)
private def box12133_12_gram323_run0 : Option (Grid 12) := box12133_12_gram323_run0Rows.map Grid.ofRows
private theorem box12133_12_gram323_run0_eq : (box12133_12_gram322_left.bind (run row12133Orientation.signs 1 0xb580)) = box12133_12_gram323_run0 := by decide +kernel

private theorem box12133_12_gram323_run : box12133_12_gram322_left.bind (run row12133Orientation.signs 1 0xb580) = box12133_12_gram323_run0 :=
  box12133_12_gram323_run0_eq

private def box12133_12_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram323_run0 0 0 1 8 (186348308375781) false).map Grid.toRows)
private def box12133_12_gram323_left : Option (Grid 12) := box12133_12_gram323_leftRows.map Grid.ofRows
private theorem box12133_12_gram323_left_eq : splitChild? row12133Orientation.signs box12133_12_gram323_run0 0 0 1 8 (186348308375781) false = box12133_12_gram323_left := by decide +kernel

private def box12133_12_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram323_run0 0 0 1 8 (186348308375781) true).map Grid.toRows)
private def box12133_12_gram323_right : Option (Grid 12) := box12133_12_gram323_rightRows.map Grid.ofRows
private theorem box12133_12_gram323_right_eq : splitChild? row12133Orientation.signs box12133_12_gram323_run0 0 0 1 8 (186348308375781) true = box12133_12_gram323_right := by decide +kernel

private def box12133_12_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram323_left.bind (run row12133Orientation.signs 17 0x41baba85a8b4a1b4b1a4a8b1b5a1ba41ba85b1a4b580b198ba85b0844081a8418031))).map Grid.toRows)
private def box12133_12_gram324_run0 : Option (Grid 12) := box12133_12_gram324_run0Rows.map Grid.ofRows
private theorem box12133_12_gram324_run0_eq : (box12133_12_gram323_left.bind (run row12133Orientation.signs 17 0x41baba85a8b4a1b4b1a4a8b1b5a1ba41ba85b1a4b580b198ba85b0844081a8418031)) = box12133_12_gram324_run0 := by decide +kernel

private theorem box12133_12_gram324_run : box12133_12_gram323_left.bind (run row12133Orientation.signs 17 0x41baba85a8b4a1b4b1a4a8b1b5a1ba41ba85b1a4b580b198ba85b0844081a8418031) = box12133_12_gram324_run0 :=
  box12133_12_gram324_run0_eq

def box12133_12_gram324 : Tree 12 := .close 17 0x41baba85a8b4a1b4b1a4a8b1b5a1ba41ba85b1a4b580b198ba85b0844081a8418031
private theorem box12133_12_gram324_checked : box12133_12_gram324.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram323_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram324_run (by decide +kernel)

private def box12133_12_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram323_right.bind (run row12133Orientation.signs 6 0xb19881b4b1a4ba71b1989184))).map Grid.toRows)
private def box12133_12_gram325_run0 : Option (Grid 12) := box12133_12_gram325_run0Rows.map Grid.ofRows
private theorem box12133_12_gram325_run0_eq : (box12133_12_gram323_right.bind (run row12133Orientation.signs 6 0xb19881b4b1a4ba71b1989184)) = box12133_12_gram325_run0 := by decide +kernel

private theorem box12133_12_gram325_run : box12133_12_gram323_right.bind (run row12133Orientation.signs 6 0xb19881b4b1a4ba71b1989184) = box12133_12_gram325_run0 :=
  box12133_12_gram325_run0_eq

def box12133_12_gram325 : Tree 12 := .close 6 0xb19881b4b1a4ba71b1989184
private theorem box12133_12_gram325_checked : box12133_12_gram325.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram323_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram325_run (by decide +kernel)

def box12133_12_gram323 : Tree 12 := .split 1 0xb580 1 8 (186348308375781) box12133_12_gram324 box12133_12_gram325
private theorem box12133_12_gram323_checked : box12133_12_gram323.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram322_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram323_run box12133_12_gram323_left_eq box12133_12_gram323_right_eq box12133_12_gram324_checked box12133_12_gram325_checked

private def box12133_12_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram322_right.bind (run row12133Orientation.signs 2 0xb1a4ba71))).map Grid.toRows)
private def box12133_12_gram326_run0 : Option (Grid 12) := box12133_12_gram326_run0Rows.map Grid.ofRows
private theorem box12133_12_gram326_run0_eq : (box12133_12_gram322_right.bind (run row12133Orientation.signs 2 0xb1a4ba71)) = box12133_12_gram326_run0 := by decide +kernel

private theorem box12133_12_gram326_run : box12133_12_gram322_right.bind (run row12133Orientation.signs 2 0xb1a4ba71) = box12133_12_gram326_run0 :=
  box12133_12_gram326_run0_eq

def box12133_12_gram326 : Tree 12 := .close 2 0xb1a4ba71
private theorem box12133_12_gram326_checked : box12133_12_gram326.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram322_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram326_run (by decide +kernel)

def box12133_12_gram322 : Tree 12 := .split 7 0xb0844031ba9443b1b498b1989184 1 10 (140339654262071) box12133_12_gram323 box12133_12_gram326
private theorem box12133_12_gram322_checked : box12133_12_gram322.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram320_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram322_run box12133_12_gram322_left_eq box12133_12_gram322_right_eq box12133_12_gram323_checked box12133_12_gram326_checked

def box12133_12_gram320 : Tree 12 := .split 3 0xa94191848031 4 8 (67882384651564) box12133_12_gram321 box12133_12_gram322
private theorem box12133_12_gram320_checked : box12133_12_gram320.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram302_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram320_run box12133_12_gram320_left_eq box12133_12_gram320_right_eq box12133_12_gram321_checked box12133_12_gram322_checked

def box12133_12_gram302 : Tree 12 := .split 0 0x0 1 8 (164106066822922) box12133_12_gram303 box12133_12_gram320
private theorem box12133_12_gram302_checked : box12133_12_gram302.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram301_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram302_run box12133_12_gram302_left_eq box12133_12_gram302_right_eq box12133_12_gram303_checked box12133_12_gram320_checked

private def box12133_12_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram301_right.bind (run row12133Orientation.signs 3 0x91a4a94191a4))).map Grid.toRows)
private def box12133_12_gram327_run0 : Option (Grid 12) := box12133_12_gram327_run0Rows.map Grid.ofRows
private theorem box12133_12_gram327_run0_eq : (box12133_12_gram301_right.bind (run row12133Orientation.signs 3 0x91a4a94191a4)) = box12133_12_gram327_run0 := by decide +kernel

private theorem box12133_12_gram327_run : box12133_12_gram301_right.bind (run row12133Orientation.signs 3 0x91a4a94191a4) = box12133_12_gram327_run0 :=
  box12133_12_gram327_run0_eq

private def box12133_12_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram327_run0 0 0 4 8 (64450177252509) false).map Grid.toRows)
private def box12133_12_gram327_left : Option (Grid 12) := box12133_12_gram327_leftRows.map Grid.ofRows
private theorem box12133_12_gram327_left_eq : splitChild? row12133Orientation.signs box12133_12_gram327_run0 0 0 4 8 (64450177252509) false = box12133_12_gram327_left := by decide +kernel

private def box12133_12_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram327_run0 0 0 4 8 (64450177252509) true).map Grid.toRows)
private def box12133_12_gram327_right : Option (Grid 12) := box12133_12_gram327_rightRows.map Grid.ofRows
private theorem box12133_12_gram327_right_eq : splitChild? row12133Orientation.signs box12133_12_gram327_run0 0 0 4 8 (64450177252509) true = box12133_12_gram327_right := by decide +kernel

private def box12133_12_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram327_left.bind (run row12133Orientation.signs 14 0x705272b1b7a175a1b2a1ba81ba71a271a841b1985198a19481949184))).map Grid.toRows)
private def box12133_12_gram328_run0 : Option (Grid 12) := box12133_12_gram328_run0Rows.map Grid.ofRows
private theorem box12133_12_gram328_run0_eq : (box12133_12_gram327_left.bind (run row12133Orientation.signs 14 0x705272b1b7a175a1b2a1ba81ba71a271a841b1985198a19481949184)) = box12133_12_gram328_run0 := by decide +kernel

private theorem box12133_12_gram328_run : box12133_12_gram327_left.bind (run row12133Orientation.signs 14 0x705272b1b7a175a1b2a1ba81ba71a271a841b1985198a19481949184) = box12133_12_gram328_run0 :=
  box12133_12_gram328_run0_eq

def box12133_12_gram328 : Tree 12 := .close 14 0x705272b1b7a175a1b2a1ba81ba71a271a841b1985198a19481949184
private theorem box12133_12_gram328_checked : box12133_12_gram328.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram327_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram328_run (by decide +kernel)

private def box12133_12_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram327_right.bind (run row12133Orientation.signs 19 0x705272b1b7a175a1b271ba41b731a1b4b1a4ba71ba41ba315198b1a4ba94b184ba71a941b498))).map Grid.toRows)
private def box12133_12_gram329_run0 : Option (Grid 12) := box12133_12_gram329_run0Rows.map Grid.ofRows
private theorem box12133_12_gram329_run0_eq : (box12133_12_gram327_right.bind (run row12133Orientation.signs 19 0x705272b1b7a175a1b271ba41b731a1b4b1a4ba71ba41ba315198b1a4ba94b184ba71a941b498)) = box12133_12_gram329_run0 := by decide +kernel

private theorem box12133_12_gram329_run : box12133_12_gram327_right.bind (run row12133Orientation.signs 19 0x705272b1b7a175a1b271ba41b731a1b4b1a4ba71ba41ba315198b1a4ba94b184ba71a941b498) = box12133_12_gram329_run0 :=
  box12133_12_gram329_run0_eq

def box12133_12_gram329 : Tree 12 := .close 19 0x705272b1b7a175a1b271ba41b731a1b4b1a4ba71ba41ba315198b1a4ba94b184ba71a941b498
private theorem box12133_12_gram329_checked : box12133_12_gram329.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram327_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram329_run (by decide +kernel)

def box12133_12_gram327 : Tree 12 := .split 3 0x91a4a94191a4 4 8 (64450177252509) box12133_12_gram328 box12133_12_gram329
private theorem box12133_12_gram327_checked : box12133_12_gram327.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram301_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram327_run box12133_12_gram327_left_eq box12133_12_gram327_right_eq box12133_12_gram328_checked box12133_12_gram329_checked

def box12133_12_gram301 : Tree 12 := .split 1 0x9184 1 10 (163089952817594) box12133_12_gram302 box12133_12_gram327
private theorem box12133_12_gram301_checked : box12133_12_gram301.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram300_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram301_run box12133_12_gram301_left_eq box12133_12_gram301_right_eq box12133_12_gram302_checked box12133_12_gram327_checked

private def box12133_12_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram300_right.bind (run row12133Orientation.signs 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498))).map Grid.toRows)
private def box12133_12_gram330_run0 : Option (Grid 12) := box12133_12_gram330_run0Rows.map Grid.ofRows
private theorem box12133_12_gram330_run0_eq : (box12133_12_gram300_right.bind (run row12133Orientation.signs 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498)) = box12133_12_gram330_run0 := by decide +kernel

private theorem box12133_12_gram330_run : box12133_12_gram300_right.bind (run row12133Orientation.signs 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498) = box12133_12_gram330_run0 :=
  box12133_12_gram330_run0_eq

def box12133_12_gram330 : Tree 12 := .close 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498
private theorem box12133_12_gram330_checked : box12133_12_gram330.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram300_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram330_run (by decide +kernel)

def box12133_12_gram300 : Tree 12 := .split 0 0x0 4 8 (102312193020560) box12133_12_gram301 box12133_12_gram330
theorem box12133_12_gram300_checked : box12133_12_gram300.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram256_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram300_run box12133_12_gram300_left_eq box12133_12_gram300_right_eq box12133_12_gram301_checked box12133_12_gram330_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
